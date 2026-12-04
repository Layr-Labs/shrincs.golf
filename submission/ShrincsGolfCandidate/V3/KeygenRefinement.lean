import ShrincsGolfCandidate.V3.RvCommon
import ShrincsGolfCandidate.V3.Images

namespace ShrincsGolfCandidate.V3.KeygenRefinement

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests Digits Spec

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.keygenImage
private abbrev loaded (sk : SecretKey) := initialState Images.submission .keygen sk
private abbrev layer : Fin 4 := 3

def fixedHashBases : SymState :=
  { SymState.init with
    regs := ((RegFile.init.set .x10 (.c 0x2000)).set .x12 (.c 0x2200)).set .x5 (.c 0) }

theorem fixedHashBases_entry (s : MachineState) (pc : Word)
    (hp : s.pc = pc) (hsrc : s.getReg .x10 = 0x2000) (hdst : s.getReg .x12 = 0x2200)
    (hzero : s.getReg .x5 = 0) :
    fixedHashBases.toState s pc = s := by
  let σ : SymState := { SymState.init with regs := SymState.init.regs.set .x10 (.c 0x2000) }
  let τ : SymState := { σ with regs := σ.regs.set .x12 (.c 0x2200) }
  calc
    fixedHashBases.toState s pc = (τ.toState s pc).setReg .x5 0 :=
      (SymState.toState_setReg τ s pc .x5 (.c 0)).symm
    _ = ((σ.toState s pc).setReg .x12 0x2200).setReg .x5 0 :=
      congrArg (fun t => t.setReg .x5 0) (SymState.toState_setReg σ s pc .x12 (.c 0x2200)).symm
    _ = (((SymState.init.toState s pc).setReg .x10 0x2000).setReg .x12 0x2200).setReg .x5 0 :=
      congrArg (fun t => (t.setReg .x12 0x2200).setReg .x5 0)
        (SymState.toState_setReg SymState.init s pc .x10 (.c 0x2000)).symm
    _ = s := by
      simp only [← hp, SymState.init_toState, setReg_eq_self _ _ _ hsrc,
        setReg_eq_self _ _ _ hdst, setReg_eq_self _ _ _ hzero]

shrincs_block setup := pathRun {} image 0x1018 10 0x1000 SymState.init
shrincs_block leafBranch := symRunAux {} (Images.keygenCode.drop 6) 0x1018 1 SymState.init
shrincs_block startLeaf := pathRun {} image 0x1028 4 0x101c SymState.init
shrincs_block chainBranch := symRunAux {} (Images.keygenCode.drop 10) 0x1028 1 SymState.init
shrincs_block prfRequest := pathRun {} image 0 18 0x102c fixedHashBases
shrincs_block prfAnswer := pathRun {} image 0x1070 7 0x1060 (pin SymState.init .x12 0x2200)
shrincs_block stepBranch := symRunAux {} (Images.keygenCode.drop 28) 0x1070 1 SymState.init
shrincs_block stepRequest := pathRun {} image 0 20 0x1074 (pin fixedHashBases .x11 64)
shrincs_block stepAnswer := pathRun {} image 0x1070 7 0x1090 (pin SymState.init .x12 0x2200)
shrincs_block saveEnd := pathRun {} image 0x1028 11 0x1098 SymState.init

private theorem codeAt_drop (pc : Word) (i : Nat)
    (base : pc.toNat = 0x1000 + 4 * i) (small : i ≤ 106) :
    CodeAt image pc (Images.keygenCode.drop i) := by
  have len : Images.keygenCode.length = 106 := rfl
  change _ ∧ _ ∧ _ ∧ Images.keygenCode.drop i <+: Images.keygenCode.drop _
  rw [base, show (0x1000 + 4 * i - 0x1000) / 4 = i by omega]
  exact ⟨by omega, by omega, by rw [List.length_drop, len]; omega, List.prefix_rfl⟩

private theorem entry (s : MachineState) {pc : Word} (h : s.pc = pc) :
    SymState.init.toState s pc = s := h ▸ SymState.init_toState s

private theorem setup_seed (sk : SecretKey) :
    nodeAt (loaded sk) 0 = skSeedOf sk := by
  unfold nodeAt
  simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
    MachineState.getMem_setReg]
  change (((initialMachine.writeBytesAsWords _ []).writeBytesAsWords 0 (bytes sk)).getMem 0,
    ((initialMachine.writeBytesAsWords _ []).writeBytesAsWords 0 (bytes sk)).getMem 8) = _
  rw [MachineState.writeBytesAsWords_nil]
  exact Prod.ext (written_value 32 sk 0 0 _ (by decide) (by decide) (by decide))
    (written_value 32 sk 0 8 _ (by decide) (by decide) (by decide))

private theorem init_mem (sk : SecretKey) (a : Nat) (lo : 32 ≤ a) (hi : a < 2 ^ 64) :
    (loaded sk).getMem (BitVec.ofNat 64 a) = 0 := by
  simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
    MachineState.getMem_setReg]
  change ((initialMachine.writeBytesAsWords _ []).writeBytesAsWords 0 (bytes sk)).getMem _ = 0
  rw [MachineState.writeBytesAsWords_nil]
  have len : (bytes sk).length = 32 := by simp [bytes]
  exact (written_frame (bytes sk) initialMachine 0 a (by rw [len]; decide) hi
    (Or.inr (by rw [len]; omega))).trans rfl

private theorem setup_path (sk : SecretKey) :
    Steps image (loaded sk) 6 6 (setup.res.toState (loaded sk)) :=
  path_steps setup trivial (entry _ (initialState_pc _ _ _))

/-- The two fixed scratch-buffer registers are live across every leaf. -/
private structure Bases (s : MachineState) : Prop where
  src : s.getReg .x10 = 0x2000
  dst : s.getReg .x12 = 0x2200
  zero : s.getReg .x5 = 0

/-- Six request words that no store in the leaf phase writes: three PRF/chain request words, and
the header pad and checksum pad of the leaf compression request. They stay zero from the initial
memory. -/
private structure Zeros (s : MachineState) : Prop where
  r1 : s.getMem 0x2008 = 0
  r4 : s.getMem 0x2020 = 0
  r5 : s.getMem 0x2028 = 0
  r7 : s.getMem 0x2038 = 0
  l1 : s.getMem 0x4008 = 0
  l47 : s.getMem 0x4178 = 0

private def regNode (s : MachineState) (lo hi : Reg) : Node :=
  (s.getReg lo, s.getReg hi)

private theorem prf_header (leaf chain : Nat) (hl : leaf < 384) (hp : chain < 22) :
    (0x305 : Word) ||| (BitVec.ofNat 64 leaf <<< 12) ||| (BitVec.ofNat 64 chain <<< 24) =
      w0PrfWots 3 leaf chain := by
  change (BitVec.ofNat 64 0x305 ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0PrfWots
  rw [Nat.mod_eq_of_lt (by omega : leaf < 4096), Nat.mod_eq_of_lt (by omega : chain < 256)]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]

private theorem chain_header (leaf chain step : Nat)
    (hl : leaf < 384) (hc : chain < 22) (hs : step < 45) :
    (0x318 : Word) ||| (BitVec.ofNat 64 leaf <<< 12) |||
        (BitVec.ofNat 64 chain <<< 24) ||| (BitVec.ofNat 64 step <<< 32) =
      w0WotsStep 3 leaf chain step := by
  change ((BitVec.ofNat 64 0x318 ||| _) ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega),
    word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0WotsStep
  rw [Nat.mod_eq_of_lt (by omega : leaf < 4096), Nat.mod_eq_of_lt (by omega : chain < 256),
    Nat.mod_eq_of_lt (by omega : step < 256)]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]

private theorem prf_header' (leaf chain : Nat) (hl : leaf < 384) (hp : chain < 22) :
    ((BitVec.ofNat 64 leaf <<< 12) ||| (0x305 : Word)) ||| (BitVec.ofNat 64 chain <<< 24) =
      w0PrfWots 3 leaf chain := by
  rw [BitVec.or_comm (BitVec.ofNat 64 leaf <<< 12) (0x305 : Word)]
  exact prf_header leaf chain hl hp

/-- The chain-step header with step 0 is the PRF header plus `0x13`. -/
private theorem step_base (leaf chain : Nat) (hl : leaf < 384) (hp : chain < 22) :
    (((BitVec.ofNat 64 leaf <<< 12) ||| (0x305 : Word)) ||| (BitVec.ofNat 64 chain <<< 24)) + 0x13 =
      (0x318 : Word) ||| (BitVec.ofNat 64 leaf <<< 12) ||| (BitVec.ofNat 64 chain <<< 24) := by
  rw [BitVec.or_comm (BitVec.ofNat 64 leaf <<< 12) (0x305 : Word)]
  change ((BitVec.ofNat 64 0x305 ||| (BitVec.ofNat 64 leaf <<< 12)) ||| (BitVec.ofNat 64 chain <<< 24)) +
      BitVec.ofNat 64 0x13 =
    (BitVec.ofNat 64 0x318 ||| (BitVec.ofNat 64 leaf <<< 12)) ||| (BitVec.ofNat 64 chain <<< 24)
  rw [word_or_shift 0x305 leaf 12 (by decide) (by omega),
    word_or_shift (0x305 + leaf * 2 ^ 12) chain 24 (by omega) (by omega),
    word_or_shift 0x318 leaf 12 (by decide) (by omega),
    word_or_shift (0x318 + leaf * 2 ^ 12) chain 24 (by omega) (by omega), ofNat64_add]
  congr 1
  omega

private def endpointBase (c : Nat) : Word := BitVec.ofNat 64 (0x4010 + 16 * c)
/-- Slot zero is the public-key output, so the final Merkle reduction writes it in place. -/
private def treeBase (j : Nat) : Word := BitVec.ofNat 64 (0x20 + 16 * j)

private def writeNode (s : MachineState) (dst : Word) (node : Node) (a : Word) : Word :=
  if a = dst + 8 then node.2 else if a = dst then node.1 else s.getMem a

private theorem slot_addr (base j : Nat) :
    (BitVec.ofNat 64 j <<< 4) + BitVec.ofNat 64 base = BitVec.ofNat 64 (base + 16 * j) := by
  rw [wordShl, ofNat64_add]
  congr 1
  omega

private theorem slot_valid (base j : Nat) (align : base % 8 = 0)
    (bound : base + 16 * j + 16 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 (base + 16 * j)) 8 = true ∧
    accessValid (BitVec.ofNat 64 (base + 16 * j) + 8) 8 = true := by
  constructor
  · exact validDword _ (by omega) (by omega)
  · change accessValid (BitVec.ofNat 64 (base + 16 * j) + BitVec.ofNat 64 8) 8 = _
    rw [ofNat64_add]
    exact validDword _ (by omega) (by omega)

private theorem smallWord (n : Nat) (h : n < MEMORY_BYTES) : (BitVec.ofNat 64 n).toNat = n :=
  Nat.mod_eq_of_lt (lt_trans h (by decide))

private theorem slot_toNat (base i : Nat) (hi : Bool)
    (bound : base + 16 * i + 8 < MEMORY_BYTES) :
    (BitVec.ofNat 64 (base + 16 * i) + (if hi then 8 else 0)).toNat =
      base + 16 * i + (if hi then 8 else 0) := by
  cases hi
  · rw [show (if false then (8 : Word) else 0) = BitVec.ofNat 64 0 from rfl, ofNat64_add]
    exact smallWord _ (by omega)
  · rw [show (if true then (8 : Word) else 0) = BitVec.ofNat 64 8 from rfl, ofNat64_add]
    exact smallWord _ bound

private theorem slot_low (base i : Nat) (bound : base + 16 * i + 8 < MEMORY_BYTES) :
    (BitVec.ofNat 64 (base + 16 * i)).toNat = base + 16 * i :=
  smallWord _ (by omega)

private theorem slot_high (base i : Nat) (bound : base + 16 * i + 8 < MEMORY_BYTES) :
    (BitVec.ofNat 64 (base + 16 * i) + 8).toNat = base + 16 * i + 8 :=
  slot_toNat base i true bound

private theorem writeNode_outside (s : MachineState) (a dst : Word) (node : Node)
    (low : a.toNat < dst.toNat ∨ dst.toNat + 8 < a.toNat)
    (fits : dst.toNat + 8 < 2 ^ 64) :
    writeNode s dst node a = s.getMem a := by
  have hd : (dst + 8).toNat = dst.toNat + 8 := by
    change (dst + BitVec.ofNat 64 8).toNat = _
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 8).toNat = 8 from rfl, Nat.mod_eq_of_lt fits]
  unfold writeNode
  rw [if_neg, if_neg]
  · intro h
    rw [h] at low
    omega
  · intro h
    rw [h, hd] at low
    omega

private def arrayNode (s : MachineState) (base i : Nat) : Node :=
  nodeAt s (BitVec.ofNat 64 (base + 16 * i))

private theorem arrayNode_store {s t : MachineState} {base i j : Nat} {n : Node}
    (hi : base + 16 * i + 8 < MEMORY_BYTES) (hj : base + 16 * j + 8 < MEMORY_BYTES)
    (lo : t.getMem (BitVec.ofNat 64 (base + 16 * j)) =
      writeNode s (BitVec.ofNat 64 (base + 16 * i)) n (BitVec.ofNat 64 (base + 16 * j)))
    (high : t.getMem (BitVec.ofNat 64 (base + 16 * j) + 8) =
      writeNode s (BitVec.ofNat 64 (base + 16 * i)) n (BitVec.ofNat 64 (base + 16 * j) + 8)) :
    arrayNode t base j = if j = i then n else arrayNode s base j := by
  have il := slot_low base i hi
  have ih := slot_high base i hi
  have jl := slot_low base j hj
  have jh := slot_high base j hj
  by_cases same : j = i
  · subst j
    rw [if_pos rfl]
    apply Prod.ext
    · change t.getMem _ = n.1
      rw [lo]
      simp [writeNode]
    · change t.getMem (_ + 8) = n.2
      rw [high]
      exact if_pos rfl
  · rw [if_neg same]
    have fits : (BitVec.ofNat 64 (base + 16 * i)).toNat + 8 < 2 ^ 64 := by
      rw [il]
      exact lt_trans hi (by decide)
    apply Prod.ext
    · change t.getMem _ = s.getMem _
      rw [lo, writeNode_outside _ _ _ _ (by rw [jl, il]; omega) fits]
    · change t.getMem (_ + 8) = s.getMem (_ + 8)
      rw [high, writeNode_outside _ _ _ _ (by rw [jh, il]; omega) fits]

private theorem tree_bound (j : Nat) (hj : j < 384) : 0x20 + 16 * j + 8 < MEMORY_BYTES := by
  have sz : MEMORY_BYTES = 16777216 := rfl
  omega

private theorem tree_low (j : Nat) (hj : j < 384) : (treeBase j).toNat < 0x2000 := by
  rw [treeBase, slot_low _ _ (tree_bound j hj)]
  omega

private theorem tree_high (j : Nat) (hj : j < 384) : (treeBase j + 8).toNat < 0x2000 := by
  rw [treeBase, slot_high _ _ (tree_bound j hj)]
  omega


private structure LeafRegs (s : MachineState) (leaf : Nat) (seed : Node) : Prop where
  bases : Bases s
  leafReg : s.getReg .x9 = BitVec.ofNat 64 leaf
  leafLimit : s.getReg .x18 = 384
  treeBase : s.getReg .x8 = 0x20
  seedRegs : regNode s .x20 .x21 = seed

private structure ChainRegs (s : MachineState) (leaf ch : Nat) (seed : Node) (mask : Word) : Prop where
  leaf : LeafRegs s leaf seed
  chain : s.getReg .x22 = BitVec.ofNat 64 ch
  chainLimit : s.getReg .x23 = 22
  maskReg : s.getReg .x24 = mask

private structure ChainHead (s : MachineState) (leaf ch : Nat) (seed : Node) (mask : Word) : Prop where
  pc : s.pc = 0x1028
  regs : ChainRegs s leaf ch seed mask
  zeros : Zeros s

private def stepNode (s : MachineState) (node : Node129) : Prop :=
  s.getReg .x25 = node.1 ∧ s.getReg .x26 = node.2.1 ∧ s.getReg .x27 = topBit64 node.2.2

private structure StepHead (s : MachineState) (leaf ch step : Nat) (seed : Node)
    (mask : Word) (node : Node129) : Prop where
  pc : s.pc = 0x1070
  regs : ChainRegs s leaf ch seed mask
  stepReg : s.getReg .x28 = BitVec.ofNat 64 step
  limit : s.getReg .x29 = 45
  data : stepNode s node
  argLen : s.getReg .x11 = 64
  hdr : s.getReg .x31 = (0x318 : Word) ||| (BitVec.ofNat 64 leaf <<< 12) ||| (BitVec.ofNat 64 ch <<< 24)
  zeros : Zeros s

/-- HASH writes only its 32-byte answer at `0x2200`, so the request words below it survive. -/
private theorem below_answer (s : MachineState) (digest : BitVec 256) (a : Word)
    (hd : s.getReg .x12 = 0x2200) (ha : a.toNat < 0x2200) :
    (writeHash s digest).getMem a = s.getMem a :=
  writeHash_frame_outside s digest a 0x2200 hd (by decide) (Or.inl ha)

/-- ... and the words above it. -/
private theorem above_answer (s : MachineState) (digest : BitVec 256) (a : Word)
    (hd : s.getReg .x12 = 0x2200) (ha : 0x2218 < a.toNat) :
    (writeHash s digest).getMem a = s.getMem a :=
  writeHash_frame_above s digest a 0x2200 hd (by change 0x2218 < a.toNat; exact ha)

private theorem prf_run (answer : Tape) (i : Nat) {s : MachineState} {leaf ch : Nat}
    {seed : Node} {mask : Word} (head : ChainHead s leaf ch seed mask)
    (hl : leaf < 384) (hc : ch < 22) :
    ∃ t, Trace image answer i s 18 147 1 1 t ∧
      StepHead t leaf ch 0 seed mask (loNode129 (answer i (reqPrfWots 3 leaf ch 0 seed))) ∧
      ∀ a : Word, (a.toNat < 0x2000 ∨ 0x4010 ≤ a.toNat) → t.getMem a = s.getMem a := by
  let b := chainBranch.res.toState s
  let call := prfRequest.res.toState b
  let q := reqPrfWots 3 leaf ch 0 seed
  let after := writeHash call (answer i q)
  let t := prfAnswer.res.toState after
  have branch : Steps image s 1 1 b :=
    block_steps chainBranch (codeAt_drop 0x1028 10 rfl (by decide)) trivial (entry _ head.pc)
  have go : b.pc = 0x102c := by
    change (if !BitVec.ult (s.getReg .x22) (s.getReg .x23) then (0x10bc : Word) else 0x102c) = _
    rw [head.regs.chain, head.regs.chainLimit]
    change (if !BitVec.ult (BitVec.ofNat 64 ch) (BitVec.ofNat 64 22) then (0x10bc : Word) else 0x102c) = _
    rw [wordUlt (lt_trans hc (by decide)) (by decide)]
    simp [hc]
  have pre : Steps image b 12 12 call := path_steps prfRequest trivial
    (fixedHashBases_entry b _ go head.regs.leaf.bases.src head.regs.leaf.bases.dst head.regs.leaf.bases.zero)
  have packet : hashInput call = q := by
    rw [hashInput_block1 call rfl rfl]
    change qBlock1 (((s.getReg .x9 <<< 12) ||| (0x305 : Word)) ||| (s.getReg .x22 <<< 24))
      (s.getMem 0x2008) (s.getReg .x20) (s.getReg .x21) (s.getMem 0x2020) (s.getMem 0x2028) 0
      (s.getMem 0x2038) = _
    rw [head.zeros.r1, head.zeros.r4, head.zeros.r5, head.zeros.r7, head.regs.leaf.leafReg, head.regs.chain, prf_header' _ _ hl hc,
      show s.getReg .x20 = seed.1 from congrArg Prod.fst head.regs.leaf.seedRegs,
      show s.getReg .x21 = seed.2 from congrArg Prod.snd head.regs.leaf.seedRegs]
    rfl
  have hashCall : Trace image answer i call 1 130 1 1 after :=
    Trace.oneHash (path_ecall prfRequest trivial rfl) rfl
      (hashArguments_fixed call rfl rfl rfl) packet (by change 0 < 6; decide)
  have post : Steps image after 4 4 t := path_steps prfAnswer trivial (pin_entry (entry _ rfl) rfl)
  refine ⟨t, Trace.ordinary (branch.trans pre) (hashCall.trans (.ofSteps post)),
    ⟨rfl, ⟨⟨⟨rfl, rfl, rfl⟩, head.regs.leaf.leafReg, head.regs.leaf.leafLimit,
      head.regs.leaf.treeBase, head.regs.leaf.seedRegs⟩, head.regs.chain,
      head.regs.chainLimit, head.regs.maskReg⟩, rfl, rfl, ?_, rfl, (by
      change (((s.getReg .x9 <<< 12) ||| (0x305 : Word)) ||| (s.getReg .x22 <<< 24)) + 0x13 = _
      rw [head.regs.leaf.leafReg, head.regs.chain]
      exact step_base _ _ hl hc),
      ⟨(by change after.getMem 0x2008 = 0; rw [below_answer call (answer i q) 0x2008 rfl (by decide)]; exact head.zeros.r1),
       (by change after.getMem 0x2020 = 0; rw [below_answer call (answer i q) 0x2020 rfl (by decide)]; exact head.zeros.r4),
       (by change after.getMem 0x2028 = 0; rw [below_answer call (answer i q) 0x2028 rfl (by decide)]; exact head.zeros.r5),
       (by change after.getMem 0x2038 = 0; rw [below_answer call (answer i q) 0x2038 rfl (by decide)]; exact head.zeros.r7),
       (by change after.getMem 0x4008 = 0; rw [above_answer call (answer i q) 0x4008 rfl (by decide)]; exact head.zeros.l1),
       (by change after.getMem 0x4178 = 0; rw [above_answer call (answer i q) 0x4178 rfl (by decide)]; exact head.zeros.l47)⟩⟩, ?_⟩
  · have hw (a : Word) := writeHash_words call (answer i q) 0x2200 rfl a
    change after.getMem 0x2200 = _ ∧ after.getMem 0x2208 = _ ∧ after.getMem 0x2210 &&& 1 = _
    rw [hw, hw, hw]
    exact ⟨rfl, rfl, digest_top_word _⟩
  · intro a ha
    change after.getMem a = s.getMem a
    rw [writeHash_frame_outside call (answer i q) a 0x2200 rfl (by decide) (by
      change a.toNat < 0x2200 ∨ 0x2218 < a.toNat
      omega)]
    exact result_frame_outside_constants prfRequest.res b 0x2000 0x4010 a ha (by decide)

private theorem chain_step (answer : Tape) (i : Nat) {s : MachineState} {leaf ch step : Nat}
    {seed : Node} {mask : Word} {node : Node129} (head : StepHead s leaf ch step seed mask node)
    (hl : leaf < 384) (hc : ch < 22) (hs : step < 45) :
    ∃ t, Trace image answer i s 14 143 1 1 t ∧
      StepHead t leaf ch (step + 1) seed mask
        (loNode129 (answer i (reqWotsStep 3 leaf ch step 0 node))) ∧
      ∀ a : Word, (a.toNat < 0x2000 ∨ 0x4010 ≤ a.toNat) → t.getMem a = s.getMem a := by
  let b := stepBranch.res.toState s
  let call := stepRequest.res.toState b
  let q := reqWotsStep 3 leaf ch step 0 node
  let after := writeHash call (answer i q)
  let t := stepAnswer.res.toState after
  have branch : Steps image s 1 1 b :=
    block_steps stepBranch (codeAt_drop 0x1070 28 rfl (by decide)) trivial (entry _ head.pc)
  have go : b.pc = 0x1074 := by
    change (if !BitVec.ult (s.getReg .x28) (s.getReg .x29) then (0x1098 : Word) else 0x1074) = _
    rw [head.stepReg, head.limit]
    change (if !BitVec.ult (BitVec.ofNat 64 step) (BitVec.ofNat 64 45) then (0x1098 : Word) else 0x1074) = _
    rw [wordUlt (lt_trans hs (by decide)) (by decide)]
    simp [hs]
  have pre : Steps image b 6 6 call := path_steps stepRequest trivial
    (pin_entry (fixedHashBases_entry b _ go head.regs.leaf.bases.src head.regs.leaf.bases.dst head.regs.leaf.bases.zero) head.argLen)
  have packet : hashInput call = q := by
    rw [hashInput_block1 call rfl rfl]
    change qBlock1 (s.getReg .x31 ||| (s.getReg .x28 <<< 32))
      (s.getMem 0x2008) (s.getReg .x25) (s.getReg .x26) (s.getMem 0x2020) (s.getMem 0x2028)
      (s.getReg .x27) (s.getMem 0x2038) = _
    rw [head.zeros.r1, head.zeros.r4, head.zeros.r5, head.zeros.r7, head.hdr, head.stepReg, chain_header _ _ _ hl hc hs,
      head.data.1, head.data.2.1, head.data.2.2]
    rfl
  have hashCall : Trace image answer i call 1 130 1 1 after :=
    Trace.oneHash (path_ecall stepRequest trivial rfl) rfl
      (hashArguments_fixed call rfl rfl rfl) packet (by change 0 < 6; decide)
  have post : Steps image after 6 6 t := path_steps stepAnswer trivial (pin_entry (entry _ rfl) rfl)
  refine ⟨t, Trace.ordinary (branch.trans pre) (hashCall.trans (.ofSteps post)),
    ⟨rfl, ⟨⟨⟨rfl, rfl, rfl⟩, head.regs.leaf.leafReg, head.regs.leaf.leafLimit,
      head.regs.leaf.treeBase, head.regs.leaf.seedRegs⟩, head.regs.chain,
      head.regs.chainLimit, head.regs.maskReg⟩, ?_, head.limit, ?_, rfl, head.hdr,
      ⟨(by change after.getMem 0x2008 = 0; rw [below_answer call (answer i q) 0x2008 rfl (by decide)]; exact head.zeros.r1),
       (by change after.getMem 0x2020 = 0; rw [below_answer call (answer i q) 0x2020 rfl (by decide)]; exact head.zeros.r4),
       (by change after.getMem 0x2028 = 0; rw [below_answer call (answer i q) 0x2028 rfl (by decide)]; exact head.zeros.r5),
       (by change after.getMem 0x2038 = 0; rw [below_answer call (answer i q) 0x2038 rfl (by decide)]; exact head.zeros.r7),
       (by change after.getMem 0x4008 = 0; rw [above_answer call (answer i q) 0x4008 rfl (by decide)]; exact head.zeros.l1),
       (by change after.getMem 0x4178 = 0; rw [above_answer call (answer i q) 0x4178 rfl (by decide)]; exact head.zeros.l47)⟩⟩, ?_⟩
  · change s.getReg .x28 + BitVec.ofNat 64 1 = _
    rw [head.stepReg, ofNat64_add]
  · have hw (a : Word) := writeHash_words call (answer i q) 0x2200 rfl a
    change after.getMem 0x2200 = _ ∧ after.getMem 0x2208 = _ ∧ after.getMem 0x2210 &&& 1 = _
    rw [hw, hw, hw]
    exact ⟨rfl, rfl, digest_top_word _⟩
  · intro a ha
    change after.getMem a = s.getMem a
    rw [writeHash_frame_outside call (answer i q) a 0x2200 rfl (by decide) (by
      change a.toNat < 0x2200 ∨ 0x2218 < a.toNat
      omega)]
    exact result_frame_outside_constants stepRequest.res b 0x2000 0x4010 a ha (by decide)
private def chainOn (answer : Tape) (leaf chain : Nat) :
    (n i step : Nat) → Node129 → Node129
  | 0, _, _, node => node
  | n + 1, i, step, node =>
    chainOn answer leaf chain n (i + 1) (step + 1)
      (loNode129 (answer i (reqWotsStep 3 leaf chain step 0 node)))

private theorem chainOn_const (h : Hash) (leaf chain n i step : Nat) (node : Node129) :
    chainOn (fun _ => h) leaf chain n i step node =
      wotsChainF h layer leaf chain 0 node step n := by
  induction n generalizing i step node with
  | zero => rfl
  | succ n ih =>
    rw [chainOn, ih, wotsChainF]
    rfl

private theorem chain_loop (answer : Tape) (leaf chain : Nat) (hl : leaf < 384)
    (hc : chain < 22) (n i step : Nat) (limit : step + n = 45)
    (s : MachineState) (seed : Node) (mask : Word) (node : Node129)
    (head : StepHead s leaf chain step seed mask node) :
    ∃ t, Trace image answer i s (14 * n) (143 * n) n n t ∧
      StepHead t leaf chain 45 seed mask (chainOn answer leaf chain n i step node) ∧
      ∀ a : Word, (a.toNat < 0x2000 ∨ 0x4010 ≤ a.toNat) → t.getMem a = s.getMem a := by
  induction n generalizing i step s node with
  | zero =>
    have h : step = 45 := by omega
    subst step
    exact ⟨s, .empty _ _, head, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨mid, stepTrace, next, frame⟩ := chain_step answer i head hl hc (by omega)
    obtain ⟨t, rest, done, keep⟩ := ih (i + 1) (step + 1) (by omega) mid _ next
    exact ⟨t, (stepTrace.trans rest).costs (by omega) (by omega) (by omega) (by omega),
      done, fun a ha => (keep a ha).trans (frame a ha)⟩

private def endsOn (answer : Tape) (i leaf : Nat) (seed : Node) (c : Nat) : Node129 :=
  let j := i + 46 * c
  chainOn answer leaf c 45 (j + 1) 0 (loNode129 (answer j (reqPrfWots 3 leaf c 0 seed)))

private def maskOn (answer : Tape) (i leaf : Nat) (seed : Node) (n : Nat) : Word :=
  wotsTopMask (fun c : Fin n => endsOn answer i leaf seed c.val)

private theorem chain_save (answer : Tape) (i : Nat) {s : MachineState} {leaf c : Nat}
    {seed : Node} (head : ChainHead s leaf c seed (maskOn answer i leaf seed c))
    (hl : leaf < 384) (hc : c < 22) :
    ∃ t, Trace image answer (i + 46 * c) s 658 6592 46 46 t ∧
      ChainHead t leaf (c + 1) seed (maskOn answer i leaf seed (c + 1)) ∧
      (∀ j < 22, arrayNode t 0x4010 j =
        if j = c then node129To128 (endsOn answer i leaf seed c) else arrayNode s 0x4010 j) ∧
      ∀ a : Word, a.toNat < 0x2000 → t.getMem a = s.getMem a := by
  let j := i + 46 * c
  let n := endsOn answer i leaf seed c
  obtain ⟨beg, prf, start, keep₁⟩ := prf_run answer j head hl hc
  obtain ⟨done, steps, finish, keep₂⟩ := chain_loop answer leaf c hl hc 45 (j + 1) 0 rfl beg _ _ _ start
  let b := stepBranch.res.toState done
  let t := saveEnd.res.toState b
  have br : Steps image done 1 1 b :=
    block_steps stepBranch (codeAt_drop 0x1070 28 rfl (by decide)) trivial (entry _ finish.pc)
  have go : b.pc = 0x1098 := by
    change (if !BitVec.ult (done.getReg .x28) (done.getReg .x29) then (0x1098 : Word) else 0x1074) = _
    rw [finish.stepReg, finish.limit]
    rfl
  have reg : b.getReg .x22 = BitVec.ofNat 64 c := finish.regs.chain
  have lo : (b.getReg .x22 <<< 4) + 0x4010 = endpointBase c := by rw [reg]; exact slot_addr _ _
  have hi : (b.getReg .x22 <<< 4) + 0x4018 = endpointBase c + 8 := by
    rw [← lo, BitVec.add_assoc]
    rfl
  have bound (x : Nat) (hx : x < 22) : 0x4010 + 16 * x + 16 ≤ MEMORY_BYTES := by
    have sz : MEMORY_BYTES = 16777216 := rfl
    omega
  have valid : saveEnd.res.obligs b := by
    change accessValid ((b.getReg .x22 <<< 4) + 0x4018) 8 = true ∧
      accessValid ((b.getReg .x22 <<< 4) + 0x4010) 8 = true
    rw [lo, hi]
    exact And.comm.mp (slot_valid _ _ (by decide) (bound c hc))
  have store : Steps image b 9 9 t := path_steps saveEnd valid (entry _ go)
  have data : stepNode b n := finish.data
  have write (a : Word) (ha : (a.toNat < 0x2000 ∨ 0x4010 ≤ a.toNat)) :
      t.getMem a = writeNode s (endpointBase c) (node129To128 n) a := by
    change (if a = (b.getReg .x22 <<< 4) + 0x4018 then b.getReg .x26
      else if a = (b.getReg .x22 <<< 4) + 0x4010 then b.getReg .x25 else b.getMem a) = _
    rw [lo, hi, data.1, data.2.1, show b.getMem a = s.getMem a from (keep₂ a ha).trans (keep₁ a ha)]
    rfl
  have away (a : Word) (ha : a.toNat < 0x4010 ∨ 0x4170 ≤ a.toNat) : t.getMem a = done.getMem a := by
    have hb : (endpointBase c).toNat = 0x4010 + 16 * c := smallWord _ (by have := bound c hc; omega)
    have hb8 : (endpointBase c + 8).toNat = 0x4010 + 16 * c + 8 :=
      slot_high _ _ (by have := bound c hc; omega)
    change (if a = (b.getReg .x22 <<< 4) + 0x4018 then b.getReg .x26
      else if a = (b.getReg .x22 <<< 4) + 0x4010 then b.getReg .x25 else b.getMem a) = _
    rw [lo, hi, if_neg, if_neg]
    · rfl
    · intro h
      rw [h, hb] at ha
      omega
    · intro h
      rw [h, hb8] at ha
      omega
  have saveZeros : Zeros t :=
    ⟨(away 0x2008 (Or.inl (by decide))).trans finish.zeros.r1,
     (away 0x2020 (Or.inl (by decide))).trans finish.zeros.r4,
     (away 0x2028 (Or.inl (by decide))).trans finish.zeros.r5,
     (away 0x2038 (Or.inl (by decide))).trans finish.zeros.r7,
     (away 0x4008 (Or.inl (by decide))).trans finish.zeros.l1,
     (away 0x4178 (Or.inr (by decide))).trans finish.zeros.l47⟩
  refine ⟨t, (prf.trans (steps.trans (.ofSteps (br.trans store)))).costs
    (by decide) (by decide) (by decide) (by decide), ?_, ?_, ?_⟩
  · refine ⟨rfl, ⟨⟨⟨finish.regs.leaf.bases.src, finish.regs.leaf.bases.dst, finish.regs.leaf.bases.zero⟩, finish.regs.leaf.leafReg, finish.regs.leaf.leafLimit,
      finish.regs.leaf.treeBase, finish.regs.leaf.seedRegs⟩, ?_, finish.regs.chainLimit, ?_⟩, saveZeros⟩
    · change b.getReg .x22 + BitVec.ofNat 64 1 = _
      rw [reg, ofNat64_add]
    · change b.getReg .x24 ||| BinOp.eval .sll (b.getReg .x27) (b.getReg .x22) = _
      simp only [BinOp.eval]
      rw [show b.getReg .x24 = _ from finish.regs.maskReg, data.2.2, reg, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (lt_trans hc (by decide)), Nat.mod_eq_of_lt (by omega : c < 64)]
      exact wotsTopMask_snoc (fun k : Fin (c + 1) => endsOn answer i leaf seed k.val) (by omega)
  · intro k hk
    have h₁ : 0x4010 + 16 * c + 8 < MEMORY_BYTES := by have := bound c hc; omega
    have h₂ : 0x4010 + 16 * k + 8 < MEMORY_BYTES := by have := bound k hk; omega
    exact arrayNode_store h₁ h₂ (write _ (by rw [slot_low _ _ h₂]; omega))
      (write _ (by rw [slot_high _ _ h₂]; omega))
  · intro a ha
    rw [write a (by omega)]
    have hb : (endpointBase c).toNat = 0x4010 + 16 * c := smallWord _ (by have := bound c hc; omega)
    apply writeNode_outside
    · rw [hb]
      omega
    · rw [hb]
      exact lt_trans (show 0x4010 + 16 * c + 8 < MEMORY_BYTES by have := bound c hc; omega) (by decide)

private theorem chain_batch (answer : Tape) (i leaf : Nat) (seed : Node) (hl : leaf < 384)
    (s : MachineState) (start : ChainHead s leaf 0 seed (maskOn answer i leaf seed 0))
    (c : Nat) (hc : c ≤ 22) :
    ∃ t, Trace image answer i s (658 * c) (6592 * c) (46 * c) (46 * c) t ∧
      ChainHead t leaf c seed (maskOn answer i leaf seed c) ∧
      (∀ j < 22, arrayNode t 0x4010 j = if j < c then node129To128 (endsOn answer i leaf seed j)
        else arrayNode s 0x4010 j) ∧
      ∀ a : Word, a.toNat < 0x2000 → t.getMem a = s.getMem a := by
  induction c with
  | zero => exact ⟨s, .empty _ _, start, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ c ih =>
    obtain ⟨m, prev, head, table, keep⟩ := ih (by omega)
    obtain ⟨t, next, done, update, frame⟩ := chain_save answer i head hl (by omega)
    refine ⟨t, (prev.trans next).costs (by omega) (by omega) (by omega) (by omega), done, ?_,
      fun a ha => (frame a ha).trans (keep a ha)⟩
    intro j hj
    rw [update j hj]
    by_cases h : j = c
    · subst j
      rw [if_pos rfl, if_pos (by omega)]
    · rw [if_neg h, table j hj]
      have eq : j < c ↔ j < c + 1 := by omega
      simp only [eq]

private def leafOn (answer : Tape) (i leaf : Nat) (seed : Node) : Node :=
  loNode (answer (i + 1012) (reqWotsCompress 22 (by decide) 3 leaf 0
    (fun c => endsOn answer i leaf seed c.val)))

private theorem leafOn_const (h : Hash) (i leaf : Nat) (seed : Node) :
    leafOn (fun _ => h) i leaf seed = wotsLeafRootF h seed layer 0 leaf := by
  have eqEnds : (fun c : Fin 22 => endsOn (fun _ => h) i leaf seed c.val) =
      (fun c : Fin 22 => wotsChainF h layer leaf c.val 0 (wotsSkF h seed layer 0 leaf c.val) 0 45) :=
    funext (fun c => chainOn_const h leaf c.val 45 (i + 46 * c.val + 1) 0
      (loNode129 (h (reqPrfWots 3 leaf c.val 0 seed))))
  unfold leafOn
  rw [eqEnds]
  rfl

shrincs_block leafPacket := pathRun {} image 0 11 0x10bc fixedHashBases
shrincs_block saveLeaf := pathRun {} image 0x1018 10 0x10d8 (pin (pin SymState.init .x8 0x20) .x12 0x2200)

private theorem compress_header (leaf : Nat) (hl : leaf < 384) :
    (0x31c : Word) ||| (BitVec.ofNat 64 leaf <<< 12) = w0WotsCompress 3 leaf := by
  change BitVec.ofNat 64 0x31c ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega)]
  unfold w0WotsCompress
  rw [Nat.mod_eq_of_lt (by omega : leaf < 4096)]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]

private theorem copy_steps (s : MachineState) (pc : s.pc = 0x10bc) (base : Bases s) :
    Steps image s 6 6 (leafPacket.res.toState s) :=
  path_steps leafPacket trivial (fixedHashBases_entry _ _ pc base.src base.dst base.zero)

set_option maxHeartbeats 800000 in
private theorem leaf_hash_frame (s : MachineState) (w0 w1 : Word) (l : Nat) (hl : l ≤ 22) (ends : Fin l → Node129)
    (source : s.getReg .x10 = 0x4000) (len : s.getReg .x11 = 384)
    (words : ∀ i : Fin 48, s.getMem (BitVec.ofNat 64 (0x4000 + 8 * i.val)) =
      if h0 : i.val = 0 then w0
      else if h1 : i.val = 1 then w1
      else if h : i.val < 2 + 2 * l then
        let c : Fin l := ⟨(i.val - 2) / 2, by omega⟩
        if (i.val - 2) % 2 = 0 then (ends c).1 else (ends c).2.1
      else if i.val = 46 then wotsTopMask ends
      else 0) :
    hashInput s = qBlock6 l hl w0 w1 ends := by
  rw [hashInput_words s 0x4000 5 source len (by decide) (by decide)]
  unfold qBlock6 packWords
  refine congrArg (fun sum => (⟨5, BitVec.ofNat 3072 sum⟩ : Query)) ?_
  exact Finset.sum_congr rfl fun i _ => congrArg (fun w : Word => w.toNat * 2 ^ (64 * i.val)) (words i)

private theorem copy_packet (s : MachineState) (leaf : Nat) (hl : leaf < 384)
    (hreg : s.getReg .x9 = BitVec.ofNat 64 leaf) (ends : Fin 22 → Node129)
    (data : ∀ c : Fin 22, arrayNode s 0x4010 c.val = node129To128 (ends c))
    (mask : s.getReg .x24 = wotsTopMask ends)
    (z1 : s.getMem 0x4008 = 0) (z47 : s.getMem 0x4178 = 0) :
    hashInput (leafPacket.res.toState s) =
      reqWotsCompress 22 (by decide) 3 leaf 0 ends := by
  let t := leafPacket.res.toState s
  apply leaf_hash_frame t (w0WotsCompress 3 leaf) 0 22 (by decide) ends rfl rfl
  intro i
  have word0 : t.getMem 0x4000 = w0WotsCompress 3 leaf := by
    change (s.getReg .x9 <<< 12) ||| (0x31c : Word) = _
    rw [hreg, BitVec.or_comm, compress_header _ hl]
  have copied (j : Fin 44) : t.getMem (BitVec.ofNat 64 (0x4010 + 8 * j.val)) =
      if j.val % 2 = 0 then (arrayNode s 0x4010 (j.val / 2)).1
      else (arrayNode s 0x4010 (j.val / 2)).2 := by
    fin_cases j <;> rfl
  split
  · rename_i h
    rw [h]
    exact word0
  split
  · rename_i h
    rw [h]
    exact z1
  split
  · rename_i h₀ h₁ h
    let j : Fin 44 := ⟨i.val - 2, by omega⟩
    have addr : 0x4000 + 8 * i.val = 0x4010 + 8 * j.val := by dsimp [j]; omega
    rw [addr, copied]
    let c : Fin 22 := ⟨j.val / 2, by have := j.isLt; omega⟩
    have lo : (arrayNode s 0x4010 (j.val / 2)).1 = (ends c).1 := congrArg Prod.fst (data c)
    have hi : (arrayNode s 0x4010 (j.val / 2)).2 = (ends c).2.1 := congrArg Prod.snd (data c)
    change (if j.val % 2 = 0 then _ else _) = (if j.val % 2 = 0 then (ends c).1 else (ends c).2.1)
    rw [lo, hi]
  · rename_i _ _ h
    split
    · rename_i hi
      rw [hi]
      exact mask
    · rename_i hi
      rw [show i.val = 47 by omega]
      exact z47

private theorem copy_treeFrame (s : MachineState) (a : Word) (ha : a.toNat < 0x2000) :
    (leafPacket.res.toState s).getMem a = s.getMem a :=
  result_frame_outside_constants _ _ 0x2000 0x4200 a (Or.inl ha) (by decide)

private theorem saveLeaf_obligs (s : MachineState) (leaf : Nat) (hl : leaf < 384)
    (reg : s.getReg .x9 = BitVec.ofNat 64 leaf) :
    saveLeaf.res.obligs s := by
  have h₀ : (s.getReg .x9 <<< 4) + 0x20 = treeBase leaf := by
    rw [reg]
    exact slot_addr _ _
  have h₁ : (s.getReg .x9 <<< 4) + 0x28 = treeBase leaf + 8 := by
    rw [← h₀, BitVec.add_assoc]
    rfl
  have ok := slot_valid 0x20 leaf (by decide)
    (by have sz : MEMORY_BYTES = 16777216 := rfl; omega)
  change accessValid ((s.getReg .x9 <<< 4) + 0x28) 8 = true ∧
      accessValid ((s.getReg .x9 <<< 4) + 0x20) 8 = true
  rw [h₀, h₁]
  exact ⟨ok.2, ok.1⟩

private theorem saveLeaf_write (s : MachineState) (leaf : Nat) (a : Word)
    (reg : s.getReg .x9 = BitVec.ofNat 64 leaf) :
    (saveLeaf.res.toState s).getMem a = writeNode s (treeBase leaf) (nodeAt s 0x2200) a := by
  have h₀ : (s.getReg .x9 <<< 4) + 0x20 = treeBase leaf := by
    rw [reg]
    exact slot_addr _ _
  have h₁ : (s.getReg .x9 <<< 4) + 0x28 = treeBase leaf + 8 := by
    rw [← h₀, BitVec.add_assoc]
    rfl
  change (if a = (s.getReg .x9 <<< 4) + 0x28 then s.getMem 0x2208
      else if a = (s.getReg .x9 <<< 4) + 0x20 then s.getMem 0x2200 else s.getMem a) = _
  rw [h₀, h₁]
  rfl

private structure LeafHead (s : MachineState) (leaf : Nat) (seed : Node) : Prop where
  pc : s.pc = 0x1018
  regs : LeafRegs s leaf seed
  zeros : Zeros s

private theorem leaf_run (answer : Tape) (i : Nat) {s : MachineState} {leaf : Nat}
    {seed : Node} (state : LeafHead s leaf seed) (hl : leaf < 384) :
    ∃ t, Trace image answer i s 14497 145824 1018 1013 t ∧ LeafHead t (leaf + 1) seed ∧
      ∀ j, j < 384 → arrayNode t 0x20 j =
        if j = leaf then leafOn answer i leaf seed else arrayNode s 0x20 j := by
  let next := leafBranch.res.toState s
  have check : Steps image s 1 1 next :=
    block_steps leafBranch (codeAt_drop 0x1018 6 rfl (by decide)) trivial (entry _ state.pc)
  have go : next.pc = 0x101c := by
    change (if !BitVec.ult (s.getReg .x9) (s.getReg .x18) then (0x10fc : Word) else 0x101c) = _
    rw [state.regs.leafReg, state.regs.leafLimit]
    change (if !BitVec.ult (BitVec.ofNat 64 leaf) (BitVec.ofNat 64 384) then (0x10fc : Word) else 0x101c) = _
    rw [wordUlt (lt_trans hl (by decide)) (by decide)]
    simp [hl]
  let first := startLeaf.res.toState next
  have prep : Steps image next 3 3 first := path_steps startLeaf trivial (entry _ go)
  have head : ChainHead first leaf 0 seed (maskOn answer i leaf seed 0) :=
    ⟨rfl, ⟨⟨⟨state.regs.bases.src, state.regs.bases.dst, state.regs.bases.zero⟩, state.regs.leafReg,
      state.regs.leafLimit, state.regs.treeBase, state.regs.seedRegs⟩, rfl, rfl, rfl⟩,
      ⟨state.zeros.r1, state.zeros.r4, state.zeros.r5, state.zeros.r7, state.zeros.l1, state.zeros.l47⟩⟩
  obtain ⟨ends, chains, done, endTable, treeFrame⟩ := chain_batch answer i leaf seed hl first head 22 (by decide)
  let b := chainBranch.res.toState ends
  have endBranch : Steps image ends 1 1 b :=
    block_steps chainBranch (codeAt_drop 0x1028 10 rfl (by decide)) trivial (entry _ done.pc)
  have takeBranch : b.pc = 0x10bc := by
    change (if !BitVec.ult (ends.getReg .x22) (ends.getReg .x23) then (0x10bc : Word) else 0x102c) = _
    rw [done.regs.chain, done.regs.chainLimit]
    rfl
  let call := leafPacket.res.toState b
  have copy : Steps image b 6 6 call := copy_steps b takeBranch ⟨done.regs.leaf.bases.src, done.regs.leaf.bases.dst, done.regs.leaf.bases.zero⟩
  let q := reqWotsCompress 22 (by decide) 3 leaf 0 (fun c => endsOn answer i leaf seed c.val)
  have packet : hashInput call = q := by
    apply copy_packet b leaf hl done.regs.leaf.leafReg _ _ done.regs.maskReg done.zeros.l1 done.zeros.l47
    intro c
    change arrayNode ends 0x4010 c.val = _
    rw [endTable _ c.isLt, if_pos c.isLt]
  let after := writeHash call (answer (i + 1012) q)
  have hashCall : Trace image answer (i + 1012) call 1 780 6 1 after :=
    Trace.oneHash (path_ecall leafPacket trivial rfl) rfl
      (by
        unfold hashArgumentsValid
        rw [show call.getReg .x10 = 0x4000 by rfl,show call.getReg .x11 = 384 by rfl,
          show call.getReg .x12 = 0x2200 by rfl]
        decide)
      packet (by change 5 < 6; decide)
  have val : nodeAt after 0x2200 = leafOn answer i leaf seed := by
    change (after.getMem 0x2200, after.getMem 0x2208) = _
    rw [writeHash_words call (answer (i + 1012) q) 0x2200 rfl 0x2200,
      writeHash_words call (answer (i + 1012) q) 0x2200 rfl 0x2208]
    rfl
  let t := saveLeaf.res.toState after
  have hleaf : after.getReg .x9 = BitVec.ofNat 64 leaf := done.regs.leaf.leafReg
  have hbase : after.getReg .x8 = 0x20 := done.regs.leaf.treeBase
  have save : Steps image after 9 9 t :=
    path_steps saveLeaf (saveLeaf_obligs after leaf hl hleaf) (pin_entry (pin_entry (entry _ rfl) hbase) (show after.getReg .x12 = 0x2200 from rfl))
  have save_scratch (a : Word) (ha : 0x2000 ≤ a.toNat) : t.getMem a = after.getMem a := by
    rw [saveLeaf_write after leaf a hleaf]
    have hb : (treeBase leaf).toNat = 0x20 + 16 * leaf := slot_low _ _ (tree_bound leaf hl)
    exact writeNode_outside _ _ _ _ (Or.inr (by rw [hb]; omega))
      (by rw [hb]; exact lt_trans (tree_bound leaf hl) (by decide))
  have leafZeros : Zeros t :=
    ⟨by rw [save_scratch 0x2008 (by decide), below_answer call _ 0x2008 rfl (by decide)]; exact done.zeros.r1,
     by rw [save_scratch 0x2020 (by decide), below_answer call _ 0x2020 rfl (by decide)]; exact done.zeros.r4,
     by rw [save_scratch 0x2028 (by decide), below_answer call _ 0x2028 rfl (by decide)]; exact done.zeros.r5,
     by rw [save_scratch 0x2038 (by decide), below_answer call _ 0x2038 rfl (by decide)]; exact done.zeros.r7,
     by rw [save_scratch 0x4008 (by decide), above_answer call _ 0x4008 rfl (by decide)]; exact done.zeros.l1,
     by rw [save_scratch 0x4178 (by decide), above_answer call _ 0x4178 rfl (by decide)]; exact done.zeros.l47⟩
  have beforeHash : Trace image answer i s 14487 145035 1012 1012 call :=
    Trace.ordinary (check.trans prep) (chains.trans (.ofSteps (endBranch.trans copy)))
  refine ⟨t, (beforeHash.trans (hashCall.trans (.ofSteps save))).costs (by decide) (by decide)
    (by decide) (by decide), ?_, ?_⟩
  · refine ⟨rfl, ⟨⟨rfl, rfl, rfl⟩, ?_, done.regs.leaf.leafLimit, rfl, done.regs.leaf.seedRegs⟩, leafZeros⟩
    change after.getReg .x9 + BitVec.ofNat 64 1 = _
    rw [hleaf, ofNat64_add]
  · have mem (a : Word) (ha : a.toNat < 0x2000) :
        t.getMem a = writeNode s (treeBase leaf) (leafOn answer i leaf seed) a := by
      rw [saveLeaf_write after leaf a hleaf, val]
      have h := copy_treeFrame b a ha
      unfold writeNode
      rw [below_answer call (answer (i + 1012) q) a rfl (by omega), h]
      change (if a = treeBase leaf + 8 then (leafOn answer i leaf seed).2
        else if a = treeBase leaf then (leafOn answer i leaf seed).1 else ends.getMem a) = _
      rw [treeFrame a ha]
      rfl
    intro j hj
    exact arrayNode_store (tree_bound leaf hl) (tree_bound j hj)
      (mem _ (tree_low j hj)) (mem _ (tree_high j hj))

private theorem leaf_loop (answer : Tape) (seed : Node) (n leaf : Nat)
    (bound : leaf + n ≤ 384) (s : MachineState) (state : LeafHead s leaf seed) :
    ∃ t, Trace image answer (1013 * leaf) s (14497 * n) (145824 * n)
        (1018 * n) (1013 * n) t ∧ LeafHead t (leaf + n) seed ∧
      ∀ j, j < 384 → arrayNode t 0x20 j =
        if leaf ≤ j ∧ j < leaf + n then leafOn answer (1013 * j) j seed else arrayNode s 0x20 j := by
  induction n generalizing leaf s with
  | zero =>
    exact ⟨s, .empty _ _, state, fun j _ => (if_neg (by omega)).symm⟩
  | succ n ih =>
    obtain ⟨m, part, next, updated⟩ := leaf_run answer (1013 * leaf) state (by omega)
    obtain ⟨t, rest, done, table⟩ := ih (leaf + 1) (by omega) m next
    have rr : Trace image answer (1013 * leaf + 1013) m (14497 * n) (145824 * n) (1018 * n) (1013 * n) t := by convert rest using 1; omega
    refine ⟨t, (part.trans rr).costs (by omega) (by omega) (by omega) (by omega), ?_, ?_⟩
    · convert done using 1; omega
    · intro j hj
      rw [table j hj, updated j hj]
      by_cases last : leaf + 1 ≤ j ∧ j < leaf + 1 + n
      · rw [if_pos last, if_pos (by omega)]
      · rw [if_neg last]
        by_cases same : j = leaf
        · subst j
          simp [show leaf < leaf + (n + 1) by omega]
        · rw [if_neg same, if_neg (by omega)]


shrincs_block beginTree := pathRun {} image 0x1100 4 0x1018 (pin (pin SymState.init .x9 384) .x18 384)
shrincs_block levelTest := pathRun {} image 0x1104 2 0x1100 SymState.init
shrincs_block levelBranch := symRunAux {} (Images.keygenCode.drop 65) 0x1104 1 SymState.init
shrincs_block beginLevel := pathRun {} image 0x110c 3 0x1108 SymState.init
shrincs_block parentBranch := symRunAux {} (Images.keygenCode.drop 67) 0x110c 1 SymState.init

private def treeEntry : SymState := pin fixedHashBases .x8 0x20
shrincs_block treeRequest := pathRun {noAlias := true} image 0 24 0x1110 treeEntry
shrincs_block treeAnswer := pathRun {} image 0x110c 9 0x1158 (pin (pin SymState.init .x8 0x20) .x12 0x2200)
shrincs_block oddTest := pathRun {} image 0x117c 2 0x1178 SymState.init
shrincs_block oddBranch := symRunAux {} (Images.keygenCode.drop 95) 0x117c 1 SymState.init
private def oddEntry : SymState := pin (pin (pin SymState.init .x8 0x20) .x18 3) .x22 1
shrincs_block promoteOdd := pathRun {} image 0x1190 10 0x1180 oddEntry
shrincs_block advanceLevel := pathRun {} image 0x1100 5 0x1190 SymState.init
shrincs_block returnRoot := pathRun {} image 0 8 0x119c (pin SymState.init .x8 0x20)

/-- The two request words that the tree-node request no longer stores. -/
private structure TreeZeros (s : MachineState) : Prop where
  t1 : s.getMem 0x2008 = 0
  t7 : s.getMem 0x2038 = 0

private structure TreeRegs (s : MachineState) (height count : Nat) : Prop where
  bases : Bases s
  base : s.getReg .x8 = 0x20
  heightReg : s.getReg .x9 = BitVec.ofNat 64 height
  countReg : s.getReg .x22 = BitVec.ofNat 64 (count / 2)
  fullCount : s.getReg .x18 = BitVec.ofNat 64 count

private structure TreeHead (s : MachineState) (height j count : Nat) : Prop where
  pc : s.pc = 0x110c
  regs : TreeRegs s height count
  parentReg : s.getReg .x19 = BitVec.ofNat 64 j
  zeros : TreeZeros s

private theorem xmss_header (height j : Nat) (hh : height < 16) (hj : j < 192) :
    (0x320 : Word) ||| (BitVec.ofNat 64 height <<< 12) ||| (BitVec.ofNat 64 j <<< 16) =
      w0XmssNode 3 height j := by
  change (BitVec.ofNat 64 0x320 ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0XmssNode
  rw [Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt (by omega : j < 4096)]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]

private theorem child_addr (j offset : Nat) :
    ((BitVec.ofNat 64 j <<< 5) + BitVec.ofNat 64 (0x20 + offset)) =
      BitVec.ofNat 64 (0x20 + 32 * j + offset) := by
  rw [wordShl, ofNat64_add]
  congr 1
  omega

private theorem treeRequest_obligs {s : MachineState} {j : Nat}
    (parent : s.getReg .x19 = BitVec.ofNat 64 j) (hj : j < 192) :
    treeRequest.res.obligs s := by
  have addr (o : Nat) :
      (s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x20 + o) =
        BitVec.ofNat 64 (0x20 + 32 * j + o) := by
    rw [parent]
    exact child_addr _ _
  have ok (o : Nat) (ho : o ≤ 24) (hm : o % 8 = 0) :
      accessValid ((s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x20 + o)) 8 = true := by
    rw [addr]
    apply validDword
    · have sz : MEMORY_BYTES = 16777216 := rfl
      omega
    · omega
  have ne (o low : Nat) (ho : o ≤ 24) (hl : 0x2000 ≤ low ∧ low < 2 ^ 64) :
      ((s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x20 + o)) ≠ BitVec.ofNat 64 low := by
    rw [addr]
    exact ofNat64_ne (by omega) (by omega) (by omega)
  simp only [treeRequest.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  repeat' apply And.intro
  · exact ne 24 0x2000 (by decide) (by decide)
  · exact ne 24 0x2010 (by decide) (by decide)
  · exact ne 24 0x2018 (by decide) (by decide)
  · exact ne 24 0x2020 (by decide) (by decide)
  · exact ok 24 (by decide) (by decide)
  · exact ne 16 0x2000 (by decide) (by decide)
  · exact ne 16 0x2010 (by decide) (by decide)
  · exact ne 16 0x2018 (by decide) (by decide)
  · exact ok 16 (by decide) (by decide)
  · exact ne 8 0x2000 (by decide) (by decide)
  · exact ne 8 0x2010 (by decide) (by decide)
  · exact ok 8 (by decide) (by decide)
  · exact ne 0 0x2000 (by decide) (by decide)
  · exact ok 0 (by decide) (by decide)

private theorem child_read (s : MachineState) (j : Nat) :
    let a := s.getReg .x19 <<< 5
    s.getReg .x19 = BitVec.ofNat 64 j →
    (s.getMem (a + 0x20), s.getMem (a + 0x28)) = arrayNode s 0x20 (2 * j) ∧
    (s.getMem (a + 0x30), s.getMem (a + 0x38)) = arrayNode s 0x20 (2 * j + 1) := by
  intro a reg
  have e0 : a + 0x20 = treeBase (2 * j) := by
    change (s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x20 + 0) = _
    rw [reg, child_addr]
    unfold treeBase
    congr 1
    omega
  have e1 : a + 0x28 = treeBase (2 * j) + 8 := by
    rw [← e0, BitVec.add_assoc]
    rfl
  have e2 : a + 0x30 = treeBase (2 * j + 1) := by
    change (s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x20 + 16) = _
    rw [reg, child_addr]
    unfold treeBase
    congr 1
    omega
  have e3 : a + 0x38 = treeBase (2 * j + 1) + 8 := by
    rw [← e2, BitVec.add_assoc]
    rfl
  rw [e0, e1, e2, e3]
  exact ⟨rfl, rfl⟩

private theorem tree_packet {s : MachineState} {height j count : Nat}
    (regs : TreeRegs s height count) (parent : s.getReg .x19 = BitVec.ofNat 64 j)
    (zeros : TreeZeros s)
    (hh : height < 16) (hj : j < 192) :
    hashInput (treeRequest.res.toState s) =
      reqXmssNode 3 height j 0 (arrayNode s 0x20 (2 * j)) (arrayNode s 0x20 (2 * j + 1)) := by
  let t := treeRequest.res.toState s
  rw [hashInput_block1 t rfl rfl]
  let a := s.getReg .x19 <<< 5
  change qBlock1 (((s.getReg .x9 <<< 12) ||| (0x320 : Word)) ||| (s.getReg .x19 <<< 16))
    (s.getMem 0x2008) (s.getMem (a + 0x20)) (s.getMem (a + 0x28))
    (s.getMem (a + 0x30)) (s.getMem (a + 0x38)) 0 (s.getMem 0x2038) = _
  rw [zeros.t1, zeros.t7]
  obtain ⟨lo, hi⟩ := child_read s j parent
  rw [show s.getMem (a + 0x20) = _ from congrArg Prod.fst lo,
    show s.getMem (a + 0x28) = _ from congrArg Prod.snd lo,
    show s.getMem (a + 0x30) = _ from congrArg Prod.fst hi,
    show s.getMem (a + 0x38) = _ from congrArg Prod.snd hi,
    regs.heightReg, parent, BitVec.or_comm (BitVec.ofNat 64 height <<< 12) (0x320 : Word),
    xmss_header _ _ hh hj]
  rfl

private theorem treeAnswer_store {s : MachineState} {j : Nat}
    (small : j < 192) (reg : s.getReg .x19 = BitVec.ofNat 64 j) :
    treeAnswer.res.obligs s ∧
      ∀ a, (treeAnswer.res.toState s).getMem a = writeNode s (treeBase j) (nodeAt s 0x2200) a := by
  have lo : (s.getReg .x19 <<< 4) + 0x20 = treeBase j := by
    rw [reg]
    exact slot_addr _ _
  have hi : (s.getReg .x19 <<< 4) + 0x28 = treeBase j + 8 := by
    rw [← lo, BitVec.add_assoc]
    rfl
  have ok := slot_valid 0x20 j (by decide)
    (by have sz : MEMORY_BYTES = 16777216 := rfl; omega)
  constructor
  · change accessValid ((s.getReg .x19 <<< 4) + 0x28) 8 = true ∧
      accessValid ((s.getReg .x19 <<< 4) + 0x20) 8 = true
    rw [lo, hi]
    exact ⟨ok.2, ok.1⟩
  · intro a
    change (if a = (s.getReg .x19 <<< 4) + 0x28 then s.getMem 0x2208
      else if a = (s.getReg .x19 <<< 4) + 0x20 then s.getMem 0x2200 else s.getMem a) = _
    rw [lo, hi]
    rfl

private def foldValue (answer : Tape) (i height : Nat) (s : MachineState) (j : Nat) : Node :=
  loNode (answer (i + j) (reqXmssNode 3 height j 0
    (arrayNode s 0x20 (2 * j)) (arrayNode s 0x20 (2 * j + 1))))

private theorem tree_step (answer : Tape) (i : Nat)
    {s : MachineState} {height j count : Nat} (state : TreeHead s height j count)
    (hh : height < 16) (hc : count ≤ 384) (hj : j < count / 2) :
    ∃ t, Trace image answer (i + j) s 27 156 1 1 t ∧ TreeHead t height (j + 1) count ∧
      ∀ k, k < 384 → arrayNode t 0x20 k =
        if k = j then foldValue answer i height s j else arrayNode s 0x20 k := by
  let b := parentBranch.res.toState s
  have go : b.pc = 0x1110 := by
    change (if !BitVec.ult (s.getReg .x19) (s.getReg .x22) then (0x1178 : Word) else 0x1110) = _
    rw [state.parentReg, state.regs.countReg, wordUlt (by omega) (by omega)]
    simp [hj]
  have bregs : TreeRegs b height count :=
    ⟨⟨state.regs.bases.src, state.regs.bases.dst, state.regs.bases.zero⟩, state.regs.base, state.regs.heightReg,
      state.regs.countReg, state.regs.fullCount⟩
  have bparent : b.getReg .x19 = BitVec.ofNat 64 j := state.parentReg
  -- The branch advances the PC while leaving all data used in the request unchanged.
  let call := treeRequest.res.toState b
  let q := reqXmssNode 3 height j 0 (arrayNode s 0x20 (2 * j)) (arrayNode s 0x20 (2 * j + 1))
  let after := writeHash call (answer (i + j) q)
  let t := treeAnswer.res.toState after
  have branch : Steps image s 1 1 b :=
    block_steps parentBranch (codeAt_drop 0x110c 67 rfl (by decide)) trivial (entry _ state.pc)
  have requestPath : Steps image b 17 17 call := path_steps treeRequest (treeRequest_obligs bparent (by omega))
    (pin_entry (fixedHashBases_entry b _ go bregs.bases.src bregs.bases.dst bregs.bases.zero) bregs.base)
  have packet : hashInput call = q := tree_packet bregs bparent ⟨state.zeros.t1, state.zeros.t7⟩ hh (by omega)
  have hashCall : Trace image answer (i + j) call 1 130 1 1 after :=
    Trace.oneHash (path_ecall treeRequest (treeRequest_obligs bparent (by omega)) rfl) rfl
      (hashArguments_fixed call rfl rfl rfl) packet (by change 0 < 6; decide)
  have hidx : after.getReg .x19 = BitVec.ofNat 64 j := state.parentReg
  obtain ⟨valid, write⟩ := treeAnswer_store (by omega : j < 192) hidx
  have suffix : Steps image after 8 8 t :=
    path_steps treeAnswer valid (pin_entry (pin_entry (entry _ rfl) (show after.getReg .x8 = 0x20 from rfl))
      (show after.getReg .x12 = 0x2200 from rfl))
  have tree_scratch (a : Word) (ha : 0x2000 ≤ a.toNat) : t.getMem a = after.getMem a := by
    rw [write a]
    have hb : (treeBase j).toNat = 0x20 + 16 * j := slot_low _ _ (tree_bound j (by omega))
    exact writeNode_outside _ _ _ _ (Or.inr (by rw [hb]; omega))
      (by rw [hb]; exact lt_trans (tree_bound j (by omega)) (by decide))
  have treeZeros : TreeZeros t :=
    ⟨by rw [tree_scratch 0x2008 (by decide), below_answer call _ 0x2008 rfl (by decide)]; exact state.zeros.t1,
     by rw [tree_scratch 0x2038 (by decide), below_answer call _ 0x2038 rfl (by decide)]; exact state.zeros.t7⟩
  refine ⟨t, Trace.ordinary (branch.trans requestPath) (hashCall.trans (.ofSteps suffix)),
    ⟨rfl, ⟨⟨rfl, rfl, rfl⟩, rfl, state.regs.heightReg, state.regs.countReg, state.regs.fullCount⟩, ?_, treeZeros⟩, ?_⟩
  · change after.getReg .x19 + BitVec.ofNat 64 1 = _
    rw [hidx, ofNat64_add]
  · have node : nodeAt after 0x2200 = foldValue answer i height s j := by
      change (after.getMem 0x2200, after.getMem 0x2208) = _
      rw [writeHash_words call (answer (i + j) q) 0x2200 rfl 0x2200,
        writeHash_words call (answer (i + j) q) 0x2200 rfl 0x2208]
      rfl
    have mem (a : Word) (ha : a.toNat < 0x2000) :
        t.getMem a = writeNode s (treeBase j) (foldValue answer i height s j) a := by
      rw [write a, node]
      unfold writeNode
      rw [below_answer call (answer (i + j) q) a rfl (by omega), result_frame_outside_constants treeRequest.res b 0x2000 0x2040 a (Or.inl ha) (by decide)]
      rfl
    intro k hk
    exact arrayNode_store (tree_bound j (by omega)) (tree_bound k hk)
      (mem _ (tree_low k hk)) (mem _ (tree_high k hk))

private theorem tree_node_loop (answer : Tape) (i height count p : Nat) (s : MachineState)
    (start : TreeHead s height 0 count) (hh : height < 16) (hb : count ≤ 384) (hp : p ≤ count / 2) :
    ∃ t, Trace image answer i s (27 * p) (156 * p) p p t ∧ TreeHead t height p count ∧
      (∀ j < 384, arrayNode t 0x20 j =
        if j < p then foldValue answer i height s j else arrayNode s 0x20 j) := by
  induction p with
  | zero =>
    exact ⟨s, .empty _ _, start, fun j _ => (if_neg (Nat.not_lt_zero j)).symm⟩
  | succ p ih =>
    obtain ⟨m, done, cursor, table⟩ := ih (by omega)
    obtain ⟨t, next, state, mem⟩ := tree_step answer i cursor hh hb (by omega)
    have l : arrayNode m 0x20 (2 * p) = arrayNode s 0x20 (2 * p) :=
      (table _ (by omega)).trans (if_neg (by omega))
    have r : arrayNode m 0x20 (2 * p + 1) = arrayNode s 0x20 (2 * p + 1) :=
      (table _ (by omega)).trans (if_neg (by omega))
    refine ⟨t, (done.trans next).costs (by omega) (by omega) (by omega) (by omega), state, ?_⟩
    intro j hj
    rw [mem j (by omega)]
    by_cases same : j = p
    · subst j
      rw [if_pos rfl, if_pos (by omega)]
      unfold foldValue
      rw [l, r]
    · rw [if_neg same, table j hj]
      have eq : (j < p) ↔ (j < p + 1) := by omega
      simp only [eq]

private structure LevelHead (s : MachineState) (height cnt : Nat) : Prop where
  pc : s.pc = 0x1100
  bases : Bases s
  base : s.getReg .x8 = 0x20
  heightReg : s.getReg .x9 = BitVec.ofNat 64 height
  countReg : s.getReg .x18 = BitVec.ofNat 64 cnt
  zeros : TreeZeros s

private theorem begin_tree (s : MachineState) (seed : Node) (head : LeafHead s 384 seed) :
    let t := beginTree.res.toState s
    Steps image s 2 2 t ∧ LevelHead t 1 384 ∧ ∀ j, arrayNode t 0x20 j = arrayNode s 0x20 j :=
  ⟨path_steps beginTree trivial (pin_entry (pin_entry (entry _ head.pc) head.regs.leafReg) head.regs.leafLimit),
    ⟨rfl, ⟨head.regs.bases.src, head.regs.bases.dst, head.regs.bases.zero⟩, head.regs.treeBase, rfl, rfl, ⟨head.zeros.r1, head.zeros.r7⟩⟩, fun _ => rfl⟩

private theorem count_shift (n : Nat) (hn : n < 4096) :
    BitVec.ofNat 64 n >>> (1 : Nat) = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  have h₁ : n < 2 ^ 64 := lt_trans hn (by decide)
  have h₂ : n / 2 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) h₁
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  change n % 2 ^ 64 / 2 = (n / 2) % 2 ^ 64
  rw [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂]

private theorem begin_level (s : MachineState) (height cnt : Nat) (hc : 1 < cnt) (hb : cnt ≤ 384)
    (cursor : LevelHead s height cnt) :
    ∃ t, Steps image s 3 3 t ∧ TreeHead t height 0 cnt ∧
      ∀ j, arrayNode t 0x20 j = arrayNode s 0x20 j := by
  let a := levelTest.res.toState s
  let b := levelBranch.res.toState a
  let t := beginLevel.res.toState b
  have pre : Steps image s 1 1 a := path_steps levelTest trivial (entry _ cursor.pc)
  have br : Steps image a 1 1 b :=
    block_steps levelBranch (codeAt_drop 0x1104 65 rfl (by decide)) trivial (entry _ rfl)
  have half : BitVec.ofNat 64 (cnt / 2) ≠ 0 := by
    intro h
    have h' := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _)
      (lt_of_le_of_lt hb (by decide)))] at h'
    change cnt / 2 = 0 at h'
    omega
  have go : b.pc = 0x1108 := by
    change (if (s.getReg .x18 >>> (1 : Nat)) == 0 then (0x119c : Word) else 0x1108) = _
    rw [cursor.countReg, count_shift cnt (by omega)]
    simp
    exact half
  have post : Steps image b 1 1 t := path_steps beginLevel trivial (entry _ go)
  have count : t.getReg .x22 = BitVec.ofNat 64 (cnt / 2) := by
    change s.getReg .x18 >>> (1 : Nat) = _
    rw [cursor.countReg]
    exact count_shift cnt (by omega)
  exact ⟨t, pre.trans (br.trans post),
    ⟨rfl, ⟨⟨cursor.bases.src, cursor.bases.dst, cursor.bases.zero⟩, cursor.base, cursor.heightReg, count, cursor.countReg⟩, rfl, ⟨cursor.zeros.t1, cursor.zeros.t7⟩⟩, fun _ => rfl⟩

private theorem parity_word (n : Nat) (hn : n ≤ 384) :
    BitVec.ofNat 64 n &&& (1 : Word) = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  have hb : n < 2 ^ 64 := lt_of_le_of_lt hn (by decide)
  have hp : n % 2 < 2 ^ 64 := lt_trans (Nat.mod_lt n (by decide)) (by decide : 2 < 2 ^ 64)
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hp,
    show (1 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]

private theorem advance_level (s : MachineState) (height cnt : Nat) (hc : 1 < cnt) (hb : cnt ≤ 384)
    (shape : cnt % 2 = 0 ∨ cnt = 3) (cursor : TreeHead s height (cnt / 2) cnt) :
    ∃ t, Steps image s (6 + (if cnt = 3 then 4 else 0)) (6 + (if cnt = 3 then 4 else 0)) t ∧
      LevelHead t (height + 1) ((cnt + 1) / 2) ∧
      ∀ j < (cnt + 1) / 2, arrayNode t 0x20 j =
        if j < cnt / 2 then arrayNode s 0x20 j else arrayNode s 0x20 (2 * j) := by
  let a := parentBranch.res.toState s
  let b := oddTest.res.toState a
  let m := oddBranch.res.toState b
  have br : Steps image s 1 1 a :=
    block_steps parentBranch (codeAt_drop 0x110c 67 rfl (by decide)) trivial (entry _ cursor.pc)
  have go : a.pc = 0x1178 := by
    change (if !BitVec.ult (s.getReg .x19) (s.getReg .x22) then (0x1178 : Word) else 0x1110) = _
    rw [cursor.parentReg, cursor.regs.countReg]
    simp [BitVec.ult]
  have tst : Steps image a 1 1 b := path_steps oddTest trivial (entry _ go)
  have chk : Steps image b 1 1 m :=
    block_steps oddBranch (codeAt_drop 0x117c 95 rfl (by decide)) trivial (entry _ rfl)
  have test : m.pc = if cnt % 2 = 0 then 0x1190 else 0x1180 := by
    change (if (s.getReg .x18 &&& (1 : Word)) == 0 then (0x1190 : Word) else 0x1180) = _
    rw [cursor.regs.fullCount, parity_word _ hb]
    by_cases h : cnt % 2 = 0
    · rw [h]; rfl
    · have h₁ : cnt % 2 = 1 := by omega
      rw [h₁]; rfl
  have next (z : MachineState) (hpc : z.pc = 0x1190) (bases : Bases z)
      (base : z.getReg .x8 = 0x20) (heightReg : z.getReg .x9 = BitVec.ofNat 64 height)
      (countReg : z.getReg .x18 = BitVec.ofNat 64 cnt)
      (pairsReg : z.getReg .x22 = BitVec.ofNat 64 (cnt / 2)) (zeros : TreeZeros z) :
      Steps image z 3 3 (advanceLevel.res.toState z) ∧
        LevelHead (advanceLevel.res.toState z) (height + 1) ((cnt + 1) / 2) := by
    refine ⟨path_steps advanceLevel trivial (entry _ hpc), rfl, ⟨bases.src, bases.dst, bases.zero⟩, base, ?_, ?_,
      ⟨zeros.t1, zeros.t7⟩⟩
    · change z.getReg .x9 + BitVec.ofNat 64 1 = _
      rw [heightReg, ofNat64_add]
    · change z.getReg .x18 - z.getReg .x22 = BitVec.ofNat 64 ((cnt + 1) / 2)
      rw [countReg, pairsReg]
      have halves : BitVec.ofNat 64 cnt =
          BitVec.ofNat 64 ((cnt + 1) / 2) + BitVec.ofNat 64 (cnt / 2) := by
        rw [ofNat64_add]
        congr 1
        omega
      rw [halves]
      simp
  rcases shape with even | three
  · have ne : cnt ≠ 3 := by omega
    obtain ⟨adv, hd⟩ := next m (test.trans (if_pos even)) ⟨cursor.regs.bases.src, cursor.regs.bases.dst, cursor.regs.bases.zero⟩ cursor.regs.base
      cursor.regs.heightReg cursor.regs.fullCount cursor.regs.countReg ⟨cursor.zeros.t1, cursor.zeros.t7⟩
    simp only [if_neg ne, Nat.add_zero]
    refine ⟨_, br.trans (tst.trans (chk.trans adv)), hd, ?_⟩
    intro j hj
    exact (if_pos (by omega : j < cnt / 2)).symm
  · subst cnt
    let z := promoteOdd.res.toState m
    have cp : Steps image m 4 4 z := path_steps promoteOdd trivial
      (pin_entry (pin_entry (pin_entry (entry _ (test.trans (if_neg (by decide)))) cursor.regs.base)
        cursor.regs.fullCount) cursor.regs.countReg)
    obtain ⟨adv, hd⟩ := next z rfl ⟨cursor.regs.bases.src, cursor.regs.bases.dst, cursor.regs.bases.zero⟩ rfl cursor.regs.heightReg rfl rfl
      ⟨cursor.zeros.t1, cursor.zeros.t7⟩
    refine ⟨_, br.trans (tst.trans (chk.trans (cp.trans adv))), hd, ?_⟩
    intro j hj
    have cases : j = 0 ∨ j = 1 := by omega
    rcases cases with rfl | rfl <;> rfl

private def activeCount (remaining : Nat) : Nat := xmssLevelCount 384 (9 - remaining)

private theorem activeCount_step (n : Nat) (hn : n < 9) :
    activeCount n = (activeCount (n + 1) + 1) / 2 := by
  unfold activeCount
  rw [show 9 - n = (9 - (n + 1)) + 1 by omega, xmssLevelCount_succ_right]

private theorem activeCount_shape (n : Nat) (hn : n < 9) :
    let c := activeCount (n + 1)
    1 < c ∧ c ≤ 384 ∧ (c % 2 = 0 ∨ c = 3) := by
  interval_cases n <;> decide

private def treeCost (per : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => per * (activeCount (n + 1) / 2) + 9 + (if activeCount (n + 1) = 3 then 4 else 0) + treeCost per n

private def refTree (h : Hash) (seed : Node) : Nat → Nat → Node :=
  xmssNodeF h seed layer 0

private theorem tree_levels (answer : Tape) (i n : Nat) (hn : n ≤ 9) (s : MachineState)
    (seed : Node) (cursor : LevelHead s (10 - n) (activeCount n))
    (table : ∀ h : Hash, answer = (fun _ => h) →
      ∀ j < activeCount n, arrayNode s 0x20 j = refTree h seed (9 - n) j) :
    ∃ t, Trace image answer i s (treeCost 27 n) (treeCost 156 n)
      (activeCount n - 1) (activeCount n - 1) t ∧ LevelHead t 10 1 ∧
      (∀ h : Hash, answer = (fun _ => h) → arrayNode t 0x20 0 = refTree h seed 9 0) := by
  induction n generalizing i s with
  | zero => exact ⟨s, .empty _ _, cursor, fun h ha => table h ha 0 (by decide)⟩
  | succ n ih =>
    let cnt := activeCount (n + 1)
    let pairs := cnt / 2
    obtain ⟨hc, hb, shape⟩ := activeCount_shape n (by omega)
    have count_next : activeCount n = (cnt + 1) / 2 := activeCount_step n (by omega)
    let height := 10 - (n + 1)
    obtain ⟨first, prep, begin, mem⟩ := begin_level s height cnt hc hb cursor
    obtain ⟨mid, nodes, used, folded⟩ := tree_node_loop answer i height cnt pairs first begin
      (by dsimp [height]; omega) hb (Nat.le_refl _)
    obtain ⟨last, advance, next, updated⟩ := advance_level mid height cnt hc hb shape used
    have ht : 9 - n = (9 - (n + 1)) + 1 := by omega
    have he : height = (9 - (n + 1)) + 1 := by dsimp [height]; omega
    have nextHead : LevelHead last (10 - n) (activeCount n) := by
      rw [show 10 - n = height + 1 by dsimp [height]; omega, count_next]
      exact next
    have nextTable (h : Hash) (ha : answer = fun _ => h) (j : Nat) (hj : j < activeCount n) :
        arrayNode last 0x20 j = refTree h seed (9 - n) j := by
      have hj' : j < (cnt + 1) / 2 := count_next ▸ hj
      have lj : 2 * j < cnt := by omega
      have hbranch : j < pairs ↔ 2 * j + 1 < cnt := by dsimp [pairs]; omega
      rw [updated j hj', ht]
      change _ = if 2 * j + 1 < cnt then
        loNode (h (reqXmssNode 3 ((9 - (n + 1)) + 1) j 0
          (refTree h seed (9 - (n + 1)) (2 * j)) (refTree h seed (9 - (n + 1)) (2 * j + 1))))
        else refTree h seed (9 - (n + 1)) (2 * j)
      have jc : j < 384 := by omega
      by_cases paired : j < pairs
      · rw [if_pos paired, if_pos (hbranch.mp paired), folded j jc, if_pos paired]
        unfold foldValue
        rw [ha, mem, mem, table h ha (2 * j) lj, table h ha (2 * j + 1) (hbranch.mp paired), he]
      · rw [if_neg paired, if_neg (mt hbranch.mpr paired), folded _ (by omega),
          if_neg (by omega : ¬ 2 * j < pairs), mem]
        exact table h ha (2 * j) lj
    obtain ⟨t, rest, done, root⟩ := ih (i + pairs) (by omega) last nextHead nextTable
    have path := Trace.ordinary prep (nodes.trans (Trace.ordinary advance rest))
    have counts : pairs + (activeCount n - 1) = cnt - 1 := by dsimp [pairs]; omega
    refine ⟨t, path.costs ?_ ?_ counts counts, done, root⟩
    · change treeCost 27 n + (6 + (if cnt = 3 then 4 else 0)) + 27 * pairs + 3 =
        27 * pairs + 9 + (if cnt = 3 then 4 else 0) + treeCost 27 n
      omega
    · change 3 + (156 * pairs + (6 + (if cnt = 3 then 4 else 0) + treeCost 156 n)) =
        156 * pairs + 9 + (if cnt = 3 then 4 else 0) + treeCost 156 n
      omega
private theorem unpackNode_inj : Function.Injective unpackNode16 := by
  intro a b eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 64
  · have e := congrArg (fun n : Node => n.1.getLsbD i) eq
    simpa only [unpackNode16, BitVec.getLsbD_extractLsb', h, decide_true, Bool.true_and,
      Nat.zero_add] using e
  · have hn : i - 64 < 64 := by omega
    have sum : 64 + (i - 64) = i := by omega
    have e := congrArg (fun n : Node => n.2.getLsbD (i - 64)) eq
    simpa only [unpackNode16, BitVec.getLsbD_extractLsb', hn, decide_true, Bool.true_and, sum] using e

private theorem returnRoot_output (s : MachineState) :
    readOutput Images.submission.sizes Images.submission.layout .keygen (returnRoot.res.toState s) =
      packNode16 (arrayNode s 0x20 0) := by
  let t := returnRoot.res.toState s
  change readBuffer t 32 16 = _
  apply unpackNode_inj
  rw [unpackNode16_packNode16, readBuffer_packWords t 32 2 (by decide) (by decide)]
  let words : Fin 2 → Word := fun j => t.getMem (BitVec.ofNat 64 (32 + 8 * j.val))
  change (unpackWord (packWords 2 words) 0, unpackWord (packWords 2 words) 1) = _
  rw [unpackWord_packWords, unpackWord_packWords]
  rfl

private theorem keygen_trace (answer : Tape) (sk : SecretKey) :
    ∃ k c t, k < 11000000 ∧ c < 63000000 ∧
      Trace image answer 0 (loaded sk) k c 391295 389375 t ∧
      fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = 0 ∧
      (∀ h : Hash, answer = (fun _ => h) →
        readOutput Images.submission.sizes Images.submission.layout .keygen t = v3KeygenF h sk) := by
  let seed := skSeedOf sk
  let s := setup.res.toState (loaded sk)
  have initialLeaf : s.getReg .x9 = 0 := by
    change (loaded sk).getReg .x9 = 0
    simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x2 ≠ .x9), MachineState.getReg_writeBytesAsWords]
    rfl
  have initialZero : s.getReg .x5 = 0 := by
    change (loaded sk).getReg .x5 = 0
    simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x2 ≠ .x5), MachineState.getReg_writeBytesAsWords]
    rfl
  have head : LeafHead s 0 seed := ⟨rfl, ⟨⟨rfl, rfl, initialZero⟩, initialLeaf, rfl, rfl, setup_seed sk⟩,
    ⟨init_mem sk 0x2008 (by decide) (by decide), init_mem sk 0x2020 (by decide) (by decide),
     init_mem sk 0x2028 (by decide) (by decide), init_mem sk 0x2038 (by decide) (by decide),
     init_mem sk 0x4008 (by decide) (by decide), init_mem sk 0x4178 (by decide) (by decide)⟩⟩
  obtain ⟨leaves, trace, done, table⟩ := leaf_loop answer seed 384 0 (by decide) s head
  obtain ⟨prep, cursor, keep⟩ := begin_tree leaves seed done
  let first := beginTree.res.toState leaves
  have initTable (h : Hash) (ha : answer = fun _ => h) (j : Nat) (hj : j < activeCount 9) :
      arrayNode first 0x20 j = refTree h seed (9 - 9) j := by
    change j < 384 at hj
    rw [keep, table j hj, if_pos ⟨by omega, hj⟩, ha]
    exact leafOn_const h _ _ seed
  obtain ⟨rootState, merkle, finished, rootValue⟩ :=
    tree_levels answer 388992 9 (by decide) first seed cursor initTable
  let a := levelTest.res.toState rootState
  let b := levelBranch.res.toState a
  have pre : Steps image rootState 1 1 a := path_steps levelTest trivial (entry _ finished.pc)
  have branch : Steps image a 1 1 b :=
    block_steps levelBranch (codeAt_drop 0x1104 65 rfl (by decide)) trivial (entry _ rfl)
  have go : b.pc = 0x119c := by
    change (if (rootState.getReg .x18 >>> (1 : Nat)) == 0 then (0x119c : Word) else 0x1108) = _
    rw [finished.countReg]
    rfl
  let t := returnRoot.res.toState b
  have finish : Steps image b 2 2 t :=
    path_steps returnRoot trivial (pin_entry (entry _ go) finished.base)
  have path := Trace.ordinary (setup_path sk)
    ((trace.trans (Trace.ordinary prep merkle)).trans
      (Trace.ofSteps (i := 389375) (answer := answer) (pre.trans (branch.trans finish))))
  refine ⟨_, _, t, by decide, by decide, path, path_ecall returnRoot trivial rfl, rfl, rfl, ?_⟩
  intro h ha
  have hv : arrayNode b 0x20 0 = refTree h seed 9 0 := rootValue h ha
  rw [returnRoot_output, hv]
  rfl

theorem keygen_summary (h : Hash) (sk : SecretKey) :
    let p := Images.submission.run .keygen sk
    (evalWithAnswerFn h p).output = some (v3KeygenF h sk) ∧
    (evalWithAnswerFn h p).compressions = 391295 ∧
    hashCalls h p = 389375 ∧ (evalWithAnswerFn h p).cycles < CYCLE_LIMIT := by
  obtain ⟨k, c, t, hk, hc, path, ecall, service, exitCode, result⟩ := keygen_trace (fun _ => h) sk
  let fuel := CYCLE_LIMIT - k - 1
  have steps : fuel + 1 + k = CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT; omega
  have leftover := execute_halt fuel ecall service
  rw [if_pos exitCode] at leftover
  have ev := path.evaluate (fuel + 1)
  rw [steps, leftover] at ev
  have run := result h rfl
  dsimp only
  unfold Submission.run
  simp only [evalWithAnswerFn_bind, Spec.hashCalls_bind]
  change evalWithAnswerFn h (execute (Images.submission.image .keygen) CYCLE_LIMIT
    (initialState Images.submission .keygen sk)) = _ ∧
    Spec.hashCalls h (execute (Images.submission.image .keygen) CYCLE_LIMIT
      (initialState Images.submission .keygen sk)) = _ at ev
  rw [ev.1, ev.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change some (readOutput Images.submission.sizes Images.submission.layout .keygen t) = _
    rw [run]
  · rfl
  · simp [Spec.hashCalls_pure]
  · change c + 1 < CYCLE_LIMIT
    unfold CYCLE_LIMIT
    omega

theorem keygen_output (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (Images.submission.run .keygen sk)).output = some (Spec.v3KeygenF h sk) :=
  (keygen_summary h sk).1

theorem keygen_compressions (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (Images.submission.run .keygen sk)).compressions ≤ Spec.KEYGEN_COMPS :=
  (keygen_summary h sk).2.1.le

theorem keygen_calls (h : Hash) (sk : SecretKey) :
    Spec.KEYGEN_CALLS ≤ Spec.hashCalls h (Images.submission.run .keygen sk) :=
  (keygen_summary h sk).2.2.1.ge

theorem keygen_cycles (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (Images.submission.run .keygen sk)).cycles < CYCLE_LIMIT :=
  (keygen_summary h sk).2.2.2

theorem keygen_queries_bounded (sk : SecretKey) :
    Spec.AllQueriesBounded (Images.submission.run .keygen sk) := by
  unfold Submission.run
  apply Spec.allQueriesBounded_bind _ (fun _ => Spec.allQueriesBounded_pure _)
  apply allQueriesBounded_of_tapes _ 0
  intro answer
  obtain ⟨k, _, _, hk, _, path, ecall, service, _, _⟩ := keygen_trace answer sk
  let fuel := CYCLE_LIMIT - k - 1
  have steps : fuel + 1 + k = CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT; omega
  rw [← steps]
  apply path.boundedOn
  rw [execute_halt fuel ecall service]
  rfl

end ShrincsGolfCandidate.V3.KeygenRefinement
