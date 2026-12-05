import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.KeygenRefinement

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests Digits Spec

set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.keygenImage
private abbrev loaded (sk : SecretKey) := initialState Images.submission .keygen sk
private abbrev layer : Fin 4 := 3

def fixedHashBases : SymState :=
  { SymState.init with regs := (RegFile.init.set .x10 (.c 0x2000)).set .x12 (.c 0x2200) }

theorem fixedHashBases_entry (s : MachineState) (pc : Word)
    (hp : s.pc = pc) (hsrc : s.getReg .x10 = 0x2000) (hdst : s.getReg .x12 = 0x2200) :
    fixedHashBases.toState s pc = s := by
  let σ : SymState := { SymState.init with regs := SymState.init.regs.set .x10 (.c 0x2000) }
  calc
    fixedHashBases.toState s pc = (σ.toState s pc).setReg .x12 0x2200 :=
      (SymState.toState_setReg σ s pc .x12 (.c 0x2200)).symm
    _ = ((SymState.init.toState s pc).setReg .x10 0x2000).setReg .x12 0x2200 :=
      congrArg (fun t => t.setReg .x12 0x2200)
        (SymState.toState_setReg SymState.init s pc .x10 (.c 0x2000)).symm
    _ = s := by
      simp only [← hp, SymState.init_toState, setReg_eq_self _ _ _ hsrc,
        setReg_eq_self _ _ _ hdst]

shrincs_block setup := pathRun {} image 0x1018 8 0x1000 SymState.init
shrincs_block leafBranch := symRunAux {} (Images.keygenCode.drop 6) 0x1018 1 SymState.init
shrincs_block startLeaf := pathRun {} image 0x1024 3 0x101c SymState.init
shrincs_block chainBranch := symRunAux {} (Images.keygenCode.drop 9) 0x1024 1 SymState.init
shrincs_block parityTest := pathRun {} image 0x102c 2 0x1028 SymState.init
shrincs_block parityBranch := symRunAux {} (Images.keygenCode.drop 11) 0x102c 1 SymState.init
shrincs_block prfRequest := pathRun {} image 0 18 0x1030 fixedHashBases
shrincs_block prfAnswer := pathRun {} image 0x109c 10 0x1074 (pin SymState.init .x12 0x2200)
shrincs_block oddStart := pathRun {} image 0x109c 6 0x1088 SymState.init
shrincs_block stepBranch := symRunAux {} (Images.keygenCode.drop 39) 0x109c 1 SymState.init
shrincs_block stepRequest := pathRun {} image 0 20 0x10a0 fixedHashBases
shrincs_block stepAnswer := pathRun {} image 0x109c 8 0x10e8 (pin SymState.init .x12 0x2200)
shrincs_block saveEnd := pathRun {} image 0x1024 8 0x1104 SymState.init

private theorem codeAt_drop (pc : Word) (i : Nat)
    (base : pc.toNat = 0x1000 + 4 * i) (small : i ≤ 150) :
    CodeAt image pc (Images.keygenCode.drop i) := by
  have len : Images.keygenCode.length = 150 := rfl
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

private theorem setup_path (sk : SecretKey) :
    Steps image (loaded sk) 6 6 (setup.res.toState (loaded sk)) :=
  path_steps setup trivial (entry _ (initialState_pc _ _ _))

private structure Bases (s : MachineState) : Prop where
  src : s.getReg .x10 = 0x2000
  dst : s.getReg .x12 = 0x2200

private def regNode (s : MachineState) (lo hi : Reg) : Node :=
  (s.getReg lo, s.getReg hi)

private theorem prf_header (leaf pairIdx : Nat) (hl : leaf < 419) (hp : pairIdx < 11) :
    (0x305 : Word) ||| (BitVec.ofNat 64 leaf <<< 12) ||| (BitVec.ofNat 64 pairIdx <<< 24) =
      w0PrfWots 3 leaf pairIdx := by
  change (BitVec.ofNat 64 0x305 ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0PrfWots
  rw [Nat.mod_eq_of_lt (by omega : leaf < 4096), Nat.mod_eq_of_lt (by omega : pairIdx < 256)]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]

private theorem chain_header (leaf chain step : Nat)
    (hl : leaf < 419) (hc : chain < 22) (hs : step < 42) :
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

private theorem count_shift (n : Nat) (hn : n < 4096) :
    BitVec.ofNat 64 n >>> (1 : Nat) = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  have h₁ : n < 2 ^ 64 := lt_trans hn (by decide)
  have h₂ : n / 2 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) h₁
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  change n % 2 ^ 64 / 2 = (n / 2) % 2 ^ 64
  rw [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂]

private theorem parity_word (n : Nat) (hn : n ≤ 419) :
    BitVec.ofNat 64 n &&& (1 : Word) = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  have hb : n < 2 ^ 64 := lt_of_le_of_lt hn (by decide)
  have hp : n % 2 < 2 ^ 64 := lt_trans (Nat.mod_lt n (by decide)) (by decide : 2 < 2 ^ 64)
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hp,
    show (1 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]

private theorem alt_step_top (ans : BitVec 256) (st : Nat) (hst : st ≤ 419) :
    (ans.extractLsb' 128 64 &&& BitVec.ofNat 64 st) &&& (1 : Word) =
      topBit64 (Requests.stepNode st ans).2.2 := by
  rw [BitVec.and_assoc, parity_word st hst]
  unfold Requests.stepNode
  by_cases hodd : st % 2 = 1
  · rw [if_pos hodd, hodd]
    exact digest_top_word ans
  · have hev : st % 2 = 0 := by omega
    rw [if_neg hodd, hev]
    change ans.extractLsb' 128 64 &&& 0 = 0
    simp

private def endpointBase (c : Nat) : Word := BitVec.ofNat 64 (0x4010 + 16 * c)
private def treeBase (j : Nat) : Word := BitVec.ofNat 64 (0x5000 + 16 * j)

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

private theorem tree_bound (j : Nat) (hj : j < 419) : 0x5000 + 16 * j + 8 < MEMORY_BYTES := by
  have sz : MEMORY_BYTES = 16777216 := rfl
  omega

private theorem tree_low (j : Nat) (hj : j < 419) : 0x5000 ≤ (treeBase j).toNat := by
  rw [treeBase, slot_low _ _ (tree_bound j hj)]
  omega

private theorem tree_high (j : Nat) (hj : j < 419) : 0x5000 ≤ (treeBase j + 8).toNat := by
  rw [treeBase, slot_high _ _ (tree_bound j hj)]
  omega

private structure LeafRegs (s : MachineState) (leaf : Nat) (seed : Node) : Prop where
  bases : Bases s
  leafReg : s.getReg .x9 = BitVec.ofNat 64 leaf
  leafLimit : s.getReg .x18 = 419
  treeBase : s.getReg .x8 = 0x5000
  seedRegs : regNode s .x20 .x21 = seed

private structure ChainRegs (s : MachineState) (leaf ch : Nat) (seed : Node) : Prop where
  leaf : LeafRegs s leaf seed
  chain : s.getReg .x22 = BitVec.ofNat 64 ch
  chainLimit : s.getReg .x23 = 22

private structure ChainHead (s : MachineState) (leaf ch : Nat) (seed : Node) : Prop where
  pc : s.pc = 0x1024
  regs : ChainRegs s leaf ch seed

private def stepNodeRegs (s : MachineState) (node : Node129) : Prop :=
  s.getReg .x25 = node.1 ∧ s.getReg .x26 = node.2.1 ∧ s.getReg .x27 = topBit64 node.2.2

private structure StepHead (s : MachineState) (leaf ch step : Nat) (seed : Node)
    (node : Node129) : Prop where
  pc : s.pc = 0x109c
  regs : ChainRegs s leaf ch seed
  stepReg : s.getReg .x28 = BitVec.ofNat 64 step
  limit : s.getReg .x29 = 42
  data : stepNodeRegs s node

private theorem prf_even_run (answer : Tape) (i : Nat) {s : MachineState} {leaf p : Nat}
    {seed : Node} (head : ChainHead s leaf (2 * p) seed)
    (hl : leaf < 419) (hp : p < 11) :
    ∃ t, Trace image answer i s 28 157 1 1 t ∧
      StepHead t leaf (2 * p) 0 seed
        (node128To129 (loNode (answer i (reqPrfWots 3 leaf p 0 seed)))) ∧
      regNode t .x13 .x14 = hiNode (answer i (reqPrfWots 3 leaf p 0 seed)) ∧
      ∀ a : Word, 0x4010 ≤ a.toNat → t.getMem a = s.getMem a := by
  let b := chainBranch.res.toState s
  let pt := parityTest.res.toState b
  let pb := parityBranch.res.toState pt
  let call := prfRequest.res.toState pb
  let q := reqPrfWots 3 leaf p 0 seed
  let after := writeHash call (answer i q)
  let t := prfAnswer.res.toState after
  have branch : Steps image s 1 1 b :=
    block_steps chainBranch (codeAt_drop 0x1024 9 rfl (by decide)) trivial (entry _ head.pc)
  have go1 : b.pc = 0x1028 := by
    change (if !BitVec.ult (s.getReg .x22) (s.getReg .x23) then (0x1120 : Word) else 0x1028) = _
    rw [head.regs.chain, head.regs.chainLimit]
    change (if !BitVec.ult (BitVec.ofNat 64 (2 * p)) (BitVec.ofNat 64 22) then (0x1120 : Word) else 0x1028) = _
    rw [wordUlt (by omega) (by decide)]
    simp [show 2 * p < 22 by omega]
  have ptest : Steps image b 1 1 pt := path_steps parityTest trivial (entry _ go1)
  have pbr : Steps image pt 1 1 pb :=
    block_steps parityBranch (codeAt_drop 0x102c 11 rfl (by decide)) trivial (entry _ rfl)
  have go2 : pb.pc = 0x1030 := by
    change (if (s.getReg .x22 &&& (1 : Word)) != 0 then (0x1088 : Word) else 0x1030) = _
    rw [head.regs.chain, parity_word (2 * p) (by omega), show (2 * p) % 2 = 0 by omega]
    rfl
  have pre : Steps image pb 16 16 call := path_steps prfRequest trivial
    (fixedHashBases_entry pb _ go2 head.regs.leaf.bases.src head.regs.leaf.bases.dst)
  have packet : hashInput call = q := by
    rw [hashInput_block1 call rfl rfl]
    change qBlock1 ((0x305 : Word) ||| (s.getReg .x9 <<< 12) |||
      ((s.getReg .x22 >>> (1 : Nat)) <<< 24))
      0 (s.getReg .x20) (s.getReg .x21) 0 0 0 0 = _
    rw [head.regs.leaf.leafReg, head.regs.chain, count_shift (2 * p) (by omega),
      show 2 * p / 2 = p by omega, prf_header _ _ hl hp,
      show s.getReg .x20 = seed.1 from congrArg Prod.fst head.regs.leaf.seedRegs,
      show s.getReg .x21 = seed.2 from congrArg Prod.snd head.regs.leaf.seedRegs]
    rfl
  have hashCall : Trace image answer i call 1 130 1 1 after :=
    Trace.oneHash (path_ecall prfRequest trivial rfl) rfl
      (hashArguments_fixed call rfl rfl rfl) packet (by change 0 < 6; decide)
  have post : Steps image after 8 8 t := path_steps prfAnswer trivial (pin_entry (entry _ rfl) rfl)
  have hw (a : Word) := writeHash_words call (answer i q) 0x2200 rfl a
  refine ⟨t, Trace.ordinary (branch.trans (ptest.trans (pbr.trans pre))) (hashCall.trans (.ofSteps post)),
    ⟨rfl, ⟨⟨⟨rfl, rfl⟩, head.regs.leaf.leafReg, head.regs.leaf.leafLimit,
      head.regs.leaf.treeBase, head.regs.leaf.seedRegs⟩, head.regs.chain,
      head.regs.chainLimit⟩, rfl, rfl, ?_⟩, ?_, ?_⟩
  · change after.getMem 0x2200 = _ ∧ after.getMem 0x2208 = _ ∧ (0 : Word) = topBit64 0#1
    rw [hw, hw]
    exact ⟨rfl, rfl, rfl⟩
  · change (after.getMem 0x2210, after.getMem 0x2218) = _
    rw [hw, hw]
    rfl
  · intro a ha
    change after.getMem a = s.getMem a
    rw [writeHash_frame_above call (answer i q) a 0x2200 rfl (by change 0x2218 < a.toNat; omega)]
    exact result_frame_const_above prfRequest.res pb 0x4010 a ha (by decide)

private theorem odd_start_run {s : MachineState} {leaf p : Nat}
    {seed cached : Node} (head : ChainHead s leaf (2 * p + 1) seed)
    (hcache : regNode s .x13 .x14 = cached) (hp : p < 11) :
    ∃ t, Steps image s 8 8 t ∧
      StepHead t leaf (2 * p + 1) 0 seed (node128To129 cached) ∧
      ∀ a : Word, t.getMem a = s.getMem a := by
  let b := chainBranch.res.toState s
  let pt := parityTest.res.toState b
  let pb := parityBranch.res.toState pt
  let t := oddStart.res.toState pb
  have branch : Steps image s 1 1 b :=
    block_steps chainBranch (codeAt_drop 0x1024 9 rfl (by decide)) trivial (entry _ head.pc)
  have go1 : b.pc = 0x1028 := by
    change (if !BitVec.ult (s.getReg .x22) (s.getReg .x23) then (0x1120 : Word) else 0x1028) = _
    rw [head.regs.chain, head.regs.chainLimit]
    change (if !BitVec.ult (BitVec.ofNat 64 (2 * p + 1)) (BitVec.ofNat 64 22) then (0x1120 : Word) else 0x1028) = _
    rw [wordUlt (by omega) (by decide)]
    simp [show 2 * p + 1 < 22 by omega]
  have ptest : Steps image b 1 1 pt := path_steps parityTest trivial (entry _ go1)
  have pbr : Steps image pt 1 1 pb :=
    block_steps parityBranch (codeAt_drop 0x102c 11 rfl (by decide)) trivial (entry _ rfl)
  have go2 : pb.pc = 0x1088 := by
    change (if (s.getReg .x22 &&& (1 : Word)) != 0 then (0x1088 : Word) else 0x1030) = _
    rw [head.regs.chain, parity_word (2 * p + 1) (by omega), show (2 * p + 1) % 2 = 1 by omega]
    rfl
  have post : Steps image pb 5 5 t := path_steps oddStart trivial (entry _ go2)
  refine ⟨t, branch.trans (ptest.trans (pbr.trans post)),
    ⟨rfl, ⟨⟨⟨head.regs.leaf.bases.src, head.regs.leaf.bases.dst⟩, head.regs.leaf.leafReg,
      head.regs.leaf.leafLimit, head.regs.leaf.treeBase, head.regs.leaf.seedRegs⟩,
      head.regs.chain, head.regs.chainLimit⟩, rfl, rfl, ?_⟩, fun _ => rfl⟩
  change s.getReg .x13 = cached.1 ∧ s.getReg .x14 = cached.2 ∧ (0 : Word) = topBit64 0#1
  exact ⟨congrArg Prod.fst hcache, congrArg Prod.snd hcache, rfl⟩

private theorem chain_step (answer : Tape) (i : Nat) {s : MachineState} {leaf ch step : Nat}
    {seed : Node} {node : Node129} (head : StepHead s leaf ch step seed node)
    (hl : leaf < 419) (hc : ch < 22) (hs : step < 42) :
    ∃ t, Trace image answer i s 26 155 1 1 t ∧
      StepHead t leaf ch (step + 1) seed
        (Requests.stepNode (step + 1) (answer i (reqWotsStep 3 leaf ch step 0 node))) ∧
      regNode t .x13 .x14 = regNode s .x13 .x14 ∧
      ∀ a : Word, 0x4010 ≤ a.toNat → t.getMem a = s.getMem a := by
  let b := stepBranch.res.toState s
  let call := stepRequest.res.toState b
  let q := reqWotsStep 3 leaf ch step 0 node
  let after := writeHash call (answer i q)
  let t := stepAnswer.res.toState after
  have branch : Steps image s 1 1 b :=
    block_steps stepBranch (codeAt_drop 0x109c 39 rfl (by decide)) trivial (entry _ head.pc)
  have go : b.pc = 0x10a0 := by
    change (if !BitVec.ult (s.getReg .x28) (s.getReg .x29) then (0x1104 : Word) else 0x10a0) = _
    rw [head.stepReg, head.limit]
    change (if !BitVec.ult (BitVec.ofNat 64 step) (BitVec.ofNat 64 42) then (0x1104 : Word) else 0x10a0) = _
    rw [wordUlt (lt_trans hs (by decide)) (by decide)]
    simp [hs]
  have pre : Steps image b 17 17 call := path_steps stepRequest trivial
    (fixedHashBases_entry b _ go head.regs.leaf.bases.src head.regs.leaf.bases.dst)
  have packet : hashInput call = q := by
    rw [hashInput_block1 call rfl rfl]
    change qBlock1 ((0x318 : Word) ||| (s.getReg .x9 <<< 12) ||| (s.getReg .x22 <<< 24) |||
      (s.getReg .x28 <<< 32)) 0 (s.getReg .x25) (s.getReg .x26) 0 0 (s.getReg .x27) 0 = _
    rw [head.regs.leaf.leafReg, head.regs.chain, head.stepReg, chain_header _ _ _ hl hc hs,
      head.data.1, head.data.2.1, head.data.2.2]
    rfl
  have hashCall : Trace image answer i call 1 130 1 1 after :=
    Trace.oneHash (path_ecall stepRequest trivial rfl) rfl
      (hashArguments_fixed call rfl rfl rfl) packet (by change 0 < 6; decide)
  have post : Steps image after 7 7 t := path_steps stepAnswer trivial (pin_entry (entry _ rfl) rfl)
  have hstep : s.getReg .x28 + BitVec.ofNat 64 1 = BitVec.ofNat 64 (step + 1) := by
    rw [head.stepReg, ofNat64_add]
  refine ⟨t, Trace.ordinary (branch.trans pre) (hashCall.trans (.ofSteps post)),
    ⟨rfl, ⟨⟨⟨rfl, rfl⟩, head.regs.leaf.leafReg, head.regs.leaf.leafLimit,
      head.regs.leaf.treeBase, head.regs.leaf.seedRegs⟩, head.regs.chain,
      head.regs.chainLimit⟩, hstep, head.limit, ?_⟩, rfl, ?_⟩
  · have hw (a : Word) := writeHash_words call (answer i q) 0x2200 rfl a
    change after.getMem 0x2200 = _ ∧ after.getMem 0x2208 = _ ∧
      (after.getMem 0x2210 &&& (s.getReg .x28 + BitVec.ofNat 64 1)) &&& (1 : Word) = _
    rw [hw, hw, hw, hstep]
    refine ⟨?_, ?_, alt_step_top (answer i q) (step + 1) (by omega)⟩
    · unfold Requests.stepNode; by_cases ho : (step + 1) % 2 = 1 <;> simp only [ho, ↓reduceIte] <;> rfl
    · unfold Requests.stepNode; by_cases ho : (step + 1) % 2 = 1 <;> simp only [ho, ↓reduceIte] <;> rfl
  · intro a ha
    change after.getMem a = s.getMem a
    rw [writeHash_frame_above call (answer i q) a 0x2200 rfl (by change 0x2218 < a.toNat; omega)]
    exact result_frame_const_above stepRequest.res b 0x4010 a ha (by decide)

private def chainOn (answer : Tape) (leaf chain : Nat) :
    (n i step : Nat) → Node129 → Node129
  | 0, _, _, node => node
  | n + 1, i, step, node =>
    chainOn answer leaf chain n (i + 1) (step + 1)
      (Requests.stepNode (step + 1) (answer i (reqWotsStep 3 leaf chain step 0 node)))

private theorem chainOn_const (h : Hash) (leaf chain n i step : Nat) (node : Node129) :
    chainOn (fun _ => h) leaf chain n i step node =
      wotsChainF h layer leaf chain 0 node step n := by
  induction n generalizing i step node with
  | zero => rfl
  | succ n ih =>
    rw [chainOn, ih, wotsChainF]
    rfl

private theorem chainOn_top_even (answer : Tape) (leaf chain n i step : Nat) (node : Node129)
    (h0 : n = 0 → node.2.2 = 0#1) (hev : (step + n) % 2 = 0) :
    (chainOn answer leaf chain n i step node).2.2 = 0#1 := by
  induction n generalizing i step node with
  | zero => exact h0 rfl
  | succ n ih =>
    simp only [chainOn]
    exact ih (i + 1) (step + 1) _ (fun hn => by subst hn; exact stepNode_top_even (by omega) _) (by omega)

private theorem chain_loop (answer : Tape) (leaf chain : Nat) (hl : leaf < 419)
    (hc : chain < 22) (n i step : Nat) (limit : step + n = 42)
    (s : MachineState) (seed : Node) (node : Node129)
    (head : StepHead s leaf chain step seed node) :
    ∃ t, Trace image answer i s (26 * n) (155 * n) n n t ∧
      StepHead t leaf chain 42 seed (chainOn answer leaf chain n i step node) ∧
      regNode t .x13 .x14 = regNode s .x13 .x14 ∧
      ∀ a : Word, 0x4010 ≤ a.toNat → t.getMem a = s.getMem a := by
  induction n generalizing i step s node with
  | zero =>
    have h : step = 42 := by omega
    subst step
    exact ⟨s, .empty _ _, head, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨mid, stepTrace, next, hcache, frame⟩ := chain_step answer i head hl hc (by omega)
    obtain ⟨t, rest, done, hcache2, keep⟩ := ih (i + 1) (step + 1) (by omega) mid _ next
    exact ⟨t, (stepTrace.trans rest).costs (by omega) (by omega) (by omega) (by omega),
      done, hcache2.trans hcache, fun a ha => (keep a ha).trans (frame a ha)⟩

private def endsOn (answer : Tape) (i leaf : Nat) (seed : Node) (c : Nat) : Node129 :=
  let p := c / 2
  let jPrf := i + 85 * p
  let prfAns := answer jPrf (reqPrfWots 3 leaf p 0 seed)
  if c % 2 = 0 then
    chainOn answer leaf c 42 (jPrf + 1) 0 (node128To129 (loNode prfAns))
  else
    chainOn answer leaf c 42 (jPrf + 43) 0 (node128To129 (hiNode prfAns))

private theorem endsOn_top (answer : Tape) (i leaf : Nat) (seed : Node) (c : Nat) :
    (endsOn answer i leaf seed c).2.2 = 0#1 := by
  unfold endsOn
  split_ifs
  · exact chainOn_top_even _ _ _ 42 _ 0 _ (fun h => by omega) (by decide)
  · exact chainOn_top_even _ _ _ 42 _ 0 _ (fun h => by omega) (by decide)

private theorem save_end_step {s : MachineState} {leaf c : Nat} {seed : Node} {n : Node129}
    (finish : StepHead s leaf c 42 seed n) (hc : c < 22) :
    ∃ t, Steps image s 8 8 t ∧
      ChainHead t leaf (c + 1) seed ∧
      regNode t .x13 .x14 = regNode s .x13 .x14 ∧
      (∀ a : Word, t.getMem a = writeNode s (endpointBase c) (node129To128 n) a) := by
  let b := stepBranch.res.toState s
  let t := saveEnd.res.toState b
  have br : Steps image s 1 1 b :=
    block_steps stepBranch (codeAt_drop 0x109c 39 rfl (by decide)) trivial (entry _ finish.pc)
  have go : b.pc = 0x1104 := by
    change (if !BitVec.ult (s.getReg .x28) (s.getReg .x29) then (0x1104 : Word) else 0x10a0) = _
    rw [finish.stepReg, finish.limit]
    rfl
  have reg : b.getReg .x22 = BitVec.ofNat 64 c := finish.regs.chain
  have lo : (b.getReg .x22 <<< 4) + 0x4010 = endpointBase c := by rw [reg]; exact slot_addr _ _
  have hi : (b.getReg .x22 <<< 4) + 0x4018 = endpointBase c + 8 := by
    rw [← lo, BitVec.add_assoc]
    rfl
  have bound : 0x4010 + 16 * c + 16 ≤ MEMORY_BYTES := by
    have sz : MEMORY_BYTES = 16777216 := rfl
    omega
  have valid : saveEnd.res.obligs b := by
    change accessValid ((b.getReg .x22 <<< 4) + 0x4018) 8 = true ∧
      accessValid ((b.getReg .x22 <<< 4) + 0x4010) 8 = true
    rw [lo, hi]
    exact And.comm.mp (slot_valid _ _ (by decide) bound)
  have store : Steps image b 7 7 t := path_steps saveEnd valid (entry _ go)
  refine ⟨t, br.trans store, ⟨rfl, ⟨⟨⟨finish.regs.leaf.bases.src, finish.regs.leaf.bases.dst⟩,
    finish.regs.leaf.leafReg, finish.regs.leaf.leafLimit, finish.regs.leaf.treeBase,
    finish.regs.leaf.seedRegs⟩, ?_, finish.regs.chainLimit⟩⟩, rfl, ?_⟩
  · change b.getReg .x22 + BitVec.ofNat 64 1 = _
    rw [reg, ofNat64_add]
  · intro a
    have data : stepNodeRegs b n := finish.data
    change (if a = (b.getReg .x22 <<< 4) + 0x4018 then b.getReg .x26
      else if a = (b.getReg .x22 <<< 4) + 0x4010 then b.getReg .x25 else b.getMem a) = _
    rw [lo, hi, data.1, data.2.1]
    rfl

private theorem chain_pair (answer : Tape) (i : Nat) {s : MachineState} {leaf p : Nat}
    {seed : Node} (head : ChainHead s leaf (2 * p) seed)
    (hl : leaf < 419) (hp : p < 11) :
    ∃ t, Trace image answer (i + 85 * p) s 2236 13201 85 85 t ∧
      ChainHead t leaf (2 * (p + 1)) seed ∧
      (∀ j < 22, arrayNode t 0x4010 j =
        if j = 2 * p then node129To128 (endsOn answer i leaf seed (2 * p))
        else if j = 2 * p + 1 then node129To128 (endsOn answer i leaf seed (2 * p + 1))
        else arrayNode s 0x4010 j) ∧
      ∀ a : Word, 0x5000 ≤ a.toNat → t.getMem a = s.getMem a := by
  let j0 := i + 85 * p
  let prfAns := answer j0 (reqPrfWots 3 leaf p 0 seed)
  -- Even chain 2*p
  obtain ⟨beg0, trPrf, st0, hcache0, keep0⟩ := prf_even_run answer j0 head hl hp
  obtain ⟨done0, trCh0, fin0, hcache1, keep1⟩ :=
    chain_loop answer leaf (2 * p) hl (by omega) 42 (j0 + 1) 0 rfl beg0 _ _ st0
  obtain ⟨mid, stSave0, head1, hcache2, wr0⟩ := save_end_step fin0 (by omega)
  have hcacheMid : regNode mid .x13 .x14 = hiNode prfAns := hcache2.trans (hcache1.trans hcache0)
  -- Odd chain 2*p + 1
  obtain ⟨beg1, stOdd, st1, keepOdd⟩ := odd_start_run head1 hcacheMid hp
  obtain ⟨done1, trCh1, fin1, _, keep2⟩ :=
    chain_loop answer leaf (2 * p + 1) hl (by omega) 42 (j0 + 43) 0 rfl beg1 _ _ st1
  obtain ⟨t, stSave1, head2, _, wr1⟩ := save_end_step fin1 (by omega)
  have hEnd0 : chainOn answer leaf (2 * p) 42 (j0 + 1) 0 (node128To129 (loNode prfAns)) =
      endsOn answer i leaf seed (2 * p) := by
    unfold endsOn
    simp only [show 2 * p / 2 = p by omega, show (2 * p) % 2 = 0 by omega, ↓reduceIte]
    rfl
  have hEnd1 : chainOn answer leaf (2 * p + 1) 42 (j0 + 43) 0 (node128To129 (hiNode prfAns)) =
      endsOn answer i leaf seed (2 * p + 1) := by
    unfold endsOn
    simp only [show (2 * p + 1) / 2 = p by omega, show (2 * p + 1) % 2 = 1 by omega,
      show ¬(1 = 0) by decide, ↓reduceIte]
    rfl
  have trEven : Trace image answer j0 s 1128 6675 43 43 mid :=
    (trPrf.trans (trCh0.trans (.ofSteps stSave0))).costs
      (by decide) (by decide) (by decide) (by decide)
  have trOdd : Trace image answer (j0 + 43) mid 1108 6526 42 42 t :=
    (Trace.ordinary stOdd (trCh1.trans (.ofSteps stSave1))).costs
      (by decide) (by decide) (by decide) (by decide)
  have bound (x : Nat) (hx : x < 22) : 0x4010 + 16 * x + 8 < MEMORY_BYTES := by
    have sz : MEMORY_BYTES = 16777216 := rfl
    omega
  have writeMid (a : Word) (ha : 0x4010 ≤ a.toNat) :
      mid.getMem a = writeNode s (endpointBase (2 * p)) (node129To128 (endsOn answer i leaf seed (2 * p))) a := by
    rw [wr0 a, hEnd0]
    unfold writeNode
    rw [(keep1 a ha).trans (keep0 a ha)]
  have writeT (a : Word) (ha : 0x4010 ≤ a.toNat) :
      t.getMem a = writeNode mid (endpointBase (2 * p + 1)) (node129To128 (endsOn answer i leaf seed (2 * p + 1))) a := by
    rw [wr1 a, hEnd1]
    unfold writeNode
    rw [(keep2 a ha).trans (keepOdd a)]
  refine ⟨t, (trEven.trans trOdd).costs (by decide) (by decide) (by decide) (by decide), ?_, ?_, ?_⟩
  · convert head2 using 1; omega
  · intro j hj
    have hm : arrayNode mid 0x4010 j =
        if j = 2 * p then node129To128 (endsOn answer i leaf seed (2 * p)) else arrayNode s 0x4010 j :=
      arrayNode_store (bound (2 * p) (by omega)) (bound j hj)
        (writeMid _ (by rw [slot_low _ _ (bound j hj)]; omega))
        (writeMid _ (by rw [slot_high _ _ (bound j hj)]; omega))
    have ht : arrayNode t 0x4010 j =
        if j = 2 * p + 1 then node129To128 (endsOn answer i leaf seed (2 * p + 1)) else arrayNode mid 0x4010 j :=
      arrayNode_store (bound (2 * p + 1) (by omega)) (bound j hj)
        (writeT _ (by rw [slot_low _ _ (bound j hj)]; omega))
        (writeT _ (by rw [slot_high _ _ (bound j hj)]; omega))
    rw [ht, hm]
    by_cases h1 : j = 2 * p
    · subst j
      rw [if_neg (by omega), if_pos rfl, if_pos rfl]
    · rw [if_neg h1, if_neg h1]
  · intro a ha
    rw [writeT a (by omega)]
    have hb1 : (endpointBase (2 * p + 1)).toNat = 0x4010 + 16 * (2 * p + 1) :=
      smallWord _ (by have := bound (2 * p + 1) (by omega); omega)
    rw [writeNode_outside _ _ _ _ (by rw [hb1]; omega)
      (by rw [hb1]; exact lt_trans (bound (2 * p + 1) (by omega)) (by decide))]
    rw [writeMid a (by omega)]
    have hb0 : (endpointBase (2 * p)).toNat = 0x4010 + 16 * (2 * p) :=
      smallWord _ (by have := bound (2 * p) (by omega); omega)
    exact writeNode_outside _ _ _ _ (by rw [hb0]; omega)
      (by rw [hb0]; exact lt_trans (bound (2 * p) (by omega)) (by decide))

private theorem chain_batch (answer : Tape) (i leaf : Nat) (seed : Node) (hl : leaf < 419)
    (s : MachineState) (start : ChainHead s leaf 0 seed)
    (p : Nat) (hp : p ≤ 11) :
    ∃ t, Trace image answer i s (2236 * p) (13201 * p) (85 * p) (85 * p) t ∧
      ChainHead t leaf (2 * p) seed ∧
      (∀ j < 22, arrayNode t 0x4010 j = if j < 2 * p then node129To128 (endsOn answer i leaf seed j)
        else arrayNode s 0x4010 j) ∧
      ∀ a : Word, 0x5000 ≤ a.toNat → t.getMem a = s.getMem a := by
  induction p with
  | zero => exact ⟨s, .empty _ _, start, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ p ih =>
    obtain ⟨m, prev, head, table, keep⟩ := ih (by omega)
    obtain ⟨t, next, done, update, frame⟩ := chain_pair answer i head hl (by omega)
    refine ⟨t, (prev.trans next).costs (by omega) (by omega) (by omega) (by omega), done, ?_,
      fun a ha => (frame a ha).trans (keep a ha)⟩
    intro j hj
    rw [update j hj]
    by_cases h0 : j = 2 * p
    · subst j
      rw [if_pos rfl, if_pos (by omega)]
    · rw [if_neg h0]
      by_cases h1 : j = 2 * p + 1
      · subst j
        rw [if_pos rfl, if_pos (by omega)]
      · rw [if_neg h1, table j hj]
        have eq : j < 2 * p ↔ j < 2 * (p + 1) := by omega
        simp only [eq]

private def leafOn (answer : Tape) (i leaf : Nat) (seed : Node) : Node :=
  loNode (answer (i + 935) (reqWotsCompress 22 (by decide) 3 leaf 0
    (fun c => endsOn answer i leaf seed c.val)))

private theorem leafOn_const (h : Hash) (i leaf : Nat) (seed : Node) :
    leafOn (fun _ => h) i leaf seed = wotsLeafRootF h seed layer 0 leaf := by
  have eqEnds : (fun c : Fin 22 => endsOn (fun _ => h) i leaf seed c.val) =
      (fun c : Fin 22 => wotsChainF h layer leaf c.val 0 (wotsSkF h seed layer 0 leaf c.val) 0 42) := by
    funext c
    unfold endsOn wotsSkF
    by_cases hev : c.val % 2 = 0
    · simp only [hev, ↓reduceIte]
      exact chainOn_const h leaf c.val 42 _ 0 _
    · simp only [hev, ↓reduceIte]
      exact chainOn_const h leaf c.val 42 _ 0 _
  unfold leafOn wotsLeafRootF
  change loNode (h (reqWotsCompress 22 _ 3 leaf 0 (fun c => endsOn (fun _ => h) i leaf seed c.val))) =
    loNode (h (reqWotsCompress 22 _ 3 leaf 0
      (fun c : Fin 22 => wotsChainF h layer leaf c.val 0 (wotsSkF h seed layer 0 leaf c.val) 0 42)))
  rw [eqEnds]

shrincs_block leafPacket := pathRun {} image 0 12 0x1120 fixedHashBases
shrincs_block saveLeaf := pathRun {} image 0x1018 10 0x114c (pin (pin SymState.init .x8 0x5000) .x12 0x2200)

private theorem compress_header (leaf : Nat) (hl : leaf < 419) :
    (0x31c : Word) ||| (BitVec.ofNat 64 leaf <<< 12) = w0WotsCompress 3 leaf := by
  change BitVec.ofNat 64 0x31c ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega)]
  unfold w0WotsCompress
  rw [Nat.mod_eq_of_lt (by omega : leaf < 4096)]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]

private theorem wotsTopMask_zero {l : Nat} (ends : Fin l → Node129)
    (hz : ∀ c : Fin l, (ends c).2.2 = 0#1) :
    wotsTopMask ends = 0 := by
  unfold wotsTopMask
  have hsum : (∑ c : Fin l, (ends c).2.2.toNat * 2 ^ c.val) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hz c]; simp
  rw [hsum]; rfl

private theorem copy_steps (s : MachineState) (pc : s.pc = 0x1120) (base : Bases s) :
    Steps image s 10 10 (leafPacket.res.toState s) :=
  path_steps leafPacket trivial (fixedHashBases_entry _ _ pc base.src base.dst)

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

private theorem copy_packet (s : MachineState) (leaf : Nat) (hl : leaf < 419)
    (hreg : s.getReg .x9 = BitVec.ofNat 64 leaf) (ends : Fin 22 → Node129)
    (data : ∀ c : Fin 22, arrayNode s 0x4010 c.val = node129To128 (ends c))
    (htop : ∀ c : Fin 22, (ends c).2.2 = 0#1) :
    hashInput (leafPacket.res.toState s) =
      reqWotsCompress 22 (by decide) 3 leaf 0 ends := by
  let t := leafPacket.res.toState s
  apply leaf_hash_frame t (w0WotsCompress 3 leaf) 0 22 (by decide) ends rfl rfl
  intro i
  have word0 : t.getMem 0x4000 = w0WotsCompress 3 leaf := by
    change (0x31c : Word) ||| (s.getReg .x9 <<< 12) = _
    rw [hreg, compress_header _ hl]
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
    rfl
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
      rw [hi, wotsTopMask_zero ends htop]
      rfl
    · rename_i hi
      rw [show i.val = 47 by omega]
      rfl

private theorem copy_treeFrame (s : MachineState) (a : Word) (ha : 0x5000 ≤ a.toNat) :
    (leafPacket.res.toState s).getMem a = s.getMem a :=
  result_frame_const_above _ _ 0x5000 a ha (by decide)

private theorem saveLeaf_obligs (s : MachineState) (leaf : Nat) (hl : leaf < 419)
    (reg : s.getReg .x9 = BitVec.ofNat 64 leaf) :
    saveLeaf.res.obligs s := by
  have h₀ : (s.getReg .x9 <<< 4) + 0x5000 = treeBase leaf := by
    rw [reg]
    exact slot_addr _ _
  have h₁ : (s.getReg .x9 <<< 4) + 0x5008 = treeBase leaf + 8 := by
    rw [← h₀, BitVec.add_assoc]
    rfl
  have ok := slot_valid 0x5000 leaf (by decide)
    (by have sz : MEMORY_BYTES = 16777216 := rfl; omega)
  change accessValid ((s.getReg .x9 <<< 4) + 0x5008) 8 = true ∧
      accessValid ((s.getReg .x9 <<< 4) + 0x5000) 8 = true
  rw [h₀, h₁]
  exact ⟨ok.2, ok.1⟩

private theorem saveLeaf_write (s : MachineState) (leaf : Nat) (a : Word)
    (reg : s.getReg .x9 = BitVec.ofNat 64 leaf) :
    (saveLeaf.res.toState s).getMem a = writeNode s (treeBase leaf) (nodeAt s 0x2200) a := by
  have h₀ : (s.getReg .x9 <<< 4) + 0x5000 = treeBase leaf := by
    rw [reg]
    exact slot_addr _ _
  have h₁ : (s.getReg .x9 <<< 4) + 0x5008 = treeBase leaf + 8 := by
    rw [← h₀, BitVec.add_assoc]
    rfl
  change (if a = (s.getReg .x9 <<< 4) + 0x5008 then s.getMem 0x2208
      else if a = (s.getReg .x9 <<< 4) + 0x5000 then s.getMem 0x2200 else s.getMem a) = _
  rw [h₀, h₁]
  rfl

private structure LeafHead (s : MachineState) (leaf : Nat) (seed : Node) : Prop where
  pc : s.pc = 0x1018
  regs : LeafRegs s leaf seed

private theorem leaf_run (answer : Tape) (i : Nat) {s : MachineState} {leaf : Nat}
    {seed : Node} (state : LeafHead s leaf seed) (hl : leaf < 419) :
    ∃ t, Trace image answer i s 24620 146014 941 936 t ∧ LeafHead t (leaf + 1) seed ∧
      ∀ j, j < 419 → arrayNode t 0x5000 j =
        if j = leaf then leafOn answer i leaf seed else arrayNode s 0x5000 j := by
  let next := leafBranch.res.toState s
  have check : Steps image s 1 1 next :=
    block_steps leafBranch (codeAt_drop 0x1018 6 rfl (by decide)) trivial (entry _ state.pc)
  have go : next.pc = 0x101c := by
    change (if !BitVec.ult (s.getReg .x9) (s.getReg .x18) then (0x1170 : Word) else 0x101c) = _
    rw [state.regs.leafReg, state.regs.leafLimit]
    change (if !BitVec.ult (BitVec.ofNat 64 leaf) (BitVec.ofNat 64 419) then (0x1170 : Word) else 0x101c) = _
    rw [wordUlt (lt_trans hl (by decide)) (by decide)]
    simp [hl]
  let first := startLeaf.res.toState next
  have prep : Steps image next 2 2 first := path_steps startLeaf trivial (entry _ go)
  have head : ChainHead first leaf 0 seed :=
    ⟨rfl, ⟨⟨⟨state.regs.bases.src, state.regs.bases.dst⟩, state.regs.leafReg,
      state.regs.leafLimit, state.regs.treeBase, state.regs.seedRegs⟩, rfl, rfl⟩⟩
  obtain ⟨ends, chains, done, endTable, treeFrame⟩ :=
    chain_batch answer i leaf seed hl first head 11 (by decide)
  let b := chainBranch.res.toState ends
  have endBranch : Steps image ends 1 1 b :=
    block_steps chainBranch (codeAt_drop 0x1024 9 rfl (by decide)) trivial (entry _ done.pc)
  have takeBranch : b.pc = 0x1120 := by
    change (if !BitVec.ult (ends.getReg .x22) (ends.getReg .x23) then (0x1120 : Word) else 0x1028) = _
    rw [done.regs.chain, done.regs.chainLimit]
    rfl
  let call := leafPacket.res.toState b
  have copy : Steps image b 10 10 call :=
    copy_steps b takeBranch ⟨done.regs.leaf.bases.src, done.regs.leaf.bases.dst⟩
  let q := reqWotsCompress 22 (by decide) 3 leaf 0 (fun c => endsOn answer i leaf seed c.val)
  have packet : hashInput call = q := by
    apply copy_packet b leaf hl done.regs.leaf.leafReg _ _ (fun c => endsOn_top answer i leaf seed c.val)
    intro c
    change arrayNode ends 0x4010 c.val = _
    rw [endTable _ c.isLt, if_pos c.isLt]
  let after := writeHash call (answer (i + 935) q)
  have hashCall : Trace image answer (i + 935) call 1 780 6 1 after :=
    Trace.oneHash (path_ecall leafPacket trivial rfl) rfl
      (by
        unfold hashArgumentsValid
        rw [show call.getReg .x10 = 0x4000 by rfl, show call.getReg .x11 = 384 by rfl,
          show call.getReg .x12 = 0x2200 by rfl]
        decide)
      packet (by change 5 < 6; decide)
  have val : nodeAt after 0x2200 = leafOn answer i leaf seed := by
    change (after.getMem 0x2200, after.getMem 0x2208) = _
    rw [writeHash_words call (answer (i + 935) q) 0x2200 rfl 0x2200,
      writeHash_words call (answer (i + 935) q) 0x2200 rfl 0x2208]
    rfl
  let t := saveLeaf.res.toState after
  have hleaf : after.getReg .x9 = BitVec.ofNat 64 leaf := done.regs.leaf.leafReg
  have hbase : after.getReg .x8 = 0x5000 := done.regs.leaf.treeBase
  have save : Steps image after 9 9 t :=
    path_steps saveLeaf (saveLeaf_obligs after leaf hl hleaf)
      (pin_entry (pin_entry (entry _ rfl) hbase) (show after.getReg .x12 = 0x2200 from rfl))
  have beforeHash : Trace image answer i s 24610 145225 935 935 call :=
    (Trace.ordinary (check.trans prep) (chains.trans (.ofSteps (endBranch.trans copy)))).costs
      (by decide) (by decide) (by decide) (by decide)
  refine ⟨t, (beforeHash.trans (hashCall.trans (.ofSteps save))).costs (by decide) (by decide)
    (by decide) (by decide), ?_, ?_⟩
  · refine ⟨rfl, ⟨⟨rfl, rfl⟩, ?_, done.regs.leaf.leafLimit, rfl, done.regs.leaf.seedRegs⟩⟩
    change after.getReg .x9 + BitVec.ofNat 64 1 = _
    rw [hleaf, ofNat64_add]
  · have mem (a : Word) (ha : 0x5000 ≤ a.toNat) :
        t.getMem a = writeNode s (treeBase leaf) (leafOn answer i leaf seed) a := by
      rw [saveLeaf_write after leaf a hleaf, val]
      have h := copy_treeFrame b a ha
      unfold writeNode
      rw [writeHash_frame_above call (answer (i + 935) q) a 0x2200 rfl (by
        change 0x2200 + 24 < a.toNat
        omega), h]
      change (if a = treeBase leaf + 8 then (leafOn answer i leaf seed).2
        else if a = treeBase leaf then (leafOn answer i leaf seed).1 else ends.getMem a) = _
      rw [treeFrame a ha]
      rfl
    intro j hj
    exact arrayNode_store (tree_bound leaf hl) (tree_bound j hj)
      (mem _ (tree_low j hj)) (mem _ (tree_high j hj))

private theorem leaf_loop (answer : Tape) (seed : Node) (n leaf : Nat)
    (bound : leaf + n ≤ 419) (s : MachineState) (state : LeafHead s leaf seed) :
    ∃ t, Trace image answer (936 * leaf) s (24620 * n) (146014 * n)
        (941 * n) (936 * n) t ∧ LeafHead t (leaf + n) seed ∧
      ∀ j, j < 419 → arrayNode t 0x5000 j =
        if leaf ≤ j ∧ j < leaf + n then leafOn answer (936 * j) j seed else arrayNode s 0x5000 j := by
  induction n generalizing leaf s with
  | zero =>
    exact ⟨s, .empty _ _, state, fun j _ => (if_neg (by omega)).symm⟩
  | succ n ih =>
    obtain ⟨m, part, next, updated⟩ := leaf_run answer (936 * leaf) state (by omega)
    obtain ⟨t, rest, done, table⟩ := ih (leaf + 1) (by omega) m next
    have rr : Trace image answer (936 * leaf + 936) m (24620 * n) (146014 * n) (941 * n) (936 * n) t := by
      convert rest using 1; omega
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

shrincs_block beginTree := pathRun {} image 0x1174 4 0x1018 (pin (pin SymState.init .x9 419) .x18 419)
shrincs_block levelTest := pathRun {} image 0x1178 2 0x1174 SymState.init
shrincs_block levelBranch := symRunAux {} (Images.keygenCode.drop 94) 0x1178 1 SymState.init
shrincs_block beginLevel := pathRun {} image 0x1184 3 0x117c SymState.init
shrincs_block parentBranch := symRunAux {} (Images.keygenCode.drop 97) 0x1184 1 SymState.init

private def treeEntry : SymState := pin fixedHashBases .x8 0x5000
shrincs_block treeRequest := pathRun {noAlias := true} image 0 24 0x1188 treeEntry
shrincs_block treeAnswer := pathRun {} image 0x1184 9 0x11e0 (pin (pin SymState.init .x8 0x5000) .x12 0x2200)
shrincs_block oddTest := pathRun {} image 0x1204 2 0x1200 SymState.init
shrincs_block oddBranch := symRunAux {} (Images.keygenCode.drop 129) 0x1204 1 SymState.init
shrincs_block promoteOdd := pathRun {} image 0x122c 10 0x1208 (pin SymState.init .x8 0x5000)
shrincs_block advanceLevel := pathRun {} image 0x1174 5 0x122c SymState.init
shrincs_block returnRoot := pathRun {} image 0 8 0x123c (pin SymState.init .x8 0x5000)

private structure TreeRegs (s : MachineState) (height count : Nat) : Prop where
  bases : Bases s
  base : s.getReg .x8 = 0x5000
  heightReg : s.getReg .x9 = BitVec.ofNat 64 height
  countReg : s.getReg .x22 = BitVec.ofNat 64 (count / 2)
  fullCount : s.getReg .x18 = BitVec.ofNat 64 count

private structure TreeHead (s : MachineState) (height j count : Nat) : Prop where
  pc : s.pc = 0x1184
  regs : TreeRegs s height count
  parentReg : s.getReg .x19 = BitVec.ofNat 64 j

private theorem xmss_header (height j : Nat) (hh : height < 16) (hj : j < 210) :
    (0x320 : Word) ||| (BitVec.ofNat 64 height <<< 12) ||| (BitVec.ofNat 64 j <<< 16) =
      w0XmssNode 3 height j := by
  change (BitVec.ofNat 64 0x320 ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0XmssNode
  rw [Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt (by omega : j < 4096)]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]

private theorem child_addr (j offset : Nat) :
    ((BitVec.ofNat 64 j <<< 5) + BitVec.ofNat 64 (0x5000 + offset)) =
      BitVec.ofNat 64 (0x5000 + 32 * j + offset) := by
  rw [wordShl, ofNat64_add]
  congr 1
  omega

private theorem treeRequest_obligs {s : MachineState} {j : Nat}
    (parent : s.getReg .x19 = BitVec.ofNat 64 j) (hj : j < 210) :
    treeRequest.res.obligs s := by
  have addr (o : Nat) :
      (s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x5000 + o) =
        BitVec.ofNat 64 (0x5000 + 32 * j + o) := by
    rw [parent]
    exact child_addr _ _
  have ok (o : Nat) (ho : o ≤ 24) (hm : o % 8 = 0) :
      accessValid ((s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x5000 + o)) 8 = true := by
    rw [addr]
    apply validDword
    · have sz : MEMORY_BYTES = 16777216 := rfl
      omega
    · omega
  have ne (o low : Nat) (ho : o ≤ 24) (hl : low < 0x5000) :
      ((s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x5000 + o)) ≠ BitVec.ofNat 64 low := by
    rw [addr]
    exact ofNat64_ne (by omega) (by omega) (by omega)
  simp only [treeRequest.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  repeat' apply And.intro
  · exact ne 24 0x2000 (by decide) (by decide)
  · exact ne 24 0x2008 (by decide) (by decide)
  · exact ne 24 0x2010 (by decide) (by decide)
  · exact ne 24 0x2018 (by decide) (by decide)
  · exact ne 24 0x2020 (by decide) (by decide)
  · exact ok 24 (by decide) (by decide)
  · exact ne 16 0x2000 (by decide) (by decide)
  · exact ne 16 0x2008 (by decide) (by decide)
  · exact ne 16 0x2010 (by decide) (by decide)
  · exact ne 16 0x2018 (by decide) (by decide)
  · exact ok 16 (by decide) (by decide)
  · exact ne 8 0x2000 (by decide) (by decide)
  · exact ne 8 0x2008 (by decide) (by decide)
  · exact ne 8 0x2010 (by decide) (by decide)
  · exact ok 8 (by decide) (by decide)
  · exact ne 0 0x2000 (by decide) (by decide)
  · exact ne 0 0x2008 (by decide) (by decide)
  · exact ok 0 (by decide) (by decide)

private theorem child_read (s : MachineState) (j : Nat) :
    let a := s.getReg .x19 <<< 5
    s.getReg .x19 = BitVec.ofNat 64 j →
    (s.getMem (a + 0x5000), s.getMem (a + 0x5008)) = arrayNode s 0x5000 (2 * j) ∧
    (s.getMem (a + 0x5010), s.getMem (a + 0x5018)) = arrayNode s 0x5000 (2 * j + 1) := by
  intro a reg
  have e0 : a + 0x5000 = treeBase (2 * j) := by
    change (s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x5000 + 0) = _
    rw [reg, child_addr]
    unfold treeBase
    congr 1
    omega
  have e1 : a + 0x5008 = treeBase (2 * j) + 8 := by
    rw [← e0, BitVec.add_assoc]
    rfl
  have e2 : a + 0x5010 = treeBase (2 * j + 1) := by
    change (s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x5000 + 16) = _
    rw [reg, child_addr]
    unfold treeBase
    congr 1
    omega
  have e3 : a + 0x5018 = treeBase (2 * j + 1) + 8 := by
    rw [← e2, BitVec.add_assoc]
    rfl
  rw [e0, e1, e2, e3]
  exact ⟨rfl, rfl⟩

private theorem tree_packet {s : MachineState} {height j count : Nat}
    (regs : TreeRegs s height count) (parent : s.getReg .x19 = BitVec.ofNat 64 j)
    (hh : height < 16) (hj : j < 210) :
    hashInput (treeRequest.res.toState s) =
      reqXmssNode 3 height j 0 (arrayNode s 0x5000 (2 * j)) (arrayNode s 0x5000 (2 * j + 1)) := by
  let t := treeRequest.res.toState s
  rw [hashInput_block1 t rfl rfl]
  let a := s.getReg .x19 <<< 5
  change qBlock1 ((0x320 : Word) ||| (s.getReg .x9 <<< 12) ||| (s.getReg .x19 <<< 16))
    0 (s.getMem (a + 0x5000)) (s.getMem (a + 0x5008))
    (s.getMem (a + 0x5010)) (s.getMem (a + 0x5018)) 0 0 = _
  obtain ⟨lo, hi⟩ := child_read s j parent
  rw [show s.getMem (a + 0x5000) = _ from congrArg Prod.fst lo,
    show s.getMem (a + 0x5008) = _ from congrArg Prod.snd lo,
    show s.getMem (a + 0x5010) = _ from congrArg Prod.fst hi,
    show s.getMem (a + 0x5018) = _ from congrArg Prod.snd hi,
    regs.heightReg, parent, xmss_header _ _ hh hj]
  rfl

private theorem treeAnswer_store {s : MachineState} {j : Nat}
    (small : j < 210) (reg : s.getReg .x19 = BitVec.ofNat 64 j) :
    treeAnswer.res.obligs s ∧
      ∀ a, (treeAnswer.res.toState s).getMem a = writeNode s (treeBase j) (nodeAt s 0x2200) a := by
  have lo : (s.getReg .x19 <<< 4) + 0x5000 = treeBase j := by
    rw [reg]
    exact slot_addr _ _
  have hi : (s.getReg .x19 <<< 4) + 0x5008 = treeBase j + 8 := by
    rw [← lo, BitVec.add_assoc]
    rfl
  have ok := slot_valid 0x5000 j (by decide)
    (by have sz : MEMORY_BYTES = 16777216 := rfl; omega)
  constructor
  · change accessValid ((s.getReg .x19 <<< 4) + 0x5008) 8 = true ∧
      accessValid ((s.getReg .x19 <<< 4) + 0x5000) 8 = true
    rw [lo, hi]
    exact ⟨ok.2, ok.1⟩
  · intro a
    change (if a = (s.getReg .x19 <<< 4) + 0x5008 then s.getMem 0x2208
      else if a = (s.getReg .x19 <<< 4) + 0x5000 then s.getMem 0x2200 else s.getMem a) = _
    rw [lo, hi]
    rfl

private def foldValue (answer : Tape) (i height : Nat) (s : MachineState) (j : Nat) : Node :=
  loNode (answer (i + j) (reqXmssNode 3 height j 0
    (arrayNode s 0x5000 (2 * j)) (arrayNode s 0x5000 (2 * j + 1))))

private theorem tree_step (answer : Tape) (i : Nat)
    {s : MachineState} {height j count : Nat} (state : TreeHead s height j count)
    (hh : height < 16) (hc : count ≤ 419) (hj : j < count / 2) :
    ∃ t, Trace image answer (i + j) s 31 160 1 1 t ∧ TreeHead t height (j + 1) count ∧
      ∀ k, k < 419 → arrayNode t 0x5000 k =
        if k = j then foldValue answer i height s j else arrayNode s 0x5000 k := by
  let b := parentBranch.res.toState s
  have go : b.pc = 0x1188 := by
    change (if !BitVec.ult (s.getReg .x19) (s.getReg .x22) then (0x1200 : Word) else 0x1188) = _
    rw [state.parentReg, state.regs.countReg, wordUlt (by omega) (by omega)]
    simp [hj]
  have bregs : TreeRegs b height count :=
    ⟨⟨state.regs.bases.src, state.regs.bases.dst⟩, state.regs.base, state.regs.heightReg,
      state.regs.countReg, state.regs.fullCount⟩
  have bparent : b.getReg .x19 = BitVec.ofNat 64 j := state.parentReg
  let call := treeRequest.res.toState b
  let q := reqXmssNode 3 height j 0 (arrayNode s 0x5000 (2 * j)) (arrayNode s 0x5000 (2 * j + 1))
  let after := writeHash call (answer (i + j) q)
  let t := treeAnswer.res.toState after
  have branch : Steps image s 1 1 b :=
    block_steps parentBranch (codeAt_drop 0x1184 97 rfl (by decide)) trivial (entry _ state.pc)
  have requestPath : Steps image b 21 21 call := path_steps treeRequest (treeRequest_obligs bparent (by omega))
    (pin_entry (fixedHashBases_entry b _ go bregs.bases.src bregs.bases.dst) bregs.base)
  have packet : hashInput call = q := tree_packet bregs bparent hh (by omega)
  have hashCall : Trace image answer (i + j) call 1 130 1 1 after :=
    Trace.oneHash (path_ecall treeRequest (treeRequest_obligs bparent (by omega)) rfl) rfl
      (hashArguments_fixed call rfl rfl rfl) packet (by change 0 < 6; decide)
  have hidx : after.getReg .x19 = BitVec.ofNat 64 j := state.parentReg
  obtain ⟨valid, write⟩ := treeAnswer_store (by omega : j < 210) hidx
  have suffix : Steps image after 8 8 t :=
    path_steps treeAnswer valid (pin_entry (pin_entry (entry _ rfl) (show after.getReg .x8 = 0x5000 from rfl))
      (show after.getReg .x12 = 0x2200 from rfl))
  refine ⟨t, Trace.ordinary (branch.trans requestPath) (hashCall.trans (.ofSteps suffix)),
    ⟨rfl, ⟨⟨rfl, rfl⟩, rfl, state.regs.heightReg, state.regs.countReg, state.regs.fullCount⟩, ?_⟩, ?_⟩
  · change after.getReg .x19 + BitVec.ofNat 64 1 = _
    rw [hidx, ofNat64_add]
  · have node : nodeAt after 0x2200 = foldValue answer i height s j := by
      change (after.getMem 0x2200, after.getMem 0x2208) = _
      rw [writeHash_words call (answer (i + j) q) 0x2200 rfl 0x2200,
        writeHash_words call (answer (i + j) q) 0x2200 rfl 0x2208]
      rfl
    have mem (a : Word) (ha : 0x5000 ≤ a.toNat) :
        t.getMem a = writeNode s (treeBase j) (foldValue answer i height s j) a := by
      rw [write a, node]
      unfold writeNode
      rw [writeHash_frame_above call (answer (i + j) q) a 0x2200 rfl (by
        change 0x2200 + 24 < a.toNat
        omega), result_frame_const_above treeRequest.res b 0x5000 a ha (by decide)]
      rfl
    intro k hk
    exact arrayNode_store (tree_bound j (by omega)) (tree_bound k hk)
      (mem _ (tree_low k hk)) (mem _ (tree_high k hk))

private theorem tree_node_loop (answer : Tape) (i height count p : Nat) (s : MachineState)
    (start : TreeHead s height 0 count) (hh : height < 16) (hb : count ≤ 419) (hp : p ≤ count / 2) :
    ∃ t, Trace image answer i s (31 * p) (160 * p) p p t ∧ TreeHead t height p count ∧
      (∀ j < 419, arrayNode t 0x5000 j =
        if j < p then foldValue answer i height s j else arrayNode s 0x5000 j) := by
  induction p with
  | zero =>
    exact ⟨s, .empty _ _, start, fun j _ => (if_neg (Nat.not_lt_zero j)).symm⟩
  | succ p ih =>
    obtain ⟨m, done, cursor, table⟩ := ih (by omega)
    obtain ⟨t, next, state, mem⟩ := tree_step answer i cursor hh hb (by omega)
    have l : arrayNode m 0x5000 (2 * p) = arrayNode s 0x5000 (2 * p) :=
      (table _ (by omega)).trans (if_neg (by omega))
    have r : arrayNode m 0x5000 (2 * p + 1) = arrayNode s 0x5000 (2 * p + 1) :=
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
  pc : s.pc = 0x1174
  bases : Bases s
  base : s.getReg .x8 = 0x5000
  heightReg : s.getReg .x9 = BitVec.ofNat 64 height
  countReg : s.getReg .x18 = BitVec.ofNat 64 cnt

private theorem begin_tree (s : MachineState) (seed : Node) (head : LeafHead s 419 seed) :
    let t := beginTree.res.toState s
    Steps image s 2 2 t ∧ LevelHead t 1 419 ∧ ∀ j, arrayNode t 0x5000 j = arrayNode s 0x5000 j :=
  ⟨path_steps beginTree trivial (pin_entry (pin_entry (entry _ head.pc) head.regs.leafReg) head.regs.leafLimit),
    ⟨rfl, ⟨head.regs.bases.src, head.regs.bases.dst⟩, head.regs.treeBase, rfl, rfl⟩, fun _ => rfl⟩

private theorem begin_level (s : MachineState) (height cnt : Nat) (hc : 1 < cnt) (hb : cnt ≤ 419)
    (cursor : LevelHead s height cnt) :
    ∃ t, Steps image s 4 4 t ∧ TreeHead t height 0 cnt ∧
      ∀ j, arrayNode t 0x5000 j = arrayNode s 0x5000 j := by
  let a := levelTest.res.toState s
  let b := levelBranch.res.toState a
  let t := beginLevel.res.toState b
  have pre : Steps image s 1 1 a := path_steps levelTest trivial (entry _ cursor.pc)
  have br : Steps image a 1 1 b :=
    block_steps levelBranch (codeAt_drop 0x1178 94 rfl (by decide)) trivial (entry _ rfl)
  have go : b.pc = 0x117c := by
    change (if !BitVec.ult (BitVec.ofNat 64 1) (s.getReg .x18) then (0x123c : Word) else 0x117c) = _
    rw [cursor.countReg, wordUlt (by decide) (lt_of_le_of_lt hb (by decide))]
    simp [hc]
  have post : Steps image b 2 2 t := path_steps beginLevel trivial (entry _ go)
  have count : t.getReg .x22 = BitVec.ofNat 64 (cnt / 2) := by
    change s.getReg .x18 >>> (1 : Nat) = _
    rw [cursor.countReg]
    exact count_shift cnt (by omega)
  exact ⟨t, pre.trans (br.trans post),
    ⟨rfl, ⟨⟨cursor.bases.src, cursor.bases.dst⟩, cursor.base, cursor.heightReg, count, cursor.countReg⟩, rfl⟩, fun _ => rfl⟩

private theorem subOne (n : Nat) (hn : 0 < n) :
    BitVec.ofNat 64 n + (-1 : Word) = BitVec.ofNat 64 (n - 1) := by
  cases n with
  | zero => omega
  | succ n =>
    change BitVec.ofNat 64 (n + 1) + _ = BitVec.ofNat 64 n
    rw [← ofNat64_add, BitVec.add_assoc]
    exact BitVec.add_zero _

private theorem promoteOdd_spec {s : MachineState} {cnt : Nat}
    (hc : 1 < cnt) (hb : cnt ≤ 419) (hodd : cnt % 2 = 1)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 cnt)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (cnt / 2)) :
    promoteOdd.res.obligs s ∧
      ∀ a : Word, (promoteOdd.res.toState s).getMem a =
        writeNode s (treeBase (cnt / 2)) (arrayNode s 0x5000 (2 * (cnt / 2))) a := by
  have hsub : s.getReg .x18 + (-1 : Word) = BitVec.ofNat 64 (cnt - 1) := by
    rw [h18]; exact subOne cnt (by omega)
  have hsrc0 : ((s.getReg .x18 + (-1 : Word)) <<< 4) + 0x5000 =
      treeBase (2 * (cnt / 2)) := by
    rw [hsub]
    change (BitVec.ofNat 64 (cnt - 1) <<< 4) + BitVec.ofNat 64 0x5000 = _
    rw [slot_addr, show cnt - 1 = 2 * (cnt / 2) by omega]
    rfl
  have hsrc1 : ((s.getReg .x18 + (-1 : Word)) <<< 4) + 0x5008 =
      treeBase (2 * (cnt / 2)) + 8 := by
    rw [← hsrc0, BitVec.add_assoc]
    rfl
  have hdst0 : (s.getReg .x22 <<< 4) + 0x5000 = treeBase (cnt / 2) := by
    rw [h22]
    exact slot_addr _ _
  have hdst1 : (s.getReg .x22 <<< 4) + 0x5008 = treeBase (cnt / 2) + 8 := by
    rw [← hdst0, BitVec.add_assoc]
    rfl
  have okSrc := slot_valid 0x5000 (2 * (cnt / 2)) (by decide)
    (by have sz : MEMORY_BYTES = 16777216 := rfl; omega)
  have okDst := slot_valid 0x5000 (cnt / 2) (by decide)
    (by have sz : MEMORY_BYTES = 16777216 := rfl; omega)
  constructor
  · change accessValid ((s.getReg .x22 <<< 4) + 0x5008) 8 = true ∧
      accessValid ((s.getReg .x22 <<< 4) + 0x5000) 8 = true ∧
      accessValid (((s.getReg .x18 + (-1 : Word)) <<< 4) + 0x5008) 8 = true ∧
      accessValid (((s.getReg .x18 + (-1 : Word)) <<< 4) + 0x5000) 8 = true
    rw [hdst0, hdst1, hsrc0, hsrc1]
    exact ⟨okDst.2, okDst.1, okSrc.2, okSrc.1⟩
  · intro a
    change (if a = (s.getReg .x22 <<< 4) + 0x5008
      then s.getMem (((s.getReg .x18 + (-1 : Word)) <<< 4) + 0x5008)
      else if a = (s.getReg .x22 <<< 4) + 0x5000
      then s.getMem (((s.getReg .x18 + (-1 : Word)) <<< 4) + 0x5000)
      else s.getMem a) = _
    rw [hdst0, hdst1, hsrc0, hsrc1]
    rfl

private theorem advance_level (s : MachineState) (height cnt : Nat) (hc : 1 < cnt) (hb : cnt ≤ 419)
    (cursor : TreeHead s height (cnt / 2) cnt) :
    ∃ t, Steps image s (7 + (if cnt % 2 = 1 then 9 else 0)) (7 + (if cnt % 2 = 1 then 9 else 0)) t ∧
      LevelHead t (height + 1) ((cnt + 1) / 2) ∧
      ∀ j < (cnt + 1) / 2, arrayNode t 0x5000 j =
        if j < cnt / 2 then arrayNode s 0x5000 j else arrayNode s 0x5000 (2 * j) := by
  let a := parentBranch.res.toState s
  let b := oddTest.res.toState a
  let m := oddBranch.res.toState b
  have br : Steps image s 1 1 a :=
    block_steps parentBranch (codeAt_drop 0x1184 97 rfl (by decide)) trivial (entry _ cursor.pc)
  have go : a.pc = 0x1200 := by
    change (if !BitVec.ult (s.getReg .x19) (s.getReg .x22) then (0x1200 : Word) else 0x1188) = _
    rw [cursor.parentReg, cursor.regs.countReg]
    simp [BitVec.ult]
  have tst : Steps image a 1 1 b := path_steps oddTest trivial (entry _ go)
  have chk : Steps image b 1 1 m :=
    block_steps oddBranch (codeAt_drop 0x1204 129 rfl (by decide)) trivial (entry _ rfl)
  have test : m.pc = if cnt % 2 = 0 then 0x122c else 0x1208 := by
    change (if (s.getReg .x18 &&& (1 : Word)) == 0 then (0x122c : Word) else 0x1208) = _
    rw [cursor.regs.fullCount, parity_word _ hb]
    by_cases h : cnt % 2 = 0
    · rw [h]; rfl
    · have h₁ : cnt % 2 = 1 := by omega
      rw [h₁]; rfl
  have next (z : MachineState) (hpc : z.pc = 0x122c) (bases : Bases z)
      (base : z.getReg .x8 = 0x5000) (heightReg : z.getReg .x9 = BitVec.ofNat 64 height)
      (countReg : z.getReg .x18 = BitVec.ofNat 64 cnt) :
      Steps image z 4 4 (advanceLevel.res.toState z) ∧
        LevelHead (advanceLevel.res.toState z) (height + 1) ((cnt + 1) / 2) := by
    refine ⟨path_steps advanceLevel trivial (entry _ hpc), rfl, ⟨bases.src, bases.dst⟩, base, ?_, ?_⟩
    · change z.getReg .x9 + BitVec.ofNat 64 1 = _
      rw [heightReg, ofNat64_add]
    · change (z.getReg .x18 + BitVec.ofNat 64 1) >>> (1 : Nat) = _
      rw [countReg, ofNat64_add]
      exact count_shift (cnt + 1) (by omega)
  by_cases hodd : cnt % 2 = 1
  · have hev : cnt % 2 ≠ 0 := by omega
    obtain ⟨valid, write⟩ := promoteOdd_spec hc hb hodd
      (show m.getReg .x18 = BitVec.ofNat 64 cnt from cursor.regs.fullCount)
      (show m.getReg .x22 = BitVec.ofNat 64 (cnt / 2) from cursor.regs.countReg)
    let z := promoteOdd.res.toState m
    have cp : Steps image m 9 9 z := path_steps promoteOdd valid
      (pin_entry (entry _ (test.trans (if_neg hev))) cursor.regs.base)
    obtain ⟨adv, hd⟩ := next z rfl ⟨cursor.regs.bases.src, cursor.regs.bases.dst⟩ rfl
      cursor.regs.heightReg cursor.regs.fullCount
    simp only [if_pos hodd]
    refine ⟨_, br.trans (tst.trans (chk.trans (cp.trans adv))), hd, ?_⟩
    intro j hj
    have hst : arrayNode z 0x5000 j =
        if j = cnt / 2 then arrayNode s 0x5000 (2 * (cnt / 2)) else arrayNode s 0x5000 j :=
      arrayNode_store (tree_bound (cnt / 2) (by omega)) (tree_bound j (by omega))
        (write _) (write _)
    change arrayNode z 0x5000 j = _
    rw [hst]
    by_cases hlt : j < cnt / 2
    · rw [if_pos hlt, if_neg (by omega)]
    · have hjeq : j = cnt / 2 := by omega
      subst j
      rw [if_pos rfl, if_neg (by omega)]
  · have hev : cnt % 2 = 0 := by omega
    obtain ⟨adv, hd⟩ := next m (test.trans (if_pos hev))
      ⟨cursor.regs.bases.src, cursor.regs.bases.dst⟩ cursor.regs.base
      cursor.regs.heightReg cursor.regs.fullCount
    simp only [if_neg hodd, Nat.add_zero]
    refine ⟨_, br.trans (tst.trans (chk.trans adv)), hd, ?_⟩
    intro j hj
    exact (if_pos (by omega : j < cnt / 2)).symm

private def activeCount (remaining : Nat) : Nat := xmssLevelCount 419 (9 - remaining)

private theorem activeCount_step (n : Nat) (hn : n < 9) :
    activeCount n = (activeCount (n + 1) + 1) / 2 := by
  unfold activeCount
  rw [show 9 - n = (9 - (n + 1)) + 1 by omega, xmssLevelCount_succ_right]

private theorem activeCount_shape (n : Nat) (hn : n < 9) :
    let c := activeCount (n + 1)
    1 < c ∧ c ≤ 419 := by
  interval_cases n <;> decide

private def treeCost (per : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    per * (activeCount (n + 1) / 2) + 11 + (if activeCount (n + 1) % 2 = 1 then 9 else 0) + treeCost per n

private def refTree (h : Hash) (seed : Node) : Nat → Nat → Node :=
  xmssNodeF h seed layer 0

private theorem tree_levels (answer : Tape) (i n : Nat) (hn : n ≤ 9) (s : MachineState)
    (seed : Node) (cursor : LevelHead s (10 - n) (activeCount n))
    (table : ∀ h : Hash, answer = (fun _ => h) →
      ∀ j < activeCount n, arrayNode s 0x5000 j = refTree h seed (9 - n) j) :
    ∃ t, Trace image answer i s (treeCost 31 n) (treeCost 160 n)
      (activeCount n - 1) (activeCount n - 1) t ∧ LevelHead t 10 1 ∧
      (∀ h : Hash, answer = (fun _ => h) → arrayNode t 0x5000 0 = refTree h seed 9 0) := by
  induction n generalizing i s with
  | zero => exact ⟨s, .empty _ _, cursor, fun h ha => table h ha 0 (by decide)⟩
  | succ n ih =>
    let cnt := activeCount (n + 1)
    let pairs := cnt / 2
    obtain ⟨hc, hb⟩ := activeCount_shape n (by omega)
    have count_next : activeCount n = (cnt + 1) / 2 := activeCount_step n (by omega)
    let height := 10 - (n + 1)
    obtain ⟨first, prep, begin, mem⟩ := begin_level s height cnt hc hb cursor
    obtain ⟨mid, nodes, used, folded⟩ := tree_node_loop answer i height cnt pairs first begin
      (by dsimp [height]; omega) hb (Nat.le_refl _)
    obtain ⟨last, advance, next, updated⟩ := advance_level mid height cnt hc hb used
    have ht : 9 - n = (9 - (n + 1)) + 1 := by omega
    have he : height = (9 - (n + 1)) + 1 := by dsimp [height]; omega
    have nextHead : LevelHead last (10 - n) (activeCount n) := by
      rw [show 10 - n = height + 1 by dsimp [height]; omega, count_next]
      exact next
    have nextTable (h : Hash) (ha : answer = fun _ => h) (j : Nat) (hj : j < activeCount n) :
        arrayNode last 0x5000 j = refTree h seed (9 - n) j := by
      have hj' : j < (cnt + 1) / 2 := count_next ▸ hj
      have lj : 2 * j < cnt := by omega
      have hbranch : j < pairs ↔ 2 * j + 1 < cnt := by dsimp [pairs]; omega
      rw [updated j hj', ht]
      change _ = if 2 * j + 1 < cnt then
        loNode (h (reqXmssNode 3 ((9 - (n + 1)) + 1) j 0
          (refTree h seed (9 - (n + 1)) (2 * j)) (refTree h seed (9 - (n + 1)) (2 * j + 1))))
        else refTree h seed (9 - (n + 1)) (2 * j)
      have jc : j < 419 := by omega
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
    · change treeCost 31 n + (7 + (if cnt % 2 = 1 then 9 else 0)) + 31 * pairs + 4 =
        31 * pairs + 11 + (if cnt % 2 = 1 then 9 else 0) + treeCost 31 n
      omega
    · change 4 + (160 * pairs + (7 + (if cnt % 2 = 1 then 9 else 0) + treeCost 160 n)) =
        160 * pairs + 11 + (if cnt % 2 = 1 then 9 else 0) + treeCost 160 n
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
      packNode16 (arrayNode s 0x5000 0) := by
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
      Trace image answer 0 (loaded sk) k c 394697 392602 t ∧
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
  have head : LeafHead s 0 seed := ⟨rfl, ⟨⟨rfl, rfl⟩, initialLeaf, rfl, rfl, setup_seed sk⟩⟩
  obtain ⟨leaves, trace, done, table⟩ := leaf_loop answer seed 419 0 (by decide) s head
  obtain ⟨prep, cursor, keep⟩ := begin_tree leaves seed done
  let first := beginTree.res.toState leaves
  have initTable (h : Hash) (ha : answer = fun _ => h) (j : Nat) (hj : j < activeCount 9) :
      arrayNode first 0x5000 j = refTree h seed (9 - 9) j := by
    change j < 419 at hj
    rw [keep, table j hj, if_pos ⟨by omega, hj⟩, ha]
    exact leafOn_const h _ _ seed
  obtain ⟨rootState, merkle, finished, rootValue⟩ :=
    tree_levels answer 392184 9 (by decide) first seed cursor initTable
  let a := levelTest.res.toState rootState
  let b := levelBranch.res.toState a
  have pre : Steps image rootState 1 1 a := path_steps levelTest trivial (entry _ finished.pc)
  have branch : Steps image a 1 1 b :=
    block_steps levelBranch (codeAt_drop 0x1178 94 rfl (by decide)) trivial (entry _ rfl)
  have go : b.pc = 0x123c := by
    change (if !BitVec.ult (1 : Word) (rootState.getReg .x18) then (0x123c : Word) else 0x117c) = _
    rw [finished.countReg]
    rfl
  let t := returnRoot.res.toState b
  have finish : Steps image b 6 6 t :=
    path_steps returnRoot trivial (pin_entry (entry _ go) finished.base)
  have path := Trace.ordinary (setup_path sk)
    ((trace.trans (Trace.ordinary prep merkle)).trans
      (Trace.ofSteps (i := 392602) (answer := answer) (pre.trans (branch.trans finish))))
  refine ⟨_, _, t, by decide, by decide, path, path_ecall returnRoot trivial rfl, rfl, rfl, ?_⟩
  intro h ha
  have hv : arrayNode b 0x5000 0 = refTree h seed 9 0 := rootValue h ha
  rw [returnRoot_output, hv]
  rfl

theorem keygen_summary (h : Hash) (sk : SecretKey) :
    let p := Images.submission.run .keygen sk
    (evalWithAnswerFn h p).output = some (v3KeygenF h sk) ∧
    (evalWithAnswerFn h p).compressions = 394697 ∧
    hashCalls h p = 392602 ∧ (evalWithAnswerFn h p).cycles < CYCLE_LIMIT := by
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
