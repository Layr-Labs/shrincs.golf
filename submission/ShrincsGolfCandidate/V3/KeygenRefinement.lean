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
    regs := (RegFile.init.set .x10 (.c 0x2000)).set .x5 (.c 0) }

theorem fixedHashBases_entry (s : MachineState) (pc : Word)
    (hp : s.pc = pc) (hsrc : s.getReg .x10 = 0x2000)
    (hzero : s.getReg .x5 = 0) :
    fixedHashBases.toState s pc = s := by
  let σ : SymState := { SymState.init with regs := SymState.init.regs.set .x10 (.c 0x2000) }
  calc
    fixedHashBases.toState s pc = (σ.toState s pc).setReg .x5 0 :=
      (SymState.toState_setReg σ s pc .x5 (.c 0)).symm
    _ = ((SymState.init.toState s pc).setReg .x10 0x2000).setReg .x5 0 :=
      congrArg (fun t => t.setReg .x5 0)
        (SymState.toState_setReg SymState.init s pc .x10 (.c 0x2000)).symm
    _ = s := by
      simp only [← hp, SymState.init_toState, setReg_eq_self _ _ _ hsrc, setReg_eq_self _ _ _ hzero]

shrincs_block setup := pathRun {} image 0x1008 10 0x1000 SymState.init
shrincs_block startLeaf := pathRun {} image 0x101c 9 0x1008 SymState.init
shrincs_block prfRequest := pathRun {} image 0 18 0x101c (pin fixedHashBases .x11 64)
shrincs_block prfAnswer := pathRun {} image 0x1084 14 0x1058 SymState.init
shrincs_block stepHeader := pathRun {} image 0x1090 5 0x1084 SymState.init
shrincs_block stepBranch := symRunAux {} (Images.keygenCode.drop 36) 0x1090 1 SymState.init
shrincs_block stepRequest := pathRun {} image 0 20 0x1044 (pin fixedHashBases .x11 64)
shrincs_block stepAnswer := pathRun {} image 0x1084 14 0x1058 SymState.init
shrincs_block saveEnd := pathRun {} image 0x10a8 12 0x1094 (pin SymState.init .x10 0x2000)
shrincs_block chainNext := symRunAux {} (Images.keygenCode.drop 42) 0x10a8 1 SymState.init

private theorem codeAt_drop (pc : Word) (i : Nat)
    (base : pc.toNat = 0x1000 + 4 * i) (small : i ≤ 88) :
    CodeAt image pc (Images.keygenCode.drop i) := by
  have len : Images.keygenCode.length = 88 := rfl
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
    Steps image (loaded sk) 2 2 (setup.res.toState (loaded sk)) :=
  path_steps setup trivial (entry _ (initialState_pc _ _ _))

/-- The two fixed scratch-buffer registers are live across every leaf. -/
private structure Bases (s : MachineState) : Prop where
  src : s.getReg .x10 = 0x2000
  zero : s.getReg .x5 = 0

/-- Six request words that no store in the leaf phase writes: three PRF/chain request words, and
the header pad and checksum pad of the leaf compression request. They stay zero from the initial
memory. -/
private structure Zeros (s : MachineState) : Prop where
  r1 : s.getMem 0x2008 = 0
  r4 : s.getMem 0x2020 = 0
  r5 : s.getMem 0x2028 = 0
  r7 : s.getMem 0x2038 = 0
  l1 : s.getMem 0x2408 = 0
  l47 : s.getMem 0x2578 = 0
  w8 : s.getMem 0x3008 = 0
  w48 : s.getMem 0x3030 = 0
  w56 : s.getMem 0x3038 = 0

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

/-- The chain counter `x22` holds `16 * chain`; `addi s6, s6, -16` steps it down by one chain. -/
private theorem chain_dec (c : Nat) :
    BitVec.ofNat 64 (16 * (c + 1)) + BitVec.ofNat 64 18446744073709551600 =
      BitVec.ofNat 64 (16 * c) := by
  rw [ofNat64_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.reducePow]
  omega

private theorem chain_shift (c : Nat) :
    BitVec.ofNat 64 (16 * c) <<< (20 : Nat) = BitVec.ofNat 64 c <<< (24 : Nat) := by
  have e : 16 * c * 2 ^ 20 = c * 2 ^ 24 := by simp only [Nat.reducePow]; omega
  rw [wordShl, wordShl, e]

private theorem slot_addr' (base j : Nat) :
    BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 base = BitVec.ofNat 64 (base + 16 * j) := by
  rw [ofNat64_add, Nat.add_comm]

/-- `bne s6, zero, CHAIN` leaves the chain loop exactly after chain 0. -/
private theorem chain_pc (c : Nat) (hc : c < 22) :
    (if (BitVec.ofNat 64 (16 * c) != (0 : Word)) then (0x101c : Word) else 0x10ac) =
      if 0 < c then 0x101c else 0x10ac := by
  interval_cases c <;> rfl

/-- Chains run from 21 down to 0, and the mask is built Horner-style:
`mask <- (mask << 2) | trit`. `hornerNat f n` is the value after `n` chains. -/
private def hornerNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 4 * hornerNat f n + f (21 - n)

private def maskRev (g : Nat → Fin 3) : Nat → Word
  | 0 => 0
  | n + 1 => (maskRev g n <<< (2 : Nat)) ||| topBit64 (g (21 - n))

private theorem hornerNat_lt (f : Nat → Nat) (hf : ∀ c, f c < 4) (n : Nat) :
    hornerNat f n < 4 ^ n := by
  induction n with
  | zero => simp [hornerNat]
  | succ n ih =>
    have h1 := hf (21 - n)
    simp only [hornerNat, Nat.pow_succ]
    omega

private theorem maskRev_eq (g : Nat → Fin 3) (n : Nat) (hn : n ≤ 22) :
    maskRev g n = BitVec.ofNat 64 (hornerNat (fun c => (g c).val) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have lt := hornerNat_lt (fun c => (g c).val) (fun c => by have := (g c).isLt; omega) n
    have p : 4 ^ n ≤ 4398046511104 :=
      (Nat.pow_le_pow_right (by decide) (by omega : n ≤ 21)).trans (by decide)
    have t3 := (g (21 - n)).isLt
    simp only [maskRev, ih (by omega), hornerNat, topBit64]
    rw [BitVec.or_comm, word_or_shift _ _ 2 (by simp only [Nat.reducePow]; omega)
      (by simp only [Nat.reducePow]; omega)]
    congr 1
    simp only [Nat.reducePow]
    omega

private theorem horner_sum (f : Nat → Nat) (n : Nat) (hn : n ≤ 22) :
    hornerNat f n = ∑ j ∈ Finset.range n, f (22 - n + j) * 4 ^ j := by
  induction n with
  | zero => simp [hornerNat]
  | succ n ih =>
    rw [hornerNat, ih (by omega), Finset.sum_range_succ', Finset.mul_sum]
    have hs : ∑ j ∈ Finset.range n, 4 * (f (22 - n + j) * 4 ^ j) =
        ∑ j ∈ Finset.range n, f (22 - (n + 1) + (j + 1)) * 4 ^ (j + 1) :=
      Finset.sum_congr rfl (fun j _ => by
        rw [show 22 - (n + 1) + (j + 1) = 22 - n + j by omega, Nat.pow_succ]
        ring)
    rw [hs, show 22 - (n + 1) + 0 = 21 - n by omega, Nat.pow_zero, Nat.mul_one]

/-- After all 22 chains the Horner mask is the packed top-trit word of the compression. -/
private theorem maskRev_full (g : Nat → Fin 3) :
    maskRev g 22 = BitVec.ofNat 64 (∑ c : Fin 22, (g c.val).val * 4 ^ c.val) := by
  rw [maskRev_eq g 22 (by decide), horner_sum _ 22 le_rfl,
    Fin.sum_univ_eq_sum_range (fun c => (g c).val * 4 ^ c) 22]
  simp only [Nat.sub_self, Nat.zero_add]

private def endpointBase (c : Nat) : Word := BitVec.ofNat 64 (0x2410 + 16 * c)
private def treeBase (j : Nat) : Word := BitVec.ofNat 64 (32 + 16 * j)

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

private theorem tree_bound (j : Nat) (hj : j < 384) : 32 + 16 * j + 8 < MEMORY_BYTES := by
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
  treeBase : s.getReg .x8 = 0
  seedMem : nodeAt s 0 = seed
  hdr : s.getReg .x19 = BitVec.ofNat 64 leaf <<< 12
  ans : s.getReg .x12 = BitVec.ofNat 64 (32 + 16 * leaf)

/-- Key generation never writes below the tree array at 32, so the seed stays in memory. -/
private theorem seed_keep {s t : MachineState} {seed : Node} (h : nodeAt s 0 = seed)
    (keep : ∀ a : Word, a.toNat < 32 → t.getMem a = s.getMem a) : nodeAt t 0 = seed := by
  rw [← h]
  unfold nodeAt
  rw [keep 0 (by decide), keep (0 + 8) (by decide)]

private theorem hashArguments_chain (s : MachineState) (j : Nat) (hj : j < 384)
    (h₀ : s.getReg .x10 = 0x2000) (h₁ : s.getReg .x11 = 64) (h₂ : s.getReg .x12 = treeBase j) :
    hashArgumentsValid s = true := by
  have sz : MEMORY_BYTES = 16777216 := rfl
  have hb : (treeBase j).toNat = 32 + 16 * j := slot_low _ _ (tree_bound j hj)
  unfold hashArgumentsValid
  rw [h₀, h₁, h₂]
  simp only [rangeValid, hb, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by omega⟩, by omega⟩

/-- A chain HASH answers at the current leaf's tree slot, below every request word. -/
private theorem above_slot (s : MachineState) (digest : BitVec 256) (a : Word) {leaf : Nat}
    (hl : leaf < 384) (hd : s.getReg .x12 = treeBase leaf) (ha : 0x2000 ≤ a.toNat) :
    (writeHash s digest).getMem a = s.getMem a := by
  have hb : (treeBase leaf).toNat = 32 + 16 * leaf := slot_low _ _ (tree_bound leaf hl)
  exact writeHash_frame_above s digest a (treeBase leaf) hd (by rw [hb]; omega)

private theorem slot_answer (s : MachineState) (digest : BitVec 256) (leaf : Nat) (hl : leaf < 384)
    (hd : s.getReg .x12 = treeBase leaf) :
    (writeHash s digest).getMem (treeBase leaf) = digest.extractLsb' 0 64 ∧
    (writeHash s digest).getMem (treeBase leaf + 8) = digest.extractLsb' 64 64 ∧
    (writeHash s digest).getMem (treeBase leaf + 16) = digest.extractLsb' 128 64 ∧
    (writeHash s digest).getMem (treeBase leaf + 24) = digest.extractLsb' 192 64 := by
  have add (n m : Nat) : BitVec.ofNat 64 n + BitVec.ofNat 64 m = BitVec.ofNat 64 (n + m) :=
    ofNat64_add n m
  have ne (a b : Nat) (ha : a < 0x8000) (hb : b < 0x8000) (h : a ≠ b) :
      BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b :=
    ofNat64_ne (by omega) (by omega) h
  have e24 : treeBase leaf + 24 = BitVec.ofNat 64 (32 + 16 * leaf + 24) := add _ _
  have e16 : treeBase leaf + 16 = BitVec.ofNat 64 (32 + 16 * leaf + 16) := add _ _
  have e8 : treeBase leaf + 8 = BitVec.ofNat 64 (32 + 16 * leaf + 8) := add _ _
  rw [writeHash_words s digest _ hd, writeHash_words s digest _ hd, writeHash_words s digest _ hd,
    writeHash_words s digest _ hd, e24, e16, e8]
  unfold treeBase
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [if_neg (ne (32 + 16 * leaf) (32 + 16 * leaf + 24) (by omega) (by omega) (by omega)),
      if_neg (ne (32 + 16 * leaf) (32 + 16 * leaf + 16) (by omega) (by omega) (by omega)),
      if_neg (ne (32 + 16 * leaf) (32 + 16 * leaf + 8) (by omega) (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (ne (32 + 16 * leaf + 8) (32 + 16 * leaf + 24) (by omega) (by omega) (by omega)),
      if_neg (ne (32 + 16 * leaf + 8) (32 + 16 * leaf + 16) (by omega) (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (ne (32 + 16 * leaf + 16) (32 + 16 * leaf + 24) (by omega) (by omega) (by omega)), if_pos rfl]
  · rw [if_pos rfl]

private structure ChainRegs (s : MachineState) (leaf ch : Nat) (seed : Node) (mask : Word) : Prop where
  leaf : LeafRegs s leaf seed
  chain : s.getReg .x22 = BitVec.ofNat 64 (16 * ch)
  maskReg : s.getReg .x24 = mask

private structure ChainHead (s : MachineState) (leaf ch : Nat) (seed : Node) (mask : Word) : Prop where
  pc : s.pc = if 0 < ch then 0x101c else 0x10ac
  regs : ChainRegs s leaf ch seed mask
  argLen : s.getReg .x11 = 64
  zeros : Zeros s

private def stepNode (s : MachineState) (node : Node129) : Prop :=
  s.getReg .x25 = node.1 ∧ s.getReg .x26 = node.2.1.zeroExtend 64 ∧ s.getReg .x27 = topBit64 node.2.2

private structure StepHead (s : MachineState) (leaf ch step : Nat) (seed : Node)
    (mask : Word) (node : Node129) : Prop where
  pc : s.pc = 0x1084
  regs : ChainRegs s leaf ch seed mask
  stepReg : s.getReg .x28 = BitVec.ofNat 64 step
  limit : s.getReg .x29 = 46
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

private theorem prfAnswer_obligs {s : MachineState} {leaf : Nat} (hl : leaf < 384)
    (hd : s.getReg .x12 = treeBase leaf) : prfAnswer.res.obligs s := by
  have sz : MEMORY_BYTES = 16777216 := rfl
  have ok (o : Nat) (ho : o ≤ 24) (hm : o % 8 = 0) :
      accessValid (s.getReg .x12 + BitVec.ofNat 64 o) 8 = true := by
    rw [hd, treeBase, ofNat64_add]
    exact validDword _ (by omega) (by omega)
  simp only [prfAnswer.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  repeat' apply And.intro
  all_goals first
    | exact ok 0 (by decide) (by decide) | exact ok 8 (by decide) (by decide)
    | exact ok 16 (by decide) (by decide) | exact ok 24 (by decide) (by decide) | trivial

private theorem stepAnswer_obligs {s : MachineState} {leaf : Nat} (hl : leaf < 384)
    (hd : s.getReg .x12 = treeBase leaf) : stepAnswer.res.obligs s := by
  have sz : MEMORY_BYTES = 16777216 := rfl
  have ok (o : Nat) (ho : o ≤ 24) (hm : o % 8 = 0) :
      accessValid (s.getReg .x12 + BitVec.ofNat 64 o) 8 = true := by
    rw [hd, treeBase, ofNat64_add]
    exact validDword _ (by omega) (by omega)
  simp only [stepAnswer.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  repeat' apply And.intro
  all_goals first
    | exact ok 0 (by decide) (by decide) | exact ok 8 (by decide) (by decide)
    | exact ok 16 (by decide) (by decide) | exact ok 24 (by decide) (by decide) | trivial

private theorem prf_run (answer : Tape) (i : Nat) {s : MachineState} {leaf ch : Nat}
    {seed : Node} {mask : Word} (head : ChainHead s leaf (ch + 1) seed mask)
    (hl : leaf < 384) (hc : ch < 22) :
    ∃ t, Trace image answer i s 26 164 1 1 t ∧
      StepHead t leaf ch 0 seed mask (loNode129 (answer i (reqPrfWots 3 leaf ch 0 seed))) ∧
      ∀ a : Word, a.toNat < 32 + 16 * leaf ∨ 0x2410 ≤ a.toNat → t.getMem a = s.getMem a := by
  let b := s
  let call := prfRequest.res.toState b
  let q := reqPrfWots 3 leaf ch 0 seed
  let after := writeHash call (answer i q)
  let t := prfAnswer.res.toState after
  have go : b.pc = 0x101c := by
    change s.pc = _
    rw [head.pc, if_pos (Nat.succ_pos ch)]
  have dec : s.getReg .x22 + BitVec.ofNat 64 18446744073709551600 = BitVec.ofNat 64 (16 * ch) := by
    rw [head.regs.chain]
    exact chain_dec ch
  have pre : Steps image b 14 14 call := path_steps prfRequest trivial
    (pin_entry (fixedHashBases_entry b _ go head.regs.leaf.bases.src head.regs.leaf.bases.zero) head.argLen)
  have packet : hashInput call = q := by
    rw [hashInput_block1 call rfl rfl]
    change qBlock1 (((s.getReg .x19) ||| (0x305 : Word)) |||
        ((s.getReg .x22 + BitVec.ofNat 64 18446744073709551600) <<< 20))
      (s.getMem 0x2008) (s.getMem 0) (s.getMem 8) (s.getMem 0x2020) (s.getMem 0x2028) 0
      (s.getMem 0x2038) = _
    rw [head.zeros.r1, head.zeros.r4, head.zeros.r5, head.zeros.r7, head.regs.leaf.hdr, dec, chain_shift,
      prf_header' _ _ hl hc,
      show s.getMem 0 = seed.1 from congrArg Prod.fst head.regs.leaf.seedMem,
      show s.getMem 8 = seed.2 from congrArg Prod.snd head.regs.leaf.seedMem]
    rfl
  have hashCall : Trace image answer i call 1 130 1 1 after :=
    Trace.oneHash (path_ecall prfRequest trivial rfl) rfl
      (hashArguments_chain call leaf hl rfl rfl head.regs.leaf.ans) packet (by change 0 < 6; decide)
  have post : Steps image after 11 20 t := path_steps prfAnswer (prfAnswer_obligs hl head.regs.leaf.ans) (entry _ rfl)
  have keep : ∀ a : Word, a.toNat < 32 + 16 * leaf ∨ 0x2410 ≤ a.toNat → t.getMem a = s.getMem a := by
    intro a ha
    change after.getMem a = s.getMem a
    have hb : (treeBase leaf).toNat = 32 + 16 * leaf := slot_low _ _ (tree_bound leaf hl)
    rw [writeHash_frame_outside call (answer i q) a (treeBase leaf) head.regs.leaf.ans
      (by rw [hb]; exact lt_trans (by omega : 32 + 16 * leaf + 24 < 0x8000) (by decide))
      (by rcases ha with h | h
          · exact Or.inl (by rw [hb]; omega)
          · exact Or.inr (by rw [hb]; omega))]
    exact result_frame_outside_constants prfRequest.res b 0x2000 0x2410 a
      (by rcases ha with h | h
          · exact Or.inl (by omega)
          · exact Or.inr h) (by decide)
  refine ⟨t, Trace.ordinary pre (hashCall.trans (.ofSteps post)),
    ⟨rfl, ⟨⟨⟨rfl, rfl⟩, head.regs.leaf.leafReg, head.regs.leaf.leafLimit,
      head.regs.leaf.treeBase, seed_keep head.regs.leaf.seedMem (fun a ha => keep a (Or.inl (by omega))), head.regs.leaf.hdr, head.regs.leaf.ans⟩,
      (by change s.getReg .x22 + BitVec.ofNat 64 18446744073709551600 = _; exact dec),
      head.regs.maskReg⟩, rfl, rfl, ?_, rfl, (by
      change (((s.getReg .x19) ||| (0x305 : Word)) |||
        ((s.getReg .x22 + BitVec.ofNat 64 18446744073709551600) <<< 20)) + 0x13 = _
      rw [head.regs.leaf.hdr, dec, chain_shift]
      exact step_base _ _ hl hc),
      ⟨(by change after.getMem 0x2008 = 0; rw [above_slot call (answer i q) 0x2008 hl head.regs.leaf.ans (by decide)]; exact head.zeros.r1),
       (by change after.getMem 0x2020 = 0; rw [above_slot call (answer i q) 0x2020 hl head.regs.leaf.ans (by decide)]; exact head.zeros.r4),
       (by change after.getMem 0x2028 = 0; rw [above_slot call (answer i q) 0x2028 hl head.regs.leaf.ans (by decide)]; exact head.zeros.r5),
       (by change after.getMem 0x2038 = 0; rw [above_slot call (answer i q) 0x2038 hl head.regs.leaf.ans (by decide)]; exact head.zeros.r7),
       (by change after.getMem 0x2408 = 0; rw [above_slot call (answer i q) 0x2408 hl head.regs.leaf.ans (by decide)]; exact head.zeros.l1),
       (by change after.getMem 0x2578 = 0; rw [above_slot call (answer i q) 0x2578 hl head.regs.leaf.ans (by decide)]; exact head.zeros.l47),
       (by change after.getMem 0x3008 = 0; rw [above_slot call (answer i q) 0x3008 hl head.regs.leaf.ans (by decide)]; exact head.zeros.w8),
       (by change after.getMem 0x3030 = 0; rw [above_slot call (answer i q) 0x3030 hl head.regs.leaf.ans (by decide)]; exact head.zeros.w48),
       (by change after.getMem 0x3038 = 0; rw [above_slot call (answer i q) 0x3038 hl head.regs.leaf.ans (by decide)]; exact head.zeros.w56)⟩⟩, keep⟩
  · have hd : call.getReg .x12 = treeBase leaf := head.regs.leaf.ans
    have ha : after.getReg .x12 = treeBase leaf := (writeHash_reg call _ .x12).trans hd
    obtain ⟨w0, w1, w2, w3⟩ := slot_answer call (answer i q) leaf hl hd
    change after.getMem (after.getReg .x12) = _ ∧
      (after.getMem (after.getReg .x12 + 8) <<< (1 : Nat)) >>> (1 : Nat) = _ ∧
      rv64_remu (rv64_remu (after.getMem (after.getReg .x12 + 16)) 3#64 +
        rv64_remu (after.getMem (after.getReg .x12 + 24)) 3#64) 3#64 = _
    rw [ha, w0, w1, w2, w3]
    exact ⟨rfl, digest_lo63_shift _, digest_trit_remu _⟩

private theorem chain_step (answer : Tape) (i : Nat) {s : MachineState} {leaf ch step : Nat}
    {seed : Node} {mask : Word} {node : Node129} (head : StepHead s leaf ch step seed mask node)
    (hl : leaf < 384) (hc : ch < 22) (hs : step < 45) :
    ∃ t, Trace image answer i s 20 158 1 1 t ∧
      StepHead t leaf ch (step + 1) seed mask
        (loNode129 (answer i (reqWotsStep 3 leaf ch step 0 node))) ∧
      ∀ a : Word, a.toNat < 32 + 16 * leaf ∨ 0x2410 ≤ a.toNat → t.getMem a = s.getMem a := by
  let h := stepHeader.res.toState s
  let b := stepBranch.res.toState h
  let call := stepRequest.res.toState b
  let q := reqWotsStep 3 leaf ch step 0 node
  let after := writeHash call (answer i q)
  let t := stepAnswer.res.toState after
  have header : Steps image s 3 3 h := path_steps stepHeader trivial (entry _ head.pc)
  have branch : Steps image h 1 1 b :=
    block_steps stepBranch (codeAt_drop 0x1090 36 rfl (by decide)) trivial (entry _ rfl)
  have go : b.pc = 0x1044 := by
    change (if BitVec.ult (s.getReg .x28 + BitVec.ofNat 64 1) (s.getReg .x29) then (0x1044 : Word) else 0x1094) = _
    rw [head.stepReg, head.limit, ofNat64_add]
    change (if BitVec.ult (BitVec.ofNat 64 (step + 1)) (BitVec.ofNat 64 46) then (0x1044 : Word) else 0x1094) = _
    rw [wordUlt (by omega) (by decide)]
    simp [show step + 1 < 46 by omega]
  have pre : Steps image b 4 4 call := path_steps stepRequest trivial
    (pin_entry (fixedHashBases_entry b _ go head.regs.leaf.bases.src head.regs.leaf.bases.zero) head.argLen)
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
      (hashArguments_chain call leaf hl rfl rfl head.regs.leaf.ans) packet (by change 0 < 6; decide)
  have post : Steps image after 11 20 t := path_steps stepAnswer (stepAnswer_obligs hl head.regs.leaf.ans) (entry _ rfl)
  have keep : ∀ a : Word, a.toNat < 32 + 16 * leaf ∨ 0x2410 ≤ a.toNat → t.getMem a = s.getMem a := by
    intro a ha
    change after.getMem a = s.getMem a
    have hb : (treeBase leaf).toNat = 32 + 16 * leaf := slot_low _ _ (tree_bound leaf hl)
    rw [writeHash_frame_outside call (answer i q) a (treeBase leaf) head.regs.leaf.ans
      (by rw [hb]; exact lt_trans (by omega : 32 + 16 * leaf + 24 < 0x8000) (by decide))
      (by rcases ha with h | h
          · exact Or.inl (by rw [hb]; omega)
          · exact Or.inr (by rw [hb]; omega))]
    exact result_frame_outside_constants stepRequest.res b 0x2000 0x2410 a
      (by rcases ha with h | h
          · exact Or.inl (by omega)
          · exact Or.inr h) (by decide)
  refine ⟨t, Trace.ordinary ((header.trans branch).trans pre) (hashCall.trans (.ofSteps post)),
    ⟨rfl, ⟨⟨⟨rfl, rfl⟩, head.regs.leaf.leafReg, head.regs.leaf.leafLimit,
      head.regs.leaf.treeBase, seed_keep head.regs.leaf.seedMem (fun a ha => keep a (Or.inl (by omega))), head.regs.leaf.hdr, head.regs.leaf.ans⟩, head.regs.chain,
      head.regs.maskReg⟩, ?_, head.limit, ?_, rfl, head.hdr,
      ⟨(by change after.getMem 0x2008 = 0; rw [above_slot call (answer i q) 0x2008 hl head.regs.leaf.ans (by decide)]; exact head.zeros.r1),
       (by change after.getMem 0x2020 = 0; rw [above_slot call (answer i q) 0x2020 hl head.regs.leaf.ans (by decide)]; exact head.zeros.r4),
       (by change after.getMem 0x2028 = 0; rw [above_slot call (answer i q) 0x2028 hl head.regs.leaf.ans (by decide)]; exact head.zeros.r5),
       (by change after.getMem 0x2038 = 0; rw [above_slot call (answer i q) 0x2038 hl head.regs.leaf.ans (by decide)]; exact head.zeros.r7),
       (by change after.getMem 0x2408 = 0; rw [above_slot call (answer i q) 0x2408 hl head.regs.leaf.ans (by decide)]; exact head.zeros.l1),
       (by change after.getMem 0x2578 = 0; rw [above_slot call (answer i q) 0x2578 hl head.regs.leaf.ans (by decide)]; exact head.zeros.l47),
       (by change after.getMem 0x3008 = 0; rw [above_slot call (answer i q) 0x3008 hl head.regs.leaf.ans (by decide)]; exact head.zeros.w8),
       (by change after.getMem 0x3030 = 0; rw [above_slot call (answer i q) 0x3030 hl head.regs.leaf.ans (by decide)]; exact head.zeros.w48),
       (by change after.getMem 0x3038 = 0; rw [above_slot call (answer i q) 0x3038 hl head.regs.leaf.ans (by decide)]; exact head.zeros.w56)⟩⟩, keep⟩
  · change s.getReg .x28 + BitVec.ofNat 64 1 = _
    rw [head.stepReg, ofNat64_add]
  · have hd : call.getReg .x12 = treeBase leaf := head.regs.leaf.ans
    have ha : after.getReg .x12 = treeBase leaf := (writeHash_reg call _ .x12).trans hd
    obtain ⟨w0, w1, w2, w3⟩ := slot_answer call (answer i q) leaf hl hd
    change after.getMem (after.getReg .x12) = _ ∧
      (after.getMem (after.getReg .x12 + 8) <<< (1 : Nat)) >>> (1 : Nat) = _ ∧
      rv64_remu (rv64_remu (after.getMem (after.getReg .x12 + 16)) 3#64 +
        rv64_remu (after.getMem (after.getReg .x12 + 24)) 3#64) 3#64 = _
    rw [ha, w0, w1, w2, w3]
    exact ⟨rfl, digest_lo63_shift _, digest_trit_remu _⟩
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
    ∃ t, Trace image answer i s (20 * n) (158 * n) n n t ∧
      StepHead t leaf chain 45 seed mask (chainOn answer leaf chain n i step node) ∧
      ∀ a : Word, a.toNat < 32 + 16 * leaf ∨ 0x2410 ≤ a.toNat → t.getMem a = s.getMem a := by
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
  let j := i + 46 * (21 - c)
  chainOn answer leaf c 45 (j + 1) 0 (loNode129 (answer j (reqPrfWots 3 leaf c 0 seed)))

/-- The top trits of the chain ends, as the Horner mask reads them. -/
private abbrev endTrits (answer : Tape) (i leaf : Nat) (seed : Node) : Nat → Fin 3 :=
  fun c => (endsOn answer i leaf seed c).2.2

private theorem chain_save (answer : Tape) (i : Nat) {s : MachineState} {leaf c : Nat}
    {seed : Node} (head : ChainHead s leaf (c + 1) seed (maskRev (endTrits answer i leaf seed) (21 - c)))
    (hl : leaf < 384) (hc : c < 22) :
    ∃ t, Trace image answer (i + 46 * (21 - c)) s 936 7284 46 46 t ∧
      ChainHead t leaf c seed (maskRev (endTrits answer i leaf seed) (21 - c + 1)) ∧
      (∀ j < 22, arrayNode t 0x2410 j =
        if j = c then node129To128 (endsOn answer i leaf seed c) else arrayNode s 0x2410 j) ∧
      ∀ a : Word, a.toNat < 32 + 16 * leaf → t.getMem a = s.getMem a := by
  let j := i + 46 * (21 - c)
  let n := endsOn answer i leaf seed c
  obtain ⟨beg, prf, start, keep₁⟩ := prf_run answer j head hl hc
  obtain ⟨done, steps, finish, keep₂⟩ := chain_loop answer leaf c hl hc 45 (j + 1) 0 rfl beg _ _ _ start
  let h := stepHeader.res.toState done
  let b := stepBranch.res.toState h
  let t0 := saveEnd.res.toState b
  let t := chainNext.res.toState t0
  have br : Steps image done 4 4 b :=
    (path_steps stepHeader trivial (entry _ finish.pc)).trans
      (block_steps stepBranch (codeAt_drop 0x1090 36 rfl (by decide)) trivial (entry _ rfl))
  have go : b.pc = 0x1094 := by
    change (if BitVec.ult (done.getReg .x28 + BitVec.ofNat 64 1) (done.getReg .x29) then (0x1044 : Word) else 0x1094) = _
    rw [finish.stepReg, finish.limit]
    rfl
  have reg : b.getReg .x22 = BitVec.ofNat 64 (16 * c) := finish.regs.chain
  have lo : b.getReg .x22 + 0x2410 = endpointBase c := by rw [reg]; exact slot_addr' _ _
  have hi : b.getReg .x22 + 0x2418 = endpointBase c + 8 := by
    rw [← lo, BitVec.add_assoc]
    rfl
  have bound (x : Nat) (hx : x < 22) : 0x2410 + 16 * x + 16 ≤ MEMORY_BYTES := by
    have sz : MEMORY_BYTES = 16777216 := rfl
    omega
  have valid : saveEnd.res.obligs b := by
    change accessValid (b.getReg .x22 + 0x2418) 8 = true ∧
      accessValid (b.getReg .x22 + 0x2410) 8 = true
    rw [lo, hi]
    exact And.comm.mp (slot_valid _ _ (by decide) (bound c hc))
  have store : Steps image b 5 5 t0 :=
    path_steps saveEnd valid (pin_entry (entry _ go) finish.regs.leaf.bases.src)
  have next : Steps image t0 1 1 t :=
    block_steps chainNext (codeAt_drop 0x10a8 42 rfl (by decide)) trivial (entry _ rfl)
  have tpc : t.pc = if 0 < c then 0x101c else 0x10ac := by
    change (if (t0.getReg .x22 != 0) then (0x101c : Word) else 0x10ac) = _
    rw [show t0.getReg .x22 = BitVec.ofNat 64 (16 * c) from reg]
    exact chain_pc c hc
  have data : stepNode b n := finish.data
  have write (a : Word) (ha : 0x2410 ≤ a.toNat) :
      t.getMem a = writeNode s (endpointBase c) (node129To128 n) a := by
    change (if a = b.getReg .x22 + 0x2418 then b.getReg .x26
      else if a = b.getReg .x22 + 0x2410 then b.getReg .x25 else b.getMem a) = _
    rw [lo, hi, data.1, data.2.1, show b.getMem a = s.getMem a from (keep₂ a (Or.inr ha)).trans (keep₁ a (Or.inr ha))]
    rfl
  have away (a : Word) (ha : a.toNat < 0x2410 ∨ 0x2570 ≤ a.toNat) : t.getMem a = done.getMem a := by
    have hb : (endpointBase c).toNat = 0x2410 + 16 * c := smallWord _ (by have := bound c hc; omega)
    have hb8 : (endpointBase c + 8).toNat = 0x2410 + 16 * c + 8 :=
      slot_high _ _ (by have := bound c hc; omega)
    change (if a = b.getReg .x22 + 0x2418 then b.getReg .x26
      else if a = b.getReg .x22 + 0x2410 then b.getReg .x25 else b.getMem a) = _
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
     (away 0x2408 (Or.inl (by decide))).trans finish.zeros.l1,
     (away 0x2578 (Or.inr (by decide))).trans finish.zeros.l47,
     (away 0x3008 (Or.inr (by decide))).trans finish.zeros.w8,
     (away 0x3030 (Or.inr (by decide))).trans finish.zeros.w48,
     (away 0x3038 (Or.inr (by decide))).trans finish.zeros.w56⟩
  refine ⟨t, (prf.trans (steps.trans (.ofSteps ((br.trans store).trans next)))).costs
    (by decide) (by decide) (by decide) (by decide), ?_, ?_, ?_⟩
  · refine ⟨tpc, ⟨⟨⟨rfl, finish.regs.leaf.bases.zero⟩, finish.regs.leaf.leafReg, finish.regs.leaf.leafLimit,
      finish.regs.leaf.treeBase, seed_keep head.regs.leaf.seedMem (fun a ha => by
        rw [away a (Or.inl (by omega))]
        exact (keep₂ a (Or.inl (by omega))).trans (keep₁ a (Or.inl (by omega)))), finish.regs.leaf.hdr, finish.regs.leaf.ans⟩,
      reg, ?_⟩, finish.argLen, saveZeros⟩
    change (b.getReg .x24 <<< (2 : Nat)) ||| b.getReg .x27 = _
    rw [show b.getReg .x24 = _ from finish.regs.maskReg, data.2.2]
    show _ = (maskRev (endTrits answer i leaf seed) (21 - c) <<< (2 : Nat)) |||
      topBit64 (endTrits answer i leaf seed (21 - (21 - c)))
    rw [show 21 - (21 - c) = c by omega]
  · intro k hk
    have h₁ : 0x2410 + 16 * c + 8 < MEMORY_BYTES := by have := bound c hc; omega
    have h₂ : 0x2410 + 16 * k + 8 < MEMORY_BYTES := by have := bound k hk; omega
    exact arrayNode_store h₁ h₂ (write _ (by rw [slot_low _ _ h₂]; omega))
      (write _ (by rw [slot_high _ _ h₂]; omega))
  · intro a ha
    rw [away a (Or.inl (by omega))]
    exact (keep₂ a (Or.inl ha)).trans (keep₁ a (Or.inl ha))

private theorem chain_batch (answer : Tape) (i leaf : Nat) (seed : Node) (hl : leaf < 384)
    (s : MachineState) (start : ChainHead s leaf 22 seed (maskRev (endTrits answer i leaf seed) 0))
    (n : Nat) (hn : n ≤ 22) :
    ∃ t, Trace image answer i s (936 * n) (7284 * n) (46 * n) (46 * n) t ∧
      ChainHead t leaf (22 - n) seed (maskRev (endTrits answer i leaf seed) n) ∧
      (∀ j < 22, arrayNode t 0x2410 j = if 22 - n ≤ j then node129To128 (endsOn answer i leaf seed j)
        else arrayNode s 0x2410 j) ∧
      ∀ a : Word, a.toNat < 32 + 16 * leaf → t.getMem a = s.getMem a := by
  induction n with
  | zero => exact ⟨s, .empty _ _, start, fun j hj => by rw [if_neg (by omega)], fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨m, prev, head, table, keep⟩ := ih (by omega)
    have e1 : 22 - n = (21 - n) + 1 := by omega
    have e2 : 21 - (21 - n) = n := by omega
    have head' : ChainHead m leaf ((21 - n) + 1) seed
        (maskRev (endTrits answer i leaf seed) (21 - (21 - n))) := by
      rw [e2, ← e1]
      exact head
    obtain ⟨t, next, done, update, frame⟩ := chain_save answer i head' hl (by omega)
    rw [e2] at next done
    have e3 : 22 - (n + 1) = 21 - n := by omega
    refine ⟨t, (prev.trans next).costs (by omega) (by omega) (by omega) (by omega), by rw [e3]; exact done, ?_,
      fun a ha => (frame a ha).trans (keep a ha)⟩
    intro j hj
    rw [update j hj]
    by_cases h : j = 21 - n
    · subst h
      rw [if_pos rfl, if_pos (by omega)]
    · rw [if_neg h, table j hj]
      have eq : 22 - n ≤ j ↔ 22 - (n + 1) ≤ j := by omega
      simp only [eq]

private def leafOn (answer : Tape) (i leaf : Nat) (seed : Node) : Node :=
  loNode (answer (i + 1012) (reqWotsCompress 22 (by decide) 3 leaf 0
    (fun c => endsOn answer i leaf seed c.val)))

private theorem leafOn_const (h : Hash) (i leaf : Nat) (seed : Node) :
    leafOn (fun _ => h) i leaf seed = wotsLeafRootF h seed layer 0 leaf := by
  have eqEnds : (fun c : Fin 22 => endsOn (fun _ => h) i leaf seed c.val) =
      (fun c : Fin 22 => wotsChainF h layer leaf c.val 0 (wotsSkF h seed layer 0 leaf c.val) 0 45) :=
    funext (fun c => chainOn_const h leaf c.val 45 (i + 46 * (21 - c.val) + 1) 0
      (loNode129 (h (reqPrfWots 3 leaf c.val 0 seed))))
  unfold leafOn
  rw [eqEnds]
  rfl

shrincs_block leafPacket := pathRun {} image 0 11 0x10ac (pin fixedHashBases .x8 0)
shrincs_block saveLeaf := pathRun {} image 0x10cc 5 0x10c4 SymState.init
shrincs_block leafNext := symRunAux {} (Images.keygenCode.drop 51) 0x10cc 1 SymState.init

private theorem slot_ne (a b : Nat) (ha : a < 0x8000) (hb : b < 0x8000) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b :=
  ofNat64_ne (by omega) (by omega) h

private theorem tree_bound' (j : Nat) (hj : j < 400) : 32 + 16 * j + 8 < MEMORY_BYTES := by
  have sz : MEMORY_BYTES = 16777216 := rfl
  omega

private theorem hashArguments_leaf (s : MachineState) (j : Nat) (hj : j < 384)
    (h₀ : s.getReg .x10 = 0x2400) (h₁ : s.getReg .x11 = 384) (h₂ : s.getReg .x12 = treeBase j) :
    hashArgumentsValid s = true := by
  have sz : MEMORY_BYTES = 16777216 := rfl
  have hb : (treeBase j).toNat = 32 + 16 * j := slot_low _ _ (tree_bound' j (by omega))
  unfold hashArgumentsValid
  rw [h₀, h₁, h₂]
  simp only [rangeValid, hb, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by omega⟩, by omega⟩

/-- HASH at slot `j` writes the answer's low node there and its high half into slot `j + 1`; every
other slot is unchanged. -/
private theorem slot_after_hash (s : MachineState) (digest : BitVec 256) (j k : Nat)
    (hj : j < 385) (hk : k < 400) (hd : s.getReg .x12 = treeBase j) (hne : k ≠ j + 1) :
    arrayNode (writeHash s digest) 32 k =
      if k = j then loNode digest else arrayNode s 32 k := by
  have add (n m : Nat) : BitVec.ofNat 64 n + BitVec.ofNat 64 m = BitVec.ofNat 64 (n + m) :=
    ofNat64_add n m
  have e24 : treeBase j + 24 = BitVec.ofNat 64 (32 + 16 * j + 24) := add _ _
  have e16 : treeBase j + 16 = BitVec.ofNat 64 (32 + 16 * j + 16) := add _ _
  have e8 : treeBase j + 8 = BitVec.ofNat 64 (32 + 16 * j + 8) := add _ _
  have k8 : BitVec.ofNat 64 (32 + 16 * k) + 8 = BitVec.ofNat 64 (32 + 16 * k + 8) := add _ _
  unfold arrayNode nodeAt
  rw [writeHash_words s digest _ hd, writeHash_words s digest _ hd, e24, e16, e8, k8]
  unfold treeBase
  by_cases same : k = j
  · subst same
    rw [if_pos rfl,
      if_neg (slot_ne (32 + 16 * k) (32 + 16 * k + 24) (by omega) (by omega) (by omega)),
      if_neg (slot_ne (32 + 16 * k) (32 + 16 * k + 16) (by omega) (by omega) (by omega)),
      if_neg (slot_ne (32 + 16 * k) (32 + 16 * k + 8) (by omega) (by omega) (by omega)),
      if_pos rfl,
      if_neg (slot_ne (32 + 16 * k + 8) (32 + 16 * k + 24) (by omega) (by omega) (by omega)),
      if_neg (slot_ne (32 + 16 * k + 8) (32 + 16 * k + 16) (by omega) (by omega) (by omega)),
      if_pos rfl]
    rfl
  · rw [if_neg same,
      if_neg (slot_ne (32 + 16 * k) (32 + 16 * j + 24) (by omega) (by omega) (by omega)),
      if_neg (slot_ne (32 + 16 * k) (32 + 16 * j + 16) (by omega) (by omega) (by omega)),
      if_neg (slot_ne (32 + 16 * k) (32 + 16 * j + 8) (by omega) (by omega) (by omega)),
      if_neg (slot_ne (32 + 16 * k) (32 + 16 * j) (by omega) (by omega) (by omega)),
      if_neg (slot_ne (32 + 16 * k + 8) (32 + 16 * j + 24) (by omega) (by omega) (by omega)),
      if_neg (slot_ne (32 + 16 * k + 8) (32 + 16 * j + 16) (by omega) (by omega) (by omega)),
      if_neg (slot_ne (32 + 16 * k + 8) (32 + 16 * j + 8) (by omega) (by omega) (by omega)),
      if_neg (slot_ne (32 + 16 * k + 8) (32 + 16 * j) (by omega) (by omega) (by omega))]

private theorem arrayNode_frame {s t : MachineState} (j : Nat) (hj : j < 384)
    (frame : ∀ a : Word, a.toNat < 0x2000 → t.getMem a = s.getMem a) :
    arrayNode t 32 j = arrayNode s 32 j := by
  apply Prod.ext
  · change t.getMem _ = s.getMem _
    exact frame _ (tree_low j hj)
  · change t.getMem (_ + 8) = s.getMem (_ + 8)
    exact frame _ (tree_high j hj)


private theorem compress_header (leaf : Nat) (hl : leaf < 384) :
    (0x31c : Word) ||| (BitVec.ofNat 64 leaf <<< 12) = w0WotsCompress 3 leaf := by
  change BitVec.ofNat 64 0x31c ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega)]
  unfold w0WotsCompress
  rw [Nat.mod_eq_of_lt (by omega : leaf < 4096)]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]

private theorem copy_steps (s : MachineState) (pc : s.pc = 0x10ac) (base : Bases s)
    (hbase : s.getReg .x8 = 0) :
    Steps image s 5 5 (leafPacket.res.toState s) :=
  path_steps leafPacket trivial
    (pin_entry (fixedHashBases_entry _ _ pc base.src base.zero) hbase)

set_option maxHeartbeats 800000 in
private theorem leaf_hash_frame (s : MachineState) (w0 w1 : Word) (l : Nat) (hl : l ≤ 22) (ends : Fin l → Node129)
    (source : s.getReg .x10 = 0x2400) (len : s.getReg .x11 = 384)
    (words : ∀ i : Fin 48, s.getMem (BitVec.ofNat 64 (0x2400 + 8 * i.val)) =
      if h0 : i.val = 0 then w0
      else if h1 : i.val = 1 then w1
      else if h : i.val < 2 + 2 * l then
        let c : Fin l := ⟨(i.val - 2) / 2, by omega⟩
        if (i.val - 2) % 2 = 0 then (ends c).1 else (ends c).2.1.zeroExtend 64
      else if i.val = 46 then wotsTopMask ends
      else 0) :
    hashInput s = qBlock6 l hl w0 w1 ends := by
  rw [hashInput_words s 0x2400 5 source len (by decide) (by decide)]
  unfold qBlock6 packWords
  refine congrArg (fun sum => (⟨5, BitVec.ofNat 3072 sum⟩ : Query)) ?_
  exact Finset.sum_congr rfl fun i _ => congrArg (fun w : Word => w.toNat * 2 ^ (64 * i.val)) (words i)

private theorem copy_packet (s : MachineState) (leaf : Nat) (hl : leaf < 384)
    (hreg : s.getReg .x19 = BitVec.ofNat 64 leaf <<< 12) (ends : Fin 22 → Node129)
    (data : ∀ c : Fin 22, arrayNode s 0x2410 c.val = node129To128 (ends c))
    (mask : s.getReg .x24 = wotsTopMask ends)
    (z1 : s.getMem 0x2408 = 0) (z47 : s.getMem 0x2578 = 0) :
    hashInput (leafPacket.res.toState s) =
      reqWotsCompress 22 (by decide) 3 leaf 0 ends := by
  let t := leafPacket.res.toState s
  apply leaf_hash_frame t (w0WotsCompress 3 leaf) 0 22 (by decide) ends rfl rfl
  intro i
  have word0 : t.getMem 0x2400 = w0WotsCompress 3 leaf := by
    change (s.getReg .x19) ||| (0x31c : Word) = _
    rw [hreg, BitVec.or_comm, compress_header _ hl]
  have copied (j : Fin 44) : t.getMem (BitVec.ofNat 64 (0x2410 + 8 * j.val)) =
      if j.val % 2 = 0 then (arrayNode s 0x2410 (j.val / 2)).1
      else (arrayNode s 0x2410 (j.val / 2)).2 := by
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
    have addr : 0x2400 + 8 * i.val = 0x2410 + 8 * j.val := by dsimp [j]; omega
    rw [addr, copied]
    let c : Fin 22 := ⟨j.val / 2, by have := j.isLt; omega⟩
    have lo : (arrayNode s 0x2410 (j.val / 2)).1 = (ends c).1 := congrArg Prod.fst (data c)
    have hi : (arrayNode s 0x2410 (j.val / 2)).2 = (ends c).2.1.zeroExtend 64 := congrArg Prod.snd (data c)
    change (if j.val % 2 = 0 then _ else _) = (if j.val % 2 = 0 then (ends c).1 else (ends c).2.1.zeroExtend 64)
    rw [lo, hi]
  · rename_i _ _ h
    split
    · rename_i hi
      rw [hi]
      exact mask
    · rename_i hi
      rw [show i.val = 47 by omega]
      exact z47

private theorem arrayNode_below {s t : MachineState} (j leaf : Nat) (hj : j < leaf) (hl : leaf < 384)
    (frame : ∀ a : Word, a.toNat < 32 + 16 * leaf → t.getMem a = s.getMem a) :
    arrayNode t 32 j = arrayNode s 32 j := by
  apply Prod.ext
  · change t.getMem _ = s.getMem _
    exact frame _ (by rw [slot_low _ _ (tree_bound j (by omega))]; omega)
  · change t.getMem (_ + 8) = s.getMem (_ + 8)
    exact frame _ (by rw [slot_high _ _ (tree_bound j (by omega))]; omega)

private theorem copy_treeFrame (s : MachineState) (a : Word) (ha : a.toNat < 0x2000) :
    (leafPacket.res.toState s).getMem a = s.getMem a :=
  result_frame_outside_constants _ _ 0x2000 0x8000 a (Or.inl ha) (by decide)

private structure LeafHead (s : MachineState) (leaf : Nat) (seed : Node) : Prop where
  pc : s.pc = if leaf < 384 then 0x1008 else 0x10d0
  zero : s.getReg .x5 = 0
  leafReg : s.getReg .x9 = BitVec.ofNat 64 leaf
  leafLimit : s.getReg .x18 = 384
  treeBase : s.getReg .x8 = 0
  seedMem : nodeAt s 0 = seed
  zeros : Zeros s
  ans : s.getReg .x12 = BitVec.ofNat 64 (32 + 16 * leaf)

private theorem leaf_run (answer : Tape) (i : Nat) {s : MachineState} {leaf : Nat}
    {seed : Node} (state : LeafHead s leaf seed) (hl : leaf < 384) :
    ∃ t, Trace image answer i s 20606 161041 1018 1013 t ∧ LeafHead t (leaf + 1) seed ∧
      arrayNode t 32 leaf = leafOn answer i leaf seed ∧
      ∀ j, j < leaf → arrayNode t 32 j = arrayNode s 32 j := by
  let next := s
  have go : next.pc = 0x1008 := by
    change s.pc = _
    rw [state.pc, if_pos hl]
  let first := startLeaf.res.toState next
  have prep : Steps image next 5 5 first := path_steps startLeaf trivial (entry _ go)
  have head : ChainHead first leaf 22 seed (maskRev (endTrits answer i leaf seed) 0) :=
    ⟨rfl, ⟨⟨⟨rfl, state.zero⟩, state.leafReg,
      state.leafLimit, state.treeBase, state.seedMem,
      (by change s.getReg .x9 <<< 12 = _; rw [state.leafReg]), state.ans⟩, rfl, rfl⟩, rfl,
      ⟨state.zeros.r1, state.zeros.r4, state.zeros.r5, state.zeros.r7, state.zeros.l1, state.zeros.l47,
       state.zeros.w8, state.zeros.w48, state.zeros.w56⟩⟩
  obtain ⟨ends, chains, done, endTable, treeFrame⟩ := chain_batch answer i leaf seed hl first head 22 (by decide)
  let b := ends
  have takeBranch : b.pc = 0x10ac := done.pc
  let call := leafPacket.res.toState b
  have copy : Steps image b 5 5 call :=
    copy_steps b takeBranch ⟨done.regs.leaf.bases.src, done.regs.leaf.bases.zero⟩
      done.regs.leaf.treeBase
  let q := reqWotsCompress 22 (by decide) 3 leaf 0 (fun c => endsOn answer i leaf seed c.val)
  have packet : hashInput call = q := by
    apply copy_packet b leaf hl done.regs.leaf.hdr _ _
      (done.regs.maskReg.trans (maskRev_full (endTrits answer i leaf seed))) done.zeros.l1 done.zeros.l47
    intro c
    change arrayNode ends 0x2410 c.val = _
    rw [endTable _ c.isLt, if_pos (by omega)]
  have hleaf : b.getReg .x9 = BitVec.ofNat 64 leaf := done.regs.leaf.leafReg
  have dstReg : call.getReg .x12 = treeBase leaf := done.regs.leaf.ans
  let after := writeHash call (answer (i + 1012) q)
  have hashCall : Trace image answer (i + 1012) call 1 780 6 1 after :=
    Trace.oneHash (path_ecall leafPacket trivial rfl) rfl
      (hashArguments_leaf call leaf hl rfl rfl dstReg)
      packet (by change 5 < 6; decide)
  let t0 := saveLeaf.res.toState after
  let t := leafNext.res.toState t0
  have save : Steps image after 2 2 t0 := path_steps saveLeaf trivial (entry _ rfl)
  have back : Steps image t0 1 1 t :=
    block_steps leafNext (codeAt_drop 0x10cc 51 rfl (by decide)) trivial (entry _ rfl)
  have lpc : t.pc = if leaf + 1 < 384 then 0x1008 else 0x10d0 := by
    change (if BitVec.ult (t0.getReg .x9) (t0.getReg .x18) then (0x1008 : Word) else 0x10d0) = _
    rw [show t0.getReg .x9 = BitVec.ofNat 64 (leaf + 1) by
          change b.getReg .x9 + BitVec.ofNat 64 1 = _
          rw [hleaf, ofNat64_add],
        show t0.getReg .x18 = BitVec.ofNat 64 384 from done.regs.leaf.leafLimit, wordUlt (by omega) (by decide)]
    by_cases h : leaf + 1 < 384 <;> simp [h]
  have hb : (treeBase leaf).toNat = 32 + 16 * leaf := slot_low _ _ (tree_bound leaf hl)
  have saveLow (a : Word) (ha : 0x2000 ≤ a.toNat) : t.getMem a = call.getMem a := by
    change after.getMem a = _
    exact writeHash_frame_outside call _ a (treeBase leaf) dstReg
      (by rw [hb]; exact lt_trans (by omega : 32 + 16 * leaf + 24 < 0x8000) (by decide))
      (Or.inr (by rw [hb]; omega))
  have leafZeros : Zeros t :=
    ⟨by rw [saveLow 0x2008 (by decide)]; exact done.zeros.r1,
     by rw [saveLow 0x2020 (by decide)]; exact done.zeros.r4,
     by rw [saveLow 0x2028 (by decide)]; exact done.zeros.r5,
     by rw [saveLow 0x2038 (by decide)]; exact done.zeros.r7,
     by rw [saveLow 0x2408 (by decide)]; exact done.zeros.l1,
     by rw [saveLow 0x2578 (by decide)]; exact done.zeros.l47,
     by rw [saveLow 0x3008 (by decide)]; exact done.zeros.w8,
     by rw [saveLow 0x3030 (by decide)]; exact done.zeros.w48,
     by rw [saveLow 0x3038 (by decide)]; exact done.zeros.w56⟩
  have frame (a : Word) (ha : a.toNat < 32 + 16 * leaf) : call.getMem a = s.getMem a := by
    rw [copy_treeFrame b a (by omega)]
    exact treeFrame a ha
  have seedT : nodeAt t 0 = seed := seed_keep state.seedMem (fun a ha => by
    change after.getMem a = _
    rw [writeHash_frame_outside call _ a (treeBase leaf) dstReg
      (by rw [hb]; exact lt_trans (by omega : 32 + 16 * leaf + 24 < 0x8000) (by decide))
      (Or.inl (by rw [hb]; omega))]
    exact frame a (by omega))
  have arr (j : Nat) (hj : j ≤ leaf) :
      arrayNode t 32 j = if j = leaf then leafOn answer i leaf seed else arrayNode s 32 j := by
    change arrayNode after 32 j = _
    rw [slot_after_hash call _ leaf j (by omega) (by omega) dstReg (by omega)]
    by_cases h : j = leaf
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h]
      exact arrayNode_below j leaf (by omega) hl frame
  have beforeHash : Trace image answer i s 20602 160258 1012 1012 call :=
    Trace.ordinary prep (chains.trans (.ofSteps copy))
  refine ⟨t, (beforeHash.trans (hashCall.trans (.ofSteps (save.trans back)))).costs (by decide) (by decide)
    (by decide) (by decide), ?_, ?_, ?_⟩
  · refine ⟨lpc, rfl, ?_, done.regs.leaf.leafLimit, rfl, seedT, leafZeros, ?_⟩
    · change b.getReg .x9 + BitVec.ofNat 64 1 = _
      rw [hleaf, ofNat64_add]
    · change b.getReg .x12 + BitVec.ofNat 64 16 = _
      rw [show b.getReg .x12 = BitVec.ofNat 64 (32 + 16 * leaf) from done.regs.leaf.ans, ofNat64_add,
        show 32 + 16 * leaf + 16 = 32 + 16 * (leaf + 1) by omega]
  · rw [arr leaf (Nat.le_refl _), if_pos rfl]
  · intro j hj
    rw [arr j (by omega), if_neg (by omega)]

private theorem leaf_loop (answer : Tape) (seed : Node) (n leaf : Nat)
    (bound : leaf + n ≤ 384) (s : MachineState) (state : LeafHead s leaf seed) :
    ∃ t, Trace image answer (1013 * leaf) s (20606 * n) (161041 * n)
        (1018 * n) (1013 * n) t ∧ LeafHead t (leaf + n) seed ∧
      (∀ j, j < leaf → arrayNode t 32 j = arrayNode s 32 j) ∧
      (∀ j, leaf ≤ j → j < leaf + n → arrayNode t 32 j = leafOn answer (1013 * j) j seed) := by
  induction n generalizing leaf s with
  | zero =>
    exact ⟨s, .empty _ _, state, fun _ _ => rfl, fun j h₁ h₂ => absurd h₂ (by omega)⟩
  | succ n ih =>
    obtain ⟨m, part, next, here, below⟩ := leaf_run answer (1013 * leaf) state (by omega)
    obtain ⟨t, rest, done, keep, table⟩ := ih (leaf + 1) (by omega) m next
    have rr : Trace image answer (1013 * leaf + 1013) m (20606 * n) (161041 * n) (1018 * n) (1013 * n) t := by
      convert rest using 1; omega
    refine ⟨t, (part.trans rr).costs (by omega) (by omega) (by omega) (by omega), ?_, ?_, ?_⟩
    · convert done using 1; omega
    · intro j hj
      rw [keep j (by omega), below j hj]
    · intro j h₁ h₂
      by_cases same : j = leaf
      · subst same
        rw [keep j (by omega), here]
      · exact table j (by omega) (by omega)

shrincs_block beginTree := pathRun {} image 0x10d8 4 0x10d0 (pin (pin SymState.init .x9 384) .x18 384)
shrincs_block levelTest := pathRun {} image 0x10dc 2 0x10d8 SymState.init
shrincs_block levelBranch := symRunAux {} (Images.keygenCode.drop 55) 0x10dc 1 SymState.init
shrincs_block beginLevel := pathRun {} image 0x10ec 4 0x10e0 (pin SymState.init .x8 0)

private def treeEntry : SymState := pin SymState.init .x10 0x3000
shrincs_block treeRequest := pathRun {noAlias := true} image 0 22 0x10ec treeEntry
shrincs_block treeAnswer := pathRun {} image 0x1134 5 0x1128 SymState.init
shrincs_block pairBranch := symRunAux {} (Images.keygenCode.drop 77) 0x1134 1 SymState.init
shrincs_block promoteOdd := pathRun {} image 0x10d8 10 0x1138 SymState.init
shrincs_block returnRoot := pathRun {} image 0 8 0x1154 (pin SymState.init .x8 0)

/-- The three request words that the tree-node request does not store. -/
private structure TreeZeros (s : MachineState) : Prop where
  t1 : s.getMem 0x3008 = 0
  t6 : s.getMem 0x3030 = 0
  t7 : s.getMem 0x3038 = 0

private structure TreeRegs (s : MachineState) (height count : Nat) : Prop where
  src : s.getReg .x10 = 0x3000
  zero : s.getReg .x5 = 0
  base : s.getReg .x8 = 0
  heightReg : s.getReg .x9 = BitVec.ofNat 64 height
  countReg : s.getReg .x22 = BitVec.ofNat 64 (count / 2)
  fullCount : s.getReg .x18 = BitVec.ofNat 64 count

/-- Pair cursor `j`: `s3 = j`, the read pointer `t1` at child `2j`, and the write pointer `a2`
(the HASH destination) at slot `j`. -/
private structure TreeAt (s : MachineState) (loc : Word) (height j count : Nat) : Prop where
  pc : s.pc = loc
  regs : TreeRegs s height count
  parentReg : s.getReg .x19 = BitVec.ofNat 64 j
  readPtr : s.getReg .x6 = BitVec.ofNat 64 (32 + 32 * j)
  writePtr : s.getReg .x12 = treeBase j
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

private theorem ofNat_add8 (n : Nat) : BitVec.ofNat 64 n + 8 = BitVec.ofNat 64 (n + 8) :=
  ofNat64_add n 8

private theorem tree_ptr (s : MachineState) (j o : Nat)
    (reg : s.getReg .x6 = BitVec.ofNat 64 (32 + 32 * j)) :
    s.getReg .x6 + BitVec.ofNat 64 o = BitVec.ofNat 64 (32 + 32 * j + o) := by
  rw [reg, ofNat64_add]

private theorem treeRequest_obligs {s : MachineState} {j : Nat}
    (reg : s.getReg .x6 = BitVec.ofNat 64 (32 + 32 * j)) (hj : j < 192) :
    treeRequest.res.obligs s := by
  have sz : MEMORY_BYTES = 16777216 := rfl
  have ok (o : Nat) (ho : o ≤ 24) (hm : o % 8 = 0) :
      accessValid (s.getReg .x6 + BitVec.ofNat 64 o) 8 = true := by
    rw [tree_ptr s j o reg]
    exact validDword _ (by omega) (by omega)
  have ne (o low : Nat) (ho : o ≤ 24) (hl : 0x2000 ≤ low ∧ low < 0x8000) :
      s.getReg .x6 + BitVec.ofNat 64 o ≠ BitVec.ofNat 64 low := by
    rw [tree_ptr s j o reg]
    exact ofNat64_ne (by omega) (by omega) (by omega)
  simp only [treeRequest.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  repeat' apply And.intro
  all_goals first
    | exact ok 0 (by decide) (by decide) | exact ok 8 (by decide) (by decide)
    | exact ok 16 (by decide) (by decide) | exact ok 24 (by decide) (by decide)
    | exact ne 0 0x3000 (by decide) (by decide)
    | exact ne 8 0x3000 (by decide) (by decide) | exact ne 8 0x3010 (by decide) (by decide)
    | exact ne 16 0x3000 (by decide) (by decide) | exact ne 16 0x3010 (by decide) (by decide)
    | exact ne 16 0x3018 (by decide) (by decide)
    | exact ne 24 0x3000 (by decide) (by decide) | exact ne 24 0x3010 (by decide) (by decide)
    | exact ne 24 0x3018 (by decide) (by decide) | exact ne 24 0x3020 (by decide) (by decide)

private theorem hashInput_tree (s : MachineState)
    (source : s.getReg .x10 = 0x3000) (len : s.getReg .x11 = 64) :
    hashInput s = qBlock1 (s.getMem 0x3000) (s.getMem 0x3008)
      (s.getMem 0x3010) (s.getMem 0x3018) (s.getMem 0x3020) (s.getMem 0x3028)
      (s.getMem 0x3030) (s.getMem 0x3038) := by
  rw [hashInput_words s 0x3000 0 source len (by decide) (by decide)]
  rfl

private theorem tree_packet {s : MachineState} {loc : Word} {height j count : Nat}
    (head : TreeAt s loc height j count) (hh : height < 16) (hj : j < 192) :
    hashInput (treeRequest.res.toState s) =
      reqXmssNode 3 height j 0 (arrayNode s 32 (2 * j)) (arrayNode s 32 (2 * j + 1)) := by
  let t := treeRequest.res.toState s
  rw [hashInput_tree t rfl rfl]
  have e0 : s.getReg .x6 = BitVec.ofNat 64 (32 + 16 * (2 * j)) := by
    rw [head.readPtr, show 32 + 32 * j = 32 + 16 * (2 * j) by omega]
  have e1 : s.getReg .x6 + 8 = BitVec.ofNat 64 (32 + 16 * (2 * j)) + 8 := by
    rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, tree_ptr s j 8 head.readPtr, ofNat64_add]
    congr 1 <;> omega
  have e2 : s.getReg .x6 + 16 = BitVec.ofNat 64 (32 + 16 * (2 * j + 1)) := by
    rw [show (16 : Word) = BitVec.ofNat 64 16 from rfl, tree_ptr s j 16 head.readPtr]
    congr 1 <;> omega
  have e3 : s.getReg .x6 + 24 = BitVec.ofNat 64 (32 + 16 * (2 * j + 1)) + 8 := by
    rw [show (24 : Word) = BitVec.ofNat 64 24 from rfl, tree_ptr s j 24 head.readPtr, ofNat_add8,
      show 32 + 32 * j + 24 = 32 + 16 * (2 * j + 1) + 8 by omega]
  change qBlock1 (((s.getReg .x9 <<< 12) ||| (0x320 : Word)) ||| (s.getReg .x19 <<< 16))
    (s.getMem 0x3008) (s.getMem (s.getReg .x6)) (s.getMem (s.getReg .x6 + 8))
    (s.getMem (s.getReg .x6 + 16)) (s.getMem (s.getReg .x6 + 24)) (s.getMem 0x3030) (s.getMem 0x3038) = _
  rw [head.zeros.t1, head.zeros.t6, head.zeros.t7, e1, e2, e3, e0, head.regs.heightReg, head.parentReg,
    BitVec.or_comm (BitVec.ofNat 64 height <<< 12) (0x320 : Word), xmss_header _ _ hh hj]
  rfl

private theorem hashArguments_tree (s : MachineState) (j : Nat) (hj : j < 400)
    (h₀ : s.getReg .x10 = 0x3000) (h₁ : s.getReg .x11 = 64) (h₂ : s.getReg .x12 = treeBase j) :
    hashArgumentsValid s = true := by
  have sz : MEMORY_BYTES = 16777216 := rfl
  have hb : (treeBase j).toNat = 32 + 16 * j := slot_low _ _ (tree_bound' j hj)
  unfold hashArgumentsValid
  rw [h₀, h₁, h₂]
  simp only [rangeValid, hb, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by omega⟩, by omega⟩

private def foldValue (answer : Tape) (i height : Nat) (s : MachineState) (j : Nat) : Node :=
  loNode (answer (i + j) (reqXmssNode 3 height j 0
    (arrayNode s 32 (2 * j)) (arrayNode s 32 (2 * j + 1))))

private theorem tree_step (answer : Tape) (i : Nat)
    {s : MachineState} {height j count : Nat} (state : TreeAt s 0x10ec height j count)
    (hh : height < 16) (hc : count ≤ 384) (hj : j < count / 2) :
    ∃ t, Trace image answer (i + j) s 18 147 1 1 t ∧ TreeAt t 0x1134 height (j + 1) count ∧
      ∀ k, k < 400 → k ≠ j + 1 → arrayNode t 32 k =
        if k = j then foldValue answer i height s j else arrayNode s 32 k := by
  let call := treeRequest.res.toState s
  let q := reqXmssNode 3 height j 0 (arrayNode s 32 (2 * j)) (arrayNode s 32 (2 * j + 1))
  let after := writeHash call (answer (i + j) q)
  let t := treeAnswer.res.toState after
  have requestPath : Steps image s 14 14 call := path_steps treeRequest
    (treeRequest_obligs state.readPtr (by omega)) (pin_entry (entry _ state.pc) state.regs.src)
  have packet : hashInput call = q := tree_packet state hh (by omega)
  have wp : call.getReg .x12 = treeBase j := state.writePtr
  have hashCall : Trace image answer (i + j) call 1 130 1 1 after :=
    Trace.oneHash (path_ecall treeRequest (treeRequest_obligs state.readPtr (by omega)) rfl)
      state.regs.zero (hashArguments_tree call j (by omega) rfl rfl wp) packet
      (by change 0 < 6; decide)
  have suffix : Steps image after 3 3 t := path_steps treeAnswer trivial (entry _ rfl)
  have hb : (treeBase j).toNat = 32 + 16 * j := slot_low _ _ (tree_bound' j (by omega))
  have fits : (treeBase j).toNat + 24 < 2 ^ 64 := by rw [hb]; omega
  have low (a : Word) (ha : 0x2000 ≤ a.toNat) : t.getMem a = call.getMem a :=
    writeHash_frame_outside call _ a (treeBase j) wp fits (Or.inr (by rw [hb]; omega))
  have treeZeros : TreeZeros t :=
    ⟨(low 0x3008 (by decide)).trans state.zeros.t1, (low 0x3030 (by decide)).trans state.zeros.t6,
     (low 0x3038 (by decide)).trans state.zeros.t7⟩
  refine ⟨t, Trace.ordinary requestPath (hashCall.trans (.ofSteps suffix)),
    ⟨rfl, ⟨rfl, state.regs.zero, state.regs.base, state.regs.heightReg,
      state.regs.countReg, state.regs.fullCount⟩, ?_, ?_, ?_, treeZeros⟩, ?_⟩
  · change after.getReg .x19 + BitVec.ofNat 64 1 = _
    rw [show after.getReg .x19 = BitVec.ofNat 64 j from state.parentReg, ofNat64_add]
  · change after.getReg .x6 + BitVec.ofNat 64 32 = _
    rw [show after.getReg .x6 = BitVec.ofNat 64 (32 + 32 * j) from state.readPtr, ofNat64_add]
    congr 1 <;> omega
  · change after.getReg .x12 + BitVec.ofNat 64 16 = _
    rw [show after.getReg .x12 = treeBase j from state.writePtr]
    unfold treeBase
    rw [ofNat64_add]
    congr 1 <;> omega
  · intro k hk hne
    change arrayNode after 32 k = _
    rw [slot_after_hash call _ j k (by omega) hk wp hne]
    by_cases same : k = j
    · rw [if_pos same, if_pos same]
      rfl
    · rw [if_neg same, if_neg same]
      unfold arrayNode nodeAt
      have kb := tree_bound' k hk
      rw [result_frame_outside_constants treeRequest.res s 0x2000 0x8000 _
          (Or.inl (by rw [slot_low _ _ kb]; omega)) (by decide),
        result_frame_outside_constants treeRequest.res s 0x2000 0x8000 _
          (Or.inl (by rw [slot_high _ _ kb]; omega)) (by decide)]

private theorem pair_continue (s : MachineState) {height j count : Nat}
    (state : TreeAt s 0x1134 height j count) (hc : count ≤ 384) (hj : j < count / 2) :
    Steps image s 1 1 (pairBranch.res.toState s) ∧
      TreeAt (pairBranch.res.toState s) 0x10ec height j count := by
  refine ⟨block_steps pairBranch (codeAt_drop 0x1134 77 rfl (by decide)) trivial (entry _ state.pc),
    ?_, ⟨state.regs.src, state.regs.zero, state.regs.base, state.regs.heightReg, state.regs.countReg,
      state.regs.fullCount⟩, state.parentReg, state.readPtr, state.writePtr, ⟨state.zeros.t1, state.zeros.t6, state.zeros.t7⟩⟩
  change (if BitVec.ult (s.getReg .x19) (s.getReg .x22) then (0x10ec : Word) else 0x1138) = _
  rw [state.parentReg, state.regs.countReg, wordUlt (by omega) (by omega)]
  simp [hj]

private theorem tree_node_loop (answer : Tape) (i height count p : Nat) (s : MachineState)
    (start : TreeAt s 0x10ec height 0 count) (hh : height < 16) (hb : count ≤ 384)
    (hp1 : 1 ≤ p) (hp : p ≤ count / 2) :
    ∃ t, Trace image answer i s (19 * p - 1) (148 * p - 1) p p t ∧ TreeAt t 0x1134 height p count ∧
      (∀ k < 400, (k < p ∨ 2 * p ≤ k) → arrayNode t 32 k =
        if k < p then foldValue answer i height s k else arrayNode s 32 k) := by
  induction p, hp1 using Nat.le_induction with
  | base =>
    obtain ⟨t, path, head, mem⟩ := tree_step answer i start hh hb (by omega)
    refine ⟨t, path.costs rfl rfl rfl rfl, head, ?_⟩
    intro k hk range
    rw [mem k hk (by omega)]
    by_cases z : k = 0
    · subst z
      simp
    · rw [if_neg z, if_neg (by omega)]
  | succ p hp1 ih =>
    obtain ⟨m, done, cursor, table⟩ := ih (by omega)
    obtain ⟨br, ready⟩ := pair_continue m cursor hb (by omega)
    let b := pairBranch.res.toState m
    obtain ⟨t, next, state, mem⟩ := tree_step answer i ready hh hb (by omega)
    have same (k : Nat) : arrayNode b 32 k = arrayNode m 32 k := rfl
    have l : arrayNode b 32 (2 * p) = arrayNode s 32 (2 * p) :=
      (table _ (by omega) (Or.inr (by omega))).trans (if_neg (by omega))
    have r : arrayNode b 32 (2 * p + 1) = arrayNode s 32 (2 * p + 1) :=
      (table _ (by omega) (Or.inr (by omega))).trans (if_neg (by omega))
    refine ⟨t, (done.trans (Trace.ordinary br next)).costs (by omega) (by omega) (by omega) (by omega),
      state, ?_⟩
    intro k hk range
    rw [mem k hk (by omega)]
    by_cases eq : k = p
    · subst k
      rw [if_pos rfl, if_pos (by omega)]
      unfold foldValue
      rw [l, r]
    · rw [if_neg eq, same, table k hk (by omega)]
      by_cases lt : k < p
      · rw [if_pos lt, if_pos (by omega)]
      · rw [if_neg lt, if_neg (by omega)]

private structure LevelHead (s : MachineState) (height cnt : Nat) : Prop where
  pc : s.pc = 0x10d8
  src : s.getReg .x10 = 0x3000
  zero : s.getReg .x5 = 0
  base : s.getReg .x8 = 0
  heightReg : s.getReg .x9 = BitVec.ofNat 64 height
  countReg : s.getReg .x18 = BitVec.ofNat 64 cnt
  zeros : TreeZeros s

private theorem begin_tree (s : MachineState) (seed : Node) (head : LeafHead s 384 seed) :
    let t := beginTree.res.toState s
    Steps image s 2 2 t ∧ LevelHead t 1 384 ∧ ∀ j, arrayNode t 32 j = arrayNode s 32 j :=
  have hp : s.pc = 0x10d0 := head.pc
  ⟨path_steps beginTree trivial (pin_entry (pin_entry (entry _ hp) head.leafReg) head.leafLimit),
    ⟨rfl, rfl, head.zero, head.treeBase, rfl, rfl,
      ⟨head.zeros.w8, head.zeros.w48, head.zeros.w56⟩⟩, fun _ => rfl⟩

private theorem count_shift (n : Nat) (hn : n < 4096) :
    BitVec.ofNat 64 n >>> (1 : Nat) = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  have h₁ : n < 2 ^ 64 := lt_trans hn (by decide)
  have h₂ : n / 2 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) h₁
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  change n % 2 ^ 64 / 2 = (n / 2) % 2 ^ 64
  rw [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂]

private theorem count_sub (n : Nat) (hn : n < 4096) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 (n / 2) = BitVec.ofNat 64 ((n + 1) / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow]
  omega

private theorem begin_level (s : MachineState) (height cnt : Nat) (hc : 1 < cnt) (hb : cnt ≤ 384)
    (cursor : LevelHead s height cnt) :
    ∃ t, Steps image s 5 5 t ∧ TreeAt t 0x10ec height 0 cnt ∧
      ∀ j, arrayNode t 32 j = arrayNode s 32 j := by
  let a := levelTest.res.toState s
  let b := levelBranch.res.toState a
  let t := beginLevel.res.toState b
  have pre : Steps image s 1 1 a := path_steps levelTest trivial (entry _ cursor.pc)
  have br : Steps image a 1 1 b :=
    block_steps levelBranch (codeAt_drop 0x10dc 55 rfl (by decide)) trivial (entry _ rfl)
  have half : BitVec.ofNat 64 (cnt / 2) ≠ 0 := by
    intro h
    have h' := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _)
      (lt_of_le_of_lt hb (by decide)))] at h'
    change cnt / 2 = 0 at h'
    omega
  have go : b.pc = 0x10e0 := by
    change (if (s.getReg .x18 >>> (1 : Nat)) == 0 then (0x1154 : Word) else 0x10e0) = _
    rw [cursor.countReg, count_shift cnt (by omega)]
    simp
    exact half
  have post : Steps image b 3 3 t := path_steps beginLevel trivial (pin_entry (entry _ go) cursor.base)
  have count : t.getReg .x22 = BitVec.ofNat 64 (cnt / 2) := by
    change s.getReg .x18 >>> (1 : Nat) = _
    rw [cursor.countReg]
    exact count_shift cnt (by omega)
  exact ⟨t, pre.trans (br.trans post),
    ⟨rfl, ⟨cursor.src, cursor.zero, rfl, cursor.heightReg, count, cursor.countReg⟩, rfl, rfl, rfl,
      ⟨cursor.zeros.t1, cursor.zeros.t6, cursor.zeros.t7⟩⟩, fun _ => rfl⟩

private theorem advance_level (s : MachineState) (height cnt : Nat) (hc : 1 < cnt) (hb : cnt ≤ 384)
    (cursor : TreeAt s 0x1134 height (cnt / 2) cnt) :
    ∃ t, Steps image s 8 8 t ∧ LevelHead t (height + 1) ((cnt + 1) / 2) ∧
      ∀ j < (cnt + 1) / 2, arrayNode t 32 j =
        if j < cnt / 2 then arrayNode s 32 j else arrayNode s 32 (2 * j) := by
  let a := pairBranch.res.toState s
  let t := promoteOdd.res.toState a
  let p := cnt / 2
  have br : Steps image s 1 1 a :=
    block_steps pairBranch (codeAt_drop 0x1134 77 rfl (by decide)) trivial (entry _ cursor.pc)
  have go : a.pc = 0x1138 := by
    change (if BitVec.ult (s.getReg .x19) (s.getReg .x22) then (0x10ec : Word) else 0x1138) = _
    rw [cursor.parentReg, cursor.regs.countReg]
    simp [BitVec.ult]
  have sz : MEMORY_BYTES = 16777216 := rfl
  have hpdef : p = cnt / 2 := rfl
  have rd (o : Nat) : a.getReg .x6 + BitVec.ofNat 64 o = BitVec.ofNat 64 (32 + 32 * p + o) :=
    tree_ptr a p o cursor.readPtr
  have wb : (treeBase p).toNat = 32 + 16 * p := slot_low _ _ (tree_bound' p (by omega))
  have wr (o : Nat) : a.getReg .x12 + BitVec.ofNat 64 o = BitVec.ofNat 64 (32 + 16 * p + o) := by
    rw [show a.getReg .x12 = treeBase p from cursor.writePtr]
    exact ofNat64_add _ _
  have obl : promoteOdd.res.obligs a := by
    simp only [promoteOdd.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    repeat' apply And.intro
    all_goals first
      | (rw [rd]; exact validDword _ (by omega) (by omega))
      | (rw [wr]; exact validDword _ (by omega) (by omega))
  have cp : Steps image a 7 7 t := path_steps promoteOdd obl (entry _ go)
  refine ⟨t, br.trans cp, ⟨rfl, cursor.regs.src, cursor.regs.zero, cursor.regs.base, ?_, ?_,
    ⟨?_, ?_, ?_⟩⟩, ?_⟩
  · change a.getReg .x9 + BitVec.ofNat 64 1 = _
    rw [show a.getReg .x9 = _ from cursor.regs.heightReg, ofNat64_add]
  · change a.getReg .x18 - a.getReg .x22 = _
    rw [show a.getReg .x18 = _ from cursor.regs.fullCount, show a.getReg .x22 = _ from cursor.regs.countReg]
    exact count_sub cnt (by omega)
  · change (if BitVec.ofNat 64 0x3008 = a.getReg .x12 + BitVec.ofNat 64 8
        then a.getMem (a.getReg .x6 + BitVec.ofNat 64 8)
      else if BitVec.ofNat 64 0x3008 = a.getReg .x12 + BitVec.ofNat 64 0 then a.getMem (a.getReg .x6)
      else a.getMem 0x3008) = 0
    rw [wr, wr, if_neg (slot_ne 0x3008 (32 + 16 * p + 8) (by decide) (by omega) (by omega)),
      if_neg (slot_ne 0x3008 (32 + 16 * p + 0) (by decide) (by omega) (by omega))]
    exact cursor.zeros.t1
  · change (if BitVec.ofNat 64 0x3030 = a.getReg .x12 + BitVec.ofNat 64 8
        then a.getMem (a.getReg .x6 + BitVec.ofNat 64 8)
      else if BitVec.ofNat 64 0x3030 = a.getReg .x12 + BitVec.ofNat 64 0 then a.getMem (a.getReg .x6)
      else a.getMem 0x3030) = 0
    rw [wr, wr, if_neg (slot_ne 0x3030 (32 + 16 * p + 8) (by decide) (by omega) (by omega)),
      if_neg (slot_ne 0x3030 (32 + 16 * p + 0) (by decide) (by omega) (by omega))]
    exact cursor.zeros.t6
  · change (if BitVec.ofNat 64 0x3038 = a.getReg .x12 + BitVec.ofNat 64 8
        then a.getMem (a.getReg .x6 + BitVec.ofNat 64 8)
      else if BitVec.ofNat 64 0x3038 = a.getReg .x12 + BitVec.ofNat 64 0 then a.getMem (a.getReg .x6)
      else a.getMem 0x3038) = 0
    rw [wr, wr, if_neg (slot_ne 0x3038 (32 + 16 * p + 8) (by decide) (by omega) (by omega)),
      if_neg (slot_ne 0x3038 (32 + 16 * p + 0) (by decide) (by omega) (by omega))]
    exact cursor.zeros.t7
  · intro j hj
    have kb := tree_bound' j (by omega)
    unfold arrayNode nodeAt
    change ((if BitVec.ofNat 64 (32 + 16 * j) = a.getReg .x12 + BitVec.ofNat 64 8
        then a.getMem (a.getReg .x6 + BitVec.ofNat 64 8)
      else if BitVec.ofNat 64 (32 + 16 * j) = a.getReg .x12 + BitVec.ofNat 64 0 then a.getMem (a.getReg .x6)
      else a.getMem (BitVec.ofNat 64 (32 + 16 * j))),
      (if BitVec.ofNat 64 (32 + 16 * j) + 8 = a.getReg .x12 + BitVec.ofNat 64 8
        then a.getMem (a.getReg .x6 + BitVec.ofNat 64 8)
      else if BitVec.ofNat 64 (32 + 16 * j) + 8 = a.getReg .x12 + BitVec.ofNat 64 0 then a.getMem (a.getReg .x6)
      else a.getMem (BitVec.ofNat 64 (32 + 16 * j) + 8))) = _
    rw [wr, wr, rd, show a.getReg .x6 = BitVec.ofNat 64 (32 + 32 * p) from cursor.readPtr, ofNat_add8]
    by_cases lt : j < p
    · rw [if_pos lt,
        if_neg (slot_ne (32 + 16 * j) (32 + 16 * p + 8) (by omega) (by omega) (by omega)),
        if_neg (slot_ne (32 + 16 * j) (32 + 16 * p + 0) (by omega) (by omega) (by omega)),
        if_neg (slot_ne (32 + 16 * j + 8) (32 + 16 * p + 8) (by omega) (by omega) (by omega)),
        if_neg (slot_ne (32 + 16 * j + 8) (32 + 16 * p + 0) (by omega) (by omega) (by omega))]
      rfl
    · have jp : j = p := by omega
      subst jp
      rw [if_neg lt,
        if_neg (slot_ne (32 + 16 * p) (32 + 16 * p + 8) (by omega) (by omega) (by omega)),
        if_pos rfl, Nat.add_zero, if_pos rfl, ofNat_add8,
        show 32 + 32 * p = 32 + 16 * (2 * p) by omega]
      rfl

private def activeCount (remaining : Nat) : Nat := xmssLevelCount 384 (9 - remaining)

private theorem activeCount_step (n : Nat) (hn : n < 9) :
    activeCount n = (activeCount (n + 1) + 1) / 2 := by
  unfold activeCount
  rw [show 9 - n = (9 - (n + 1)) + 1 by omega, xmssLevelCount_succ_right]

private theorem activeCount_shape (n : Nat) (hn : n < 9) :
    let c := activeCount (n + 1)
    1 < c ∧ c ≤ 384 := by
  interval_cases n <;> decide

private def treeCost (per : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => per * (activeCount (n + 1) / 2) + 12 + treeCost per n

private def refTree (h : Hash) (seed : Node) : Nat → Nat → Node :=
  xmssNodeF h seed layer 0

private theorem tree_levels (answer : Tape) (i n : Nat) (hn : n ≤ 9) (s : MachineState)
    (seed : Node) (cursor : LevelHead s (10 - n) (activeCount n))
    (table : ∀ h : Hash, answer = (fun _ => h) →
      ∀ j < activeCount n, arrayNode s 32 j = refTree h seed (9 - n) j) :
    ∃ t, Trace image answer i s (treeCost 19 n) (treeCost 148 n)
      (activeCount n - 1) (activeCount n - 1) t ∧ LevelHead t 10 1 ∧
      (∀ h : Hash, answer = (fun _ => h) → arrayNode t 32 0 = refTree h seed 9 0) := by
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
      (by dsimp [height]; omega) hb (by dsimp [pairs]; omega) (Nat.le_refl _)
    obtain ⟨last, advance, next, updated⟩ := advance_level mid height cnt hc hb used
    have ht : 9 - n = (9 - (n + 1)) + 1 := by omega
    have he : height = (9 - (n + 1)) + 1 := by dsimp [height]; omega
    have nextHead : LevelHead last (10 - n) (activeCount n) := by
      rw [show 10 - n = height + 1 by dsimp [height]; omega, count_next]
      exact next
    have nextTable (h : Hash) (ha : answer = fun _ => h) (j : Nat) (hj : j < activeCount n) :
        arrayNode last 32 j = refTree h seed (9 - n) j := by
      have hj' : j < (cnt + 1) / 2 := count_next ▸ hj
      have lj : 2 * j < cnt := by omega
      have hbranch : j < pairs ↔ 2 * j + 1 < cnt := by dsimp [pairs]; omega
      rw [updated j hj', ht]
      change _ = if 2 * j + 1 < cnt then
        loNode (h (reqXmssNode 3 ((9 - (n + 1)) + 1) j 0
          (refTree h seed (9 - (n + 1)) (2 * j)) (refTree h seed (9 - (n + 1)) (2 * j + 1))))
        else refTree h seed (9 - (n + 1)) (2 * j)
      by_cases paired : j < pairs
      · rw [if_pos paired, if_pos (hbranch.mp paired), folded j (by omega) (Or.inl paired),
          if_pos paired]
        unfold foldValue
        rw [ha, mem, mem, table h ha (2 * j) lj, table h ha (2 * j + 1) (hbranch.mp paired), he]
      · rw [if_neg paired, if_neg (mt hbranch.mpr paired),
          folded _ (by omega) (Or.inr (by dsimp [pairs] at paired ⊢; omega)),
          if_neg (by omega : ¬ 2 * j < pairs), mem]
        exact table h ha (2 * j) lj
    obtain ⟨t, rest, done, root⟩ := ih (i + pairs) (by omega) last nextHead nextTable
    have path := Trace.ordinary prep (nodes.trans (Trace.ordinary advance rest))
    have counts : pairs + (activeCount n - 1) = cnt - 1 := by dsimp [pairs]; omega
    have pos : 1 ≤ pairs := by dsimp [pairs]; omega
    refine ⟨t, path.costs ?_ ?_ counts counts, done, root⟩
    · change treeCost 19 n + 8 + (19 * pairs - 1) + 5 = 19 * pairs + 12 + treeCost 19 n
      omega
    · change 5 + ((148 * pairs - 1) + (8 + treeCost 148 n)) = 148 * pairs + 12 + treeCost 148 n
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
      packNode16 (arrayNode s 32 0) := by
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
  have initialBase : s.getReg .x8 = 0 := by
    change (loaded sk).getReg .x8 = 0
    simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x2 ≠ .x8), MachineState.getReg_writeBytesAsWords]
    rfl
  have head : LeafHead s 0 seed := ⟨rfl, initialZero, initialLeaf, rfl, initialBase, setup_seed sk,
    ⟨init_mem sk 0x2008 (by decide) (by decide), init_mem sk 0x2020 (by decide) (by decide),
     init_mem sk 0x2028 (by decide) (by decide), init_mem sk 0x2038 (by decide) (by decide),
     init_mem sk 0x2408 (by decide) (by decide), init_mem sk 0x2578 (by decide) (by decide),
     init_mem sk 0x3008 (by decide) (by decide), init_mem sk 0x3030 (by decide) (by decide),
     init_mem sk 0x3038 (by decide) (by decide)⟩, rfl⟩
  obtain ⟨leaves, trace, done, _, table⟩ := leaf_loop answer seed 384 0 (by decide) s head
  obtain ⟨prep, cursor, keep⟩ := begin_tree leaves seed done
  let first := beginTree.res.toState leaves
  have initTable (h : Hash) (ha : answer = fun _ => h) (j : Nat) (hj : j < activeCount 9) :
      arrayNode first 32 j = refTree h seed (9 - 9) j := by
    change j < 384 at hj
    rw [keep, table j (by omega) hj, ha]
    exact leafOn_const h _ _ seed
  obtain ⟨rootState, merkle, finished, rootValue⟩ :=
    tree_levels answer 388992 9 (by decide) first seed cursor initTable
  let a := levelTest.res.toState rootState
  let b := levelBranch.res.toState a
  have pre : Steps image rootState 1 1 a := path_steps levelTest trivial (entry _ finished.pc)
  have branch : Steps image a 1 1 b :=
    block_steps levelBranch (codeAt_drop 0x10dc 55 rfl (by decide)) trivial (entry _ rfl)
  have go : b.pc = 0x1154 := by
    change (if (rootState.getReg .x18 >>> (1 : Nat)) == 0 then (0x1154 : Word) else 0x10e0) = _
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
  have hv : arrayNode b 32 0 = refTree h seed 9 0 := rootValue h ha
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
