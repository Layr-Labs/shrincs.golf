import ShrincsGolfCandidate.V3.RvCommon
import ShrincsGolfCandidate.Sparse2928.Proof.SparseFrames
import ShrincsGolfCandidate.CompactKeygen2928.Compact

/-! Exact behaviour of the 75-instruction key generator. On every oracle its output is the sparse
scheme's public key `Frames.keygenF`, and it makes the same 364,031 hash calls with the same
365,311 compressions as the scheme's original key-generation image.

The proof follows the V3 compact-keygen refinement (the 85-instruction keygen of the 2,940-byte
lineage): symbolic blocks checked by the kernel, a register/memory invariant per loop head, and
induction over steps, chains, leaves, tree nodes and levels. It is adapted to the sparse frames
(seed tag 1, step at bit 33, top bit at 40, leaf mask at 40 + chain), 256 leaves of 20 chains
of 70 steps, and a power-of-two tree computed in place. -/

namespace ShrincsGolfCandidate.CompactKeygen2928.Refinement

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.V3 Rv RvCommon Requests
open ShrincsGolfCandidate.Sparse2928

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

private abbrev image := Compact.keygenImage
private abbrev loaded (sk : SecretKey) := initialState Compact.submission .keygen sk

/-! ## Blocks -/

def fixedHashBases : SymState :=
  pin (pin SymState.init .x10 0x3000) .x5 0

theorem fixedHashBases_entry (s : MachineState) (pc : Word)
    (hp : s.pc = pc) (hsrc : s.getReg .x10 = 0x3000) (hzero : s.getReg .x5 = 0) :
    fixedHashBases.toState s pc = s :=
  pin_entry (pin_entry (hp ▸ SymState.init_toState s) hsrc) hzero

shrincs_block setup := pathRun {} image 0x1004 10 0x1000 SymState.init
shrincs_block startLeaf := pathRun {} image 0x1028 10 0x1004 SymState.init
shrincs_block prfRequest := pathRun {} image 0 18 0x1028 (pin fixedHashBases .x11 64)
shrincs_block stepAnswer := pathRun {} image 0x1068 7 0x1054 SymState.init
shrincs_block stepBranch := symRunAux {} (Compact.keygenCode.drop 26) 0x1068 1 SymState.init
shrincs_block stepRequest := pathRun {} image 0 20 0x106c (pin fixedHashBases .x11 64)
shrincs_block saveEnd := pathRun {} image 0x109c 11 0x1080 (pin SymState.init .x10 0x3000)
shrincs_block chainNext := symRunAux {} (Compact.keygenCode.drop 39) 0x109c 1 SymState.init

private theorem codeAt (pc : Word) (i : Nat)
    (base : pc.toNat = 0x1000 + 4 * i) (small : i ≤ 75) :
    CodeAt image pc (Compact.keygenCode.drop i) := by
  have len : Compact.keygenCode.length = 75 := rfl
  change _ ∧ _ ∧ _ ∧ Compact.keygenCode.drop i <+: Compact.keygenCode.drop _
  rw [base, show (0x1000 + 4 * i - 0x1000) / 4 = i by omega]
  exact ⟨by omega, by omega, by rw [List.length_drop, len]; omega, List.prefix_rfl⟩

private theorem entry (s : MachineState) {pc : Word} (h : s.pc = pc) :
    SymState.init.toState s pc = s := h ▸ SymState.init_toState s

/-! ## The initial state -/

private theorem setup_seed (sk : SecretKey) :
    nodeAt (loaded sk) 16 = Frames.seed sk := by
  unfold nodeAt
  simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
    MachineState.getMem_setReg]
  change (((initialMachine.writeBytesAsWords _ []).writeBytesAsWords 0 (bytes sk)).getMem 16,
    ((initialMachine.writeBytesAsWords _ []).writeBytesAsWords 0 (bytes sk)).getMem 24) = _
  rw [MachineState.writeBytesAsWords_nil]
  exact Prod.ext (written_value 32 sk 0 16 _ (by decide) (by decide) (by decide))
    (written_value 32 sk 0 24 _ (by decide) (by decide) (by decide))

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
    Steps image (loaded sk) 1 1 (setup.res.toState (loaded sk)) :=
  path_steps setup trivial (entry _ (initialState_pc _ _ _))

/-! ## Memory frames -/

/-- Request words that the leaf phase never stores: the address and the four unused words of the
one-block request at `0x3000`, and the address and six trailing words of the leaf request at
`0x3400`. They stay zero from the initial memory. -/
private def zeroList : List Word :=
  [0x3008, 0x3020, 0x3028, 0x3030, 0x3038,
   0x3408, 0x3550, 0x3558, 0x3560, 0x3568, 0x3570, 0x3578]

private def Zeros (s : MachineState) : Prop := ∀ a ∈ zeroList, s.getMem a = 0

private theorem Zeros.keep {s t : MachineState} (z : Zeros s)
    (frame : ∀ a ∈ zeroList, t.getMem a = s.getMem a) : Zeros t :=
  fun a ha => (frame a ha).trans (z a ha)

private theorem result_frame_consts (r : Result) (s : MachineState) (a : Word)
    (writes : r.st.mem.all (fun p => p.1.base.isNone && p.1.off != a) = true) :
    (r.toState s).getMem a = s.getMem a := by
  apply Result.toState_getMem_frame
  intro p hp eq
  rcases Bool.and_eq_true_iff.mp (List.all_eq_true.mp writes p hp) with ⟨base, ne⟩
  have hn : p.1.base = none := by simpa using base
  simp only [Addr.eval, hn] at eq
  simp [eq] at ne

/-! ## Header words -/

private theorem header_toNat (n : Nat) (m : Word) :
    (Frames.header (BitVec.ofNat 40 n) m).toNat = n % 2 ^ 40 + m.toNat % 2 ^ 24 * 2 ^ 40 := by
  rw [Frames.header, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.ofNat 40 n).isLt]
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.shiftLeft_eq]
  omega

private theorem or_add {x y : Word} (k : Nat) (hx : x.toNat < 2 ^ k) (hy : y.toNat % 2 ^ k = 0) :
    x ||| y = x + y := by
  apply BitVec.eq_of_toNat_eq
  have e : y.toNat = 2 ^ k * (y.toNat / 2 ^ k) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hy)).symm
  have o : x.toNat ||| y.toNat = x.toNat + y.toNat := by
    rw [Nat.or_comm, e, ← Nat.two_pow_add_eq_or_of_lt hx, Nat.add_comm]
  have lt : x.toNat ||| y.toNat < 2 ^ 64 := Nat.or_lt_two_pow x.isLt y.isLt
  rw [BitVec.toNat_or, BitVec.toNat_add, o]
  rw [o] at lt
  exact (Nat.mod_eq_of_lt lt).symm

private def chainBase (leaf ch : Nat) : Nat := 12288 + 65536 * leaf + 2 ^ 28 * ch

private theorem chain_base (leaf ch : Nat) (hl : leaf < 256) (hc : ch < 20) :
    BitVec.ofNat 64 (12288 + 65536 * leaf) ||| (BitVec.ofNat 64 ch <<< 28) =
      BitVec.ofNat 64 (chainBase leaf ch) := by
  rw [word_or_shift _ _ _ (by omega) (by omega), chainBase]
  congr 1
  omega

private theorem seed_header (leaf ch : Nat) (hl : leaf < 256) (hc : ch < 20) :
    BitVec.ofNat 64 (chainBase leaf ch) + BitVec.ofNat 64 1 =
      Frames.header (Frames.base 1 0 3 leaf ch 0) 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [Frames.base, header_toNat]
  have z : (0 : Word).toNat = 0 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, z, chainBase]
  omega

private theorem step_header (leaf ch step : Nat) (b : BitVec 1)
    (hl : leaf < 256) (hc : ch < 20) (hs : step < 70) :
    (BitVec.ofNat 64 (chainBase leaf ch) ||| (BitVec.ofNat 64 step <<< 33)) |||
        (topBit64 b <<< 40) =
      Frames.header (Frames.base 0 0 3 leaf ch step) (topBit64 b) := by
  have hb : b.toNat < 2 := b.isLt
  rw [show topBit64 b = BitVec.ofNat 64 b.toNat from rfl,
    word_or_shift _ _ _ (by unfold chainBase; omega) (by unfold chainBase; omega),
    word_or_shift _ _ _ (by unfold chainBase; omega) (by unfold chainBase; omega)]
  apply BitVec.eq_of_toNat_eq
  rw [Frames.base, header_toNat]
  simp only [BitVec.toNat_ofNat, chainBase]
  omega

private theorem leaf_header (leaf : Nat) (m : Word) (hl : leaf < 256) :
    (BitVec.ofNat 64 (12288 + 65536 * leaf) ||| BitVec.ofNat 64 256) ||| (m <<< 40) =
      Frames.header (Frames.base 0 1 3 leaf 0 0) m := by
  have low : BitVec.ofNat 64 (12288 + 65536 * leaf) ||| BitVec.ofNat 64 256 =
      BitVec.ofNat 64 (12544 + 65536 * leaf) := by
    rw [BitVec.or_comm, or_add (x := BitVec.ofNat 64 256) 9 (by simp)
      (by simp only [BitVec.toNat_ofNat]; omega), ofNat64_add]
    congr 1
    omega
  rw [low, or_add (x := BitVec.ofNat 64 (12544 + 65536 * leaf)) 40
    (by simp only [BitVec.toNat_ofNat]; omega)
    (by simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)]
  apply BitVec.eq_of_toNat_eq
  rw [Frames.base, header_toNat]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

private theorem mask_step (m : Word) (b : BitVec 1) (c : Nat) :
    (m <<< 40) ||| ((topBit64 b <<< 40) <<< c) = (m ||| (topBit64 b <<< c)) <<< 40 := by
  rw [BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add, ← BitVec.shiftLeft_add, Nat.add_comm]

/-! ## Slots of 16-byte nodes -/

private def endpointBase (c : Nat) : Word := BitVec.ofNat 64 (0x3410 + 16 * c)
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

private theorem tree_bound (j : Nat) (hj : j < 400) : 32 + 16 * j + 8 < MEMORY_BYTES := by
  have sz : MEMORY_BYTES = 16777216 := rfl
  omega

private theorem tree_low (j : Nat) (hj : j < 400) : (treeBase j).toNat < 0x3000 := by
  rw [treeBase, slot_low _ _ (tree_bound j hj)]
  omega

private theorem tree_high (j : Nat) (hj : j < 400) : (treeBase j + 8).toNat < 0x3000 := by
  rw [treeBase, slot_high _ _ (tree_bound j hj)]
  omega

/-! ## Loop invariants of the leaf phase -/

private theorem Zeros.at {s : MachineState} (z : Zeros s) (a : Word)
    (h : a ∈ zeroList := by simp [zeroList]) : s.getMem a = 0 := z a h

macro "zero_list" : tactic => `(tactic| (
  simp only [zeroList, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  decide))

private theorem zeros_block (r : Result) (s : MachineState)
    (writes : ∀ a ∈ zeroList, r.st.mem.all (fun p => p.1.base.isNone && p.1.off != a) = true) :
    ∀ a ∈ zeroList, (r.toState s).getMem a = s.getMem a :=
  fun a ha => result_frame_consts r s a (writes a ha)

/-- Registers live through a whole leaf. -/
private structure LeafRegs (s : MachineState) (leaf : Nat) (seed : Node) : Prop where
  src : s.getReg .x10 = 0x3000
  dst : s.getReg .x12 = treeBase leaf
  zero : s.getReg .x5 = 0
  len : s.getReg .x11 = 64
  leafReg : s.getReg .x9 = BitVec.ofNat 64 (32 * leaf)
  leafLimit : s.getReg .x18 = 8192
  hdr : s.getReg .x19 = BitVec.ofNat 64 (12288 + 65536 * leaf)
  seedMem : nodeAt s 16 = seed

/-- Key generation never writes below the tree array at 32, so the seed stays in memory. -/
private theorem seed_keep {s t : MachineState} {seed : Node} (h : nodeAt s 16 = seed)
    (keep : ∀ a : Word, a.toNat < 32 → t.getMem a = s.getMem a) : nodeAt t 16 = seed := by
  rw [← h]
  unfold nodeAt
  rw [keep 16 (by decide), keep (16 + 8) (by decide)]

private structure ChainRegs (s : MachineState) (leaf ch : Nat) (seed : Node) (mask : Word) :
    Prop where
  leaf : LeafRegs s leaf seed
  chain : s.getReg .x22 = BitVec.ofNat 64 ch
  chainLimit : s.getReg .x23 = 20
  maskReg : s.getReg .x24 = (256 : Word) ||| (mask <<< 40)

private structure ChainHead (s : MachineState) (leaf ch : Nat) (seed : Node) (mask : Word) :
    Prop where
  pc : s.pc = if ch < 20 then 0x1028 else 0x10a0
  regs : ChainRegs s leaf ch seed mask
  zeros : Zeros s

private def stepNode (s : MachineState) (node : Node129) : Prop :=
  s.getReg .x25 = node.1 ∧ s.getReg .x26 = node.2.1 ∧ s.getReg .x27 = topBit64 node.2.2 <<< 40

private structure StepHead (s : MachineState) (leaf ch step : Nat) (seed : Node)
    (mask : Word) (node : Node129) : Prop where
  pc : s.pc = 0x1068
  regs : ChainRegs s leaf ch seed mask
  stepReg : s.getReg .x28 = BitVec.ofNat 64 step
  limit : s.getReg .x29 = 70
  data : stepNode s node
  hdr : s.getReg .x31 = BitVec.ofNat 64 (chainBase leaf ch)
  zeros : Zeros s

set_option exponentiation.threshold 4096 in
private theorem block1_input (s : MachineState)
    (source : s.getReg .x10 = 0x3000) (len : s.getReg .x11 = 64) :
    hashInput s = qBlock1 (s.getMem 0x3000) (s.getMem 0x3008)
      (s.getMem 0x3010) (s.getMem 0x3018) (s.getMem 0x3020) (s.getMem 0x3028)
      (s.getMem 0x3030) (s.getMem 0x3038) := by
  rw [hashInput_words s 0x3000 0 source len (by decide) (by decide)]
  rfl

private theorem hashArguments_short (s : MachineState) (j : Nat) (hj : j < 400)
    (h₀ : s.getReg .x10 = 0x3000) (h₁ : s.getReg .x11 = 64) (h₂ : s.getReg .x12 = treeBase j) :
    hashArgumentsValid s = true := by
  have sz : MEMORY_BYTES = 16777216 := rfl
  have hb : (treeBase j).toNat = 32 + 16 * j := slot_low _ _ (tree_bound j hj)
  unfold hashArgumentsValid
  rw [h₀, h₁, h₂]
  simp only [rangeValid, hb, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by omega⟩, by omega⟩

/-- The current and following leaf slots are both above the completed leaf prefix and below the
request area. A chain answer can update those slots without changing either region. -/
private theorem chain_answer_frame (s : MachineState) (d : BitVec 256) (leaf : Nat) (hl : leaf < 256)
    (dst : s.getReg .x12 = treeBase leaf) (a : Word)
    (outside : a.toNat < 32 + 16 * leaf ∨ 0x3000 ≤ a.toNat) :
    (writeHash s d).getMem a = s.getMem a := by
  have addr : (treeBase leaf).toNat = 32 + 16 * leaf :=
    slot_low 32 leaf (tree_bound leaf (by omega))
  apply writeHash_frame_outside s d a (treeBase leaf) dst (by rw [addr]; omega)
  rcases outside with h | h
  · exact Or.inl (by rwa [addr])
  · exact Or.inr (by rw [addr]; omega)

private theorem chain_answer_valid (s : MachineState) (leaf : Nat) (hl : leaf < 256)
    (dst : s.getReg .x12 = treeBase leaf) : stepAnswer.res.obligs s := by
  have sz : MEMORY_BYTES = 16777216 := rfl
  have valid (off : Nat) (bound : off ≤ 16) (align : off % 8 = 0) :
      accessValid (s.getReg .x12 + BitVec.ofNat 64 off) 8 = true := by
    rw [dst, treeBase, ofNat64_add]
    exact validDword _ (by omega) (by omega)
  simp only [stepAnswer.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  repeat' apply And.intro
  all_goals first
    | exact valid 0 (by decide) (by decide)
    | exact valid 8 (by decide) (by decide)
    | exact valid 16 (by decide) (by decide)

/-- The answer registers after a chain HASH: the node words and the top bit at bit 40. -/
private theorem answer_node (call : MachineState) (d : BitVec 256) (leaf : Nat)
    (hd : call.getReg .x12 = treeBase leaf) :
    stepNode (stepAnswer.res.toState (writeHash call d)) (loNode129 d) := by
  let dst := treeBase leaf
  let after := writeHash call d
  have arg : after.getReg .x12 = dst := (writeHash_reg call d .x12).trans hd
  have hw (a : Word) := writeHash_words call d dst hd a
  have ne (x y : Word) (h : x ≠ y) : dst + x ≠ dst + y := by
    intro eq
    have sub := congrArg (fun w : Word => w - dst) eq
    apply h
    simpa only [BitVec.add_comm dst, BitVec.add_sub_cancel] using sub
  have ne0 (x : Word) (h : 0#64 ≠ x) : dst ≠ dst + x := by
    simpa only [BitVec.add_zero] using ne 0#64 x h
  have w0 : after.getMem dst = d.extractLsb' 0 64 := by
    rw [hw, if_neg (ne0 24 (by decide)), if_neg (ne0 16 (by decide)), if_neg (ne0 8 (by decide)),
      if_pos rfl]
  have w1 : after.getMem (dst + 8) = d.extractLsb' 64 64 := by
    rw [hw, if_neg (ne 8 24 (by decide)), if_neg (ne 8 16 (by decide)), if_pos rfl]
  have w2 : after.getMem (dst + 16) = d.extractLsb' 128 64 := by
    rw [hw, if_neg (ne 16 24 (by decide)), if_pos rfl]
  refine ⟨?_, ?_, ?_⟩
  · change after.getMem (after.getReg .x12) = _
    rw [arg, w0]
    simp [loNode129]
  · change after.getMem (after.getReg .x12 + 8#64) = _
    rw [arg, show after.getMem (dst + 8#64) = _ from w1]
    simp [loNode129]
  · change ((after.getMem (after.getReg .x12 + 16#64) &&& 1) <<< 40) = _
    rw [arg, show after.getMem (dst + 16#64) = _ from w2, digest_top_word]

/-! ## One chain -/

private theorem prf_run (answer : Tape) (i : Nat) {s : MachineState} {leaf ch : Nat}
    {seed : Node} {mask : Word} (head : ChainHead s leaf ch seed mask)
    (hl : leaf < 256) (hc : ch < 20) :
    ∃ t, Trace image answer i s 16 145 1 1 t ∧
      StepHead t leaf ch 0 seed mask
        (loNode129 (answer i (Frames.seedRequest seed 0 3 leaf ch 0))) ∧
      ∀ a : Word, a.toNat < 32 + 16 * leaf ∨ 0x3410 ≤ a.toNat → t.getMem a = s.getMem a := by
  let call := prfRequest.res.toState s
  let q := Frames.seedRequest seed 0 3 leaf ch 0
  let after := writeHash call (answer i q)
  let t := stepAnswer.res.toState after
  have r := head.regs.leaf
  have go : s.pc = 0x1028 := by rw [head.pc, if_pos hc]
  have pre : Steps image s 10 10 call := path_steps prfRequest trivial
    (pin_entry (fixedHashBases_entry s _ go r.src r.zero) r.len)
  have packet : hashInput call = q := by
    rw [block1_input call rfl rfl]
    change qBlock1 ((s.getReg .x19 ||| (s.getReg .x22 <<< 28)) + BitVec.ofNat 64 1)
      (s.getMem 0x3008) (s.getMem 16) (s.getMem 24) (s.getMem 0x3020) (s.getMem 0x3028)
      (s.getMem 0x3030) (s.getMem 0x3038) = _
    rw [head.zeros.at 0x3008, head.zeros.at 0x3020, head.zeros.at 0x3028, head.zeros.at 0x3030,
      head.zeros.at 0x3038, r.hdr, head.regs.chain, chain_base _ _ hl hc, seed_header _ _ hl hc,
      show s.getMem 16 = seed.1 from congrArg Prod.fst r.seedMem,
      show s.getMem 24 = seed.2 from congrArg Prod.snd r.seedMem]
    rfl
  have dst : call.getReg .x12 = treeBase leaf := r.dst
  have hashCall : Trace image answer i call 1 130 1 1 after :=
    Trace.oneHash (path_ecall prfRequest trivial rfl) rfl
      (hashArguments_short call leaf (by omega) rfl rfl dst) packet (by change 0 < 6; decide)
  have post : Steps image after 5 5 t :=
    path_steps stepAnswer (chain_answer_valid after leaf hl dst) (entry _ rfl)
  have keep : ∀ a : Word, a.toNat < 32 + 16 * leaf ∨ 0x3410 ≤ a.toNat → t.getMem a = s.getMem a := by
    intro a ha
    change after.getMem a = s.getMem a
    rw [chain_answer_frame call (answer i q) leaf hl dst a (by omega)]
    exact result_frame_outside_constants prfRequest.res s 0x3000 0x3410 a (by omega) (by decide)
  have zeros : Zeros t := Zeros.keep head.zeros fun a ha => by
    change after.getMem a = s.getMem a
    have high : ∀ a ∈ zeroList, 0x3000 ≤ a.toNat := by zero_list
    rw [chain_answer_frame call _ leaf hl dst a (Or.inr (high a ha))]
    exact zeros_block prfRequest.res s (by zero_list) a ha
  refine ⟨t, Trace.ordinary pre (hashCall.trans (.ofSteps post)),
    ⟨rfl, ⟨⟨rfl, dst, rfl, rfl, r.leafReg, r.leafLimit, r.hdr,
      seed_keep r.seedMem (fun a ha => keep a (Or.inl (by omega)))⟩, head.regs.chain,
      head.regs.chainLimit, head.regs.maskReg⟩, rfl, rfl, answer_node call _ leaf dst, ?_, zeros⟩, keep⟩
  change s.getReg .x19 ||| (s.getReg .x22 <<< 28) = _
  rw [r.hdr, head.regs.chain]
  exact chain_base _ _ hl hc

private theorem chain_step (answer : Tape) (i : Nat) {s : MachineState} {leaf ch step : Nat}
    {seed : Node} {mask : Word} {node : Node129} (head : StepHead s leaf ch step seed mask node)
    (hl : leaf < 256) (hc : ch < 20) (hs : step < 70) :
    ∃ t, Trace image answer i s 15 144 1 1 t ∧
      StepHead t leaf ch (step + 1) seed mask
        (loNode129 (answer i (Frames.stepRequest 0 3 leaf ch step 0 node))) ∧
      ∀ a : Word, a.toNat < 32 + 16 * leaf ∨ 0x3410 ≤ a.toNat → t.getMem a = s.getMem a := by
  let b := stepBranch.res.toState s
  let call := stepRequest.res.toState b
  let q := Frames.stepRequest 0 3 leaf ch step 0 node
  let after := writeHash call (answer i q)
  let t := stepAnswer.res.toState after
  have r := head.regs.leaf
  have branch : Steps image s 1 1 b :=
    block_steps stepBranch (codeAt 0x1068 26 rfl (by decide)) trivial (entry _ head.pc)
  have go : b.pc = 0x106c := by
    change (if !BitVec.ult (s.getReg .x28) (s.getReg .x29) then (0x1080 : Word) else 0x106c) = _
    rw [head.stepReg, head.limit]
    change (if !BitVec.ult (BitVec.ofNat 64 step) (BitVec.ofNat 64 70) then (0x1080 : Word)
      else 0x106c) = _
    rw [wordUlt (lt_trans hs (by decide)) (by decide)]
    simp [hs]
  have pre : Steps image b 8 8 call := path_steps stepRequest trivial
    (pin_entry (fixedHashBases_entry b _ go r.src r.zero) r.len)
  have packet : hashInput call = q := by
    rw [block1_input call rfl rfl]
    change qBlock1 ((s.getReg .x31 ||| (s.getReg .x28 <<< 33)) ||| s.getReg .x27)
      (s.getMem 0x3008) (s.getReg .x25) (s.getReg .x26) (s.getMem 0x3020) (s.getMem 0x3028)
      (s.getMem 0x3030) (s.getMem 0x3038) = _
    rw [head.zeros.at 0x3008, head.zeros.at 0x3020, head.zeros.at 0x3028, head.zeros.at 0x3030,
      head.zeros.at 0x3038, head.hdr, head.stepReg, head.data.1, head.data.2.1, head.data.2.2,
      step_header _ _ _ _ hl hc hs]
    rfl
  have dst : call.getReg .x12 = treeBase leaf := r.dst
  have hashCall : Trace image answer i call 1 130 1 1 after :=
    Trace.oneHash (path_ecall stepRequest trivial rfl) rfl
      (hashArguments_short call leaf (by omega) rfl rfl dst) packet (by change 0 < 6; decide)
  have post : Steps image after 5 5 t :=
    path_steps stepAnswer (chain_answer_valid after leaf hl dst) (entry _ rfl)
  have keep : ∀ a : Word, a.toNat < 32 + 16 * leaf ∨ 0x3410 ≤ a.toNat → t.getMem a = s.getMem a := by
    intro a ha
    change after.getMem a = s.getMem a
    rw [chain_answer_frame call (answer i q) leaf hl dst a (by omega)]
    exact result_frame_outside_constants stepRequest.res b 0x3000 0x3410 a (by omega) (by decide)
  have zeros : Zeros t := Zeros.keep head.zeros fun a ha => by
    change after.getMem a = s.getMem a
    have high : ∀ a ∈ zeroList, 0x3000 ≤ a.toNat := by zero_list
    rw [chain_answer_frame call _ leaf hl dst a (Or.inr (high a ha))]
    exact zeros_block stepRequest.res b (by zero_list) a ha
  refine ⟨t, Trace.ordinary (branch.trans pre) (hashCall.trans (.ofSteps post)),
    ⟨rfl, ⟨⟨rfl, dst, rfl, rfl, r.leafReg, r.leafLimit, r.hdr,
      seed_keep r.seedMem (fun a ha => keep a (Or.inl (by omega)))⟩, head.regs.chain,
      head.regs.chainLimit, head.regs.maskReg⟩, ?_, head.limit, answer_node call _ leaf dst, head.hdr,
      zeros⟩, keep⟩
  change s.getReg .x28 + BitVec.ofNat 64 1 = _
  rw [head.stepReg, ofNat64_add]

private def chainOn (answer : Tape) (leaf chain : Nat) :
    (n i step : Nat) → Node129 → Node129
  | 0, _, _, node => node
  | n + 1, i, step, node =>
    chainOn answer leaf chain n (i + 1) (step + 1)
      (loNode129 (answer i (Frames.stepRequest 0 3 leaf chain step 0 node)))

private theorem chainOn_const (h : Hash) (leaf chain n i step : Nat) (node : Node129) :
    chainOn (fun _ => h) leaf chain n i step node = Frames.walk h 0 3 leaf chain 0 step node n := by
  induction n generalizing i step node with
  | zero => rfl
  | succ n ih =>
    rw [chainOn, ih, Frames.walk]

private theorem chain_loop (answer : Tape) (leaf chain : Nat) (hl : leaf < 256)
    (hc : chain < 20) (n i step : Nat) (limit : step + n = 70)
    (s : MachineState) (seed : Node) (mask : Word) (node : Node129)
    (head : StepHead s leaf chain step seed mask node) :
    ∃ t, Trace image answer i s (15 * n) (144 * n) n n t ∧
      StepHead t leaf chain 70 seed mask (chainOn answer leaf chain n i step node) ∧
      ∀ a : Word, a.toNat < 32 + 16 * leaf ∨ 0x3410 ≤ a.toNat → t.getMem a = s.getMem a := by
  induction n generalizing i step s node with
  | zero =>
    have h : step = 70 := by omega
    subst step
    exact ⟨s, .empty _ _, head, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨mid, stepTrace, next, frame⟩ := chain_step answer i head hl hc (by omega)
    obtain ⟨t, rest, done, keep⟩ := ih (i + 1) (step + 1) (by omega) mid _ next
    exact ⟨t, (stepTrace.trans rest).costs (by omega) (by omega) (by omega) (by omega),
      done, fun a ha => (keep a ha).trans (frame a ha)⟩

private def endsOn (answer : Tape) (i leaf : Nat) (seed : Node) (c : Nat) : Node129 :=
  let j := i + 71 * c
  chainOn answer leaf c 70 (j + 1) 0 (loNode129 (answer j (Frames.seedRequest seed 0 3 leaf c 0)))

private def maskOn (answer : Tape) (i leaf : Nat) (seed : Node) (n : Nat) : Word :=
  wotsTopMask (fun c : Fin n => endsOn answer i leaf seed c.val)

set_option maxRecDepth 20000 in
private theorem chain_save (answer : Tape) (i : Nat) {s : MachineState} {leaf c : Nat}
    {seed : Node} (head : ChainHead s leaf c seed (maskOn answer i leaf seed c))
    (hl : leaf < 256) (hc : c < 20) :
    ∃ t, Trace image answer (i + 71 * c) s 1075 10234 71 71 t ∧
      ChainHead t leaf (c + 1) seed (maskOn answer i leaf seed (c + 1)) ∧
      (∀ j < 20, arrayNode t 0x3410 j =
        if j = c then node129To128 (endsOn answer i leaf seed c) else arrayNode s 0x3410 j) ∧
      ∀ a : Word, a.toNat < 32 + 16 * leaf → t.getMem a = s.getMem a := by
  let j := i + 71 * c
  let n := endsOn answer i leaf seed c
  obtain ⟨beg, prf, start, keep₁⟩ := prf_run answer j head hl hc
  obtain ⟨done, steps, finish, keep₂⟩ :=
    chain_loop answer leaf c hl hc 70 (j + 1) 0 rfl beg _ _ _ start
  let b := stepBranch.res.toState done
  let t0 := saveEnd.res.toState b
  let t := chainNext.res.toState t0
  have br : Steps image done 1 1 b :=
    block_steps stepBranch (codeAt 0x1068 26 rfl (by decide)) trivial (entry _ finish.pc)
  have go : b.pc = 0x1080 := by
    change (if !BitVec.ult (done.getReg .x28) (done.getReg .x29) then (0x1080 : Word)
      else 0x106c) = _
    rw [finish.stepReg, finish.limit]
    rfl
  have reg : b.getReg .x22 = BitVec.ofNat 64 c := finish.regs.chain
  have lo : (b.getReg .x22 <<< 4) + 0x3410 = endpointBase c := by rw [reg]; exact slot_addr _ _
  have hi : (b.getReg .x22 <<< 4) + 0x3418 = endpointBase c + 8 := by
    rw [← lo, BitVec.add_assoc]
    rfl
  have bound (x : Nat) (hx : x < 20) : 0x3410 + 16 * x + 16 ≤ MEMORY_BYTES := by
    have sz : MEMORY_BYTES = 16777216 := rfl
    omega
  have valid : saveEnd.res.obligs b := by
    change accessValid ((b.getReg .x22 <<< 4) + 0x3418) 8 = true ∧
      accessValid ((b.getReg .x22 <<< 4) + 0x3410) 8 = true
    rw [lo, hi]
    exact And.comm.mp (slot_valid _ _ (by decide) (bound c hc))
  have store : Steps image b 7 7 t0 :=
    path_steps saveEnd valid (pin_entry (entry _ go) finish.regs.leaf.src)
  have next : Steps image t0 1 1 t :=
    block_steps chainNext (codeAt 0x109c 39 rfl (by decide)) trivial (entry _ rfl)
  have tpc : t.pc = if c + 1 < 20 then 0x1028 else 0x10a0 := by
    change (if BitVec.ult (t0.getReg .x22) (t0.getReg .x23) then (0x1028 : Word) else 0x10a0) = _
    rw [show t0.getReg .x22 = BitVec.ofNat 64 (c + 1) by
          change b.getReg .x22 + BitVec.ofNat 64 1 = _
          rw [reg, ofNat64_add],
        show t0.getReg .x23 = BitVec.ofNat 64 20 from finish.regs.chainLimit,
        wordUlt (by omega) (by decide)]
    by_cases h : c + 1 < 20 <;> simp [h]
  have data : stepNode b n := finish.data
  have write (a : Word) (ha : 0x3410 ≤ a.toNat) :
      t.getMem a = writeNode s (endpointBase c) (node129To128 n) a := by
    change (if a = (b.getReg .x22 <<< 4) + 0x3418 then b.getReg .x26
      else if a = (b.getReg .x22 <<< 4) + 0x3410 then b.getReg .x25 else b.getMem a) = _
    rw [lo, hi, data.1, data.2.1,
      show b.getMem a = s.getMem a from (keep₂ a (Or.inr ha)).trans (keep₁ a (Or.inr ha))]
    rfl
  have away (a : Word) (ha : a.toNat < 0x3410 ∨ 0x3550 ≤ a.toNat) : t.getMem a = done.getMem a := by
    have hb : (endpointBase c).toNat = 0x3410 + 16 * c := smallWord _ (by have := bound c hc; omega)
    have hb8 : (endpointBase c + 8).toNat = 0x3410 + 16 * c + 8 :=
      slot_high _ _ (by have := bound c hc; omega)
    change (if a = (b.getReg .x22 <<< 4) + 0x3418 then b.getReg .x26
      else if a = (b.getReg .x22 <<< 4) + 0x3410 then b.getReg .x25 else b.getMem a) = _
    rw [lo, hi, if_neg, if_neg]
    · rfl
    · intro h
      rw [h, hb] at ha
      omega
    · intro h
      rw [h, hb8] at ha
      omega
  have zeroAway : ∀ a ∈ zeroList, a.toNat < 0x3410 ∨ 0x3550 ≤ a.toNat := by zero_list
  have saveZeros : Zeros t := Zeros.keep finish.zeros fun a ha => away a (zeroAway a ha)
  have low (a : Word) (ha : a.toNat < 32 + 16 * leaf) : t.getMem a = s.getMem a := by
    rw [away a (Or.inl (by omega))]
    exact (keep₂ a (Or.inl ha)).trans (keep₁ a (Or.inl ha))
  refine ⟨t, (prf.trans (steps.trans (.ofSteps ((br.trans store).trans next)))).costs
    (by decide) (by decide) (by decide) (by decide), ?_, ?_, low⟩
  · refine ⟨tpc, ⟨⟨rfl, finish.regs.leaf.dst, finish.regs.leaf.zero, finish.regs.leaf.len,
      finish.regs.leaf.leafReg, finish.regs.leaf.leafLimit, finish.regs.leaf.hdr,
      seed_keep head.regs.leaf.seedMem (fun a ha => low a (by omega))⟩, ?_,
      finish.regs.chainLimit, ?_⟩, saveZeros⟩
    · change b.getReg .x22 + BitVec.ofNat 64 1 = _
      rw [reg, ofNat64_add]
    · change b.getReg .x24 ||| BinOp.eval .sll (b.getReg .x27) (b.getReg .x22) = _
      simp only [BinOp.eval]
      rw [show b.getReg .x24 = _ from finish.regs.maskReg, data.2.2, reg, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (lt_trans hc (by decide)), Nat.mod_eq_of_lt (by omega : c < 64),
        BitVec.or_assoc, mask_step]
      exact congrArg (fun mask : Word => (256 : Word) ||| (mask <<< 40))
        (wotsTopMask_snoc (fun k : Fin (c + 1) => endsOn answer i leaf seed k.val) (by omega))
  · intro k hk
    have h₁ : 0x3410 + 16 * c + 8 < MEMORY_BYTES := by have := bound c hc; omega
    have h₂ : 0x3410 + 16 * k + 8 < MEMORY_BYTES := by have := bound k hk; omega
    exact arrayNode_store h₁ h₂ (write _ (by rw [slot_low _ _ h₂]; omega))
      (write _ (by rw [slot_high _ _ h₂]; omega))

private theorem chain_batch (answer : Tape) (i leaf : Nat) (seed : Node) (hl : leaf < 256)
    (s : MachineState) (start : ChainHead s leaf 0 seed (maskOn answer i leaf seed 0))
    (c : Nat) (hc : c ≤ 20) :
    ∃ t, Trace image answer i s (1075 * c) (10234 * c) (71 * c) (71 * c) t ∧
      ChainHead t leaf c seed (maskOn answer i leaf seed c) ∧
      (∀ j < 20, arrayNode t 0x3410 j = if j < c then node129To128 (endsOn answer i leaf seed j)
        else arrayNode s 0x3410 j) ∧
      ∀ a : Word, a.toNat < 32 + 16 * leaf → t.getMem a = s.getMem a := by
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

/-! ## One leaf -/

shrincs_block leafPacket := pathRun {} image 0 11 0x10a0 fixedHashBases
shrincs_block saveLeaf := pathRun {} image 0x10b8 5 0x10b4 SymState.init
shrincs_block leafNext := symRunAux {} (Compact.keygenCode.drop 46) 0x10b8 1 SymState.init

private def leafOn (answer : Tape) (i leaf : Nat) (seed : Node) : Node :=
  loNode (answer (i + 1420)
    (Frames.leafRequest 3 leaf 0 (fun c : Fin 20 => endsOn answer i leaf seed c.val)))

private theorem leafOn_const (h : Hash) (i leaf : Nat) (sk : SecretKey) :
    leafOn (fun _ => h) i leaf (Frames.seed sk) = Frames.topLeaf h sk leaf := by
  have eqEnds : (fun c : Fin 20 => endsOn (fun _ => h) i leaf (Frames.seed sk) c.val) =
      Frames.topEnds h sk leaf :=
    funext (fun c => chainOn_const h leaf c.val 70 (i + 71 * c.val + 1) 0
      (loNode129 (h (Frames.seedRequest (Frames.seed sk) 0 3 leaf c.val 0))))
  unfold leafOn
  rw [eqEnds]
  rfl

private theorem slot_ne (a b : Nat) (ha : a < 0x8000) (hb : b < 0x8000) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b :=
  ofNat64_ne (by omega) (by omega) h

private theorem hashArguments_leaf (s : MachineState) (j : Nat) (hj : j < 400)
    (h₀ : s.getReg .x10 = 0x3400) (h₁ : s.getReg .x11 = 384) (h₂ : s.getReg .x12 = treeBase j) :
    hashArgumentsValid s = true := by
  have sz : MEMORY_BYTES = 16777216 := rfl
  have hb : (treeBase j).toNat = 32 + 16 * j := slot_low _ _ (tree_bound j hj)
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

private theorem arrayNode_frame {s t : MachineState} (j leaf : Nat) (hj : j < leaf)
    (hl : leaf < 256)
    (frame : ∀ a : Word, a.toNat < 32 + 16 * leaf → t.getMem a = s.getMem a) :
    arrayNode t 32 j = arrayNode s 32 j := by
  have bound := tree_bound j (by omega)
  exact Prod.ext (frame _ (by rw [slot_low _ _ bound]; omega))
    (frame _ (by rw [slot_high _ _ bound]; omega))

private theorem count_shift (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> (1 : Nat) = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  have h₂ : n / 2 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hn
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  change n % 2 ^ 64 / 2 = (n / 2) % 2 ^ 64
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt h₂]

private theorem scaled_header (j : Nat) :
    BitVec.ofNat 64 (32 * j) <<< (11 : Nat) = BitVec.ofNat 64 j <<< (16 : Nat) := by
  rw [wordShl, wordShl]
  exact congrArg (BitVec.ofNat 64) (by omega)

private theorem leaf_base (leaf : Nat) (hl : leaf < 256) :
    (BitVec.ofNat 64 leaf <<< 16) ||| BitVec.ofNat 64 0x3000 =
      BitVec.ofNat 64 (12288 + 65536 * leaf) := by
  rw [BitVec.or_comm, word_or_shift _ _ _ (by decide) (by omega)]
  congr 1
  omega

set_option maxHeartbeats 800000 in
private theorem leaf_packet (s : MachineState) (leaf : Nat) (hl : leaf < 256)
    (hreg : s.getReg .x19 = BitVec.ofNat 64 (12288 + 65536 * leaf)) (ends : Fin 20 → Node129)
    (data : ∀ c : Fin 20, arrayNode s 0x3410 c.val = node129To128 (ends c))
    (mask : s.getReg .x24 = (256 : Word) ||| (wotsTopMask ends <<< 40)) (zeros : Zeros s) :
    hashInput (leafPacket.res.toState s) = Frames.leafRequest 3 leaf 0 ends := by
  let t := leafPacket.res.toState s
  have word0 : t.getMem 0x3400 = Frames.header (Frames.base 0 1 3 leaf 0 0) (wotsTopMask ends) := by
    change s.getReg .x19 ||| s.getReg .x24 = _
    rw [hreg, mask, ← BitVec.or_assoc]
    exact leaf_header _ _ hl
  have copied (j : Fin 40) : t.getMem (BitVec.ofNat 64 (0x3410 + 8 * j.val)) =
      if j.val % 2 = 0 then (arrayNode s 0x3410 (j.val / 2)).1
      else (arrayNode s 0x3410 (j.val / 2)).2 := by
    fin_cases j <;> rfl
  have tail (k : Nat) (h₁ : 42 ≤ k) (h₂ : k < 48) :
      t.getMem (BitVec.ofNat 64 (0x3400 + 8 * k)) = 0 := by
    have mem : BitVec.ofNat 64 (0x3400 + 8 * k) ∈ zeroList := by
      interval_cases k <;> simp [zeroList]
    rw [zeros_block leafPacket.res s (by zero_list) _ mem]
    exact zeros _ mem
  rw [hashInput_words t 0x3400 5 rfl rfl (by decide) (by decide)]
  unfold Frames.leafRequest packWords
  refine congrArg (fun sum => (⟨5, BitVec.ofNat _ sum⟩ : Query)) ?_
  refine Finset.sum_congr rfl fun i _ => congrArg (fun w : Word => w.toNat * 2 ^ (64 * i.val)) ?_
  unfold Frames.leafWords
  split
  · rename_i h
    rw [h]
    exact word0
  split
  · rename_i h
    rw [h]
    exact zeros.at 0x3408
  split
  · rename_i h₀ h₁ h
    let j : Fin 40 := ⟨i.val - 2, by omega⟩
    have addr : 0x3400 + 8 * i.val = 0x3410 + 8 * j.val := by dsimp [j]; omega
    rw [addr, copied]
    let c : Fin 20 := ⟨j.val / 2, by have := j.isLt; omega⟩
    have lo : (arrayNode s 0x3410 (j.val / 2)).1 = (ends c).1 := congrArg Prod.fst (data c)
    have hi : (arrayNode s 0x3410 (j.val / 2)).2 = (ends c).2.1 := congrArg Prod.snd (data c)
    change (if j.val % 2 = 0 then _ else _) = (if j.val % 2 = 0 then (ends c).1 else (ends c).2.1)
    rw [lo, hi]
  · rename_i _ _ h
    exact tail i.val (by omega) i.isLt

private structure LeafHead (s : MachineState) (leaf : Nat) (seed : Node) : Prop where
  pc : s.pc = if leaf < 256 then 0x1004 else 0x10bc
  zero : s.getReg .x5 = 0
  leafReg : s.getReg .x9 = BitVec.ofNat 64 (32 * leaf)
  leafLimit : s.getReg .x18 = 8192
  seedMem : nodeAt s 16 = seed
  zeros : Zeros s
  chainLimit : 0 < leaf → s.getReg .x23 = 20

private theorem mask_zero (answer : Tape) (i leaf : Nat) (seed : Node) :
    BitVec.ofNat 64 256 = (256 : Word) ||| (maskOn answer i leaf seed 0 <<< 40) := by
  simp [maskOn, wotsTopMask]

set_option maxRecDepth 20000 in
private theorem leaf_run (answer : Tape) (i : Nat) {s : MachineState} {leaf : Nat}
    {seed : Node} (state : LeafHead s leaf seed) (hl : leaf < 256) :
    ∃ t, Trace image answer i s 21516 205475 1426 1421 t ∧ LeafHead t (leaf + 1) seed ∧
      arrayNode t 32 leaf = leafOn answer i leaf seed ∧
      ∀ j, j < leaf → arrayNode t 32 j = arrayNode s 32 j := by
  have go : s.pc = 0x1004 := by rw [state.pc, if_pos hl]
  let first := startLeaf.res.toState s
  have prep : Steps image s 9 9 first := path_steps startLeaf trivial (entry _ go)
  have head : ChainHead first leaf 0 seed (maskOn answer i leaf seed 0) :=
    ⟨rfl, ⟨⟨rfl, (by
          change (s.getReg .x9 >>> (1 : Nat)) + BitVec.ofNat 64 32 = _
          rw [state.leafReg, count_shift _ (by omega), ofNat64_add]
          unfold treeBase
          exact congrArg (BitVec.ofNat 64) (by omega)), state.zero, rfl, state.leafReg, state.leafLimit,
      (by change (s.getReg .x9 <<< 11) ||| BitVec.ofNat 64 0x3000 = _
          rw [state.leafReg, scaled_header]
          exact leaf_base _ hl), state.seedMem⟩, rfl, rfl,
      (by change BitVec.ofNat 64 256 = _; exact mask_zero answer i leaf seed)⟩, state.zeros⟩
  obtain ⟨ends, chains, done, endTable, treeFrame⟩ :=
    chain_batch answer i leaf seed hl first head 20 (by decide)
  have takeBranch : ends.pc = 0x10a0 := done.pc
  let call := leafPacket.res.toState ends
  have copy : Steps image ends 4 4 call := path_steps leafPacket trivial
    (fixedHashBases_entry _ _ takeBranch done.regs.leaf.src done.regs.leaf.zero)
  let q := Frames.leafRequest 3 leaf 0 (fun c : Fin 20 => endsOn answer i leaf seed c.val)
  have packet : hashInput call = q := by
    apply leaf_packet ends leaf hl done.regs.leaf.hdr _ _ done.regs.maskReg done.zeros
    intro c
    rw [endTable _ c.isLt, if_pos c.isLt]
  have hleaf : ends.getReg .x9 = BitVec.ofNat 64 (32 * leaf) := done.regs.leaf.leafReg
  have dstReg : call.getReg .x12 = treeBase leaf := done.regs.leaf.dst
  let after := writeHash call (answer (i + 1420) q)
  have hashCall : Trace image answer (i + 1420) call 1 780 6 1 after :=
    Trace.oneHash (path_ecall leafPacket trivial rfl) rfl
      (hashArguments_leaf call leaf (by omega) rfl rfl dstReg)
      packet (by change 5 < 6; decide)
  let t0 := saveLeaf.res.toState after
  let t := leafNext.res.toState t0
  have save : Steps image after 1 1 t0 := path_steps saveLeaf trivial (entry _ rfl)
  have back : Steps image t0 1 1 t :=
    block_steps leafNext (codeAt 0x10b8 46 rfl (by decide)) trivial (entry _ rfl)
  have lpc : t.pc = if leaf + 1 < 256 then 0x1004 else 0x10bc := by
    change (if BitVec.ult (t0.getReg .x9) (t0.getReg .x18) then (0x1004 : Word) else 0x10bc) = _
    rw [show t0.getReg .x9 = BitVec.ofNat 64 (32 * (leaf + 1)) by
          change ends.getReg .x9 + BitVec.ofNat 64 32 = _
          rw [hleaf, ofNat64_add]
          exact congrArg (BitVec.ofNat 64) (by omega),
        show t0.getReg .x18 = BitVec.ofNat 64 8192 from done.regs.leaf.leafLimit,
        wordUlt (by omega) (by decide)]
    by_cases h : leaf + 1 < 256
    · simp [h, show 32 * (leaf + 1) < 8192 by omega]
    · simp [h, show ¬ 32 * (leaf + 1) < 8192 by omega]
  have hb : (treeBase leaf).toNat = 32 + 16 * leaf := slot_low _ _ (tree_bound leaf (by omega))
  have fits : (treeBase leaf).toNat + 24 < 2 ^ 64 := by rw [hb]; omega
  have saveHigh (a : Word) (ha : 0x3000 ≤ a.toNat) : t.getMem a = call.getMem a := by
    change after.getMem a = _
    exact writeHash_frame_outside call _ a (treeBase leaf) dstReg fits (Or.inr (by rw [hb]; omega))
  have zeroHigh : ∀ a ∈ zeroList, 0x3000 ≤ a.toNat := by zero_list
  have leafZeros : Zeros t := fun a ha => by
    rw [saveHigh a (zeroHigh a ha)]
    exact (zeros_block leafPacket.res ends (by zero_list) a ha).trans (done.zeros a ha)
  have frame (a : Word) (ha : a.toNat < 32 + 16 * leaf) : call.getMem a = s.getMem a := by
    rw [result_frame_outside_constants leafPacket.res ends 0x3000 0x8000 a (Or.inl (by omega)) (by decide)]
    exact treeFrame a ha
  have seedT : nodeAt t 16 = seed := seed_keep state.seedMem (fun a ha => by
    change after.getMem a = _
    rw [writeHash_frame_outside call _ a (treeBase leaf) dstReg fits (Or.inl (by rw [hb]; omega))]
    exact frame a (by omega))
  have arr (j : Nat) (hj : j ≤ leaf) :
      arrayNode t 32 j = if j = leaf then leafOn answer i leaf seed else arrayNode s 32 j := by
    change arrayNode after 32 j = _
    rw [slot_after_hash call _ leaf j (by omega) (by omega) dstReg (by omega)]
    by_cases h : j = leaf
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h]
      exact arrayNode_frame j leaf (by omega) hl frame
  have beforeHash : Trace image answer i s 21513 204693 1420 1420 call :=
    Trace.ordinary prep (chains.trans (.ofSteps copy))
  refine ⟨t, (beforeHash.trans (hashCall.trans (.ofSteps (save.trans back)))).costs (by decide)
    (by decide) (by decide) (by decide), ?_, ?_, ?_⟩
  · refine ⟨lpc, rfl, ?_, done.regs.leaf.leafLimit, seedT, leafZeros,
      fun _ => done.regs.chainLimit⟩
    change ends.getReg .x9 + BitVec.ofNat 64 32 = _
    rw [hleaf, ofNat64_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · rw [arr leaf (Nat.le_refl _), if_pos rfl]
  · intro j hj
    rw [arr j (by omega), if_neg (by omega)]

private theorem leaf_loop (answer : Tape) (seed : Node) (n leaf : Nat)
    (bound : leaf + n ≤ 256) (s : MachineState) (state : LeafHead s leaf seed) :
    ∃ t, Trace image answer (1421 * leaf) s (21516 * n) (205475 * n)
        (1426 * n) (1421 * n) t ∧ LeafHead t (leaf + n) seed ∧
      (∀ j, j < leaf → arrayNode t 32 j = arrayNode s 32 j) ∧
      (∀ j, leaf ≤ j → j < leaf + n → arrayNode t 32 j = leafOn answer (1421 * j) j seed) := by
  induction n generalizing leaf s with
  | zero =>
    exact ⟨s, .empty _ _, state, fun _ _ => rfl, fun j h₁ h₂ => absurd h₂ (by omega)⟩
  | succ n ih =>
    obtain ⟨m, part, next, here, below⟩ := leaf_run answer (1421 * leaf) state (by omega)
    obtain ⟨t, rest, done, keep, table⟩ := ih (leaf + 1) (by omega) m next
    have rr : Trace image answer (1421 * leaf + 1421) m (21516 * n) (205475 * n) (1426 * n)
        (1421 * n) t := by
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

/-! ## The Merkle tree -/

shrincs_block beginTree := pathRun {} image 0x10c4 4 0x10bc SymState.init
shrincs_block levelTest := pathRun {} image 0x10c8 2 0x10c4 SymState.init
shrincs_block levelBranch := symRunAux {} (Compact.keygenCode.drop 50) 0x10c8 1 SymState.init
shrincs_block beginLevel := pathRun {} image 0x10d4 4 0x10cc SymState.init
shrincs_block treeRequest :=
  pathRun {noAlias := true} image 0 22 0x10d4 (pin SymState.init .x10 0x3000)
shrincs_block treeAnswer := pathRun {} image 0x1110 5 0x1108 SymState.init
shrincs_block pairBranch := symRunAux {} (Compact.keygenCode.drop 68) 0x1110 1 SymState.init
shrincs_block nextLevel := pathRun {} image 0x10c4 5 0x1114 SymState.init
shrincs_block returnRoot := pathRun {} image 0 8 0x1120 SymState.init

/-- The three words of the pair request that no tree store writes. -/
private structure TreeZeros (s : MachineState) : Prop where
  t1 : s.getMem 0x3008 = 0
  t6 : s.getMem 0x3030 = 0
  t7 : s.getMem 0x3038 = 0

/-- The level header: kind 2 (a tree pair), layer 3, and the level at bit 28. -/
private def levelHdr (level : Nat) : Word := BitVec.ofNat 64 (0x3200 + 2 ^ 28 * level)

private structure TreeRegs (s : MachineState) (level pairs : Nat) : Prop where
  src : s.getReg .x10 = 0x3000
  zero : s.getReg .x5 = 0
  levelReg : s.getReg .x31 = levelHdr level
  countReg : s.getReg .x18 = BitVec.ofNat 64 (32 * pairs)
  stopReg : s.getReg .x23 = 20

/-- Pair cursor `j`: `s3` is the scaled index `32 * j` and the HASH destination `a2` points
at slot `j`. The request reads both children at fixed offsets from `s3`. -/
private structure TreeAt (s : MachineState) (loc : Word) (level j pairs : Nat) : Prop where
  pc : s.pc = loc
  regs : TreeRegs s level pairs
  parentReg : s.getReg .x19 = BitVec.ofNat 64 (32 * j)
  writePtr : s.getReg .x12 = treeBase j
  zeros : TreeZeros s

private theorem tree_header (j level : Nat) (hj : j < 4096) (hl : level < 8) :
    (BitVec.ofNat 64 j <<< 16) ||| levelHdr level =
      Frames.header (Frames.base 0 2 3 j level 0) (topBit64 0 ||| (topBit64 0 <<< 1)) := by
  have split : levelHdr level = BitVec.ofNat 64 0x3200 ||| BitVec.ofNat 64 (2 ^ 28 * level) := by
    rw [or_add (x := BitVec.ofNat 64 0x3200) 14 (by simp)
      (by simp only [BitVec.toNat_ofNat]; omega), ofNat64_add]
    rfl
  rw [split, ← BitVec.or_assoc, BitVec.or_comm (BitVec.ofNat 64 j <<< 16) (BitVec.ofNat 64 0x3200),
    or_add (x := BitVec.ofNat 64 0x3200) 16 (by simp)
      (by simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega),
    or_add (x := BitVec.ofNat 64 0x3200 + (BitVec.ofNat 64 j <<< 16)) 28
      (by simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq]; omega)
      (by simp only [BitVec.toNat_ofNat]; omega)]
  have z : (topBit64 0 ||| (topBit64 0 <<< 1)) = BitVec.ofNat 64 0 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [Frames.base, header_toNat, z]
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem ofNat_add8 (n : Nat) : BitVec.ofNat 64 n + 8 = BitVec.ofNat 64 (n + 8) :=
  ofNat64_add n 8

private theorem tree_ptr (s : MachineState) (j o : Nat)
    (reg : s.getReg .x19 = BitVec.ofNat 64 (32 * j)) :
    s.getReg .x19 + BitVec.ofNat 64 o = BitVec.ofNat 64 (32 * j + o) := by
  rw [reg, ofNat64_add]

private theorem treeRequest_obligs {s : MachineState} {j : Nat}
    (reg : s.getReg .x19 = BitVec.ofNat 64 (32 * j)) (hj : j < 192) :
    treeRequest.res.obligs s := by
  have sz : MEMORY_BYTES = 16777216 := rfl
  simp only [treeRequest.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval,
    tree_ptr s j 32 reg, tree_ptr s j 40 reg, tree_ptr s j 48 reg, tree_ptr s j 56 reg]
  repeat' apply And.intro
  all_goals first
    | exact validDword _ (by omega) (by omega)
    | exact ofNat64_ne (by omega) (by omega) (by omega)

private theorem tree_packet {s : MachineState} {loc : Word} {level j pairs : Nat}
    (head : TreeAt s loc level j pairs) (hl : level < 8) (hj : j < 192) :
    hashInput (treeRequest.res.toState s) =
      Frames.pairRequest 2 3 j level 0 (Frames.asWide (arrayNode s 32 (2 * j)))
        (Frames.asWide (arrayNode s 32 (2 * j + 1))) := by
  let t := treeRequest.res.toState s
  rw [block1_input t rfl rfl]
  have e0 : s.getReg .x19 + 32#64 = BitVec.ofNat 64 (32 + 16 * (2 * j)) :=
    (tree_ptr s j 32 head.parentReg).trans (congrArg (BitVec.ofNat 64) (by omega))
  have e1 : s.getReg .x19 + 40#64 = BitVec.ofNat 64 (32 + 16 * (2 * j)) + 8 :=
    (tree_ptr s j 40 head.parentReg).trans ((congrArg (BitVec.ofNat 64) (by omega)).trans (ofNat_add8 _).symm)
  have e2 : s.getReg .x19 + 48#64 = BitVec.ofNat 64 (32 + 16 * (2 * j + 1)) :=
    (tree_ptr s j 48 head.parentReg).trans (congrArg (BitVec.ofNat 64) (by omega))
  have e3 : s.getReg .x19 + 56#64 = BitVec.ofNat 64 (32 + 16 * (2 * j + 1)) + 8 :=
    (tree_ptr s j 56 head.parentReg).trans ((congrArg (BitVec.ofNat 64) (by omega)).trans (ofNat_add8 _).symm)
  change qBlock1 ((s.getReg .x19 <<< 11) ||| s.getReg .x31)
    (s.getMem 0x3008) (s.getMem (s.getReg .x19 + 32#64)) (s.getMem (s.getReg .x19 + 40#64))
    (s.getMem (s.getReg .x19 + 48#64)) (s.getMem (s.getReg .x19 + 56#64)) (s.getMem 0x3030)
    (s.getMem 0x3038) = _
  rw [head.zeros.t1, head.zeros.t6, head.zeros.t7, e0, e1, e2, e3, head.parentReg,
    head.regs.levelReg, scaled_header, tree_header _ _ (by omega) hl]
  rfl

private def foldValue (answer : Tape) (i level : Nat) (s : MachineState) (j : Nat) : Node :=
  loNode (answer (i + j) (Frames.pairRequest 2 3 j level 0 (Frames.asWide (arrayNode s 32 (2 * j)))
    (Frames.asWide (arrayNode s 32 (2 * j + 1)))))

private theorem tree_step (answer : Tape) (i : Nat)
    {s : MachineState} {level j pairs : Nat} (state : TreeAt s 0x10d4 level j pairs)
    (hl : level < 8) (hc : pairs ≤ 128) (hj : j < pairs) :
    ∃ t, Trace image answer (i + j) s 15 144 1 1 t ∧ TreeAt t 0x1110 level (j + 1) pairs ∧
      ∀ k, k < 400 → k ≠ j + 1 → arrayNode t 32 k =
        if k = j then foldValue answer i level s j else arrayNode s 32 k := by
  let call := treeRequest.res.toState s
  let q := Frames.pairRequest 2 3 j level 0 (Frames.asWide (arrayNode s 32 (2 * j)))
    (Frames.asWide (arrayNode s 32 (2 * j + 1)))
  let after := writeHash call (answer (i + j) q)
  let t := treeAnswer.res.toState after
  have obl := treeRequest_obligs state.parentReg (by omega : j < 192)
  have requestPath : Steps image s 12 12 call :=
    path_steps treeRequest obl (pin_entry (entry _ state.pc) state.regs.src)
  have packet : hashInput call = q := tree_packet state hl (by omega)
  have wp : call.getReg .x12 = treeBase j := state.writePtr
  have hashCall : Trace image answer (i + j) call 1 130 1 1 after :=
    Trace.oneHash (path_ecall treeRequest obl rfl)
      state.regs.zero (hashArguments_short call j (by omega) rfl rfl wp) packet
      (by change 0 < 6; decide)
  have suffix : Steps image after 2 2 t := path_steps treeAnswer trivial (entry _ rfl)
  have hb : (treeBase j).toNat = 32 + 16 * j := slot_low _ _ (tree_bound j (by omega))
  have fits : (treeBase j).toNat + 24 < 2 ^ 64 := by rw [hb]; omega
  have high (a : Word) (ha : 0x3000 ≤ a.toNat) : t.getMem a = call.getMem a :=
    writeHash_frame_outside call _ a (treeBase j) wp fits (Or.inr (by rw [hb]; omega))
  have treeZeros : TreeZeros t :=
    ⟨(high 0x3008 (by decide)).trans state.zeros.t1, (high 0x3030 (by decide)).trans state.zeros.t6,
     (high 0x3038 (by decide)).trans state.zeros.t7⟩
  refine ⟨t, Trace.ordinary requestPath (hashCall.trans (.ofSteps suffix)),
    ⟨rfl, ⟨rfl, state.regs.zero, state.regs.levelReg, state.regs.countReg, state.regs.stopReg⟩, ?_, ?_,
      treeZeros⟩, ?_⟩
  · change after.getReg .x19 + BitVec.ofNat 64 32 = _
    rw [show after.getReg .x19 = BitVec.ofNat 64 (32 * j) from state.parentReg, ofNat64_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · change after.getReg .x12 + BitVec.ofNat 64 16 = _
    rw [show after.getReg .x12 = treeBase j from state.writePtr]
    unfold treeBase
    rw [ofNat64_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · intro k hk hne
    change arrayNode after 32 k = _
    rw [slot_after_hash call _ j k (by omega) hk wp hne]
    by_cases same : k = j
    · rw [if_pos same, if_pos same]
      rfl
    · rw [if_neg same, if_neg same]
      unfold arrayNode nodeAt
      have kb := tree_bound k hk
      rw [result_frame_outside_constants treeRequest.res s 0x3000 0x8000 _
          (Or.inl (by rw [slot_low _ _ kb]; omega)) (by decide),
        result_frame_outside_constants treeRequest.res s 0x3000 0x8000 _
          (Or.inl (by rw [slot_high _ _ kb]; omega)) (by decide)]

private theorem pair_continue (s : MachineState) {level j pairs : Nat}
    (state : TreeAt s 0x1110 level j pairs) (hc : pairs ≤ 128) (hj : j < pairs) :
    Steps image s 1 1 (pairBranch.res.toState s) ∧
      TreeAt (pairBranch.res.toState s) 0x10d4 level j pairs := by
  refine ⟨block_steps pairBranch (codeAt 0x1110 68 rfl (by decide)) trivial (entry _ state.pc),
    ?_, ⟨state.regs.src, state.regs.zero, state.regs.levelReg, state.regs.countReg, state.regs.stopReg⟩,
    state.parentReg, state.writePtr,
    ⟨state.zeros.t1, state.zeros.t6, state.zeros.t7⟩⟩
  change (if BitVec.ult (s.getReg .x19) (s.getReg .x18) then (0x10d4 : Word) else 0x1114) = _
  rw [state.parentReg, state.regs.countReg, wordUlt (by omega) (by omega)]
  simp [show 32 * j < 32 * pairs by omega]

private theorem tree_node_loop (answer : Tape) (i level pairs p : Nat) (s : MachineState)
    (start : TreeAt s 0x10d4 level 0 pairs) (hl : level < 8) (hb : pairs ≤ 128)
    (hp1 : 1 ≤ p) (hp : p ≤ pairs) :
    ∃ t, Trace image answer i s (16 * p - 1) (145 * p - 1) p p t ∧
      TreeAt t 0x1110 level p pairs ∧
      (∀ k < 400, (k < p ∨ 2 * p ≤ k) → arrayNode t 32 k =
        if k < p then foldValue answer i level s k else arrayNode s 32 k) := by
  induction p, hp1 using Nat.le_induction with
  | base =>
    obtain ⟨t, path, head, mem⟩ := tree_step answer i start hl hb (by omega)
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
    obtain ⟨t, next, state, mem⟩ := tree_step answer i ready hl hb (by omega)
    have same (k : Nat) : arrayNode b 32 k = arrayNode m 32 k := rfl
    have l : arrayNode b 32 (2 * p) = arrayNode s 32 (2 * p) :=
      (table _ (by omega) (Or.inr (by omega))).trans (if_neg (by omega))
    have r : arrayNode b 32 (2 * p + 1) = arrayNode s 32 (2 * p + 1) :=
      (table _ (by omega) (Or.inr (by omega))).trans (if_neg (by omega))
    refine ⟨t, (done.trans (Trace.ordinary br next)).costs (by omega) (by omega) (by omega)
      (by omega), state, ?_⟩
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

private structure LevelHead (s : MachineState) (level cnt : Nat) : Prop where
  pc : s.pc = 0x10c4
  src : s.getReg .x10 = 0x3000
  zero : s.getReg .x5 = 0
  levelReg : s.getReg .x31 = levelHdr level
  countReg : s.getReg .x18 = BitVec.ofNat 64 (32 * cnt)
  stopReg : s.getReg .x23 = 20
  zeros : TreeZeros s

private theorem begin_tree (s : MachineState) (seed : Node) (head : LeafHead s 256 seed) :
    let t := beginTree.res.toState s
    Steps image s 2 2 t ∧ LevelHead t 0 256 ∧ ∀ j, arrayNode t 32 j = arrayNode s 32 j :=
  have hp : s.pc = 0x10bc := head.pc
  ⟨path_steps beginTree trivial (entry _ hp),
    ⟨rfl, rfl, head.zero, rfl, head.leafLimit, head.chainLimit (by decide),
      ⟨head.zeros.at 0x3008, head.zeros.at 0x3030, head.zeros.at 0x3038⟩⟩, fun _ => rfl⟩

private theorem begin_level (s : MachineState) (level cnt : Nat) (hc : 1 < cnt) (hb : cnt ≤ 256)
    (even : cnt % 2 = 0) (cursor : LevelHead s level cnt) :
    ∃ t, Steps image s 4 4 t ∧ TreeAt t 0x10d4 level 0 (cnt / 2) ∧
      ∀ j, arrayNode t 32 j = arrayNode s 32 j := by
  let a := levelTest.res.toState s
  let b := levelBranch.res.toState a
  let t := beginLevel.res.toState b
  have pre : Steps image s 1 1 a := path_steps levelTest trivial (entry _ cursor.pc)
  have br : Steps image a 1 1 b :=
    block_steps levelBranch (codeAt 0x10c8 50 rfl (by decide)) trivial (entry _ rfl)
  have half : s.getReg .x18 >>> (1 : Nat) = BitVec.ofNat 64 (32 * (cnt / 2)) := by
    rw [cursor.countReg, count_shift _ (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have go : b.pc = 0x10cc := by
    change (if BitVec.ult (s.getReg .x18 >>> (1 : Nat)) (s.getReg .x23) then
      (0x1120 : Word) else 0x10cc) = _
    rw [half, show s.getReg .x23 = BitVec.ofNat 64 20 from cursor.stopReg,
      wordUlt (by omega) (by decide)]
    simp [show ¬ 32 * (cnt / 2) < 20 by omega]
  have post : Steps image b 2 2 t := path_steps beginLevel trivial (entry _ go)
  have count : t.getReg .x18 = BitVec.ofNat 64 (32 * (cnt / 2)) := half
  exact ⟨t, pre.trans (br.trans post),
    ⟨rfl, ⟨cursor.src, cursor.zero, cursor.levelReg, count, cursor.stopReg⟩, rfl, rfl,
      ⟨cursor.zeros.t1, cursor.zeros.t6, cursor.zeros.t7⟩⟩, fun _ => rfl⟩

private theorem advance_level (s : MachineState) (level pairs : Nat)
    (cursor : TreeAt s 0x1110 level pairs pairs) :
    ∃ t, Steps image s 4 4 t ∧ LevelHead t (level + 1) pairs ∧
      ∀ j, arrayNode t 32 j = arrayNode s 32 j := by
  let a := pairBranch.res.toState s
  let t := nextLevel.res.toState a
  have br : Steps image s 1 1 a :=
    block_steps pairBranch (codeAt 0x1110 68 rfl (by decide)) trivial (entry _ cursor.pc)
  have go : a.pc = 0x1114 := by
    change (if BitVec.ult (s.getReg .x19) (s.getReg .x18) then (0x10d4 : Word) else 0x1114) = _
    rw [cursor.parentReg, cursor.regs.countReg]
    simp [BitVec.ult]
  have cp : Steps image a 3 3 t := path_steps nextLevel trivial (entry _ go)
  refine ⟨t, br.trans cp, ⟨rfl, cursor.regs.src, cursor.regs.zero, ?_, cursor.regs.countReg, cursor.regs.stopReg,
    ⟨cursor.zeros.t1, cursor.zeros.t6, cursor.zeros.t7⟩⟩, fun _ => rfl⟩
  change s.getReg .x31 + BitVec.ofNat 64 0x10000000 = _
  rw [cursor.regs.levelReg]
  unfold levelHdr
  rw [ofNat64_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

private def treeCost (per : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => per * 2 ^ n + 7 + treeCost per n

private theorem tree_levels (answer : Tape) (i n : Nat) (hn : n ≤ 8) (s : MachineState)
    (sk : SecretKey) (cursor : LevelHead s (8 - n) (2 ^ n))
    (table : ∀ h : Hash, answer = (fun _ => h) →
      ∀ j < 2 ^ n, arrayNode s 32 j = Frames.topNode h sk (8 - n) j) :
    ∃ t, Trace image answer i s (treeCost 16 n) (treeCost 145 n) (2 ^ n - 1) (2 ^ n - 1) t ∧
      LevelHead t 8 1 ∧
      (∀ h : Hash, answer = (fun _ => h) → arrayNode t 32 0 = Frames.topNode h sk 8 0) := by
  induction n generalizing i s with
  | zero => exact ⟨s, .empty _ _, cursor, fun h ha => table h ha 0 (by decide)⟩
  | succ n ih =>
    let pairs := 2 ^ n
    let level := 8 - (n + 1)
    have hpow : 2 ^ (n + 1) = 2 * pairs := by rw [Nat.pow_succ, Nat.mul_comm]
    have hbound : pairs ≤ 128 := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show n ≤ 7 by omega)
      simpa [pairs] using this
    have hpos : 1 ≤ pairs := Nat.one_le_two_pow
    have hc : 1 < 2 ^ (n + 1) := by omega
    have hb : 2 ^ (n + 1) ≤ 256 := by omega
    obtain ⟨first, prep, begin, mem⟩ := begin_level s level (2 ^ (n + 1)) hc hb (by rw [hpow]; omega) cursor
    have half : 2 ^ (n + 1) / 2 = pairs := by omega
    rw [half] at begin
    obtain ⟨mid, nodes, used, folded⟩ :=
      tree_node_loop answer i level pairs pairs first begin (by omega) hbound hpos (Nat.le_refl _)
    obtain ⟨last, advance, next, same⟩ := advance_level mid level pairs used
    have nextHead : LevelHead last (8 - n) (2 ^ n) := by
      rw [show 8 - n = level + 1 by omega]
      exact next
    have nextTable (h : Hash) (ha : answer = fun _ => h) (j : Nat) (hj : j < 2 ^ n) :
        arrayNode last 32 j = Frames.topNode h sk (8 - n) j := by
      rw [same, folded j (by omega) (Or.inl hj), if_pos hj, show 8 - n = level + 1 by omega]
      unfold foldValue
      rw [ha, mem, mem, table h ha (2 * j) (by omega), table h ha (2 * j + 1) (by omega)]
      rfl
    obtain ⟨t, rest, done, root⟩ := ih (i + pairs) (by omega) last nextHead nextTable
    have path := Trace.ordinary prep (nodes.trans (Trace.ordinary advance rest))
    refine ⟨t, path.costs ?_ ?_ ?_ ?_, done, root⟩
    · change treeCost 16 n + 4 + (16 * pairs - 1) + 4 = 16 * 2 ^ n + 7 + treeCost 16 n
      omega
    · change 4 + ((145 * pairs - 1) + (4 + treeCost 145 n)) = 145 * 2 ^ n + 7 + treeCost 145 n
      omega
    · omega
    · omega

private theorem unpackNode_inj : Function.Injective Spec.unpackNode16 := by
  intro a b eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 64
  · have e := congrArg (fun n : Node => n.1.getLsbD i) eq
    simpa only [Spec.unpackNode16, BitVec.getLsbD_extractLsb', h, decide_true, Bool.true_and,
      Nat.zero_add] using e
  · have hn : i - 64 < 64 := by omega
    have sum : 64 + (i - 64) = i := by omega
    have e := congrArg (fun n : Node => n.2.getLsbD (i - 64)) eq
    simpa only [Spec.unpackNode16, BitVec.getLsbD_extractLsb', hn, decide_true, Bool.true_and, sum] using e

private theorem returnRoot_output (s : MachineState) :
    readOutput Compact.submission.sizes Compact.submission.layout .keygen
      (returnRoot.res.toState s) = Spec.packNode16 (arrayNode s 32 0) := by
  let t := returnRoot.res.toState s
  change readBuffer t 32 16 = _
  apply unpackNode_inj
  rw [Spec.unpackNode16_packNode16, readBuffer_packWords t 32 2 (by decide) (by decide)]
  let words : Fin 2 → Word := fun j => t.getMem (BitVec.ofNat 64 (32 + 8 * j.val))
  change (unpackWord (packWords 2 words) 0, unpackWord (packWords 2 words) 1) = _
  rw [unpackWord_packWords, unpackWord_packWords]
  rfl

/-! ## The whole run -/

private theorem keygen_trace (answer : Tape) (sk : SecretKey) :
    ∃ k c t, k < 6000000 ∧ c < 53000000 ∧
      Trace image answer 0 (loaded sk) k c 365311 364031 t ∧
      fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = 0 ∧
      (∀ h : Hash, answer = (fun _ => h) →
        readOutput Compact.submission.sizes Compact.submission.layout .keygen t =
          Frames.keygenF h sk) := by
  let seed := Frames.seed sk
  let s := setup.res.toState (loaded sk)
  have initialLeaf : s.getReg .x9 = 0 := by
    change (loaded sk).getReg .x9 = 0
    simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x2 ≠ .x9),
      MachineState.getReg_writeBytesAsWords]
    rfl
  have initialZero : s.getReg .x5 = 0 := by
    change (loaded sk).getReg .x5 = 0
    simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x2 ≠ .x5),
      MachineState.getReg_writeBytesAsWords]
    rfl
  have zeros : Zeros s := by
    have z (a : Nat) (lo : 32 ≤ a) (hi : a < 2 ^ 64) : s.getMem (BitVec.ofNat 64 a) = 0 :=
      init_mem sk a lo hi
    intro a ha
    simp only [zeroList, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact z _ (by decide) (by decide)
  have head : LeafHead s 0 seed := ⟨rfl, initialZero, initialLeaf, rfl, setup_seed sk, zeros, fun h => (Nat.not_lt_zero 0 h).elim⟩
  obtain ⟨leaves, trace, done, _, table⟩ := leaf_loop answer seed 256 0 (by decide) s head
  obtain ⟨prep, cursor, keep⟩ := begin_tree leaves seed done
  let first := beginTree.res.toState leaves
  have initTable (h : Hash) (ha : answer = fun _ => h) (j : Nat) (hj : j < 2 ^ 8) :
      arrayNode first 32 j = Frames.topNode h sk (8 - 8) j := by
    rw [keep, table j (by omega) (by omega), ha]
    exact leafOn_const h _ _ sk
  obtain ⟨rootState, merkle, finished, rootValue⟩ :=
    tree_levels answer 363776 8 (by decide) first sk cursor initTable
  let a := levelTest.res.toState rootState
  let b := levelBranch.res.toState a
  have pre : Steps image rootState 1 1 a := path_steps levelTest trivial (entry _ finished.pc)
  have branch : Steps image a 1 1 b :=
    block_steps levelBranch (codeAt 0x10c8 50 rfl (by decide)) trivial (entry _ rfl)
  have go : b.pc = 0x1120 := by
    change (if BitVec.ult (rootState.getReg .x18 >>> (1 : Nat)) (rootState.getReg .x23) then
      (0x1120 : Word) else 0x10cc) = _
    rw [finished.countReg, finished.stopReg]
    rfl
  let t := returnRoot.res.toState b
  have finish : Steps image b 2 2 t := path_steps returnRoot trivial (entry _ go)
  have path := Trace.ordinary (setup_path sk)
    ((trace.trans (Trace.ordinary prep merkle)).trans
      (Trace.ofSteps (i := 364031) (answer := answer) (pre.trans (branch.trans finish))))
  refine ⟨_, _, t, by decide, by decide, path, path_ecall returnRoot trivial rfl, rfl, rfl, ?_⟩
  intro h ha
  have hv : arrayNode b 32 0 = Frames.topNode h sk 8 0 := rootValue h ha
  rw [returnRoot_output, hv]
  rfl

theorem keygen_summary (h : Hash) (sk : SecretKey) :
    let p := Compact.submission.run .keygen sk
    (evalWithAnswerFn h p).output = some (Frames.keygenF h sk) ∧
    (evalWithAnswerFn h p).compressions = 365311 ∧
    Spec.hashCalls h p = 364031 ∧ (evalWithAnswerFn h p).cycles < CYCLE_LIMIT := by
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
  change evalWithAnswerFn h (execute (Compact.submission.image .keygen) CYCLE_LIMIT
    (initialState Compact.submission .keygen sk)) = _ ∧
    Spec.hashCalls h (execute (Compact.submission.image .keygen) CYCLE_LIMIT
      (initialState Compact.submission .keygen sk)) = _ at ev
  rw [ev.1, ev.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change some (readOutput Compact.submission.sizes Compact.submission.layout .keygen t) = _
    rw [run]
  · rfl
  · simp [Spec.hashCalls_pure]
  · change c + 1 < CYCLE_LIMIT
    unfold CYCLE_LIMIT
    omega

end ShrincsGolfCandidate.CompactKeygen2928.Refinement
