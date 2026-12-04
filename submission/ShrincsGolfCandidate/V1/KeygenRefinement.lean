import ShrincsGolfCandidate.V1.Images
import ShrincsGolfCandidate.V1.RvCommon

namespace ShrincsGolfCandidate.V1.KeygenRefinement

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon RvCommon.KeygenCopy RvCommon.KeygenTree Requests Digits Spec

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.keygenImage

shrincs_block setup := pathRun {} image 0x1020 9 0x1000 SymState.init

theorem setup_steps (s : MachineState) (pc : s.pc = 0x1000) :
    Steps image s 8 8 (setup.res.toState s) :=
  path_steps setup trivial (pc ▸ SymState.init_toState s)

theorem setup_registers (s : MachineState) :
    let t := setup.res.toState s
    t.pc = 0x1020 ∧ t.getReg .x5 = 0 ∧ t.getReg .x8 = 0x2000 ∧
      t.getReg .x9 = 0x2200 ∧ t.getReg .x18 = 0x10000 ∧ t.getReg .x19 = 0 ∧
      (t.getReg .x26, t.getReg .x27) = (s.getMem 0, s.getMem 8) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

shrincs_block leafStart := pathRun {} image 0x102c 4 0x1020 hashBases
shrincs_block pairHeader := pathRun {} image 0 32 0x102c hashBases
shrincs_block pairAnswer := pathRun {} image 0x1088 6 0x1074 hashBases
shrincs_block chainRequest := pathRun {} image 0 10 0x10d8 hashBases
shrincs_block chainAnswer := symRunAux {} (Images.keygenCode.drop 63) 0x10fc 4 hashBases

/-- State at the head of the chain loop. Only the two payload words and the step
    portion of the header change between HASH requests. -/
structure ChainHead (s : MachineState) (leaf : Nat) (chain : Fin 21)
    (step : Nat) (value : Node) : Prop where
  pc : s.pc = if step < digitMax chain then 0x10d8 else 0x110c
  service : s.getReg .x5 = 0
  source : s.getReg .x8 = 0x2000
  dest : s.getReg .x9 = 0x2200
  lo : s.getReg .x14 = value.1
  hi : s.getReg .x15 = value.2
  index : s.getReg .x23 = BitVec.ofNat 64 step
  limit : s.getReg .x24 = BitVec.ofNat 64 (digitMax chain)
  header : s.getReg .x28 = w0Hdr 0 1 4 leaf chain 0
  nextEndpoint : s.getReg .x31 = BitVec.ofNat 64 (0x2300 + 16 * chain.val)
  number : s.getReg .x22 = BitVec.ofNat 64 chain.val
  word1 : s.getMem 0x2008 = 0
  word4 : s.getMem 0x2020 = 0
  word5 : s.getMem 0x2028 = 0
  word6 : s.getMem 0x2030 = 0
  word7 : s.getMem 0x2038 = 0

private theorem chain_header (leaf : Nat) (chain : Fin 21) (step : Nat)
    (bound : step < 65536) :
    w0Hdr 0 1 4 leaf chain 0 ||| (BitVec.ofNat 64 step <<< 32) =
      w0Hdr 0 1 4 leaf chain step := by
  let low := w0Hdr 0 1 4 leaf chain 0
  have hlo : low.toNat < 2 ^ 32 := by
    dsimp only [low, w0Hdr]
    simp only [BitVec.toNat_ofNat]
    omega
  have hstep : step % 65536 = step := Nat.mod_eq_of_lt bound
  have hstep64 : step % 2 ^ 64 = step := Nat.mod_eq_of_lt (by omega)
  have heq : w0Hdr 0 1 4 leaf chain step = low + (BitVec.ofNat 64 step <<< 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [low, w0Hdr, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [hstep, hstep64]
    omega
  have lo' : BitVec.ofNat 64 low.toNat = low := by simp
  have hi' : low.toNat + step * 2 ^ 32 < 2 ^ 64 := by omega
  have sh : BitVec.ofNat 64 step <<< 32 = BitVec.ofNat 64 (step * 2 ^ 32) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    exact ofNat64_mul _ _
  rw [heq]
  change low ||| (BitVec.ofNat 64 step <<< 32) = low + (BitVec.ofNat 64 step <<< 32)
  calc
    _ = BitVec.ofNat 64 low.toNat ||| (BitVec.ofNat 64 step <<< 32) :=
      congrArg (fun base : Word => base ||| (BitVec.ofNat 64 step <<< 32)) lo'.symm
    _ = BitVec.ofNat 64 (low.toNat + step * 2 ^ 32) := word_or_shift _ _ _ hlo hi'
    _ = _ := by rw [← ofNat64_add, lo', ← sh]

private abbrev loaded (sk : SecretKey) : MachineState := initialState Images.submission .keygen sk

theorem loaded_pc (sk : SecretKey) : (loaded sk).pc = 0x1000 := by
  simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil]
  change ((initialMachine.writeBytesAsWords _ []).writeBytesAsWords _ (bytes sk)).pc = _
  rw [writeBytes_pc, writeBytes_pc]
  rfl

theorem loaded_seed (sk : SecretKey) :
    ((loaded sk).getMem 0, (loaded sk).getMem 8) = skSeed sk := by
  simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
    MachineState.getMem_setReg]
  change (((initialMachine.writeBytesAsWords _ []).writeBytesAsWords 0 (bytes sk)).getMem 0,
    ((initialMachine.writeBytesAsWords _ []).writeBytesAsWords 0 (bytes sk)).getMem 8) = _
  rw [MachineState.writeBytesAsWords_nil]
  exact Prod.ext (written_value 32 sk 0 0 _ (by decide) (by decide) (by decide))
    (written_value 32 sk 0 8 _ (by decide) (by decide) (by decide))

theorem loaded_setup (sk : SecretKey) :
    let s := setup.res.toState (loaded sk)
    Steps image (loaded sk) 8 8 s ∧
      s.pc = 0x1020 ∧ s.getReg .x5 = 0 ∧ s.getReg .x8 = 0x2000 ∧
      s.getReg .x9 = 0x2200 ∧ s.getReg .x18 = 0x10000 ∧ s.getReg .x19 = 0 ∧
      (s.getReg .x26, s.getReg .x27) = skSeed sk := by
  obtain ⟨hpc, ha, hb, hc, hd, he, hf⟩ := setup_registers (loaded sk)
  exact ⟨setup_steps _ (loaded_pc sk), hpc, ha, hb, hc, hd, he, hf.trans (loaded_seed sk)⟩


private theorem digitMax_le (chain : Fin 21) : digitMax chain ≤ 127 := by
  unfold digitMax
  split <;> decide

private theorem chainAnswer_code :
    CodeAt image 0x10fc (Images.keygenCode.drop 63) := by
  exact ⟨by decide, by decide, by decide, by exact ⟨[], by simp [image, Images.keygenImage]⟩⟩

private theorem chainAnswer_steps (s : MachineState) (pc : s.pc = 0x10fc)
    (source : s.getReg .x8 = 0x2000) (dest : s.getReg .x9 = 0x2200) :
    Steps image s 4 4 (chainAnswer.res.toState s) := by
  have hp := hashBases_entry s 0x10fc pc source dest
  simpa only [hp, show chainAnswer.res.steps = 4 from rfl,
    show chainAnswer.res.cycles = 4 from rfl] using
    (symRunAux_sound {} image s _ _ _ _ _ chainAnswer chainAnswer_code
      ((Oblig.all_iff s _).mp (show chainAnswer.res.obligs s from trivial))).1

private theorem chainHash_input {s : MachineState} {leaf : Nat} {chain : Fin 21}
    {step : Nat} {node : Node} (state : ChainHead s leaf chain step node)
    (lt : step < digitMax chain) :
    hashInput (chainRequest.res.toState s) = reqWotsChain 4 leaf chain step 0 node := by
  let t := chainRequest.res.toState s
  rw [hashInput_block1 t rfl rfl]
  have hw0 : t.getMem 0x2000 = s.getReg .x28 ||| (s.getReg .x23 <<< 32) := rfl
  have hw1 : t.getMem 0x2008 = s.getMem 0x2008 := rfl
  have hw2 : t.getMem 0x2010 = s.getReg .x14 := rfl
  have hw3 : t.getMem 0x2018 = s.getReg .x15 := rfl
  have hw4 : t.getMem 0x2020 = s.getMem 0x2020 := rfl
  have hw5 : t.getMem 0x2028 = s.getMem 0x2028 := rfl
  have hw6 : t.getMem 0x2030 = s.getMem 0x2030 := rfl
  have hw7 : t.getMem 0x2038 = s.getMem 0x2038 := rfl
  rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, state.header, state.index,
    state.word1, state.word4, state.word5, state.word6, state.word7, state.lo, state.hi,
    chain_header _ _ _ (by have := digitMax_le chain; omega)]
  rfl

private theorem chain_nextPc (step : Nat) (chain : Fin 21) (lt : step < digitMax chain) :
    (if BitVec.ult (BitVec.ofNat 64 step + 1) (BitVec.ofNat 64 (digitMax chain))
      then (0x10d8 : Word) else 0x110c) =
    if step + 1 < digitMax chain then 0x10d8 else 0x110c := by
  have hm := digitMax_le chain
  have h1 : (BitVec.ofNat 64 (step + 1)).toNat = step + 1 :=
    Nat.mod_eq_of_lt (by omega)
  have h2 : (BitVec.ofNat 64 (digitMax chain)).toNat = digitMax chain :=
    Nat.mod_eq_of_lt (by omega)
  rw [show (1 : Word) = BitVec.ofNat 64 1 by rfl, ofNat64_add]
  simp [BitVec.ult, h1, h2]

private def liveRegs : List Reg := [.x16, .x17, .x18, .x19, .x20, .x21, .x26, .x27, .x31]

structure ChainFrame (s t : MachineState) : Prop where
  regs : ∀ r ∈ liveRegs, t.getReg r = s.getReg r
  mem : ∀ a : Word, 0x2300 ≤ a.toNat → t.getMem a = s.getMem a

theorem ChainFrame.trans {s t u : MachineState} (first : ChainFrame s t) (last : ChainFrame t u) :
    ChainFrame s u :=
  ⟨fun r hr => (last.regs r hr).trans (first.regs r hr),
    fun a ha => (last.mem a ha).trans (first.mem a ha)⟩

theorem chain_step {answer : Tape} {i : Nat} {s : MachineState} {leaf : Nat} {chain : Fin 21}
    {step : Nat} {node : Node} (state : ChainHead s leaf chain step node)
    (lt : step < digitMax chain) :
    ∃ t, Trace image answer i s 13 142 1 1 t ∧
      ChainHead t leaf chain (step + 1)
        (loNode (answer i (reqWotsChain 4 leaf chain step 0 node))) ∧ ChainFrame s t := by
  let q := reqWotsChain 4 leaf chain step 0 node
  let call := chainRequest.res.toState s
  let after := writeHash call (answer i q)
  let t := chainAnswer.res.toState after
  have enter := hashBases_entry s 0x10d8 (state.pc.trans (if_pos lt)) state.source state.dest
  have hprefix : Steps image s 8 8 call := path_steps chainRequest trivial enter
  have hcall := Trace.oneHash (answer := answer) (i := i)
    (path_ecall chainRequest (s := s) trivial rfl)
    (show call.getReg .x5 = 0 from state.service)
    (hashArguments_fixed call rfl rfl rfl) (chainHash_input state lt) (by change 0 < 6; decide)
  have suffix : Steps image after 4 4 t :=
    chainAnswer_steps after rfl rfl rfl
  have hafter (a : Word) := writeHash_words call (answer i q) 0x2200 rfl a
  refine ⟨t, Trace.ordinary hprefix (hcall.trans (Trace.ordinary suffix (.empty _ _))), ?_, ?_⟩
  swap
  · constructor
    · intro r hr
      cases r <;> simp [liveRegs] at hr <;> rfl
    · intro a ha
      change after.getMem a = s.getMem a
      have ne (b : Word) (hb : b.toNat < 0x2300) : a ≠ b := by
        intro h
        rw [h] at ha
        omega
      rw [hafter, if_neg (ne _ (by decide)), if_neg (ne _ (by decide)),
        if_neg (ne _ (by decide)), if_neg (ne _ (by decide))]
      apply result_frame_above _ _ 0x2300 _ ha
      intro entry hm
      simp only [chainRequest.res, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h <;> subst entry <;> simp [Addr.eval]
  constructor
  · change (if BitVec.ult (s.getReg .x23 + 1) (s.getReg .x24) then (0x10d8 : Word)
      else 0x110c) = _
    rw [state.index, state.limit, chain_nextPc _ _ lt]
  · exact state.service
  · rfl
  · rfl
  · change after.getMem 0x2200 = _
    rw [hafter]
    rfl
  · change after.getMem 0x2208 = _
    rw [hafter]
    rfl
  · change s.getReg .x23 + 1 = _
    rw [state.index, ← ofNat64_add]
    rfl
  · exact state.limit
  · exact state.header
  · exact state.nextEndpoint
  · exact state.number
  · change after.getMem 0x2008 = _
    rw [hafter]
    exact state.word1
  · change after.getMem 0x2020 = _
    rw [hafter]
    exact state.word4
  · change after.getMem 0x2028 = _
    rw [hafter]
    exact state.word5
  · change after.getMem 0x2030 = _
    rw [hafter]
    exact state.word6
  · change after.getMem 0x2038 = _
    rw [hafter]
    exact state.word7

/-- Chain iteration with the same query order as `wotsChainF`, also defined for
    arbitrary answer tapes so that the trace accounts for every possible reply. -/
def chainOn (answer : Tape) (leaf : Nat) (chain : Fin 21) :
    Nat → Nat → Node → Nat → Node
  | _, _, node, 0 => node
  | i, step, node, n + 1 =>
      chainOn answer leaf chain (i + 1) (step + 1)
        (loNode (answer i (reqWotsChain 4 leaf chain step 0 node))) n

theorem chainOn_const (h : Hash) (leaf : Nat) (chain : Fin 21)
    (i step n : Nat) (node : Node) :
    chainOn (fun _ => h) leaf chain i step node n = wotsChainF h 4 leaf chain 0 node step n := by
  induction n generalizing i step node with
  | zero => rfl
  | succ n ih =>
      simp only [chainOn, wotsChainF]
      apply ih

theorem chain_loop (answer : Tape) (leaf : Nat) (chain : Fin 21)
    (remaining i step : Nat) (s : MachineState) (node : Node)
    (state : ChainHead s leaf chain step node) (count : step + remaining = digitMax chain) :
    ∃ t, Trace image answer i s (13 * remaining) (142 * remaining) remaining remaining t ∧
      ChainHead t leaf chain (digitMax chain) (chainOn answer leaf chain i step node remaining) ∧
      ChainFrame s t := by
  induction remaining generalizing i step s node with
  | zero =>
      have eq : step = digitMax chain := by omega
      exact ⟨s, .empty _ _, eq ▸ state, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | succ n ih =>
      obtain ⟨u, first, hu, fu⟩ := chain_step (answer := answer) (i := i) state (by omega)
      obtain ⟨t, rest, ht, ft⟩ := ih (i + 1) (step + 1) u _ hu (by omega)
      refine ⟨t, ?_, ht, fu.trans ft⟩
      have all := first.trans rest
      convert all using 1 <;> omega


private theorem pairHeader_word0 (leaf pair : Nat) (hl : leaf < 256) (hp : pair < 11) :
    (((BitVec.ofNat 64 leaf <<< 4) ||| BitVec.ofNat 64 pair) <<< 24) ||| 0x40001 =
      w0PrfSecret 0 4 (leaf * 16 + pair) := by
  change (((BitVec.ofNat 64 leaf <<< 4) ||| BitVec.ofNat 64 pair) <<< 24) ||| BitVec.ofNat 64 0x40001 =
    BitVec.ofNat 64 (0x40001 + 0x1000000 * ((leaf * 16 + pair) % 0x100000000))
  have low : (BitVec.ofNat 64 leaf <<< 4) ||| BitVec.ofNat 64 pair =
      BitVec.ofNat 64 (pair + leaf * 2 ^ 4) := by
    rw [BitVec.or_comm]
    exact word_or_shift pair leaf 4 (by omega) (by omega)
  rw [low, BitVec.or_comm, word_or_shift _ _ _ (by decide) (by omega),
    Nat.mod_eq_of_lt (show leaf * 16 + pair < 0x100000000 by omega)]
  congr 1
  omega


structure PairHead (s : MachineState) (seed : Node) (leaf : Fin 256) (pair : Fin 11) : Prop where
  pc : s.pc = 0x102c
  service : s.getReg .x5 = 0
  source : s.getReg .x8 = 0x2000
  dest : s.getReg .x9 = 0x2200
  leafNumber : s.getReg .x19 = BitVec.ofNat 64 leaf.val
  pairNumber : s.getReg .x20 = BitVec.ofNat 64 pair.val
  seedLo : s.getReg .x26 = seed.1
  seedHi : s.getReg .x27 = seed.2

private theorem pairRequest_query {s seed leaf pair} (state : PairHead s seed leaf pair) :
    hashInput (pairHeader.res.toState s) = reqPrfSecret 0 4 (leaf.val * 16 + pair.val) 0 seed := by
  let t := pairHeader.res.toState s
  rw [hashInput_block1 t rfl rfl]
  have hw0 : t.getMem 0x2000 =
      ((((s.getReg .x19 <<< 4) ||| s.getReg .x20) <<< 24) ||| 0x40001) := rfl
  have hw2 : t.getMem 0x2010 = s.getReg .x26 := rfl
  have hw3 : t.getMem 0x2018 = s.getReg .x27 := rfl
  rw [hw0, hw2, hw3, state.leafNumber, state.pairNumber, state.seedLo, state.seedHi,
    pairHeader_word0 _ _ leaf.isLt pair.isLt]
  rfl

theorem pairRequest_trace (answer : Tape) (i : Nat) {s seed leaf pair}
    (state : PairHead s seed leaf pair) :
    let call := pairHeader.res.toState s
    let digest := answer i (reqPrfSecret 0 4 (leaf.val * 16 + pair.val) 0 seed)
    let after := writeHash call digest
    let t := pairAnswer.res.toState after
    Trace image answer i s 23 152 1 1 t ∧
      t.pc = 0x1088 ∧ t.getReg .x21 = 0 ∧
      (t.getReg .x14, t.getReg .x15) = loNode digest ∧
      (t.getReg .x16, t.getReg .x17) = hiNode digest := by
  let call := pairHeader.res.toState s
  let digest := answer i (reqPrfSecret 0 4 (leaf.val * 16 + pair.val) 0 seed)
  let after := writeHash call digest
  let t := pairAnswer.res.toState after
  have entry := hashBases_entry s 0x102c state.pc state.source state.dest
  have hs : Steps image s 17 17 call := path_steps pairHeader trivial entry
  have hc := Trace.oneHash (answer := answer) (i := i)
    (path_ecall pairHeader (s := s) trivial rfl)
    (show call.getReg .x5 = 0 from state.service)
    (hashArguments_fixed call rfl rfl rfl)
    (pairRequest_query state) (by change 0 < 6; decide)
  have ht : Steps image after 5 5 t := path_steps pairAnswer trivial
    (hashBases_entry after 0x1074 rfl rfl rfl)
  refine ⟨Trace.ordinary hs (hc.trans (Trace.ordinary ht (.empty _ _))), rfl, rfl, ?_, ?_⟩
  · change (after.getMem 0x2200, after.getMem 0x2208) = loNode digest
    rw [writeHash_words call digest 0x2200 rfl, writeHash_words call digest 0x2200 rfl]
    rfl
  · change (after.getMem 0x2210, after.getMem 0x2218) = hiNode digest
    rw [writeHash_words call digest 0x2200 rfl, writeHash_words call digest 0x2200 rfl]
    rfl


private def halfEntry (half : Nat) : SymState := pin hashBases .x21 (BitVec.ofNat 64 half)
shrincs_block useLow := pathRun {} image 0x109c 6 0x1088 (halfEntry 0)
shrincs_block useHigh := pathRun {} image 0x109c 6 0x1088 (halfEntry 1)
shrincs_block maxBranch := symRunAux {} (Images.keygenCode.drop 39) 0x109c 3 hashBases
shrincs_block lastMax := pathRun {} image 0x10ac 2 0x10a8 hashBases
shrincs_block chainSetup := pathRun {} image 0x10d8 12 0x10ac hashBases

private def halfResult (half : Fin 2) : Result :=
  if half.val = 0 then useLow.res else useHigh.res

private def halfSteps (half : Fin 2) : Nat := if half.val = 0 then 3 else 5

private theorem halfSelect_steps (s : MachineState) (half : Fin 2)
    (pc : s.pc = 0x1088) (src : s.getReg .x8 = 0x2000) (dst : s.getReg .x9 = 0x2200)
    (select : s.getReg .x21 = BitVec.ofNat 64 half.val) :
    Steps image s (halfSteps half) (halfSteps half) ((halfResult half).toState s) := by
  have entry := pin_entry (hashBases_entry s 0x1088 pc src dst) select
  fin_cases half
  · exact path_steps useLow trivial entry
  · exact path_steps useHigh trivial entry

private theorem maxBranch_steps (s : MachineState)
    (pc : s.pc = 0x109c) (src : s.getReg .x8 = 0x2000) (dst : s.getReg .x9 = 0x2200) :
    Steps image s 3 3 (maxBranch.res.toState s) := by
  have code : CodeAt image 0x109c (Images.keygenCode.drop 39) :=
    ⟨by decide, by decide, by decide, by exact ⟨[], by simp [image, Images.keygenImage]⟩⟩
  have p := (symRunAux_sound {} image s _ _ _ _ _ maxBranch code
    ((Oblig.all_iff s _).mp (show maxBranch.res.obligs s from trivial))).1
  rw [hashBases_entry s 0x109c pc src dst] at p
  exact p

private theorem stepLimit (s : MachineState) (c : Fin 21)
    (pc : s.pc = 0x109c) (src : s.getReg .x8 = 0x2000) (dst : s.getReg .x9 = 0x2200)
    (index : s.getReg .x22 = BitVec.ofNat 64 c.val) :
    let t := maxBranch.res.toState s
    let u := if c.val < 19 then t else lastMax.res.toState t
    let cost := if c.val < 19 then 3 else 4
    Steps image s cost cost u ∧ u.pc = 0x10ac ∧
      u.getReg .x24 = BitVec.ofNat 64 (digitMax c) ∧
      (∀ r ∈ ([.x5, .x18, .x19, .x20, .x21, .x22, .x26, .x27, .x31,
        .x14, .x15, .x16, .x17] : List Reg), u.getReg r = s.getReg r) ∧
      u.getReg .x8 = 0x2000 ∧ u.getReg .x9 = 0x2200 := by
  let t := maxBranch.res.toState s
  have run := maxBranch_steps s pc src dst
  have hb : (s.getReg .x22).toNat = c.val := by
    rw [index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := c.isLt; omega)]
  have ipc : t.pc = if c.val < 19 then 0x10ac else 0x10a8 := by
    change (if BitVec.ult (s.getReg .x22) 19 then (0x10ac : Word) else 0x10a8) = _
    simp [BitVec.ult, hb]
  dsimp only
  by_cases hc : c.val < 19
  · rw [if_pos hc, if_pos hc]
    refine ⟨run, ipc.trans (if_pos hc), ?_, ?_, rfl, rfl⟩
    · simp [digitMax, hc]
      rfl
    · intro r hr
      cases r <;> simp at hr <;> rfl
  · rw [if_neg hc, if_neg hc]
    have tail : Steps image t 1 1 (lastMax.res.toState t) :=
      path_steps lastMax trivial (hashBases_entry t 0x10a8 (ipc.trans (if_neg hc)) rfl rfl)
    refine ⟨run.trans tail, rfl, ?_, ?_, rfl, rfl⟩
    · simp [digitMax, hc]
      rfl
    · intro r hr
      cases r <;> simp at hr <;> rfl

private theorem setupHeader (leaf : Fin 256) (chain : Fin 21) :
    (0x404#64 ||| (BitVec.ofNat 64 leaf.val <<< 16)) |||
      (BitVec.ofNat 64 chain.val <<< 24) = w0Hdr 0 1 4 leaf.val chain.val 0 := by
  have hc : chain.val < 256 := by have := chain.isLt; omega
  have hl := leaf.isLt
  change BitVec.ofNat 64 0x404 ||| (BitVec.ofNat 64 leaf.val <<< 16) |||
      (BitVec.ofNat 64 chain.val <<< 24) =
    BitVec.ofNat 64 (0x404 + 0x10000 * (leaf.val % 256) + 0x1000000 * (chain.val % 256))
  rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hc,
    word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega)]
  congr 1
  omega


structure HalfHead (s : MachineState) (leaf : Fin 256) (pair : Fin 11) (half : Fin 2)
    (digest : BitVec 256) : Prop where
  pc : s.pc = 0x1088
  service : s.getReg .x5 = 0
  source : s.getReg .x8 = 0x2000
  dest : s.getReg .x9 = 0x2200
  leafNumber : s.getReg .x19 = BitVec.ofNat 64 leaf.val
  pairNumber : s.getReg .x20 = BitVec.ofNat 64 pair.val
  halfNumber : s.getReg .x21 = BitVec.ofNat 64 half.val
  endpoint : s.getReg .x31 = BitVec.ofNat 64 (0x2300 + 16 * (2 * pair.val + half.val))
  low : half.val = 0 → (s.getReg .x14, s.getReg .x15) = loNode digest
  high : (s.getReg .x16, s.getReg .x17) = hiNode digest
  valid : 2 * pair.val + half.val < 21

private def chainNumber (pair : Fin 11) (half : Fin 2) : Fin 21 :=
  ⟨min (2 * pair.val + half.val) 20, by omega⟩

private theorem chainNumber_val {pair : Fin 11} {half : Fin 2} (h : 2 * pair.val + half.val < 21) :
    (chainNumber pair half).val = 2 * pair.val + half.val := by
  simp only [chainNumber]; omega

theorem half_to_chain {s leaf pair half digest} (state : HalfHead s leaf pair half digest) :
    let c := chainNumber pair half
    let node := if half.val = 0 then loNode digest else hiNode digest
    ∃ k t, k ≤ 20 ∧ Steps image s k k t ∧ ChainHead t leaf.val c 0 node ∧
      ChainFrame s t := by
  let c := chainNumber pair half
  let u := (halfResult half).toState s
  have steps := halfSelect_steps s half state.pc state.source state.dest state.halfNumber
  have hupc : u.pc = 0x109c := by fin_cases half <;> rfl
  have hn : u.getReg .x22 = BitVec.ofNat 64 c.val := by
    have e : u.getReg .x22 = (s.getReg .x20 <<< 1) + BitVec.ofNat 64 half.val := by
      fin_cases half
      · exact (BitVec.add_zero _).symm
      · rfl
    have sh (a : Word) : a <<< 1 = 2 * a := by
      rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
      rfl
    rw [e, sh, state.pairNumber, show (2 : Word) = BitVec.ofNat 64 2 from rfl, ofNat64_mul, ofNat64_add,
      chainNumber_val state.valid]
  have hubases : u.getReg .x8 = 0x2000 ∧ u.getReg .x9 = 0x2200 := by
    fin_cases half <;> exact ⟨rfl, rfl⟩
  obtain ⟨maxSteps, maxPc, limit, saved, src, dst⟩ :=
    stepLimit u c hupc hubases.1 hubases.2 hn
  let v := if c.val < 19 then maxBranch.res.toState u else lastMax.res.toState (maxBranch.res.toState u)
  let t := chainSetup.res.toState v
  have hsteps : Steps image v 11 11 t :=
    path_steps chainSetup trivial (hashBases_entry v 0x10ac maxPc src dst)
  have service : v.getReg .x5 = 0 :=
    (saved .x5 (by simp)).trans (by fin_cases half <;> exact state.service)
  have leafReg : v.getReg .x19 = BitVec.ofNat 64 leaf.val :=
    (saved .x19 (by simp)).trans (by fin_cases half <;> exact state.leafNumber)
  have chainReg : v.getReg .x22 = BitVec.ofNat 64 c.val := (saved .x22 (by simp)).trans hn
  have endpoint : v.getReg .x31 = BitVec.ofNat 64 (0x2300 + 16 * c.val) :=
    (saved .x31 (by simp)).trans (by
      rw [chainNumber_val state.valid]; fin_cases half <;> exact state.endpoint)
  have node : (u.getReg .x14, u.getReg .x15) =
      if half.val = 0 then loNode digest else hiNode digest := by
    fin_cases half
    · exact state.low rfl
    · exact state.high
  have lo : v.getReg .x14 = (if half.val = 0 then loNode digest else hiNode digest).1 :=
    (saved .x14 (by simp)).trans (congrArg Prod.fst node)
  have hi : v.getReg .x15 = (if half.val = 0 then loNode digest else hiNode digest).2 :=
    (saved .x15 (by simp)).trans (congrArg Prod.snd node)
  refine ⟨_, t, ?_, (steps.trans maxSteps).trans hsteps, ?_, ?_⟩
  rotate_left 2
  · constructor
    · intro r hr
      have hu : u.getReg r = s.getReg r := by
        fin_cases half <;> cases r <;> simp [liveRegs] at hr <;> first | rfl | exact state.halfNumber.symm
      have hv : v.getReg r = u.getReg r := saved r (by
        cases r <;> simp [liveRegs] at hr ⊢)
      have ht : t.getReg r = v.getReg r := by
        cases r <;> simp [liveRegs] at hr <;> rfl
      exact ht.trans (hv.trans hu)
    · intro a ha
      have ht : t.getMem a = v.getMem a := by
        apply result_frame_above _ _ 0x2300 _ ha
        intro entry hm
        simp only [chainSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h <;> subst entry <;> simp [Addr.eval]
      have hv : v.getMem a = u.getMem a := by
        dsimp only [v]
        split <;> rfl
      have hu : u.getMem a = s.getMem a := by fin_cases half <;> rfl
      exact ht.trans (hv.trans hu)
  · have a : halfSteps half ≤ 5 := by unfold halfSteps; split <;> decide
    have b : (if c.val < 19 then 3 else 4 : Nat) ≤ 4 := by split <;> decide
    omega
  · refine ⟨?_, service, rfl, rfl, lo, hi, rfl, limit, ?_, endpoint, chainReg,
      rfl, rfl, rfl, rfl, rfl⟩
    · have hpos : 0 < digitMax c := by unfold digitMax; split <;> decide
      exact (if_pos hpos).symm
    · change 0x404#64 ||| (v.getReg .x19 <<< 16) ||| (v.getReg .x22 <<< 24) = _
      rw [leafReg, chainReg, setupHeader]


shrincs_block storeBlock := symRunAux {} (Images.keygenCode.drop 67) 0x110c 6 SymState.init

private def storeResult (_half : Fin 2) : Result := storeBlock.res

private theorem storeBlock_pc (s : MachineState) (pair : Fin 11) (half : Fin 2)
    (hp : s.getReg .x20 = BitVec.ofNat 64 pair.val) (hh : s.getReg .x21 = BitVec.ofNat 64 half.val) :
    (storeBlock.res.toState s).pc = if half.val = 0 ∧ pair.val < 10 then 0x1088 else 0x1124 := by
  change storeBlock.res.pc.eval s = _
  rw [show storeBlock.res.pc = E.ite CmpOp.geu (E.bin BinOp.sltu (E.reg Reg.x20) (E.c 10#64))
    (E.bin BinOp.add (E.reg Reg.x21) (E.c 1#64)) (E.c 4232#64) (E.c 4388#64) from rfl]
  simp only [E.eval, CmpOp.eval, BinOp.eval, hp, hh]
  fin_cases half <;> fin_cases pair <;> decide

private def endAddr (c : Fin 21) : Word := BitVec.ofNat 64 (0x2300 + 16 * c.val)

private def putNode (s : MachineState) (a : Word) (node : Node) (b : Word) : Word :=
  if b = a + 8 then node.2 else if b = a then node.1 else s.getMem b

private theorem endpoint_valid (c : Fin 21) :
    accessValid (endAddr c) 8 = true ∧ accessValid (endAddr c + 8) 8 = true := by
  have hc := c.isLt
  have a : (0x2300 + 16 * c.val) < 2 ^ 64 := by omega
  have b : (0x2300 + 16 * c.val + 8) < 2 ^ 64 := by omega
  have a' : (endAddr c).toNat = 0x2300 + 16 * c.val := Nat.mod_eq_of_lt a
  have b' : (endAddr c + 8).toNat = 0x2300 + 16 * c.val + 8 := by
    change (BitVec.ofNat 64 (0x2300 + 16 * c.val) + BitVec.ofNat 64 8).toNat = _
    rw [ofNat64_add]
    exact Nat.mod_eq_of_lt b
  simp only [accessValid, rangeValid, a', b', Bool.and_eq_true_iff, decide_eq_true_eq, MEMORY_BYTES]
  omega

private theorem storeEndpoint_steps (s : MachineState) (half : Fin 2) (c : Fin 21)
    (pc : s.pc = 0x110c) (_select : s.getReg .x21 = BitVec.ofNat 64 half.val)
    (addr : s.getReg .x31 = endAddr c) :
    Steps image s 6 6 ((storeResult half).toState s) := by
  have code : CodeAt image 0x110c (Images.keygenCode.drop 67) :=
    ⟨by decide, by decide, by decide, by exact ⟨[], by simp [image, Images.keygenImage]⟩⟩
  have checks := endpoint_valid c
  have h₀ : accessValid (s.getReg .x31) 8 = true := addr ▸ checks.1
  have h₈ : accessValid (s.getReg .x31 + 8#64) 8 = true := addr ▸ checks.2
  have obl : storeBlock.res.obligs s := by
    simpa only [Result.obligs, storeBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
      using And.intro h₈ h₀
  have run := (symRunAux_sound {} image s _ _ _ _ _ storeBlock code ((Oblig.all_iff s _).mp obl)).1
  rw [← pc, SymState.init_toState] at run
  exact run

private theorem storeEndpoint_mem (s : MachineState) (half : Fin 2) (a : Word) :
    ((storeResult half).toState s).getMem a =
      putNode s (s.getReg .x31) (s.getReg .x14, s.getReg .x15) a := by
  simp only [storeResult, storeBlock.res, Result.toState_getMem, memEval_cons,
      memEval_nil, Addr.eval, E.eval, BitVec.add_zero, putNode]
  rfl

theorem half_trace (answer : Tape) (i : Nat) {s leaf pair half digest}
    (state : HalfHead s leaf pair half digest) :
    let c := chainNumber pair half
    let m := digitMax c
    let node := if half.val = 0 then loNode digest else hiNode digest
    let endpoint := chainOn answer leaf.val c i 0 node m
    ∃ k t, k ≤ 13 * m + 26 ∧ Trace image answer i s k (k + 129 * m) m m t ∧
      t.pc = (if half.val = 0 ∧ pair.val < 10 then 0x1088 else 0x1124) ∧
      t.getReg .x5 = 0 ∧ t.getReg .x8 = 0x2000 ∧ t.getReg .x9 = 0x2200 ∧
      t.getReg .x31 = BitVec.ofNat 64 (0x2300 + 16 * (c.val + 1)) ∧
      t.getReg .x21 = BitVec.ofNat 64 (half.val + 1) ∧
      (∀ r ∈ ([.x16, .x17, .x18, .x19, .x20, .x26, .x27] : List Reg),
        t.getReg r = s.getReg r) ∧
      (∀ a : Word, 0x2300 ≤ a.toNat → t.getMem a = putNode s (endAddr c) endpoint a) := by
  let c := chainNumber pair half
  let m := digitMax c
  obtain ⟨startCost, first, hcost, startSteps, chainState, startFrame⟩ := half_to_chain state
  obtain ⟨last, hashes, endState, chainFrame⟩ :=
    chain_loop answer leaf.val c m i 0 first _ chainState (Nat.zero_add _)
  have lastFrame := startFrame.trans chainFrame
  have select : last.getReg .x21 = BitVec.ofNat 64 half.val :=
    (lastFrame.regs .x21 (by simp [liveRegs])).trans state.halfNumber
  have lastPc : last.pc = 0x110c := endState.pc.trans (if_neg (Nat.lt_irrefl _))
  have store := storeEndpoint_steps last half c lastPc select endState.nextEndpoint
  let t := (storeResult half).toState last
  have res : Trace image answer i s ((6 + 13 * m) + startCost) (startCost + (142 * m + 6)) m m t :=
    Trace.ordinary startSteps (hashes.trans (Trace.ordinary store (.empty _ _)))
  refine ⟨(6 + 13 * m) + startCost, t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 6 + 13 * m + startCost ≤ 13 * m + 26
    omega
  · change Trace image answer i s _ (_ + 129 * m) m m t
    convert res using 1
    omega
  · exact storeBlock_pc last pair half
      ((lastFrame.regs .x20 (by simp [liveRegs])).trans state.pairNumber) select
  · fin_cases half <;> exact endState.service
  · fin_cases half <;> exact endState.source
  · fin_cases half <;> exact endState.dest
  · have eq : t.getReg .x31 = last.getReg .x31 + 16 := by fin_cases half <;> rfl
    rw [eq, endState.nextEndpoint, show (16 : Word) = BitVec.ofNat 64 16 from rfl, ofNat64_add]
    congr 1
  · change last.getReg .x21 + 1 = _
    rw [select]
    exact ofNat64_add _ _
  · intro r hr
    have stable : r ∈ liveRegs := by cases r <;> simp [liveRegs] at hr ⊢
    have eq : t.getReg r = last.getReg r := by
      fin_cases half <;> cases r <;> simp at hr <;> rfl
    exact eq.trans (lastFrame.regs r stable)
  · intro a ha
    rw [storeEndpoint_mem, endState.nextEndpoint, endState.lo, endState.hi]
    unfold putNode
    rw [lastFrame.mem a ha]
    rfl


private def pairReady (s : MachineState) (digest : BitVec 256) : MachineState :=
  pairAnswer.res.toState (writeHash (pairHeader.res.toState s) digest)

private theorem pairReady_mem (s : MachineState) (digest : BitVec 256) (a : Word)
    (bound : 0x2300 ≤ a.toNat) :
    (pairReady s digest).getMem a = s.getMem a := by
  let call := pairHeader.res.toState s
  change (writeHash call digest).getMem a = s.getMem a
  have ne (b : Word) (hb : b.toNat < 0x2300) : a ≠ b := by
    intro h
    rw [h] at bound
    omega
  rw [writeHash_words call digest 0x2200 rfl, if_neg (ne _ (by decide)), if_neg (ne _ (by decide)),
    if_neg (ne _ (by decide)), if_neg (ne _ (by decide))]
  apply result_frame_above _ _ 0x2300 _ bound
  intro entry hm
  simp only [pairHeader.res, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h <;> subst entry <;> simp [Addr.eval]

private def pairLow (pair : Fin 11) : Fin 21 := chainNumber pair 0
private def pairHigh (pair : Fin 11) : Fin 21 := chainNumber pair 1

private theorem pairLow_val (pair : Fin 11) : (pairLow pair).val = 2 * pair.val :=
  chainNumber_val (by have := pair.isLt; change 2 * pair.val + 0 < 21; omega)

private theorem pairHigh_val (pair : Fin 11) (h : pair.val < 10) :
    (pairHigh pair).val = 2 * pair.val + 1 :=
  chainNumber_val (by change 2 * pair.val + 1 < 21; omega)

private theorem pair_digitMax (pair : Fin 11) :
    digitMax (pairLow pair) = (if pair.val < 10 then 63 else 127) ∧
      (pair.val < 10 → digitMax (pairHigh pair) = (if pair.val < 9 then 63 else 127)) := by
  fin_cases pair <;> decide

private def lowMax (pair : Fin 11) : Nat := digitMax (pairLow pair)
private def highMax (pair : Fin 11) : Nat := if pair.val < 10 then digitMax (pairHigh pair) else 0
private def pairCost (pair : Fin 11) : Nat := 1 + lowMax pair + highMax pair

private def resultLo (answer : Tape) (i : Nat) (seed : Node) (leaf : Fin 256) (pair : Fin 11) : Node :=
  let digest := answer i (reqPrfSecret 0 4 (leaf.val * 16 + pair.val) 0 seed)
  chainOn answer leaf.val (pairLow pair) (i + 1) 0 (loNode digest) (lowMax pair)

private def resultHi (answer : Tape) (i : Nat) (seed : Node) (leaf : Fin 256) (pair : Fin 11) : Node :=
  let digest := answer i (reqPrfSecret 0 4 (leaf.val * 16 + pair.val) 0 seed)
  chainOn answer leaf.val (pairHigh pair) (i + (1 + lowMax pair)) 0 (hiNode digest) (digitMax (pairHigh pair))

private def pairMem (answer : Tape) (i : Nat) (seed : Node) (leaf : Fin 256) (pair : Fin 11)
    (s : MachineState) (a : Word) : Word :=
  if pair.val < 10 ∧ a = endAddr (pairHigh pair) + 8 then (resultHi answer i seed leaf pair).2
  else if pair.val < 10 ∧ a = endAddr (pairHigh pair) then (resultHi answer i seed leaf pair).1
  else putNode s (endAddr (pairLow pair)) (resultLo answer i seed leaf pair) a

theorem pair_body (answer : Tape) (i : Nat) {s seed leaf pair}
    (state : PairHead s seed leaf pair)
    (endpoint : s.getReg .x31 = endAddr (pairLow pair)) :
    let calls := pairCost pair
    ∃ k t, k ≤ 75 + 13 * (calls - 1) ∧
      Trace image answer i s k (k + 129 * calls) calls calls t ∧
      t.pc = 0x1124 ∧ t.getReg .x5 = 0 ∧ t.getReg .x8 = 0x2000 ∧ t.getReg .x9 = 0x2200 ∧
      t.getReg .x31 = BitVec.ofNat 64 (0x2300 + 16 * min (2 * pair.val + 2) 21) ∧
      t.getReg .x19 = BitVec.ofNat 64 leaf.val ∧ t.getReg .x20 = BitVec.ofNat 64 pair.val ∧
      t.getReg .x26 = seed.1 ∧ t.getReg .x27 = seed.2 ∧ t.getReg .x18 = s.getReg .x18 ∧
      (∀ a : Word, 0x2300 ≤ a.toNat → t.getMem a = pairMem answer i seed leaf pair s a) := by
  let digest := answer i (reqPrfSecret 0 4 (leaf.val * 16 + pair.val) 0 seed)
  let first := pairReady s digest
  have hp := pair.isLt
  obtain ⟨prefixPath, firstPc, select, low, high⟩ := pairRequest_trace answer i state
  have start : HalfHead first leaf pair 0 digest := ⟨firstPc, state.service, rfl, rfl,
    state.leafNumber, state.pairNumber, select,
    (show first.getReg .x31 = s.getReg .x31 from rfl).trans
      (endpoint.trans (by unfold endAddr; rw [pairLow_val]; rfl)), fun _ => low, high, by
      change 2 * pair.val + 0 < 21; omega⟩
  obtain ⟨k₀, mid, cost₀, trace₀, pc₀, svc₀, src₀, dst₀, ptr₀, half₀, save₀, mem₀⟩ :=
    half_trace answer (i + 1) start
  let m₀ := lowMax pair
  change k₀ ≤ 13 * m₀ + 26 at cost₀
  change Trace image answer (i + 1) first k₀ (k₀ + 129 * m₀) m₀ m₀ mid at trace₀
  have front : Trace image answer i s (k₀ + 23) (152 + (k₀ + 129 * m₀)) (1 + m₀) (1 + m₀) mid :=
    Trace.trans prefixPath trace₀
  by_cases two : pair.val < 10
  · have midPc : mid.pc = 0x1088 := pc₀.trans (if_pos ⟨rfl, two⟩)
    have nextPtr : mid.getReg .x31 = endAddr (pairHigh pair) := by
      rw [ptr₀]
      unfold endAddr
      rw [show (chainNumber pair 0).val = 2 * pair.val from pairLow_val pair, pairHigh_val pair two]
    have next : HalfHead mid leaf pair 1 digest := ⟨midPc, svc₀, src₀, dst₀,
      (save₀ .x19 (by simp)).trans state.leafNumber, (save₀ .x20 (by simp)).trans state.pairNumber,
      half₀, by rw [nextPtr]; unfold endAddr; rw [pairHigh_val pair two]; rfl, fun h => False.elim ((by decide : (1 : Nat) ≠ 0) h),
      Prod.ext ((save₀ .x16 (by simp)).trans (congrArg Prod.fst high))
        ((save₀ .x17 (by simp)).trans (congrArg Prod.snd high)), by
        change 2 * pair.val + 1 < 21; omega⟩
    obtain ⟨k₁, t, cost₁, trace₁, pc₁, svc₁, src₁, dst₁, ptr₁, half₁, save₁, mem₁⟩ :=
      half_trace answer (i + (1 + m₀)) next
    let n := digitMax (pairHigh pair)
    change k₁ ≤ 13 * n + 26 at cost₁
    change Trace image answer (i + (1 + m₀)) mid k₁ (k₁ + 129 * n) n n t at trace₁
    have all := front.trans trace₁
    have hcalls : pairCost pair = 1 + m₀ + n := by
      simp only [pairCost, highMax, if_pos two]; rfl
    refine ⟨k₁ + (k₀ + 23), t, by rw [hcalls]; omega, ?_, pc₁.trans (if_neg (by simp)), svc₁, src₁, dst₁, ?_,
      (save₁ .x19 (by simp)).trans ((save₀ .x19 (by simp)).trans state.leafNumber),
      (save₁ .x20 (by simp)).trans ((save₀ .x20 (by simp)).trans state.pairNumber),
      (save₁ .x26 (by simp)).trans ((save₀ .x26 (by simp)).trans state.seedLo),
      (save₁ .x27 (by simp)).trans ((save₀ .x27 (by simp)).trans state.seedHi),
      (save₁ .x18 (by simp)).trans (save₀ .x18 (by simp)), ?_⟩
    · rw [hcalls]
      change Trace image answer i s (k₁ + (k₀ + 23)) (_ + 129 * (1 + m₀ + n)) (1 + m₀ + n)
        (1 + m₀ + n) t
      convert all using 1
      omega
    · rw [ptr₁]
      congr 1
      rw [chainNumber_val (by change 2 * pair.val + 1 < 21; omega)]
      change 0x2300 + 16 * (2 * pair.val + 1 + 1) = 0x2300 + 16 * min (2 * pair.val + 2) 21
      omega
    · intro a ha
      rw [mem₁ a ha]
      unfold pairMem putNode
      rw [mem₀ a ha]
      unfold putNode
      rw [pairReady_mem s digest a ha]
      simp only [two, true_and]
      rfl
  · have p10 : pair.val = 10 := by omega
    have endPc : mid.pc = 0x1124 := pc₀.trans (if_neg (by omega))
    have hcalls : pairCost pair = 1 + m₀ := by
      simp only [pairCost, highMax, if_neg two]; rfl
    refine ⟨k₀ + 23, mid, by rw [hcalls]; omega, ?_, endPc, svc₀, src₀, dst₀, ?_,
      (save₀ .x19 (by simp)).trans state.leafNumber,
      (save₀ .x20 (by simp)).trans state.pairNumber,
      (save₀ .x26 (by simp)).trans state.seedLo,
      (save₀ .x27 (by simp)).trans state.seedHi,
      save₀ .x18 (by simp), ?_⟩
    · rw [hcalls]
      convert front using 1
      omega
    · rw [ptr₀]
      congr 1
      rw [chainNumber_val (by change 2 * pair.val + 0 < 21; omega)]
      change 0x2300 + 16 * (2 * pair.val + 0 + 1) = 0x2300 + 16 * min (2 * pair.val + 2) 21
      omega
    · intro a ha
      rw [mem₀ a ha]
      unfold pairMem
      simp only [two, false_and, if_false]
      unfold putNode
      rw [pairReady_mem s digest a ha]
      rfl


shrincs_block nextPair := symRunAux {} (Images.keygenCode.drop 73) 0x1124 3 SymState.init

structure PairCursor (s : MachineState) (seed : Node) (leaf : Fin 256) (pair : Nat) : Prop where
  pc : s.pc = if pair < 11 then 0x102c else 0x1130
  service : s.getReg .x5 = 0
  source : s.getReg .x8 = 0x2000
  dest : s.getReg .x9 = 0x2200
  tree : s.getReg .x18 = 0x10000
  leafNumber : s.getReg .x19 = BitVec.ofNat 64 leaf.val
  pairNumber : s.getReg .x20 = BitVec.ofNat 64 pair
  seedLo : s.getReg .x26 = seed.1
  seedHi : s.getReg .x27 = seed.2
  endpoint : s.getReg .x31 = BitVec.ofNat 64 (0x2300 + 16 * min (2 * pair) 21)

private def pairCalls (index : Nat) : Nat :=
  127 * min 9 index + (if 10 ≤ index then 191 else 0) + (if 11 ≤ index then 128 else 0)

private theorem pairCalls_next (pair : Fin 11) :
    pairCalls (pair.val + 1) = pairCalls pair.val + pairCost pair := by
  fin_cases pair <;> decide

private theorem nextPair_steps (s : MachineState) (pc : s.pc = 0x1124) :
    Steps image s 3 3 (nextPair.res.toState s) := by
  have code : CodeAt image 0x1124 (Images.keygenCode.drop 73) :=
    ⟨by decide, by decide, by decide, by exact ⟨[], by simp [image, Images.keygenImage]⟩⟩
  have run := (symRunAux_sound {} image s _ _ _ _ _ nextPair code
    ((Oblig.all_iff s _).mp (show nextPair.res.obligs s from trivial))).1
  rw [← pc, SymState.init_toState] at run
  exact run

private theorem pair_branch (pair : Fin 11) :
    (if BitVec.ult (BitVec.ofNat 64 pair.val + 1) 11 then (0x102c : Word) else 0x1130) =
    if pair.val + 1 < 11 then 0x102c else 0x1130 := by
  fin_cases pair <;> rfl

private def endWord (c : Fin 21) (hi : Bool) : Word :=
  if hi then endAddr c + 8 else endAddr c

private theorem endWord_toNat (c : Fin 21) (hi : Bool) :
    (endWord c hi).toNat = 0x2300 + 16 * c.val + (if hi then 8 else 0) := by
  have hc := c.isLt
  cases hi
  · change (endAddr c).toNat = _
    exact Nat.mod_eq_of_lt (by omega)
  · change (BitVec.ofNat 64 (0x2300 + 16 * c.val) + BitVec.ofNat 64 8).toNat = _
    rw [ofNat64_add]
    exact Nat.mod_eq_of_lt (by omega)

private theorem endWord_ne (c d : Fin 21) (hi other : Bool)
    (diff : c.val ≠ d.val ∨ hi ≠ other) : endWord c hi ≠ endWord d other := by
  intro eq
  have vals := congrArg BitVec.toNat eq
  rw [endWord_toNat, endWord_toNat] at vals
  cases hi <;> cases other <;> simp at diff vals <;> omega

private theorem pair_step (answer : Tape) (i : Nat) (s : MachineState) (seed : Node)
    (leaf : Fin 256) (p : Fin 11) (cursor : PairCursor s seed leaf p.val) :
    let n := pairCost p
    ∃ k t, k ≤ 78 + 13 * (n - 1) ∧ Trace image answer i s k (k + 129 * n) n n t ∧
      PairCursor t seed leaf (p.val + 1) ∧
      (∀ a : Word, 0x2300 ≤ a.toNat →
        t.getMem a =
          if p.val < 10 ∧ a = endWord (pairHigh p) true then (resultHi answer i seed leaf p).2
          else if p.val < 10 ∧ a = endWord (pairHigh p) false then (resultHi answer i seed leaf p).1
          else if a = endWord (pairLow p) true then (resultLo answer i seed leaf p).2
          else if a = endWord (pairLow p) false then (resultLo answer i seed leaf p).1
          else s.getMem a) := by
  let n := pairCost p
  have state : PairHead s seed leaf p :=
    ⟨cursor.pc.trans (if_pos p.isLt), cursor.service, cursor.source, cursor.dest,
      cursor.leafNumber, cursor.pairNumber, cursor.seedLo, cursor.seedHi⟩
  have ptr : s.getReg .x31 = endAddr (pairLow p) := by
    rw [cursor.endpoint]
    unfold endAddr
    rw [pairLow_val]
    congr 2
    have := p.isLt
    omega
  obtain ⟨k, mid, cost, path, pc, svc, src, dst, nextPtr, hleaf, hp, seedLo, seedHi, tree, mem⟩ :=
    pair_body answer i state ptr
  let t := nextPair.res.toState mid
  change k ≤ 75 + 13 * (n - 1) at cost
  change Trace image answer i s k (k + 129 * n) n n mid at path
  have all := path.trans (Trace.ordinary (nextPair_steps mid pc)
    (Trace.empty (image := image) (answer := answer) (i + n) t))
  refine ⟨3 + k, t, by omega, ?_, ?_, ?_⟩
  · change Trace image answer i s (3 + k) (3 + k + 129 * n) n n t
    convert all using 1 <;> omega
  · refine ⟨?_, svc, src, dst, tree.trans cursor.tree, hleaf, ?_, seedLo, seedHi, ?_⟩
    · change (if BitVec.ult (mid.getReg .x20 + 1) 11 then (0x102c : Word) else 0x1130) = _
      rw [hp, pair_branch]
    · change mid.getReg .x20 + 1 = _
      rw [hp]
      exact ofNat64_add _ _
    · change mid.getReg .x31 = _
      rw [nextPtr, show 2 * (p.val + 1) = 2 * p.val + 2 by ring]
  · intro a ha
    change mid.getMem a = _
    rw [mem a ha]
    rfl

private def pairEndpoints (answer : Tape) (i : Nat) (seed : Node)
    (leaf : Fin 256) (p : Fin 11) : Fin 21 → Node :=
  fun c => if c.val % 2 = 0 then resultLo answer (i + pairCalls p.val) seed leaf p
    else resultHi answer (i + pairCalls p.val) seed leaf p

private def endpointsReady (answer : Tape) (i : Nat) (seed : Node) (leaf : Fin 256)
    (p : Nat) (s : MachineState) : Prop :=
  ∀ c : Fin 21, ∀ h : c.val / 2 < p,
    nodeAt s (endAddr c) = pairEndpoints answer i seed leaf ⟨c.val / 2, by have := c.isLt; omega⟩ c

private theorem pairLoop (answer : Tape) (i : Nat) (seed : Node) (leaf : Fin 256)
    (p : Nat) (hp : p ≤ 11) (s : MachineState) (start : PairCursor s seed leaf 0) :
    ∃ k t, k ≤ 78 * p + 13 * pairCalls p ∧
      Trace image answer i s k (k + 129 * pairCalls p) (pairCalls p) (pairCalls p) t ∧
      PairCursor t seed leaf p ∧ endpointsReady answer i seed leaf p t ∧
      (∀ a : Word, 0x10000 ≤ a.toNat → t.getMem a = s.getMem a) := by
  induction p with
  | zero =>
      exact ⟨0, s, by decide, .empty _ _, start, fun _ h => False.elim (Nat.not_lt_zero _ h),
        fun _ _ => rfl⟩
  | succ p ih =>
      let ix : Fin 11 := ⟨p, by omega⟩
      obtain ⟨k, mid, cost, prefixTrace, cursor, ends, mem⟩ := ih (by omega)
      obtain ⟨k', t, cost', suffixTrace, next, updated⟩ :=
        pair_step answer (i + pairCalls p) mid seed leaf ix cursor
      let n := pairCost ix
      have count : pairCalls (p + 1) = pairCalls p + n := pairCalls_next ix
      have all := prefixTrace.trans suffixTrace
      have hiAddr : (pairHigh ix).val = min (2 * p + 1) 20 := rfl
      have loAddr : (pairLow ix).val = min (2 * p + 0) 20 := rfl
      have ixv : ix.val = p := rfl
      have qcost : k' ≤ 78 + 13 * (n - 1) := cost'
      refine ⟨k' + k, t, ?_, ?_, next, ?_, ?_⟩
      · rw [count]
        omega
      · rw [count]
        change Trace image answer i s (k' + k) ((k + 129 * pairCalls p) + (k' + 129 * n))
          (pairCalls p + n) (pairCalls p + n) t at all
        convert all using 1
        omega
      · intro c hc
        have hci := c.isLt
        have safe (b : Bool) : 0x2300 ≤ (endWord c b).toNat := by rw [endWord_toNat]; omega
        have prove (b : Bool) :
            t.getMem (endWord c b) =
              (if b then Prod.snd else Prod.fst)
                (pairEndpoints answer i seed leaf ⟨c.val / 2, by omega⟩ c) := by
          have upd := updated _ (safe b)
          by_cases h : c.val / 2 < p
          · have difH : c.val ≠ (pairHigh ix).val := by omega
            have difL : c.val ≠ (pairLow ix).val := by omega
            have a1 := endWord_ne c (pairHigh ix) b true (Or.inl difH)
            have a2 := endWord_ne c (pairHigh ix) b false (Or.inl difH)
            have a3 := endWord_ne c (pairLow ix) b true (Or.inl difL)
            have a4 := endWord_ne c (pairLow ix) b false (Or.inl difL)
            rw [if_neg (fun hh => a1 hh.2), if_neg (fun hh => a2 hh.2), if_neg a3, if_neg a4] at upd
            have old := ends c h
            cases b
            · exact upd.trans (congrArg Prod.fst old)
            · exact upd.trans (congrArg Prod.snd old)
          · have heq : c.val / 2 = p := by omega
            have hpEq : (⟨c.val / 2, by omega⟩ : Fin 11) = ix := Fin.ext heq
            rw [hpEq]
            by_cases even : c.val % 2 = 0
            · have same : c = pairLow ix := Fin.ext (by omega)
              have n1 : ¬ (ix.val < 10 ∧ endWord c b = endWord (pairHigh ix) true) := fun hh =>
                endWord_ne c (pairHigh ix) b true (Or.inl (by omega)) hh.2
              have n2 : ¬ (ix.val < 10 ∧ endWord c b = endWord (pairHigh ix) false) := fun hh =>
                endWord_ne c (pairHigh ix) b false (Or.inl (by omega)) hh.2
              rw [if_neg n1, if_neg n2] at upd
              simp only [pairEndpoints, even, if_true]
              cases b
              · have ne8 := endWord_ne c (pairLow ix) false true (Or.inr (by decide))
                rw [if_neg ne8, if_pos (congrArg (fun j => endWord j false) same)] at upd
                exact upd
              · exact upd.trans (if_pos (congrArg (fun j => endWord j true) same))
            · have same : c = pairHigh ix := Fin.ext (by omega)
              have small : ix.val < 10 := by omega
              simp only [pairEndpoints, even, if_false]
              cases b
              · have ne8 := endWord_ne c (pairHigh ix) false true (Or.inr (by decide))
                rw [if_neg (fun hh => ne8 hh.2),
                  if_pos ⟨small, congrArg (fun j => endWord j false) same⟩] at upd
                exact upd
              · exact upd.trans (if_pos ⟨small, congrArg (fun j => endWord j true) same⟩)
        exact Prod.ext (prove false) (prove true)
      · intro a ha
        have safe : 0x2300 ≤ a.toNat := by omega
        have neq (c : Fin 21) (b : Bool) : a ≠ endWord c b := by
          intro h
          rw [h, endWord_toNat] at ha
          have hc := c.isLt
          cases b <;> simp at ha <;> omega
        have h := updated a safe
        rw [if_neg (fun hh => neq _ true hh.2), if_neg (fun hh => neq _ false hh.2),
          if_neg (neq _ true), if_neg (neq _ false)] at h
        exact h.trans (mem a ha)


private def expectedEnds (answer : Tape) (i : Nat) (seed : Node) (leaf : Fin 256)
    (chain : Fin 21) : Node :=
  pairEndpoints answer i seed leaf ⟨chain.val / 2, by have := chain.isLt; omega⟩ chain

private def leafOn (answer : Tape) (i : Nat) (seed : Node) (leaf : Fin 256) : Node :=
  loNode (answer (i + 1462) (reqWotsCompress 4 leaf.val 0 (expectedEnds answer i seed leaf)))

structure LeafCursor (s : MachineState) (seed : Node) (leaf : Nat) : Prop where
  pc : s.pc = if leaf < 256 then 0x1020 else 0x11a8
  service : s.getReg .x5 = 0
  source : s.getReg .x8 = 0x2000
  dest : s.getReg .x9 = 0x2200
  tree : s.getReg .x18 = 0x10000
  leafNumber : s.getReg .x19 = BitVec.ofNat 64 leaf
  seedLo : s.getReg .x26 = seed.1
  seedHi : s.getReg .x27 = seed.2

private theorem leafStart_steps (s : MachineState) (seed : Node) (leaf : Fin 256)
    (head : LeafCursor s seed leaf.val) :
    let t := leafStart.res.toState s
    Steps image s 3 3 t ∧ PairCursor t seed leaf 0 ∧ (∀ a, t.getMem a = s.getMem a) :=
  ⟨path_steps leafStart trivial
    (hashBases_entry s 0x1020 (head.pc.trans (if_pos leaf.isLt)) head.source head.dest),
    ⟨rfl, head.service, rfl, rfl, head.tree, head.leafNumber, rfl, head.seedLo, head.seedHi, rfl⟩,
    fun _ => rfl⟩

shrincs_block leafCommit := symRunAux { noAlias := true } (Images.keygenCode.drop 97) 0x1184 9 treeBases

private theorem leafCommit_obligations (s : MachineState) (leaf : Fin 256)
    (idx : s.getReg .x19 = BitVec.ofNat 64 leaf.val) :
    leafCommit.res.obligs s := by
  have bound := leaf.isLt
  simp only [leafCommit.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval,
    E.eval, BinOp.eval, idx]
  simp only [show (4#64).toNat % 64 = 4 by decide, treeAddress16, ofNat64_add]
  simp only [accessValid, rangeValid, Bool.and_eq_true_iff, decide_eq_true_eq, MEMORY_BYTES,
    ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
  repeat' apply And.intro
  all_goals omega

private theorem leafCommit_steps (s : MachineState) (leaf : Fin 256)
    (pc : s.pc = 0x1184) (src : s.getReg .x8 = 0x2000) (dst : s.getReg .x9 = 0x2200)
    (base : s.getReg .x18 = 0x10000) (idx : s.getReg .x19 = BitVec.ofNat 64 leaf.val) :
    Steps image s 9 9 (leafCommit.res.toState s) := by
  have code : CodeAt image 0x1184 (Images.keygenCode.drop 97) :=
    ⟨by decide, by decide, by decide, by exact ⟨[], by simp [image, Images.keygenImage]⟩⟩
  have path := (symRunAux_sound { noAlias := true } image s _ _ _ _ _ leafCommit code
    ((Oblig.all_iff s _).mp (leafCommit_obligations s leaf idx))).1
  rw [show treeBases.toState s 0x1184 = s from pin_entry (hashBases_entry s 0x1184 pc src dst) base] at path
  exact path

private theorem leafCommit_mem (s : MachineState) (leaf : Fin 256)
    (idx : s.getReg .x19 = BitVec.ofNat 64 leaf.val) (addr : Word) :
    (leafCommit.res.toState s).getMem addr =
      putNode s (BitVec.ofNat 64 (0x10000 + 16 * leaf.val)) (nodeAt s 0x2200) addr := by
  simp only [leafCommit.res, Result.toState_getMem, memEval_cons, memEval_nil, Addr.eval,
    E.eval, BinOp.eval, idx, show (4#64).toNat % 64 = 4 by decide, treeAddress16, ofNat64_add]
  have low : leaf.val * 16 + 0x10000 = 0x10000 + 16 * leaf.val := by omega
  have high : leaf.val * 16 + 0x10008 = 0x10000 + 16 * leaf.val + 8 := by omega
  rw [low, high, ← ofNat64_add]
  rfl

private theorem leafCommit_pc (s : MachineState) (leaf : Fin 256)
    (idx : s.getReg .x19 = BitVec.ofNat 64 leaf.val) :
    (leafCommit.res.toState s).pc = if leaf.val + 1 < 256 then 0x1020 else 0x11a8 := by
  have hl := leaf.isLt
  have small : (BitVec.ofNat 64 (leaf.val + 1)).toNat = leaf.val + 1 := Nat.mod_eq_of_lt (by omega)
  change (if BitVec.ult (s.getReg .x19 + 1#64) 256#64 then (0x1020 : Word) else 0x11a8) = _
  rw [idx, ofNat64_add]
  simp [BitVec.ult, small]

private theorem leaf_trace (answer : Tape) (i : Nat) (s : MachineState) (seed : Node)
    (leaf : Fin 256) (head : LeafCursor s seed leaf.val) :
    ∃ k c t, k ≤ 21000 ∧ c ≤ 230000 ∧ Trace image answer i s k c 1468 1463 t ∧
      LeafCursor t seed (leaf.val + 1) ∧
      (∀ a : Word, 0x10000 ≤ a.toNat →
        t.getMem a = putNode s (BitVec.ofNat 64 (0x10000 + 16 * leaf.val))
          (leafOn answer i seed leaf) a) := by
  let first := leafStart.res.toState s
  obtain ⟨initial, cursor, original⟩ := leafStart_steps s seed leaf head
  obtain ⟨k, mid, cost, pairs, hmid, ends, mem⟩ := pairLoop answer i seed leaf 11 (by decide)
    first cursor
  have eqEnds : endpointAt mid = expectedEnds answer i seed leaf := by
    funext j
    have hj := j.isLt
    exact ends j (by omega)
  let call := compress.res.toState mid
  let q := reqWotsCompress 4 leaf.val 0 (expectedEnds answer i seed leaf)
  let post := writeHash call (answer (i + 1462) q)
  have hc := compress_trace answer (i + 1462) mid leaf hmid.pc hmid.service hmid.source hmid.dest
    hmid.leafNumber
  change Trace image answer (i + 1462) mid 185 964 6 1
    (writeHash call (answer (i + 1462) (reqWotsCompress 4 leaf.val 0 (endpointAt mid)))) at hc
  rw [eqEnds] at hc
  have idx : post.getReg .x19 = BitVec.ofNat 64 leaf.val := hmid.leafNumber
  have tail : Steps image post 9 9 (leafCommit.res.toState post) :=
    leafCommit_steps post leaf rfl rfl rfl hmid.tree idx
  let t := leafCommit.res.toState post
  change Trace image answer i first k (k + 129 * 1462) 1462 1462 mid at pairs
  have path := Trace.ordinary initial ((pairs.trans hc).trans
    (Trace.ordinary tail (Trace.empty (image := image) (answer := answer) (i + 1463) t)))
  refine ⟨_, _, t, ?_, ?_, path, ?_, ?_⟩
  · change k ≤ 78 * 11 + 13 * 1462 at cost
    omega
  · change k ≤ 78 * 11 + 13 * 1462 at cost
    omega
  · refine ⟨leafCommit_pc post leaf idx, hmid.service, rfl, rfl, rfl, ?_, hmid.seedLo, hmid.seedHi⟩
    change post.getReg .x19 + 1 = _
    rw [idx]
    exact ofNat64_add _ _
  · intro a ha
    rw [leafCommit_mem post leaf idx]
    have out : nodeAt post 0x2200 = leafOn answer i seed leaf := by
      unfold nodeAt leafOn
      rw [writeHash_words call (answer (i + 1462) q) 0x2200 rfl,
        writeHash_words call (answer (i + 1462) q) 0x2200 rfl]
      rfl
    rw [out]
    unfold putNode
    have ne (b : Word) (hb : b.toNat < 0x10000) : a ≠ b := by
      intro h
      rw [h] at ha
      omega
    have unchanged : post.getMem a = s.getMem a := by
      change (writeHash call (answer (i + 1462) q)).getMem a = _
      rw [writeHash_words call (answer (i + 1462) q) 0x2200 rfl,
        if_neg (ne _ (by decide)), if_neg (ne _ (by decide)),
        if_neg (ne _ (by decide)), if_neg (ne _ (by decide)),
        compressFrame mid a ha, mem a ha, original a]
    rw [unchanged]


private def treeWord (index : Nat) (hi : Bool) : Word :=
  BitVec.ofNat 64 (0x10000 + 16 * index + (if hi then 8 else 0))

private theorem treeWord_toNat (index : Nat) (hi : Bool) (bound : index < 256) :
    (treeWord index hi).toNat = 0x10000 + 16 * index + (if hi then 8 else 0) := by
  apply Nat.mod_eq_of_lt
  cases hi <;> simp only [Bool.false_eq_true, if_true, if_false] <;> omega

private theorem treeWord_high (j : Nat) :
    BitVec.ofNat 64 (0x10000 + 16 * j) + 8 = treeWord j true := ofNat64_add _ _

private theorem treeWord_ne (j k : Nat) (b c : Bool) (hj : j < 256) (hk : k < 256)
    (diff : j ≠ k ∨ b ≠ c) : treeWord j b ≠ treeWord k c := by
  intro eq
  have v := congrArg BitVec.toNat eq
  rw [treeWord_toNat j b hj, treeWord_toNat k c hk] at v
  cases b <;> cases c <;> simp at diff v <;> omega

private theorem treeNode_insert {s t : MachineState} {j : Nat} {n : Node}
    (hj : j < 256)
    (put : ∀ a : Word, 0x10000 ≤ a.toNat →
      t.getMem a = putNode s (BitVec.ofNat 64 (0x10000 + 16 * j)) n a)
    (k : Nat) (hk : k < 256) :
    treeNode t k = if k = j then n else treeNode s k := by
  have go (high : Bool) :
      t.getMem (treeWord k high) =
        if k = j then ((if high then Prod.snd else Prod.fst) n)
        else s.getMem (treeWord k high) := by
    have read := put (treeWord k high) (by rw [treeWord_toNat k high hk]; omega)
    unfold putNode at read
    rw [treeWord_high] at read
    change t.getMem (treeWord k high) =
      (if treeWord k high = treeWord j true then n.2
        else if treeWord k high = treeWord j false then n.1 else s.getMem (treeWord k high)) at read
    by_cases h : k = j
    · subst k
      cases high
      · rw [if_neg (treeWord_ne _ _ _ _ hj hj (Or.inr (by decide))), if_pos rfl] at read
        exact read.trans (if_pos rfl).symm
      · exact (read.trans (if_pos rfl)).trans (if_pos rfl).symm
    · rw [if_neg (treeWord_ne _ _ _ _ hk hj (Or.inl h)),
        if_neg (treeWord_ne _ _ _ _ hk hj (Or.inl h))] at read
      exact read.trans (if_neg h).symm
  have hi := go true
  change t.getMem (treeWord k true) = _ at hi
  rw [← treeWord_high] at hi
  by_cases eq : k = j
  · rw [if_pos eq]
    exact Prod.ext ((go false).trans (if_pos eq)) (hi.trans (if_pos eq))
  · rw [if_neg eq]
    exact Prod.ext ((go false).trans (if_neg eq)) (hi.trans (if_neg eq))

private theorem leaf_loop (answer : Tape) (i : Nat) (seed : Node)
    (p : Nat) (bound : p ≤ 256) (s : MachineState) (start : LeafCursor s seed 0) :
    ∃ k c t, k ≤ 21000 * p ∧ c ≤ 230000 * p ∧
      Trace image answer i s k c (1468 * p) (1463 * p) t ∧ LeafCursor t seed p ∧
      (∀ j : Fin 256, j.val < p → treeNode t j.val = leafOn answer (i + 1463 * j.val) seed j) := by
  induction p with
  | zero =>
      exact ⟨0, 0, s, by decide, by decide, .empty _ _, start, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ p ih =>
      let ix : Fin 256 := ⟨p, by omega⟩
      obtain ⟨k, c, mid, stepBound, cycleBound, path, cursor, table⟩ := ih (by omega)
      obtain ⟨k', c', t, stepBound', cycleBound', path', cursor', update⟩ :=
        leaf_trace answer (i + 1463 * p) mid seed ix cursor
      have all := path.trans path'
      refine ⟨k' + k, c + c', t, by omega, by omega, ?_, cursor', ?_⟩
      · convert all using 1 <;> omega
      · intro j hj
        have read := treeNode_insert ix.isLt update j.val j.isLt
        by_cases eq : j.val = p
        · rw [read, if_pos eq]
          have same : j = ix := Fin.ext eq
          subst j
          rfl
        · rw [read, if_neg eq]
          exact table j (by omega)

private theorem leafOn_const (h : Hash) (i : Nat) (sk : SecretKey) (leaf : Fin 256) :
    leafOn (fun _ => h) i (skSeed sk) leaf = wotsLeafPkF h sk 4 0 leaf.val := by
  unfold leafOn wotsLeafPkF
  apply congrArg (fun ends : Fin 21 → Node => loNode (h (reqWotsCompress 4 leaf.val 0 ends)))
  funext chain
  let pair : Fin 11 := ⟨chain.val / 2, by have := chain.isLt; omega⟩
  have hp : pair.val = chain.val / 2 := rfl
  change pairEndpoints (fun _ => h) i (skSeed sk) leaf pair chain = _
  unfold pairEndpoints wotsSecretF
  by_cases even : chain.val % 2 = 0
  · have same : pairLow pair = chain := Fin.ext (by
      rw [pairLow_val]
      omega)
    rw [if_pos even, if_pos even]
    unfold resultLo
    simp only [chainOn_const]
    unfold lowMax
    rw [same]
  · have small : pair.val < 10 := by have := chain.isLt; omega
    have same : pairHigh pair = chain := Fin.ext (by
      rw [pairHigh_val pair small]
      omega)
    rw [if_neg even, if_neg even]
    unfold resultHi
    simp only [chainOn_const]
    rw [same]


private theorem treeResult_obligations (s : MachineState) (j : Nat)
    (bound : j < 128) (idx : s.getReg .x21 = BitVec.ofNat 64 j) :
    treeResult.res.obligs s := by
  simp only [treeResult.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval,
    E.eval, BinOp.eval, idx]
  simp only [show (4#64).toNat % 64 = 4 by decide, treeAddress16, ofNat64_add]
  simp only [accessValid, rangeValid, Bool.and_eq_true_iff, decide_eq_true_eq, MEMORY_BYTES,
    ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
  repeat' apply And.intro
  all_goals omega

private theorem treeResult_steps (s : MachineState) (j : Nat)
    (pc : s.pc = 0x1210) (src : s.getReg .x8 = 0x2000) (dst : s.getReg .x9 = 0x2200)
    (base : s.getReg .x18 = 0x10000) (bound : j < 128) (idx : s.getReg .x21 = BitVec.ofNat 64 j) :
    Steps image s 8 8 (treeResult.res.toState s) := by
  have code : CodeAt image 0x1210 (Images.keygenCode.drop 132) :=
    ⟨by decide, by decide, by decide, by exact ⟨[], by simp [image, Images.keygenImage]⟩⟩
  have path := (symRunAux_sound { noAlias := true } image s _ _ _ _ _ treeResult code
    ((Oblig.all_iff s _).mp (treeResult_obligations s j bound idx))).1
  rw [show treeBases.toState s 0x1210 = s from pin_entry (hashBases_entry s 0x1210 pc src dst) base] at path
  exact path

private theorem treeResult_mem (s : MachineState) (j : Nat)
    (idx : s.getReg .x21 = BitVec.ofNat 64 j) (addr : Word) :
    (treeResult.res.toState s).getMem addr =
      putNode s (treeWord j false) (nodeAt s 0x2200) addr := by
  simp only [treeResult.res, Result.toState_getMem, memEval_cons, memEval_nil, Addr.eval,
    E.eval, BinOp.eval, idx, show (4#64).toNat % 64 = 4 by decide, treeAddress16, ofNat64_add]
  have low : j * 16 + 0x10000 = 0x10000 + 16 * j := by omega
  have high : j * 16 + 0x10008 = 0x10000 + 16 * j + 8 := by omega
  rw [low, high, ← ofNat64_add]
  rfl

private theorem tree_node_step (answer : Tape) (i : Nat) (s : MachineState) (height j count : Nat)
    (state : TreeHead s height j count) (hh : height < 256) (countBound : count ≤ 128)
    (active : j < count) :
    let q := reqXmssNode 4 height j 0 (treeNode s (2 * j)) (treeNode s (2 * j + 1))
    let out := loNode (answer i q)
    ∃ t, Trace image answer i s 28 157 1 1 t ∧ TreeHead t height (j + 1) count ∧
      (∀ a : Word, 0x10000 ≤ a.toNat →
        t.getMem a = putNode s (treeWord j false) out a) := by
  have hj : j < 128 := by omega
  let q := reqXmssNode 4 height j 0 (treeNode s (2 * j)) (treeNode s (2 * j + 1))
  let call := treeRequest.res.toState s
  let after := writeHash call (answer i q)
  let t := treeResult.res.toState after
  have leading := treeRequest_trace answer i s height j count state hh hj active
  have trailing : Steps image after 8 8 t := treeResult_steps after j rfl rfl rfl rfl hj state.index
  have out : nodeAt after 0x2200 = loNode (answer i q) := by
    unfold nodeAt loNode
    rw [writeHash_words call (answer i q) 0x2200 rfl, writeHash_words call (answer i q) 0x2200 rfl]
    rfl
  have idx : after.getReg .x21 = BitVec.ofNat 64 j := state.index
  have preserveWord (a : Word) (ha : a.toNat < 0x10000)
      (noHash : after.getMem a = s.getMem a) : t.getMem a = s.getMem a := by
    have ne (b : Bool) : a ≠ treeWord j b := by
      intro h
      rw [h, treeWord_toNat j b (by omega)] at ha
      omega
    rw [treeResult_mem after j idx]
    unfold putNode
    rw [show treeWord j false + 8 = treeWord j true from treeWord_high j]
    rw [if_neg (ne true), if_neg (ne false), noHash]
  refine ⟨t, leading.trans (Trace.ordinary trailing (.empty _ _)),
    ⟨?_, state.service, rfl, rfl, rfl, state.level, ?_, state.limit, ?_, ?_, ?_⟩, ?_⟩
  · have jnat : (BitVec.ofNat 64 (j + 1)).toNat = j + 1 := Nat.mod_eq_of_lt (by omega)
    have cnat : (BitVec.ofNat 64 count).toNat = count := Nat.mod_eq_of_lt (by omega)
    change (if BitVec.ult (s.getReg .x21 + 1#64) (s.getReg .x20) then (0x11c0 : Word) else 0x1230) = _
    rw [state.index, state.limit, ofNat64_add]
    simp [BitVec.ult, jnat, cnat]
  · change s.getReg .x21 + 1#64 = _
    rw [state.index, ofNat64_add]
  · exact (preserveWord _ (by decide) rfl).trans state.word1
  · exact (preserveWord _ (by decide) rfl).trans state.word6
  · exact (preserveWord _ (by decide) rfl).trans state.word7
  · intro a ha
    rw [treeResult_mem after j idx, out]
    unfold putNode
    have ne (b : Word) (hb : b.toNat < 0x10000) : a ≠ b := by
      intro h
      rw [h] at ha
      omega
    have frame : after.getMem a = s.getMem a := by
      rw [writeHash_words call (answer i q) 0x2200 rfl,
        if_neg (ne _ (by decide)), if_neg (ne _ (by decide)), if_neg (ne _ (by decide)),
        if_neg (ne _ (by decide))]
      exact result_frame_const_above treeRequest.res s 0x10000 a ha (by decide)
    rw [frame]


private def foldValue (answer : Tape) (i height : Nat) (s : MachineState) (j : Nat) : Node :=
  loNode (answer (i + j) (reqXmssNode 4 height j 0 (treeNode s (2 * j)) (treeNode s (2 * j + 1))))

private theorem tree_node_loop (answer : Tape) (i height count p : Nat) (s : MachineState)
    (start : TreeHead s height 0 count) (hh : height < 256) (hb : count ≤ 128) (hp : p ≤ count) :
    ∃ t, Trace image answer i s (28 * p) (157 * p) p p t ∧ TreeHead t height p count ∧
      (∀ j < 2 * count, treeNode t j =
        if j < p then foldValue answer i height s j else treeNode s j) := by
  induction p with
  | zero =>
      exact ⟨s, .empty _ _, start, fun j _ => (if_neg (Nat.not_lt_zero j)).symm⟩
  | succ p ih =>
      obtain ⟨mid, straight, cursor, table⟩ := ih (by omega)
      obtain ⟨t, next, state, mem⟩ :=
        tree_node_step answer (i + p) mid height p count cursor hh hb (by omega)
      have all := straight.trans next
      have l : treeNode mid (2 * p) = treeNode s (2 * p) :=
        (table _ (by omega)).trans (if_neg (by omega))
      have r : treeNode mid (2 * p + 1) = treeNode s (2 * p + 1) :=
        (table _ (by omega)).trans (if_neg (by omega))
      rw [l, r] at mem
      refine ⟨t, ?_, state, ?_⟩
      · convert all using 1 <;> omega
      · intro j hj
        have upd := treeNode_insert (by omega : p < 256) mem j (by omega)
        rw [upd]
        by_cases different : j = p
        · subst j
          rw [if_pos rfl, if_pos (by omega)]
          rfl
        · rw [if_neg different, table j hj]
          have eq : (j < p) ↔ (j < p + 1) := by omega
          simp only [eq]

shrincs_block beginTree := pathRun {} image 0x11b0 3 0x11a8 treeBases
shrincs_block beginLevel := pathRun {} image 0x11c0 5 0x11b0 treeBases
shrincs_block advanceLevel := symRunAux {} (Images.keygenCode.drop 140) 0x1230 4 treeBases
shrincs_block returnRoot := pathRun {} image 0 7 0x1240 treeBases

private def nodeCount (remaining : Nat) : Nat := 2 ^ remaining / 2

structure LevelCursor (s : MachineState) (remaining : Nat) : Prop where
  pc : s.pc = if 0 < remaining then 0x11b0 else 0x1240
  service : s.getReg .x5 = 0
  source : s.getReg .x8 = 0x2000
  dest : s.getReg .x9 = 0x2200
  base : s.getReg .x18 = 0x10000
  level : s.getReg .x19 = BitVec.ofNat 64 (9 - remaining)
  count : s.getReg .x20 = BitVec.ofNat 64 (nodeCount remaining)

private theorem beginTree_steps (s : MachineState) (seed : Node) (head : LeafCursor s seed 256) :
    let t := beginTree.res.toState s
    Steps image s 2 2 t ∧ LevelCursor t 8 ∧ ∀ j, treeNode t j = treeNode s j :=
  ⟨path_steps beginTree trivial (pin_entry
      (hashBases_entry s 0x11a8 head.pc head.source head.dest) head.tree),
    ⟨rfl, head.service, rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩

private theorem beginLevel_steps (s : MachineState) (n : Nat) (cursor : LevelCursor s (n + 1)) :
    let t := beginLevel.res.toState s
    Steps image s 4 4 t ∧ TreeHead t (9 - (n + 1)) 0 (nodeCount (n + 1)) ∧
      ∀ j < 256, treeNode t j = treeNode s j := by
  let t := beginLevel.res.toState s
  have count : 0 < nodeCount (n + 1) := by unfold nodeCount; rw [pow_succ]; have := pow_pos (by decide : 0 < (2 : Nat)) n; omega
  have entry := pin_entry (hashBases_entry s 0x11b0 cursor.pc cursor.source cursor.dest) cursor.base
  refine ⟨path_steps beginLevel trivial entry,
    ⟨(if_pos count).symm, cursor.service, rfl, rfl, rfl, cursor.level, rfl, cursor.count,
      rfl, rfl, rfl⟩, ?_⟩
  intro j hj
  apply Prod.ext
  · exact result_frame_const_above beginLevel.res s 0x10000 (treeWord j false)
      (by rw [treeWord_toNat j false hj]; omega) (by decide)
  · have step := result_frame_const_above beginLevel.res s 0x10000 (treeWord j true)
      (by rw [treeWord_toNat j true hj]; omega) (by decide)
    exact (congrArg (fun a => t.getMem a) (treeWord_high j)).trans
      (step.trans (congrArg s.getMem (treeWord_high j).symm))

private theorem advanceLevel_steps (s : MachineState) (n : Nat) (hn : n < 8)
    (state : TreeHead s (9 - (n + 1)) (nodeCount (n + 1)) (nodeCount (n + 1))) :
    let t := advanceLevel.res.toState s
    Steps image s 4 4 t ∧ LevelCursor t n ∧ ∀ j, treeNode t j = treeNode s j := by
  let t := advanceLevel.res.toState s
  have code : CodeAt image 0x1230 (Images.keygenCode.drop 140) :=
    ⟨by decide, by decide, by decide, by exact ⟨[], by simp [image, Images.keygenImage]⟩⟩
  have path := (symRunAux_sound {} image s _ _ _ _ _ advanceLevel code
    ((Oblig.all_iff s _).mp (show advanceLevel.res.obligs s from trivial))).1
  have pc := state.pc.trans (if_neg (Nat.lt_irrefl _))
  rw [show treeBases.toState s 0x1230 = s from
    pin_entry (hashBases_entry s 0x1230 pc state.source state.dest) state.base] at path
  have heightReg : s.getReg .x19 + 1#64 = BitVec.ofNat 64 (9 - n) := by
    rw [state.level, ofNat64_add, show 9 - (n + 1) + 1 = 9 - n by omega]
  have countEq : nodeCount (n + 1) = 2 ^ n := by unfold nodeCount; rw [pow_succ]; omega
  refine ⟨path, ⟨?_, state.service, rfl, rfl, rfl, heightReg, ?_⟩, fun _ => rfl⟩
  · change (if BitVec.ult (s.getReg .x19 + 1#64) 9#64 then (0x11b0 : Word) else 0x1240) = _
    rw [heightReg]
    have hn' : (BitVec.ofNat 64 (9 - n)).toNat = 9 - n := Nat.mod_eq_of_lt (by omega)
    simp only [BitVec.ult, hn', show (9#64).toNat = 9 by decide, decide_eq_true_eq]
    have eq : 9 - n < 9 ↔ 0 < n := by omega
    simp only [eq]
  · have small : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    change s.getReg .x20 >>> (1 : Nat) = _
    rw [state.limit, countEq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
      Nat.shiftRight_eq_div_pow, nodeCount]
    rw [Nat.mod_eq_of_lt (by have := Nat.div_le_self (2 ^ n) 2; omega)]

private def refTree (h : Hash) (sk : SecretKey) : Nat → Nat → Node :=
  merkleNodeF (xmssCombineF h 4 0) (wotsLeafPkF h sk 4 0)

private theorem tree_levels (answer : Tape) (i n : Nat) (hn : n ≤ 8) (s : MachineState)
    (sk : SecretKey) (cursor : LevelCursor s n)
    (table : ∀ h : Hash, answer = (fun _ => h) →
      ∀ j < 2 ^ n, treeNode s j = refTree h sk (8 - n) j) :
    ∃ t, Trace image answer i s (28 * (2 ^ n - 1) + 8 * n)
      (157 * (2 ^ n - 1) + 8 * n) (2 ^ n - 1) (2 ^ n - 1) t ∧ LevelCursor t 0 ∧
      (∀ h : Hash, answer = (fun _ => h) → treeNode t 0 = refTree h sk 8 0) := by
  induction n generalizing i s with
  | zero => exact ⟨s, .empty _ _, cursor, fun h ha => table h ha 0 (by decide)⟩
  | succ n ih =>
      have hn' : n < 8 := by omega
      let m := nodeCount (n + 1)
      have meq : m = 2 ^ n := by change 2 ^ (n + 1) / 2 = _; rw [pow_succ]; omega
      have hb : m ≤ 128 := by rw [meq]; exact Nat.pow_le_pow_right (by decide) (by omega : n ≤ 7)
      have powEq : 2 ^ (n + 1) = 2 * m := by rw [pow_succ, meq, Nat.mul_comm]
      obtain ⟨prep, begin, mem⟩ := beginLevel_steps s n cursor
      let first := beginLevel.res.toState s
      obtain ⟨mid, nodes, used, folded⟩ :=
        tree_node_loop answer i (9 - (n + 1)) m m first begin (by omega) hb (Nat.le_refl _)
      obtain ⟨advance, next, unchanged⟩ := advanceLevel_steps mid n hn' used
      let last := advanceLevel.res.toState mid
      have nextTable (h : Hash) (ha : answer = fun _ => h) (j : Nat) (hj : j < 2 ^ n) :
          treeNode last j = refTree h sk (8 - n) j := by
        have hj' : j < m := by omega
        have l : 2 * j < 2 ^ (n + 1) := by omega
        have r : 2 * j + 1 < 2 ^ (n + 1) := by omega
        rw [unchanged, folded j (by omega), if_pos hj']
        unfold foldValue
        rw [ha, mem _ (by omega), mem _ (by omega), table h ha (2 * j) l, table h ha (2 * j + 1) r]
        rw [show 8 - n = (8 - (n + 1)) + 1 by omega, show 9 - (n + 1) = (8 - (n + 1)) + 1 by omega]
        rfl
      obtain ⟨t, rest, done, root⟩ := ih (i + m) (by omega) last next nextTable
      have path := Trace.ordinary prep (nodes.trans (Trace.ordinary advance rest))
      have positive : 0 < 2 ^ n := pow_pos (by decide) _
      refine ⟨t, ?_, done, root⟩
      convert path using 1 <;> omega


private theorem returnRoot_output (s : MachineState) :
    let t := returnRoot.res.toState s
    readOutput Images.submission.sizes Images.submission.layout .keygen t =
      packNode (treeNode s 0) := by
  let t := returnRoot.res.toState s
  change readBuffer t 32 16 = _
  rw [readBuffer_packWords t 32 2 (by decide) (by decide)]
  unfold packWords packNode
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.add_zero]
  have low : t.getMem 32 = s.getMem 0x10000 := rfl
  have high : t.getMem 40 = s.getMem 0x10008 := rfl
  change BitVec.ofNat 128 ((t.getMem 32).toNat * 2 ^ 0 + (t.getMem 40).toNat * 2 ^ 64) = _
  rw [low, high, pow_zero, Nat.mul_one]
  rfl

private theorem keygen_trace (answer : Tape) (sk : SecretKey) :
    ∃ k c t, k < 6000000 ∧ c < 70000000 ∧
      Trace image answer 0 (loaded sk) k c 376063 374783 t ∧
      fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = 0 ∧
      (∀ h : Hash, answer = (fun _ => h) →
        readOutput Images.submission.sizes Images.submission.layout .keygen t = v1KeygenF h sk) := by
  let s := setup.res.toState (loaded sk)
  obtain ⟨entry, pc, service, src, dst, tree, idx, seed⟩ := loaded_setup sk
  have head : LeafCursor s (skSeed sk) 0 :=
    ⟨pc, service, src, dst, tree, idx, congrArg Prod.fst seed, congrArg Prod.snd seed⟩
  obtain ⟨k, c, leaves, hsteps, hcycles, path, done, table⟩ :=
    leaf_loop answer 0 (skSeed sk) 256 (by decide) s head
  obtain ⟨prep, cursor, original⟩ := beginTree_steps leaves (skSeed sk) done
  let first := beginTree.res.toState leaves
  have initTable (h : Hash) (ha : answer = fun _ => h) (j : Nat) (hj : j < 2 ^ 8) :
      treeNode first j = refTree h sk (8 - 8) j := by
    rw [original, table ⟨j, hj⟩ hj, ha]
    exact leafOn_const h _ sk ⟨j, hj⟩
  obtain ⟨rootState, merkle, finished, rootValue⟩ :=
    tree_levels answer 374528 8 (by decide) first sk cursor initTable
  have returnSteps : Steps image rootState 6 6 (returnRoot.res.toState rootState) :=
    path_steps returnRoot trivial (pin_entry
      (hashBases_entry rootState 0x1240 finished.pc finished.source finished.dest) finished.base)
  let t := returnRoot.res.toState rootState
  have total := Trace.ordinary entry
    ((path.trans (Trace.ordinary prep merkle)).trans
      (Trace.ordinary returnSteps (Trace.empty (image := image) (answer := answer) 374783 t)))
  refine ⟨_, _, t, ?_, ?_, total, path_ecall returnRoot trivial rfl, rfl, rfl, ?_⟩
  · omega
  · omega
  · intro h ha
    rw [returnRoot_output, rootValue h ha]
    rfl

private theorem keygen_summary (h : Hash) (sk : SecretKey) :
    let p := Images.submission.run .keygen sk
    (evalWithAnswerFn h p).output = some (v1KeygenF h sk) ∧
    (evalWithAnswerFn h p).compressions = 376063 ∧
    hashCalls h p = 374783 ∧ (evalWithAnswerFn h p).cycles < CYCLE_LIMIT := by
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
    (evalWithAnswerFn h (Images.submission.run .keygen sk)).output = some (Spec.v1KeygenF h sk) :=
  (keygen_summary h sk).1

theorem keygen_compressions (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (Images.submission.run .keygen sk)).compressions ≤ 376063 :=
  (keygen_summary h sk).2.1.le

theorem keygen_calls (h : Hash) (sk : SecretKey) :
    374783 ≤ Spec.hashCalls h (Images.submission.run .keygen sk) :=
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
  obtain ⟨k, c, t, hk, _, path, ecall, service, _, _⟩ := keygen_trace answer sk
  let fuel := CYCLE_LIMIT - k - 1
  have steps : fuel + 1 + k = CYCLE_LIMIT := by unfold fuel CYCLE_LIMIT; omega
  rw [← steps]
  apply path.boundedOn
  rw [execute_halt fuel ecall service]
  rfl

end ShrincsGolfCandidate.V1.KeygenRefinement
