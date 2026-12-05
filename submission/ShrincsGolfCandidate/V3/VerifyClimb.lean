import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.VerifyClimb

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests Digits Spec

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

theorem shr_one (n : Nat) (small : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> (1 : Nat) = BitVec.ofNat 64 (n / 2) := by
  have half : n / 2 < 2 ^ 64 := (Nat.div_le_self _ _).trans_lt small
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt half, Nat.shiftRight_eq_div_pow]

theorem mask_one (n : Nat) (small : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 1#64 = BitVec.ofNat 64 (n % 2) := by
  have one : n % 2 < 2 ^ 64 := (Nat.mod_lt _ (by decide : 0 < 2)).trans (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt one]
  change n &&& (2 ^ 1 - 1) = n % 2
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem alt_step_top (ans : BitVec 256) (st : Nat) (hst : st < 2 ^ 64) :
    (ans.extractLsb' 128 64 &&& BitVec.ofNat 64 st) &&& 1#64 =
      topBit64 (Requests.stepNode st ans).2.2 := by
  rw [BitVec.and_assoc, mask_one st hst]
  unfold Requests.stepNode
  by_cases hodd : st % 2 = 1
  · rw [if_pos hodd, hodd]
    exact digest_top_word ans
  · have hev : st % 2 = 0 := by omega
    rw [if_neg hodd, hev]
    change ans.extractLsb' 128 64 &&& 0 = 0
    simp

shrincs_block wotsBranch := symRunAux {} (Images.verifyCode.drop 812) 0x1cb0 1 SymState.init
shrincs_block wotsRequest := pathRun {} image 0 24 0x1cb4 hashBases
shrincs_block wotsAnswer := pathRun {} image 0x1cb0 10 0x1d14 (pin SymState.init .x3 0x2200)

structure WotsHead (s : MachineState) (layer : Fin 4) (leaf chain step : Nat)
    (tree : Word) (node : Node129) : Prop where
  pc : s.pc = 0x1cb0
  source : s.getReg .x31 = 0x2000
  dest : s.getReg .x3 = 0x2200
  layerReg : s.getReg .x8 = BitVec.ofNat 64 layer.val
  leafReg : s.getReg .x26 = BitVec.ofNat 64 leaf
  chainReg : s.getReg .x21 = BitVec.ofNat 64 chain
  stepReg : s.getReg .x25 = BitVec.ofNat 64 step
  limitReg : s.getReg .x22 = BitVec.ofNat 64 (htW layer - 1)
  treeReg : s.getReg .x9 = tree
  low : s.getReg .x23 = node.1
  high : s.getReg .x24 = node.2.1
  top : s.getMem 0x24d8 = topBit64 node.2.2

private def wotsFrameRegs : List Reg := [.x13, .x18, .x19, .x20, .x27]

structure WotsFrame (s t : MachineState) : Prop where
  regs : ∀ r ∈ wotsFrameRegs, t.getReg r = s.getReg r
  mem : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) →
    (a.toNat < 0x2200 ∨ 0x2220 ≤ a.toNat) → a ≠ 0x24d8 → t.getMem a = s.getMem a

private theorem wotsFrame_trans {s t u : MachineState} (first : WotsFrame s t)
    (last : WotsFrame t u) : WotsFrame s u :=
  ⟨fun r hr => (last.regs r hr).trans (first.regs r hr),
    fun a ha hb ht => (last.mem a ha hb ht).trans (first.mem a ha hb ht)⟩

private theorem width_small (layer : Fin 4) : htW layer ≤ 67 := by fin_cases layer <;> decide

private theorem wots_header (layer leaf chain step : Nat)
    (hl : layer < 4) (hf : leaf < 1024) (hc : chain < 22) (hs : step < 67) :
    (24 : Word) ||| (BitVec.ofNat 64 layer <<< 8) ||| (BitVec.ofNat 64 leaf <<< 12) |||
        (BitVec.ofNat 64 chain <<< 24) ||| (BitVec.ofNat 64 step <<< 32) =
      w0WotsStep layer leaf chain step := by
  change (((BitVec.ofNat 64 24 ||| _) ||| _) ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega),
    word_or_shift _ _ _ (by omega) (by omega), word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0WotsStep
  rw [Nat.mod_eq_of_lt (by omega : layer < 16), Nat.mod_eq_of_lt (by omega : leaf < 4096),
    Nat.mod_eq_of_lt (by omega : chain < 256), Nat.mod_eq_of_lt (by omega : step < 256)]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow]

private theorem wotsBranch_path (s : MachineState) (pc : s.pc = 0x1cb0) :
    Steps image s 1 1 (wotsBranch.res.toState s) :=
  block_steps wotsBranch (codeAt_drop image 0x1cb0 812 rfl (by decide)) trivial (init_entry s pc)

private theorem wotsBranch_pc {s : MachineState} {layer : Fin 4} {leaf chain step : Nat}
    {tree : Word} {node : Node129} (head : WotsHead s layer leaf chain step tree node)
    (small : step ≤ htW layer - 1) :
    (wotsBranch.res.toState s).pc = if step < htW layer - 1 then 0x1cb4 else 0x1d38 := by
  have hw := width_small layer
  change (if !BitVec.ult (s.getReg .x25) (s.getReg .x22) then (0x1d38 : Word) else 0x1cb4) = _
  rw [head.stepReg, head.limitReg, wordUlt (by omega) (by omega)]
  split <;> simp_all

private theorem wots_packet {s : MachineState} {layer : Fin 4} {leaf chain step : Nat}
    {tree : Word} {node : Node129} (state : WotsHead s layer leaf chain step tree node)
    (hl : leaf < 1024) (hc : chain < 22) (hs : step < 67) :
    hashInput (wotsRequest.res.toState (wotsBranch.res.toState s)) =
      reqWotsStep layer.val leaf chain step tree node := by
  let t := wotsRequest.res.toState (wotsBranch.res.toState s)
  rw [hashInput_block1 t rfl rfl]
  change qBlock1 ((24 : Word) ||| (s.getReg .x8 <<< 8) ||| (s.getReg .x26 <<< 12) |||
    (s.getReg .x21 <<< 24) ||| (s.getReg .x25 <<< 32)) (s.getReg .x9)
    (s.getReg .x23) (s.getReg .x24) 0 0 (s.getMem 0x24d8) 0 = _
  rw [state.layerReg, state.leafReg, state.chainReg, state.stepReg, state.treeReg,
    state.low, state.high, state.top, wots_header _ _ _ _ layer.isLt hl hc hs]
  rfl

theorem wots_step (answer : Tape) (i : Nat) {s : MachineState} {layer : Fin 4}
    {leaf chain step : Nat} {tree : Word} {node : Node129}
    (state : WotsHead s layer leaf chain step tree node)
    (hl : leaf < 1024) (hc : chain < 22) (hs : step < htW layer - 1) :
    ∃ t, Trace image answer i s 34 163 1 1 t ∧
      WotsHead t layer leaf chain (step + 1) tree
        (Requests.stepNode (step + 1) (answer i (reqWotsStep layer.val leaf chain step tree node))) ∧
      WotsFrame s t := by
  let b := wotsBranch.res.toState s
  let q := reqWotsStep layer.val leaf chain step tree node
  let call := wotsRequest.res.toState b
  let after := writeHash call (answer i q)
  let t := wotsAnswer.res.toState after
  have hwidth := width_small layer
  have go : b.pc = 0x1cb4 := (wotsBranch_pc state (by omega)).trans (if_pos hs)
  have request : Steps image b 23 23 call :=
    path_steps wotsRequest trivial (hashBases_entry b _ go state.source state.dest)
  have hashCall : Trace image answer i call 1 130 1 1 after :=
    Trace.oneHash (path_ecall wotsRequest trivial rfl) rfl (hashArguments_fixed call rfl rfl rfl)
      (wots_packet state hl hc (by omega)) (by change 0 < 6; decide)
  have finish : Steps image after 9 9 t := path_steps wotsAnswer trivial (pin_entry (init_entry after rfl) rfl)
  have digest (a : Word) := writeHash_words call (answer i q) 0x2200 rfl a
  have hstep : s.getReg .x25 + BitVec.ofNat 64 1 = BitVec.ofNat 64 (step + 1) := by
    rw [state.stepReg, ofNat64_add]
  refine ⟨t, Trace.ordinary ((wotsBranch_path s state.pc).trans request)
    (hashCall.trans (.ofSteps finish)), ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, state.layerReg, state.leafReg, state.chainReg, hstep, state.limitReg,
      state.treeReg, ?_, ?_, ?_⟩
    · change after.getMem 0x2200 = _
      rw [digest]
      unfold Requests.stepNode; by_cases ho : (step + 1) % 2 = 1 <;> simp only [ho, ↓reduceIte] <;> rfl
    · change after.getMem 0x2208 = _
      rw [digest]
      unfold Requests.stepNode; by_cases ho : (step + 1) % 2 = 1 <;> simp only [ho, ↓reduceIte] <;> rfl
    · change (after.getMem 0x2210 &&& (s.getReg .x25 + BitVec.ofNat 64 1)) &&& 1#64 = _
      rw [digest, hstep]
      exact alt_step_top (answer i q) (step + 1) (by omega)
  · constructor
    · intro r hr
      simp only [wotsFrameRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h <;> subst r <;> rfl
    · intro a ha hb ht
      change (if a = 0x24d8 then _ else after.getMem a) = s.getMem a
      rw [if_neg ht]
      rw [writeHash_frame_outside call (answer i q) a 0x2200 rfl (by decide) (by
        change a.toNat < 0x2200 ∨ 0x2200 + 24 < a.toNat
        omega)]
      exact result_frame_outside_constants wotsRequest.res b 0x2000 0x2040 a ha (by decide)

/-- WOTS chain semantics with an indexed answer tape. -/
def wotsChainOn (answer : Tape) (layer : Fin 4) (leaf chain : Nat) (tree : Word) :
    (count index step : Nat) → Node129 → Node129
  | 0, _, _, node => node
  | n + 1, i, step, node =>
    wotsChainOn answer layer leaf chain tree n (i + 1) (step + 1)
      (Requests.stepNode (step + 1) (answer i (reqWotsStep layer.val leaf chain step tree node)))

theorem wotsChainOn_const (h : Hash) (layer : Fin 4) (leaf chain : Nat) (tree : Word)
    (n i step : Nat) (node : Node129) :
    wotsChainOn (fun _ => h) layer leaf chain tree n i step node =
      wotsChainF h layer leaf chain tree node step n := by
  induction n generalizing i step node with
  | zero => rfl
  | succ n ih => rw [wotsChainOn, wotsChainF, ih]

theorem wots_loop (answer : Tape) (layer : Fin 4) (leaf chain : Nat) (tree : Word)
    (hl : leaf < 1024) (hc : chain < 22) (n i step : Nat) (limit : step + n = htW layer - 1)
    (s : MachineState) (node : Node129) (head : WotsHead s layer leaf chain step tree node) :
    ∃ t, Trace image answer i s (34 * n + 1) (163 * n + 1) n n t ∧
      t.pc = 0x1d38 ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      t.getReg .x8 = BitVec.ofNat 64 layer.val ∧ t.getReg .x26 = BitVec.ofNat 64 leaf ∧
      t.getReg .x21 = BitVec.ofNat 64 chain ∧ t.getReg .x22 = BitVec.ofNat 64 (htW layer - 1) ∧
      t.getReg .x9 = tree ∧
      (t.getReg .x23, t.getReg .x24) = node129To128 (wotsChainOn answer layer leaf chain tree n i step node) ∧
      t.getMem 0x24d8 = topBit64 (wotsChainOn answer layer leaf chain tree n i step node).2.2 ∧
      WotsFrame s t := by
  induction n generalizing i step s node with
  | zero =>
    have done : htW layer - 1 = step := by omega
    refine ⟨_, .ofSteps (wotsBranch_path s head.pc), ?_, head.source, head.dest,
      head.layerReg, head.leafReg, head.chainReg, head.limitReg, head.treeReg,
      Prod.ext head.low head.high, head.top, ⟨?_, fun _ _ _ _ => rfl⟩⟩
    · rw [wotsBranch_pc head (by omega), done, if_neg (Nat.lt_irrefl step)]
    · intro r hr
      simp only [wotsFrameRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h <;> subst r <;> rfl
  | succ n ih =>
    obtain ⟨mid, stepTrace, next, frame⟩ := wots_step answer i head hl hc (by omega)
    obtain ⟨t, rest, pc, src, dst, layerReg, leafReg, chainReg, limitReg, treeReg, nd, top, mem⟩ :=
      ih (i + 1) (step + 1) (by omega) mid _ next
    exact ⟨t, (stepTrace.trans rest).costs (by omega) (by omega) (by omega) (by omega),
      pc, src, dst, layerReg, leafReg, chainReg, limitReg, treeReg, nd, top, wotsFrame_trans frame mem⟩

/-- The guard chain and the two edge chains use the same loop shape with
different registers and request headers. -/
inductive BgsChain where
  | guard | path | sibling
  deriving DecidableEq

namespace BgsChain

def start : BgsChain → Word
  | .guard => 0x15a4
  | .path => 0x16cc
  | .sibling => 0x17c4

def body : BgsChain → Word
  | .guard => 0x15a8
  | .path => 0x16d0
  | .sibling => 0x17c8

def done : BgsChain → Word
  | .guard => 0x162c
  | .path => 0x175c
  | .sibling => 0x1854

def indexReg : BgsChain → Reg
  | .guard => .x22
  | _ => .x26

def stepReg : BgsChain → Reg
  | .guard => .x26
  | _ => .x27

def limitReg : BgsChain → Reg
  | .guard => .x27
  | _ => .x25

def loReg : BgsChain → Reg
  | .guard => .x24
  | _ => .x18

def hiReg : BgsChain → Reg
  | .guard => .x25
  | _ => .x19

def topAddr : BgsChain → Word
  | .path => 0x24d0
  | _ => 0x24d8

def request (m : BgsChain) (ri ow depth index step : Nat) (tree : Word) (node : Node129) : Query :=
  match m with
  | .guard => reqBgsGuard ri ow index step tree node
  | _ => reqBgsEdge ri ow depth index step tree node

def requestSteps : BgsChain → Nat
  | .guard => 23
  | _ => 25

def steps (m : BgsChain) : Nat := m.requestSteps + 11

shrincs_block guardBranch := symRunAux {} (Images.verifyCode.drop 361) 0x15a4 1 SymState.init
shrincs_block pathBranch := symRunAux {} (Images.verifyCode.drop 435) 0x16cc 1 SymState.init
shrincs_block siblingBranch := symRunAux {} (Images.verifyCode.drop 497) 0x17c4 1 SymState.init
shrincs_block guardRequest := pathRun {} image 0 24 0x15a8 hashBases
shrincs_block pathRequest := pathRun {} image 0 26 0x16d0 hashBases
shrincs_block siblingRequest := pathRun {} image 0 26 0x17c8 hashBases
shrincs_block guardAnswer := pathRun {} image 0x15a4 10 0x1608 (pin SymState.init .x3 0x2200)
shrincs_block pathAnswer := pathRun {} image 0x16cc 10 0x1738 (pin SymState.init .x3 0x2200)
shrincs_block siblingAnswer := pathRun {} image 0x17c4 10 0x1830 (pin SymState.init .x3 0x2200)

private def branchResult : BgsChain → Result
  | .guard => guardBranch.res
  | .path => pathBranch.res
  | .sibling => siblingBranch.res

private def requestResult : BgsChain → Result
  | .guard => guardRequest.res
  | .path => pathRequest.res
  | .sibling => siblingRequest.res

private def answerResult : BgsChain → Result
  | .guard => guardAnswer.res
  | .path => pathAnswer.res
  | .sibling => siblingAnswer.res

structure Head (m : BgsChain) (s : MachineState) (ri ow depth index step limit : Nat)
    (tree : Word) (node : Node129) : Prop where
  pc : s.pc = m.start
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200
  treeReg : s.getReg .x8 = tree
  riReg : s.getReg .x20 = BitVec.ofNat 64 ri
  owReg : s.getReg .x21 = BitVec.ofNat 64 ow
  depthReg : m ≠ .guard → s.getReg .x24 = BitVec.ofNat 64 depth
  indexValue : s.getReg m.indexReg = BitVec.ofNat 64 index
  stepValue : s.getReg m.stepReg = BitVec.ofNat 64 step
  limitValue : s.getReg m.limitReg = BitVec.ofNat 64 limit
  loValue : s.getReg m.loReg = node.1
  hiValue : s.getReg m.hiReg = node.2.1
  topValue : s.getMem m.topAddr = topBit64 node.2.2

structure Frame (s t : MachineState) : Prop where
  uIdx : t.getReg .x9 = s.getReg .x9
  leaf : t.getReg .x22 = s.getReg .x22
  sigPtr : t.getReg .x23 = s.getReg .x23
  mem : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) →
    (a.toNat < 0x2200 ∨ 0x2220 ≤ a.toNat) → a ≠ 0x24d0 → a ≠ 0x24d8 → t.getMem a = s.getMem a

theorem Frame.trans {s t u : MachineState} (first : Frame s t) (last : Frame t u) :
    Frame s u :=
  ⟨last.uIdx.trans first.uIdx, last.leaf.trans first.leaf, last.sigPtr.trans first.sigPtr,
    fun a ha hb h₀ h₁ => (last.mem a ha hb h₀ h₁).trans (first.mem a ha hb h₀ h₁)⟩

private theorem branch_path (m : BgsChain) (s : MachineState) (pc : s.pc = m.start) :
    Steps image s 1 1 (m.branchResult.toState s) := by
  cases m
  · exact block_steps guardBranch (codeAt_drop image 0x15a4 361 rfl (by decide)) trivial (init_entry s pc)
  · exact block_steps pathBranch (codeAt_drop image 0x16cc 435 rfl (by decide)) trivial (init_entry s pc)
  · exact block_steps siblingBranch (codeAt_drop image 0x17c4 497 rfl (by decide)) trivial (init_entry s pc)

private theorem next_pc (m : BgsChain) {s : MachineState} {ri ow depth index step limit : Nat}
    {tree : Word} {node : Node129} (head : m.Head s ri ow depth index step limit tree node)
    (hs : step ≤ limit) (hl : limit < 16) :
    (m.branchResult.toState s).pc = if step < limit then m.body else m.done := by
  have eq : (m.branchResult.toState s).pc =
      if !BitVec.ult (s.getReg m.stepReg) (s.getReg m.limitReg) then m.done else m.body := by
    cases m <;> rfl
  rw [eq, head.stepValue, head.limitValue, wordUlt (by omega) (by omega)]
  by_cases h : step < limit <;> simp [h]

private theorem guard_header (ri ow index step : Nat)
    (hr : ri < 8) (ho : ow < 64) (hi : index < 64) (hs : step < 16) :
    (4 : Word) ||| (BitVec.ofNat 64 ri <<< 8) ||| (BitVec.ofNat 64 ow <<< 12) |||
      (BitVec.ofNat 64 index <<< 18) ||| (BitVec.ofNat 64 step <<< 24) = w0BgsGuard ri ow index step := by
  change (((BitVec.ofNat 64 4 ||| _) ||| _) ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega),
    word_or_shift _ _ _ (by omega) (by omega), word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0BgsGuard
  rw [Nat.mod_eq_of_lt (by omega : ri < 16), Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hs]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow]

private theorem edge_header (ri ow depth index step : Nat)
    (hr : ri < 8) (ho : ow < 64) (hd : depth < 6) (hi : index < 64) (hs : step < 16) :
    (12 : Word) ||| (BitVec.ofNat 64 ri <<< 8) ||| (BitVec.ofNat 64 ow <<< 12) |||
      (BitVec.ofNat 64 depth <<< 18) ||| (BitVec.ofNat 64 index <<< 21) |||
      (BitVec.ofNat 64 step <<< 28) = w0BgsEdge ri ow depth index step := by
  change ((((BitVec.ofNat 64 12 ||| _) ||| _) ||| _) ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega),
    word_or_shift _ _ _ (by omega) (by omega), word_or_shift _ _ _ (by omega) (by omega),
    word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0BgsEdge
  rw [Nat.mod_eq_of_lt (by omega : ri < 16), Nat.mod_eq_of_lt ho,
    Nat.mod_eq_of_lt (by omega : depth < 8), Nat.mod_eq_of_lt (by omega : index < 128), Nat.mod_eq_of_lt hs]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow]

private theorem request_packet (m : BgsChain) {s : MachineState} {ri ow depth index step limit : Nat}
    {tree : Word} {node : Node129} (head : m.Head s ri ow depth index step limit tree node)
    (hr : ri < 8) (ho : ow < 64) (hd : depth < 6) (hi : index < 64) (hs : step < 16) :
    hashInput (m.requestResult.toState (m.branchResult.toState s)) =
      m.request ri ow depth index step tree node := by
  cases m
  · let t := guardRequest.res.toState (guardBranch.res.toState s)
    rw [show hashInput (guard.requestResult.toState (guard.branchResult.toState s)) = hashInput t from rfl,
      hashInput_block1 t rfl rfl]
    change qBlock1 ((4 : Word) ||| (s.getReg .x20 <<< 8) ||| (s.getReg .x21 <<< 12) |||
      (s.getReg guard.indexReg <<< 18) ||| (s.getReg guard.stepReg <<< 24)) (s.getReg .x8)
      (s.getReg guard.loReg) (s.getReg guard.hiReg) 0#64 0#64 (s.getMem guard.topAddr) 0#64 = _
    rw [head.riReg, head.owReg, head.indexValue, head.stepValue, head.treeReg,
      head.loValue, head.hiValue, head.topValue, guard_header _ _ _ _ hr ho hi hs]
    rfl
  · let t := pathRequest.res.toState (pathBranch.res.toState s)
    rw [show hashInput (path.requestResult.toState (path.branchResult.toState s)) = hashInput t from rfl,
      hashInput_block1 t rfl rfl]
    change qBlock1 ((12 : Word) ||| (s.getReg .x20 <<< 8) ||| (s.getReg .x21 <<< 12) |||
      (s.getReg .x24 <<< 18) ||| (s.getReg path.indexReg <<< 21) ||| (s.getReg path.stepReg <<< 28))
      (s.getReg .x8) (s.getReg path.loReg) (s.getReg path.hiReg) 0#64 0#64 (s.getMem path.topAddr) 0#64 = _
    rw [head.riReg, head.owReg, head.depthReg (by decide), head.indexValue, head.stepValue, head.treeReg,
      head.loValue, head.hiValue, head.topValue, edge_header _ _ _ _ _ hr ho hd hi hs]
    rfl
  · let t := siblingRequest.res.toState (siblingBranch.res.toState s)
    rw [show hashInput (sibling.requestResult.toState (sibling.branchResult.toState s)) = hashInput t from rfl,
      hashInput_block1 t rfl rfl]
    change qBlock1 ((12 : Word) ||| (s.getReg .x20 <<< 8) ||| (s.getReg .x21 <<< 12) |||
      (s.getReg .x24 <<< 18) ||| (s.getReg sibling.indexReg <<< 21) ||| (s.getReg sibling.stepReg <<< 28))
      (s.getReg .x8) (s.getReg sibling.loReg) (s.getReg sibling.hiReg) 0#64 0#64 (s.getMem sibling.topAddr) 0#64 = _
    rw [head.riReg, head.owReg, head.depthReg (by decide), head.indexValue, head.stepValue, head.treeReg,
      head.loValue, head.hiValue, head.topValue, edge_header _ _ _ _ _ hr ho hd hi hs]
    rfl

theorem step (m : BgsChain) (answer : Tape) (i : Nat) {s : MachineState}
    {ri ow depth index step limit : Nat} {tree : Word} {node : Node129}
    (head : m.Head s ri ow depth index step limit tree node)
    (hr : ri < 8) (ho : ow < 64) (hd : depth < 6) (hi : index < 64)
    (hs : step < limit) (hl : limit < 16) :
    ∃ t, Trace image answer i s m.steps (129 + m.steps) 1 1 t ∧
      m.Head t ri ow depth index (step + 1) limit tree
        (Requests.stepNode (step + 1) (answer i (m.request ri ow depth index step tree node))) ∧
      Frame s t ∧
      (m = .guard → (t.getReg .x18, t.getReg .x19) = (s.getReg .x18, s.getReg .x19) ∧
        t.getMem 0x24d0 = s.getMem 0x24d0) := by
  let b := m.branchResult.toState s
  let call := m.requestResult.toState b
  let q := m.request ri ow depth index step tree node
  let after := writeHash call (answer i q)
  let t := m.answerResult.toState after
  have go : b.pc = m.body := (next_pc m head (by omega) hl).trans (if_pos hs)
  have prefixPath : Steps image b m.requestSteps m.requestSteps call := by
    cases m
    · exact path_steps guardRequest trivial (hashBases_entry b _ go head.src head.dst)
    · exact path_steps pathRequest trivial (hashBases_entry b _ go head.src head.dst)
    · exact path_steps siblingRequest trivial (hashBases_entry b _ go head.src head.dst)
  have ec : fetch image call = some (.base .ECALL) := by
    cases m
    · exact path_ecall guardRequest trivial rfl
    · exact path_ecall pathRequest trivial rfl
    · exact path_ecall siblingRequest trivial rfl
  have service : call.getReg .x5 = 0 := by cases m <;> rfl
  have srcArg : call.getReg .x10 = 0x2000 := by cases m <;> rfl
  have lenArg : call.getReg .x11 = 64 := by cases m <;> rfl
  have dstArg : call.getReg .x12 = 0x2200 := by cases m <;> rfl
  have finish : Steps image after 9 9 t := by
    cases m
    · exact path_steps guardAnswer trivial (pin_entry (init_entry after rfl) rfl)
    · exact path_steps pathAnswer trivial (pin_entry (init_entry after rfl) rfl)
    · exact path_steps siblingAnswer trivial (pin_entry (init_entry after rfl) rfl)
  have packet := request_packet m head hr ho hd hi (by omega)
  have zero : (m.request ri ow depth index step tree node).fst = 0 := by cases m <;> rfl
  have hcall := Trace.oneHash (answer := answer) (i := i) ec service
      (hashArguments_fixed call srcArg lenArg dstArg) packet (by rw [zero]; decide)
  have hashPath : Trace image answer i call 1 130 1 1 after := by
    simpa only [Query.blocks, zero, ORACLE_QUERY_RISCV_CYCLES, Nat.zero_add, Nat.mul_one, after, q] using hcall
  have all := Trace.ordinary ((branch_path m s head.pc).trans prefixPath)
    (hashPath.trans (.ofSteps finish))
  have regAdd : t.getReg m.stepReg = s.getReg m.stepReg + BitVec.ofNat 64 1 := by cases m <;> rfl
  have hstep : s.getReg m.stepReg + BitVec.ofNat 64 1 = BitVec.ofNat 64 (step + 1) := by
    rw [head.stepValue, ofNat64_add]
  have word (a : Word) := writeHash_words call (answer i q) 0x2200 dstArg a
  refine ⟨t, all.costs (by unfold steps; omega) (by unfold steps; omega) rfl rfl, ?_, ?_, ?_⟩
  · refine ⟨by cases m <;> rfl, by cases m <;> rfl, by cases m <;> rfl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases m <;> exact head.treeReg
    · cases m <;> exact head.riReg
    · cases m <;> exact head.owReg
    · intro hm
      cases m <;> first | exact False.elim (hm rfl) | exact head.depthReg hm
    · cases m <;> exact head.indexValue
    · exact regAdd.trans hstep
    · cases m <;> exact head.limitValue
    · have h : t.getReg m.loReg = after.getMem 0x2200 := by cases m <;> rfl
      rw [h, word]
      unfold Requests.stepNode; by_cases ho : (step + 1) % 2 = 1 <;> simp only [ho, ↓reduceIte] <;> rfl
    · have h : t.getReg m.hiReg = after.getMem 0x2208 := by cases m <;> rfl
      rw [h, word]
      unfold Requests.stepNode; by_cases ho : (step + 1) % 2 = 1 <;> simp only [ho, ↓reduceIte] <;> rfl
    · have h : t.getMem m.topAddr = (after.getMem 0x2210 &&& (s.getReg m.stepReg + BitVec.ofNat 64 1)) &&& 1#64 := by
        cases m <;> rfl
      rw [h, word, hstep]
      exact alt_step_top (answer i q) (step + 1) (by omega)
  · refine ⟨by cases m <;> rfl, by cases m <;> rfl, by cases m <;> rfl, ?_⟩
    intro a ha hb h₀ h₁
    have mem : t.getMem a = after.getMem a := by
      cases m
      · exact if_neg h₁
      · exact if_neg h₀
      · exact if_neg h₁
    rw [mem, writeHash_frame_outside call _ a 0x2200 dstArg (by decide) (by
      change a.toNat < 0x2200 ∨ 0x2200 + 24 < a.toNat
      omega)]
    cases m
    · exact result_frame_outside_constants guardRequest.res b 0x2000 0x2040 a ha (by decide)
    · exact result_frame_outside_constants pathRequest.res b 0x2000 0x2040 a ha (by decide)
    · exact result_frame_outside_constants siblingRequest.res b 0x2000 0x2040 a ha (by decide)
  · intro hm
    subst m
    exact ⟨rfl, rfl⟩

/-- Execute the same chain recurrence for a tape whose replies may vary by call index. -/
def chainOn (m : BgsChain) (answer : Tape) (ri ow depth index : Nat) (tree : Word) :
    (count pos start : Nat) → Node129 → Node129
  | 0, _, _, node => node
  | n + 1, i, start, node =>
    chainOn m answer ri ow depth index tree n (i + 1) (start + 1)
      (Requests.stepNode (start + 1) (answer i (m.request ri ow depth index start tree node)))

theorem guardChainOn_const (h : Hash) (ri ow index : Nat) (tree : Word)
    (n i start : Nat) (node : Node129) :
    chainOn .guard (fun _ => h) ri ow 0 index tree n i start node =
      bgsGuardChainF h ri ow index tree node start n := by
  induction n generalizing i start node with
  | zero => rfl
  | succ n ih => rw [chainOn, bgsGuardChainF, ih]; rfl

theorem edgeChainOn_const (m : BgsChain) (hm : m ≠ .guard)
    (h : Hash) (ri ow depth index : Nat) (tree : Word)
    (n i start : Nat) (node : Node129) :
    chainOn m (fun _ => h) ri ow depth index tree n i start node =
      bgsEdgeChainF h ri ow depth index tree node start n := by
  induction n generalizing i start node with
  | zero => rfl
  | succ n ih =>
    rw [chainOn, bgsEdgeChainF, ih]
    cases m <;> first | exact False.elim (hm rfl) | rfl

theorem loop (m : BgsChain) (answer : Tape) (ri ow depth index limit : Nat)
    (tree : Word) (hr : ri < 8) (ho : ow < 64) (hd : depth < 6) (hi : index < 64)
    (hl : limit < 16) (n i start : Nat) (length : start + n = limit)
    (s : MachineState) (node : Node129) (head : m.Head s ri ow depth index start limit tree node) :
    ∃ t, Trace image answer i s (m.steps * n + 1) ((129 + m.steps) * n + 1) n n t ∧
      t.pc = m.done ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧ t.getReg .x8 = tree ∧
      t.getReg .x20 = BitVec.ofNat 64 ri ∧ t.getReg .x21 = BitVec.ofNat 64 ow ∧
      (m ≠ .guard → t.getReg .x24 = BitVec.ofNat 64 depth) ∧
      t.getReg m.indexReg = BitVec.ofNat 64 index ∧
      t.getReg m.limitReg = BitVec.ofNat 64 limit ∧
      (t.getReg m.loReg, t.getReg m.hiReg) = node129To128 (chainOn m answer ri ow depth index tree n i start node) ∧
      t.getMem m.topAddr = topBit64 (chainOn m answer ri ow depth index tree n i start node).2.2 ∧
      Frame s t ∧ (m = .guard → (t.getReg .x18, t.getReg .x19) = (s.getReg .x18, s.getReg .x19) ∧
        t.getMem 0x24d0 = s.getMem 0x24d0) := by
  induction n generalizing i start s node with
  | zero =>
    let t := m.branchResult.toState s
    have same : ∀ r, t.getReg r = s.getReg r := by
      intro r
      cases m <;> cases r <;> rfl
    have done : limit = start := by omega
    refine ⟨t, .ofSteps (branch_path m s head.pc), ?_, (same _).trans head.src, (same _).trans head.dst,
      (same _).trans head.treeReg, (same _).trans head.riReg, (same _).trans head.owReg,
      fun h => (same _).trans (head.depthReg h), (same _).trans head.indexValue,
      (same _).trans head.limitValue, Prod.ext ((same _).trans head.loValue) ((same _).trans head.hiValue),
      ?_, ⟨same _, same _, same _, ?_⟩, fun hm => ⟨Prod.ext (same .x18) (same .x19), by subst m; rfl⟩⟩
    · rw [next_pc m head (by omega) hl, done, if_neg (Nat.lt_irrefl start)]
    · have h : t.getMem m.topAddr = s.getMem m.topAddr := by cases m <;> rfl
      exact h.trans head.topValue
    · intro a _ _ _ _
      cases m <;> rfl
  | succ n ih =>
    obtain ⟨mid, stepTrace, next, frame, child⟩ := step m answer i head hr ho hd hi (by omega) hl
    obtain ⟨t, rest, pc, src, dst, ta, rri, row, rdepth, ridx, rlim, nd, top, mem, restChild⟩ :=
      ih (i + 1) (start + 1) (by omega) mid _ next
    exact ⟨t, (stepTrace.trans rest).costs (by rw [Nat.mul_succ]; omega)
      (by rw [Nat.mul_succ]; omega) (by omega) (by omega),
      pc, src, dst, ta, rri, row, rdepth, ridx, rlim, nd, top, frame.trans mem,
      fun hm => ⟨(restChild hm).1.trans (child hm).1, (restChild hm).2.trans (child hm).2⟩⟩

end BgsChain

end ShrincsGolfCandidate.V3.VerifyClimb
