import ShrincsGolfCandidate.V1.Images
import ShrincsGolfCandidate.V1.RvCommon

namespace ShrincsGolfCandidate.V1.VerifyClimb

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests Digits Spec

set_option maxRecDepth 4096
set_option exponentiation.threshold 4096
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

inductive Climb where
  | fors
  | xmss
  deriving DecidableEq

def Climb.depth : Climb → Nat
  | .fors => 16
  | .xmss => 8

def Climb.start : Climb → Word
  | .fors => 0x10f0
  | .xmss => 0x1428

def Climb.endPc : Climb → Word
  | .fors => 0x1170
  | .xmss => 0x14a8

def Climb.indexReg : Climb → Reg
  | .fors => .x22
  | .xmss => .x21

def Climb.combine (mode : Climb) (domain level parent : Nat) (tree : Word)
    (left right : Node) : Query :=
  match mode with
  | .fors => reqForsNode domain level parent tree left right
  | .xmss => reqXmssNode domain level parent tree left right

shrincs_block forsRead := symRunAux {} (Images.verifyCode.drop 60) 0x10f0 6 hashBases
shrincs_block xmssRead := symRunAux {} (Images.verifyCode.drop 266) 0x1428 6 hashBases
shrincs_block forsEven := pathRun {} image 0 17 0x1108 hashBases
shrincs_block forsOdd := pathRun {} image 0 16 0x111c hashBases
shrincs_block xmssEven := pathRun {} image 0 17 0x1440 hashBases
shrincs_block xmssOdd := pathRun {} image 0 16 0x1454 hashBases
shrincs_block forsFinish := symRunAux {} (Images.verifyCode.drop 87) 0x115c 5 hashBases
shrincs_block xmssFinish := symRunAux {} (Images.verifyCode.drop 293) 0x1494 5 hashBases

private def Climb.reader : Climb → Result
  | .fors => forsRead.res
  | .xmss => xmssRead.res

private def Climb.request : Climb → Bool → Result
  | .fors, true => forsEven.res
  | .fors, false => forsOdd.res
  | .xmss, true => xmssEven.res
  | .xmss, false => xmssOdd.res

private def Climb.finish : Climb → Result
  | .fors => forsFinish.res
  | .xmss => xmssFinish.res

private def Climb.requestPC : Climb → Bool → Word
  | .fors, true => 0x1108
  | .fors, false => 0x111c
  | .xmss, true => 0x1440
  | .xmss, false => 0x1454

private def Climb.finishPC : Climb → Word
  | .fors => 0x115c
  | .xmss => 0x1494

private def Climb.requestCost (even : Bool) : Nat := if even then 16 else 15

private def saved (mode : Climb) (r : Reg) : Prop :=
  mode = .fors ∧ r = .x21

structure Head (mode : Climb) (s : MachineState) (domain level index ptr : Nat)
    (tree : Word) (node : Node) : Prop where
  pc : s.pc = if level ≤ mode.depth then mode.start else mode.endPc
  svc : s.getReg .x5 = 0
  src : s.getReg .x8 = 0x2000
  dst : s.getReg .x9 = 0x2200
  domainReg : s.getReg .x19 = BitVec.ofNat 64 domain
  levelReg : s.getReg .x23 = BitVec.ofNat 64 level
  indexReg : s.getReg mode.indexReg = BitVec.ofNat 64 index
  ptrReg : s.getReg .x20 = BitVec.ofNat 64 ptr
  treeReg : s.getReg .x18 = tree
  nodeLo : s.getReg .x14 = node.1
  nodeHi : s.getReg .x15 = node.2
  word1 : s.getMem 0x2008 = tree
  word6 : s.getMem 0x2030 = 0
  word7 : s.getMem 0x2038 = 0

def Climb.frame (mode : Climb) (s t : MachineState) : Prop :=
  (∀ r, saved mode r → t.getReg r = s.getReg r) ∧
  (∀ a : Word, a.toNat < 0x2000 ∨ 0x2220 ≤ a.toNat → t.getMem a = s.getMem a)

private theorem readValid (ptr : Nat) (align : ptr % 8 = 0) (bound : ptr + 16 ≤ 0x2000) :
    accessValid (BitVec.ofNat 64 ptr) 8 = true ∧
    accessValid (BitVec.ofNat 64 ptr + 8#64) 8 = true := by
  rw [ofNat64_add]
  simp only [accessValid, rangeValid, Bool.and_eq_true_iff, decide_eq_true_eq,
    MEMORY_BYTES, BitVec.toNat_ofNat]
  omega

private theorem read_steps (m : Climb) (s : MachineState) (ptr : Nat)
    (pc : s.pc = m.start) (src : s.getReg .x8 = 0x2000) (dst : s.getReg .x9 = 0x2200)
    (pointer : s.getReg .x20 = BitVec.ofNat 64 ptr)
    (align : ptr % 8 = 0) (bound : ptr + 16 ≤ 0x2000) :
    Steps image s 6 6 (m.reader.toState s) := by
  obtain ⟨hl, hh⟩ := readValid ptr align bound
  cases m with
  | fors =>
    have code : CodeAt image 0x10f0 (Images.verifyCode.drop 60) :=
      ⟨by decide, by decide, by decide, by exact ⟨[], by simp [image, Images.verifyImage]⟩⟩
    have obl : forsRead.res.obligs s := by
      simpa only [Result.obligs, forsRead.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, pointer,
        BitVec.add_zero] using And.intro hh hl
    have run := (symRunAux_sound {} image s _ _ _ _ _ forsRead code ((Oblig.all_iff s _).mp obl)).1
    rw [hashBases_entry s 0x10f0 pc src dst] at run
    exact run
  | xmss =>
    have code : CodeAt image 0x1428 (Images.verifyCode.drop 266) :=
      ⟨by decide, by decide, by decide, by exact ⟨[], by simp [image, Images.verifyImage]⟩⟩
    have obl : xmssRead.res.obligs s := by
      simpa only [Result.obligs, xmssRead.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, pointer,
        BitVec.add_zero] using And.intro hh hl
    have run := (symRunAux_sound {} image s _ _ _ _ _ xmssRead code ((Oblig.all_iff s _).mp obl)).1
    rw [hashBases_entry s 0x1428 pc src dst] at run
    exact run

private theorem request_steps (m : Climb) (even : Bool) (s : MachineState)
    (pc : s.pc = m.requestPC even) (src : s.getReg .x8 = 0x2000) (dst : s.getReg .x9 = 0x2200) :
    Steps image s (Climb.requestCost even) (Climb.requestCost even) ((m.request even).toState s) ∧
      fetch image ((m.request even).toState s) = some (.base .ECALL) := by
  have entry := hashBases_entry s (m.requestPC even) pc src dst
  cases m <;> cases even
  · exact ⟨path_steps forsOdd trivial entry, path_ecall forsOdd trivial rfl⟩
  · exact ⟨path_steps forsEven trivial entry, path_ecall forsEven trivial rfl⟩
  · exact ⟨path_steps xmssOdd trivial entry, path_ecall xmssOdd trivial rfl⟩
  · exact ⟨path_steps xmssEven trivial entry, path_ecall xmssEven trivial rfl⟩

private theorem finish_steps (m : Climb) (s : MachineState)
    (pc : s.pc = m.finishPC) (src : s.getReg .x8 = 0x2000) (dst : s.getReg .x9 = 0x2200) :
    Steps image s 5 5 (m.finish.toState s) := by
  cases m with
  | fors =>
    have code : CodeAt image 0x115c (Images.verifyCode.drop 87) :=
      ⟨by decide, by decide, by decide, by exact ⟨[], by simp [image, Images.verifyImage]⟩⟩
    have run := (symRunAux_sound {} image s _ _ _ _ _ forsFinish code
      ((Oblig.all_iff s _).mp (show forsFinish.res.obligs s from trivial))).1
    rw [hashBases_entry s 0x115c pc src dst] at run
    exact run
  | xmss =>
    have code : CodeAt image 0x1494 (Images.verifyCode.drop 293) :=
      ⟨by decide, by decide, by decide, by exact ⟨[], by simp [image, Images.verifyImage]⟩⟩
    have run := (symRunAux_sound {} image s _ _ _ _ _ xmssFinish code
      ((Oblig.all_iff s _).mp (show xmssFinish.res.obligs s from trivial))).1
    rw [hashBases_entry s 0x1494 pc src dst] at run
    exact run

private theorem mask_one (index : Nat) (bound : index < 2 ^ 64) :
    ((BitVec.ofNat 64 index &&& 1#64) == 0#64) = decide (index % 2 = 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt bound]
  change index &&& (2 ^ 1 - 1) = 0 ↔ index % 2 = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]

private theorem read_pc (m : Climb) (s : MachineState) (index : Nat)
    (idx : s.getReg m.indexReg = BitVec.ofNat 64 index) (bound : index < 2 ^ 64) :
    (m.reader.toState s).pc = m.requestPC (decide (index % 2 = 0)) := by
  cases m
  · change s.getReg .x22 = BitVec.ofNat 64 index at idx
    change (if (s.getReg .x22 &&& 1#64) != 0#64 then (0x111c : Word) else 0x1108) = _
    rw [idx]
    simp only [bne, mask_one index bound]
    by_cases h : index % 2 = 0 <;> simp [h, Climb.requestPC]
  · change s.getReg .x21 = BitVec.ofNat 64 index at idx
    change (if (s.getReg .x21 &&& 1#64) != 0#64 then (0x1454 : Word) else 0x1440) = _
    rw [idx]
    simp only [bne, mask_one index bound]
    by_cases h : index % 2 = 0 <;> simp [h, Climb.requestPC]

private theorem index_half (index : Nat) (bound : index < 2 ^ 64) :
    BitVec.ofNat 64 index >>> (1 : Nat) = BitVec.ofNat 64 (index / 2) := by
  apply BitVec.eq_of_toNat_eq
  have half : index / 2 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) bound
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound,
    Nat.mod_eq_of_lt half, Nat.shiftRight_eq_div_pow]


private def Climb.header (m : Climb) (domain level parent : Nat) : Word :=
  match m with
  | .fors => w0ForsNode domain level parent
  | .xmss => w0Hdr 0 4 domain level parent 0

private def Climb.opcode : Climb → Word
  | .fors => 24
  | .xmss => 16

private theorem Climb.packet (m : Climb) (domain level parent : Nat)
    (tree : Word) (left right : Node) :
    m.combine domain level parent tree left right =
      qBlock1 (m.header domain level parent) tree left.1 left.2 right.1 right.2 0 0 := by
  cases m <;> rfl

private theorem header_bits (m : Climb) (domain level parent : Nat)
    (hd : domain < 256) (hl : level < 256) (hp : parent < 2 ^ m.depth) :
    (m.opcode ||| (BitVec.ofNat 64 domain <<< 8) ||| (BitVec.ofNat 64 level <<< 16) |||
      (BitVec.ofNat 64 parent <<< 24)) = m.header domain level parent := by
  cases m
  · have hp' : parent < 65536 := hp
    change BitVec.ofNat 64 24 ||| (BitVec.ofNat 64 domain <<< 8) |||
      (BitVec.ofNat 64 level <<< 16) ||| (BitVec.ofNat 64 parent <<< 24) =
        BitVec.ofNat 64 (24 + 256 * (domain % 256) + 65536 * (level % 256) + 16777216 * (parent % 65536))
    rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hp',
      word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega),
      word_or_shift _ _ _ (by omega) (by omega)]
    congr 1
    omega
  · have hp' : parent < 256 := hp
    change BitVec.ofNat 64 16 ||| (BitVec.ofNat 64 domain <<< 8) |||
      (BitVec.ofNat 64 level <<< 16) ||| (BitVec.ofNat 64 parent <<< 24) =
        BitVec.ofNat 64 (16 + 256 * (domain % 256) + 65536 * (level % 256) + 16777216 * (parent % 256))
    rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hp',
      word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega),
      word_or_shift _ _ _ (by omega) (by omega)]
    congr 1
    omega


private theorem read_values (m : Climb) (s : MachineState) (domain level index ptr : Nat)
    (tree : Word) (node : Node) (head : Head m s domain level index ptr tree node)
    (hi : index < 2 ^ 64) :
    let t := m.reader.toState s
    t.getReg m.indexReg = BitVec.ofNat 64 (index / 2) ∧
    t.getReg .x20 = BitVec.ofNat 64 (ptr + 16) ∧ t.getReg .x19 = BitVec.ofNat 64 domain ∧
    t.getReg .x23 = BitVec.ofNat 64 level ∧
    (t.getReg .x14, t.getReg .x15) = node ∧
    (t.getReg .x16, t.getReg .x17) = nodeAt s (BitVec.ofNat 64 ptr) := by
  let t := m.reader.toState s
  have shifted : t.getReg m.indexReg = (s.getReg m.indexReg) >>> (1 : Nat) := by cases m <;> rfl
  have ptrEq : t.getReg .x20 = s.getReg .x20 + 16#64 := by cases m <;> rfl
  refine ⟨shifted.trans (by rw [head.indexReg, index_half _ hi]),
    ptrEq.trans (by rw [head.ptrReg, ofNat64_add]), ?_, ?_, ?_, ?_⟩
  · cases m <;> exact head.domainReg
  · cases m <;> exact head.levelReg
  · cases m <;> exact Prod.ext head.nodeLo head.nodeHi
  · have eq : (t.getReg .x16, t.getReg .x17) = nodeAt s (s.getReg .x20) := by cases m <;> rfl
    rw [eq, head.ptrReg]

private theorem request_query (m : Climb) (even : Bool) (s : MachineState)
    (domain level parent : Nat) (tree : Word) (node sib : Node)
    (hd : domain < 256) (hl : level < 256) (hp : parent < 2 ^ m.depth)
    (d : s.getReg .x19 = BitVec.ofNat 64 domain) (l : s.getReg .x23 = BitVec.ofNat 64 level)
    (p : s.getReg m.indexReg = BitVec.ofNat 64 parent) (tr : s.getMem 0x2008 = tree)
    (nd : (s.getReg .x14, s.getReg .x15) = node)
    (si : (s.getReg .x16, s.getReg .x17) = sib)
    (z₀ : s.getMem 0x2030 = 0) (z₁ : s.getMem 0x2038 = 0) :
    hashInput ((m.request even).toState s) =
      m.combine domain level parent tree (if even then node else sib) (if even then sib else node) := by
  let t := (m.request even).toState s
  have src : t.getReg .x10 = 0x2000 := by cases m <;> cases even <;> rfl
  have len : t.getReg .x11 = 64 := by cases m <;> cases even <;> rfl
  have w0 : t.getMem 0x2000 = m.opcode ||| (s.getReg .x19 <<< 8) |||
      (s.getReg .x23 <<< 16) ||| (s.getReg m.indexReg <<< 24) := by cases m <;> cases even <;> rfl
  have header : t.getMem 0x2000 = m.header domain level parent :=
    w0.trans (by rw [d, l, p, header_bits _ _ _ _ hd hl hp])
  have w1 : t.getMem 0x2008 = tree := by cases m <;> cases even <;> exact tr
  have w6 : t.getMem 0x2030 = 0 := by cases m <;> cases even <;> exact z₀
  have w7 : t.getMem 0x2038 = 0 := by cases m <;> cases even <;> exact z₁
  have w2 : t.getMem 0x2010 = (if even then node else sib).1 := by
    cases m <;> cases even <;> first | exact congrArg Prod.fst nd | exact congrArg Prod.fst si
  have w3 : t.getMem 0x2018 = (if even then node else sib).2 := by
    cases m <;> cases even <;> first | exact congrArg Prod.snd nd | exact congrArg Prod.snd si
  have w4 : t.getMem 0x2020 = (if even then sib else node).1 := by
    cases m <;> cases even <;> first | exact congrArg Prod.fst nd | exact congrArg Prod.fst si
  have w5 : t.getMem 0x2028 = (if even then sib else node).2 := by
    cases m <;> cases even <;> first | exact congrArg Prod.snd nd | exact congrArg Prod.snd si
  exact (hashInput_block1 t src len).trans
    ((qBlock1_congr header w1 w2 w3 w4 w5 w6 w7).trans (m.packet _ _ _ _ _ _).symm)

private theorem req_frame (m : Climb) (even : Bool) (s : MachineState) (a : Word)
    (outside : a.toNat < 0x2000 ∨ 0x2220 ≤ a.toNat) :
    ((m.request even).toState s).getMem a = s.getMem a := by
  have ne (b : Word) (lo : 0x2000 ≤ b.toNat) (hi : b.toNat < 0x2220) : a ≠ b := by
    intro eq
    rw [eq] at outside
    omega
  apply Result.toState_getMem_frame
  intro p hp
  cases m <;> cases even <;>
    simp only [Climb.request, forsEven.res, forsOdd.res, xmssEven.res, xmssOdd.res,
      List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with h | h | h | h | h <;> subst p <;> exact ne _ (by simp [Addr.eval]) (by simp [Addr.eval])

private theorem finish_pc (m : Climb) (s : MachineState) (level : Nat) (bound : level ≤ m.depth)
    (lvl : s.getReg .x23 = BitVec.ofNat 64 level) :
    (m.finish.toState s).pc = if level + 1 ≤ m.depth then m.start else m.endPc := by
  have hmax : level ≤ 16 := by cases m <;> exact Nat.le_trans bound (by decide)
  have lv : (BitVec.ofNat 64 (level + 1)).toNat = level + 1 := Nat.mod_eq_of_lt (by omega)
  cases m
  · change (if BitVec.ult (s.getReg .x23 + 1#64) 17#64 then (0x10f0 : Word) else 0x1170) =
      if level + 1 ≤ 16 then 0x10f0 else 0x1170
    rw [lvl, ofNat64_add]
    simp only [BitVec.ult, lv, show (17#64).toNat = 17 by decide, decide_eq_true_eq]
    simp only [show (level + 1 < 17) ↔ (level + 1 ≤ 16) by omega]
  · change (if BitVec.ult (s.getReg .x23 + 1#64) 9#64 then (0x1428 : Word) else 0x14a8) =
      if level + 1 ≤ 8 then 0x1428 else 0x14a8
    rw [lvl, ofNat64_add]
    simp only [BitVec.ult, lv, show (9#64).toNat = 9 by decide, decide_eq_true_eq]
    simp only [show (level + 1 < 9) ↔ (level + 1 ≤ 8) by omega]

set_option maxHeartbeats 600000 in
theorem climb_step (m : Climb) (answer : Tape) (i : Nat) (s : MachineState)
    (domain level index ptr : Nat) (tree : Word) (node : Node)
    (head : Head m s domain level index ptr tree node)
    (hd : domain < 256) (hl : level ≤ m.depth) (hi : index < 2 ^ m.depth)
    (align : ptr % 8 = 0) (bound : ptr + 16 ≤ 0x2000) :
    let sib := nodeAt s (BitVec.ofNat 64 ptr)
    let even := decide (index % 2 = 0)
    let q := m.combine domain level (index / 2) tree
      (if even then node else sib) (if even then sib else node)
    ∃ k t, k ≤ 28 ∧ Trace image answer i s k (k + 129) 1 1 t ∧
      Head m t domain (level + 1) (index / 2) (ptr + 16) tree (loNode (answer i q)) ∧
      m.frame s t := by
  dsimp only
  generalize hbEq : decide (index % 2 = 0) = b
  let sib := nodeAt s (BitVec.ofNat 64 ptr)
  let q := m.combine domain level (index / 2) tree (if b then node else sib) (if b then sib else node)
  let read := m.reader.toState s
  have wide : index < 2 ^ 64 := by cases m <;> exact lt_trans hi (by decide)
  have rd := read_steps m s ptr (head.pc.trans (if_pos hl)) head.src head.dst head.ptrReg align bound
  obtain ⟨newIdx, newPtr, dom, lvl, acc, sibling⟩ := read_values m s domain level index ptr tree node head wide
  obtain ⟨rq, hf⟩ := request_steps m b read ((read_pc m s index head.indexReg wide).trans (congrArg (m.requestPC) hbEq))
    (by cases m <;> rfl) (by cases m <;> rfl)
  let call := (m.request b).toState read
  have svc : call.getReg .x5 = 0 := by cases m <;> cases b <;> exact head.svc
  have src : call.getReg .x10 = 0x2000 := by cases m <;> cases b <;> rfl
  have len : call.getReg .x11 = 64 := by cases m <;> cases b <;> rfl
  have dst : call.getReg .x12 = 0x2200 := by cases m <;> cases b <;> rfl
  have pq : hashInput call = q :=
    request_query m b read domain level (index / 2) tree node sib hd
      (by cases m <;> exact lt_of_le_of_lt hl (by decide))
      (lt_of_le_of_lt (Nat.div_le_self _ _) hi) dom lvl newIdx (by cases m <;> exact head.word1)
      acc sibling (by cases m <;> exact head.word6) (by cases m <;> exact head.word7)
  have hb : q.1 < 6 := by cases m <;> change 0 < 6 <;> decide
  have one := Trace.oneHash (answer := answer) (i := i) hf svc (hashArguments_fixed call src len dst) pq hb
  let after := writeHash call (answer i q)
  have finishPc : after.pc = m.finishPC := by cases m <;> cases b <;> rfl
  let t := m.finish.toState after
  have last : Steps image after 5 5 t := finish_steps m after finishPc
    (by cases m <;> cases b <;> rfl) (by cases m <;> cases b <;> rfl)
  have path := Trace.ordinary rd (Trace.ordinary rq (one.trans (Trace.ordinary last (.empty _ _))))
  have out := writeHash_words call (answer i q) 0x2200 dst
  have newLevel : after.getReg .x23 = BitVec.ofNat 64 level := by cases m <;> cases b <;> exact head.levelReg
  refine ⟨5 + 1 + Climb.requestCost b + 6, t, ?_, ?_, ?_, ?_⟩
  · cases b <;> decide
  · have blks : q.blocks = 1 := by cases m <;> rfl
    rw [blks] at path
    unfold ORACLE_QUERY_RISCV_CYCLES at path
    convert path using 1
    omega
  · refine ⟨finish_pc _ _ _ hl newLevel, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases m <;> exact svc
    · cases m <;> rfl
    · cases m <;> rfl
    · cases m <;> cases b <;> exact head.domainReg
    · have eq : t.getReg .x23 = after.getReg .x23 + 1#64 := by cases m <;> rfl
      rw [eq, newLevel, ofNat64_add]
    · cases m <;> cases b <;> exact newIdx
    · cases m <;> cases b <;> exact newPtr
    · cases m <;> cases b <;> exact head.treeReg
    · have eq : t.getReg .x14 = after.getMem 0x2200 := by cases m <;> rfl
      rw [eq, out]
      rfl
    · have eq : t.getReg .x15 = after.getMem 0x2208 := by cases m <;> rfl
      rw [eq, out]
      rfl
    · cases m <;> cases b <;> exact head.word1
    · cases m <;> cases b <;> exact head.word6
    · cases m <;> cases b <;> exact head.word7
  · constructor
    · intro r hr
      cases m <;> cases b <;> cases r <;> simp [saved] at hr <;> rfl
    · intro a ha
      have ne (x : Word) (lo : 0x2000 ≤ x.toNat) (hi : x.toNat < 0x2220) : a ≠ x := by
        intro h
        rw [h] at ha
        omega
      have eq : t.getMem a = after.getMem a := by cases m <;> rfl
      rw [eq, out, if_neg (ne _ (by decide) (by decide)), if_neg (ne _ (by decide) (by decide)),
        if_neg (ne _ (by decide) (by decide)), if_neg (ne _ (by decide) (by decide))]
      exact (req_frame m b read a ha).trans (by cases m <;> rfl)


private theorem frame_refl (m : Climb) (s : MachineState) : m.frame s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

private theorem frame_trans {m : Climb} {s t u : MachineState} (first : m.frame s t)
    (last : m.frame t u) : m.frame s u :=
  ⟨fun r hr => (last.1 r hr).trans (first.1 r hr), fun a ha => (last.2 a ha).trans (first.2 a ha)⟩

theorem frame_forsRoots {s t : MachineState} (f : Climb.fors.frame s t) :
    t.getReg .x21 = s.getReg .x21 :=
  f.1 _ (by simp [saved])

/-- The state-independent authentication-path fold, using one answer at each
    occurrence of a query. -/
def climbOn (m : Climb) (answer : Tape) (i domain index : Nat) (tree : Word)
    (node : Node) (auth : Nat → Node) : Nat → Node
  | 0 => node
  | n + 1 =>
    let previous := climbOn m answer i domain index tree node auth n
    let sib := auth n
    let pos := index / 2 ^ n
    let even := decide (pos % 2 = 0)
    let q := m.combine domain (n + 1) (pos / 2) tree
      (if even then previous else sib) (if even then sib else previous)
    loNode (answer (i + n) q)

theorem climbOn_const (m : Climb) (h : Hash) (i domain index : Nat) (tree : Word)
    (node : Node) (auth : Nat → Node) (levels : Nat) :
    climbOn m (fun _ => h) i domain index tree node auth levels =
      merkleClimbF (fun level parent l r => loNode (h (m.combine domain level parent tree l r)))
        index node levels (fun j => auth j.val) := by
  induction levels with
  | zero => rfl
  | succ n ih =>
      simp only [climbOn, merkleClimbF]
      rw [ih]
      by_cases even : index / 2 ^ n % 2 = 0
      · rw [if_pos even]
        apply congrArg (fun q : Query => loNode (h q))
        simp only [if_pos (decide_eq_true even)]
      · rw [if_neg even]
        apply congrArg (fun q : Query => loNode (h q))
        have d : ¬ decide (index / 2 ^ n % 2 = 0) = true := fun h => even (of_decide_eq_true h)
        simp only [if_neg d]

private theorem node_frame (m : Climb) (s t : MachineState) (f : m.frame s t) (ptr : Nat)
    (bound : ptr + 16 ≤ 0x2000) :
    nodeAt t (BitVec.ofNat 64 ptr) = nodeAt s (BitVec.ofNat 64 ptr) := by
  have hn : (BitVec.ofNat 64 ptr).toNat = ptr := Nat.mod_eq_of_lt (by omega)
  have hn' : (BitVec.ofNat 64 ptr + 8).toNat = ptr + 8 := by
    change (BitVec.ofNat 64 ptr + BitVec.ofNat 64 8).toNat = _
    rw [ofNat64_add]
    exact Nat.mod_eq_of_lt (by omega)
  exact Prod.ext (f.2 _ (Or.inl (by rw [hn]; omega))) (f.2 _ (Or.inl (by rw [hn']; omega)))

theorem climb_loop (m : Climb) (answer : Tape) (i : Nat) (s : MachineState)
    (domain index ptr : Nat) (tree : Word) (node : Node) (p : Nat)
    (head : Head m s domain 1 index ptr tree node) (hd : domain < 256)
    (hi : index < 2 ^ m.depth) (align : ptr % 8 = 0) (hp : p ≤ m.depth)
    (bound : ptr + 16 * p ≤ 0x2000) :
    let auth := fun j => nodeAt s (BitVec.ofNat 64 (ptr + 16 * j))
    ∃ k t, k ≤ 28 * p ∧ Trace image answer i s k (k + 129 * p) p p t ∧
      Head m t domain (p + 1) (index / 2 ^ p) (ptr + 16 * p) tree
        (climbOn m answer i domain index tree node auth p) ∧ m.frame s t := by
  induction p with
  | zero =>
    have pos : index / 2 ^ 0 = index := Nat.div_one _
    refine ⟨0, s, by decide, .empty _ _, ?_, frame_refl m s⟩
    rw [pos]
    exact head
  | succ p ih =>
    obtain ⟨k, mid, cost, path, cursor, original⟩ := ih (by omega) (by omega)
    have ind : index / 2 ^ p < 2 ^ m.depth := lt_of_le_of_lt (Nat.div_le_self _ _) hi
    have mem := node_frame m s mid original (ptr + 16 * p) (by omega)
    obtain ⟨k', t, hc, step, final, preserved⟩ :=
      climb_step m answer (i + p) mid domain (p + 1) (index / 2 ^ p) (ptr + 16 * p) tree
        _ cursor hd hp ind (by omega) (by omega)
    have all := path.trans step
    refine ⟨k' + k, t, by omega, ?_, ?_, frame_trans original preserved⟩
    · convert all using 1
      omega
    · simp only [climbOn]
      have peq : ptr + 16 * p + 16 = ptr + 16 * (p + 1) := by omega
      have ieq : index / 2 ^ p / 2 = index / 2 ^ (p + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      simp only [peq, ieq, mem] at final
      simp only [ieq]
      exact final

namespace Wots

shrincs_block chainRequest := pathRun {} image 0 10 0x1368 hashBases
shrincs_block chainAnswer := symRunAux {} (Images.verifyCode.drop 227) 0x138c 4 hashBases

structure ChainHead (s : MachineState) (layer leaf : Nat) (tree : Word) (chain : Fin 22)
    (step : Nat) (value : Node) : Prop where
  pc : s.pc = if step < digitMax chain then 0x1368 else 0x139c
  service : s.getReg .x5 = 0
  source : s.getReg .x8 = 0x2000
  dest : s.getReg .x9 = 0x2200
  lo : s.getReg .x14 = value.1
  hi : s.getReg .x15 = value.2
  index : s.getReg .x23 = BitVec.ofNat 64 step
  limit : s.getReg .x24 = BitVec.ofNat 64 (digitMax chain)
  header : s.getReg .x28 = w0Hdr 0 1 layer leaf chain 0
  number : s.getReg .x22 = BitVec.ofNat 64 chain.val
  word1 : s.getMem 0x2008 = tree
  word4 : s.getMem 0x2020 = 0
  word5 : s.getMem 0x2028 = 0
  word6 : s.getMem 0x2030 = 0
  word7 : s.getMem 0x2038 = 0

private theorem chain_header (layer leaf : Nat) (chain : Fin 22) (step : Nat)
    (bound : step < 65536) :
    w0Hdr 0 1 layer leaf chain 0 ||| (BitVec.ofNat 64 step <<< 32) =
      w0Hdr 0 1 layer leaf chain step := by
  let low := w0Hdr 0 1 layer leaf chain 0
  have hlo : low.toNat < 2 ^ 32 := by
    dsimp only [low, w0Hdr]
    simp only [BitVec.toNat_ofNat]
    omega
  have hstep : step % 65536 = step := Nat.mod_eq_of_lt bound
  have hstep64 : step % 2 ^ 64 = step := Nat.mod_eq_of_lt (by omega)
  have heq : w0Hdr 0 1 layer leaf chain step = low + (BitVec.ofNat 64 step <<< 32) := by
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

private theorem digitMax_le (chain : Fin 22) : digitMax chain ≤ 63 := by
  unfold digitMax
  split <;> decide

private theorem chainAnswer_code :
    CodeAt image 0x138c (Images.verifyCode.drop 227) := by
  exact ⟨by decide, by decide, by decide, by exact ⟨[], by simp [image, Images.verifyImage]⟩⟩

private theorem chainAnswer_steps (s : MachineState) (pc : s.pc = 0x138c)
    (source : s.getReg .x8 = 0x2000) (dest : s.getReg .x9 = 0x2200) :
    Steps image s 4 4 (chainAnswer.res.toState s) := by
  have hp := hashBases_entry s 0x138c pc source dest
  simpa only [hp, show chainAnswer.res.steps = 4 from rfl,
    show chainAnswer.res.cycles = 4 from rfl] using
    (symRunAux_sound {} image s _ _ _ _ _ chainAnswer chainAnswer_code
      ((Oblig.all_iff s _).mp (show chainAnswer.res.obligs s from trivial))).1

private theorem chainHash_input {s : MachineState} {layer leaf : Nat} {tree : Word} {chain : Fin 22}
    {step : Nat} {node : Node} (state : ChainHead s layer leaf tree chain step node)
    (lt : step < digitMax chain) :
    hashInput (chainRequest.res.toState s) = reqWotsChain layer leaf chain step tree node := by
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
    chain_header _ _ _ _ (by have := digitMax_le chain; omega)]
  rfl

private theorem chain_nextPc (step : Nat) (chain : Fin 22) (lt : step < digitMax chain) :
    (if BitVec.ult (BitVec.ofNat 64 step + 1) (BitVec.ofNat 64 (digitMax chain))
      then (0x1368 : Word) else 0x139c) =
    if step + 1 < digitMax chain then 0x1368 else 0x139c := by
  have hm := digitMax_le chain
  have h1 : (BitVec.ofNat 64 (step + 1)).toNat = step + 1 :=
    Nat.mod_eq_of_lt (by omega)
  have h2 : (BitVec.ofNat 64 (digitMax chain)).toNat = digitMax chain :=
    Nat.mod_eq_of_lt (by omega)
  rw [show (1 : Word) = BitVec.ofNat 64 1 by rfl, ofNat64_add]
  simp [BitVec.ult, h1, h2]

private def liveRegs : List Reg := [.x16, .x17, .x18, .x19, .x20, .x21, .x22, .x26, .x27, .x31]

structure ChainFrame (s t : MachineState) : Prop where
  regs : ∀ r ∈ liveRegs, t.getReg r = s.getReg r
  mem : ∀ a : Word, a.toNat < 0x2000 ∨ 0x2220 ≤ a.toNat → t.getMem a = s.getMem a

theorem ChainFrame.trans {s t u : MachineState} (first : ChainFrame s t) (last : ChainFrame t u) :
    ChainFrame s u :=
  ⟨fun r hr => (last.regs r hr).trans (first.regs r hr),
    fun a ha => (last.mem a ha).trans (first.mem a ha)⟩

theorem chain_step {answer : Tape} {i : Nat} {s : MachineState} {layer leaf : Nat} {tree : Word} {chain : Fin 22}
    {step : Nat} {node : Node} (state : ChainHead s layer leaf tree chain step node)
    (lt : step < digitMax chain) :
    ∃ t, Trace image answer i s 13 142 1 1 t ∧
      ChainHead t layer leaf tree chain (step + 1)
        (loNode (answer i (reqWotsChain layer leaf chain step tree node))) ∧ ChainFrame s t := by
  let q := reqWotsChain layer leaf chain step tree node
  let call := chainRequest.res.toState s
  let after := writeHash call (answer i q)
  let t := chainAnswer.res.toState after
  have enter := hashBases_entry s 0x1368 (state.pc.trans (if_pos lt)) state.source state.dest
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
      have ne (b : Word) (hlo : 0x2000 ≤ b.toNat) (hhi : b.toNat < 0x2220) : a ≠ b := by
        intro h
        rw [h] at ha
        omega
      rw [hafter, if_neg (ne _ (by decide) (by decide)), if_neg (ne _ (by decide) (by decide)),
        if_neg (ne _ (by decide) (by decide)), if_neg (ne _ (by decide) (by decide))]
      exact result_frame_outside_constants chainRequest.res s 0x2000 0x2220 a ha (by decide)
  constructor
  · change (if BitVec.ult (s.getReg .x23 + 1) (s.getReg .x24) then (0x1368 : Word)
      else 0x139c) = _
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
  · exact state.number
  · change after.getMem 0x2008 = tree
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
def chainOn (answer : Tape) (layer leaf : Nat) (tree : Word) (chain : Fin 22) :
    Nat → Nat → Node → Nat → Node
  | _, _, node, 0 => node
  | i, step, node, n + 1 =>
      chainOn answer layer leaf tree chain (i + 1) (step + 1)
        (loNode (answer i (reqWotsChain layer leaf chain step tree node))) n

theorem chainOn_const (h : Hash) (layer leaf : Nat) (tree : Word) (chain : Fin 22)
    (i step n : Nat) (node : Node) :
    chainOn (fun _ => h) layer leaf tree chain i step node n = wotsChainF h layer leaf chain tree node step n := by
  induction n generalizing i step node with
  | zero => rfl
  | succ n ih =>
      simp only [chainOn, wotsChainF]
      apply ih

theorem chain_loop (answer : Tape) (layer leaf : Nat) (tree : Word) (chain : Fin 22)
    (remaining i step : Nat) (s : MachineState) (node : Node)
    (state : ChainHead s layer leaf tree chain step node) (count : step + remaining = digitMax chain) :
    ∃ t, Trace image answer i s (13 * remaining) (142 * remaining) remaining remaining t ∧
      ChainHead t layer leaf tree chain (digitMax chain) (chainOn answer layer leaf tree chain i step node remaining) ∧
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



private def digitEntry (c : Nat) : SymState := pin hashBases .x22 (BitVec.ofNat 64 c)

shrincs_block wotsDigit0 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 0)
shrincs_block wotsDigit1 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 1)
shrincs_block wotsDigit2 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 2)
shrincs_block wotsDigit3 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 3)
shrincs_block wotsDigit4 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 4)
shrincs_block wotsDigit5 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 5)
shrincs_block wotsDigit6 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 6)
shrincs_block wotsDigit7 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 7)
shrincs_block wotsDigit8 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 8)
shrincs_block wotsDigit9 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 9)
shrincs_block wotsDigit10 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 10)
shrincs_block wotsDigit11 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 11)
shrincs_block wotsDigit12 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 12)
shrincs_block wotsDigit13 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 13)
shrincs_block wotsDigit14 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 14)
shrincs_block wotsDigit15 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 15)
shrincs_block wotsDigit16 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 16)
shrincs_block wotsDigit17 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 17)
shrincs_block wotsDigit18 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 18)
shrincs_block wotsDigit19 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 19)
shrincs_block wotsDigit20 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 20)
shrincs_block wotsDigit21 := pathRun {} image 0x1364 32 0x12c8 (digitEntry 21)

private def digitResult (c : Fin 22) : Result :=
  ![wotsDigit0.res, wotsDigit1.res, wotsDigit2.res, wotsDigit3.res,
    wotsDigit4.res, wotsDigit5.res, wotsDigit6.res, wotsDigit7.res,
    wotsDigit8.res, wotsDigit9.res, wotsDigit10.res, wotsDigit11.res,
    wotsDigit12.res, wotsDigit13.res, wotsDigit14.res, wotsDigit15.res,
    wotsDigit16.res, wotsDigit17.res, wotsDigit18.res, wotsDigit19.res,
    wotsDigit20.res, wotsDigit21.res] c

private theorem digit_run (c : Fin 22) :
    pathRun {} image 0x1364 32 0x12c8 (digitEntry c.val) = some (digitResult c) := by
  fin_cases c
  · exact wotsDigit0
  · exact wotsDigit1
  · exact wotsDigit2
  · exact wotsDigit3
  · exact wotsDigit4
  · exact wotsDigit5
  · exact wotsDigit6
  · exact wotsDigit7
  · exact wotsDigit8
  · exact wotsDigit9
  · exact wotsDigit10
  · exact wotsDigit11
  · exact wotsDigit12
  · exact wotsDigit13
  · exact wotsDigit14
  · exact wotsDigit15
  · exact wotsDigit16
  · exact wotsDigit17
  · exact wotsDigit18
  · exact wotsDigit19
  · exact wotsDigit20
  · exact wotsDigit21

shrincs_block skipChain := symRunAux {} (Images.verifyCode.drop 217) 0x1364 1 hashBases

private theorem wots_baseHeader (layer leaf : Nat) (chain : Fin 22) (hl : layer < 256)
    (hf : leaf < 256) :
    4#64 ||| (BitVec.ofNat 64 layer <<< 8) ||| (BitVec.ofNat 64 leaf <<< 16) |||
      (BitVec.ofNat 64 chain.val <<< 24) = w0Hdr 0 1 layer leaf chain.val 0 := by
  have hc : chain.val < 256 := by have := chain.isLt; omega
  change BitVec.ofNat 64 4 ||| (BitVec.ofNat 64 layer <<< 8) ||| (BitVec.ofNat 64 leaf <<< 16) |||
      (BitVec.ofNat 64 chain.val <<< 24) =
    BitVec.ofNat 64 (4 + 256 * (layer % 256) + 65536 * (leaf % 256) + 16777216 * (chain.val % 256))
  rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hc,
    word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega),
    word_or_shift _ _ _ (by omega) (by omega)]
  congr 1
  omega

structure DigitHead (s : MachineState) (layer leaf ptr : Nat) (tree : Word)
    (digest : Node) (chain : Fin 22) : Prop where
  pc : s.pc = 0x12c8
  service : s.getReg .x5 = 0
  source : s.getReg .x8 = 0x2000
  dest : s.getReg .x9 = 0x2200
  layerReg : s.getReg .x19 = BitVec.ofNat 64 layer
  leafReg : s.getReg .x21 = BitVec.ofNat 64 leaf
  chainReg : s.getReg .x22 = BitVec.ofNat 64 chain.val
  ptrReg : s.getReg .x20 = BitVec.ofNat 64 ptr
  digestLo : s.getReg .x26 = digest.1
  digestHi : s.getReg .x27 = digest.2
  word1 : s.getMem 0x2008 = tree
  word4 : s.getMem 0x2020 = 0
  word5 : s.getMem 0x2028 = 0
  word6 : s.getMem 0x2030 = 0
  word7 : s.getMem 0x2038 = 0

private theorem extracted (s : MachineState) (c : Fin 22) :
    ((digitResult c).toState s).getReg .x23 =
      BitVec.ofNat 64 (extractDigit (s.getReg .x26) (s.getReg .x27) c) := by
  have roundtrip (w : Word) : w = BitVec.ofNat 64 w.toNat := by simp
  fin_cases c <;> exact roundtrip _

private theorem digit_prefix (s : MachineState) (layer leaf ptr : Nat) (tree : Word)
    (digest : Node) (c : Fin 22) (head : DigitHead s layer leaf ptr tree digest c)
    (align : ptr % 8 = 0) (bound : ptr + 16 ≤ 0x2000) :
    Steps image s (digitResult c).steps (digitResult c).cycles ((digitResult c).toState s) := by
  have entry := pin_entry (hashBases_entry s 0x12c8 head.pc head.source head.dest) head.chainReg
  obtain ⟨hl, hh⟩ := readValid ptr align bound
  apply path_steps (digit_run c) _ entry
  have obligations : (digitResult c).st.obl =
      [.valid ⟨some (.reg .x20), 8#64⟩ 8, .valid ⟨some (.reg .x20), 0#64⟩ 8] := by
    fin_cases c <;> rfl
  simpa only [Result.obligs, obligations, Oblig.all, Oblig.holds, Addr.eval, E.eval, head.ptrReg,
    BitVec.add_zero] using And.intro hh hl

private theorem skip_chain_steps (s : MachineState) (pc : s.pc = 0x1364)
    (src : s.getReg .x8 = 0x2000) (dst : s.getReg .x9 = 0x2200) :
    Steps image s 1 1 (skipChain.res.toState s) := by
  have code : CodeAt image 0x1364 (Images.verifyCode.drop 217) :=
    ⟨by decide, by decide, by decide, by exact ⟨[], by simp [image, Images.verifyImage]⟩⟩
  have step := (symRunAux_sound {} image s _ _ _ _ _ skipChain code
    ((Oblig.all_iff s _).mp (show skipChain.res.obligs s from trivial))).1
  rw [hashBases_entry s 0x1364 pc src dst] at step
  exact step

private def preservedDigitRegs : List Reg := [.x18, .x19, .x21, .x26, .x27, .x31]

private theorem digit_path_frame (s : MachineState) (c : Fin 22) :
    let t := skipChain.res.toState ((digitResult c).toState s)
    (∀ r ∈ preservedDigitRegs, t.getReg r = s.getReg r) ∧
    (∀ a, t.getMem a = s.getMem a) ∧
    t.getReg .x20 = s.getReg .x20 + 16#64 := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    cases r <;> simp [preservedDigitRegs] at hr <;> fin_cases c <;> rfl
  · intro a
    fin_cases c <;> rfl
  · fin_cases c <;> rfl

theorem digit_to_chain (s : MachineState) (layer leaf ptr : Nat) (tree : Word)
    (digest : Node) (c : Fin 22) (head : DigitHead s layer leaf ptr tree digest c)
    (hl : layer < 256) (hf : leaf < 256) (align : ptr % 8 = 0) (bound : ptr + 16 ≤ 0x2000) :
    let mid := (digitResult c).toState s
    let t := skipChain.res.toState mid
    let d := extractDigit digest.1 digest.2 c
    let n := nodeAt s (BitVec.ofNat 64 ptr)
    ∃ k, k ≤ 28 ∧ Steps image s k k t ∧ ChainHead t layer leaf tree c d n := by
  let mid := (digitResult c).toState s
  let t := skipChain.res.toState mid
  let d := extractDigit digest.1 digest.2 c
  have start := digit_prefix s layer leaf ptr tree digest c head align bound
  have pc : mid.pc = 0x1364 := by fin_cases c <;> rfl
  have kx : (digitResult c).cycles = (digitResult c).steps := by fin_cases c <;> rfl
  rw [kx] at start
  have step := skip_chain_steps mid pc (by fin_cases c <;> rfl) (by fin_cases c <;> rfl)
  have st : mid.getReg .x23 = BitVec.ofNat 64 d := by
    rw [show mid.getReg .x23 = _ from extracted s c, head.digestLo, head.digestHi]
  have max : mid.getReg .x24 = BitVec.ofNat 64 (digitMax c) := by fin_cases c <;> rfl
  have hend : d ≤ digitMax c := extractDigit_le_max _ _ _
  have small := digitMax_le c
  have natd : (BitVec.ofNat 64 d).toNat = d := Nat.mod_eq_of_lt (by omega)
  have natm : (BitVec.ofNat 64 (digitMax c)).toNat = digitMax c := Nat.mod_eq_of_lt (by omega)
  refine ⟨(digitResult c).steps + 1, by fin_cases c <;> decide, start.trans step, ?_⟩
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, st, max, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (if !BitVec.ult (mid.getReg .x23) (mid.getReg .x24)
        then (0x139c : Word) else 0x1368) = if d < digitMax c then 0x1368 else 0x139c
    rw [st, max]
    by_cases h : d < digitMax c <;> simp [BitVec.ult, natd, natm, h]
  · fin_cases c <;> exact head.service
  · fin_cases c <;> exact congrArg (s.getMem ·) head.ptrReg
  · have eq : mid.getReg .x15 = s.getMem (s.getReg .x20 + 8) := by fin_cases c <;> rfl
    change mid.getReg .x15 = _
    rw [eq, head.ptrReg]
    rfl
  · have eq : mid.getReg .x28 = 4#64 ||| (s.getReg .x19 <<< 8) |||
        (s.getReg .x21 <<< 16) ||| (BitVec.ofNat 64 c.val <<< 24) := by fin_cases c <;> rfl
    change mid.getReg .x28 = _
    rw [eq, head.layerReg, head.leafReg, wots_baseHeader _ _ _ hl hf]
  · fin_cases c <;> rfl
  · fin_cases c <;> exact head.word1
  · fin_cases c <;> exact head.word4
  · fin_cases c <;> exact head.word5
  · fin_cases c <;> exact head.word6
  · fin_cases c <;> exact head.word7


shrincs_block storeEnd := symRunAux {} (Images.verifyCode.drop 231) 0x139c 6 SymState.init

def endPtr (c : Nat) : Word := BitVec.ofNat 64 (0x2300 + 16 * c)

def endNode (s : MachineState) (c : Fin 22) : Node :=
  nodeAt s (endPtr c.val)

private def endUpdate (s : MachineState) (c : Fin 22) (n : Node) (a : Word) : Word :=
  if a = endPtr c.val + 8 then n.2 else if a = endPtr c.val then n.1 else s.getMem a

private theorem store_end_steps (s : MachineState) (c : Fin 22)
    (pc : s.pc = 0x139c) (ptr : s.getReg .x31 = endPtr c.val) :
    Steps image s 6 6 (storeEnd.res.toState s) := by
  have hc := c.isLt
  have code : CodeAt image 0x139c (Images.verifyCode.drop 231) :=
    ⟨by decide, by decide, by decide, by exact ⟨[], by simp [image, Images.verifyImage]⟩⟩
  have obl : storeEnd.res.obligs s := by
    simp only [Result.obligs, storeEnd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ptr,
      endPtr, BitVec.add_zero, ofNat64_add, accessValid, rangeValid, Bool.and_eq_true_iff,
      decide_eq_true_eq, MEMORY_BYTES, BitVec.toNat_ofNat]
    omega
  have step := (symRunAux_sound {} image s _ _ _ _ _ storeEnd code ((Oblig.all_iff s _).mp obl)).1
  rw [← pc, SymState.init_toState] at step
  exact step

structure DigitCursor (s : MachineState) (layer leaf ptr : Nat) (tree : Word)
    (digest : Node) (c : Nat) : Prop where
  pc : s.pc = if c < 22 then 0x12c8 else 0x13b4
  service : s.getReg .x5 = 0
  source : s.getReg .x8 = 0x2000
  dest : s.getReg .x9 = 0x2200
  address : s.getReg .x18 = tree
  layerReg : s.getReg .x19 = BitVec.ofNat 64 layer
  leafReg : s.getReg .x21 = BitVec.ofNat 64 leaf
  chainReg : s.getReg .x22 = BitVec.ofNat 64 c
  ptrReg : s.getReg .x20 = BitVec.ofNat 64 ptr
  digestLo : s.getReg .x26 = digest.1
  digestHi : s.getReg .x27 = digest.2
  endReg : s.getReg .x31 = endPtr c
  word1 : s.getMem 0x2008 = tree
  word4 : s.getMem 0x2020 = 0
  word5 : s.getMem 0x2028 = 0
  word6 : s.getMem 0x2030 = 0
  word7 : s.getMem 0x2038 = 0

def remainingSteps (digest : Node) (c : Fin 22) :=
  digitMax c - extractDigit digest.1 digest.2 c

def endOn (answer : Tape) (i : Nat) (s : MachineState) (layer leaf ptr : Nat)
    (tree : Word) (digest : Node) (c : Fin 22) : Node :=
  chainOn answer layer leaf tree c i (extractDigit digest.1 digest.2 c)
    (nodeAt s (BitVec.ofNat 64 ptr)) (remainingSteps digest c)

theorem digit_trace (answer : Tape) (i : Nat) (s : MachineState) (layer leaf ptr : Nat)
    (tree : Word) (digest : Node) (c : Fin 22) (cursor : DigitCursor s layer leaf ptr tree digest c.val)
    (hl : layer < 256) (hf : leaf < 256) (align : ptr % 8 = 0) (bound : ptr + 16 ≤ 0x2000) :
    let rounds := remainingSteps digest c
    ∃ k t, k ≤ 34 + 13 * rounds ∧ Trace image answer i s k (k + 129 * rounds) rounds rounds t ∧
      DigitCursor t layer leaf (ptr + 16) tree digest (c.val + 1) ∧
      (∀ a : Word, a.toNat < 0x2000 ∨ 0x2220 ≤ a.toNat →
        t.getMem a = endUpdate s c (endOn answer i s layer leaf ptr tree digest c) a) := by
  let d := extractDigit digest.1 digest.2 c
  let n := remainingSteps digest c
  have hp : d + n = digitMax c :=
    Nat.add_sub_of_le (extractDigit_le_max _ _ _)
  have openDigit : DigitHead s layer leaf ptr tree digest c :=
    ⟨cursor.pc.trans (if_pos c.isLt), cursor.service, cursor.source, cursor.dest,
      cursor.layerReg, cursor.leafReg, cursor.chainReg, cursor.ptrReg, cursor.digestLo, cursor.digestHi,
      cursor.word1, cursor.word4, cursor.word5, cursor.word6, cursor.word7⟩
  obtain ⟨k, hk, pre, head⟩ := digit_to_chain s layer leaf ptr tree digest c openDigit hl hf align bound
  let u := skipChain.res.toState ((digitResult c).toState s)
  obtain ⟨sd, same, advanced⟩ := digit_path_frame s c
  obtain ⟨v, chains, final, carrier⟩ := chain_loop answer layer leaf tree c n i d u _ head hp
  have p := store_end_steps v c (final.pc.trans (if_neg (Nat.lt_irrefl _)))
    ((carrier.regs .x31 (by simp [liveRegs])).trans ((sd .x31 (by simp [preservedDigitRegs])).trans cursor.endReg))
  let t := storeEnd.res.toState v
  have all := Trace.ordinary pre (chains.trans (Trace.ordinary p
    (Trace.empty (image := image) (answer := answer) (i + n) t)))
  have eq (r : Reg) (hr : r ∈ preservedDigitRegs) : v.getReg r = s.getReg r := by
    have saved : r ∈ liveRegs := by cases r <;> simp [preservedDigitRegs, liveRegs] at hr ⊢
    exact (carrier.regs r saved).trans (sd r hr)
  have keep (a : Word) (ha : a.toNat < 0x2000 ∨ 0x2220 ≤ a.toNat) :
      v.getMem a = s.getMem a := (carrier.mem a ha).trans (same a)
  have ptrValue : v.getReg .x31 = endPtr c.val :=
    (eq .x31 (by simp [preservedDigitRegs])).trans cursor.endReg
  have stMem (a : Word) :
      t.getMem a = if a = v.getReg .x31 + 8#64 then v.getReg .x15
        else if a = v.getReg .x31 then v.getReg .x14 else v.getMem a := by
    simp only [t, storeEnd.res, Result.toState_getMem, memEval_cons, memEval_nil, Addr.eval,
      E.eval, BitVec.add_zero]
  have pcCase (j : Fin 22) :
      (if BitVec.ult (BitVec.ofNat 64 j.val + 1#64) 22#64 then (0x12c8 : Word) else 0x13b4) =
      if j.val + 1 < 22 then 0x12c8 else 0x13b4 := by fin_cases j <;> rfl
  have constWord (a : Word) (ha : a.toNat < 0x2300) : t.getMem a = v.getMem a := by
    have hc := c.isLt
    have loc (b : Nat) (hb : b ≤ 8) :
        (BitVec.ofNat 64 (0x2300 + 16 * c.val + b)).toNat = 0x2300 + 16 * c.val + b :=
      Nat.mod_eq_of_lt (by omega)
    rw [stMem, ptrValue]
    have n0 : a ≠ endPtr c.val := by
      intro h
      rw [h] at ha
      change (BitVec.ofNat 64 (0x2300 + 16 * c.val + 0)).toNat < 0x2300 at ha
      rw [loc 0 (by decide)] at ha
      omega
    have n8 : a ≠ endPtr c.val + 8#64 := by
      intro h
      rw [h] at ha
      change (BitVec.ofNat 64 (0x2300 + 16 * c.val) + BitVec.ofNat 64 8).toNat < 0x2300 at ha
      rw [ofNat64_add, loc 8 (by decide)] at ha
      omega
    rw [if_neg n8, if_neg n0]
  refine ⟨6 + 13 * n + k, t, ?_, ?_, ?_, ?_⟩
  · change 6 + 13 * n + k ≤ 34 + 13 * n
    omega
  · change Trace image answer i s _ (_ + 129 * n) n n t
    convert all using 1 <;> omega
  · refine ⟨?_, final.service, final.source, final.dest,
      (eq .x18 (by simp [preservedDigitRegs])).trans cursor.address,
      (eq .x19 (by simp [preservedDigitRegs])).trans cursor.layerReg,
      (eq .x21 (by simp [preservedDigitRegs])).trans cursor.leafReg, ?_, ?_,
      (eq .x26 (by simp [preservedDigitRegs])).trans cursor.digestLo,
      (eq .x27 (by simp [preservedDigitRegs])).trans cursor.digestHi, ?_,
      (constWord _ (by decide)).trans final.word1, (constWord _ (by decide)).trans final.word4,
      (constWord _ (by decide)).trans final.word5, (constWord _ (by decide)).trans final.word6,
      (constWord _ (by decide)).trans final.word7⟩
    · change (if BitVec.ult (v.getReg .x22 + 1#64) 22#64 then (0x12c8 : Word) else 0x13b4) = _
      rw [final.number, pcCase]
    · change v.getReg .x22 + 1#64 = _
      rw [final.number, ofNat64_add]
    · change v.getReg .x20 = _
      rw [carrier.regs .x20 (by simp [liveRegs]), advanced, cursor.ptrReg, ofNat64_add]
    · change v.getReg .x31 + 16#64 = _
      rw [ptrValue]
      unfold endPtr
      rw [ofNat64_add]
      congr 1
  · intro a ha
    rw [stMem, ptrValue, final.lo, final.hi, keep a ha]
    rfl


private def digitRounds (digest : Node) (j : Nat) : Nat :=
  if h : j < 22 then remainingSteps digest ⟨j, h⟩ else 0

def roundsBefore (digest : Node) (c : Nat) : Nat :=
  ∑ j ∈ Finset.range c, digitRounds digest j

theorem roundsBefore_full (digest : Node) (accept : digitSum digest.1 digest.2 = TARGET_SUM) :
    roundsBefore digest 22 = 663 := by
  unfold roundsBefore
  rw [← Fin.sum_univ_eq_sum_range]
  have sumEq : (∑ j : Fin 22, digitRounds digest j.val) =
      ∑ j : Fin 22, remainingSteps digest j :=
    Finset.sum_congr rfl fun j _ => dif_pos j.isLt
  rw [sumEq]
  exact verify_steps_sum _ _ accept

private theorem nextCount (digest : Node) (c : Fin 22) :
    roundsBefore digest (c.val + 1) = roundsBefore digest c.val + remainingSteps digest c := by
  unfold roundsBefore
  rw [Finset.sum_range_succ]
  exact congrArg (fun n => (∑ j ∈ Finset.range c.val, digitRounds digest j) + n)
    (dif_pos c.isLt)

private def endW (c : Fin 22) (b : Bool) : Word :=
  if b then endPtr c.val + 8 else endPtr c.val

private theorem endW_nat (c : Fin 22) (b : Bool) :
    (endW c b).toNat = 0x2300 + 16 * c.val + (if b then 8 else 0) := by
  have hc := c.isLt
  cases b
  · exact Nat.mod_eq_of_lt (by omega)
  · change (BitVec.ofNat 64 (0x2300 + 16 * c.val) + BitVec.ofNat 64 8).toNat = _
    rw [ofNat64_add]
    exact Nat.mod_eq_of_lt (by omega)

private theorem endW_ne (j c : Fin 22) (b d : Bool)
    (h : j.val ≠ c.val ∨ b ≠ d) : endW j b ≠ endW c d := by
  intro eq
  have z := congrArg BitVec.toNat eq
  rw [endW_nat, endW_nat] at z
  cases b <;> cases d <;> simp at z h <;> omega

private theorem preservedNode (s t : MachineState) (p : Nat) (bound : p + 16 ≤ 0x2000)
    (mem : ∀ a : Word, a.toNat < 0x2000 → t.getMem a = s.getMem a) :
    nodeAt t (BitVec.ofNat 64 p) = nodeAt s (BitVec.ofNat 64 p) := by
  have lo : (BitVec.ofNat 64 p).toNat < 0x2000 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hi : (BitVec.ofNat 64 p + 8).toNat < 0x2000 := by
    change (BitVec.ofNat 64 p + BitVec.ofNat 64 8).toNat < _
    rw [ofNat64_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  exact Prod.ext (mem _ lo) (mem _ hi)

theorem digit_loop (answer : Tape) (i : Nat) (s : MachineState) (layer leaf ptr p : Nat)
    (tree : Word) (digest : Node) (entry : DigitCursor s layer leaf ptr tree digest 0)
    (hl : layer < 256) (hf : leaf < 256) (align : ptr % 8 = 0)
    (hp : p ≤ 22) (bound : ptr + 16 * p ≤ 0x2000) :
    let n := roundsBefore digest p
    ∃ k t, k ≤ 34 * p + 13 * n ∧ Trace image answer i s k (k + 129 * n) n n t ∧
      DigitCursor t layer leaf (ptr + 16 * p) tree digest p ∧
      (∀ a : Word, a.toNat < 0x2000 → t.getMem a = s.getMem a) ∧
      (∀ j : Fin 22, j.val < p →
        endNode t j = endOn answer (i + roundsBefore digest j.val) s layer leaf
          (ptr + 16 * j.val) tree digest j) := by
  induction p with
  | zero =>
      have no : roundsBefore digest 0 = 0 := Finset.sum_range_zero _
      simp only [no, Nat.mul_zero]
      exact ⟨0, s, by decide, .empty _ _, entry, fun _ _ => rfl,
        fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ p ih =>
      let ix : Fin 22 := ⟨p, by omega⟩
      obtain ⟨k, mid, stepBound, path, cursor, original, table⟩ := ih (by omega) (by omega)
      obtain ⟨k', t, hc, seg, next, mem⟩ := digit_trace answer (i + roundsBefore digest p) mid
        layer leaf (ptr + 16 * p) tree digest ix cursor hl hf (by omega) (by omega)
      let n := remainingSteps digest ix
      have count : roundsBefore digest (p + 1) = roundsBefore digest p + n := nextCount digest ix
      have total := path.trans seg
      have equal :
          endOn answer (i + roundsBefore digest p) mid layer leaf (ptr + 16 * p) tree digest ix =
          endOn answer (i + roundsBefore digest p) s layer leaf (ptr + 16 * p) tree digest ix := by
        unfold endOn
        rw [preservedNode s mid (ptr + 16 * p) (by omega) original]
      have effect (a : Word) (ha : a.toNat < 0x2000 ∨ 0x2220 ≤ a.toNat) :
          t.getMem a =
            if a = endW ix true then
              (endOn answer (i + roundsBefore digest p) s layer leaf (ptr + 16 * p) tree digest ix).2
            else if a = endW ix false then
              (endOn answer (i + roundsBefore digest p) s layer leaf (ptr + 16 * p) tree digest ix).1
            else mid.getMem a := by
        have h := mem a ha
        rw [equal] at h
        exact h
      refine ⟨k' + k, t, ?_, ?_, ?_, ?_, ?_⟩
      · change k' ≤ 34 + 13 * n at hc
        rw [count]
        omega
      · rw [count]
        change Trace image answer i s (k' + k)
          (k + 129 * roundsBefore digest p + (k' + 129 * n))
          (roundsBefore digest p + n) (roundsBefore digest p + n) t at total
        convert total using 1
        omega
      · rw [show ptr + 16 * (p + 1) = ptr + 16 * p + 16 by omega]
        exact next
      · intro a ha
        have ne (b : Bool) : a ≠ endW ix b := by
          intro eq
          rw [eq, endW_nat] at ha
          cases b <;> simp at ha <;> omega
        have read := effect a (Or.inl ha)
        rw [if_neg (ne true), if_neg (ne false)] at read
        exact read.trans (original a ha)
      · intro j hj
        have high (b : Bool) : 0x2220 ≤ (endW j b).toNat := by rw [endW_nat]; omega
        have r0 := effect (endW j false) (Or.inr (high false))
        have r1 := effect (endW j true) (Or.inr (high true))
        by_cases hit : j.val = p
        · have e : j = ix := Fin.ext hit
          subst j
          rw [if_neg (endW_ne _ _ _ _ (Or.inr (by decide))), if_pos rfl] at r0
          rw [if_pos rfl] at r1
          exact Prod.ext r0 r1
        · have ne (b d : Bool) : endW j b ≠ endW ix d := endW_ne j ix b d (Or.inl hit)
          rw [if_neg (ne false true), if_neg (ne false false)] at r0
          rw [if_neg (ne true true), if_neg (ne true false)] at r1
          exact (Prod.ext r0 r1).trans (table j (by omega))

end Wots

end ShrincsGolfCandidate.V1.VerifyClimb
