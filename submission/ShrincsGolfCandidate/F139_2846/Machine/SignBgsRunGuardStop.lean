import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTreeSetup

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardStop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (treeStack digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTreeSetup (capBase)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots (digitWord)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignDecodeHMsgDigit (digitAddr)

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

def round (last : Bool) : Fin 12 := if last then 11 else 5

private def capPointer (b : Bool) : Word :=
  capBase (round b) + BitVec.ofNat 64 (rowDepth (round b).val)

private def leafBase (b : Bool) : Word := digest + BitVec.ofNat 64 (round b).val

private def digitPointer (b : Bool) : Word := digitAddr (round b).val (rowDepth (round b).val)

private def init (p value : Word) : SymState :=
  let regs := ((RegFile.init.set .x2 (.c treeStack)).set .x20 (.c 0x1180#64)).set .x9 (.c 139#64)
  { regs := regs, mem := [(⟨none, p⟩, .c value)], obl := [] }

private theorem init_eq (s : MachineState) (pc p v : Word)
    (hpc : s.pc = pc) (hsp : s.getReg .x2 = treeStack)
    (hans : s.getReg .x20 = 0x1180#64) (hradix : s.getReg .x9 = 139#64)
    (hm : s.getMem p = v) : (init p v).toState s pc = s := by
  refine MachineState.ext' ?_ ?_ rfl hpc.symm rfl rfl rfl rfl
  · funext r
    cases r <;> first | rfl | exact hsp.symm | exact hans.symm | exact hradix.symm
  · funext a
    change (if a = p then v else s.getMem a) = s.getMem a
    by_cases h : a = p <;> simp [h, hm]

private theorem init_mem (s : MachineState) (p v a : Word) (hm : s.getMem p = v) :
    memEval s [(⟨none, p⟩, .c v)] a = s.getMem a := by
  change (if a = p then v else s.getMem a) = s.getMem a
  by_cases h : a = p <;> simp [h, hm]

shrincs_block cap5 := symRunAux {} sign_block_2ce4 0x2ce4#64 17
  (init 0xfff1c0#64 (capPointer false))
shrincs_block cap11 := symRunAux {} sign_block_2ce4 0x2ce4#64 17
  (init 0xfff1c0#64 (capPointer true))
shrincs_block leaf5 := symRunAux {} sign_block_2d24 0x2d24#64 5
  (init 0xfff1b8#64 (leafBase false))
shrincs_block leaf11 := symRunAux {} sign_block_2d24 0x2d24#64 5
  (init 0xfff1b8#64 (leafBase true))
shrincs_block digit5 := symRunAux {} sign_block_2d34 0x2d34#64 4
  (init 0xfff188#64 (digitPointer false))
shrincs_block digit11 := symRunAux {} sign_block_2d34 0x2d34#64 4
  (init 0xfff188#64 (digitPointer true))

private def capResult : Bool → Result | false => cap5.res | true => cap11.res
private def leafResult : Bool → Result | false => leaf5.res | true => leaf11.res
private def digitResult : Bool → Result | false => digit5.res | true => digit11.res

private theorem capCert (b : Bool) :
    symRunAux {} sign_block_2ce4 0x2ce4#64 17 (init 0xfff1c0#64 (capPointer b)) =
      some (capResult b) := by cases b; exact cap5; exact cap11

private theorem leafCert (b : Bool) :
    symRunAux {} sign_block_2d24 0x2d24#64 5 (init 0xfff1b8#64 (leafBase b)) =
      some (leafResult b) := by cases b; exact leaf5; exact leaf11

private theorem digitCert (b : Bool) :
    symRunAux {} sign_block_2d34 0x2d34#64 4 (init 0xfff188#64 (digitPointer b)) =
      some (digitResult b) := by cases b; exact digit5; exact digit11

abbrev clobbers : List Reg := [.x2, .x9, .x10, .x11, .x12, .x13, .x14, .x20, .x23, .x24]

private theorem byteExtend (n : Nat) (hn : n < 256) :
    (BitVec.ofNat 8 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem ofNat_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    simpa only [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] using hn
  · intro h
    rw [h]

structure Inputs (s : MachineState) (b : Bool) (o selected i leaf cap digit : Nat)
    (a : BitVec 256) : Prop where
  pc : s.pc = 0x2ce4#64
  stack : s.getReg .x2 = treeStack
  answerPtr : s.getReg .x20 = 0x1180#64
  radix : s.getReg .x9 = 139#64
  answer : AnswerAt s a
  capPtr : s.getMem 0xfff1c0#64 = capPointer b
  capByte : s.getByte (capPointer b) = BitVec.ofNat 8 cap
  owner : s.getMem 0xfff1f0#64 = BitVec.ofNat 64 o
  selectedOwner : s.getMem 0xfff1e0#64 = BitVec.ofNat 64 selected
  counter : s.getReg .x19 = BitVec.ofNat 64 i
  leafPtr : s.getMem 0xfff1b8#64 = leafBase b
  leafByte : s.getByte (leafBase b + 24#64) = BitVec.ofNat 8 leaf
  digitPtr : s.getMem 0xfff188#64 = digitPointer b
  digitByte : s.getByte (digitPointer b) = BitVec.ofNat 8 digit

structure Prepared (s t : MachineState) (cap stop : Nat) (a : BitVec 256) : Prop where
  pc : t.pc = 0x2d40#64
  stack : t.getReg .x2 = treeStack
  answerPtr : t.getReg .x20 = 0x1180#64
  capReg : t.getReg .x23 = BitVec.ofNat 64 cap
  stopReg : t.getReg .x24 = BitVec.ofNat 64 stop
  digitReg : t.getReg .x10 = digitWord (a.extractLsb' 128 64) (a.extractLsb' 192 64)
  regs : RegsPreserved clobbers s t
  mem : ∀ a, t.getMem a = s.getMem a

/-- Select the guard stop at the decoded digit only when both the owner and
the leaf match. The other paths continue to the full cap. -/
theorem prepare_stop (s : MachineState) (b : Bool) (o selected i leaf cap digit : Nat)
    (a : BitVec 256) (ho : o < 256) (hso : selected < 256) (hi : i < 16) (hl : leaf < 16)
    (hd : digit ≤ cap) (hc : cap ≤ 12) (h : Inputs s b o selected i leaf cap digit a) :
    ∃ t n c, Steps signImage s n c t ∧ n ≤ 23 ∧ c ≤ 32 ∧
      Prepared s t cap (cap - if o = selected ∧ i = leaf then digit else 0) a := by
  let u := (capResult b).toState s
  have h₁ := (symRunAux_sound {} signImage s sign_block_2ce4 0x2ce4#64 17
    (init 0xfff1c0#64 (capPointer b)) (capResult b) (capCert b) codeAt_sign_block_2ce4
    (by cases b <;> simp [capResult, cap5.res, cap11.res])).1
  rw [init_eq s _ _ _ h.pc h.stack h.answerPtr h.radix h.capPtr] at h₁
  have hs₁ : Steps signImage s 16 25 u := by cases b <;> exact h₁
  have huPc : u.pc = if o = selected then 0x2d24#64 else 0x2d40#64 := by
    have he : BitVec.ofNat 64 o = BitVec.ofNat 64 selected ↔ o = selected :=
      ofNat_eq (by omega) (by omega)
    cases b <;>
      simp [u, capResult, cap5.res, cap11.res, Result.toState_pc, E.eval, CmpOp.eval,
        h.owner, h.selectedOwner, he]
  have huReg : RegsPreserved clobbers s u := by
    cases b <;> exact Base.SymState.regsPreserved rfl s _
  have huMem : ∀ k, u.getMem k = s.getMem k := by
    intro k
    cases b <;> exact init_mem s 0xfff1c0#64 _ k h.capPtr
  have huSp : u.getReg .x2 = treeStack := by cases b <;> rfl
  have huAnsPtr : u.getReg .x20 = 0x1180#64 := by cases b <;> rfl
  have huRadix : u.getReg .x9 = 139#64 := by cases b <;> rfl
  have huCap : u.getReg .x23 = BitVec.ofNat 64 cap := by
    have he : u.getReg .x23 = (s.getByte (capPointer b)).zeroExtend 64 := by cases b <;> rfl
    rw [he, h.capByte, byteExtend cap (by omega)]
  have huStop : u.getReg .x24 = BitVec.ofNat 64 cap := by
    have he : u.getReg .x24 = u.getReg .x23 := by cases b <;> rfl
    rw [he, huCap]
  have huDigit : u.getReg .x10 = digitWord (a.extractLsb' 128 64) (a.extractLsb' 192 64) := by
    obtain ⟨_, _, ha2, ha3⟩ := h.answer
    cases b <;>
      simp [u, capResult, cap5.res, cap11.res, Result.toState_getReg, RegFile.get, E.eval,
        BinOp.eval, ha2, ha3, digitWord, show ∀ w : Word, rv64_remu w 139#64 = w % 139#64 from fun _ => rfl]
  by_cases how : o = selected
  · rw [if_pos how] at huPc
    let v := (leafResult b).toState u
    have huPtr := (huMem _).trans h.leafPtr
    have h₂ := (symRunAux_sound {} signImage u sign_block_2d24 0x2d24#64 5
      (init 0xfff1b8#64 (leafBase b)) (leafResult b) (leafCert b) codeAt_sign_block_2d24
      (by cases b <;> simp [leafResult, leaf5.res, leaf11.res])).1
    rw [init_eq u _ _ _ huPc huSp huAnsPtr huRadix huPtr] at h₂
    have hs₂ : Steps signImage u 4 4 v := by cases b <;> exact h₂
    have hvMem : ∀ k, v.getMem k = u.getMem k := by
      intro k
      cases b <;> exact init_mem u 0xfff1b8#64 _ k huPtr
    have hvReg : RegsPreserved clobbers u v := by
      cases b <;> exact Base.SymState.regsPreserved rfl u _
    have hvLeaf : v.getReg .x11 = BitVec.ofNat 64 leaf := by
      have he : v.getReg .x11 = (u.getByte (leafBase b + 24#64)).zeroExtend 64 := by cases b <;> rfl
      have hb : u.getByte (leafBase b + 24#64) = s.getByte (leafBase b + 24#64) := by
        simp only [MachineState.getByte, huMem]
      rw [he, hb, h.leafByte, byteExtend leaf (by omega)]
    have hvPc : v.pc = if i = leaf then 0x2d34#64 else 0x2d40#64 := by
      have he : v.pc = if u.getReg .x19 = v.getReg .x11 then 0x2d34#64 else 0x2d40#64 := by
        cases b <;> simp [v, leafResult, leaf5.res, leaf11.res, Result.toState_pc,
          Result.toState_getReg, RegFile.get, E.eval, CmpOp.eval] <;> split <;> simp_all
      simp only [he, huReg .x19 (by decide), h.counter, hvLeaf,
        ofNat_eq (by omega : i < 2^64) (by omega : leaf < 2^64)]
    have hvSp : v.getReg .x2 = treeStack := by cases b <;> rfl
    have hvAnsPtr : v.getReg .x20 = 0x1180#64 := by cases b <;> rfl
    have hvRadix : v.getReg .x9 = 139#64 := by cases b <;> rfl
    have hvCap : v.getReg .x23 = BitVec.ofNat 64 cap := by cases b <;> exact huCap
    have hvStop : v.getReg .x24 = BitVec.ofNat 64 cap := by cases b <;> exact huCap
    have hvDigit : v.getReg .x10 = digitWord (a.extractLsb' 128 64) (a.extractLsb' 192 64) := by cases b <;> exact huDigit
    have huvReg := huReg.trans hvReg (fun _ x => x) (fun _ x => x)
    have huvMem (k : Word) := (hvMem k).trans (huMem k)
    by_cases hlf : i = leaf
    · rw [if_pos hlf] at hvPc
      let t := (digitResult b).toState v
      have hvPtr := (huvMem _).trans h.digitPtr
      have h₃ := (symRunAux_sound {} signImage v sign_block_2d34 0x2d34#64 4
        (init 0xfff188#64 (digitPointer b)) (digitResult b) (digitCert b) codeAt_sign_block_2d34
        (by cases b <;> simp [digitResult, digit5.res, digit11.res])).1
      rw [init_eq v _ _ _ hvPc hvSp hvAnsPtr hvRadix hvPtr] at h₃
      have hs₃ : Steps signImage v 3 3 t := by cases b <;> exact h₃
      have hp : t.pc = 0x2d40#64 := by cases b <;> rfl
      have htStop : t.getReg .x24 = BitVec.ofNat 64 (cap - digit) := by
        have he : t.getReg .x24 = v.getReg .x23 - (v.getByte (digitPointer b)).zeroExtend 64 := by
          cases b <;> rfl
        have hb : v.getByte (digitPointer b) = s.getByte (digitPointer b) := by
          simp only [MachineState.getByte, huvMem]
        rw [he, hvCap, hb, h.digitByte, byteExtend digit (by omega), bv_ofNat_sub hd (by omega)]
      have htReg : RegsPreserved clobbers v t := by
        cases b <;> exact Base.SymState.regsPreserved rfl v _
      have htMem (k : Word) : t.getMem k = v.getMem k := by
        cases b <;> exact init_mem v 0xfff188#64 _ k hvPtr
      simp only [how, hlf, and_self, if_true]
      exact ⟨t, 23, 32, (hs₁.trans hs₂).trans hs₃, le_rfl, le_rfl,
        ⟨hp, by cases b <;> rfl, by cases b <;> rfl, by cases b <;> exact hvCap,
          htStop, by cases b <;> exact hvDigit, huvReg.trans htReg (fun _ x => x) (fun _ x => x),
          fun k => (htMem k).trans (huvMem k)⟩⟩
    · rw [if_neg hlf] at hvPc
      simp only [how, true_and, if_neg hlf, Nat.sub_zero]
      exact ⟨v, 20, 29, hs₁.trans hs₂, by decide, by decide,
        ⟨hvPc, hvSp, hvAnsPtr, hvCap, hvStop, hvDigit, huvReg, huvMem⟩⟩
  · rw [if_neg how] at huPc
    simp only [how, false_and, if_false, Nat.sub_zero]
    exact ⟨u, 16, 25, hs₁, by decide, by decide,
      ⟨huPc, huSp, huAnsPtr, huCap, huStop, huDigit, huReg, huMem⟩⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardStop
