import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsTopLevel
import ShrincsGolfCandidate.F139_2846.Machine.VerifyBgsIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsTopLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub (reg_mem_of_subset)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsTop (stack)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open private topRequest from ShrincsGolfCandidate.F139_2846.Machine.VerifyBgsIdeal

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

private def head (j : Nat) : Word := 0x314#64 - BitVec.ofNat 64 (256 * j)
private def ptr (j : Nat) : Word := BitVec.ofNat 64 (0x2ce0 + 16 * j)
private def nextPC (j : Nat) : Word := if j = 4 then 0x2298#64 else 0x221c#64

private def merkleAddr (j : Fin 4) : Word := WireSlots.merkleAddr (j.castLE (by decide : 4 ≤ 36))

private theorem head_eq (j : Fin 4) : head j.val = VerifyAccBgsTopLevel.headerBase j := by
  fin_cases j <;> decide

private theorem ptr_eq (j : Fin 4) : ptr j.val = merkleAddr j + 8#64 := by
  fin_cases j <;> decide

private theorem head_next (j : Fin 4) :
    head j.val + 18446744073709551360#64 = head (j.val + 1) := by
  fin_cases j <;> decide

private theorem ptr_next (j : Fin 4) : ptr j.val + 16#64 = ptr (j.val + 1) := by
  fin_cases j <;> decide

structure At (s : MachineState) (j i : Nat) (tree : Word) : Prop where
  pc_eq : s.pc = nextPC j
  sp : s.getReg .x2 = stack
  base : s.getReg .x8 = 0x1000#64
  index : s.getReg .x9 = BitVec.ofNat 64 i
  header : s.getReg .x18 = head j
  sibling : s.getReg .x19 = ptr j
  limit : s.getReg .x20 = -236#64
  radix : s.getReg .x21 = 139#64
  decoded : s.getReg .x23 = VerifyBgsEntry.decoded
  pos : s.getMem VerifyBgsEntry.decoded = tree
  mask : s.getMem (stack + 96#64) = 0x00ffffffffffffff#64

def SiblingsAt (s : MachineState) (siblings : Fin 4 → NodeM) : Prop :=
  ∀ j, s.getMem (merkleAddr j) = (packNodeM (siblings j)).1 ∧
    s.getMem (merkleAddr j + 8#64) = (packNodeM (siblings j)).2

shrincs_block setup := symRun {} verify_block_2200 0x2200#64 8
shrincs_block advance := symRun {} verify_block_2288 0x2288#64 5

private theorem setup_loop (s : MachineState) (i : Nat) (tree : Word)
    (hpc : s.pc = 0x2200#64) (hsp : s.getReg .x2 = stack)
    (hidx : s.getReg .x9 = BitVec.ofNat 64 i)
    (hd : s.getReg .x23 = VerifyBgsEntry.decoded)
    (hpos : s.getMem VerifyBgsEntry.decoded = tree)
    (hm : s.getMem (stack + 96#64) = 0x00ffffffffffffff#64) :
    ∃ t, Steps verifyImage s 7 7 t ∧ At t 0 i tree ∧ t.mem = s.mem := by
  have hs := symRun_sound setup codeAt_verify_block_2200 s hpc (by simp [Result.obligs, setup.res, Oblig.all])
  exact ⟨setup.res.toState s, hs, ⟨rfl, hsp, rfl, hidx, rfl, rfl, rfl, rfl, hd, hpos, hm⟩, rfl⟩

private theorem advance_loop (s t : MachineState) (j : Fin 4) (i : Nat) (tree : Word)
    (h : At s j.val i tree) (hpc : t.pc = 0x2288#64)
    (hi : t.getReg .x22 = BitVec.ofNat 64 (i / 2))
    (hf : MemEqOutside VerifyAccBgsTopLevel.ranges s t)
    (hr : RegsPreserved VerifyAccBgsTopLevel.clobbers s t) :
    ∃ v, Steps verifyImage t 4 4 v ∧ At v (j.val + 1) (i / 2) tree ∧ v.mem = t.mem := by
  let v := advance.res.toState t
  have hs := symRun_sound advance codeAt_verify_block_2288 t hpc (by simp [Result.obligs, advance.res, Oblig.all])
  have he : t.getReg .x18 = head j.val := (hr .x18 (by decide)).trans h.header
  have hl : t.getReg .x20 = -236#64 := (hr .x20 (by decide)).trans h.limit
  have hp : t.getReg .x19 = ptr j.val := (hr .x19 (by decide)).trans h.sibling
  refine ⟨v, hs, ⟨?_, (hr .x2 (by decide)).trans h.sp, (hr .x8 (by decide)).trans h.base,
    hi, ?_, ?_, hl, (hr .x21 (by decide)).trans h.radix, (hr .x23 (by decide)).trans h.decoded,
    (hf _ (by decide)).trans h.pos, (hf _ (by decide)).trans h.mask⟩, rfl⟩
  · simp only [v, Result.toState_pc, advance.res, E.eval, CmpOp.eval, BinOp.eval, he, hl]
    fin_cases j <;> decide
  · change t.getReg .x18 + 18446744073709551360#64 = _
    rw [he, head_next]
  · change t.getReg .x19 + 16#64 = _
    rw [hp, ptr_next]

private def climb (tree : Word) (siblings : Fin 4 → NodeM) :
    Nat → Nat → Nat → BitVec 256 → OracleComp HashSpec (BitVec 256)
  | 0, _, _, a => pure a
  | n + 1, j, i, a => if hj : j < 4 then do
      let p := ordered (i / 2) (loNodeM a) (siblings ⟨j, hj⟩)
      let b ← qQuery (reqBgsTopMerge (3 - j) (i / 4) tree p.1 p.2)
      climb tree siblings n (j + 1) (i / 2) b
    else pure a

private theorem loop (n j i : Nat) (s : MachineState) (a : BitVec 256) (tree : Word)
    (siblings : Fin 4 → NodeM) (hEnd : j + n = 4) (hi : i < 32)
    (h : At s j i tree) (ha : AnswerAt s a) (hs : SiblingsAt s siblings) :
    SimRun verifyImage s (climb tree siblings n j i a) (51 * n) (fun t b c =>
      t.pc = 0x2298#64 ∧ AnswerAt t b ∧ t.getReg .x2 = stack ∧
      MemEqOutside VerifyAccBgsTopLevel.ranges s t ∧
      c.cycles ≤ 189 * n ∧ c.blocks = n ∧ c.calls = n) := by
  induction n generalizing j i s a with
  | zero =>
    have hj : j = 4 := by omega
    subst j
    refine (SimRun.of_steps_val a (Steps.refl s)).conseq le_rfl ?_
    rintro t b c ⟨rfl, rfl, rfl⟩ _
    exact ⟨h.pc_eq, ha, h.sp, MemEqOutside.refl _ _, le_rfl, rfl, rfl⟩
  | succ n ih =>
    have hj : j < 4 := by omega
    let k : Fin 4 := ⟨j, hj⟩
    have hpc : s.pc = 0x221c#64 := by
      simpa [nextPC, Nat.ne_of_lt hj] using h.pc_eq
    let q := ordered (i / 2) (loNodeM a) (siblings k)
    let request := reqBgsTopMerge (3 - j) (i / 4) tree q.1 q.2
    have hMerge := VerifyAccBgsTopLevel.merge s ⟨i, hi⟩ k tree a (siblings k)
      hpc h.sp h.base h.radix h.decoded h.pos h.mask h.index
      (h.header.trans (head_eq k)) (h.sibling.trans (ptr_eq k)) ha (hs k).1 (hs k).2
    have hStep : SimRun verifyImage s (qQuery request) 51 (fun t b c =>
        At t (j + 1) (i / 2) tree ∧ AnswerAt t b ∧ MemEqOutside VerifyAccBgsTopLevel.ranges s t ∧
        c.cycles ≤ 189 ∧ c.blocks = 1 ∧ c.calls = 1) := by
      refine hMerge.then_steps_var (M := 4) ?_
      rintro t b c ⟨htPc, htAns, htIndex, htMem, htReg, hc, hb, hCalls⟩ _
      obtain ⟨v, hv, hvAt, hvMem⟩ := advance_loop s t k i tree h htPc htIndex htMem htReg
      have hAns : AnswerAt v b := by simpa only [AnswerAt, MachineState.getMem, hvMem] using htAns
      exact ⟨4, 4, v, le_rfl, hv, hvAt, hAns,
        fun p hp => (congrFun hvMem p).trans (htMem p hp),
        by simp [ExecCost.add]; omega, by simpa [ExecCost.add], by simpa [ExecCost.add]⟩
    have ht := hStep.bind (ideal₂ := fun b => climb tree siblings n (j + 1) (i / 2) b)
      (m₂ := 51 * n) (by
        rintro t b c ⟨ht, htAns, htMem, _, _, _⟩ _
        apply ih (j + 1) (i / 2) t b (by omega) (by omega) ht htAns
        intro k
        exact ⟨(htMem _ (by fin_cases k <;> decide)).trans (hs k).1,
          (htMem _ (by fin_cases k <;> decide)).trans (hs k).2⟩)
    simp only [climb, dif_pos hj]
    refine ht.conseq (by omega) ?_
    rintro v b c ⟨t, x, c₁, c₂, ⟨_, _, htMem, hc₁, hb₁, hcall₁⟩, _,
      ⟨hvPc, hvAns, hvSp, hvMem, hc₂, hb₂, hcall₂⟩, _, rfl⟩ _
    refine ⟨hvPc, hvAns, hvSp, htMem.trans hvMem, ?_, ?_, ?_⟩ <;> simp only [ExecCost.add] <;> omega

private theorem top_eq (tree : Word) (u : Fin 32) (sibling0 : NodeC) (siblings : Fin 4 → NodeM)
    (leaf : NodeC) :
    VerifyBgsIdeal.top tree u sibling0 siblings leaf =
      let p := ordered u.val leaf sibling0
      qQuery (reqBgsTopMerge4 (u.val / 2) tree p.1 p.2) >>= climb tree siblings 4 0 u.val := by
  simp [VerifyBgsIdeal.top, topRequest, climb, Nat.div_div_eq_div_mul]

/-- Refine all five top-tree merges from the final BGS round to the epilogue. -/
theorem top (s : MachineState) (u : Fin 32) (tree : Word) (cur sib : NodeC)
    (siblings : Fin 4 → NodeM)
    (hpc : s.pc = 0x21a8#64) (hsp : s.getReg .x2 = stack)
    (hptr : s.getMem (stack + 88#64) = VerifyBgsEntry.decoded)
    (hpos : s.getMem VerifyBgsEntry.decoded = tree)
    (hmask : s.getMem (stack + 96#64) = 0x00ffffffffffffff#64)
    (hu : (s.getWord32 (VerifyBgsEntry.decoded + 8#64)).signExtend 64 = BitVec.ofNat 64 u.val)
    (hSib : SiblingsAt s siblings)
    (hsib : KeygenChainStep.SlotAt s (WireSlots.chainAddr 49) sib)
    (h0 : s.getReg .x27 = (NodeSlots.chainSlot cur).1)
    (h1 : s.getReg .x23 = (NodeSlots.chainSlot cur).2.1)
    (h2 : s.getReg .x24 = (NodeSlots.chainSlot cur).2.2) :
    SimRun verifyImage s (VerifyBgsIdeal.top tree u sib siblings cur) 271 (fun t a c =>
      t.pc = 0x2298#64 ∧ AnswerAt t a ∧ t.getReg .x2 = stack ∧
      MemEqOutside VerifyAccBgsTop.firstRanges s t ∧
      c.cycles ≤ 952 ∧ c.blocks = 5 ∧ c.calls = 5) := by
  rw [top_eq]
  have hFirst := VerifyAccBgsTop.first s u tree cur sib hpc hsp hptr hpos hu hsib h0 h1 h2
  have hSetup := hFirst.then_steps_var (M := 7) (Q := fun t a c =>
      At t 0 u.val tree ∧ AnswerAt t a ∧ MemEqOutside VerifyAccBgsTop.firstRanges s t ∧
      c.cycles ≤ 196 ∧ c.blocks = 1 ∧ c.calls = 1) (by
    rintro t a c ⟨htPc, htAns, htIndex, htDecoded, htSp, htMem, _, hcyc, hb, hCalls⟩ _
    obtain ⟨v, hstep, hv, hmem⟩ := setup_loop t u.val tree htPc htSp htIndex htDecoded
      ((htMem _ (by decide)).trans hpos) ((htMem _ (by decide)).trans hmask)
    refine ⟨7, 7, v, le_rfl, hstep, hv, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [AnswerAt, MachineState.getMem, hmem] using htAns
    · exact fun p hp => (congrFun hmem p).trans (htMem p hp)
    · simp [ExecCost.add]; omega
    · simpa [ExecCost.add]
    · simpa [ExecCost.add])
  have hTop := hSetup.bind (ideal₂ := climb tree siblings 4 0 u.val) (m₂ := 204) (by
    rintro t a c ⟨htAt, htAns, htMem, _, _, _⟩ _
    apply loop 4 0 u.val t a tree siblings rfl u.isLt htAt htAns
    intro k
    exact ⟨(htMem _ (by fin_cases k <;> decide)).trans (hSib k).1,
      (htMem _ (by fin_cases k <;> decide)).trans (hSib k).2⟩)
  refine hTop.conseq le_rfl ?_
  rintro t a c ⟨v, b, c₁, c₂, ⟨_, _, hvMem, hvCyc, hb₁, hc₁⟩, _,
    ⟨htPc, htAns, htSp, htMem, htCyc, hb₂, hc₂⟩, _, rfl⟩ _
  have htFrame : MemEqOutside VerifyAccBgsTop.firstRanges v t := htMem.mono (by
    intro p hp r hr
    exact hp r (List.mem_append.mpr (Or.inr hr)))
  exact ⟨htPc, htAns, htSp, hvMem.trans htFrame, by simp only [ExecCost.add]; omega,
    by simp [ExecCost.add, hb₁, hb₂], by simp [ExecCost.add, hc₁, hc₂]⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsTopLoop
