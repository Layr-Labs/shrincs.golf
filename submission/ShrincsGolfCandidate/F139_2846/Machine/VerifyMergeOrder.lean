import ShrincsGolfCandidate.F139_2846.Machine.VerifyMergeChain
import ShrincsGolfCandidate.F139_2846.Machine.CommonHelpers

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyMergeOrder

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def Separate (p q : Word) : Prop :=
  p.toNat + 24 ≤ q.toNat ∨ q.toNat + 24 ≤ p.toNat

abbrev slotRanges (p q : Word) : List (Nat × Nat) :=
  [(p.toNat, p.toNat + 24), (q.toNat, q.toNat + 24)]

private theorem slotNat (p : Word) (hp : SlotValid p) (j : Fin 3) :
    (p + BitVec.ofNat 64 (8 * j.val)).toNat = p.toNat + 8 * j.val := by
  have hb := hp.2.2
  have hj := j.isLt
  have hm : MEMORY_BYTES < 2 ^ 64 := by decide
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem slotValid (p : Word) (hp : SlotValid p) (j : Fin 3) :
    accessValid (p + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  have hj := j.isLt
  have ⟨_, hal, hb⟩ := hp
  apply accessValid_of_nat <;> rw [slotNat p hp j] <;> omega

private theorem separateWord (p q : Word) (hp : SlotValid p) (hq : SlotValid q)
    (hsep : Separate p q) (i j : Fin 3) :
    p + BitVec.ofNat 64 (8 * i.val) ≠ q + BitVec.ofNat 64 (8 * j.val) := by
  intro he
  have hn := congrArg BitVec.toNat he
  rw [slotNat p hp i, slotNat q hq j] at hn
  have hi := i.isLt
  have hj := j.isLt
  unfold Separate at hsep
  omega

private theorem addrNe (p : Word) (a b : Word) (hn : a ≠ b) : p + a ≠ p + b :=
  fun he => hn (word_add_cancel_left he)

shrincs_block branch := symRun {} verify_block_2a08 0x2a08#64 2
shrincs_block exchange := symRun { noAlias := true } verify_block_2a0c 0x2a0c#64 13

private theorem swap (s : MachineState) (p q : Word) (left right : NodeC)
    (hpc : s.pc = 0x2a0c#64)
    (hp : SlotValid p) (hq : SlotValid q) (hsep : Separate p q)
    (hP : s.getReg .x12 = p) (hQ : s.getReg .x13 = q)
    (hleft : SlotAt s p left) (hright : SlotAt s q right) :
    ∃ t, Steps verifyImage s 12 12 t ∧ t.pc = 0x2a3c#64 ∧ SlotAt t p right ∧ SlotAt t q left ∧
      RegsPreserved [.x14, .x15, .x16, .x17] s t ∧ MemEqOutside (slotRanges p q) s t := by
  let t := exchange.res.toState s
  have hl0 : accessValid p 8 = true := by simpa using slotValid p hp 0
  have hl1 : accessValid (p + 8#64) 8 = true := slotValid p hp 1
  have hl2 : accessValid (p + 16#64) 8 = true := slotValid p hp 2
  have hr0 : accessValid q 8 = true := by simpa using slotValid q hq 0
  have hr1 : accessValid (q + 8#64) 8 = true := slotValid q hq 1
  have hr2 : accessValid (q + 16#64) 8 = true := slotValid q hq 2
  have hSep (a b : Fin 3) := separateWord p q hp hq hsep a b
  have hn00 : p ≠ q := by simpa using hSep 0 0
  have hn01 : p ≠ q + 8#64 := by simpa using hSep 0 1
  have hn02 : p ≠ q + 16#64 := by simpa using hSep 0 2
  have hn10 : p + 8#64 ≠ q := by simpa using hSep 1 0
  have hn11 : p + 8#64 ≠ q + 8#64 := hSep 1 1
  have hn12 : p + 8#64 ≠ q + 16#64 := hSep 1 2
  have hn20 : p + 16#64 ≠ q := by simpa using hSep 2 0
  have hn21 : p + 16#64 ≠ q + 8#64 := hSep 2 1
  have hn22 : p + 16#64 ≠ q + 16#64 := hSep 2 2
  have hp0 : p ≠ p + 8#64 := by simpa using addrNe p 0#64 8#64 (by decide)
  have hp1 : p ≠ p + 16#64 := by simpa using addrNe p 0#64 16#64 (by decide)
  have hp2 := addrNe p 8#64 16#64 (by decide)
  have hq0 : q ≠ q + 8#64 := by simpa using addrNe q 0#64 8#64 (by decide)
  have hq1 : q ≠ q + 16#64 := by simpa using addrNe q 0#64 16#64 (by decide)
  have hq2 := addrNe q 8#64 16#64 (by decide)
  have ho : exchange.res.obligs s := by
    simp [Result.obligs, exchange.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, hP, hQ, hl0, hl1, hl2,
      hr0, hr1, hr2, hn00, hn01, hn02, hn10, hn11, hn12, hn20, hn21, hn22, hp0, hp1, hp2,
      hq0, hq1, hq2, Ne.symm hn10, Ne.symm hn20, Ne.symm hn21]
  have hs := symRun_sound exchange codeAt_verify_block_2a0c s hpc ho
  obtain ⟨h0, h1, h2⟩ := hleft
  obtain ⟨h3, h4, h5⟩ := hright
  refine ⟨t, hs, rfl, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    SymState.regsPreserved (st := exchange.res.st) rfl s _, ?_⟩
  all_goals
    try simp [t, exchange.res, memEval, Addr.eval, E.eval, BinOp.eval, hP, hQ, h0, h1, h2, h3, h4, h5,
      hn00, hn01, hn02, hn10, hn11, hn12, hn20, hn21, hn22, hp0, hp1, hp2, hq0, hq1, hq2,
      Ne.symm hn00, Ne.symm hn01, Ne.symm hn02, Ne.symm hn10, Ne.symm hn11, Ne.symm hn12,
      Ne.symm hn20, Ne.symm hn21, Ne.symm hn22, Ne.symm hp0, Ne.symm hp1, Ne.symm hp2,
      Ne.symm hq0, Ne.symm hq1, Ne.symm hq2]
  apply SymState.memEqOutside
  simp only [exchange.res, List.mem_cons, List.not_mem_nil, or_false]
  intro kv hk a ha
  have hOutP := ha (p.toNat, p.toNat + 24) (by simp [slotRanges])
  have hOutQ := ha (q.toNat, q.toNat + 24) (by simp [slotRanges])
  have frame (b : Word) (hb : SlotValid b) (j : Fin 3) (hout : a.toNat < b.toNat ∨ b.toNat + 24 ≤ a.toNat) :
      a ≠ b + BitVec.ofNat 64 (8 * j.val) := by
    intro he
    rw [he, slotNat b hb j] at hout
    have := j.isLt
    omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, hP, hQ]
  · exact frame q hq 2 hOutQ
  · exact frame q hq 1 hOutQ
  · simpa using frame q hq 0 hOutQ
  · simpa using frame p hp 0 hOutP
  · exact frame p hp 1 hOutP
  · exact frame p hp 2 hOutP

/-- Order the two verification stack slots according to the low address bit. -/
theorem order (s : MachineState) (p q : Word) (left right : NodeC) (flip : Bool)
    (hpc : s.pc = verify_pc_merge_c)
    (hp : SlotValid p) (hq : SlotValid q) (hsep : Separate p q)
    (hP : s.getReg .x12 = p) (hQ : s.getReg .x13 = q)
    (hleft : SlotAt s p left) (hright : SlotAt s q right)
    (hSide : s.getReg .x14 = (if flip then 1#64 else 0#64)) :
    ∃ t, Steps verifyImage s (if flip then 13 else 1) (if flip then 13 else 1) t ∧
      t.pc = 0x2a3c#64 ∧ SlotAt t p (if flip then right else left) ∧
      SlotAt t q (if flip then left else right) ∧
      RegsPreserved [.x14, .x15, .x16, .x17] s t ∧ MemEqOutside (slotRanges p q) s t := by
  let u := branch.res.toState s
  have ho : branch.res.obligs s := by simp [Result.obligs, branch.res, Oblig.all]
  have hsu := symRun_sound branch codeAt_verify_block_2a08 s hpc ho
  have huPc : u.pc = (if flip then 0x2a0c#64 else 0x2a3c#64) := by
    cases flip <;> simp [u, branch.res, E.eval, CmpOp.eval, hSide] <;> rfl
  have hRu : RegsPreserved [.x14, .x15, .x16, .x17] s u :=
    SymState.regsPreserved (st := branch.res.st) rfl s _
  cases flip
  · exact ⟨u, hsu, huPc, hleft, hright, hRu, fun _ _ => rfl⟩
  · obtain ⟨v, huv, hvPc, hvL, hvR, hvReg, hvMem⟩ := swap u p q left right huPc hp hq hsep
      ((hRu _ (by decide)).trans hP) ((hRu _ (by decide)).trans hQ) hleft hright
    exact ⟨v, hsu.trans huv, hvPc, hvL, hvR,
      hRu.trans hvReg (fun _ h => h) (fun _ h => h), fun a ha => (hvMem a ha)⟩

/-- Run the verifier's side-dependent chain-node merge through its HASH and return. -/
theorem merge (s : MachineState) (p q header tree : Word) (cur sib : NodeC) (flip : Bool)
    (hpc : s.pc = verify_pc_merge_c)
    (hp : SlotValid p) (hq : SlotValid q) (hsep : Separate p q)
    (hP : s.getReg .x12 = p) (hQ : s.getReg .x13 = q)
    (hcur : SlotAt s p cur) (hsib : SlotAt s q sib)
    (hHeader : s.getReg .x10 = header) (hTree : s.getReg .x11 = tree)
    (hlim : header.toNat < 2 ^ 60) (hSide : s.getReg .x14 = (if flip then 1#64 else 0#64)) :
    SimRun verifyImage s (qQuery (VerifyMergeChain.request header tree
        (if flip then sib else cur) (if flip then cur else sib))) 38 (fun t a c =>
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ AnswerAt t a ∧
      RegsPreserved VerifyMergeChain.clobbers s t ∧
      MemEqOutside (slotRanges p q ++ [(0x1000, 0x1040), (0x1180, 0x11a0)]) s t ∧
      c = ⟨(if flip then 13 else 1) + 25, (if flip then 13 else 1) + 154, 1, 1⟩) := by
  obtain ⟨u, hsteps, huPc, huL, huR, huReg, huMem⟩ := order s p q cur sib flip hpc hp hq hsep hP hQ hcur hsib hSide
  refine (SimRun.steps_then hsteps (VerifyMergeChain.merge VerifyMergeChain.verifyCode codeAt_verify_block_2a9c
    rfl u p q header tree _ _ huPc hp hq ((huReg _ (by decide)).trans hP) ((huReg _ (by decide)).trans hQ)
    huL huR ((huReg _ (by decide)).trans hHeader) hlim ((huReg _ (by decide)).trans hTree))).conseq
    (by cases flip <;> decide) ?_
  rintro t a c ⟨_, ⟨htPc, htA, htRegs, htMem, rfl⟩, _, rfl⟩ _
  refine ⟨by rw [htPc, huReg _ (by decide)], htA, ?_, huMem.append htMem, rfl⟩
  exact huReg.trans htRegs (fun _ h => reg_mem_of_subset (by decide) h) (fun _ h => h)

end ShrincsGolfCandidate.F139_2846.Machine.VerifyMergeOrder
