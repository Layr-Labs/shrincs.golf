import ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankStep

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp BigOperators
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankFrame
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeFrame (TablesAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop (address_toNat)
open private rankBits from ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankLoop
open private ways waysRow ways_zero ways_eq_layerCount digitChoices bucket unrankDigits
  unrankDigits_step from ShrincsGolfCandidate.F139_2846.Digits

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

abbrev loopClobbers := SignWotsUnrankStep.stepClobbers ++ restoreClobbers
abbrev callerClobbers : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
  .x28, .x29, .x30, .x31]
abbrev dwordEnd (dst : Word) (n : Nat) := (dst.toNat + n + 7) / 8 * 8

abbrev frame (q p dst : Word) (n : Nat) : List (Nat × Nat) :=
  [(q.toNat, p.toNat + 112), ((alignToDword dst).toNat, dwordEnd dst n)]

structure Layout (q p : Word) : Prop where
  stack : StackValid p
  callee : SignWotsCumulativeFrame.StackValid q
  below : 0xd610 ≤ q.toNat
  above : p.toNat + 112 ≤ 0xfff768
  span : q.toNat + 32 = p.toNat
  pointer : q + 32#64 = p

structure Post (s caller t : MachineState) (p q dst : Word) (n : Nat) (ds : Fin n → Nat) : Prop where
  pc : t.pc = (caller.getReg .x1 &&& ~~~1#64)
  sp : t.getReg .x2 = p + 112#64
  saved : ∀ j : Fin 13, t.getReg (savedReg j) = caller.getReg (savedReg j)
  digits : ∀ i : Fin n, t.getByte (dst + BitVec.ofNat 64 i.val) = BitVec.ofNat 8 (ds i)
  regs : RegsPreserved loopClobbers s t
  mem : MemEqOutside (frame q p dst n) s t
  previous : ∀ a, p.toNat + 112 ≤ a.toNat → a.toNat < dst.toNat → t.getByte a = s.getByte a

private theorem slot_nat (dst : Word) (i : Nat) (h : dst.toNat + i ≤ 0xfffb80) :
    (dst + BitVec.ofNat 64 i).toNat = dst.toNat + i := address_toNat dst i (by unfold MEMORY_BYTES; omega)

private theorem next_addr (dst : Word) (i : Nat) :
    (dst + 1#64) + BitVec.ofNat 64 i = dst + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_comm]

/-- Fill the digit buffer in order, writing each canonical digit and
    preserving all bytes already written by earlier iterations. -/
theorem loop (s caller : MachineState) (q p dst : Word) (l : Fin 4) (sum rank n : Nat)
    (layout : Layout q p) (hLo : p.toNat + 112 ≤ dst.toNat) (hHi : dst.toNat + n ≤ 0xfffb80)
    (hn : 0 < n ∧ n ≤ htL l) (hs : sum ≤ htTargetSum l)
    (hr : rank < ways (htW l) (htTargetSum l) n sum) (hR : rank < 2 ^ 128)
    (hpc : s.pc = 0x216c#64) (hSp : s.getReg .x2 = p) (hDst : s.getReg .x13 = dst)
    (hWidth : s.getReg .x19 = BitVec.ofNat 64 (htW l)) (hN : s.getReg .x20 = BitVec.ofNat 64 n)
    (hSum : s.getReg .x23 = BitVec.ofNat 64 sum) (hRank : rankBits s = BitVec.ofNat 128 rank)
    (hSave : SavedAt s caller p) (hTable : TablesAt s) :
    ∃ k c t, k ≤ 15000 * n ∧ c ≤ 15000 * n ∧ Steps signImage s k c t ∧
      Post s caller t p q dst n (unrankDigits (htW l) (htTargetSum l) n sum rank) := by
  have hL := htL_le_23 l
  have hWidth' : htW l ≤ 70 := by fin_cases l <;> decide
  have hPmod := layout.stack.1
  have hPmax := layout.stack.2
  have hQnat := layout.span
  have hPHi := layout.above
  have hByteValid : accessValid dst 1 = true := by
    apply accessValid_of_nat <;> (try unfold MEMORY_BYTES) <;> omega
  induction n generalizing s dst sum rank with
  | zero => omega
  | succ n ih =>
    let w := htW l
    let V := htTargetSum l
    let b := bucket (digitChoices (waysRow w V n) sum) w rank
    have hB := unrankDigits_step w V n sum rank hs hr
    change b.1 < w ∧ b.1 ≤ sum ∧ b.2 < ways w V n (sum - b.1) ∧
      rank = (∑ d ∈ Finset.range b.1, digitChoices (waysRow w V n) sum d) + b.2 at hB
    have hDs : unrankDigits w V (n + 1) sum rank =
        Fin.cons (α := fun _ : Fin (n + 1) => Nat) b.1 (unrankDigits w V n (sum - b.1) b.2) := rfl
    by_cases hz : n = 0
    · subst n
      have hBsum : sum = b.1 := by
        have hTail := hB.2.2.1
        rw [ways_zero _ _ _ (by have := hB.2.1; omega)] at hTail
        split at hTail <;> omega
      obtain ⟨u, hsu, huPc, _, huReg, huMem⟩ :=
        SignWotsUnrankDigit.decrement s 1 (by decide) (by decide) hpc hN
      rw [if_pos rfl] at huPc
      have huSave : SavedAt u caller p := by simpa only [SavedAt, MachineState.getMem, huMem] using hSave
      obtain ⟨t, hut, htPc, htSp, htByte, htSave, htMem, htOther, htReg⟩ :=
        SignWotsUnrankFrame.finish u caller p dst sum layout.stack huPc
          ((huReg .x2 (by decide)).trans hSp) ((huReg .x13 (by decide)).trans hDst) hByteValid
          ((huReg .x23 (by decide)).trans hSum) (by dsimp [w] at hB; omega) huSave
          (by right; rw [alignToDword_toNat]; omega)
      refine ⟨18, 18, t, by decide, by decide, hsu.trans hut, htPc, htSp, htSave, ?_,
        huReg.trans htReg (fun _ x => reg_mem_of_subset (by decide) x)
          (fun _ x => reg_mem_of_subset (by decide) x), ?_, ?_⟩
      · intro i
        have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
        rw [hi, hDs, Fin.cons_zero, Fin.val_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact htByte.trans (congrArg (BitVec.ofNat 8) hBsum)
      · intro a ha
        have hOut : a ≠ alignToDword dst := by
          intro he
          have hout := ha ((alignToDword dst).toNat, dwordEnd dst 1) (by simp [frame])
          rw [he, alignToDword_toNat] at hout
          simp only [Prod.fst, Prod.snd, dwordEnd] at hout
          omega
        exact (htMem a hOut).trans (by simp only [MachineState.getMem, huMem])
      · intro a ha hLt
        exact (htOther a (fun h => by rw [h] at hLt; omega)).trans (by
          simp only [MachineState.getByte, MachineState.getMem, huMem])
    · have hKn : 1 ≤ n ∧ n < htL l := by omega
      obtain ⟨ka, ca, u, hKa, hCa, hsu, huPc, huRank, huSum, huDst, huN, huByte, huReg, huMem, huTable,
        huOther⟩ := SignWotsUnrankStep.step s p q dst l n sum rank layout.callee layout.below (by omega)
          layout.pointer layout.span (accessValid_of_nat p 8 (by omega) hPmod) (by omega) hByteValid hLo
          (by omega) hKn hs hr hR hpc hSp hDst hWidth hN hSum hRank hTable
      have huSaved : SavedAt u caller p := by
        intro j
        have hj := j.isLt
        rw [huMem _ ?_, hSave j]
        have hAddr : (p + BitVec.ofNat 64 (8 + 8 * j.val)).toNat = p.toNat + (8 + 8 * j.val) :=
          address_toNat p _ (by omega)
        intro r hr
        simp only [SignWotsUnrankStep.frame, SignWotsCumulativeFrame.stackRange, SignWotsUnrankStep.pointerRange,
          SignWotsUnrankStep.digitRange, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> rw [hAddr] <;> simp only [Prod.fst, Prod.snd, alignToDword_toNat] <;> omega
      have hDstNat : (dst + 1#64).toNat = dst.toNat + 1 := slot_nat dst 1 (by omega)
      obtain ⟨kb, cb, t, hKb, hCb, hut, ht⟩ := ih u (dst + 1#64) (sum - b.1) b.2
        (by rw [hDstNat]; omega) (by rw [hDstNat]; omega) ⟨by omega, by omega⟩ (by omega)
        hB.2.2.1 (by omega) huPc ((huReg .x2 (by decide)).trans hSp) huDst
        ((huReg .x19 (by decide)).trans hWidth) huN huSum huRank huSaved huTable
        (by apply accessValid_of_nat <;> rw [hDstNat] <;> (try unfold MEMORY_BYTES) <;> omega)
      have hCurrent : t.getByte dst = BitVec.ofNat 8 b.1 :=
        (ht.previous dst hLo (by rw [hDstNat]; omega)).trans huByte
      refine ⟨ka + kb, ca + cb, t, by omega, by omega, hsu.trans hut,
        ht.pc, ht.sp, ht.saved, ?_, huReg.trans ht.regs
          (fun _ x => reg_mem_of_subset (by decide) x) (fun _ x => x), ?_, ?_⟩
      · intro j
        rw [hDs]
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa only [Fin.cons_zero, Fin.val_zero, show BitVec.ofNat 64 0 = 0#64 from rfl,
            BitVec.add_zero] using hCurrent
        · simp only [Fin.val_succ, Fin.cons_succ]
          rw [← next_addr dst i.val]
          exact ht.digits i
      · intro a hOut
        have hStack := hOut (q.toNat, p.toNat + 112) (by simp)
        have hDigits := hOut ((alignToDword dst).toNat, dwordEnd dst (n + 1)) (by simp)
        have ha : ∀ r ∈ frame q p (dst + 1#64) n, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr
          simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact hStack
          · simp only [Prod.fst, Prod.snd, alignToDword_toNat, dwordEnd, hDstNat] at hDigits ⊢
            omega
        have hb : ∀ r ∈ SignWotsUnrankStep.frame q p dst, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr
          simp only [SignWotsUnrankStep.frame, SignWotsCumulativeFrame.stackRange, SignWotsUnrankStep.pointerRange,
            SignWotsUnrankStep.digitRange, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;>
            simp only [Prod.fst, Prod.snd, alignToDword_toNat, dwordEnd] at hStack hDigits ⊢ <;> omega
        exact (ht.mem a ha).trans (huMem a hb)
      · intro a ha hLt
        exact (ht.previous a ha (by rw [hDstNat]; omega)).trans
          (huOther a (fun h => by rw [h] at hLt; omega) ha)

abbrev gas : Nat := 350000

/-- Refine the RV64 WOTS unranking routine to the specification's
    fixed-sum digit vector. The factorial tables are read-only during this call. -/
theorem run (s : MachineState) (p q dst : Word) (l : Fin 4) (rank : Fin (layerCount l))
    (layout : Layout q p) (hLo : p.toNat + 112 ≤ dst.toNat) (hHi : dst.toNat + htL l ≤ 0xfffb80)
    (hpc : s.pc = sign_pc_unrank_wots) (hSp : s.getReg .x2 = p + 112#64)
    (hLayer : s.getReg .x10 = BitVec.ofNat 64 l.val) (hDst : s.getReg .x13 = dst)
    (hRank : (s.getReg .x12 ++ s.getReg .x11) = BitVec.ofNat 128 rank.val)
    (hParams : ParametersAt s l) (hTable : TablesAt s) :
    ∃ n c t, n ≤ gas ∧ c ≤ gas ∧ Steps signImage s n c t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x2 = s.getReg .x2 ∧
      (∀ j : Fin (htL l), t.getByte (dst + BitVec.ofNat 64 j.val) =
        BitVec.ofNat 8 (unrankWots l rank j)) ∧
      RegsPreserved callerClobbers s t ∧ MemEqOutside (frame q p dst (htL l)) s t := by
  obtain ⟨u, hsu, huPc, huSp, huWidth, huLen, huSum, huRank, huSave, huReg, huMem⟩ :=
    enter s p l layout.stack layout.above hpc hSp hLayer hParams
  have hPlo : 0xd610 ≤ p.toNat := by have := layout.below; have := layout.span; omega
  have huTable := SignWotsCumulativeEnter.tables_frame hTable (by
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    exact ⟨hPlo, layout.above.trans (by decide)⟩) huMem
  have hn : 0 < htL l := by fin_cases l <;> decide
  have hr : rank.val < ways (htW l) (htTargetSum l) (htL l) (htTargetSum l) := by
    rw [ways_eq_layerCount]
    exact rank.isLt
  have hR : rank.val < 2 ^ 128 := rank.isLt.trans_le (by fin_cases l <;> decide)
  obtain ⟨k, c, t, hk, hc, hut, ht⟩ :=
    loop u s q p dst l (htTargetSum l) rank.val (htL l) layout hLo hHi ⟨hn, le_rfl⟩ le_rfl
      hr hR huPc huSp ((huReg .x13 (by decide)).trans hDst) huWidth huLen huSum (huRank.trans hRank) huSave huTable
  have hLen := htL_le_23 l
  refine ⟨29 + k, 29 + c, t, by unfold gas; omega, by unfold gas; omega, hsu.trans hut, ht.pc,
    ht.sp.trans hSp.symm, ?_, ?_, ?_⟩
  · intro j
    exact ht.digits j
  · intro r hr'
    by_cases hSave : r ∈ restoreClobbers
    · simp only [restoreClobbers, List.mem_cons, List.not_mem_nil, or_false] at hSave
      rcases hSave with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hr' (by decide))
      · exact ht.sp.trans hSp.symm
      · exact ht.saved 11
      · exact ht.saved 10
      · exact ht.saved 9
      · exact ht.saved 8
      · exact ht.saved 7
      · exact ht.saved 6
      · exact ht.saved 5
      · exact ht.saved 4
      · exact ht.saved 3
      · exact ht.saved 2
      · exact ht.saved 1
      · exact ht.saved 0
    · rw [ht.regs r, huReg r] <;> simp [loopClobbers, SignWotsUnrankStep.stepClobbers,
        SignWotsUnrankBase.initClobbers, SignWotsUnrankBase.hiClobbers, SignWotsUnrankBase.loClobbers,
        SignWotsUnrankSelect.selectClobbers, SignWotsUnrankLoop.searchClobbers, SignWotsUnrankLoop.cumulativeClobbers,
        SignWotsUnrankDigit.commitClobbers, entryClobbers, parameterClobbers, callerClobbers] at hSave hr' ⊢ <;> tauto
  · have hq := layout.span
    intro a ha
    have huOut : ∀ r ∈ stackRange p, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
      intro r hr
      rcases List.mem_singleton.mp hr with rfl
      have hh := ha (q.toNat, p.toNat + 112) (by simp)
      simp only [Prod.fst, Prod.snd] at hh ⊢
      omega
    exact (ht.mem a ha).trans (huMem a huOut)

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankRun
