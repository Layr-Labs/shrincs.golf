import ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedStore

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedPairStep

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedStore (Layout)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)

set_option maxRecDepth 8000

abbrev clobbers : List Reg := [.x5, .x10, .x11, .x29, .x30, .x31]
abbrev ranges (p : Word) (second : Bool) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1180, 0x11a0), (p.toNat, p.toNat + (if second then 48 else 24))]

private theorem slot_plus (p : Word) (h : p.toNat + 48 ≤ MEMORY_BYTES) (d : Nat) (hd : d ≤ 48) :
    (p + BitVec.ofNat 64 d).toNat = p.toNat + d := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES] at *
  omega

structure Post (s t : MachineState) (p : Word) (j : Nat) (second : Bool)
    (ans : BitVec 256) (cost : ExecCost) : Prop where
  pc : t.pc = 0x3588#64
  index : t.getReg .x29 = BitVec.ofNat 64 (2 * j + 1)
  first : SlotAt t p (seedNodeCFromPair ans 0)
  next : second = true → SlotAt t (p + 24#64) (seedNodeCFromPair ans 1)
  regs : RegsPreserved clobbers s t
  mem : MemEqOutside (ranges p second) s t
  charge : cost = if second then ⟨47, 182, 1, 1⟩ else ⟨33, 165, 1, 1⟩

/-- Consume one seed-pair query and store the seeds needed by the layer. -/
theorem step (s : MachineState) (seed : Node) (l : Fin 4) (lf j : Nat)
    (tree base len p : Word) (hj : j < 12) (hp : SlotValid p)
    (hp' : p.toNat + 48 ≤ MEMORY_BYTES)
    (hAddr : base + BitVec.ofNat 64 (48 * j) = p)
    (hBase : s.getReg .x14 = base) (hLen : s.getReg .x13 = len)
    (hpc : s.pc = 0x34cc#64) (hQuery : SignWotsSeedQuery.Args s seed l lf j tree)
    (hLayout : Layout s) :
    SimRun signImage s (qQuery (reqPrfWotsPair l.val lf j tree seed)) 47
      (fun t ans c => Post s t p j (decide (BitVec.ofNat 64 (2 * j + 1) < len)) ans c) := by
  refine (SignWotsSeedQuery.hash_pair s seed l lf j tree hj hpc hQuery).then_steps_var
    (M := 28) ?_
  rintro u ans cost ⟨huPc, huAns, huOff, huReg, huMem, rfl⟩ _
  have huLayout : Layout u :=
    ⟨(huReg .x6 (by decide)).trans hLayout.queryPtr,
      (huReg .x16 (by decide)).trans hLayout.digitMask,
      (huReg .x17 (by decide)).trans hLayout.lowMask⟩
  have huBase := (huReg .x14 (by decide)).trans hBase
  have huLen := (huReg .x13 (by decide)).trans hLen
  have huIndex := (huReg .x29 (by decide)).trans hQuery.index
  obtain ⟨v, huv, hvPc, hvIndex, hvFirst, hvReg, hvMem⟩ :=
    SignWotsSeedStore.first u p j len ans hj hp huPc huLayout
      (by rw [huBase, huOff, hAddr]) huIndex huLen huAns
  have hvRegs : RegsPreserved clobbers s v :=
    huReg.trans hvReg (fun _ h => reg_mem_of_subset (by decide) h) (fun _ h => h)
  by_cases hsecond : BitVec.ofNat 64 (2 * j + 1) < len
  · have hn : ¬ len ≤ BitVec.ofNat 64 (2 * j + 1) := Nat.not_le_of_lt hsecond
    rw [if_neg hn] at hvPc
    let dest := p + 24#64
    have hdest : dest.toNat = p.toNat + 24 := slot_plus p hp' 24 (by decide)
    have hdestValid : SlotValid dest := by
      have ⟨hlo, halign, _⟩ := hp
      exact ⟨by omega, by rw [hdest]; omega, by omega⟩
    have hdestAddr : base + BitVec.ofNat 64 (48 * j + 24) = dest := by
      rw [← bv_ofNat_add, ← BitVec.add_assoc, hAddr]
    have hvKeep (a : Word) (ha : a.toNat < 0x1320) : v.getMem a = u.getMem a :=
      hvMem a (fun r hr => by rcases List.mem_singleton.mp hr with rfl; exact .inl (by have := hp.1; omega))
    have hvAns : KeygenMerkleAnswer.AnswerAt v ans :=
      ⟨(hvKeep _ (by decide)).trans huAns.1, (hvKeep _ (by decide)).trans huAns.2.1,
        (hvKeep _ (by decide)).trans huAns.2.2.1, (hvKeep _ (by decide)).trans huAns.2.2.2⟩
    have hvLayout : Layout v :=
      ⟨(hvReg .x6 (by decide)).trans huLayout.queryPtr,
        (hvReg .x16 (by decide)).trans huLayout.digitMask,
        (hvReg .x17 (by decide)).trans huLayout.lowMask⟩
    obtain ⟨t, hvt, htPc, htSecond, htReg, htMem⟩ :=
      SignWotsSeedStore.second v base dest j ans hj hdestValid hvPc hvLayout
        ((hvReg .x14 (by decide)).trans huBase) hdestAddr hvIndex
        ((hvRegs .x28 (by decide)).trans hQuery.factor) hvAns
    have htKeep (d : Nat) (hd : d < 24) :
        t.getMem (p + BitVec.ofNat 64 d) = v.getMem (p + BitVec.ofNat 64 d) := by
      apply htMem
      intro r hr
      rcases List.mem_singleton.mp hr with rfl
      left
      rw [slot_plus p hp' d (by omega), hdest]
      omega
    rw [show decide (BitVec.ofNat 64 (2 * j + 1) < len) = true from decide_eq_true hsecond]
    refine ⟨28, 31, t, le_rfl, huv.trans hvt, htPc,
      (htReg .x29 (by decide)).trans hvIndex, ?_, fun _ => htSecond,
      hvRegs.trans htReg (fun _ h => h) (fun _ h => reg_mem_of_subset (by decide) h), ?_, rfl⟩
    · have h₀ := htKeep 0 (by decide)
      rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p] at h₀
      exact ⟨h₀.trans hvFirst.1, (htKeep 8 (by decide)).trans hvFirst.2.1,
        (htKeep 16 (by decide)).trans hvFirst.2.2⟩
    · intro a ha
      rw [htMem a ?_, hvMem a ?_, huMem a ?_]
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> apply ha <;> simp [ranges]
      · intro r hr
        rcases List.mem_singleton.mp hr with rfl
        have h := ha (p.toNat, p.toNat + 48) (by simp [ranges])
        omega
      · intro r hr
        rcases List.mem_singleton.mp hr with rfl
        have h := ha (p.toNat, p.toNat + 48) (by simp [ranges])
        simp only [Prod.fst, Prod.snd, hdest] at *
        omega
  · have hle : len ≤ BitVec.ofNat 64 (2 * j + 1) := Nat.le_of_not_gt hsecond
    rw [if_pos hle] at hvPc
    rw [show decide (BitVec.ofNat 64 (2 * j + 1) < len) = false from decide_eq_false hsecond]
    exact ⟨14, 14, v, by decide, huv, hvPc, hvIndex, hvFirst,
      fun h => Bool.noConfusion h, hvRegs, huMem.append hvMem, rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedPairStep
