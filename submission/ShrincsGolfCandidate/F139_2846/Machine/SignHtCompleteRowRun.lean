import ShrincsGolfCandidate.F139_2846.Machine.SignHtRowStep
import ShrincsGolfCandidate.F139_2846.Machine.SignHtRows

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignHtRowStep (At NodeAt treeAddress stepClobbers)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsSchedule (row)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

abbrev frame (j n : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1180, 0x11a0), (0x4000 + 16 * j, 0x4000 + 16 * (j + n))]

private theorem extend {s t : MachineState} {j n k m : Nat}
    (hm : MemEqOutside (frame j n) s t) (hLo : k ≤ j) (hHi : j + n ≤ k + m) :
    MemEqOutside (frame k m) s t := by
  apply hm.mono
  intro a ha r hr
  simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ha _ (by simp)
  · exact ha _ (by simp)
  · have hh := ha (0x4000 + 16 * k, 0x4000 + 16 * (k + m)) (by simp)
    simp only [Prod.fst, Prod.snd] at hh ⊢
    omega

private theorem keep_node {s t : MachineState} {j n i : Nat} {node : NodeM}
    (hm : MemEqOutside (frame j n) s t) (hi : i < 1024) (hOut : i < j ∨ j + n ≤ i)
    (h : NodeAt s i node) : NodeAt t i node := by
  have keep (d : Nat) (hd : d ≤ 8) :
      t.getMem (treeAddress i + BitVec.ofNat 64 d) = s.getMem (treeAddress i + BitVec.ofNat 64 d) := by
    apply hm
    rw [treeAddress, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    intro r hr
    simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;> omega
  have h0 := keep 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  exact ⟨h0.trans h.1, (keep 8 (by decide)).trans h.2⟩

private abbrev request (l : Fin 4) (h : Nat) (tree : Word) (xs : Nat → NodeM) (i : Nat) :=
  qQuery (reqXmssNode l.val h i tree (xs (2 * i)) (xs (2 * i + 1)))

structure Post (s t : MachineState) (l : Fin 4) (h j n : Nat) (tree : Word)
    (ys : Fin n → BitVec 256) (c : ExecCost) : Prop where
  pc : t.pc = 0x2510#64
  regsAt : At t l tree h (j + n) (j + n)
  nodes : ∀ i : Fin n, NodeAt t (j + i.val) (loNodeM (ys i))
  zero : n = 0 → t = s
  lastAnswer : ∀ i : Fin n, i.val + 1 = n → AnswerAt t (ys i)
  regs : RegsPreserved stepClobbers s t
  mem : MemEqOutside (frame j n) s t
  time : c.cycles = 183 * n
  blocks : c.blocks = n
  calls : c.calls = n

/-- Sweep the next row in place without invalidating any unconsumed children.
    The final merge leaves its full 256-bit answer in the oracle buffer. -/
theorem row_run (s : MachineState) (l : Fin 4) (h j n : Nat) (tree : Word) (xs : Nat → NodeM)
    (hh : h ≤ 10) (hn : j + n ≤ 512)
    (hpc : s.pc = (if n = 0 then 0x2510#64 else 0x2498#64))
    (hAt : At s l tree h j (j + n))
    (hChildren : ∀ i, 2 * j ≤ i → i < 2 * (j + n) → NodeAt s i (xs i)) :
    SimRun signImage s (row (request l h tree xs) n j) (45 * n)
      (fun t ys c => Post s t l h j n tree ys c) := by
  induction n generalizing s j with
  | zero =>
    simp only [row, Nat.mul_zero]
    refine (SimRun.of_steps_val Fin.elim0 (Steps.refl s)).conseq le_rfl ?_
    rintro t ys c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, by simpa only [Nat.add_zero] using hAt, fun i => Fin.elim0 i, fun _ => rfl,
      fun i => Fin.elim0 i, RegsPreserved.refl _ _, MemEqOutside.refl _ _, rfl, rfl, rfl⟩
  | succ n ih =>
    let k := j + (n + 1)
    have hJ : j < k := by dsimp [k]; omega
    have hk : k = (j + 1) + n := by dsimp [k]; omega
    have hStep := SignHtRowStep.step s l tree h j k (xs (2 * j)) (xs (2 * j + 1)) hh hn hJ
      (by simpa using hpc) hAt (hChildren _ (by omega) (by omega)) (hChildren _ (by omega) (by omega))
    let tail (a : BitVec 256) := Fin.cons (α := fun _ : Fin (n + 1) => BitVec 256) a <$>
      row (request l h tree xs) n (j + 1)
    have hRun := hStep.bind (ideal₂ := tail) (m₂ := 45 * n) (by
      rintro u a c ⟨huPc, huAt, _, _, _, huMem, _⟩ _
      have hMem : MemEqOutside (frame j 1) s u := huMem
      apply SimRun.map
      refine ih u (j + 1) (by omega) ?_ (by simpa only [hk] using huAt) ?_
      · rw [huPc, hk]
        by_cases he : n = 0
        · rw [if_pos he, if_pos (by omega)]
        · rw [if_neg he, if_neg (by omega)]
      · intro i hil hih
        exact keep_node hMem (by omega) (Or.inr (by omega)) (hChildren i (by omega) (by omega)))
    rw [show row (request l h tree xs) (n + 1) j = (request l h tree xs j >>= tail) from by
      simp only [row, tail, map_eq_bind_pure_comp, Function.comp_def]]
    refine hRun.conseq (by omega) ?_
    rintro t ys c ⟨u, a, c₁, c₂, ⟨_, _, huNode, huAns, huReg, huMem, rfl⟩, _,
      ⟨rest, ht, rfl⟩, _, rfl⟩ _
    refine ⟨ht.pc, by simpa only [show j + (n + 1) = j + 1 + n by omega] using ht.regsAt, ?_, fun h => (Nat.succ_ne_zero n h).elim, ?_,
      huReg.trans ht.regs (fun _ x => x) (fun _ x => x), ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun p => ?_) i
      · simpa only [Fin.val_zero, Nat.add_zero, Fin.cons_zero] using
          keep_node ht.mem (i := j) (by omega) (Or.inl (by omega)) huNode
      · simpa only [Fin.val_succ, Fin.cons_succ, show j + (p.val + 1) = j + 1 + p.val by omega] using ht.nodes p
    · intro i
      refine Fin.cases ?_ (fun p => ?_) i
      · intro he
        have hZero : n = 0 := by
          simp only [Fin.val_zero, Nat.zero_add] at he
          omega
        have hRet := ht.zero hZero
        simpa only [Fin.cons_zero, hRet] using huAns
      · intro he
        exact ht.lastAnswer p (by simp only [Fin.val_succ] at he; omega)
    · exact (extend (j := j) (n := 1) (k := j) (m := n + 1) huMem le_rfl (by omega)).trans
        (extend ht.mem (by omega) (by omega))
    · have h := ht.time
      change 183 + c₂.cycles = 183 * (n + 1)
      omega
    · have h := ht.blocks
      change 1 + c₂.blocks = n + 1
      omega
    · have h := ht.calls
      change 1 + c₂.calls = n + 1
      omega

end ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowRun
