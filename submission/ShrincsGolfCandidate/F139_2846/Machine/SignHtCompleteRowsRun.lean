import ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowStage

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowsRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowControl (Fixed offsetAddr)
open ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowAuth (authOffset range slot)
open ShrincsGolfCandidate.F139_2846.Machine.SignHtRowStep (NodeAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowFinish (AuthAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteTreeFrame (Valid)
open ShrincsGolfCandidate.F139_2846.Machine.SignHtRows (Rows merge)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)

open private parents from ShrincsGolfCandidate.F139_2846.Machine.SignHtRows

set_option maxHeartbeats 800000
set_option maxRecDepth 8000

abbrev authRange (l : Fin 4) (k : Nat) :=
  [(0x2cd8 + 16 * (authOffset l + k), 0x2cd8 + 16 * (authOffset l + htH l - 1))]

abbrev frame (l : Fin 4) (k : Nat) := SignHtCompleteRowStage.workFrame ++ authRange l k

abbrev steps (n : Nat) := 45 * (2 ^ n - 1) + 32 * n
abbrev cycles (n : Nat) := 183 * (2 ^ n - 1) + 32 * n

private theorem extend_stage {s t : MachineState} {l : Fin 4} {k : Nat}
    (h : MemEqOutside (SignHtCompleteRowStage.frame l (k + 1)) s t) :
    MemEqOutside (frame l k) s t := by
  apply h.mono
  intro a ha r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact ha r (List.mem_append_left _ hr)
  · by_cases hk : k + 1 < htH l
    · simp only [SignHtCompleteRowFinish.frame, if_pos hk] at hr
      rcases List.mem_singleton.mp hr with rfl
      have hh := ha _ (List.mem_append_right _ (List.mem_singleton_self _))
      simp only [Prod.fst, Prod.snd, range, authRange] at hh ⊢
      omega
    · simp [SignHtCompleteRowFinish.frame, hk] at hr

private theorem extend_tail {s t : MachineState} {l : Fin 4} {k : Nat}
    (h : MemEqOutside (frame l (k + 1)) s t) :
    MemEqOutside (frame l k) s t := by
  apply h.mono
  intro a ha r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact ha r (List.mem_append_left _ hr)
  · rcases List.mem_singleton.mp hr with rfl
    have hh := ha _ (List.mem_append_right _ (List.mem_singleton_self _))
    simp only [Prod.fst, Prod.snd] at hh ⊢
    omega

private theorem authEnd (l : Fin 4) (hl : l ≠ 3) : authOffset l + htH l - 1 ≤ 36 := by
  fin_cases l <;> first | decide | contradiction

private theorem keep_auth {s t : MachineState} {l : Fin 4} {k : Nat} {node : NodeM}
    (hl : l ≠ 3) (hk : k + 1 < htH l) (h : MemEqOutside (frame l (k + 1)) s t)
    (ha : AuthAt s l (k + 1) node) : AuthAt t l (k + 1) node := by
  have hIndex : authOffset l + k + 1 - 1 < 36 := by
    have := authEnd l hl
    omega
  have keep (d : Nat) (hd : d ≤ 8) :
      t.getMem (slot (authOffset l + (k + 1) - 1) + BitVec.ofNat 64 d) =
        s.getMem (slot (authOffset l + (k + 1) - 1) + BitVec.ofNat 64 d) := by
    apply h
    rw [slot, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    intro r hr
    simp only [frame, SignHtCompleteRowStage.workFrame, authRange, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;> omega
  have h0 := keep 0 (by decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  exact ⟨h0.trans ha.1, (keep 8 (by decide)).trans ha.2⟩

private theorem keep_offset {s t : MachineState} {l : Fin 4} {k : Nat}
    (hl : l ≠ 3) (h : MemEqOutside (frame l k) s t) :
    t.getByte (offsetAddr l) = s.getByte (offsetAddr l) := by
  unfold MachineState.getByte
  rw [h _ ?_]
  intro r hr
  have hAddr : 0x8000 ≤ (alignToDword (offsetAddr l)).toNat := by fin_cases l <;> decide
  have hEnd := authEnd l hl
  simp only [frame, SignHtCompleteRowStage.workFrame, authRange, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> right <;> simp only [Prod.snd] <;> omega

structure Post (s t : MachineState) (p tree : Word) (l : Fin 4) (lf k n : Nat)
    (ys : Rows) (c : ExecCost) : Prop where
  pc : t.pc = 0x2568#64
  fixed : Fixed t p tree l lf
  auth : ∀ i, i + 1 < n →
    AuthAt t l (k + i + 1) (loNodeM (ys i ((lf / 2 ^ (k + i + 1)) ^^^ 1)))
  answer : n > 0 → AnswerAt t (ys (n - 1) 0)
  zero : n = 0 → t = s
  regs : RegsPreserved SignHtCompleteRowStage.clobbers s t
  mem : MemEqOutside (frame l k) s t
  time : c.cycles ≤ cycles n
  blocks : c.blocks = 2 ^ n - 1
  calls : c.calls = 2 ^ n - 1

/-- Sweep the parent rows, saving the authentication nodes and returning the
    raw answer of the final root hash. -/
theorem run (s : MachineState) (p tree : Word) (l : Fin 4) (lf k n : Nat)
    (xs : Fin (2 ^ n) → NodeM) (hl : l ≠ 3) (hp : Valid p) (hStack : 0x8000 ≤ p.toNat)
    (hLf : lf < 2 ^ htH l) (hKN : k + n = htH l)
    (hpc : s.pc = (if n = 0 then 0x2568#64 else 0x2470#64))
    (h : Fixed s p tree l lf) (hHeight : s.getReg .x21 = BitVec.ofNat 64 (k + 1))
    (hSize : s.getReg .x24 = BitVec.ofNat 64 (2 ^ n))
    (hOff : s.getByte (offsetAddr l) = BitVec.ofNat 8 (authOffset l))
    (hNodes : ∀ j, NodeAt s j.val (xs j)) :
    SimRun signImage s (merge l tree n k xs) (steps n)
      (fun t ys c => Post s t p tree l lf k n ys c) := by
  induction n generalizing s k with
  | zero =>
    simp only [merge, steps]
    refine (SimRun.of_steps_val (fun _ _ => 0) (Steps.refl s)).conseq (by decide) ?_
    rintro t ys c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, h, fun i hi => by omega, fun h => by omega, fun _ => rfl,
      RegsPreserved.refl _ _, MemEqOutside.refl _ _, by simp [cycles], rfl, rfl⟩
  | succ n ih =>
    have hHt : htH l ≤ 10 := by fin_cases l <;> decide
    have hParent := SignHtCompleteRowStage.run s p tree l lf (k + 1) n xs hl hp hStack hLf (by omega) (by omega)
      (by omega) (by simpa using hpc) h hHeight hSize hOff hNodes
    let collect (ys : Fin (2 ^ n) → BitVec 256) (r : Rows) : Rows := fun i j =>
      match i with
      | 0 => ys ⟨j % 2 ^ n, Nat.mod_lt _ (by positivity)⟩
      | i + 1 => r i j
    let tail (ys : Fin (2 ^ n) → BitVec 256) :=
      collect ys <$> merge l tree n (k + 1) (fun j => loNodeM (ys j))
    have hRun := hParent.bind (ideal₂ := tail) (m₂ := steps n) (by
      intro u ys c hu _
      apply SimRun.map
      refine ih u (k + 1) (fun j => loNodeM (ys j)) (by omega) ?_ hu.fixed hu.height hu.size ?_ hu.nodes
      · rw [hu.pc]
        by_cases hn : n = 0
        · rw [if_pos hn, if_neg (by omega)]
        · rw [if_neg hn, if_pos (by omega)]
      · exact (keep_offset hl (extend_stage hu.mem)).trans hOff)
    rw [show merge l tree (n + 1) k xs = (parents l tree (k + 1) n xs >>= tail) from by
      simp only [merge, tail, map_eq_bind_pure_comp, Function.comp_def, collect] <;> rfl]
    have hPow : 1 ≤ 2 ^ n := Nat.pow_pos (by decide)
    refine hRun.conseq (by unfold steps; rw [pow_succ]; omega) ?_
    rintro t rs c ⟨u, ys, c₁, c₂, hu, _, ⟨rest, ht, rfl⟩, _, rfl⟩ _
    refine ⟨ht.pc, ht.fixed, ?_, ?_, fun h => (Nat.succ_ne_zero n h).elim,
      (hu.regs.trans ht.regs (fun _ x => x) (fun _ x => x)),
      (extend_stage hu.mem).trans (extend_tail ht.mem), ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        change AuthAt t l (k + 1) (loNodeM (ys ⟨((lf / 2 ^ (k + 1)) ^^^ 1) % 2 ^ n, _⟩))
        exact keep_auth hl (by omega) ht.mem (hu.auth (by omega))
      | succ i =>
        simpa only [collect, show k + (i + 1) + 1 = k + 1 + i + 1 by omega] using ht.auth i (by omega)
    · intro _
      cases n with
      | zero =>
        have hz := ht.zero rfl
        rw [hz]
        exact hu.answer ⟨0, by decide⟩ (by decide)
      | succ n =>
        exact ht.answer (by omega)
    · have h₁ := hu.time
      have h₂ := ht.time
      change c₁.cycles + c₂.cycles ≤ cycles (n + 1)
      unfold cycles at *
      rw [pow_succ]
      omega
    · change c₁.blocks + c₂.blocks = _
      rw [hu.blocks, ht.blocks, pow_succ]
      omega
    · change c₁.calls + c₂.calls = _
      rw [hu.calls, ht.calls, pow_succ]
      omega

end ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowsRun
