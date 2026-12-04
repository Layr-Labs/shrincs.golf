import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.Compact2943.PrefixMirror

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Rv RvCommon

/-- A continuing instruction at a fixed oracle. A terminal instruction has no successor. -/
inductive Next (im : Image) (h : Hash) (s : MachineState) : MachineState → Nat → Nat → Nat → Prop where
  | ordinary {i t} (hf : fetch im s = some i) (hs : ordinaryStep s i = some t) :
      Next im h s t (instructionCycles i) 0 0
  | hash (hf : fetch im s = some (.base .ECALL)) (service : s.getReg .x5 = 0)
      (valid : hashArgumentsValid s = true) :
      Next im h s (writeHash s (h (hashInput s)))
        (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks) (hashInput s).blocks 1

private theorem Next.evaluate {im h s t cy bl ca} (run : Next im h s t cy bl ca) (fuel : Nat) :
    evalWithAnswerFn h (execute im (fuel+1) s) = (evalWithAnswerFn h (execute im fuel t)).charge cy bl ∧
    Spec.hashCalls h (execute im (fuel+1) s) = ca + Spec.hashCalls h (execute im fuel t) := by
  cases run with
  | ordinary hf hs =>
    rw [execute_ordinary _ hf hs, evalWithAnswerFn_map', hashCalls_map, Nat.zero_add]
    exact ⟨rfl,rfl⟩
  | hash hf service valid =>
    rw [execute_hash _ hf service valid, evalWithAnswerFn_bind, Spec.hashCalls_bind]
    exact ⟨evalWithAnswerFn_map' .., congrArg (1+·) (hashCalls_map ..)⟩

private theorem continuing (im : Image) (h : Hash) (s : MachineState) (fuel : Nat)
    (live : (evalWithAnswerFn h (execute im (fuel+1) s)).exit = .unfinished) :
    ∃ t cy bl ca, Next im h s t cy bl ca := by
  classical
  cases hf : fetch im s with
  | none => simp [execute,hf,evalWithAnswerFn_pure] at live
  | some i =>
    by_cases tag : isEcall i = true
    · have ecall := isEcall_eq tag
      subst i
      by_cases valid : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true
      · exact ⟨_,_,_,_,.hash hf valid.1 valid.2⟩
      · simp only [execute, hf, Bool.and_eq_true, decide_eq_true_eq, if_neg valid] at live
        split at live <;> simp_all [evalWithAnswerFn_pure] <;> split at live <;> contradiction
    · have ecall : i ≠ .base .ECALL := fun e => tag (e ▸ rfl)
      cases step : ordinaryStep s i with
      | some t => exact ⟨_,_,_,_,.ordinary hf step⟩
      | none =>
        have stuck : execute im (fuel+1) s = pure ⟨.failure,s,1,0⟩ := by
          cases i with
          | base j => cases j <;> first | exact False.elim (ecall rfl) | simpa only [execute,hf,step]
          | word _ _ _ _ | sraiw _ _ _ => simp only [execute,hf,step]
        rw [stuck,evalWithAnswerFn_pure] at live; contradiction

inductive Path (im : Image) (h : Hash) : MachineState → Nat → MachineState → Nat → Nat → Nat → Prop where
  | refl (s) : Path im h s 0 s 0 0 0
  | tick {s t u n c b q c' b' q'} (go : Next im h s t c b q)
      (tail : Path im h t n u c' b' q') : Path im h s (n+1) u (c+c') (b+b') (q+q')

theorem Path.evaluate {im h s t n cy bl ca} (p : Path im h s n t cy bl ca) (fuel : Nat) :
    evalWithAnswerFn h (execute im (fuel+n) s) = (evalWithAnswerFn h (execute im fuel t)).charge cy bl ∧
    Spec.hashCalls h (execute im (fuel+n) s) = ca + Spec.hashCalls h (execute im fuel t) := by
  induction p with
  | refl s => simp [Execution.charge]
  | @tick s t u n c b q c' b' q' go tail ih =>
    rw [← Nat.add_assoc, (go.evaluate _).1, (go.evaluate _).2, ih.1, ih.2]
    simp [charge_charge, Nat.add_assoc]

theorem of_unfinished (im : Image) (h : Hash) (fuel : Nat) (s : MachineState)
    (live : (evalWithAnswerFn h (execute im fuel s)).exit = .unfinished) :
    ∃ cy bl ca, Path im h s fuel (evalWithAnswerFn h (execute im fuel s)).state cy bl ca := by
  induction fuel generalizing s with
  | zero => exact ⟨0,0,0,.refl _⟩
  | succ n ih =>
    obtain ⟨t, cy, bl, ca, go⟩ := continuing im h s n live
    rw [(go.evaluate n).1] at live ⊢
    obtain ⟨a,b,c,tail⟩ := ih t live
    exact ⟨_,_,_,.tick go tail⟩

theorem Path.stays {im h s t n cy bl ca} (run : Path im h s n t cy bl ca)
    (bar : Nat) (next : ∀ {a b c d e}, Next im h a b c d e → bar ≤ a.pc.toNat → bar < b.pc.toNat)
    (past : bar < s.pc.toNat) : bar < t.pc.toNat := by
  induction run with
  | refl => exact past
  | tick go tail ih => exact ih (next go past.le)

theorem Path.lift {im sm h s t n cy bl ca} (run : Path im h s n t cy bl ca)
    (bar : Nat) (forward : ∀ {a b c d e}, Next im h a b c d e → bar ≤ a.pc.toNat → bar < b.pc.toNat)
    (same : ∀ {a i}, a.pc.toNat < bar → fetch im a = some i → fetch sm a = some i)
    (target : t.pc.toNat ≤ bar) : Path sm h s n t cy bl ca := by
  induction run with
  | refl => exact .refl _
  | @tick a b u k c bq q cc bb qq go tail ih =>
    have before : a.pc.toNat < bar := by
      by_contra! bad
      exact (not_lt_of_ge target) (tail.stays bar forward (forward go bad))
    apply Path.tick (tail := ih target)
    cases go with
    | ordinary hf hs => exact .ordinary (same before hf) hs
    | hash hf sr hv => exact .hash (same before hf) sr hv

end ShrincsGolfCandidate.V3.Compact2943.PrefixMirror
