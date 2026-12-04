import ShrincsGolfCandidate.Bgs4.Machine.WidthHookPath
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthHooks
open ShrincsGolf OracleComp OracleSpec Riscv RiscvZkvm.Rv64 Rv Base WidthProject
open Security.Circuit Wire
set_option maxHeartbeats 500000

theorem answer_frame (f : WidthAction.WotsFilter) {q : Query} {s : Site} {xs : List Node}
    (fr : frame q=some (s,xs)) (a : BitVec 256) : answer q a=WidthAction.reply f q a := by
  rw [WidthAction.reply_frame f fr,(siteQuery_of_frame fr).1,answer_site]

theorem answer_prf (f : WidthAction.WotsFilter) {q : Query} (tag : queryTag q=TAG_PRF)
    (a : BitVec 256) : answer q a=WidthAction.reply f q a := by
  have ne : queryTag q≠TAG_CIRCUIT := by rw [tag]; decide
  have nw : queryTag q≠TAG_H_WOTS := by rw [tag]; decide
  rw [WidthAction.reply_other _ ne nw,answer,if_neg (fun h => ne h.1)]

structure Parts (im : Image) (s : MachineState) (q : Query) : Prop where
  path : ∃ mid k, k≤57 ∧ Steps im s k k mid ∧ fetch im mid=some (.base .ECALL) ∧
    mid.getReg .x5=0 ∧ hashArgumentsValid mid=true ∧ hashInput mid=q ∧
    ∀ raw, ∃ n, n≤5 ∧ Steps im (writeHash mid raw) n n (writeHash s (answer q raw))

theorem parts (j : Location) [Code j] (s : MachineState) (q : Query)
    (pc : s.pc=j.entry) (hz : s.getReg .x5=0) (hv : hashArgumentsValid s=true)
    (hq : hashInput s=q) : Parts j.im s q := by
  subst q
  let b := d_tag (s.getMem (s.getReg .x10))
  let mid := s.setPC (hookHash j b)
  obtain ⟨k,hk,pr⟩ := pre s j pc hz hv
  exact ⟨mid,k,hk,pr,Code.hashOp b mid rfl,hz,hv,rfl,post s j pc hz hv⟩

theorem parts_run {im : Image} {s : MachineState} {q : Query} (p : Parts im s q) :
    SimRun im s (answer q <$> qQuery q) 63 (fun t a c =>
      t=writeHash s a ∧ c.steps≤63 ∧ c.cycles≤ORACLE_QUERY_RISCV_CYCLES*q.blocks+62 ∧
      c.blocks=q.blocks ∧ c.calls=1) := by
  obtain ⟨mid,k,hk,pr,hf,hz,hv,hq,po⟩ := p
  let tail := fun (_ : MachineState) (raw : BitVec 256) (_ : ExecCost) (u : MachineState)
      (out : BitVec 256) (c : ExecCost) =>
    u=writeHash s (answer q raw) ∧ out=answer q raw ∧ ∃ n≤5, c=⟨n,n,0,0⟩
  have h := SimRun.bind (m₂:=5) (ideal₂:=fun raw => pure (answer q raw)) (P₂:=tail)
    (SimRun.of_hash hf hz hv hq) (fun t raw c ht _ => by
      obtain ⟨rfl,rfl⟩ := ht
      obtain ⟨n,hn,path⟩ := po raw
      exact (SimRun.of_steps_val (answer q raw) path).conseq hn (by
        rintro u a d ⟨rfl,rfl,rfl⟩ _;exact ⟨rfl,rfl,n,hn,rfl⟩))
  rw [map_eq_bind_pure_comp]
  apply (SimRun.steps_then pr h).conseq (by omega)
  rintro u a c ⟨cx,⟨t,raw,c1,c2,⟨rfl,rfl⟩,_,ht,_,rfl⟩,_,rfl⟩ _
  obtain ⟨rfl,rfl,n,hn,rfl⟩ := ht
  exact ⟨rfl,by simp only [ExecCost.add];omega,by simp only [ExecCost.add];omega,
    by simp [ExecCost.add],by simp [ExecCost.add]⟩

/-- It suffices for every proper prefix to fetch the same instruction at its last state. -/
theorem ordinary {a b : Image} {s t : MachineState} {n c : Nat} (p : Steps a s n c t)
    (agree : ∀ u l d, Steps a s l d u → l<n → fetch b u=fetch a u) : Steps b s n c t := by
  induction p with
  | refl => exact .refl _
  | @step s v t i n c hf hs tail ih =>
    have first : Steps a s 1 (instructionCycles i) v :=
      Steps.of_eq (Steps.step hf hs (Steps.refl _)) rfl (Nat.add_zero _)
    apply Steps.step ((agree s 0 0 (Steps.refl _) (by omega)).trans hf) hs
    apply ih
    intro u l d prior hn
    apply agree u (1+l) (instructionCycles i+d) (first.trans prior) (by omega)

#print axioms parts
#print axioms parts_run
#print axioms ordinary
end ShrincsGolfCandidate.Bgs4.Machine.WidthHooks
