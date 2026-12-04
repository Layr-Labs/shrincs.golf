import ShrincsGolfCandidate.Bgs4.Machine.WidthProjectHook
import ShrincsGolfCandidate.Bgs4.Machine.WidthProjectObserve
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthProject
open ShrincsGolf OracleComp OracleSpec Riscv RiscvZkvm.Rv64 Rv Base
attribute [local irreducible] obs image
set_option maxHeartbeats 500000
set_option maxRecDepth 10000

private theorem dynamic (h : Hash) (s : MachineState) (j : Fin 5) (hs : s.pc=oldPc j)
    (hz : s.getReg .x5=0) (hv : hashArgumentsValid s=true) :
    let q := hashInput s
    let tail := writeHash s (shadow h q)
    ∃ n c, n≤63 ∧ c≤64*(ORACLE_QUERY_RISCV_CYCLES*q.blocks) ∧
      ∀ f, obs h image (f+n) s=(obs h image f tail).add c q.blocks 1 := by
  let b := d_tag (s.getMem (s.getReg .x10))
  obtain ⟨k,hk,pr⟩ := pre s j hs hz hv
  let t := s.setPC (hookHash j b)
  let q := hashInput s
  let a := h q
  obtain ⟨l,hl,po⟩ := post s j hs hz hv a
  let blocks := q.blocks
  let charge := ORACLE_QUERY_RISCV_CYCLES*blocks
  refine ⟨l+1+k,k+charge+l,by omega,?_,?_⟩
  · change k+130*(q.1+1)+l ≤ 64*(130*(q.1+1));omega
  · intro f
    have hh := obs_hash (hash_fetch j b t rfl) (show t.getReg .x5=0 from hz)
      (show hashArgumentsValid t=true from hv) h (f+l)
    have ee : hashInput t=q := rfl
    rw [ee] at hh
    have preeq := obs_steps pr h (f+l+1)
    have posteq := obs_steps po h f
    change obs h image (f+l+1+k) s = (obs h image (f+l+1) t).add k 0 0 at preeq
    change obs h image (f+l) (writeHash t a) = (obs h image f (writeHash s (shadow h q))).add l 0 0 at posteq
    change obs h image (f+l+1) t=(obs h image (f+l) (writeHash t a)).add charge blocks 1 at hh
    rw [hh,posteq] at preeq
    rw [show f+(l+1+k)=f+l+1+k by omega,preeq]
    unfold Obs.add
    simp [Execution.charge,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,blocks,q]

theorem simulate (h : Hash) : ∀ f (s : MachineState),
    let old := obs (shadow h) Images.keygenImage f s
    old.e.exit=.success → ∀ nf, 64*old.e.cycles≤nf → Agreed old (obs h image nf s) := by
  intro f; induction f with
  | zero => intro s;dsimp only;intro he;simp only [obs,execute,evalWithAnswerFn_pure,reduceCtorEq] at he
  | succ f ih =>
    intro s
    dsimp only
    intro good nf cap
    cases hf : fetch Images.keygenImage s with
    | none =>
      rw [obs_bad_fetch hf] at good;cases good
    | some i =>
      obtain ⟨j,hp,rfl⟩|⟨hf',ordinary⟩ := old_split s i hf
      · by_cases valid : s.getReg .x5=0 ∧ hashArgumentsValid s=true
        · obtain ⟨hz,hv⟩ := valid
          let q := hashInput s
          let ch := ORACLE_QUERY_RISCV_CYCLES*q.blocks
          let tail := writeHash s (shadow h q)
          have eold := obs_hash hf hz hv (shadow h) f
          change obs (shadow h) Images.keygenImage (f+1) s=
            (obs (shadow h) Images.keygenImage f tail).add ch q.blocks 1 at eold
          rw [eold] at good cap ⊢
          change (obs (shadow h) Images.keygenImage f tail).e.exit=.success at good
          change 64*(ch+(obs (shadow h) Images.keygenImage f tail).e.cycles)≤nf at cap
          have chlarge : 130≤ch := by change 130≤130*(q.1+1);omega
          obtain ⟨n,c,hn,hc,run⟩ := dynamic h s j hp hz hv
          let newf := nf-n
          have flex := ih tail good newf (by dsimp [newf];omega)
          have out := run newf
          rw [show newf+n=nf by dsimp [newf];omega] at out
          rw [out]
          exact flex.charge ch c q.blocks 1 hc
        · by_cases halt : s.getReg .x5=1#64
          · have eold := obs_halt hf halt (shadow h) f
            rw [eold] at good cap ⊢
            change 64*1≤nf at cap
            have nz : s.getReg .x5≠0 := by rw [halt];decide
            have enter := dispatch s j hp
            rw [if_neg nz] at enter
            let t := s.setPC (loc j 644)
            have endeq := obs_halt (other_fetch j t rfl) (show t.getReg .x5=1#64 from halt) h (nf-3)
            have jump := obs_steps enter h (nf-3+1)
            change obs h image (nf-3+1+2) s=(obs h image (nf-3+1) t).add 2 0 0 at jump
            rw [show nf-3+1+2=nf by omega,endeq] at jump
            rw [jump]
            exact ⟨rfl,rfl,by change 3≤64*1;decide,rfl,rfl⟩
          · rw [obs_invalid hf valid halt] at good;cases good
      · cases hs : ordinaryStep s i with
        | none => rw [obs_bad_step hf ordinary hs] at good;cases good
        | some t =>
          have old := obs_step hf hs (shadow h) f
          rw [old] at good cap ⊢
          change (obs (shadow h) Images.keygenImage f t).e.exit=.success at good
          change 64*(instructionCycles i+(obs (shadow h) Images.keygenImage f t).e.cycles)≤nf at cap
          have pos := positive_cycles i
          have more := ih t good (nf-1) (by omega)
          have new := obs_step hf' hs h (nf-1)
          rw [show nf-1+1=nf by omega] at new
          rw [new]
          exact more.charge _ _ 0 0 (by omega)
#print axioms simulate
end ShrincsGolfCandidate.Bgs4.Machine.WidthProject
