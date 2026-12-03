import ShrincsGolfCandidate.ShrincsSecuritySignForsCosts
namespace ShrincsGolfCandidate.ShrincsSecuritySignForsGenerationCosts
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSecurityFixedCosts (calls)
open ShrincsSecurityExecutionCalls (calls_map)
open ShrincsSignForsSigningIteration (Ready hashed result path)
open ShrincsSignForsSiblingLoop (total)
open ShrincsSignForsSigningLoop (run stepCost)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 200000
attribute [local irreducible] execute calls

private theorem count_prefix (h : Hash) (s t : MachineState) (n c b q fuel : Nat)
    (run : evalWithAnswerFn h (execute ShrincsMachine.signImage (0+n) s) = (evalWithAnswerFn h (execute ShrincsMachine.signImage 0 t)).charge c b)
    (bound : q+c≤n+300*b) : q+calls h (execute ShrincsMachine.signImage fuel t)≤calls h (execute ShrincsMachine.signImage (fuel+n) s) := by
  have hz (v : MachineState) : evalWithAnswerFn h (execute ShrincsMachine.signImage 0 v)=⟨.unfinished,v,0,0⟩ := by simp only [execute,evalWithAnswerFn_pure]
  rw [Nat.zero_add,hz] at run
  simp only [Execution.charge,Nat.add_zero] at run
  exact ShrincsSecurityExecutionPrefix.lower h _ s t n c b q fuel run bound

private theorem one (h : Hash) (j : Fin 8) (s : MachineState) (hs : Ready j s) (fuel : Nat) :
    196590+calls h (execute ShrincsMachine.signImage fuel (result h j s)) ≤ calls h (execute ShrincsMachine.signImage (fuel+stepCost j.val) s) := by
  let k := ShrincsSignForsSecretStore.steps j
  have a := count_prefix h s (path h j s) 173389619 232169730 196589 196589 (fuel+k+803) (ShrincsSignForsSiblingLoop.execute_thirteen h j s hs.path 0) (by decide)
  have b := count_prefix h (path h j s) (hashed h j s) 803 1102 1 1 (fuel+k) (ShrincsSignForsSigningIteration.execute_hash h j s hs 0) (by decide)
  have c := (ShrincsSignForsSigningIteration.store_steps h j s hs).execute fuel
  change execute ShrincsMachine.signImage (fuel+k) (hashed h j s) = _ at c
  rw [c,calls_map] at b
  have both := (Nat.add_le_add_left b 196589).trans a
  rw [←Nat.add_assoc] at both
  have he : fuel+stepCost j.val=fuel+k+803+173389619 := by unfold k stepCost ShrincsSignForsSecretStore.steps; omega
  rw [he]
  exact both

theorem loop (h : Hash) (n i : Nat) (s : MachineState) (hn : i+n≤8) (hs : ∀ hi : i<8, Ready ⟨i,hi⟩ s) (fuel : Nat) :
    196590*n+calls h (execute ShrincsMachine.signImage fuel (run h n i s)) ≤ calls h (execute ShrincsMachine.signImage (fuel+total stepCost n i) s) := by
  induction n generalizing i s with
  | zero => simp only [run,total,Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.le_refl]
  | succ n ih =>
    have hi : i<8 := by omega
    let j : Fin 8 := ⟨i,hi⟩
    have hs' (hb : i+1<8) : Ready ⟨i+1,hb⟩ (result h j s) := ShrincsSignForsSigningIteration.next_ready h ⟨i,by omega⟩ s
    have hr := ih (i+1) (result h j s) (by omega) hs'
    have ho := one h j s (hs hi) (fuel+total stepCost n (i+1))
    have both := (Nat.add_le_add_left hr 196590).trans ho
    rw [←Nat.add_assoc] at both
    rw [run,dif_pos hi,total,show fuel+(stepCost i+total stepCost n (i+1))=fuel+total stepCost n (i+1)+stepCost j.val by change fuel+(stepCost i+total stepCost n (i+1))=fuel+total stepCost n (i+1)+stepCost i; omega,show 196590*(n+1)=196590+196590*n by omega]
    exact both

open ShrincsSignForsRecovery (recovery afterGeneration)

theorem entry (h : Hash) (s : MachineState) (fuel : Nat) :
    1860602+calls h (execute ShrincsMachine.signImage (fuel+147328-(recovery h (afterGeneration h s)).steps) (ShrincsSignForsRecovery.result h s)) ≤ calls h (execute ShrincsMachine.signImage (fuel+1623364073) (ShrincsSignEntry.entry.toState s 4096)) := by
  let f := fuel+149666
  let u := ShrincsSignMessageHashExecution.result h s
  let v := ShrincsSignForsEntry.result h s
  let w := afterGeneration h s
  have hg := count_prefix h (ShrincsSignEntry.entry.toState s 4096) u 236089344 323508099 292355 287745 (f+1387123528+1535) (ShrincsSignMessageHashExecution.execute_entry h s 0) (by decide)
  rw [(ShrincsSignForsEntry.decode_steps h s).execute (f+1387123528),calls_map] at hg
  have ht := loop h 8 0 v (by decide) (fun _ => ShrincsSignForsGeneration.initialized _) f
  rw [ShrincsSignForsSigningLoop.costs.1] at ht
  change 1572720+calls h (execute ShrincsMachine.signImage f w) ≤ _ at ht
  rw [ShrincsSecuritySignForsCosts.recovered h w (ShrincsSignForsGeneration.result_pc h s) (ShrincsSignForsGeneration.result_stack h s) fuel] at ht
  have both := (Nat.add_le_add_left ht 287745).trans hg
  rw [←Nat.add_assoc,←Nat.add_assoc,show f+1387123528+1535+236089344=fuel+1623364073 by change fuel+149666+1387123528+1535+236089344=fuel+1623364073; omega] at both
  exact both
end ShrincsGolfCandidate.ShrincsSecuritySignForsGenerationCosts
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignForsGenerationCosts.entry
