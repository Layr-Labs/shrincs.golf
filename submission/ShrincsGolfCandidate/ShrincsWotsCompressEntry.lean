import ShrincsGolfCandidate.ShrincsWotsCompressCall

/-! The completed WOTS loop satisfies the endpoint-compression call interface. -/
namespace ShrincsGolfCandidate.ShrincsWotsCompressEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsWotsOuterInvariant ShrincsWotsOuterLoop
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

theorem loop_invariant (hash : Hash) (n i : Nat) (s : MachineState) (hs : Invariant i s)
    (h : i+n ≤ 35) : Invariant (i+n) (run hash n i s hs).state := by
  induction n generalizing i s with
  | zero => simpa [run] using hs
  | succ n ih =>
    have hi : i < 35 := by omega
    let j : Fin 35 := ⟨i, hi⟩
    have hr := ih (i+1) (ShrincsWotsIteration.next hash s j (hs.digits j))
      (next_invariant hash s j hs) (by omega)
    simp only [run, dif_pos hi]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

theorem call_entry_eq (s : MachineState) (hp : s.pc = 5236)
    (hsp : s.getReg .x2 = 16776288) (h25 : s.getReg .x25 = 16776424) :
    ShrincsWotsCompressCall.entry.toState s 5236 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | exact hsp.symm | exact h25.symm | rfl
  · exact hp.symm

theorem first_layer_entry (hash : Hash) (s : MachineState) :
    ShrincsWotsCompressCall.entry.toState (ShrincsWotsFirstLayerChains.trace hash s).state 5236 =
      (ShrincsWotsFirstLayerChains.trace hash s).state := by
  have h := loop_invariant hash 35 0 (ShrincsWotsFirstLayerChains.prepared s)
    (ShrincsWotsFirstLayerChains.prepared_invariant s) (by decide)
  exact call_entry_eq _ (ShrincsWotsFirstLayerChains.exit_pc hash s) h.stack h.endpoints

end ShrincsGolfCandidate.ShrincsWotsCompressEntry
#print axioms ShrincsGolfCandidate.ShrincsWotsCompressEntry.first_layer_entry
