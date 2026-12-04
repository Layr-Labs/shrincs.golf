import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.Compact2941.RetryTrace

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Spec

/-- A digest stage enters with the current counter and the number of further trials.
One failed attempt either advances the request header or reaches the rejection halt. -/
theorem firstPassing {image : Image} {h : Hash} {pred : Nat → Bool}
    {head : Nat → Nat → MachineState → Prop} {hit : Nat → MachineState → Prop}
    {miss : MachineState → Prop} {stepLimit cycleLimit : Nat}
    (trial : ∀ i c left s, head c left s →
      ∃ k cy t, k ≤ stepLimit ∧ cy ≤ cycleLimit ∧
        Trace image (fun _ => h) i s k cy 1 1 t ∧
        (if pred c then hit c t else if left = 0 then miss t else head (c + 1) (left - 1) t)) :
    ∀ left i c s, head c left s →
      ∃ k cy t, k ≤ (left + 1) * stepLimit ∧ cy ≤ (left + 1) * cycleLimit ∧
        Trace image (fun _ => h) i s k cy (findCtrSteps pred (left + 1) c) (findCtrSteps pred (left + 1) c) t ∧
        (match findCtrAux pred (left + 1) c with | none => miss t | some x => hit x t) := by
  intro left
  induction left with
  | zero =>
    intro i c s hs
    obtain ⟨k, cy, t, hk, hc, path, dest⟩ := trial i c 0 s hs
    by_cases ok : pred c = true
    · exact ⟨k, cy, t, by simpa using hk, by simpa using hc,
        by simpa [findCtrSteps, ok] using path, by simpa [findCtrAux, ok] using dest⟩
    · exact ⟨k, cy, t, by simpa using hk, by simpa using hc,
        by simpa [findCtrSteps, ok] using path, by simpa [findCtrAux, ok] using dest⟩
  | succ left ih =>
    intro i c s hs
    obtain ⟨k, cy, t, hk, hc, path, dest⟩ := trial i c (left + 1) s hs
    by_cases ok : pred c = true
    · refine ⟨k, cy, t, ?_, ?_, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · rw [Nat.succ_mul]; omega
      · simpa only [findCtrSteps, if_pos ok] using path
      · simpa only [findCtrAux, if_pos ok] using dest
    · have again : head (c + 1) left t := by simpa [ok] using dest
      obtain ⟨k', cy', u, hk', hc', next, out⟩ := ih (i + 1) (c + 1) t again
      refine ⟨k+k', cy+cy', u, ?_, ?_, ?_, ?_⟩
      · rw [Nat.succ_mul]; exact Nat.add_le_add hk hk' |>.trans_eq (Nat.add_comm ..)
      · rw [Nat.succ_mul]; exact Nat.add_le_add hc hc' |>.trans_eq (Nat.add_comm ..)
      · simpa only [findCtrSteps, if_neg ok, Nat.add_comm k' k] using path.trans next
      · simpa only [findCtrAux, if_neg ok] using out

theorem steps_le (p : Nat → Bool) (n b : Nat) : findCtrSteps p n b ≤ n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [findCtrSteps]
    split <;> first | omega | exact Nat.add_le_add_left (ih (b+1)) 1 |>.trans (by omega)

theorem steps_found (p : Nat → Bool) {n b c : Nat} (found : findCtrAux p n b = some c) :
    findCtrSteps p n b = c - b + 1 ∧ b ≤ c := by
  induction n generalizing b with
  | zero => simp [findCtrAux] at found
  | succ n ih =>
    rw [findCtrAux] at found
    rw [findCtrSteps]
    split at found <;> rename_i condition
    · injection found with h
      rw [if_pos condition, h]
      simp
    · rw [if_neg condition]
      obtain ⟨next, bound⟩ := ih found
      omega

end ShrincsGolfCandidate.V3.Compact2941.RetryTrace
