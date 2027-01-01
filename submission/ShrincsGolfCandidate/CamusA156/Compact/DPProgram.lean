-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.DPJob
import ShrincsGolfCandidate.CamusA156.Compact.DPCheck

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace DP

def schedule (k b m : Nat) : List Task → Bool
  | [] => m == 25392
  | t::ts => t.valid k b m && schedule k (b+11) t.stop ts
def code (k b : Nat) : List Task → Code
  | [] => []
  | t :: ts => t.call k b ++ code k (b+11) ts

variable {im : Image} {s : MachineState} {k b m : Nat} {ts : List Task} {l : Word}

theorem run_all (e : Located im k engines) (loc : Located im b (code k b ts))
    (c : Cursor s m) (ok : schedule k b m ts = true)
    (lo : s.getReg .x6 = l) (values : dataCheck l ts = true) :
    ∃ u, Goes im b (b+(code k b ts).length) s u (ts.map Task.cycles).sum ∧
      Window s u 0xfce680 (2^24) ∧ Cursor u 25392 := by
  induction ts generalizing s l m b with
  | nil =>
    rw [schedule,beq_iff_eq] at ok
    subst m
    exact ⟨s,.refl,.refl,c⟩
  | cons t ts ih =>
    rw [code] at loc ⊢
    rw [schedule,Bool.and_eq_true] at ok
    rw [dataCheck,Bool.and_eq_true] at values
    obtain ⟨u,g,win,cur,next⟩ := job e (front loc) c ok.1 lo values.1
    obtain ⟨v,g',win',cur'⟩ := ih (after loc) cur ok.2 next values.2
    rw [List.length_append,← Nat.add_assoc]
    exact ⟨v,g.trans g',win.trans win',cur'⟩

theorem fit_schedule : schedule 2839 2991 8250 plan = true := by decide +kernel
theorem plan_cost : (plan.map Task.cycles).sum = 68999 := by decide +kernel
theorem code_len : (code 2839 2991 plan).length = 759 := by decide +kernel
theorem engine_len : engines.length = 130 := rfl

theorem disregard (l : Word) : dataCheck l plan = true := by
  have e : dataCheck l plan = dataCheck 0 plan := rfl
  exact e.trans equal

theorem tables (e : Located im 2839 engines) (loc : Located im 2991 (code 2839 2991 plan))
    (c : Cursor s 8250) :
    ∃ u, Goes im 2991 3750 s u 68999 ∧ Window s u 0xfce680 (2^24) ∧
      Rebuilt.Clock.Local.Layer.StaticData u := by
  obtain ⟨v,g,w,c'⟩ := run_all e loc c fit_schedule rfl (disregard _)
  rw [plan_cost,code_len] at g
  exact ⟨v,g,w,c'.finish⟩

end DP
end A156.Compact
