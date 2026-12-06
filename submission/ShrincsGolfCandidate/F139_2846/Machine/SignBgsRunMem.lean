import ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)

theorem fixed_frame (s : MachineState) (r : Result) (frame : List (Nat × Nat))
    (h : r.st.mem.all (fun kv => kv.1.base.isNone &&
      frame.any (fun rg => decide (rg.1 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < rg.2))) = true) :
    MemEqOutside frame s (r.toState s) := by
  apply SymState.memEqOutside s
  intro kv hkv a ha he
  have hh := List.all_eq_true.mp h kv hkv
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hh
  obtain ⟨rg, hrg, hlo, hhi⟩ := hh.2
  have hnil := Option.isNone_iff_eq_none.mp hh.1
  have he' : a = kv.1.off := by simpa [Addr.eval, hnil] using he
  have hout := ha rg hrg
  rw [he'] at hout
  omega

theorem slot_addr_nat (p : Word) (hp : SlotValid p) (j : Fin 3) :
    (p + BitVec.ofNat 64 (8 * j.val)).toNat = p.toNat + 8 * j.val := by
  have hj := j.isLt
  have hlim := hp.2.2
  unfold MEMORY_BYTES at hlim
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem slot_access (p : Word) (hp : SlotValid p) (j : Fin 3) :
    accessValid (p + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  have ha := hp.2.1
  have hb := hp.2.2
  have hj := j.isLt
  apply accessValid_of_nat <;> rw [slot_addr_nat p hp j] <;> omega

theorem slot_frame {s t : MachineState} {p : Word} {n : NodeC} {frame : List (Nat × Nat)}
    (hp : SlotValid p) (hs : SlotAt s p n) (hm : MemEqOutside frame s t)
    (hd : ∀ rg ∈ frame, p.toNat + 24 ≤ rg.1 ∨ rg.2 ≤ p.toNat) :
    SlotAt t p n := by
  have he (j : Fin 3) : t.getMem (p + BitVec.ofNat 64 (8 * j.val)) =
      s.getMem (p + BitVec.ofNat 64 (8 * j.val)) := by
    apply hm
    rw [slot_addr_nat p hp j]
    intro rg hrg
    have hj := j.isLt
    have hh := hd rg hrg
    omega
  have h0 := he 0
  change t.getMem (p + 0#64) = s.getMem (p + 0#64) at h0
  rw [BitVec.add_zero] at h0
  exact ⟨h0.trans hs.1, (he 1).trans hs.2.1, (he 2).trans hs.2.2⟩

/-- Expand a local write frame using containment of the half-open ranges. -/
theorem widen_frame {s t : MachineState} {small large : List (Nat × Nat)}
    (h : MemEqOutside small s t)
    (hcontain : ∀ a ∈ small, ∃ b ∈ large, b.1 ≤ a.1 ∧ a.2 ≤ b.2) :
    MemEqOutside large s t := by
  apply h.mono
  intro p hp a ha
  obtain ⟨b, hb, hlow, hhigh⟩ := hcontain a ha
  have h := hp b hb
  omega

theorem no_stores {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a)
    (frame : List (Nat × Nat)) : MemEqOutside frame s t := fun a _ => h a

theorem single_range {s t : MachineState} {lo hi lo' hi' : Nat}
    (h : MemEqOutside [(lo, hi)] s t) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    MemEqOutside [(lo', hi')] s t := by
  refine widen_frame h ?_
  intro a ha
  simp only [List.mem_singleton] at ha
  subst a
  exact ⟨(lo', hi'), by simp, hlo, hhi⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem
