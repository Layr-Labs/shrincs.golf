import ShrincsGolfCandidate.Match.Machine.HybridSafe
import ShrincsGolfCandidate.Match.Machine.FtsTools

/-! # Cold-guest run combinators (`GuestRun.lean`)

Moved verbatim out of `OpenCold.lean` (which now only re-exports it) so that the cold-guest tree proofs
(`TreeCold*`) need only `HybridSafe` and `FtsTools`. -/

namespace ShrincsGolfCandidate.S2769.Machine.SgNatWrap

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (seqM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem natExitClob_sub_entry : ∀ r ∈ natExitClob, r ∈ natEntryRegs := by decide

theorem natPostGuest_ret {h0 h_nat h_ret g : MachineState} {clob : List Reg} {rs : List (Nat × Nat)}
    (hm0 : SgHostMatches h0 g)
    (hregs : ∀ r ∈ natEntryRegs, h_nat.getReg r = g.getReg r)
    (hmem : ∀ a, h_nat.getMem a = h0.getMem a)
    (hret_regs : RegsPreserved clob h_nat h_ret)
    (hret_mem : MemEqOutside rs h_nat h_ret) :
    Ret g (natPostGuest g h_ret) clob rs := by
  refine ⟨natPostGuest_pc g h_ret, fun r hr => ?_, fun a ha => ?_⟩
  · by_cases hcl : r ∈ natExitClob
    · rw [natPostGuest_getReg_clob hcl, hret_regs r hr, hregs r (natExitClob_sub_entry r hcl)]
    · exact natPostGuest_getReg_keep hcl
  · by_cases hsa : SafeWord a
    · rw [natPostGuest_getMem_safe hsa, hret_mem a ha, hmem a, hm0.memH a hsa]
    · exact natPostGuest_getMem_unsafe hsa

theorem memEqOutside_vm_safe {h_nat h_ret : MachineState} {rs : List (Nat × Nat)}
    (hmem : MemEqOutside rs h_nat h_ret)
    (hdisj : ∀ r ∈ rs, r.2 ≤ VM_LO ∨ VM_HI ≤ r.1) :
    ∀ a : Word, ¬SafeWord a → h_ret.getMem a = h_nat.getMem a := fun a hns => by
  unfold SafeWord at hns
  apply hmem a
  intro r hr
  rcases hdisj r hr with h1 | h2
  · right; omega
  · left; omega

theorem vm_regs_of_ret {h_nat h_ret : MachineState} {clob : List Reg}
    (hret_regs : RegsPreserved clob h_nat h_ret)
    (hcl : ∀ r ∈ clob, r ≠ .x8 ∧ r ≠ .x9 ∧ r ≠ .x20)
    (hs0 : h_nat.getReg .x8 = 0xfce000#64) (hs1 : h_nat.getReg .x9 = SG_VM_REGS)
    (hs4 : h_nat.getReg .x20 = SG_PC_HANDLERS_BASE) :
    h_ret.getReg .x8 = 0xfce000#64 ∧ h_ret.getReg .x9 = SG_VM_REGS ∧
    h_ret.getReg .x20 = SG_PC_HANDLERS_BASE :=
  ⟨(hret_regs .x8 fun h => (hcl .x8 h).1 rfl).trans hs0,
   (hret_regs .x9 fun h => (hcl .x9 h).2.1 rfl).trans hs1,
   (hret_regs .x20 fun h => (hcl .x20 h).2.2 rfl).trans hs4⟩

theorem h_nat_mem_safe {h0 h_nat g : MachineState} (hm0 : SgHostMatches h0 g)
    (hmem : ∀ a, h_nat.getMem a = h0.getMem a) {a : Word} (ha : SafeWord a) :
    h_nat.getMem a = g.getMem a := (hmem a).trans (hm0.memH a ha)

end ShrincsGolfCandidate.S2769.Machine.SgNatWrap

namespace ShrincsGolfCandidate.S2769.Machine.Open3
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (seqM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def GuestRun (s : MachineState) {α : Type} (p : OracleComp HashSpec α) (K B : Nat) (P : MachineState → α → Prop) : Prop :=
  HybRun s p K (fun t a c => P t a ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + K ∧ c.blocks ≤ B)

variable {α β : Type} {s t : MachineState} {K K' B B' : Nat}

theorem GuestRun.mono {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop} (h : GuestRun s p K B P) (hK : K ≤ K') (hB : B ≤ B') (hP : ∀ t a, P t a → Q t a) :
    GuestRun s p K' B' Q := HybRun.conseq h hK fun t a c hc _ => ⟨hP t a hc.1, by omega, by omega⟩

theorem GuestRun.ret {a : α} {P : MachineState → α → Prop} (h : P s a) : GuestRun s (pure a) 0 0 P :=
  (HybRun.ret a).conseq le_rfl fun t b c hc _ => by
    obtain ⟨rfl, rfl, rfl⟩ := hc; exact ⟨h, Nat.zero_le _, le_rfl⟩

theorem GuestRun.steps {p : OracleComp HashSpec α} {P : MachineState → α → Prop} {k c : Nat} (hs : ColdSteps s k c t) (hk : k ≤ c) (h : GuestRun t p K B P) :
    GuestRun s p (30 * c + K) B P :=
  (HybRun.steps_then hs h).conseq (by omega) fun u a c' hc _ => by
    obtain ⟨c0,c1,_,hcy,hbl,_,⟨h1,h2,h3⟩,_,rfl⟩ := hc
    exact ⟨h1, by simp only [ExecCost.add,hbl,Nat.zero_add]; omega, by simp only [ExecCost.add,hbl,Nat.zero_add]; omega⟩

theorem GuestRun.bind {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β} {P : MachineState → α → Prop} {Q : MachineState → β → Prop}
    (h : GuestRun s p K B P) (h' : ∀ t a, P t a → GuestRun t (f a) K' B' Q) : GuestRun s (p >>= f) (K + K') (B + B') Q :=
  (HybRun.bind h (P₂ := fun _ _ _ t a c => Q t a ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + K' ∧ c.blocks ≤ B')
    fun t a _ hc _ => h' t a hc.1).conseq le_rfl fun u b c hc _ => by
    obtain ⟨_, _, c1, c2, ⟨_, h2, h3⟩, _, ⟨h4, h5, h6⟩, _, rfl⟩ := hc
    exact ⟨h4, by simp only [ExecCost.add, Nat.mul_add]; omega, by simp only [ExecCost.add]; omega⟩

/-- Ordinary steps after a run. -/
theorem GuestRun.andThen {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop} {c : Nat} (h : GuestRun s p K B P)
    (h' : ∀ t a, P t a → ∃ u k, k ≤ c ∧ ColdSteps t k c u ∧ Q u a) : GuestRun s p (K + 30*c) B Q := by
  have h2 : GuestRun s (p >>= pure) (K + 30*c) (B + 0) Q := GuestRun.bind h fun t a ha => by
    obtain ⟨u, k, hk, hs, hq⟩ := h' t a ha
    exact GuestRun.steps hs hk (GuestRun.ret hq)
  rwa [bind_pure] at h2

/-- A loop: `Inv i as` holds at its head (after the last round: behind it). -/
theorem GuestRun.seq {f : Nat → OracleComp HashSpec α} {n : Nat} (Inv : Nat → List α → MachineState → Prop)
    (h : ∀ i as u, i < n → as.length = i → Inv i as u → GuestRun u (f i) K B fun t a => Inv (i + 1) (as ++ [a]) t) (h0 : Inv 0 [] s) :
    GuestRun s (seqM f n 0) (n * K) (n * B) fun t as => as.length = n ∧ Inv n as t := by
  have key : ∀ m i as u, i + m = n → as.length = i → Inv i as u →
      GuestRun u (seqM f m i) (m * K) (m * B) fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t := by
    intro m
    induction m with
    | zero => intro i as u hi hl hI; obtain rfl : i = n := by omega
              simp only [Nat.zero_mul]; exact GuestRun.ret (by simpa using ⟨hl, hI⟩)
    | succ m ih =>
      intro i as u hi hl hI
      have h1 := GuestRun.bind (h i as u (by omega) hl hI) (f := fun a => seqM f m (i + 1) >>= fun bs => pure (a :: bs)) (K' := m * K) (B' := m * B)
        (Q := fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t) fun t a ha => by
          have h2 := GuestRun.bind (ih (i + 1) (as ++ [a]) t (by omega) (by simp [hl]) ha) (f := fun bs => pure (a :: bs)) (K' := 0) (B' := 0)
            (Q := fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t) fun t bs hb => GuestRun.ret (by simpa using hb)
          simpa only [Nat.add_zero] using h2
      exact h1.mono (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega) fun _ _ h => h
  simpa using key n 0 [] s (by omega) rfl h0

theorem safe8 {a : Nat} (h8 : a % 8 = 0) (h : a + 8 ≤ 0x1000000)
    (bound : a < 0xfd0000 ∨ 0xfe0000 ≤ a) : safeAccessValid (BitVec.ofNat 64 a) 8 = true :=
  safeAccessValid_of_accessValid (FtsOwn.av8 h8 h) (by
    unfold SafeWord; rw [bv_ofNat_toNat_of_lt (by omega)]; exact bound)

end ShrincsGolfCandidate.S2769.Machine.Open3
