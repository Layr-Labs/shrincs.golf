import ShrincsGolfCandidate.Match.Machine.TreeColdSearch
import ShrincsGolfCandidate.Match.Machine.SparseSpec
import ShrincsGolfCandidate.Match.Machine.NatInst

set_option Elab.async false

/-! # `SparseTree` (PR 898 port, unit HT-3): the top tree with its sparse checkpoints under the Hybrid VM

898 proves `SparseTreeSpec` (a `SimRun signImage`) by running the guest `ht_tree` natively. Ours runs the cold guest
`ht_tree` (LEAF's `TreeCold.guest_ht_tree_3`) with the native top-tree search (`TreeCold.coldMs3`) under the Hybrid VM.
`SparseTreeSpecHyb` is 898's `SparseTreeSpec` with `HybRun` in place of `SimRun signImage` and our cold budget. -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.Open3

set_option maxRecDepth 8000

theorem sparse_budget : SPARSE_CYC_HYB = 600 + TreeCold.trCycCold3 + 120 + (TreeCold.K3Cold + 390) ∧
    SPARSE_BL_HYB = TreeCold.trBlCold3 + (htShape 3).hard := ⟨rfl, rfl⟩

/-- LEAF's per-leaf slots give the scheme-level cache predicate. -/
theorem sparseCacheAt_of_slots {t : MachineState} {p : VT × VT} {cache : Sparse.Cache}
    (h : ∀ lf < htN 3, TreeCold.SparseSlotsAt t lf (cache.getD lf [])) : SparseCacheAt t ⟨p, cache⟩ :=
  ⟨fun lf hl c hc k hk => (h lf hl c hc k hk).1,
   fun lf hl c hc k hk => FtsOwn.nd_iff.mpr (h lf hl c hc k hk).2⟩

/-- **`sparseTree_spec`** (our form): the cold guest top tree with the native search. -/
theorem sparseTree_spec : SparseTreeSpecHyb := by
  intro s seed m tab hpc hm hm8 hmlo hmhi htab ht8 htlo hthi hseed hsp ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have hR : RO_R0 = 0xffe4f0 := rfl
  have hspn : (s.getReg .x2).toNat = 0xffe4f0 := by rw [hsp, hR]; rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hVH : VM_HI = 0xfe0000 := rfl
  have hst : StackMS s 272 := by
    unfold StackMS; rw [hspn, hMB]; decide
  have hvm : VM_HI + 272 ≤ (s.getReg .x2).toNat := by rw [hspn, hVH]; decide
  have hc3 : tab.toNat + 8 * msCount 3 ≤ MEMORY_BYTES := by
    have : msCount 3 = 80 := rfl
    omega
  have G := TreeCold.guest_ht_tree_3 TreeCold.coldMs3 s seed m tab hpc hm hm8 hmlo hmhi htab ht8 htlo hc3 hseed hst hvm
    ha0 ha1 ha2 ha3 ha4 ha5 ha6
  unfold GuestRun at G
  refine HybRun.conseq G (by rw [sparse_budget.1]) fun t r c hc _ => ?_
  obtain ⟨⟨hret, hsl, htop⟩, hcy, hbl⟩ := hc
  refine ⟨hret, ⟨by rw [sparse_budget.1]; exact hcy, by rw [sparse_budget.2]; exact hbl⟩, ?_⟩
  rcases hq : r.1.top with _ | p
  · simpa only [hq] using htop
  · simp only [hq] at htop ⊢
    exact ⟨htop.1, htop.2, sparseCacheAt_of_slots hsl⟩

end ShrincsGolfCandidate.S2769.Machine
