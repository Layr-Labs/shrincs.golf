import ShrincsGolfCandidate.F139_2846.Machine.SignDigestGate

namespace ShrincsGolfCandidate.F139_2846.Machine.SignDigestTrial

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer
open ShrincsGolfCandidate.F139_2846.Machine.SignDigestRank (RankLimit)
open ShrincsGolfCandidate.F139_2846.Machine.SignDigestGate (PayloadLimit)
open ShrincsGolfCandidate.F139_2846.Machine.SignDigestQuery (Args clobbers)

abbrev ranges : List (Nat × Nat) := [(0x1000, 0x1040), (0x1180, 0x11a0)]

def TablesOutside (rank payload : Word) : Prop :=
  ∀ a ∈ [rank, rank + 8#64, payload], ∀ range ∈ ranges, a.toNat < range.1 ∨ range.2 ≤ a.toNat

theorem args_of_frame {s t : MachineState} {l : Fin 4} {lf ctr : Nat} {tree : Word} {child : BitVec 256}
    (h : Args s l lf ctr tree child) (hr : RegsPreserved clobbers s t) : Args t l lf ctr tree child :=
  ⟨(hr _ (by decide)).trans h.queryPointer, (hr _ (by decide)).trans h.answerPointer,
    (hr _ (by decide)).trans h.counter, (hr _ (by decide)).trans h.base,
    (hr _ (by decide)).trans h.tree, (hr _ (by decide)).trans h.child₀,
    (hr _ (by decide)).trans h.child₁, (hr _ (by decide)).trans h.child₂,
    (hr _ (by decide)).trans h.child₃⟩

theorem tables_of_frame {s t : MachineState} {rank payload : Word} {l : Fin 4} {target : Nat}
    (htables : TablesOutside rank payload)
    (hrank : RankLimit s rank l) (hpay : PayloadLimit s payload l target)
    (hregs : RegsPreserved clobbers s t) (hmem : MemEqOutside ranges s t) :
    RankLimit t rank l ∧ PayloadLimit t payload l target := by
  refine ⟨⟨(hregs _ (by decide)).trans hrank.address, hrank.valid0, hrank.valid1, ?_⟩,
    ⟨(hregs _ (by decide)).trans hpay.address, hpay.valid, ?_,
      (hregs _ (by decide)).trans hpay.divisor, (hregs _ (by decide)).trans hpay.targetWord⟩⟩
  · rw [hmem (rank + 8#64) (htables _ (by simp)), hmem rank (htables _ (by simp))]
    exact hrank.value
  · rw [hmem payload (htables _ (by simp))]
    exact hpay.limit

structure Compared (s t : MachineState) (l : Fin 4) (target : Nat)
    (a : BitVec 256) (cost : ExecCost) : Prop where
  pc : t.pc = (if wotsAcceptAns l a target then 0x1458#64 else 0x144c#64)
  answer : AnswerAt t a
  regs : RegsPreserved clobbers s t
  mem : MemEqOutside ranges s t
  cycles : cost.cycles ≤ 159
  blocks : cost.blocks = 1
  calls : cost.calls = 1

/-- Execute one WOTS digest trial through the rank and payload acceptance
    branches, with the answer available to the following block. -/
theorem round (s : MachineState) (l : Fin 4) (lf ctr : Nat) (tree : Word) (child : BitVec 256)
    (rank payload : Word) (target : Nat) (hpc : s.pc = 0x13e0#64)
    (hl : lf < 4096) (hc : ctr < 2 ^ 24) (ht : target < htT l) (ha : Args s l lf ctr tree child)
    (htables : TablesOutside rank payload)
    (hrank : RankLimit s rank l) (hpay : PayloadLimit s payload l target) :
    SimRun signImage s (qQuery (reqWotsDigest l.val lf ctr tree child)) 27 (Compared s · l target · ·) := by
  refine (SignDigestQuery.query s l lf ctr tree child hpc hl hc ha).then_steps_var (M := 12) ?_
  rintro t a c ⟨hp, htAns, htReg, htMem, rfl⟩ _
  obtain ⟨hr, hpay'⟩ := tables_of_frame htables hrank hpay htReg htMem
  obtain ⟨k, cyc, u, hk, hcy, huSteps, huPc, huReg, huMem⟩ :=
    SignDigestGate.gate t rank payload l a target hp
      ((htReg .x8 (by decide)).trans ha.answerPointer) htAns hr hpay' ht
  refine ⟨k, cyc, u, hk, huSteps, ⟨huPc, ?_,
    htReg.trans huReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x), ?_, ?_, rfl, rfl⟩⟩
  · simpa only [AnswerAt, MachineState.getMem, huMem] using htAns
  · intro p hp
    simpa only [MachineState.getMem, huMem] using htMem p hp
  · simp only [ExecCost.add]; omega

end ShrincsGolfCandidate.F139_2846.Machine.SignDigestTrial
