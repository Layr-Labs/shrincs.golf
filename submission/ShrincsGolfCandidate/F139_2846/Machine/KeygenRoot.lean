import ShrincsGolfCandidate.F139_2846.Machine.KeygenAssemble
import ShrincsGolfCandidate.F139_2846.Machine.KeygenTree

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenRoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeBase

/-- Connect the root invocation to the recursive XMSS proof once the leaf
    subroutine satisfies its specification. -/
theorem root (hLeaf : LeafRun) (sk : SecretKey) : KeygenAssemble.RootRun sk := by
  intro s hpc hra hsp hh _ hlf hsave hseed0 hseed1
  let sp : Nat := 0xfffff0
  have hTree := KeygenTree.subtree hLeaf (skSeedOf sk) 8 0 sp s
    (by decide) (by decide) (by decide) (by decide) (by decide) hpc hsp hh hlf hseed0 hseed1
  rw [KeygenTreeIdeal.keygen_eq]
  refine (hTree.map (fun a => packNode16 (loNode a))).conseq (by decide) ?_
  rintro t pk c ⟨a, hp, rfl⟩ _
  refine ⟨by rw [hp.pc, hra]; rfl, (hp.regs .x2 (by decide)).trans hsp,
    (hp.mem (0xfffff8#64) (by decide)).trans hsave, ⟨a, hp.answer, rfl⟩, ?_, ?_⟩
  · exact hp.cycles_le.trans (by decide)
  · exact hp.blocks_le.trans (by decide)

end ShrincsGolfCandidate.F139_2846.Machine.KeygenRoot
