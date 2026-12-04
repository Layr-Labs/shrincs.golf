import ShrincsGolfCandidate.BigRung.M.Tree.STreeContract
import ShrincsGolfCandidate.BigRung.M.Tree.Blocks.STREE
import ShrincsGolfCandidate.BigRung.M.Main.Keygen

namespace ShrincsGolfCandidate.BigRung.M.Tree.STREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec

def keygenHyp : M.Main.KEYGEN.STreeHyp Image.keygenImage where
  entry := M.Tree.Blocks.Keygen.stree.entry
  steps i := steps i none
  cycles i := cycles i none
  sbound := by decide
  bound := by decide
  contract H i s pc p := by
    have pre : Pre i none s := ⟨p.s5,p.loaded,p.tau,p.nosel,p.nopath,p.cb48,p.cb56,p.pbz,p.nbz,
      (fun _ _ h => by cases h),p.link⟩
    obtain ⟨t,run,ret,post⟩ := contract M.Tree.Blocks.Keygen.stree H i none
      (fun h => False.elim (by change 2^64-1 < size i at h; have lim := (bounds i).2.1; omega)) s pc pre
    exact ⟨t,run,ret,post.root⟩

theorem keygenEntry : keygenHyp.entry = M.Main.KEYGEN.kb.streeEntry := rfl

#print axioms keygenHyp

end ShrincsGolfCandidate.BigRung.M.Tree.STREE
