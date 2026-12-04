import ShrincsGolfCandidate.BigRung.M.Ver.VTree
import ShrincsGolfCandidate.BigRung.M.Ver.Blocks.VTREE
import ShrincsGolfCandidate.BigRung.M.Ver.Blocks._start
import ShrincsGolfCandidate.BigRung.M.Ver.StartTreeCall

namespace ShrincsGolfCandidate.BigRung.M.Ver.VTREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

theorem treeHyp {image : Image} (B : Blocks image) : Start.TreeHyp image B.entry := by
  intro H tree rho s pc p
  have pre : Pre tree rho s := ⟨p.a0,p.idx,p.ct,p.rank,p.rev,p.word,p.cb,p.nb,p.link⟩
  obtain ⟨t,k,c,run,hk,hc,ret,post⟩ := contract B H tree rho s pc pre
  exact ⟨t,k,c,run,by omega,by omega,ret,post.root,post.frame,post.cb,post.regs _ (by decide),post.regs _ (by decide)⟩

theorem verifyTreeCall : Start.TreeHyp Image.verifyImage Ver.Blocks.Verify.start.vtree := treeHyp Ver.Blocks.Verify.vtree

end ShrincsGolfCandidate.BigRung.M.Ver.VTREE

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.VTREE.verifyTreeCall
