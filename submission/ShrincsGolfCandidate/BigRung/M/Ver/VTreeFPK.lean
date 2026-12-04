import ShrincsGolfCandidate.BigRung.M.Ver.VTreeState

namespace ShrincsGolfCandidate.BigRung.M.Ver.VTREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv (Reaches read128 Frame NB)

def pkQuery (d : Input) (ends : List (BitVec 129)) := Spec.packQuery (Spec.wordAF 10 d.gc 0 d.idx) ends

theorem childHash {image : Image} (B : Blocks image) (H : Hash) (d : Input) {ends s}
    (pc : s.pc = B.entry+348) (h : Head d ends 7 11 s) :
    ∃ t, Reaches H image s t 7 266 [pkQuery d ends] ∧ t.pc = B.entry+360 ∧
      read128 t 200 = Spec.T128 (H (pkQuery d ends)) ∧ Frame s t (NB.sub 8 32) ∧
      ∀ r, watched r = true → t.getReg r = s.getReg r := by
  obtain ⟨j,st,loc,jr,jm⟩ := B.childHash s pc trivial
  have a0 : j.getReg .x10 = 576 := jr _ (by decide)
  have a1 : j.getReg .x11 = 128 := jr _ (by decide)
  have link : j.getReg .x31 = B.entry+360 := jr _ (by decide)
  have blocks : Lib.HN.blocks j = 1 := by rw [Lib.HN.blocks,a1]; rfl
  have q : Lib.HN.query j = pkQuery d ends := by
    rw [Lib.HN.query,blocks,a0,pkQuery,← d.tagval (g:=0) (tag:=10) (by decide) (by decide)]
    exact pack_query .fb j _ _ h.len ((jm 576).trans h.tag) (h.packed.copy (by rw [h.len]; decide) (fun a _ => jm a))
  have pre : Lib.HN.Pre j := ⟨by rw [a1]; decide,by rw [a1]; decide,by rw [a0]; decide,by rw [a0,a1]; decide,
    by rw [link]; exact B.even 360 (by decide)⟩
  obtain ⟨t,run,ret,post⟩ := Lib.HN.contract B.hn H j loc pre
  refine ⟨t,((Reaches.of_steps st).trans run).of_eq rfl (by simp only [blocks]) (by simp only [List.nil_append,q]),
    ret.trans link,?_,fun a ha => (post.frame a ha).trans (jm a),?_⟩
  · rw [← q]; exact post.node
  · intro r hr; apply (post.regs r (by cases r <;> first | contradiction | decide)).trans
    cases r <;> first | contradiction | exact jr _ (by decide)

end ShrincsGolfCandidate.BigRung.M.Ver.VTREE

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.VTREE.childHash
