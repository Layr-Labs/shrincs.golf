import ShrincsGolfCandidate.BigRung.M.Ver.VTreeEntry
import ShrincsGolfCandidate.BigRung.M.Ver.VTreeFPK

namespace ShrincsGolfCandidate.BigRung.M.Ver.VTREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv (Reaches Region CB NB GB FB Frame RegsPreserved read128)

def Writes (a : Word) : Prop := CB.contains a ∨ (NB.sub 0 40).contains a ∨ GB.contains a ∨ FB.contains a

def clobbers : List Reg := [.x3,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,
  .x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31]

structure Post (H : Hash) (tree : Fin 4) (rho : ℕ) (s t : MachineState) : Prop where
  root : read128 t 200 = Spec.eval H (prog s tree rho)
  frame : ∀ a, ¬ Writes a → t.getMem a = s.getMem a
  cb : t.getMem 176 = 0 ∧ t.getMem 184 = 0
  regs : RegsPreserved s t clobbers

def fromChild (s : MachineState) (tree : Fin 4) (pk : BitVec 128) :=
  Spec.climb (Spec.fnodeWord (index s)) (128*tree+child s tree) (siblings s tree) 0 pk 7

theorem prog_parts (s : MachineState) (tree : Fin 4) (rho : ℕ) : prog s tree rho = (do
    let ends ← groupsProg s tree rho
    let a ← Spec.ask (Spec.packQuery (Spec.wordAF 10 (128*tree+child s tree) 0 (index s)) ends)
    fromChild s tree (Spec.T128 a)) := by
  simp only [prog,Spec.verifyTree,Spec.childFromSig,bind_assoc,pure_bind,show Spec.frozen.n = 128 from rfl,
    Nat.mul_comm (tree:ℕ) 128]; rfl

theorem pathPre {tree rho s ends j k} (p : Pre tree rho s) (h : Head p.input ends 7 11 j)
    (frame : Frame j k (NB.sub 8 32)) (regs : ∀ r, watched r = true → k.getReg r = j.getReg r) :
    PathPre tree (index s) (child s tree) (siblings s tree) k := by
  have ht := tree.isLt
  have high (a : Word) (ha : 1280 ≤ a.toNat) : k.getMem a = s.getMem a :=
    (frame _ (by change ¬ (200 ≤ a.toNat ∧ a.toNat < 232); omega)).trans (h.high _ ha)
  refine ⟨ht,p.idx,p.ct,?_,(regs _ rfl).trans h.gc,?_,?_,?_,?_,?_,?_⟩
  · rw [high 1280 (by decide)]; simp only [index,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · apply (regs _ rfl).trans; apply h.cur.trans; exact congrArg D (by change 2064+288*(tree:ℕ)+16*11 = 2240+288*(tree:ℕ); omega)
  · intro level hl
    rw [siblings,range_get _ 7 level hl 0,read128,read128]
    have lo : 1280 ≤ (D (pathBase tree + 16*level)).toNat := by rw [VLAYER.toNat_ofNat_lt (by unfold pathBase; omega)]; unfold pathBase; omega
    have upper : 1280 ≤ (D (pathBase tree + 16*level)+8).toNat := by
      rw [show (8:Word) = D 8 from rfl,← BitVec.ofNat_add,VLAYER.toNat_ofNat_lt (by unfold pathBase; omega)]; unfold pathBase; omega
    rw [high _ upper,high _ lo]
  · exact (frame _ (by decide)).trans ((h.frame _ (by decide) (by decide) (by decide)).trans p.nb.1)
  · exact (frame _ (by decide)).trans ((h.frame _ (by decide) (by decide) (by decide)).trans p.nb.2.1)
  · exact (frame _ (by decide)).trans ((h.frame _ (by decide) (by decide) (by decide)).trans p.nb.2.2)
  · rw [regs _ rfl,h.savedRegs .x1 rfl]; exact p.link

theorem contract {image : Image} (B : Blocks image) (H : Hash) (tree : Fin 4) (rho : ℕ) :
    ∀ s, s.pc = B.entry → Pre tree rho s →
      ∃ t k c, Reaches H image s t k c (Spec.qtrace H (prog s tree rho)) ∧ k ≤ 2604 ∧ c ≤ 19123 ∧
        t.pc = s.getReg .x1 ∧ Post H tree rho s t := by
  intro s pc p
  obtain ⟨j,rJ,pcJ,hj⟩ := throughGroups B H tree rho s pc p
  obtain ⟨l,rL,pcL,node,frame,regs⟩ := childHash B H p.input pcJ hj
  obtain ⟨t,k,c,hk,hc,rT,post⟩ := finish B H (index s) tree (child s tree) (siblings s tree) l pcL (pathPre p hj frame regs)
  let q := pkQuery p.input (Spec.eval H (groupsProg s tree rho))
  have tailEq : climbProg (index s) tree (child s tree) (siblings s tree) l = fromChild s tree (Spec.T128 (H q)) := by
    rw [climbProg,node]; rfl
  have trace : Spec.qtrace H (prog s tree rho) = Spec.qtrace H (groupsProg s tree rho) ++ [q] ++
      Spec.qtrace H (climbProg (index s) tree (child s tree) (siblings s tree) l) := by
    rw [prog_parts,tailEq]; simp only [Spec.qtrace_bind,Spec.eval_ask,Spec.qtrace_ask,List.append_assoc,List.singleton_append]; rfl
  have result : Spec.eval H (prog s tree rho) = Spec.eval H (climbProg (index s) tree (child s tree) (siblings s tree) l) := by
    rw [prog_parts,tailEq]; simp only [Spec.eval_bind,Spec.eval_ask]; rfl
  refine ⟨t,_,_,((rJ.trans rL).trans rT).of_eq rfl rfl trace.symm,by omega,by omega,
    post.pc.trans ((regs _ rfl).trans (hj.savedRegs .x1 rfl)),post.root.trans result.symm,?_,?_,?_⟩
  · intro a ha
    have cb : ¬ CB.contains a := fun hm => ha (Or.inl hm)
    have nb : ¬ (NB.sub 0 40).contains a := fun hm => ha (Or.inr (Or.inl hm))
    have gb : ¬ Buffer.gb.inside a := fun hm => ha (Or.inr (Or.inr (Or.inl hm)))
    have fb : ¬ Buffer.fb.inside a := fun hm => ha (Or.inr (Or.inr (Or.inr hm)))
    exact (post.frame a nb).trans ((frame a (fun hm => nb (Region.contains_of_subset (by decide) hm))).trans
      (hj.frame a (Or.inl cb) gb fb))
  · exact ⟨(post.frame _ (by decide)).trans ((frame _ (by decide)).trans hj.pads.1),
      (post.frame _ (by decide)).trans ((frame _ (by decide)).trans hj.pads.2)⟩
  · intro r hr
    by_cases zero : r = .x0
    · subst r; rfl
    · have kept : saved r = true := by cases r <;> first | rfl | contradiction
      apply (post.regs r (by cases r <;> simp [saved] at kept <;> decide)).trans
      exact (regs r (by cases r <;> simp [saved] at kept <;> rfl)).trans (hj.savedRegs r kept)

end ShrincsGolfCandidate.BigRung.M.Ver.VTREE

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.VTREE.contract
