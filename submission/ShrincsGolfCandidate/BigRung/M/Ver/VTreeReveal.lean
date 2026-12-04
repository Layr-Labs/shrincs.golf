import ShrincsGolfCandidate.BigRung.M.Ver.VTreeGroupEnd

namespace ShrincsGolfCandidate.BigRung.M.Ver.VTREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv (Reaches Region CB)

def threeActs (d : Input) (g : ℕ) (f : ℕ → ℕ) (vs : ℕ → BitVec 129) :=
  (List.range 3).mapM fun c => chainAct d g c (f c) (vs c)

theorem three {image : Image} (B : Blocks image) (H : Hash) (d : Input) {xs g u s} (f : ℕ → ℕ) (vs : ℕ → BitVec 129)
    (h : Head d xs g u s) (pc : s.pc = B.entry+88) (hu : u+3 ≤ 22) (hg : g < 7)
    (bound : ∀ c < 3, f c < 32) (sum : f 0+f 1+f 2 = 31)
    (word : ∀ c < 3, d.src.getByte (D (1392+4*g+c)) = byte (f c))
    (val : ∀ c < 3, vs c = value d.src d.tree (u+c)) :
    ∃ t, Reaches H image s t 605 4604 (Spec.qtrace H (threeActs d g f vs)) ∧ t.pc = B.entry+204 ∧
      Head d xs g (u+3) t ∧ Packed .gb (Spec.eval H (threeActs d g f vs)) t := by
  obtain ⟨j,stJ,pcJ,jr,jm⟩ := B.reset s pc trivial
  have pass : Pass s j := by
    constructor
    · intro r hr; cases r <;> first | contradiction | exact jr _ (by decide)
    · intro a _ hg; rw [jm]; exact if_neg (by rintro rfl; exact hg (by decide))
  have hj := h.move pass ((jr .x14 (by decide)).trans h.cur) ((jr .x15 (by decide)).trans h.bit)
  let act c := chainAct d g c (f c) (vs c)
  have iter {t c ends} (head : Head d xs g (u+c) t) (loc : t.pc = B.entry+96) (hc : c < 3) (reg : t.getReg .x16 = D c)
      (packed : Packed .gb ends t) (len : ends.length = c) :
      ∃ z, Reaches H image t z (46+15*f c) (46+144*f c) (Spec.qtrace H (act c)) ∧
        z.pc = (if c+1 = 3 then B.entry+204 else B.entry+96) ∧ z.getReg .x16 = D (c+1) ∧
        Head d xs g (u+(c+1)) z ∧ Packed .gb (ends++[Spec.eval H (act c)]) z := by
    simpa only [act,val c hc,Nat.add_assoc] using chain B H d head loc hc (by omega) hg (bound _ hc) reg (word _ hc) packed len
  obtain ⟨j1,r1,p1,n1,h1,b1⟩ := iter (c:=0) hj pcJ (by decide) (jr _ (by decide)) (Packed.empty (jm 568)) rfl
  obtain ⟨j2,r2,p2,n2,h2,b2⟩ := iter (c:=1) h1 p1 (by decide) n1 b1 rfl
  obtain ⟨j3,r3,p3,_,h3,b3⟩ := iter (c:=2) h2 p2 (by decide) n2 b2 rfl
  have range3 : List.range 3 = [0,1,2] := rfl
  exact ⟨j3,((((Reaches.of_steps stJ).trans r1).trans r2).trans r3).of_eq (by omega) (by omega)
    (by simp [threeActs,act,range3,List.append_assoc]),p3,h3,by simpa [threeActs,range3,act] using b3⟩

theorem gbHash {image : Image} (B : Blocks image) (H : Hash) (d : Input) {xs g u s} (ends : List (BitVec 129))
    (h : Head d xs g u s) (pc : s.pc = B.entry+204) (hg : g < 7) (packed : Packed .gb ends s) (len : ends.length = 3) :
    let q := Spec.packQuery (Spec.wordAF 8 d.gc g d.idx) ends
    ∃ t, Reaches H image s t 16 145 [q] ∧ t.pc = B.entry+272 ∧ Head d xs g u t ∧ Ready 0 15 (Spec.T129 (H q)) t := by
  obtain ⟨j,stJ,pcJ,jr,jm⟩ := B.groupHash s pc trivial
  have pass : Pass s j := by
    constructor
    · intro r hr; cases r <;> first | contradiction | exact jr _ (by decide)
    · intro a _ hg; rw [jm]; exact if_neg (by rintro rfl; exact hg (by decide))
  have hj := h.move pass ((jr .x14 (by decide)).trans h.cur) ((jr .x15 (by decide)).trans h.bit)
  have packJ : Packed .gb ends j := by
    constructor
    · intro i hi; have L := Buffer.gb.layout i (by rw [len] at hi; exact hi)
      have ne1 : Buffer.gb.low i ≠ 512 := by intro eq; have e := congrArg BitVec.toNat eq; rw [L.2.2.2.1] at e; change 512+8+16*i = 512 at e; omega
      have ne2 : Buffer.gb.high i ≠ 512 := by intro eq; have e := congrArg BitVec.toNat eq; rw [L.2.2.2.2] at e; change 512+16+16*i = 512 at e; omega
      rw [jm,jm]; simp only [overlay,if_neg ne1,if_neg ne2]; exact packed.slots _ hi
    · exact (jm Buffer.gb.bitmap).trans packed.bitmap
  have tag : j.getMem 512 = d.tag g 8 := by have eq : j.getMem 512 = bor (s.getReg .x20) 8 := jm _; rw [eq,h.base]; rfl
  have a0 : j.getReg .x10 = 512 := jr _ (by decide)
  have a1 : j.getReg .x11 = 64 := jr _ (by decide)
  have link : j.getReg .x31 = B.entry+224 := jr _ (by decide)
  have q : Lib.HC.query j = Spec.packQuery (Spec.wordAF 8 d.gc g d.idx) ends := by
    rw [Lib.HC.query,a0,← d.tagval (g:=g) (tag:=8) (by omega) (by decide)]; exact pack_query .gb j _ ends len tag packJ
  obtain ⟨l,rL,pcL,post⟩ := Lib.HC.contract B.hc H j pcJ ⟨a1,by rw [a0]; decide,by rw [a0]; decide,by rw [link]; exact B.even 224 (by decide)⟩
  have dl : Delta j l [] [] := by
    constructor
    · intro r hr; cases r <;> first | contradiction | exact post.regs _ (by decide)
    · intro a ha; apply post.frame; rcases ha with hh | rfl | rfl
      · exact fun h => hh (Region.contains_of_subset (by decide) h)
      · decide
      · decide
  have normal : Normal l (Spec.T129 (H (Lib.HC.query j))) := ⟨post.value,by rw [post.w2,BitVec.and_assoc,BitVec.and_self],post.w3⟩
  obtain ⟨t,stT,pcT,tr,tm⟩ := B.fullGroup l (pcL.trans link) trivial
  have dt : Delta l t [] [] := by
    refine ⟨?_,fun a ha => (tm a).trans (if_neg (vis_ne ha (by decide)))⟩
    intro r hr; cases r <;> first | contradiction | exact tr _ (by decide)
  refine ⟨t,(((Reaches.of_steps stJ).trans rL).trans (Reaches.of_steps stT)).of_eq rfl rfl (by simp only [List.nil_append,List.append_nil,q]),pcT,
    (hj.same dl).same dt,tr _ (by decide),tm _,?_⟩
  rw [← q]; apply normal.copy; intro a lo up; rw [tm]; exact if_neg (by rintro rfl; change 144 ≤ 136 at lo; omega)

end ShrincsGolfCandidate.BigRung.M.Ver.VTREE

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.VTREE.three
#print axioms ShrincsGolfCandidate.BigRung.M.Ver.VTREE.gbHash
