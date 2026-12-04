import ShrincsGolfCandidate.BigRung.M.Tree.SChildChains

namespace ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.M.Lib
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (CB GB Reaches RegsPreserved)

theorem loadRev {image : Image} (s : MachineState) (g : Fin 7) (gn : s.getReg .x25 = word g)
    (fetchOk : fetch image s = some (.base (.LBU .x6 .x25 1384))) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc+4 ∧ t.getReg .x6 = (s.getByte (word (1384+g))).setWidth 64 ∧
      RegsPreserved s t [.x6] ∧ Same s t := by
  have adr : s.getReg .x25 + signExtend12 1384 = word (1384+g) := by rw [gn, Nat.add_comm]; exact BitVec.ofNat_add_ofNat ..
  have valid : accessValid (word (1384+g)) 1 = true := by have := g.isLt; simp [accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_ofNat]; omega
  refine ⟨_, M.Lib.Steps.lbu fetchOk (adr ▸ valid),rfl,?_,?_,fun _ => rfl⟩
  · change (s.getByte _).setWidth 64 = _; rw [adr]
  · intro r hr; rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (by simpa [eq_comm] using hr)]

theorem beginGroup {image : Image} (B : Blocks image) (s : MachineState) (p : Params) (g : Fin 7)
    (pc : s.pc = B.entry+36) (gn : s.getReg .x25 = word g) (yes : s.getReg .x27 = word p.yes.toNat) (src : Source p s) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = B.entry+52 ∧ t.getReg .x26 = 0 ∧ t.getReg .x16 = word (p.rev g).toNat ∧
      Packed t 512 3 [] ∧ Source p t ∧ RegsPreserved s t [.x6,.x16,.x26] ∧
      ∀ a, t.getMem a = if a = 568 then 0 else s.getMem a := by
  obtain ⟨f,load,fp,fv,fr,fm⟩ := loadRev s g gn (B.rev1 s pc)
  obtain ⟨t,setup,tp,flag,zero,tr,tm⟩ := B.groupInit f (by rw [fp,pc,BitVec.add_assoc]; rfl)
  have mem : ∀ a, t.getMem a = if a = 568 then 0 else s.getMem a := fun a => by rw [tm,fm]
  refine ⟨t,load.trans setup,tp,zero,?_,Packed.empty (by rw [mem]; rfl),?_,widen (fr.trans tr) (by decide),mem⟩
  · rw [flag,fv,fr _ (by decide),yes]; exact (src.control g).1
  · apply src.move ⟨(mem 176).trans src.pad.1,(mem 184).trans src.pad.2⟩; intro a ha _; rw [mem,if_neg (by
      rintro rfl; change (568 < 128 ∨ 704 ≤ 568) at ha; omega)]

def fgQ (H : Hash) (p : Params) (g : ℕ) := packQuery (p.af 8 g) (ends H p g 3)
def grpRegs : List Reg := [.x5,.x6,.x10,.x11,.x12,.x16,.x17,.x31]

theorem compressGroup {image : Image} (B : Blocks image) (H : Hash) (p : Params) (s : MachineState) (g : Fin 7)
    (pc : s.pc = B.entry+180) (base : s.getReg .x24 = word (p.af 0 g)) (gn : s.getReg .x25 = word g)
    (sel : s.getReg .x27 = word p.yes.toNat) (src : Source p s) (pk : Packed s 512 3 (ends H p g 3)) :
    ∃ t, Reaches H image s t 20 149 [fgQ H p g] ∧ t.pc = B.entry + 228 ∧
      t.getReg .x16 = word (p.hid g).toNat ∧ t.getReg .x17 = 0 ∧ cbWords t = buffer (p.af 9 g) 0 0 (T129 (H (fgQ H p g))) ∧
      Source p t ∧ RegsPreserved s t grpRegs ∧ ∀ a, ¬ CZone a → t.getMem a = s.getMem a := by
  obtain ⟨f,setup,fp,fa,fl,link,fr,fm⟩ := B.fgrp s pc
  have len : (ends H p g 3).length = 3 := by simp [results]
  have pf := pk.move len.le (by decide) (by decide) (t := f) (by intro a lo hi; rw [fm,if_neg (by rintro rfl; change 520 ≤ 512 at lo; omega)])
  have query : HC.query f = fgQ H p g := by
    rw [HC.query,fa]; apply packedQuery_eq pf len (p.fits (by decide) (by have := g.isLt; omega)) _ (by decide)
    rw [fm,if_pos (show word 512 = 512 from rfl),base]; exact p.tag (by decide) (by have := g.isLt; omega)
  obtain ⟨u,run,up,post⟩ := HC.contract B.hc H f fp ⟨fl,fa ▸ (by decide),fa ▸ (by decide),link ▸ B.evenHC⟩
  obtain ⟨m,afterH,mp,mr,mm⟩ := B.afterHC u (up.trans link)
  have regsM := (fr.trans post.regs).trans mr
  obtain ⟨r,load,rp,rv,rr,rm⟩ := loadRev m g ((regsM _ (by decide)).trans gn) (B.rev2 m mp)
  obtain ⟨t,hidden,tp,flag,zero,tr,tm⟩ := B.hidden r (by rw [rp,mp,BitVec.add_assoc]; rfl)
  have small : ∀ a, ¬ CZone a → m.getMem a = s.getMem a := by
    intro a ha
    have ns : ¬ (CB.sub 16 32).contains a := fun h => ha (Or.inl (Rv.Region.contains_of_subset (by decide) h))
    rw [mm,if_neg (by rintro rfl; exact ha (Or.inl (by decide))),if_neg (by rintro rfl; exact ha (Or.inl (by decide))),
      post.frame a ns,fm,if_neg (by rintro rfl; exact ha (Or.inr (by decide)))]
  have pad : m.getMem 176=0 ∧ m.getMem 184=0 := by
    constructor <;> (rw [mm]; simp only [BitVec.reduceEq,if_false]; rw [post.frame _ (by decide),fm]; first | exact src.pad.1 | exact src.pad.2)
  have msrc := src.move pad (by intro a ha _; apply small; change ¬ ((128 ≤ _ ∧ _ < 192) ∨ (512 ≤ _ ∧ _ < 576)); omega)
  have htm : Same m t := fun a => (tm a).trans (rm a)
  have cb : cbWords t = buffer (p.af 9 g) 0 0 (T129 (H (fgQ H p g))) := by
    rw [cb_congr htm,buffer,← stepW_eq _ _ _ _ (by decide) (by decide),stepW_T129,cbWords_eq]
    have tag : u.getReg .x24 ||| 9 = word (p.af 9 g) := by
      rw [(fr.trans post.regs) _ (by decide),base]; exact p.tag (by decide) (by have := g.isLt; omega)
    simp only [pad.1,pad.2,mm,BitVec.reduceEq,if_true,if_false,tag,post.w0,post.w1,post.w2,post.w3]; rw [query]; rfl
  refine ⟨t, (((((Reaches.of_steps setup).trans run).trans (Reaches.of_steps afterH)).trans (Reaches.of_steps load)).trans
    (Reaches.of_steps hidden)).of_eq rfl rfl (by simp [query]),tp,?_,zero,cb,
    msrc.move (zero_pad cb) (fun a _ _ => htm a), widen ((regsM.trans rr).trans tr) (by decide), fun a ha => (htm a).trans (small a ha)⟩
  rw [flag,rv,(regsM.trans rr) _ (by decide),sel]; exact (msrc.control g).2

end ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.SCHILD.compressGroup
