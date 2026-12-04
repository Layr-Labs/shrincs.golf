import ShrincsGolfCandidate.BigRung.M.Main.SignForestCall

namespace ShrincsGolfCandidate.BigRung.M.Main.SignStart

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv (Reaches read128)
open ShrincsGolfCandidate.BigRung.Spec
open SignContracts

theorem PackedTree.transfer {s t j part} (p : PackedTree s j part)
    (slots : ∀ z, 1+18*j.val ≤ z → z < 19+18*j.val → sigSlot t z = sigSlot s z)
    (bits : ∀ b, 117+11*j.val ≤ b → b < 128+11*j.val → Rv.tailBit t b = Rv.tailBit s b) : PackedTree t j part := by
  constructor
  · intro u hu; change u < 11 at hu
    exact ⟨(slots (1+18*j.val+u) (by omega) (by omega)).trans (p.value u hu).1,
      (bits (117+11*j.val+u) (by omega) (by omega)).trans (p.value u hu).2⟩
  · intro e he; change e < 7 at he
    exact (slots (1+18*j.val+11+e) (by omega) (by omega)).trans (p.path e he)

theorem Prefix.transfer {H sk R n d done s t} (p : Prefix H sk R n d done s)
    (slots : ∀ z < 73, sigSlot t z = sigSlot s z)
    (bits : ∀ b < 256, Rv.tailBit t b = Rv.tailBit s b) : Prefix H sk R n d done t := by
  refine ⟨(slots 0 (by decide)).trans p.rand,?_,fun b hb h => (bits b hb).trans (p.tail b hb h)⟩
  intro j hj; have four : j.val < 4 := j.isLt
  exact (p.tree j hj).transfer (fun z hl hh => slots z (by omega)) (fun b hl hh => bits b (by omega))

private def RootSlot (j : ℕ) (a : Word) : Prop := 712+16*j ≤ a.toNat ∧ a.toNat < 728+16*j

local macro "geom" : tactic => `(tactic|
  (simp only [Temp,Scratch,treeSlots,InSlots,InTail,RootSlot,rootAddr,Layers.CoreAddr,
    Rv.Region.contains,Rv.LV,BitVec.toNat_ofNat,BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl] at *; omega))

theorem saveRoot {H sk R n d s v} (j : Fin FOREST_TREES) (inv : ForestInv H sk R n d j s)
    (exit : TreeExit H sk d j s v) :
    ∃ t, Reaches H Image.signImage v t 9 9 [] ∧
      t.pc = fb.start.search.entry + (if j.val + 1 = 4 then 256 else 200) ∧
      t.getReg .x8 = BitVec.ofNat 64 (j.val+1) ∧ ForestInv H sk R n d (j.val+1) t := by
  have four : j.val < 4 := j.isLt
  obtain ⟨_,addr₀,addr₁⟩ := indexAddr_eq exit.ix
  obtain ⟨w,save,pc,ix,limit,sp,mem⟩ := fb.save v exit.pc (by rw [addr₀,addr₁]; fin_cases j <;> decide)
  have branch := Dig.DECODE.bne_steps (fb.back w pc)
  let dest := fb.start.search.entry + (if j.val+1 = 4 then 256 else 200)
  have branchPC : (if w.getReg .x8 ≠ w.getReg .x6 then w.pc + signExtend13 0x1fcc else w.pc + 4) = dest := by
    rw [ix,exit.ix,limit,pc]; fin_cases j <;> rfl
  rw [branchPC] at branch
  let t := w.setPC dest
  have data (a : Word) : t.getMem a = if a = rootAddr j + 8 then v.getMem 8200 else
      if a = rootAddr j then v.getMem 8192 else v.getMem a := by rw [← addr₁, ← addr₀]; exact mem a
  have outside (a : Word) (ha : ¬ RootSlot j a) : t.getMem a = v.getMem a := by
    rw [data,if_neg _,if_neg _] <;> rintro rfl <;> apply ha <;> geom
  have frame (a : Word) (ht : ¬ Temp a) (hs : ¬ treeSlots j a) (hb : ¬ InTail a) (hr : ¬ RootSlot j a) :
      t.getMem a = s.getMem a := (outside a hr).trans (exit.mem a ht hs hb)
  have tail (b : ℕ) (hb : b < 256) : Rv.tailBit t b = Rv.tailBit v b :=
    tail_same hb (fun a ha => outside a (by geom))
  have oldSlot (z : ℕ) (hz : z < 1+18*j.val) : sigSlot t z = sigSlot s z :=
    slot_same (by omega) (fun a ha => frame a (by geom) (by geom) (by geom) (by geom))
  have root (i : Fin FOREST_TREES) (hi : i.val < j.val+1) : read128 t (rootAddr i) = (eval H (treeProg sk d i)).1 := by
    by_cases same : i = j
    · subst i; unfold read128; rw [data,data,if_pos rfl,if_neg _,if_pos rfl]; exact exit.root
      fin_cases j <;> decide
    · have lt : i.val < j.val := by have ne : i.val ≠ j.val := fun e => same (Fin.ext e); omega
      rw [← inv.root i lt]; unfold read128; rw [frame,frame] <;> geom
  refine ⟨t,((Reaches.of_steps save).trans (Reaches.of_steps branch)).of_eq rfl rfl rfl,rfl,?_,
    ⟨⟨(oldSlot 0 (by omega)).trans inv.rand,?_,?_⟩,sp.trans (exit.sp.trans inv.sp),?_,?_,?_,?_,?_,root⟩⟩
  · change w.getReg .x8 = _; rw [ix,exit.ix]; fin_cases j <;> rfl
  · intro i hi; by_cases eq : i = j
    · subst i; exact exit.packed.transfer
        (fun z hl hh => slot_same (by omega) (fun a ha => outside a (by geom))) (fun b hl hh => tail b (by omega))
    · have lt : i.val < j.val := by have ne : i.val ≠ j.val := fun e => eq (Fin.ext e); omega
      exact (inv.tree i lt).transfer (fun z hl hh => oldSlot z (by omega))
        (fun b hl hh => (tail b (by omega)).trans (exit.bits b (by omega) (Or.inl (by omega))))
  · intro b hb h; rw [tail b hb,exit.bits b hb (by omega)]; exact inv.tail b hb (by omega)
  · exact inv.fixed.transfer (fun a ha => frame a (by geom) (by geom) (by geom) (by geom))
  · intro i; have hi : i.val < 4 := i.isLt; rw [frame]; exact inv.ct i
    all_goals geom
  · intro i; have hi : i.val < 4 := i.isLt; rw [frame]; exact inv.rho i
    all_goals geom
  · intro i; have hi := i.isLt; rw [frame]; exact inv.pad i
    all_goals geom
  · intro a hl hh; rw [frame]; exact inv.fresh a (by omega) hh
    all_goals geom

theorem forestStep {H sk R n d s} (tree : StreefSpec H fb.tree sk) (j : Fin FOREST_TREES)
    (hn : n < DIGEST_CUTOFF) (admit : Admissible d) (inv : ForestInv H sk R n d j s)
    (pc : s.pc = fb.start.search.entry + 200) (ix : s.getReg .x8 = BitVec.ofNat 64 j) :
    ∃ t k cy, Reaches H Image.signImage s t k cy (qtrace H (treeProg sk d j)) ∧
      k ≤ 2^30+1016 ∧ cy ≤ 2^31+1016 ∧ t.pc = fb.start.search.entry + (if j.val+1=4 then 256 else 200) ∧
      t.getReg .x8 = BitVec.ofNat 64 (j.val+1) ∧ ForestInv H sk R n d (j.val+1) t := by
  obtain ⟨v,k,cy,run,ks,cs,post⟩ := treeCalls tree j hn admit inv pc ix
  obtain ⟨t,back,next,i,inv'⟩ := saveRoot j inv post
  exact ⟨_,_,_,(run.trans back).of_eq rfl rfl (by simp),by omega,by omega,next,i,inv'⟩

end ShrincsGolfCandidate.BigRung.M.Main.SignStart

#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignStart.forestStep
