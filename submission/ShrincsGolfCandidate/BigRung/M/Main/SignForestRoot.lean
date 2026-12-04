import ShrincsGolfCandidate.BigRung.M.Main.SignForestStep
import ShrincsGolfCandidate.BigRung.M.Main.SignForestSpec

namespace ShrincsGolfCandidate.BigRung.M.Main.SignStart

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches read128 lo64 hi64)
open SignContracts

local instance : NeZero FOREST_TREES := ⟨by decide⟩

private theorem header (idx : BitVec 39) : BitVec.ofNat 64 idx.toNat <<< 24 ||| 12 =
    AF 12#8 0#12 0#4 (BitVec.ofNat 40 idx.toNat) := by
  have lt := idx.isLt
  apply BitVec.eq_of_toNat_eq
  rw [← wordAF_toNat 12 0 0 idx.toNat (by decide) (by decide) (by decide) (by omega)]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ofNat_toNat_lt (by omega : idx.toNat < 2^64),
    Nat.mod_eq_of_lt (by omega : idx.toNat * 2^24 < 2^64), show (12 : Word).toNat = 12 from rfl]
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by decide : 12 < 2^24)]; unfold wordAF; omega

private theorem frootQuery_setup {H sk R n d s u} (inv : ForestInv H sk R n d 4 s)
    (mem : ∀ a : Word, u.getMem a = if a = 704 then s.getMem 1280 <<< 24 ||| 12 else s.getMem a)
    (a0 : u.getReg .x10 = 704) (a1 : u.getReg .x11 = 128) : Lib.HN.query u = frootInput H sk d := by
  have hb : Lib.HN.blocks u = 1 := by rw [Lib.HN.blocks,a1]; rfl
  have lo (j : Fin FOREST_TREES) : s.getMem (rootAddr j) = lo64 (treeRoot H sk d j) := by
    simpa [read128] using congrArg lo64 (inv.root j j.isLt)
  have hi (j : Fin FOREST_TREES) : s.getMem (rootAddr j + 8) = hi64 (treeRoot H sk d j) := by
    simpa [read128] using congrArg hi64 (inv.root j j.isLt)
  rw [Lib.HN.query,hb,a0]
  change queryOfWords 1 [u.getMem 704,u.getMem 712,u.getMem 720,u.getMem 728,u.getMem 736,u.getMem 744,
    u.getMem 752,u.getMem 760,u.getMem 768,u.getMem 776,u.getMem 784,u.getMem 792,u.getMem 800,
    u.getMem 808,u.getMem 816,u.getMem 824] = _
  simp (config := {decide := true}) only [mem,if_true,if_false]
  erw [inv.fixed.idxMem,header,lo 0,hi 0,lo 1,hi 1,lo 2,hi 2,lo 3,hi 3,
    inv.pad 0,inv.pad 1,inv.pad 2,inv.pad 3,inv.pad 4,inv.pad 5,inv.pad 6]
  exact Lib.froot_words _ _

private def RootWrites (a : Word) : Prop := a.toNat = 704 ∨ (200 ≤ a.toNat ∧ a.toNat < 232) ∨
  a.toNat = 336 ∨ a.toNat = 344

theorem froot {H sk R n d s} (hn : n < DIGEST_CUTOFF) (inv : ForestInv H sk R n d 4 s)
    (pc : s.pc = fb.start.search.entry + 256) :
    ∃ t, Reaches H Image.signImage s t 16 275 [frootInput H sk d] ∧
      Layers.Inv fb.start.search.entry sk (digestIndex d).toNat 0 (eval H (forestSpec sk d)).1 t ∧
      Prefix H sk R n d 4 t := by
  obtain ⟨u,steps,pc₁,link,a0,a1,sp₁,mem₁⟩ := fb.froot s pc
  have pre : Lib.HN.Pre u := by refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [a0,a1,link] <;> decide
  obtain ⟨v,run,ret,post⟩ := (Lib.HN.contract fb.start.search.hn H).call (Reaches.of_steps steps) pc₁ pre
  have hb : Lib.HN.blocks u = 1 := by rw [Lib.HN.blocks,a1]; rfl
  have query := frootQuery_setup inv mem₁ a0 a1
  rw [query] at post run
  obtain ⟨t,setup,pct,ix,sp₂,mem₂⟩ := fb.initLayers v (ret.trans link)
  have frame (a : Word) (ha : ¬ RootWrites a) : t.getMem a = s.getMem a := by
    rw [mem₂,if_neg _,if_neg _,post.frame,mem₁,if_neg _]
    · rintro rfl; exact ha (Or.inl rfl)
    · exact fun h => ha (.inr (.inl h))
    · rintro rfl; exact ha (.inr (.inr (.inl rfl)))
    · rintro rfl; exact ha (.inr (.inr (.inr rfl)))
  have slots (a : Word) (ha : Layers.AllSlots a) := frame a (by rw [Layers.allSlots_iff] at ha; unfold RootWrites; omega)
  have bits (b : ℕ) (hb : b < 256) := tail_same (s := s) (t := t) hb (fun a ha => frame a (by unfold InTail at ha; unfold RootWrites; omega))
  have fresh := Prefix.layersFresh inv hn
  have node : v.getMem 208 ++ v.getMem 200 = T128 (H (frootInput H sk d)) := post.node
  refine ⟨t,(run.trans (Reaches.of_steps setup)).of_eq rfl (by rw [hb]) rfl,
    ⟨pct,ix,sp₂.trans ((post.regs _ (by decide)).trans (sp₁.trans inv.sp)),?_,?_,
      inv.fixed.transfer (fun a ha => frame a (by unfold Layers.CoreAddr at ha; unfold RootWrites; dsimp only at ha; omega)),
      ⟨fun i hi a ha => (slots a (Layers.slots_all ha)).trans (fresh.slot i hi a ha),
       fun i hi b h => (bits b (Layers.bits_lt h)).trans (fresh.bit i hi b h)⟩⟩,
    inv.toPrefix.transfer (fun j hj => slot_same (by omega) (fun a ha => slots a (by
      rw [Layers.allSlots_iff]; unfold InSlots at ha; omega))) bits⟩
  · rw [forest_eval,mem₂]; simpa using congrArg lo64 node
  · rw [forest_eval,mem₂]; simpa using congrArg hi64 node

theorem signForest {H sk R n d s} (tree : StreefSpec H fb.tree sk) (hn : n < DIGEST_CUTOFF)
    (admit : Admissible d) (inv : ForestInv H sk R n d 0 s) (pc : s.pc = fb.start.search.entry + 200)
    (ix : s.getReg .x8 = 0) :
    ∃ t k cy, Reaches H Image.signImage s t k cy (qtrace H (forestSpec sk d)) ∧
      k ≤ 4*(2^30+1016)+16 ∧ cy ≤ 4*(2^31+1016)+275 ∧
      Layers.Inv fb.start.search.entry sk (digestIndex d).toNat 0 (eval H (forestSpec sk d)).1 t ∧
      Prefix H sk R n d 4 t := by
  obtain ⟨_,_,_,r0,k0,c0,pc0,i0,h0⟩ := forestStep tree 0 hn admit inv pc ix
  obtain ⟨_,_,_,r1,k1,c1,pc1,i1,h1⟩ := forestStep tree 1 hn admit h0 pc0 i0
  obtain ⟨_,_,_,r2,k2,c2,pc2,i2,h2⟩ := forestStep tree 2 hn admit h1 pc1 i1
  obtain ⟨_,_,_,r3,k3,c3,pc3,_,h3⟩ := forestStep tree 3 hn admit h2 pc2 i2
  obtain ⟨t,rr,head,sig⟩ := froot hn h3 pc3
  refine ⟨t,_,_,((((r0.trans r1).trans r2).trans r3).trans rr).of_eq rfl rfl ?_,by omega,by omega,head,sig⟩
  rw [forest_trace]; let qs := fun j : Fin FOREST_TREES => qtrace H (treeProg sk d j)
  change (((qs 0 ++ qs 1) ++ qs 2) ++ qs 3) ++ _ = [qs 0,qs 1,qs 2,qs 3].flatten ++ _
  simp [List.append_assoc]

end ShrincsGolfCandidate.BigRung.M.Main.SignStart

#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignStart.froot
#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignStart.signForest
