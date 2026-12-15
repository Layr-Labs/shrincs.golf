import ShrincsGolfCandidate.Match.Machine.HtOpenLoop
namespace ShrincsGolfCandidate.S2769.Machine.Open3
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open FtsOwn
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2795.Machine
variable {s u v : MachineState} {lf i d : Nat} {t3 : Scheme.Top}

theorem memOne {s t : MachineState} {lo hi : Nat} (hhi : hi < 2 ^ 64) (h : ∀ a : Word, (∀ n : Nat, lo ≤ n → n < hi → a ≠ BitVec.ofNat 64 n) → t.getMem a = s.getMem a) :
    MemEqOutside [(lo, hi)] s t := fun a ha => h a (by rintro n h1 h2 rfl; have := ha _ List.mem_cons_self; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only at this; omega)

variable {F : Nat}
shrincs_block down := symRun {} (HtS.hoC 0 1) (HtS.hoP 0) 60
shrincs_block pushA := symRun {} (HtS.hoC 1 3) (HtS.hoP 1) 60
shrincs_block pushB := symRun {} (HtS.hoC 4 3) (HtS.hoP 4) 60
shrincs_block pushEnd := symRun {} (HtS.hoC 7 2) (HtS.hoP 7) 60
shrincs_block initA := symRun {} (cut 0 9) (pc 0) 60
shrincs_block initB := symRun {} (cut 9 5) (pc 9) 60
shrincs_block popB := symRun {} (cut 52 8) (pc 52) 60

structure Saved (s : MachineState) (F : Nat) (u : MachineState) : Prop where
  ra : u.getMem (W F) = s.getReg .x1
  r8 : u.getMem (W (F+8)) = s.getReg .x8
  r9 : u.getMem (W (F+16)) = s.getReg .x9
  r18 : u.getMem (W (F+24)) = s.getReg .x18
  r19 : u.getMem (W (F+32)) = s.getReg .x19
  r24 : u.getMem (W (F+40)) = s.getReg .x24

private theorem pushA_run (hp : s.pc = HtS.hoP 1) (h8 : F%8 = 0) (hm : F+48 ≤ 2^24) (x2 : s.getReg .x2 = W F) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = HtS.hoP 4 ∧ Fr [] [(F+0,F+24)] s t ∧
      t.getMem (W (F+0)) = s.getReg .x1 ∧ t.getMem (W (F+8)) = s.getReg .x8 ∧ t.getMem (W (F+16)) = s.getReg .x9 := by
  have q : ∀ i j : Nat, i < 48 → j < 48 → i ≠ j → W (F+i) ≠ W (F+j) :=
    fun i j hi hj h => HtS.ofNat_ne (by omega) (by omega) (by omega)
  have q0 : ∀ j : Nat, 0 < j → j < 48 → W F ≠ W (F+j) :=
    fun j h0 hj => HtS.ofNat_ne (by omega) (by omega) (by omega)
  have qq : ∀ j : Nat, 0 < j → j < 48 → W (F+j) ≠ W F := fun j h0 hj => (q0 j h0 hj).symm
  refine ⟨_,HtS.ho_steps 1 3 pushA (by decide) s hp ?_,rfl,⟨SymState.regsPreserved rfl _ _,memOne (by omega) fun z hz => ?_⟩,?_,?_,?_⟩
  · ev [pushA.res,x2,W,bv_ofNat_add]
    exact ⟨av8 (by omega) (by omega),av8 (by omega) (by omega),av8 (by omega) (by omega)⟩
  · simp only [Result.toState_getMem,pushA.res,memEval,Addr.eval,E.eval,x2,bv_ofNat_add,Nat.add_zero]
    iterate 3 rw [if_neg (hz _ (by omega) (by omega))]
  all_goals
    unfold W at q q0 qq x2
    simp only [W,Result.toState_getMem,pushA.res,memEval,Addr.eval,E.eval,x2,bv_ofNat_add,Nat.add_zero]
    simp [q,q0,qq]

private theorem pushB_run (hp : s.pc = HtS.hoP 4) (h8 : F%8 = 0) (hm : F+48 ≤ 2^24) (x2 : s.getReg .x2 = W F) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = HtS.hoP 7 ∧ Fr [] [(F+24,F+48)] s t ∧
      t.getMem (W (F+24)) = s.getReg .x18 ∧ t.getMem (W (F+32)) = s.getReg .x19 ∧ t.getMem (W (F+40)) = s.getReg .x24 := by
  have q : ∀ i j : Nat, i < 48 → j < 48 → i ≠ j → W (F+i) ≠ W (F+j) :=
    fun i j hi hj h => HtS.ofNat_ne (by omega) (by omega) (by omega)
  have q0 : ∀ j : Nat, 0 < j → j < 48 → W F ≠ W (F+j) :=
    fun j h0 hj => HtS.ofNat_ne (by omega) (by omega) (by omega)
  have qq : ∀ j : Nat, 0 < j → j < 48 → W (F+j) ≠ W F := fun j h0 hj => (q0 j h0 hj).symm
  refine ⟨_,HtS.ho_steps 4 3 pushB (by decide) s hp ?_,rfl,⟨SymState.regsPreserved rfl _ _,memOne (by omega) fun z hz => ?_⟩,?_,?_,?_⟩
  · ev [pushB.res,x2,W,bv_ofNat_add]
    exact ⟨av8 (by omega) (by omega),av8 (by omega) (by omega),av8 (by omega) (by omega)⟩
  · simp only [Result.toState_getMem,pushB.res,memEval,Addr.eval,E.eval,x2,bv_ofNat_add,Nat.add_zero]
    iterate 3 rw [if_neg (hz _ (by omega) (by omega))]
  all_goals
    unfold W at q q0 qq x2
    simp only [W,Result.toState_getMem,pushB.res,memEval,Addr.eval,E.eval,x2,bv_ofNat_add,Nat.add_zero]
    simp [q,q0,qq]

private theorem pushEnd_run (hp : s.pc = HtS.hoP 7) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = pc 0 ∧ Fr [.x19] [] s t ∧ t.getReg .x19 = s.getReg .x11 := by
  refine ⟨_,HtS.ho_steps 7 2 pushEnd (by decide) s hp trivial,by ev [pushEnd.res]; decide,frR rfl rfl _,?_⟩
  ev [pushEnd.res,BitVec.add_zero]

theorem pushRun (hp : s.pc = SG_PC_ht_open3) (h8 : F%8 = 0) (hm : F+48 ≤ 2^24) (sp : s.getReg .x2 = W (F+48)) :
    ∃ t, Steps signImage s 9 9 t ∧ t.pc = pc 0 ∧ t.getReg .x2 = W F ∧ t.getReg .x19 = s.getReg .x11 ∧
      Saved s F t ∧ Fr [.x2,.x19] [(F,F+48)] s t := by
  have a : Steps signImage s 1 1 (down.res.toState s) := HtS.ho_steps 0 1 down (by decide) s hp trivial
  have x2 : (down.res.toState s).getReg .x2 = W F := by
    ev [down.res,sp,W]
    rw [BitVec.ofNat_add,BitVec.add_assoc,
      show BitVec.ofNat 64 48 + 18446744073709551568#64 = 0#64 by decide,BitVec.add_zero]
  have r : RegsPreserved [.x2] s (down.res.toState s) := SymState.regsPreserved rfl _ _
  have m : ∀ a, (down.res.toState s).getMem a = s.getMem a := fun _ => rfl
  have p : (down.res.toState s).pc = HtS.hoP 1 := rfl
  generalize down.res.toState s = u at *
  obtain ⟨v,b,pb,fb,b1,b8,b9⟩ := pushA_run p h8 hm x2
  obtain ⟨w,c,pc',fc,c18,c19,c24⟩ := pushB_run pb h8 hm ((fb.1 _ (by decide)).trans x2)
  obtain ⟨t,d,pd,fd,t19⟩ := pushEnd_run pc'
  have k : ∀ i < 24, t.getMem (W (F+i)) = v.getMem (W (F+i)) := by
    intro i hi
    rw [fd.2 _ (by simp), fc.2 _ (by simp [W]; omega)]
  have l : ∀ r ≠ Reg.x2, v.getReg r = s.getReg r := fun z hz =>
    (fb.1 _ (by simp)).trans (r _ (by simpa using hz))
  refine ⟨t,((a.trans b).trans c).trans d,pd,?_,?_,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [fd.1 _ (by decide),fc.1 _ (by decide),fb.1 _ (by decide),x2]
  · rw [t19,fc.1 _ (by decide),l _ (by decide)]
  · exact (k 0 (by decide)).trans (b1.trans (r _ (by decide)))
  · exact (k 8 (by decide)).trans (b8.trans (r _ (by decide)))
  · exact (k 16 (by decide)).trans (b9.trans (r _ (by decide)))
  · exact (fd.2 _ (by simp)).trans (c18.trans (l _ (by decide)))
  · exact (fd.2 _ (by simp)).trans (c19.trans (l _ (by decide)))
  · exact (fd.2 _ (by simp)).trans (c24.trans (l _ (by decide)))
  · exact by
      intro z hz
      simp at hz
      rw [fd.1 z (by simp; tauto),fc.1 z (by simp),fb.1 z (by simp),r z (by simp; tauto)]
  · intro y hy
    simp at hy
    rw [fd.2 _ (by simp),fc.2 _ (by simp; omega),fb.2 _ (by simp; omega),m]

abbrev initC := Reg.x18 :: .x8 :: .x9 :: .x24 :: callerClob
private theorem initA_run (hp : s.pc = pc 0) (h10 : s.getReg .x10 = W lf) :
    ∃ t, Steps signImage s 9 15 t ∧ t.pc = pc 9 ∧ t.getReg .x8 = W (base lf 0) ∧
      t.getReg .x18 = hdr lf ∧ Fr initC [] s t := by
  refine ⟨_,block initA (by decide) hp trivial,rfl,?_,?_,frR rfl rfl _⟩
  · ev [initA.res,h10,W,base,SparseAt.addr,bv_ofNat_mul,bv_ofNat_add]
    congr 1
    omega
  · ev [initA.res,h10,hdr,W]
    rw [BitVec.or_comm]

private theorem initB_run (hp : s.pc = pc 9) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = pc 14 ∧ t.getReg .x9 = 0#64 ∧ t.getReg .x24 = 0#64 ∧
      Half t 19 0 ∧ Fr (.x9 :: .x24 :: callerClob) [(0x1600,0x1780)] s t := by
  refine ⟨_,block initB (by decide) hp (by simp [Result.obligs,initB.res,Oblig.all,Oblig.holds]),rfl,rfl,rfl,⟨rfl,rfl⟩,SymState.regsPreserved rfl _ _,?_⟩
  · apply SymState.memEqOutside s _
    intro kv hkv y hy
    simp only [initB.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    have := hy _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> rintro rfl <;> simp only [Addr.eval,BitVec.toNat_ofNat] at this <;> omega

theorem initRun (hp : s.pc = pc 0) (h10 : s.getReg .x10 = W lf) :
    ∃ t, Steps signImage s 14 20 t ∧ t.pc = pc 14 ∧ t.getReg .x8 = W (base lf 0) ∧ t.getReg .x9 = 0#64 ∧
      t.getReg .x18 = hdr lf ∧ t.getReg .x24 = 0#64 ∧ Half t 19 0 ∧ Fr initC [(0x1600,0x1780)] s t := by
  obtain ⟨u,a,p,x8,x18,f⟩ := initA_run hp h10
  obtain ⟨t,b,q,x9,x24,pad,g⟩ := initB_run p
  exact ⟨t,a.trans b,q,(g.1 _ (by decide)).trans x8,x9,(g.1 _ (by decide)).trans x18,x24,pad,
    f.1.trans g.1 (by decide) (by decide),fun y hy => (g.2 y hy).trans (f.2 _ (by simp))⟩

abbrev popC := [Reg.x1,.x2,.x8,.x9,.x18,.x19,.x24]
theorem popRun (hp : u.pc = pc 52) (h8 : F%8 = 0) (hm : F+48 ≤ 2^24) (sp : u.getReg .x2 = W F)
    (h : Saved s F u) (h2 : s.getReg .x2 = W (F+48)) :
    ∃ t, Steps signImage u 8 8 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ r ∈ popC, t.getReg r = s.getReg r) ∧ Fr popC [] u t := by
  refine ⟨_,block popB (by decide) hp ?_,?_,?_,frR rfl rfl _⟩
  · ev [popB.res,sp,W,bv_ofNat_add]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [popB.res,sp,bv_ofNat_add,Nat.add_zero,h.ra]; rfl
  · simp only [popC,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    ev [popB.res,sp,bv_ofNat_add,Nat.add_zero,h.ra,h.r8,h.r9,h.r18,h.r19,h.r24,h2,and_true]

/-! ### Cold VM (`ColdSteps`) lift for `Open3` frame helpers -/

section Cold

open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

private theorem pushA_run_cold (hp : s.pc = HtS.hoP 1) (h8 : F%8 = 0) (hlo : VM_HI ≤ F) (hm : F+48 ≤ 2^24) (x2 : s.getReg .x2 = W F) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = HtS.hoP 4 ∧ Fr [] [(F+0,F+24)] s t ∧
      t.getMem (W (F+0)) = s.getReg .x1 ∧ t.getMem (W (F+8)) = s.getReg .x8 ∧ t.getMem (W (F+16)) = s.getReg .x9 := by
  have q : ∀ i j : Nat, i < 48 → j < 48 → i ≠ j → W (F+i) ≠ W (F+j) :=
    fun i j hi hj h => HtS.ofNat_ne (by omega) (by omega) (by omega)
  have q0 : ∀ j : Nat, 0 < j → j < 48 → W F ≠ W (F+j) :=
    fun j h0 hj => HtS.ofNat_ne (by omega) (by omega) (by omega)
  have qq : ∀ j : Nat, 0 < j → j < 48 → W (F+j) ≠ W F := fun j h0 hj => (q0 j h0 hj).symm
  refine ⟨_,HtS.ho_steps_cold 1 3 pushA (by decide) s hp ?_,rfl,⟨SymState.regsPreserved rfl _ _,memOne (by omega) fun z hz => ?_⟩,?_,?_,?_⟩
  · evS [pushA.res,x2,W,bv_ofNat_add]
    unfold VM_HI at hlo
    exact ⟨sav8Hi (by omega) (by omega) (by omega),sav8Hi (by omega) (by omega) (by omega),sav8Hi (by omega) (by omega) (by omega)⟩
  · simp only [Result.toState_getMem,pushA.res,memEval,Addr.eval,E.eval,x2,bv_ofNat_add,Nat.add_zero]
    iterate 3 rw [if_neg (hz _ (by omega) (by omega))]
  all_goals
    unfold W at q q0 qq x2
    simp only [W,Result.toState_getMem,pushA.res,memEval,Addr.eval,E.eval,x2,bv_ofNat_add,Nat.add_zero]
    simp [q,q0,qq]

private theorem pushB_run_cold (hp : s.pc = HtS.hoP 4) (h8 : F%8 = 0) (hlo : VM_HI ≤ F) (hm : F+48 ≤ 2^24) (x2 : s.getReg .x2 = W F) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = HtS.hoP 7 ∧ Fr [] [(F+24,F+48)] s t ∧
      t.getMem (W (F+24)) = s.getReg .x18 ∧ t.getMem (W (F+32)) = s.getReg .x19 ∧ t.getMem (W (F+40)) = s.getReg .x24 := by
  have q : ∀ i j : Nat, i < 48 → j < 48 → i ≠ j → W (F+i) ≠ W (F+j) :=
    fun i j hi hj h => HtS.ofNat_ne (by omega) (by omega) (by omega)
  have q0 : ∀ j : Nat, 0 < j → j < 48 → W F ≠ W (F+j) :=
    fun j h0 hj => HtS.ofNat_ne (by omega) (by omega) (by omega)
  have qq : ∀ j : Nat, 0 < j → j < 48 → W (F+j) ≠ W F := fun j h0 hj => (q0 j h0 hj).symm
  refine ⟨_,HtS.ho_steps_cold 4 3 pushB (by decide) s hp ?_,rfl,⟨SymState.regsPreserved rfl _ _,memOne (by omega) fun z hz => ?_⟩,?_,?_,?_⟩
  · evS [pushB.res,x2,W,bv_ofNat_add]
    unfold VM_HI at hlo
    exact ⟨sav8Hi (by omega) (by omega) (by omega),sav8Hi (by omega) (by omega) (by omega),sav8Hi (by omega) (by omega) (by omega)⟩
  · simp only [Result.toState_getMem,pushB.res,memEval,Addr.eval,E.eval,x2,bv_ofNat_add,Nat.add_zero]
    iterate 3 rw [if_neg (hz _ (by omega) (by omega))]
  all_goals
    unfold W at q q0 qq x2
    simp only [W,Result.toState_getMem,pushB.res,memEval,Addr.eval,E.eval,x2,bv_ofNat_add,Nat.add_zero]
    simp [q,q0,qq]

private theorem pushEnd_run_cold (hp : s.pc = HtS.hoP 7) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = pc 0 ∧ Fr [.x19] [] s t ∧ t.getReg .x19 = s.getReg .x11 := by
  refine ⟨_,HtS.ho_steps_cold 7 2 pushEnd (by decide) s hp trivial,by ev [pushEnd.res]; decide,frR rfl rfl _,?_⟩
  ev [pushEnd.res,BitVec.add_zero]

theorem pushRun_cold (hp : s.pc = SG_PC_ht_open3) (h8 : F%8 = 0) (hlo : VM_HI ≤ F) (hm : F+48 ≤ 2^24) (sp : s.getReg .x2 = W (F+48)) :
    ∃ t, ColdSteps s 9 9 t ∧ t.pc = pc 0 ∧ t.getReg .x2 = W F ∧ t.getReg .x19 = s.getReg .x11 ∧
      Saved s F t ∧ Fr [.x2,.x19] [(F,F+48)] s t := by
  have a : ColdSteps s 1 1 (down.res.toState s) := HtS.ho_steps_cold 0 1 down (by decide) s hp trivial
  have x2 : (down.res.toState s).getReg .x2 = W F := by
    ev [down.res,sp,W]
    rw [BitVec.ofNat_add,BitVec.add_assoc,
      show BitVec.ofNat 64 48 + 18446744073709551568#64 = 0#64 by decide,BitVec.add_zero]
  have r : RegsPreserved [.x2] s (down.res.toState s) := SymState.regsPreserved rfl _ _
  have m : ∀ a, (down.res.toState s).getMem a = s.getMem a := fun _ => rfl
  have p : (down.res.toState s).pc = HtS.hoP 1 := rfl
  generalize down.res.toState s = u at *
  obtain ⟨v,b,pb,fb,b1,b8,b9⟩ := pushA_run_cold p h8 hlo hm x2
  obtain ⟨w,c,pc',fc,c18,c19,c24⟩ := pushB_run_cold pb h8 hlo hm ((fb.1 _ (by decide)).trans x2)
  obtain ⟨t,d,pd,fd,t19⟩ := pushEnd_run_cold pc'
  have k : ∀ i < 24, t.getMem (W (F+i)) = v.getMem (W (F+i)) := by
    intro i hi
    rw [fd.2 _ (by simp), fc.2 _ (by simp [W]; omega)]
  have l : ∀ r ≠ Reg.x2, v.getReg r = s.getReg r := fun z hz =>
    (fb.1 _ (by simp)).trans (r _ (by simpa using hz))
  refine ⟨t,((a.trans b).trans c).trans d,pd,?_,?_,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [fd.1 _ (by decide),fc.1 _ (by decide),fb.1 _ (by decide),x2]
  · rw [t19,fc.1 _ (by decide),l _ (by decide)]
  · exact (k 0 (by decide)).trans (b1.trans (r _ (by decide)))
  · exact (k 8 (by decide)).trans (b8.trans (r _ (by decide)))
  · exact (k 16 (by decide)).trans (b9.trans (r _ (by decide)))
  · exact (fd.2 _ (by simp)).trans (c18.trans (l _ (by decide)))
  · exact (fd.2 _ (by simp)).trans (c19.trans (l _ (by decide)))
  · exact (fd.2 _ (by simp)).trans (c24.trans (l _ (by decide)))
  · exact by
      intro z hz
      simp at hz
      rw [fd.1 z (by simp; tauto),fc.1 z (by simp),fb.1 z (by simp),r z (by simp; tauto)]
  · intro y hy
    simp at hy
    rw [fd.2 _ (by simp),fc.2 _ (by simp; omega),fb.2 _ (by simp; omega),m]

private theorem initA_run_cold (hp : s.pc = pc 0) (h10 : s.getReg .x10 = W lf) :
    ∃ t, ColdSteps s 9 15 t ∧ t.pc = pc 9 ∧ t.getReg .x8 = W (base lf 0) ∧
      t.getReg .x18 = hdr lf ∧ Fr initC [] s t := by
  refine ⟨_,block_cold initA (by decide) hp trivial,rfl,?_,?_,frR rfl rfl _⟩
  · ev [initA.res,h10,W,base,SparseAt.addr,bv_ofNat_mul,bv_ofNat_add]
    congr 1
    omega
  · ev [initA.res,h10,hdr,W]
    rw [BitVec.or_comm]

private theorem initB_run_cold (hp : s.pc = pc 9) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = pc 14 ∧ t.getReg .x9 = 0#64 ∧ t.getReg .x24 = 0#64 ∧
      Half t 19 0 ∧ Fr (.x9 :: .x24 :: callerClob) [(0x1600,0x1780)] s t := by
  refine ⟨_,block_cold initB (by decide) hp (by simp [Result.obligsSafe,initB.res,Oblig.allSafe,Oblig.holdsSafe]),rfl,rfl,rfl,⟨rfl,rfl⟩,SymState.regsPreserved rfl _ _,?_⟩
  · apply SymState.memEqOutside s _
    intro kv hkv y hy
    simp only [initB.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    have := hy _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> rintro rfl <;> simp only [Addr.eval,BitVec.toNat_ofNat] at this <;> omega

theorem initRun_cold (hp : s.pc = pc 0) (h10 : s.getReg .x10 = W lf) :
    ∃ t, ColdSteps s 14 20 t ∧ t.pc = pc 14 ∧ t.getReg .x8 = W (base lf 0) ∧ t.getReg .x9 = 0#64 ∧
      t.getReg .x18 = hdr lf ∧ t.getReg .x24 = 0#64 ∧ Half t 19 0 ∧ Fr initC [(0x1600,0x1780)] s t := by
  obtain ⟨u,a,p,x8,x18,f⟩ := initA_run_cold hp h10
  obtain ⟨t,b,q,x9,x24,pad,g⟩ := initB_run_cold p
  exact ⟨t,a.trans b,q,(g.1 _ (by decide)).trans x8,x9,(g.1 _ (by decide)).trans x18,x24,pad,
    f.1.trans g.1 (by decide) (by decide),fun y hy => (g.2 y hy).trans (f.2 _ (by simp))⟩

theorem popRun_cold (hp : u.pc = pc 52) (h8 : F%8 = 0) (hlo : VM_HI ≤ F) (hm : F+48 ≤ 2^24) (sp : u.getReg .x2 = W F)
    (h : Saved s F u) (h2 : s.getReg .x2 = W (F+48)) :
    ∃ t, ColdSteps u 8 8 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ r ∈ popC, t.getReg r = s.getReg r) ∧ Fr popC [] u t := by
  refine ⟨_,block_cold popB (by decide) hp ?_,?_,?_,frR rfl rfl _⟩
  · evS [popB.res,sp,W,bv_ofNat_add]
    unfold VM_HI at hlo
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> exact sav8Hi (by omega) (by omega) (by omega)
  · ev [popB.res,sp,bv_ofNat_add,Nat.add_zero,h.ra]; rfl
  · simp only [popC,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    ev [popB.res,sp,bv_ofNat_add,Nat.add_zero,h.ra,h.r8,h.r9,h.r18,h.r19,h.r24,h2,and_true]

end Cold

end ShrincsGolfCandidate.S2769.Machine.Open3
