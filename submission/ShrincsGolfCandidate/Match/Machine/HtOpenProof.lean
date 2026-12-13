import ShrincsGolfCandidate.Match.Machine.HtOpenFrame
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
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgTreeHyb
variable {s u v : MachineState} {lf i d : Nat} {t3 : Scheme.Top}

theorem Saved.frame {F : Nat} {rs : List (Nat × Nat)} (h : Saved s F u) (lo : 0xfcfb00 ≤ F)
    (hi : F + 48 ≤ 2^24) (m : MemEqOutside rs u v) (out : ∀ z ∈ rs, z.2 ≤ 0x38d0) : Saved s F v := by
  have keep : ∀ n, F ≤ n → n < F+48 → v.getMem (W n) = u.getMem (W n) :=
    fun n a b => mem_nat m (by omega) fun z hz => by have := out z hz; omega
  exact ⟨(keep _ le_rfl (by omega)).trans h.ra,(keep _ (by omega) (by omega)).trans h.r8,
    (keep _ (by omega) (by omega)).trans h.r9,(keep _ (by omega) (by omega)).trans h.r18,
    (keep _ (by omega) (by omega)).trans h.r19,(keep _ (by omega) (by omega)).trans h.r24⟩

theorem open_run : HtS.SparseOpenSpec := by
  intro s t3 lf ds hp hl cache hd wd stack lo x10 x11
  obtain ⟨al,_,hi⟩ := stack
  change (s.getReg .x2).toNat ≤ 2^24 at hi
  obtain ⟨F,sp⟩ : ∃ F, (s.getReg .x2).toNat = F+48 := ⟨(s.getReg .x2).toNat-48,by omega⟩
  have h2 : s.getReg .x2 = W (F+48) := by rw [← sp,W,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have hvh : VM_HI = 0xfe0000 := rfl
  have low : 0xfcfb00 ≤ F := by omega
  have lowV : VM_HI ≤ F := by omega
  have high : F+48 ≤ 2^24 := by omega
  obtain ⟨t,a,p,t2,t19,saved,f⟩ := pushRun hp (by omega) lowV high h2
  obtain ⟨u,b,q,u8,u9,u18,u24,pad,g⟩ := initRun p ((f.1 .x10 (by decide)).trans x10)
  have ws := HtS.wdigs_frame g.2 (HtS.wdigs_frame f.2 wd (by decide) (by simp; omega)) (by decide) (by decide)
  have cu : SparseCacheAt u t3 := cache.frame fun y hy => (g.2 y (by simp; omega)).trans (f.2 y (by simp; omega))
  have run := loopRun cu hl ws hd q u8 u9 u18 ((g.1 _ (by decide)).trans (t19.trans x11)) u24 pad
  have su := saved.frame low high g.2 (by decide)
  refine HybRun.conseq (Run.andThen (c := 8) (Q := fun v xs =>
    Ret s v callerClob (loopR ++ [stk s 160]) ∧ ∀ i < htL 3, Nd v (dest i) (xs.getD i 0))
    (Run.stepsC (a.trans b) (by decide) run) ?_) (by decide) ?_
  · rintro w xs ⟨_,h⟩
    have sw := su.frame low high h.fr.2 (by decide)
    obtain ⟨v,z,pv,rest,y⟩ := popRun h.hp (by omega) lowV high
      ((h.fr.1 _ (by decide)).trans ((g.1 _ (by decide)).trans t2)) sw h2
    refine ⟨v,8,8,le_rfl,le_rfl,z,⟨pv,?_,?_⟩,fun i hi => (h.out i hi).frame y.2
      (by change i < 22 at hi; rw [destEq]; omega) (by simp)⟩
    · intro r hr
      by_cases hmem : r ∈ popC
      · exact rest r hmem
      have dis : r ∉ [.x2,.x19] ∧ r ∉ initC ∧ r ∉ loopC :=
        by cases r <;> first | exact of_decide_eq_true rfl | exact absurd (by decide) hr | exact absurd (by decide) hmem
      rw [y.1 r hmem,h.fr.1 r dis.2.2,g.1 r dis.2.1,f.1 r dis.1]
    · intro x hx
      simp only [loopR,List.cons_append,List.nil_append,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true,stk,sp] at hx
      rw [y.2 x (by simp),h.fr.2 x (by simp [loopR]; omega),g.2 x (by simp; omega),f.2 x (by simp; omega)]
  · rintro v xs c ⟨⟨ret,out⟩,cost,bl⟩ _
    exact ⟨ret,fun i hi => nd_iff.mpr (out i hi),by omega,bl⟩

end ShrincsGolfCandidate.S2769.Machine.Open3
