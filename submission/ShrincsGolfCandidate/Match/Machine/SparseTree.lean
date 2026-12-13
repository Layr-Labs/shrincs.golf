import ShrincsGolfCandidate.Match.Machine.SparseCycle
import ShrincsGolfCandidate.Match.Machine.SgCache
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.SgTreeHyb

section E1SparseSave
namespace ShrincsGolfCandidate.S2769.Machine.SparsePad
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
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.SgFieldHyb ShrincsGolfCandidate.S2769.Machine.SgTreeHyb

open SparseAt (addr)
variable {s u v : MachineState} {lf i F k : Nat}
variable {es : List Node} {x : Node}

theorem enter (h : Context F lf i) (hp : s.pc = SG_PC_ht_leaf + 0x114#64)
    (sp : s.getReg .x2 = W F) (h8 : s.getReg .x8 = 3#64) (h18 : s.getReg .x18 = W lf)
    (h27 : s.getReg .x27 = W i) (h13 : s.getReg .x13 = headWord lf i)
    (nd : NodeRegs s .x10 .x11 .x12 x) (pre : TreeT.FoldPre s 3 0 i es) :
    ∃ t, ColdSteps s 14 20 t ∧ Ready F lf i s es 0 0 [] t x := by
  obtain ⟨v,a,p,ra,f⟩ := entryRun hp h8
  obtain ⟨w,b,q,b1,b2,b3,g⟩ := pushRun p h.lo h.hi h.align ((f.1 _ (by decide)).trans sp)
  have sw : Fr [.x1,.x5] [(F+104,F+128)] s w :=
    (f.weaken (fun _ x => x) (by simp [FtsOwn.Sub])).trans (g.weaken (by simp) (FtsOwn.Sub.refl _))
  obtain ⟨t,c,r,pos,j,l⟩ := startRun h.leaf h.ch q ((sw.1 _ (by decide)).trans h18) ((sw.1 _ (by decide)).trans h27)
  have st : Fr [.x1,.x5,.x6,.x19,.x25] [(F+104,F+128)] s t :=
    (sw.weaken (by decide) (FtsOwn.Sub.refl _)).trans (l.weaken (by decide) (by simp [FtsOwn.Sub]))
  refine ⟨t,(a.trans b).trans c,r,(st.1 _ (by decide)).trans sp,?_,?_,?_,pos,j,
    ⟨(st.1 _ (by decide)).trans nd.1,(st.1 _ (by decide)).trans nd.2.1,(st.1 _ (by decide)).trans nd.2.2⟩,
    pre.keep (by decide) (st.1 _ (by decide)) st.2 (by have := h.lo; have hvh : VM_HI = 0xfe0000 := rfl; simp; omega),
    fun k => absurd rfl k,st.weaken (by decide) ?_,rfl,fun _ hn => absurd hn (by omega)⟩
  · rw [l.2 _ (by simp),b1,ra]
  · rw [l.2 _ (by simp),b2,f.1 _ (by decide),h13]
  · rw [l.2 _ (by simp),b3,f.1 _ (by decide)]
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,le_rfl,le_rfl⟩

structure Done (F lf i : Nat) (s : MachineState) (es : List Node) (t : MachineState) (y : Node × List Node) : Prop where
  hp : t.pc = SG_PC_ht_leaf + 0x118#64
  nd : NodeRegs t .x10 .x11 .x12 y.1
  fr : Fr callerClob (changes F lf i) s t
  slots : ∀ k < 7, Nd t (addr lf i k) (y.2.getD k 0)
  pair : foldA 3 ≤ i → PairBlk t 3 0 es

theorem finish {xs : List Node} (h : Context F lf i) (zero : s.getReg .x19 = 0#64)
    (I : Ready F lf i s es 6 42 xs u x) :
    Run u (pure (x,xs ++ [x])) 243 0 (Done F lf i s es) := by
  obtain ⟨v,a,p,_,f,slots⟩ := writeSlot h (by decide) (by decide) I
  rw [if_pos rfl] at p
  obtain ⟨t,b,q,z,t25,g⟩ := popRun p h.lo h.hi h.align ((f.1 _ (by decide)).trans I.sp)
  have fg : Fr [.x1,.x5,.x19,.x25] [(addr lf i 6,addr lf i 6 + 24)] u t :=
    (f.weaken (by decide) (FtsOwn.Sub.refl _)).trans (g.weaken (by decide) (by simp [FtsOwn.Sub]))
  have st := (I.fr.trans (slotFrame h (by decide) f)).trans (g.weaken (by decide) (by simp [FtsOwn.Sub]))
  obtain ⟨_,_,lo,hi⟩ := h.atSlot (show 6 < 7 by decide)
  have keep : ∀ o < 128, v.getMem (W (F+o)) = u.getMem (W (F+o)) := fun o ho =>
    mem_nat f.2 (by have := h.hi; omega) (by simp; omega)
  refine (Run.steps (a.trans b) le_rfl (Run.ret ?_)).mono (by decide) le_rfl fun _ _ h => h
  refine ⟨by rw [q,keep _ (by decide),I.ra],⟨(fg.1 _ ?_).trans I.nd.1,(fg.1 _ ?_).trans I.nd.2.1,
    (fg.1 _ ?_).trans I.nd.2.2⟩,⟨?_,st.2⟩,fun k hk => ?_,fun hi => ?_⟩
  · decide
  · decide
  · decide
  · intro r hr
    by_cases h19 : r = .x19
    · rw [h19,z,zero]
    by_cases h25 : r = .x25
    · rw [h25,t25,keep _ (by decide),I.old]
    exact st.1 _ (by simp [cl,h19,h25,hr])
  · exact (slots k hk).frame g.2 (by have h1 := (h.atSlot hk).1; unfold VM_LO at h1; omega) (by simp)
  · exact TreeT.pairKeep (by decide) (I.pair (by decide) hi) fg.2 (by simp; omega)

theorem saveM_run {r a b : Nat} (h : Context F lf i) (hp : s.pc = SG_PC_ht_leaf + 0x114#64)
    (sp : s.getReg .x2 = W F) (h8 : s.getReg .x8 = 3#64) (h18 : s.getReg .x18 = W lf)
    (h19 : s.getReg .x19 = 0#64) (h27 : s.getReg .x27 = W i) (h13 : s.getReg .x13 = headWord lf i)
    (nd : NodeRegs s .x10 .x11 .x12 x) (pre : TreeT.FoldPre s 3 0 i es) (rt : RtHyb 3 i r a b) :
    Run s (Sparse.saveM (TreeT.runM 3 0 lf i es) x) (3213 + 6*r + b*42) 42 (Done F lf i s es) := by
  obtain ⟨t,z,I⟩ := enter h hp sp h8 h18 h27 h13 nd pre
  let c := r + b*8 + 432
  let d := r + b*2 + 432
  have eq : 3213 + 6*r + b*42 = 27 * 14 + (c + (c + (c + (c + (c + (d + 243)))))) := by unfold c d; omega
  rw [eq]
  unfold Sparse.saveM
  refine (Run.stepsC z (by decide) (K := c + (c + (c + (c + (c + (d + 243)))))) ?_).mono (by unfold c d; omega) le_rfl fun _ _ h => h
  refine Run.bind (K' := c + (c + (c + (c + (d + 243))))) (B' := 34)
    (cycle (n := 8) h (by decide) (by decide) rfl rt I) ?_
  intro t1 x1 I1
  refine Run.bind (K' := c + (c + (c + (d + 243)))) (B' := 26)
    (cycle (n := 8) h (by decide) (by decide) rfl rt I1) ?_
  intro t2 x2 I2
  refine Run.bind (K' := c + (c + (d + 243))) (B' := 18)
    (cycle (n := 8) h (by decide) (by decide) rfl rt I2) ?_
  intro t3 x3 I3
  refine Run.bind (K' := c + (d + 243)) (B' := 10)
    (cycle (n := 8) h (by decide) (by decide) rfl rt I3) ?_
  intro t4 x4 I4
  refine Run.bind (K' := d + 243) (B' := 2)
    (cycle (n := 8) h (by decide) (by decide) rfl rt I4) ?_
  intro t5 x5 I5
  refine Run.bind (K' := 243) (B' := 0)
    (cycle (n := 2) h (by decide) (by decide) rfl rt I5) ?_
  intro t6 x6 I6
  exact finish h h19 I6

end ShrincsGolfCandidate.S2769.Machine.SparsePad

end E1SparseSave

section E1SparseChain

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (foldChainM pairOf)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.SgFieldHyb ShrincsGolfCandidate.S2769.Machine.SgTreeHyb
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000


open SparsePad (W Context row)
open FtsOwn (Nd)
set_option maxHeartbeats 1500000

theorem sparseChain {F lf : Nat} {cb : Word} {c : Nat} (cs : List Nat) (es : List Node) {r a b : Nat}
    (hR : RtHyb 3 c r a b) (s : MachineState) (hpc : s.pc = entSG.ht_leaf + 0x68#64)
    (h : LeafRegs s F 3 0 lf 0 cb c) (C : Context F lf c) (hFlo32 : VM_HI + 32 ≤ F) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs) (hP : FoldPre s 3 0 c es) :
    HybRun s (Sparse.saveM (runM 3 0 lf c es) (startOf cs lf c)) (6230 + 6*r + b*42) (fun t y k =>
      t.pc = entSG.ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000,0x1060),(0x3600,0x38d0),row lf c,(F-32,F),(F+104,F+128)] s t ∧
      (∀ j < 7, Nd t (SparseAt.addr lf c j) (y.2.getD j 0)) ∧ (foldA 3 ≤ c → PairBlk t 3 0 es) ∧
      Cost k (6230 + 6*r + b*42) 42) := by
  have hT := treeAt_SG
  have hFhi' := C.hi
  have hF8 := C.align
  have hFlo := C.lo
  have hvh : VM_HI = 0xfe0000 := rfl
  have hlf : lf < 4096 := lt_trans C.leaf (by decide)
  have hc' : c < 22 := C.ch
  have hl : 3 < 4 := by decide
  obtain ⟨s1, a1, p1, r1, m1, v1, w1⟩ := lfA_cold s hpc h hlf hc'
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := call_step_cold hT.ht_leaf_c0 (sgLeaf_cold 33 (by decide)) s1 p1
  have R2 : RegsPreserved callerClob s s2 := r1.trans r2 (fun _ h => h) (by decide)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have sp2 : (s2.getReg .x2).toNat = F := by rw [(h.keep R2).r2, BitVec.toNat_ofNat]; omega
  have hp_run := hyb_poly_at s2 p2 (L_MAX * (lf % 12) + c + 1) cb cs (by simp only [L_MAX]; omega) hcb
    (coef_keep (rs := []) (fun a _ => M2 a) hcs hcb (by simp))
    ⟨by rw [sp2]; exact hF8, by rw [sp2]; omega, by rw [sp2]; unfold MEMORY_BYTES; omega⟩
    (Or.inr (by rw [sp2]; omega))
    ((r2 _ (by decide)).trans v1) ((r2 _ (by decide)).trans w1)
  rw [← pure_bind () (fun _ => Sparse.saveM (runM 3 0 lf c es) (startOf cs lf c))]
  refine (HybRun.steps_then (a1.trans a2) (HybRun.bind hp_run (m₂ := 25 * 17 + (3213 + 6 * r + b * 42))
    (P₂ := fun _ _ c3 t y k => t.pc = entSG.ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000,0x1060),(0x3600,0x38d0),row lf c,(F-32,F),(F+104,F+128)] s t ∧
      (∀ j < 7, Nd t (SparseAt.addr lf c j) (y.2.getD j 0)) ∧ (foldA 3 ≤ c → PairBlk t 3 0 es) ∧
      Cost (c3.add k) (6000 + 6*r + b*42) 42) ?_)).conseq (by omega) ?_
  · rintro s3 _ c3 ⟨hc3c, hc3b, _, v3, p3, r3, m3⟩ _
    rw [ra2, BitVec.add_assoc] at p3
    have v3' : NodeRegs s3 .x10 .x11 .x12 (startOf cs lf c) := v3
    have R3 : RegsPreserved callerClob s s3 := R2.trans r3 (fun _ h => h) (fun _ h => h)
    have M3 : MemEqOutside [(F - 32, F)] s s3 := fun a ha => by
      rw [m3 a (by simp only [stk, sp2]; exact ha), M2]
    obtain ⟨s4, a4, p4, r4, m4, v4⟩ := lfB_cold s3 p3 (h.keep R3) hl hlf hc' (by decide)
    simp only [↓reduceIte] at p4
    have R4 : RegsPreserved callerClob s s4 := R3.trans r4 (fun _ h => h) (by decide)
    have M4 : MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0), (F - 32, F)] s s4 := fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m4 a, M3 a (by simp only [List.forall_mem_singleton]; exact ha.2.2)]
    obtain ⟨s5, a5, p5, r5, m5, _, _, _, _⟩ := lfG_cold s4 p4 (h.keep R4)
    have R5 : RegsPreserved callerClob s s5 := R4.trans r5 (fun _ h => h) (by decide)
    have run := SparsePad.saveM_run C p5 (h.keep R5).r2 (h.keep R5).r8 (h.keep R5).r18 (h.keep R5).r19 (h.keep R5).r27
      ((r5 _ (by decide)).trans v4) ⟨(r5 _ (by decide)).trans ((r4 _ (by decide)).trans v3'.1), (r5 _ (by decide)).trans ((r4 _ (by decide)).trans v3'.2.1), (r5 _ (by decide)).trans ((r4 _ (by decide)).trans v3'.2.2)⟩
      (((hP.keep hl (R3 _ (by decide)) M3 (by simp; omega)).keep (rs := []) hl (r4 _ (by decide)) (fun a _ => m4 a) (by simp)).keep (rs := []) hl (r5 _ (by decide)) (fun a _ => m5 a) (by simp)) hR
    refine (HybRun.steps_then (a4.trans a5) run).conseq (by omega) ?_
    rintro t y k ⟨ca, cb, _, hca, hba, _, ⟨D, hk1, hk2⟩, _, rfl⟩ _
    refine ⟨D.hp, D.nd, R5.trans D.fr.1 (fun _ h => h) (fun _ h => h), fun z hz => ?_, D.slots, D.pair,
      ⟨by simp only [ExecCost.add, hc3b, hba, Nat.zero_add] at *; omega,
       by simp only [ExecCost.add, hc3b, hba, Nat.zero_add] at *; exact hk2⟩⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hz
    rw [D.fr.2 _ (by simp only [SparsePad.changes, SparsePad.scratch, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨hz.2.2.1, hz.2.2.2.2, hz.1, hz.2.1⟩), m5, M4 z (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨hz.1, hz.2.1, hz.2.2.2.1⟩)]
  · rintro t y k ⟨ca, cb, _, hca, hba, _, ⟨_, _, c3, k', _, _, ⟨h1, h2, h3, h4, h5, h6, h7⟩, _, rfl⟩, _, rfl⟩ _
    exact ⟨h1, h2, h3, h4, h5, h6,
      ⟨by have h71 := h7.1; simp only [ExecCost.add, hba, Nat.zero_add] at h71 ⊢; omega,
       by simp only [ExecCost.add, hba, Nat.zero_add] at *; exact h7.2⟩⟩

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1SparseChain

section E1SparseLeafLoop
namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (foldChainM pairOf)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.SgFieldHyb ShrincsGolfCandidate.S2769.Machine.SgTreeHyb
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000


open SparsePad (W Context row)
open FtsOwn (Nd)
set_option maxHeartbeats 1500000
open SparseAt (addr)

abbrev Hist := List (Node × List Node)
def withoutSlots (xs : Hist) := xs.map fun y => (y.1,y.1)
def leafArea (lf : Nat) := (addr lf 0 0,addr (lf+1) 0 0)
abbrev leafMem (F lf : Nat) := [(0x1000,0x1060),(0x1600,0x1780),(0x3600,0x38d0),leafArea lf,(F-32,F+128)]

/-- Use the current memory in the old invariant. The frame below tracks exactly the
additional checkpoint writes, and the saved registers still refer to the entry state. -/
def regStart (s t : MachineState) := {s with mem := t.mem}

structure Cached (F lf : Nat) (cb : Word) (s : MachineState) (i : Nat) (xs : Hist) (t : MachineState) : Prop where
  inv : LeafInv entSG F 3 0 lf 0 cb (regStart s t) i (withoutSlots xs) t
  mem : MemEqOutside (leafMem F lf) s t
  slots : ∀ j < i, ∀ k < 7, Nd t (addr lf j k) (((xs.getD j (0,[])).2).getD k 0)

theorem without_fst (xs : Hist) : (withoutSlots xs).map Prod.fst = xs.map Prod.fst := by
  rw [withoutSlots,List.map_map]; rfl

theorem Cached.len {F lf i : Nat} {s t : MachineState} {cb : Word} {xs : Hist} (I : Cached F lf cb s i xs t) :
    xs.length = i := by simpa [withoutSlots] using I.inv.len

theorem cached_step {F lf : Nat} {cb : Word} (cs : List Nat) (s : MachineState)
    (hlf : lf < htN 3) (hF8 : F%8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F+128 ≤ 2^24)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs)
    (i : Nat) (xs : Hist) (t : MachineState) (hi : i < htL 3) (J : Cached F lf cb s i xs t)
    (es : List Node) (hes : foldA 3 ≤ i → es = (xs.map Prod.fst).take (foldA 3)) {r a b : Nat} (hR : RtHyb 3 i r a b) :
    HybRun t (Sparse.saveM (runM 3 0 lf i es) (startOf cs lf i)) (6500+6*r+b*42)
      (fun u y c => Cached F lf cb s (i+1) (xs ++ [y]) u ∧ Cost c (6500+6*r+b*42) 42) := by
  have I := J.inv
  have hvh : VM_HI = 0xfe0000 := rfl
  have C : Context F lf i := ⟨hF8,by omega,hFhi,hlf,hi⟩
  have pre : FoldPre t 3 0 i es := fun h => by rw [hes h,← without_fst]; exact I.pre (by decide) h
  have hb : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 ∨ cb.toNat = 0x6400 := by rcases hcb with rfl | rfl | rfl <;> decide
  have lf' : lf < 412 := hlf
  have i' : i < 22 := hi
  have run := sparseChain cs es hR t (by rw [I.pc,if_pos hi]) I.regs C hFlo hcb
    (coef_keep J.mem hcs hcb (by simp [leafMem,leafArea,addr]; omega)) pre
  refine (HybRun.then_steps_var (M := 10) run ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro u y c ⟨p1,n1,r1,m1,o1,oP,c1⟩ _
  obtain ⟨v,st,p2,r2,m2,x27,x24,g0,g1⟩ := lfH_cold u p1 (I.regs.keep r1) hi (by decide)
  refine ⟨10,10,v,le_rfl,st,fun c2 hc2 hb2 _ => ⟨?_,⟨by simp only [ExecCost.add,hb2,Nat.add_zero] at *; have := c1.1; omega, by simp only [ExecCost.add,hb2,Nat.add_zero] at *; exact c1.2⟩⟩⟩
  have R := I.regs.keep r1
  have k : ∀ r, r ∉ [Reg.x5, .x6, .x24, .x27] → v.getReg r = u.getReg r := r2
  have M : ∀ z : Word, (z.toNat < 0x1000 ∨ 0x1060 ≤ z.toNat) →
      (z.toNat < 0x3600 ∨ 0x38d0 ≤ z.toNat) → (z.toNat < 0x1610+16*i ∨ 0x1620+16*i ≤ z.toNat) →
      (z.toNat < F-32 ∨ F ≤ z.toNat) → (z.toNat < F+104 ∨ F+128 ≤ z.toNat) →
      (z.toNat < addr lf i 0 ∨ addr lf i 0 + 224 ≤ z.toNat) → v.getMem z = t.getMem z := by
    intro z h1 h2 h3 h4 h5 h6
    rw [m2 z (by simp only [List.forall_mem_singleton]; exact h3), m1 z]
    exact List.forall_mem_cons.mpr ⟨h1,List.forall_mem_cons.mpr ⟨h2,List.forall_mem_cons.mpr
      ⟨h6,List.forall_mem_cons.mpr ⟨h4,List.forall_mem_singleton.mpr h5⟩⟩⟩⟩
  have hlen := I.len
  have len := J.len
  refine ⟨?_,fun z hz => ?_,fun j hj k' hk => ?_⟩
  · rw [show withoutSlots (xs ++ [y]) = withoutSlots xs ++ [(y.1,y.1)] by simp [withoutSlots]]
    refine ⟨p2,⟨(k _ (by decide)).trans R.r2,(k _ (by decide)).trans R.r8,(k _ (by decide)).trans R.r9,
      (k _ (by decide)).trans R.r18,(k _ (by decide)).trans R.r19,(k _ (by decide)).trans R.r20,
      (k _ (by decide)).trans R.r21,(k _ (by decide)).trans R.r22,x27⟩,by simp [hlen],?_,
      (I.keep.trans r1 (fun _ h => h) (by decide)).trans r2 (fun _ h => h) (by decide),fun _ _ => rfl,
      fun p hp => ?_,fun j hj => ?_,fun n h1 h2 h3 => ?_,fun h => absurd rfl h,fun h => ?_⟩
    · rw [x24,r1 .x24 (by decide),I.hi,n1.2.2,List.map_append,List.map_singleton,
        ← hiMaskOf_or_append _ _ (by rw [List.length_map]; omega),List.length_map,hlen]
    · have h104 : p.2 ≤ 96 := by revert p; decide
      rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)
        (by natw; omega) (by natw; unfold addr; omega),I.saved p hp]; rfl
    · rw [getD_snoc _ _ _ _ (by omega),hlen]
      split_ifs with h
      · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; unfold addr; omega),
          M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; unfold addr; omega)]
        exact I.ends j h
      · obtain rfl : j = i := by omega
        exact ⟨g0.trans n1.1,g1.trans n1.2.1⟩
    · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; unfold addr; omega)]
      exact I.zero n (by omega) h2 h3
    · rw [List.map_append,List.take_append_of_le_length (by rw [List.length_map]; omega),without_fst,← hes (by omega)]
      exact pairKeep (by decide) (oP (by omega)) m2 (by simp only [List.forall_mem_singleton]; omega)
  · have hh := hz
    simp [leafMem,leafArea,addr] at hh
    exact (M z (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold addr; omega)).trans (J.mem z hz)
  · rw [getD_snoc _ _ _ _ (by omega),len]
    split_ifs with h
    · have mv : MemEqOutside [(0x1000,0x38d0),row lf i,(F-32,F+128)] t v := by
        intro z hz
        simp [row] at hz
        exact M z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact (J.slots j h k' hk).frame mv (by unfold addr; omega) (by simp [row,addr]; omega)
    · obtain rfl : j = i := by omega
      exact (o1 k' hk).frame m2 (by unfold addr; omega) (by simp [addr]; omega)

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1SparseLeafLoop

section E1SparseLeaf
namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (foldChainM pairOf)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.SgFieldHyb ShrincsGolfCandidate.S2769.Machine.SgTreeHyb
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000


open SparsePad (W Context row)
open FtsOwn (Nd)
set_option maxHeartbeats 1200000
open SparseAt (addr)
open SgTop Corr

def validHist (x : Node × List Node) := ∀ n ∈ x.2, InChain n

theorem save_in (run : Sparse.Run) (h : ∀ j n x, InChain x → Leaves InChain (run j n x))
    (x : Node) (hx : InChain x) : Leaves validHist (Sparse.saveM run x) := by
  refine lv_bind (h _ _ _ hx) fun a ha => lv_bind (h _ _ _ ha) fun b hb =>
    lv_bind (h _ _ _ hb) fun c hc => lv_bind (h _ _ _ hc) fun d hd =>
    lv_bind (h _ _ _ hd) fun e he => lv_bind (h _ _ _ he) fun y hy => lv_pure ?_
  simp [validHist,hx,ha,hb,hc,hd,he,hy]

abbrev Res := (Node × List Node) × Sparse.Slots
def slotsAt (t : MachineState) (lf : Nat) (cache : Sparse.Slots) : Prop :=
  ∀ c < htL 3, ∀ k < 7, InChain (Sparse.read cache c k) ∧ Nd t (addr lf c k) (Sparse.read cache c k)

abbrev lowSave (lf : Nat) (cs : List Nat) (c : Nat) :=
  Sparse.saveM (htChainM 3 0 lf c) (startOf cs lf c)
abbrev highSave (lf : Nat) (cs : List Nat) (es : List Node) (c : Nat) :=
  Sparse.saveM (Scheme.Fold.foldChainM 3 0 lf c es) (startOf cs lf c)

theorem asPath {α : Type} {P : α → Prop} {x : OracleComp HashSpec α} (h : Leaves P x) : PathInv P x := h


theorem validLoop {f : Nat → OracleComp HashSpec (Node × List Node)} {n i m : Nat}
    {P : MachineState → Hist → ExecCost → Prop} {t : MachineState}
    (h : HybRun t (seqM f n i) m P) (r : ∀ j, Leaves validHist (f j)) :
    HybRun t (seqM f n i) m (fun u xs c => P u xs c ∧ ∀ x ∈ xs, validHist x) :=
  fun h0 hinv => ((h h0 hinv).inv (asPath (lv_seq' (f := f) (P := validHist) (0,[]) n i r))).conseq le_rfl
    fun _ _ _ ⟨⟨g', hinv', hp⟩, _, hv⟩ _ => ⟨g', hinv', hp, hv⟩

section
variable {F lf : Nat} {s : MachineState} {cb : Word} (cs : List Nat) (hlf : lf < htN 3) (f8 : F%8 = 0)
    (hlo : VM_HI + 32 ≤ F) (hi : F+128 ≤ 2^24) (hcb : CBuf cb) (hcs : CoefAt s cb cs)
include hlf f8 hlo hi hcb hcs

theorem lowLoop (t : MachineState) (I0 : Cached F lf cb s 0 [] t) :
    HybRun t (seqM (lowSave lf cs) (foldA 3) 0) (foldA 3*8906) (fun u ws c =>
      Cached F lf cb s (foldA 3) ws u ∧ Cost c (foldA 3*8906) (foldA 3*42) ∧ ∀ x ∈ ws, validHist x) := by
  have step := cached_step (F := F) cs s hlf f8 hlo hi hcb hcs
  have loop1 := hyb_seqM_run (f := lowSave lf cs) (I := Cached F lf cb s)
    (n := foldA 3) (m := 8906) (K := 8906) (B := 42)
    (fun i xs t hi I => by
      have r := step i xs t (lt_trans hi (by decide)) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi,rfl,rfl,rfl⟩)
      have e : runM 3 0 lf i [] = htChainM 3 0 lf i := by funext j n x; simp [runM,hi]
      rw [e] at r; exact r) (foldA 3) 0 [] t (by omega) I0
  have check : ∀ i, Leaves validHist (lowSave lf cs i) := fun i =>
    save_in (htChainM 3 0 lf i) (fun j n => htChain_in 3 0 lf i n j) (startOf cs lf i) (start_in cs lf i)
  refine (validLoop loop1 check).conseq le_rfl ?_
  rintro u ws c ⟨⟨I,hc⟩,h⟩ _
  exact ⟨by rwa [List.nil_append] at I,hc,h⟩

theorem highLoop (t1 : MachineState) (ws : Hist) (I1 : Cached F lf cb s (foldA 3) ws t1) :
    HybRun t1 (seqM (highSave lf cs (ws.map Prod.fst)) 3 (foldA 3)) (6500+6*5024+25*42 + 2*(6500+6*816+25*42))
      (fun u ys c => Cached F lf cb s (htL 3) (ws ++ ys) u ∧ Cost c (6500+6*5024+25*42 + 2*(6500+6*816+25*42)) (3*42) ∧
        ∀ x ∈ ys, validHist x) := by
  have step := cached_step (F := F) cs s hlf f8 hlo hi hcb hcs
  have hes : (ws.map Prod.fst).take (foldA 3) = ws.map Prod.fst := List.take_of_length_le (by rw [List.length_map,I1.len])
  let J := fun i xs t => Cached F lf cb s i xs t ∧ foldA 3 ≤ i ∧ (xs.map Prod.fst).take (foldA 3) = ws.map Prod.fst
  have step2 : ∀ {r a b : Nat} i xs t, i < htL 3 → J i xs t → RtHyb 3 i r a b →
      HybRun t (highSave lf cs (ws.map Prod.fst) i) (6500+6*r+b*42) (fun u y c =>
        (foldA 3 < i+1 ∧ J (i+1) (xs ++ [y]) u) ∧ Cost c (6500+6*r+b*42) 42) := by
    rintro r a b i xs t hi ⟨I,h1,h2⟩ hR
    have r' := step i xs t hi I (ws.map Prod.fst) (fun _ => h2.symm) hR
    have e : runM 3 0 lf i (ws.map Prod.fst) = Scheme.Fold.foldChainM 3 0 lf i (ws.map Prod.fst) := by
      funext j n x; simp [runM,Nat.not_lt.mpr h1]
    rw [e] at r'
    refine r'.conseq le_rfl ?_
    rintro u y c ⟨L,hc⟩ _
    exact ⟨⟨by omega,L,by omega,by rw [List.map_append,List.take_append_of_le_length (by rw [List.length_map,I.len]; exact h1),h2]⟩,hc⟩
  have loop2 := hyb_seqM_run_first (f := highSave lf cs (ws.map Prod.fst)) (n := htL 3)
    (I := fun i xs t => foldA 3 < i ∧ J i xs t)
    (m := 6500+6*816+25*42) (K := 6500+6*816+25*42) (B := 42) (m0 := 6500+6*5024+25*42) (K0 := 6500+6*5024+25*42)
    (fun i xs t hi ⟨h0,I⟩ => step2 i xs t hi I (Or.inr (Or.inr ⟨h0,rfl,rfl,rfl⟩))) 2 (foldA 3) ws t1 (by decide)
    (step2 (foldA 3) ws t1 (by decide) ⟨I1,le_rfl,hes⟩ (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)))
  have check : ∀ i, Leaves validHist (highSave lf cs (ws.map Prod.fst) i) := fun i =>
    save_in (Scheme.Fold.foldChainM 3 0 lf i (ws.map Prod.fst)) (fun j n => foldChain_in 3 0 lf i (ws.map Prod.fst) n j)
      (startOf cs lf i) (start_in cs lf i)
  refine (validLoop loop2 check).conseq (by decide) ?_
  rintro u ys c ⟨⟨⟨_,I,_,_⟩,hc⟩,h⟩ _
  exact ⟨I,cost_mono hc (by decide) le_rfl,h⟩
end

theorem sparseLeaf (s : MachineState) (hpc : s.pc = entSG.ht_leaf)
    (lf : Nat) (cs : List Nat) (cb : Word) (hlf : lf < htN 3) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs) (hsp : StackMS s 160) (hcache : VM_HI+160 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = 3#64) (ha1 : s.getReg .x11 = 0#64)
    (ha2 : s.getReg .x12 = W lf) (ha3 : s.getReg .x13 = 0#64) (ha4 : s.getReg .x14 = W (htL 3))
    (ha5 : s.getReg .x15 = W (htW 3 - 1)) (ha6 : s.getReg .x16 = cb) :
    HybRun s (Sparse.leafM lf cs) 250000 (fun t r c =>
      Ret s t callerClob [(0x1000,0x1060),(0x1600,0x1780),(0x3600,0x38d0),leafArea lf,stk s 160] ∧
      NodeRegs t .x10 .x11 .x12 r.1.1 ∧ InLeaf 3 r.1.1 ∧ slotsAt t lf r.2 ∧ Cost c 250000 926) := by
  obtain ⟨sp8,_,sphi⟩ := hsp
  obtain ⟨F,hF⟩ : ∃ F, (s.getReg .x2).toNat = F+128 := ⟨(s.getReg .x2).toNat-128,by omega⟩
  have hx2 : s.getReg .x2 = W (F+128) := by rw [← hF,W,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [hF] at sp8 sphi
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hvh : VM_HI = 0xfe0000 := rfl
  have hlo : VM_HI + 32 ≤ F := by omega
  have hi : F+128 ≤ 2^24 := sphi
  have hl : lf < 412 := hlf
  obtain ⟨t,a1,p1,r1,m1,R1,x24,S1,z1⟩ := lfP_cold (l := 3) (tree := 0) (sv := 0) s hpc hx2 (by omega) (by omega) sphi ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have I0 : Cached F lf cb s 0 [] t := by
    refine ⟨⟨p1,R1,rfl,x24,r1,fun _ _ => rfl,S1,fun _ h => absurd h (by omega),fun n h1 h2 h3 => z1 n (by omega) h2 h3,
      fun h => absurd rfl h,fun h => absurd h (by decide)⟩,m1.mono fun a ha => ?_,fun _ h => absurd h (by omega)⟩
    simp [leafMem] at ha ⊢
    omega
  have loop1 := lowLoop cs hlf (by omega) hlo hi hcb hcs t I0
  have eq : Sparse.leafM lf cs = (seqM (lowSave lf cs) (foldA 3) 0 >>= fun ws =>
      seqM (highSave lf cs (ws.map Prod.fst)) 3 (foldA 3) >>= fun ys =>
      hQuery (Scheme.Fold.wireFoldLeaf 3 0 lf (ys.map Prod.fst)) >>= fun ans => Scheme.Fold.leafFinM 3 0 lf ans >>= fun nd =>
      pure ((nd,(ws ++ ys).map Prod.fst),(ws ++ ys).map Prod.snd)) := rfl
  rw [eq]
  have hbody : HybRun t (seqM (lowSave lf cs) (foldA 3) 0 >>= fun ws =>
      seqM (highSave lf cs (ws.map Prod.fst)) 3 (foldA 3) >>= fun ys =>
      hQuery (Scheme.Fold.wireFoldLeaf 3 0 lf (ys.map Prod.fst)) >>= fun ans => Scheme.Fold.leafFinM 3 0 lf ans >>= fun nd =>
      pure ((nd, (ws ++ ys).map Prod.fst), (ws ++ ys).map Prod.snd))
      (foldA 3 * 8906 + ((6500 + 6 * 5024 + 25 * 42 + 2 * (6500 + 6 * 816 + 25 * 42)) + 2000))
      (fun v r c => Ret s v callerClob [(0x1000,0x1060),(0x1600,0x1780),(0x3600,0x38d0),leafArea lf,stk s 160] ∧
        NodeRegs v .x10 .x11 .x12 r.1.1 ∧ InLeaf 3 r.1.1 ∧ slotsAt v lf r.2 ∧ Cost c 244000 926) := by
    refine (HybRun.bind loop1 (m₂ := (6500+6*5024+25*42 + 2*(6500+6*816+25*42)) + 2000)
      (P₂ := fun _ _ c1 v r c2 =>
        Ret s v callerClob [(0x1000,0x1060),(0x1600,0x1780),(0x3600,0x38d0),leafArea lf,stk s 160] ∧
        NodeRegs v .x10 .x11 .x12 r.1.1 ∧ InLeaf 3 r.1.1 ∧ slotsAt v lf r.2 ∧ Cost (c1.add c2) 244000 926)
      (fun t1 ws c1 ⟨I1, hc1, rw1⟩ _ => ?_)).conseq le_rfl (by rintro _ _ _ ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)
    have loop2 := highLoop cs hlf (by omega) hlo hi hcb hcs t1 ws I1
    refine (HybRun.bind loop2 (m₂ := 2000)
      (P₂ := fun _ _ c2 v r c3 =>
        Ret s v callerClob [(0x1000,0x1060),(0x1600,0x1780),(0x3600,0x38d0),leafArea lf,stk s 160] ∧
        NodeRegs v .x10 .x11 .x12 r.1.1 ∧ InLeaf 3 r.1.1 ∧ slotsAt v lf r.2 ∧ Cost (c1.add (c2.add c3)) 244000 926)
      (fun u ys c ⟨I, hc, rw2⟩ _ => ?_)).conseq le_rfl (by rintro _ _ _ ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)
    have hys : ((withoutSlots (ws ++ ys)).drop (foldA 3)).map Prod.fst = ys.map Prod.fst := by
      rw [List.map_drop, without_fst, ← List.map_drop, ← I1.len, List.drop_left]
    have tail := (leafTail_hyb (F := F) (l := 3) (lf := lf) (tree := 0) (sv := 0) (cb := cb) (regStart s u) (by decide) (by omega) (by omega) (by omega) sphi (by decide)
      (fun h => absurd rfl h) hx2 (withoutSlots (ws ++ ys)) u I.inv).map
      (fun nd => ((nd, (ws ++ ys).map Prod.fst), (ws ++ ys).map Prod.snd))
    rw [map_eq_bind_pure_comp, bind_assoc, hys] at tail
    refine tail.conseq le_rfl ?_
    rintro v r c2 ⟨nd, ⟨q1, q2, q3, q4, qi, _, q6⟩, rfl⟩ _
    refine ⟨⟨q1, q2, fun a ha => ?_⟩, q4, qi, fun j hj k hk => ?_, ?_⟩
    · simp [stk, hF] at ha
      exact (q3 a (by simp [saveR]; omega)).trans (I.mem a (by simp [leafMem]; omega))
    · have e : ((ws ++ ys).map Prod.snd).getD j [] = ((ws ++ ys).getD j (0, [])).2 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases (ws ++ ys)[j]? <;> rfl
      change InChain (Sparse.read ((ws ++ ys).map Prod.snd) j k) ∧ Nd v _ (Sparse.read ((ws ++ ys).map Prod.snd) j k)
      unfold Sparse.read; rw [e]
      have hmem : (ws ++ ys).getD j (0, []) ∈ ws ++ ys := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [I.len]; exact hj)]
        exact List.getElem_mem ..
      have valid : validHist ((ws ++ ys).getD j (0, [])) := (List.mem_append.mp hmem).elim (rw1 _) (rw2 _)
      change j < 22 at hj
      exact ⟨getD_in (L := ((ws ++ ys).getD j (0, [])).2) zero_chain valid k, (I.slots j hj k hk).frame (s := u) q3
        (by unfold addr; omega) (by simp [saveR, addr]; omega)⟩
    · exact cost_mono (cost_add hc1 (cost_add hc q6)) (by decide) (by decide)
  refine (HybRun.steps_then a1 hbody).conseq (by decide) ?_
  rintro v r c ⟨ca, cb, _, hca, hba, _, ⟨h1, h2, h3, h4, h5⟩, _, rfl⟩ _
  exact ⟨h1, h2, h3, h4, ⟨by simp only [ExecCost.add, hba, Nat.zero_add] at *; have := h5.1; omega,
    by simp only [ExecCost.add, hba, Nat.zero_add] at *; exact h5.2⟩⟩

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1SparseLeaf

section E1SparseRows
namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.SgFieldHyb ShrincsGolfCandidate.S2769.Machine.SgTreeHyb

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
open SparseAt (addr)
open FtsOwn (Nd)

abbrev topW (F : Nat) := (0xde0000,0xfcfb00) :: treeW F 3 0x50000 none
abbrev TopCtx (s : MachineState) (F M : Nat) (seed : BitVec 128) :=
  TreeCtx s F 3 0 0x50000 M (optR none) (optR none) seed none none []

structure Rows (F M : Nat) (s : MachineState) (i : Nat) (xs : List Res) (t : MachineState) : Prop where
  inv : LeavesInv F 3 0 0x50000 M (optR none) (optR none) none (regStart s t) i (xs.map Prod.fst) t
  mem : MemEqOutside (topW F) s t
  slots : ∀ j < i, slotsAt t j ((xs.getD j ((0,[]),[])).2)

variable {s t : MachineState} {F M : Nat} {seed : BitVec 128} {xs : List Res} {i : Nat}
theorem Rows.len (I : Rows F M s i xs t) : xs.length = i := by simpa using I.inv.len

theorem metaSame {a b : MachineState} (eq : ∀ x, b.getMem x = a.getMem x) (h : MetaR a M 3) : MetaR b M 3 :=
  ⟨(eq _).trans h.m0,(eq _).trans h.m8,(eq _).trans h.m24,(eq _).trans h.m32,(eq _).trans h.m104,(eq _).trans h.m112⟩

theorem topStill (C : TopCtx s F M seed) (low : VM_HI + 160 ≤ F) (mem : MemEqOutside (topW F) s t) :
    TopCtx (regStart s t) F M seed := by
  have hvh : VM_HI = 0xfe0000 := rfl
  have K : ∀ a : Word, a.toNat < 0x1000 ∨ F+112 ≤ a.toNat → t.getMem a = s.getMem a := fun a ha =>
    mem a (by simp [topW,treeW,opR,htHeight]; omega)
  have hM := C.Mlo
  have hi := C.Mhi
  unfold MEMORY_BYTES at hi
  refine ⟨C.hl,C.F8,C.Flo,C.Fhi,C.M8,C.Mlo,C.Mhi,C.hH,?_,?_,by simp,by simp,C.hds,C.hpr,C.hprg,C.hop⟩
  · obtain ⟨a,b,c,d,e,f⟩ := C.row
    refine metaSame (a := t) (fun _ => rfl) ?_
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> rw [K _ (by natw; omega)] <;> assumption
  · change SkSeedInMem t seed
    exact ⟨(K _ (by left; decide)).trans C.seedm.1,(K _ (by left; decide)).trans C.seedm.2⟩

theorem slotsKeep {j : Nat} {cs : Sparse.Slots} (hj : j < htN 3) (old : slotsAt s j cs)
    (keep : ∀ a : Word, addr j 0 0 ≤ a.toNat → a.toNat < addr (j+1) 0 0 → t.getMem a = s.getMem a) :
    slotsAt t j cs := by
  intro c hc k hk
  obtain ⟨h,nd⟩ := old c hc k hk
  change j < 412 at hj
  change c < 22 at hc
  refine ⟨h,(keep _ ?_ ?_).trans nd.1,(keep _ ?_ ?_).trans nd.2.1,(keep _ ?_ ?_).trans nd.2.2⟩ <;>
    simp only [BitVec.toNat_ofNat,addr] <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega

theorem getSparse (C : TopCtx s F M seed) (low : VM_HI + 160 ≤ F) (co : List Nat) (cb : Word)
    (hcb : cb = coefBufA ∨ cb = coefBufB) (hi : i < htN 3) (J : Rows F M s i xs t)
    (hpc : t.pc = entSG.ht_tree + 0x84#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    HybRun t (Sparse.leafM i co) 250500 (fun u a c => u.pc = entSG.ht_tree + 0xcc#64 ∧
      NodeRegs u .x10 .x11 .x12 a.1.1 ∧ RegsPreserved callerClob t u ∧
      MemEqOutside [(0x1000,0x1060),(0x1600,0x1780),(0x3600,0x38d0),leafArea i,(F-160,F)] t u ∧
      InLeaf 3 a.1.1 ∧ slotsAt u i a.2 ∧ Cost c 250500 926) := by
  have hT := treeAt_SG
  have I := J.inv
  have S1 : MetaR t M 3 := metaSame (a := regStart s t) (fun _ => rfl) (topStill C low J.mem).row
  have ne : BitVec.ofNat 64 i ≠ optR none := fun h => by
    obtain ⟨_,no,_⟩ := (C.hpr i (lt_trans hi (by decide))).mp h
    cases no
  obtain ⟨t1,a1,p1,r1,m1⟩ := trD_cold t hpc I.regs
  rw [if_neg ne] at p1
  obtain ⟨t2,a2,p2,r2,m2,x13⟩ := trF_cold t1 p1 (I.regs.keep r1 (by decide))
  rw [if_neg ne] at p2
  have M2 : ∀ a, t2.getMem a = t.getMem a := fun a => (m2 a).trans (m1 a)
  have R2 : RegsPreserved [.x13] t t2 := r1.trans r2 (by decide) (fun _ h => h)
  have mk : MetaR t2 M 3 := ⟨(M2 _).trans S1.m0,(M2 _).trans S1.m8,(M2 _).trans S1.m24,
    (M2 _).trans S1.m32,(M2 _).trans S1.m104,(M2 _).trans S1.m112⟩
  have hMlo : VM_HI ≤ M := by have := C.Mlo; omega
  obtain ⟨t4,a4,p4,r4,m4,x10,x11,x12,x14,x15,x16⟩ := trH_cold t2 p2 (I.regs.keep R2 (by decide)) mk C.hl C.M8 hMlo C.Mhi
  obtain ⟨t5,a5,p5,ra5,r5,m5⟩ := call_step_cold hT.ht_tree_c1 (sgTree_cold 50 (by decide)) t4 p4
  have M5 : ∀ a, t5.getMem a = t.getMem a := fun a => (m5 a).trans ((m4 a).trans (M2 a))
  have R5 : RegsPreserved callerClob t t5 := (R2.trans r4 (c := callerClob) (by decide) (by decide)).trans r5 (fun _ h => h) (by decide)
  have k5 : ∀ r ≠ Reg.x1, t5.getReg r = t4.getReg r := fun r hr => r5 r (by simpa using hr)
  have hFh := C.Fhi
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hvh : VM_HI = 0xfe0000 := rfl
  have sp5 : (t5.getReg .x2).toNat = F := by rw [(I.regs.keep R5 (by decide)).r2,BitVec.toNat_ofNat]; omega
  have run := sparseLeaf t5 p5 i co cb hi (cbuf hcb) (coef_keep (rs := []) (fun a _ => M5 a) hco (cbuf hcb) (by simp))
    ⟨by rw [sp5]; exact C.F8,by rw [sp5]; omega,by rw [sp5]; omega⟩ (by rwa [sp5])
    ((k5 _ (by decide)).trans x10) ((k5 _ (by decide)).trans x11) ((k5 _ (by decide)).trans x12)
    ((k5 _ (by decide)).trans ((r4 _ (by decide)).trans x13)) ((k5 _ (by decide)).trans x14)
    ((k5 _ (by decide)).trans x15) ((k5 _ (by decide)).trans (x16.trans ((R2 _ (by decide)).trans h23)))
  refine (HybRun.steps_then (((a1.trans a2).trans a4).trans a5) run).conseq (by decide) ?_
  rintro u a c ⟨ca, cb_, _, hca, hba, _, ⟨⟨q1,q2,q3⟩,q4,q5,q6,q7⟩, _, rfl⟩ _
  rw [stk,sp5] at q3
  exact ⟨by rw [q1,ra5,BitVec.add_assoc]; rfl,q4,R5.trans q2 (fun _ h => h) (fun _ h => h),
    fun b hb => (q3 b hb).trans (M5 b),q5,q6,⟨by simp only [ExecCost.add,hba,Nat.zero_add] at *; have := q7.1; omega, by simp only [ExecCost.add,hba,Nat.zero_add] at *; exact q7.2⟩⟩

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1SparseRows

section E1SparseRowStep
namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.SgFieldHyb ShrincsGolfCandidate.S2769.Machine.SgTreeHyb

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
open SparseAt (addr)
open FtsOwn (Nd)


variable {s : MachineState} {F M : Nat} {seed : BitVec 128}

theorem rowStep (C : TopCtx s F M seed) (low : VM_HI + 160 ≤ F) (co : List Nat) (cb : Word)
    (hcb : cb = coefBufA ∨ cb = coefBufB) (i : Nat) (xs : List Res) (t : MachineState)
    (hi : i < htN 3) (J : Rows F M s i xs t) (hpc : t.pc = entSG.ht_tree + 0x84#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    HybRun t (Sparse.leafM i co) 252000 (fun u a c =>
      u.pc = entSG.ht_tree + (if i + 1 < htN 3 then 0x50#64 else 0x118#64) ∧
      Rows F M s (i + 1) (xs ++ [a]) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co ∧ Cost c 252000 926) := by
  have I := J.inv
  have hT := treeAt_SG
  have hN := htN_bd C.hl
  have hb := leafSlot_bd C.hl hi
  have hb' : 2 ^ htHeight 3 = 512 := rfl
  have hi' : i < 412 := hi
  have hMh := C.Mhi
  have hMl := C.Mlo
  have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  rw [hmb] at hMh
  have hhb : htHeight 3 ≤ 10 := by decide
  refine (HybRun.then_steps_var (M := 40) (getSparse C low co cb hcb hi J hpc h23 hco) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro t1 a c ⟨p1, v1, r1, m1, lt1, o1, c1⟩ _
  have kR : ∀ r ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22], r ∉ callerClob := by decide
  have mem1 : MemEqOutside (topW F) s t1 := fun b h => by
    rw [m1 b, J.mem b h]
    simp [topW,treeW,leafArea,addr] at h ⊢
    omega
  have R1 := I.regs.keep r1 kR
  have hvh : VM_HI = 0xfe0000 := rfl
  have hMlo : VM_HI ≤ M := by omega
  obtain ⟨t2, a2, p2, r2, m2, x10, x11, x13, x14, x15⟩ := trR_cold t1 p1 R1 (metaSame (a := regStart s t1) (fun _ => rfl) (topStill C low mem1).row) C.M8 hMlo C.Mhi
  obtain ⟨t3, a3, p3, ra3, r3, m3⟩ := call_step_cold hT.ht_tree_c2 (sgTree_cold 56 (by decide)) t2 p2
  obtain ⟨t4, a4, y10, y11, p4, r4, m4⟩ := leafPos_spec_cold t3 p3 3 i C.hl hi ((r3 _ (by decide)).trans x10) ((r3 _ (by decide)).trans x11)
  have M4 : ∀ b, t4.getMem b = t1.getMem b := fun b => (m4 b (by simp)).trans ((m3 b).trans (m2 b))
  have R4 : RegsPreserved callerClob t1 t4 := (r2.trans r3 (c := callerClob) (by decide) (by decide)).trans r4 (fun _ h => h) (by decide)
  obtain ⟨t5, a5, p5, r5, m5, z22, g0, g8, g16⟩ := trS_cold t4 (by rw [p4, ra3, BitVec.add_assoc]; rfl) (R1.keep R4 kR)
    (metaSame (a := regStart s t4) (fun _ => rfl) (topStill C low (t := t4) (fun b hb => (M4 b).trans (mem1 b hb))).row) C.M8 hMlo C.Mhi (by decide) (by decide) hb.2.2.1 hhb hb.2.2.2 (by omega) hN y10 y11
  have k4 : ∀ r ∈ [Reg.x13, .x14, .x15], t4.getReg r = t2.getReg r := by
    intro r hr
    have h1 : ∀ r ∈ [Reg.x13, .x14, .x15], r ∉ [Reg.x5, .x10, .x11] ∧ r ∉ [Reg.x1] := by decide
    exact (r4 r (h1 r hr).1).trans (r3 r (h1 r hr).2)
  have R5 : RegsPreserved (.x22 :: callerClob) t t5 :=
    ((r1.trans R4 (fun _ h => h) (fun _ h => h)).trans r5 (c := .x22 :: callerClob) (fun _ h => List.mem_cons_of_mem _ h) (by decide))
  have M5 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), leafArea i, (F - 160, F), (0x50000 + 32 * leafSlot 3 i, 0x50000 + 32 * leafSlot 3 i + 32)] t t5 := fun b hb => by
    rngs at hb
    rw [m5 b (by rngs; exact hb.2.2.2.2.2), M4, m1 b (by rngs; exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1⟩)]
  have hlen := I.len
  have K : ∀ b : Word, 0x38d0 ≤ b.toNat → (b.toNat < 0xde0000 ∨ 0xfcfb00 ≤ b.toNat) →
      (b.toNat < 0x50000 + 32 * leafSlot 3 i ∨ 0x50000 + 32 * leafSlot 3 i + 32 ≤ b.toNat) →
      (b.toNat < F - 160 ∨ F ≤ b.toNat) → t5.getMem b = t.getMem b := fun b h1 h2 h3 h4 =>
        M5 b (by simp [leafArea,addr]; omega)
  refine ⟨26, 26, t5, by decide, PSteps.of_eq (((a2.trans a3).trans a4).trans a5) rfl rfl, fun c2 hc2 hb2 _ => ⟨p5, ?_, (R5 _ (by decide)).trans h23, ?_,
    ⟨by simp only [ExecCost.add, hb2, Nat.add_zero] at *; have := c1.1; omega, by simp only [ExecCost.add, hb2, Nat.add_zero] at *; exact c1.2⟩⟩⟩
  · refine ⟨?_,fun b h => (M5 b ?_).trans (J.mem b h),?_⟩
    · rw [List.map_append,List.map_singleton]
      have S := I.regs
      refine ⟨⟨(R5 _ (by decide)).trans S.r2, (R5 _ (by decide)).trans S.r8, (R5 _ (by decide)).trans S.r9, (R5 _ (by decide)).trans S.r18,
        (R5 _ (by decide)).trans S.r19, (R5 _ (by decide)).trans S.r20, (R5 _ (by decide)).trans S.r21, z22⟩,
        I.keep.trans R5 (fun _ h => h) (by decide), fun _ _ => rfl, fun p hp => ?_, ?_, by simp [hlen], ?_, fun j hj => ?_, by simp⟩
      · have h104 : p.2 ≤ 80 := by revert p; decide
        rw [K _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)]
        exact I.saved p hp
      · rw [K _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)]
        exact I.tab
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact I.lt x h
        · rw [List.mem_singleton.mp h]; exact lt1
      · rw [getD_snoc _ _ _ _ (by omega), hlen]
        split_ifs with h
        · have hne := leafSlot_inj C.hl (by omega : j < htN 3) hi (by omega)
          have hbj := leafSlot_bd C.hl (by omega : j < htN 3)
          obtain ⟨e0, e8, e16⟩ := I.nodes j h
          refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)] <;> assumption
        · obtain rfl : j = i := by omega
          exact ⟨g0.trans ((k4 _ (by decide)).trans (x13.trans v1.1)), g8.trans ((k4 _ (by decide)).trans (x14.trans v1.2.1)),
            g16.trans ((k4 _ (by decide)).trans (x15.trans v1.2.2))⟩
    · simp [topW,treeW,leafArea,addr] at h ⊢
      omega
    · intro j hj
      have len := J.len
      rw [getD_snoc _ _ _ _ (by omega),len]
      split_ifs with h
      · refine slotsKeep (by omega : j < htN 3) (J.slots j h) ?_
        intro b h1 h2
        apply M5
        simp [leafArea,addr] at h1 h2 ⊢
        omega
      · obtain rfl : j = i := by omega
        refine slotsKeep hi o1 ?_
        intro b h1 h2
        rw [m5 b,M4]
        simp [addr] at h1 h2 ⊢
        omega
  · have hcl := hco.len
    have hbn : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 := by rcases hcb with rfl | rfl <;> decide
    refine coef_keep M5 hco (cbuf hcb) ?_
    simp [leafArea,addr]
    omega

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1SparseRowStep

section E1SparseGroups
namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.SgFieldHyb ShrincsGolfCandidate.S2769.Machine.SgTreeHyb

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
open SparseAt (addr)
open FtsOwn (Nd)


variable {s : MachineState} {F M : Nat} {seed : BitVec 128}


theorem rowsHead {t u : MachineState} {i : Nat} {xs : List Res}
    (low : VM_HI + 160 ≤ F) (hi : i < htN 3) (J : Rows F M s i xs t)
    (I : LeavesInv F 3 0 0x50000 M (optR none) (optR none) none (regStart s t) i (xs.map Prod.fst) u) :
    Rows F M s i xs u := by
  have hvh : VM_HI = 0xfe0000 := rfl
  refine ⟨⟨I.regs,I.keep,fun _ _ => rfl,I.saved,I.tab,I.len,I.lt,I.nodes,I.opened⟩,
    fun a ha => (I.mem a (fun b hb => ha b (List.mem_cons_of_mem _ hb))).trans (J.mem a ha),?_⟩
  intro j hj
  refine slotsKeep (lt_trans hj hi) (J.slots j hj) ?_
  intro a ha hb
  have : i < 412 := hi
  apply I.mem
  simp [addr,treeW,opR,htHeight] at ha hb ⊢
  omega

def groupM (seed : BitVec 128) (g : Nat) :=
  coefsM seed 3 0 g >>= fun co => seqM (fun j => Sparse.leafM (12 * g + j) co) (grpLeaves 3 g) 0

theorem rowsGroup (C : TopCtx s F M seed) (low : VM_HI + 160 ≤ F) (g : Nat) (xs : List Res) (t : MachineState)
    (hg : 12 * g < htN 3) (J : Rows F M s (12*g) xs t) (hpc : t.pc = entSG.ht_tree + 0x50#64) :
    HybRun t (groupM seed g) 3240000 (fun u ys c =>
      u.pc = entSG.ht_tree + (if 12 * g + grpLeaves 3 g < htN 3 then 0x50#64 else 0x118#64) ∧
      Rows F M s (12 * g + grpLeaves 3 g) (xs ++ ys) u ∧ Cost c (210550+grpLeaves 3 g*252100) (12*926+13)) := by
  have hT := treeAt_SG
  unfold groupM
  have hgl : grpLeaves 3 g = min 12 (htN 3 - 12 * g) := rfl
  refine (HybRun.bind (m₂ := 12 * 252100) (P₂ := fun _ _ c1 u ys c2 => u.pc = entSG.ht_tree + (if 12 * g + grpLeaves 3 g < htN 3 then 0x50#64 else 0x118#64) ∧ Rows F M s (12 * g + grpLeaves 3 g) (xs ++ ys) u ∧ Cost (c1.add c2) (210550 + grpLeaves 3 g * 252100) (12 * 926 + 13)) (group_head_hyb (topStill C low J.mem) g _ t hg J.inv hpc) ?_).conseq (by unfold COEFS_STEPS_HYB; decide) (by rintro _ _ _ ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)
  rintro t1 co c1 ⟨p1, I0, ⟨cb, hcb, h23, hco⟩, hc1⟩ _
  have I1 := rowsHead low hg J I0
  have loop := hyb_seqM_run (f := fun j => Sparse.leafM (12 * g + j) co) (n := grpLeaves 3 g) (m := 252100) (K := 252100) (B := 926)
    (I := fun j ys u => u.pc = entSG.ht_tree + (if j < grpLeaves 3 g then 0x84#64 else if 12 * g + j < htN 3 then 0x50#64 else 0x118#64) ∧
      Rows F M s (12 * g + j) (xs ++ ys) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ?_
    (grpLeaves 3 g) 0 [] t1 (by omega) ⟨by rw [p1, if_pos (by omega)], by rwa [List.append_nil], h23, hco⟩
  · have hb1 : grpLeaves 3 g * 252100 ≤ 12 * 252100 := Nat.mul_le_mul_right _ (by omega)
    refine loop.conseq hb1 ?_
    rintro u ys c ⟨⟨q1, q2, _, _⟩, hc⟩ _
    rw [if_neg (by omega)] at q1
    have hb3 : grpLeaves 3 g * (926) ≤ 12 * (926) := Nat.mul_le_mul_right _ (by omega)
    exact ⟨by simpa using q1, by simpa using q2, cost_mono (cost_add hc1 hc) (by unfold COEFS_CYC_HYB; omega) (by omega)⟩
  · rintro j ys u hj ⟨q1, q2, q3, q4⟩
    rw [if_pos hj] at q1
    refine (HybRun.then_steps_var (M := 3) (rowStep C low co cb hcb (12 * g + j) (xs ++ ys) u (by omega) q2 q1 q3 q4) ?_).conseq (by decide) (fun _ _ _ h _ => h)
    rintro v a c ⟨e1, e2, e3, e4, e5⟩ _
    rw [List.append_assoc] at e2
    by_cases hj' : j + 1 < grpLeaves 3 g
    · rw [if_pos (by omega)] at e1
      obtain ⟨w, b1, b2, b3, _, b4⟩ := trA_cold v e1 e2.inv.regs (by have := htN_bd C.hl; omega)
      rw [if_neg (by omega)] at b2
      refine ⟨3, 6, w, le_rfl, b1, fun c2 hc2 hb2 _ => ⟨⟨by rw [b2, if_pos hj'], ?_, (b3 _ (by decide)).trans e3, coef_keep (rs := []) (fun a _ => b4 a) e4 (cbuf hcb) (by simp)⟩,
        ⟨by simp only [ExecCost.add, hb2, Nat.add_zero] at *; have := e5.1; omega, by simp only [ExecCost.add, hb2, Nat.add_zero] at *; exact e5.2⟩⟩⟩
      have nk : ∀ {a : Word} {nd : Node}, NodeAt v a nd → NodeAt w a nd := fun h => ⟨(b4 _).trans h.1, (b4 _).trans h.2.1, (b4 _).trans h.2.2⟩
      have E := e2.inv
      refine ⟨⟨E.regs.keep b3 (by decide), E.keep.trans b3 (fun _ h => h) (by decide), fun _ _ => rfl,
        fun p hp => (b4 _).trans (E.saved p hp), (b4 _).trans E.tab, E.len, E.lt, fun j hj => nk (E.nodes j hj), by simp⟩,
        fun b hb => (b4 b).trans (e2.mem b hb),?_⟩
      exact fun q hq => slotsKeep (by omega : q < htN 3) (e2.slots q hq) (fun a _ _ => b4 a)
    · exact ⟨0, 0, v, by decide, PSteps.refl _, fun c2 hc2 hb2 _ => ⟨⟨by rw [e1, if_neg hj']; rfl, e2, e3, e4⟩, ⟨by simp only [ExecCost.add, hb2, Nat.add_zero] at *; have := e5.1; omega, by simp only [ExecCost.add, hb2, Nat.add_zero] at *; exact e5.2⟩⟩⟩


end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1SparseGroups

section E1SparseLeaves
namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.SgFieldHyb ShrincsGolfCandidate.S2769.Machine.SgTreeHyb

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
open SparseAt (addr)
open FtsOwn (Nd)


variable {s : MachineState} {F M : Nat} {seed : BitVec 128}


/-- Charge the fixed call for each group and the leaf work for the remaining rows.
The last group only has four rows, so charging twelve there would exceed the budget. -/
theorem groupsRun (C : TopCtx s F M seed) (low : VM_HI + 160 ≤ F) :
    ∀ n g (xs : List Res) (t : MachineState), g + n = 35 →
      Rows F M s (min (12 * g) 412) xs t →
      t.pc = entSG.ht_tree + (if 12 * g < 412 then 0x50#64 else 0x118#64) →
      HybRun t (seqM (groupM seed) n g) (n * 3240000) (fun u gs c =>
        u.pc = entSG.ht_tree + 0x118#64 ∧ Rows F M s 412 (xs ++ gs.flatten) u ∧
        Cost c (n * 210550 + (412 - min (12 * g) 412) * 252100) (n * (12 * 926 + 13))) := by
  intro n
  induction n with
  | zero =>
    intro g xs t hgn J hp
    rw [if_neg (by omega)] at hp
    rw [Nat.min_eq_right (by omega)] at J
    exact (HybRun.ret ([] : List (List Res))).conseq (by omega) fun u gs c ⟨h1, h2, h3⟩ _ => by
      subst h1; subst h2; rw [h3]; exact ⟨hp, by simpa using J, ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
  | succ n ih =>
    intro g xs t hgn J hp
    have hg : 12 * g < htN 3 := by change 12 * g < 412; omega
    rw [if_pos (show 12 * g < 412 by omega)] at hp
    rw [Nat.min_eq_left (by omega)] at J
    have head := rowsGroup C low g xs t hg J hp
    have hgl : 12 * g + grpLeaves 3 g = min (12 * (g + 1)) 412 := by unfold grpLeaves; change 12 * g + min 12 (412 - 12 * g) = _; omega
    rw [seqM]
    refine (HybRun.bind head (m₂ := n * 3240000)
      (P₂ := fun _ ys c1 u gs c2 => u.pc = entSG.ht_tree + 0x118#64 ∧ Rows F M s 412 (xs ++ gs.flatten) u ∧
        Cost (c1.add c2) ((n + 1) * 210550 + (412 - min (12 * g) 412) * 252100) ((n + 1) * (12 * 926 + 13)))
      (fun u ys c1 ⟨pu, Ju, hc1⟩ _ => ?_)).conseq (by omega) (by rintro _ _ _ ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)
    rw [hgl] at pu Ju
    have tail := (ih (g + 1) (xs ++ ys) u (by omega) Ju (by simpa [htN] using pu)).map (ys :: ·)
    rw [map_eq_bind_pure_comp] at tail
    refine tail.conseq le_rfl ?_
    rintro v gs c2 ⟨rest, ⟨pv, Jv, hc2⟩, rfl⟩ _
    have hrem : grpLeaves 3 g + (412 - min (12 * (g + 1)) 412) = 412 - min (12 * g) 412 := by omega
    refine ⟨pv, by simpa [List.flatten, List.append_assoc] using Jv, cost_mono (cost_add hc1 hc2) ?_ ?_⟩
    · rw [← hrem, Nat.add_mul]; omega
    · rw [Nat.add_mul, Nat.one_mul]; omega

theorem sparseLeaves (C : TopCtx s F M seed) (low : VM_HI + 160 ≤ F) (t : MachineState)
    (I : Rows F M s 0 [] t) (hpc : t.pc = entSG.ht_tree + 0x50#64) :
    HybRun t (Sparse.leavesM seed) (35 * 3240000) (fun u xs c =>
      u.pc = entSG.ht_tree + 0x118#64 ∧ Rows F M s 412 xs u ∧
      Cost c (35 * 210550 + 412 * 252100) (35 * (12 * 926 + 13))) := by
  have run := (groupsRun C low 35 0 [] t rfl (by simpa using I) (by simpa using hpc)).map List.flatten
  have eq : Sparse.leavesM seed = List.flatten <$> seqM (groupM seed) 35 0 := by
    rw [Sparse.leavesM, map_eq_bind_pure_comp]; rfl
  rw [eq]
  refine run.conseq le_rfl ?_
  rintro u xs c ⟨gs, ⟨h1, h2, h3⟩, rfl⟩ _
  exact ⟨h1, by simpa using h2, by simpa using h3⟩

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1SparseLeaves

section E1SparseTree

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.TreeT
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.SgFieldHyb ShrincsGolfCandidate.S2769.Machine.SgTreeHyb

set_option maxRecDepth 8000

set_option maxHeartbeats 1500000

namespace TreeT

theorem rowsCache {s : MachineState} {F M : Nat} {xs : List Res} {t : MachineState}
    (J : Rows F M s (htN 3) xs t) (nds : List Node) (p : VT × VT) :
    SparseCacheAt t ⟨nds,p,xs.map Prod.snd⟩ := by
  have E : ∀ i, (xs.map Prod.snd).getD i [] = (xs.getD i ((0,[]),[])).2 := by
    intro i
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases xs[i]? <;> rfl
  constructor
  · intro j hj c hc k hk
    simp only [E]
    exact (J.slots j hj c hc k hk).1
  · intro j hj c hc k hk
    simp only [E]
    exact FtsOwn.nd_iff.mpr (J.slots j hj c hc k hk).2

theorem sparseTreeRun {s : MachineState} {F M : Nat} {tab : Word} {seed : BitVec 128}
    (C : TopCtx s F M seed) (low : VM_HI + 160 ≤ F)
    (hpc : s.pc = SG_PC_ht_tree) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112))
    (htab : MsTabAt s tab 3) (ht8 : tab.toNat % 8 = 0) (htlo : F + 112 ≤ tab.toNat) (hthi : tab.toNat + 640 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = 3#64) (ha1 : s.getReg .x11 = 0#64) (ha2 : s.getReg .x12 = BitVec.ofNat 64 0x50000)
    (ha3 : s.getReg .x13 = optR none) (ha4 : s.getReg .x14 = optR none) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) (ha6 : s.getReg .x16 = tab) :
    HybRun s (Sparse.treeM searchP seed) TR_STEPS_HYB3 (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), (0x50040, 0x58000), (MS_STATE, MS_TAB_END), (0xde0000, 0xfcfb00), (F - 160, F + 112)] ∧
      Cost c (TR_CYC_HYB3 + msCyc 3) (trBl 3) ∧ LeavesAt t (BitVec.ofNat 64 0x50000) 3 r.1.nds ∧
      match r.1.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t (BitVec.ofNat 64 0x50000) (htShape 3) p ∧ SparseCacheAt t ⟨r.1.nds, p, r.2⟩) := by
  obtain ⟨n1, n2, n3⟩ := tree_nums C.hl
  have hF := C.Flo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hvh : VM_HI = 0xfe0000 := rfl
  have hT := treeAt_SG
  have htr : 0 < 2 ^ 64 := by decide
  have h512 : 2 ^ htHeight 3 = 512 := rfl
  obtain ⟨t1, a1, p1, r1, m1, R1, S1, z1⟩ := trP_cold s hpc hsp C.F8 (by omega) C.Fhi ha0 ha1 ha2 ha3 ha4 ha5
  have I1 : Rows F M s 0 [] t1 := by
    refine ⟨⟨R1, r1, fun _ _ => rfl, S1, z1, rfl, by simp, fun _ h => absurd h (by omega), by simp⟩,
      fun b hb => m1 b ?_, fun _ h => absurd h (by omega)⟩
    simp [topW, treeW] at hb ⊢
    omega
  unfold Sparse.treeM
  have hbody : HybRun t1 (Sparse.leavesM seed >>= fun xs =>
      searchP (htCtx 3 0 ((xs.map Prod.fst).map Prod.fst)) (htShape 3) (htHeight 3) >>=
      fun t => pure ((⟨(xs.map Prod.fst).map Prod.fst, (xs.map Prod.fst).map Prod.snd, t⟩ : TreeOut), xs.map Prod.snd))
      (35 * 3240000 + (4 * 27 + (42 + (msCyc 3 + (htShape 3).hard) + 18) + 13 * 27))
      (fun t r c => Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), (0x50040, 0x58000), (MS_STATE, MS_TAB_END), (0xde0000, 0xfcfb00), (F - 160, F + 112)] ∧
        Cost c (TR_CYC_HYB3 - 1000 + msCyc 3) (trBl 3) ∧ LeavesAt t (BitVec.ofNat 64 0x50000) 3 r.1.nds ∧
        match r.1.top with
        | none => t.getReg .x10 = 0#64
        | some p => t.getReg .x10 = 1#64 ∧ PairAt t (BitVec.ofNat 64 0x50000) (htShape 3) p ∧ SparseCacheAt t ⟨r.1.nds, p, r.2⟩) := by
    refine (HybRun.bind (sparseLeaves C low t1 I1 p1) (m₂ := 4 * 27 + (42 + (msCyc 3 + (htShape 3).hard) + 18) + 13 * 27)
      (P₂ := fun _ _ _ u (r : TreeOut × Sparse.Cache) c => Ret s u callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), (0x50040, 0x58000), (MS_STATE, MS_TAB_END), (0xde0000, 0xfcfb00), (F - 160, F + 112)] ∧
        Cost c (msCyc 3 + 1400) (htShape 3).hard ∧ LeavesAt u (BitVec.ofNat 64 0x50000) 3 r.1.nds ∧
        match r.1.top with
        | none => u.getReg .x10 = 0#64
        | some p => u.getReg .x10 = 1#64 ∧ PairAt u (BitVec.ofNat 64 0x50000) (htShape 3) p ∧ SparseCacheAt u ⟨r.1.nds, p, r.2⟩)
      ?_).conseq le_rfl ?_
    · rintro t2 xs c2 ⟨p2, J, hc2⟩ _
      have I2 := J.inv
      obtain ⟨t3, a3, p3, r3, m3, x10, x11, x12⟩ := trT_cold t2 p2 I2.regs C.F8 (by omega) C.Fhi
      obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step_cold hT.ht_tree_c3 (sgTree_cold 73 (by decide)) t3 p3
      have M4 : ∀ b, t4.getMem b = t2.getMem b := fun b => (m4 b).trans (m3 b)
      have R4 : RegsPreserved callerClob t2 t4 := r3.trans r4 (by decide) (by decide)
      have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
      have sp4 : t4.getReg .x2 = BitVec.ofNat 64 F := (R4 _ (by decide)).trans I2.regs.r2
      have sp4n : (t4.getReg .x2).toNat = F := by rw [sp4, BitVec.toNat_ofNat]; omega
      have hlen := I2.len
      obtain ⟨nds, hnds⟩ : ∃ nds, (xs.map Prod.fst).map Prod.fst = nds := ⟨_, rfl⟩
      have hnl : nds.length = htN 3 := by rw [← hnds, List.length_map, hlen]; rfl
      have hnt : ∀ x ∈ nds, InLeaf 3 x := by
        rw [← hnds]; intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact I2.lt y hy
      have hnd : ∀ i < htN 3, NodeAt t4 (BitVec.ofNat 64 (0x50000 + 32 * leafSlot 3 i)) (nds.getD i 0) := fun i hi => by
        have h := I2.nodes i hi
        rw [← fst_getD, hnds] at h
        exact ⟨(M4 _).trans h.1, (M4 _).trans h.2.1, (M4 _).trans h.2.2⟩
      have hHn : (BitVec.ofNat 64 0x50000).toNat = 0x50000 := rfl
      have htab4 : MsTabAt t4 tab 3 := fun i hi => by
        have hn : (tab + BitVec.ofNat 64 (8 * i)).toNat = tab.toNat + 8 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [M4, J.mem _ (by simp [topW, treeW, opR, hn, h512]; omega)]
        exact htab i hi
      have run := hyb_ms_search_3 t4 (htCtx 3 0 nds) (htShape 3) (htHeight 3) 3 0 tab (BitVec.ofNat 64 0x50000) p4
        (.ht 3 0 nds C.hl htr) rfl htab4 ht8 (by rw [sp4n]; omega) hthi (by decide) (by decide) (by decide)
        (fun i h1 h2 => by
          obtain ⟨⟨b1, b2⟩, b3, b4⟩ := tipLeaf_slot C.hl h1 h2
          have g1 := hnd _ b1; have g2 := hnd _ b3
          rw [b2, show 32 * (2 * i) = 64 * i by omega, BitVec.ofNat_add] at g1
          rw [b4, show 32 * (2 * i + 1) = 64 * i + 32 by omega, BitVec.ofNat_add] at g2
          exact ⟨g1, g2⟩)
        ⟨by rw [sp4n]; exact hF8, by rw [sp4n]; omega, by rw [sp4n]; omega⟩
        ((k4 _ (by decide)).trans (x10.trans (I2.tab.trans ha6))) ((k4 _ (by decide)).trans x11) ((k4 _ (by decide)).trans x12)
      simp only [hnds]
      have run' := HybRun.bind (m₂ := 13 * 27)
        (P₂ := fun _ _ _ t6 (r : TreeOut × Sparse.Cache) c6 => Ret s t6 callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), (0x50040, 0x58000), (MS_STATE, MS_TAB_END), (0xde0000, 0xfcfb00), (F - 160, F + 112)] ∧
          Cost c6 (13 * 27) 0 ∧ LeavesAt t6 (BitVec.ofNat 64 0x50000) 3 r.1.nds ∧
          match r.1.top with
          | none => t6.getReg .x10 = 0#64
          | some p => t6.getReg .x10 = 1#64 ∧ PairAt t6 (BitVec.ofNat 64 0x50000) (htShape 3) p ∧ SparseCacheAt t6 ⟨r.1.nds, p, r.2⟩)
        run (fun t5 top c5 ⟨⟨p5, r5, m5⟩, hc5, q5⟩ _ => by
        rw [hHn, stk, sp4n] at m5
        obtain ⟨t6, a6, p6, r6, m6, z2, zs⟩ := trX_cold t5 (by rw [p5, ra4, BitVec.add_assoc]; rfl) ((r5 _ (by decide)).trans sp4) C.F8 (by omega) C.Fhi
        have M6 : MemEqOutside [(0x1000, 0x1060), (0x50000 + 64, 0x50000 + 64 * tip0 3), (MS_STATE, MS_TAB_END), (F - 144, F)] t2 t6 := fun b hb => by rw [m6, m5 b hb, M4]
        simp only [MS_STATE, MS_TAB_END] at M6 ⊢
        have sv : ∀ p ∈ treeSave, t6.getReg p.1 = s.getReg p.1 := fun p hp => by
          have h104 : p.2 ≤ 80 := by revert p; decide
          rw [zs p hp, ← m6, M6 _ (by rngs; natw; omega)]
          exact I2.saved p hp
        refine (HybRun.steps_then a6 (HybRun.ret ((⟨nds, (xs.map Prod.fst).map Prod.snd, top⟩ : TreeOut), xs.map Prod.snd))).conseq (by omega) ?_
        rintro _ _ c6 ⟨ca, cb, _, hca, hba, _, ⟨rfl, rfl, hcb⟩, _, rfl⟩ _
        refine ⟨⟨?_, fun r hr => ?_, fun b hb => ?_⟩, ⟨by simp only [ExecCost.add, hcb, hba, Nat.add_zero] at *; omega, by simp only [ExecCost.add, hcb, hba, Nat.add_zero] at *; exact Nat.zero_le _⟩, ⟨hnl, hnt, fun i hi => ?_⟩, ?_⟩
        · rw [p6, sv (.x1, 0) (by decide)]
        · by_cases h2 : r = .x2
          · rw [h2, z2, hsp]
          by_cases hs : r ∈ treeSave.map Prod.fst
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
            exact sv p hp
          · have h1 : ∀ r ∈ treeAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ treeSave.map Prod.fst := by decide
            have hA : r ∉ treeAll := fun h => (h1 r h).elim hr (fun h => h.elim h2 hs)
            rw [r6 r (by simp only [List.mem_cons, not_or]; exact ⟨h2, hs⟩), r5 r hr, R4 r hr, I2.keep r hA]; rfl
        · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb
          have htip : tip0 3 ≤ 512 := by decide
          rw [M6 b (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), J.mem b (by simp only [topW, treeW, opR, h512, ↓reduceIte, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)]
        · have hb := leafSlot_bd C.hl hi
          have hb2 := leafSlot_tip C.hl hi
          have h := I2.nodes i hi
          rw [← fst_getD, hnds] at h
          rw [← BitVec.ofNat_add, show 2 ^ (htHeight 3 - shallow 3 i) + leafIdx 3 i = leafSlot 3 i from rfl]
          refine h.of_memEqOutside M6 ?_ ?_ ?_ <;> rngs <;> natw <;> omega
        · have x6 := r6 .x10 (by decide)
          cases top with
          | none => exact x6.trans q5
          | some p =>
            refine ⟨x6.trans q5.1, q5.2.congr m6, (rowsCache J nds p).frame ?_⟩
            intro b hb
            exact M6 b (by simp; omega))
      refine (HybRun.steps_then (a3.trans a4) run').conseq (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right (Nat.add_le_add_right (by decide) _) _) ?_
      rintro u r c ⟨c0, c1, _, hc0c, hc0b, _, ⟨_, _, c5, c6, ⟨_, hc5, _⟩, _, ⟨hret, hc6, hlv, htop⟩, _, rfl⟩, _, rfl⟩ _
      exact ⟨hret, cost_mono (cost_add (K := 108) (B := 0) ⟨by rw [hc0b, Nat.mul_zero, Nat.zero_add]; omega, by omega⟩ (cost_add hc5 hc6)) (by generalize msCyc 3 = _M; omega) (by generalize (htShape 3).hard = _H; omega), hlv, htop⟩
    · rintro u r c ⟨_, _, c2, c3, ⟨_, _, hc2⟩, _, ⟨hret, hc3, hlv, htop⟩, _, rfl⟩ _
      have htrb : trBl 3 = 389795 + (htShape 3).hard := by
        unfold trBl
        rw [show nGrps 3 = 35 from rfl, show htL 3 = 22 from rfl, show htW 3 = 43 from rfl, show dblN 3 = 1 from rfl]
      exact ⟨hret, cost_mono (cost_add hc2 hc3) (by unfold TR_CYC_HYB3; generalize msCyc 3 = _M; omega) (by rw [htrb]; generalize (htShape 3).hard = _H; omega), hlv, htop⟩
  have htrb : trBl 3 = 389795 + (htShape 3).hard := by
    unfold trBl
    rw [show nGrps 3 = 35 from rfl, show htL 3 = 22 from rfl, show htW 3 = 43 from rfl, show dblN 3 = 1 from rfl]
  refine (HybRun.steps_then a1 hbody).conseq (by unfold TR_STEPS_HYB3; rw [htrb]; generalize msCyc 3 = _M; generalize (htShape 3).hard = _H; omega) ?_
  rintro u r c ⟨c0, c1, _, hc0c, hc0b, _, ⟨hret, hc1, hlv, htop⟩, _, rfl⟩ _
  exact ⟨hret, cost_mono (cost_add (K := 540) (B := 0) ⟨by rw [hc0b, Nat.mul_zero, Nat.zero_add]; omega, by omega⟩ hc1) (by unfold TR_CYC_HYB3; generalize msCyc 3 = _M; omega) (by exact le_rfl), hlv, htop⟩

end TreeT

/-- Top tree construction, including all the checkpoint rows for later openings. -/
theorem sparseTree_spec : SparseTreeSpec := by
  intro s seed m tab hpc hm hm8 hmlo hmhi htab ht8 htlo hthi hseed hsp ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have hl : 3 < 4 := by decide
  have hs : (s.getReg .x2).toNat = RO_R0 := by rw [hsp]; rfl
  have hs8 : (s.getReg .x2).toNat % 8 = 0 := by rw [hs]; decide
  have hslo : 0xfe0000 + 272 ≤ (s.getReg .x2).toNat := by rw [hs]; decide
  have hvh : VM_HI = 0xfe0000 := rfl
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 112 := ⟨(s.getReg .x2).toNat - 112, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : BitVec.ofNat 64 m.toNat = m := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hng : ∀ i < 1000, BitVec.ofNat 64 i ≠ optR none := fun i hi e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, show (optR none).toNat = 18446744073709551615 from rfl] at this
    omega
  have C : TreeT.TopCtx s F m.toNat seed := by
    refine ⟨hl,by omega,by omega,by omega,hm8,by omega,hmhi,Or.inl rfl,?_,hseed,by simp,by simp,?_,fun i hi => ?_,fun g hg => ?_,fun i hi => ?_⟩
    · rw [← hMe] at hm
      exact ⟨(congrArg s.getMem (BitVec.add_zero _).symm).trans (hm.get hl (i := 0) (by decide)), hm.get hl (i := 1) (by decide), hm.get hl (i := 3) (by decide),
        hm.get hl (i := 4) (by decide), hm.get hl (i := 13) (by decide), hm.get hl (i := 14) (by decide)⟩
    · intro c
      rw [List.getD_eq_default _ _ (by simp)]
      decide
    · exact ⟨fun h => absurd h (hng i hi),by rintro ⟨p,h,_⟩; cases h⟩
    · refine ⟨fun h => ?_,by rintro ⟨p,h,_⟩; cases h⟩
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat,show (rv64_divu (optR none) 12#64).toNat = 1537228672809129301 from rfl] at this
      omega
    · exact ⟨fun h => absurd h (hng i hi),by rintro ⟨⟩⟩
  have run := TreeT.sparseTreeRun C (by omega) hpc hx2 htab ht8 (by omega) hthi ha0 ha1 ha2 ha3 ha4 (ha5.trans hMe.symm) ha6
  refine run.conseq le_rfl ?_
  rintro t r c ⟨h1,h2⟩ _
  refine ⟨?_,h2⟩
  rw [stk,hF,show F + 112 - 272 = F - 160 by omega]
  exact h1

end ShrincsGolfCandidate.S2769.Machine

end E1SparseTree
