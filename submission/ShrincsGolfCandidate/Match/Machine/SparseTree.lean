import ShrincsGolfCandidate.Match.Machine.FtsSign
import ShrincsGolfCandidate.Match.Machine.HtOpenProof
import ShrincsGolfCandidate.Match.Machine.SparseCycle
import ShrincsGolfCandidate.Match.Machine.SgCache
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.SignFacts
import ShrincsGolfCandidate.Match.Machine.SignTopLoop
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

open SparseAt (addr)
variable {s u v : MachineState} {lf i F k : Nat}
variable {es : List Node} {x : Node}

theorem enter (h : Context F lf i) (hp : s.pc = SG_PC_ht_leaf + 0x114#64)
    (sp : s.getReg .x2 = W F) (h8 : s.getReg .x8 = 3#64) (h18 : s.getReg .x18 = W lf)
    (h27 : s.getReg .x27 = W i) (h13 : s.getReg .x13 = headWord lf i)
    (nd : NodeRegs s .x10 .x11 .x12 x) (pre : TreeT.FoldPre s 3 0 i es) :
    ∃ t, Steps signImage s 14 20 t ∧ Ready F lf i s es 0 0 [] t x := by
  obtain ⟨v,a,p,ra,f⟩ := entryRun hp h8
  obtain ⟨w,b,q,b1,b2,b3,g⟩ := pushRun p h.hi h.align ((f.1 _ (by decide)).trans sp)
  have sw : Fr [.x1,.x5] [(F+104,F+128)] s w :=
    (f.weaken (fun _ x => x) (by simp [FtsOwn.Sub])).trans (g.weaken (by simp) (FtsOwn.Sub.refl _))
  obtain ⟨t,c,r,pos,j,l⟩ := startRun h.leaf h.ch q ((sw.1 _ (by decide)).trans h18) ((sw.1 _ (by decide)).trans h27)
  have st : Fr [.x1,.x5,.x6,.x19,.x25] [(F+104,F+128)] s t :=
    (sw.weaken (by decide) (FtsOwn.Sub.refl _)).trans (l.weaken (by decide) (by simp [FtsOwn.Sub]))
  refine ⟨t,(a.trans b).trans c,r,(st.1 _ (by decide)).trans sp,?_,?_,?_,pos,j,
    ⟨(st.1 _ (by decide)).trans nd.1,(st.1 _ (by decide)).trans nd.2.1,(st.1 _ (by decide)).trans nd.2.2⟩,
    pre.keep (by decide) (st.1 _ (by decide)) st.2 (by have := h.lo; simp; omega),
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
    Run u (pure (x,xs ++ [x])) 9 0 (Done F lf i s es) := by
  obtain ⟨v,a,p,_,f,slots⟩ := writeSlot h (by decide) (by decide) I
  rw [if_pos rfl] at p
  obtain ⟨t,b,q,z,t25,g⟩ := popRun p h.hi h.align ((f.1 _ (by decide)).trans I.sp)
  have fg : Fr [.x1,.x5,.x19,.x25] [(addr lf i 6,addr lf i 6 + 24)] u t :=
    (f.weaken (by decide) (FtsOwn.Sub.refl _)).trans (g.weaken (by decide) (by simp [FtsOwn.Sub]))
  have st := (I.fr.trans (slotFrame h (by decide) f)).trans (g.weaken (by decide) (by simp [FtsOwn.Sub]))
  obtain ⟨_,_,lo,hi⟩ := h.atSlot (show 6 < 7 by decide)
  have keep : ∀ o < 128, v.getMem (W (F+o)) = u.getMem (W (F+o)) := fun o ho =>
    mem_nat f.2 (by have := h.hi; omega) (by simp; omega)
  refine Run.steps (a.trans b) le_rfl (Run.ret ?_)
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
  · exact (slots k hk).frame g.2 (by have := (h.atSlot hk).1; omega) (by simp)
  · exact TreeT.pairKeep (by decide) (I.pair (by decide) hi) fg.2 (by simp; omega)

theorem saveM_run {r a b : Nat} (h : Context F lf i) (hp : s.pc = SG_PC_ht_leaf + 0x114#64)
    (sp : s.getReg .x2 = W F) (h8 : s.getReg .x8 = 3#64) (h18 : s.getReg .x18 = W lf)
    (h19 : s.getReg .x19 = 0#64) (h27 : s.getReg .x27 = W i) (h13 : s.getReg .x13 = headWord lf i)
    (nd : NodeRegs s .x10 .x11 .x12 x) (pre : TreeT.FoldPre s 3 0 i es) (rt : TreeT.Rt 3 i r a b) :
    Run s (Sparse.saveM (TreeT.runM 3 0 lf i es) x) (125 + 6*r + b*42) 42 (Done F lf i s es) := by
  obtain ⟨t,z,I⟩ := enter h hp sp h8 h18 h27 h13 nd pre
  let c := r + b*8 + 16
  let d := r + b*2 + 16
  have eq : 125 + 6*r + b*42 = 20 + (c + (c + (c + (c + (c + (d + 9)))))) := by unfold c d; omega
  rw [eq]
  unfold Sparse.saveM
  refine Run.steps z (by decide) ?_
  refine Run.bind (K' := c + (c + (c + (c + (d + 9)))) ) (B' := 34)
    (cycle (n := 8) h (by decide) (by decide) rfl rt I) ?_
  intro t1 x1 I1
  refine Run.bind (K' := c + (c + (c + (d + 9)))) (B' := 26)
    (cycle (n := 8) h (by decide) (by decide) rfl rt I1) ?_
  intro t2 x2 I2
  refine Run.bind (K' := c + (c + (d + 9))) (B' := 18)
    (cycle (n := 8) h (by decide) (by decide) rfl rt I2) ?_
  intro t3 x3 I3
  refine Run.bind (K' := c + (d + 9)) (B' := 10)
    (cycle (n := 8) h (by decide) (by decide) rfl rt I3) ?_
  intro t4 x4 I4
  refine Run.bind (K' := d + 9) (B' := 2)
    (cycle (n := 8) h (by decide) (by decide) rfl rt I4) ?_
  intro t5 x5 I5
  refine Run.bind (K' := 9) (B' := 0)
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
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000


open SparsePad (W Context row)
open FtsOwn (Nd)
set_option maxHeartbeats 1500000

theorem sparseChain {F lf : Nat} {cb : Word} {c : Nat} (cs : List Nat) (es : List Node) {r a b : Nat}
    (hR : Rt 3 c r a b) (s : MachineState) (hpc : s.pc = entSG.ht_leaf + 0x68#64)
    (h : LeafRegs s F 3 0 lf 0 cb c) (C : Context F lf c) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs) (hP : FoldPre s 3 0 c es) :
    SimRun signImage s (Sparse.saveM (runM 3 0 lf c es) (startOf cs lf c)) (1565 + 6*r + b*42) (fun t y k =>
      t.pc = entSG.ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000,0x1060),(0x3600,0x38d0),row lf c,(F-32,F),(F+104,F+128)] s t ∧
      (∀ j < 7, Nd t (SparseAt.addr lf c j) (y.2.getD j 0)) ∧ (foldA 3 ≤ c → PairBlk t 3 0 es) ∧
      Cost k (2195 + 6*r + b*42) 42) := by
  have hT := treeAt_SG
  have hFhi' := C.hi
  have hF8 := C.align
  have hFlo := C.lo
  have hlf : lf < 4096 := lt_trans C.leaf (by decide)
  have hc' : c < 22 := C.ch
  have hl : 3 < 4 := by decide
  -- start value
  obtain ⟨s1, a1, p1, r1, m1, v1, w1⟩ := lfA_spec hT s hpc h hlf hc'
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := call_step hT.ht_leaf_c0 s1 p1
  have R2 : RegsPreserved callerClob s s2 := r1.trans r2 (fun _ h => h) (by decide)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have sp2 : (s2.getReg .x2).toNat = F := by rw [(h.keep R2).r2, BitVec.toNat_ofNat]; omega
  obtain ⟨s3, n3, y3, hn3, hy3, a3, v3, p3, r3, m3⟩ := polyAt_spec hT.field s2 p2 (L_MAX * (lf % 12) + c + 1) cb cs (by simp only [L_MAX]; omega) hcb
    (coef_keep (rs := []) (fun a _ => M2 a) hcs hcb (by simp)) ⟨by rw [sp2]; exact hF8, by rw [sp2]; omega, by rw [sp2]; unfold MEMORY_BYTES; omega⟩
    ((r2 _ (by decide)).trans v1) ((r2 _ (by decide)).trans w1)
  rw [ra2] at p3
  have R3 : RegsPreserved callerClob s s3 := R2.trans r3 (fun _ h => h) (fun _ h => h)
  have M3 : MemEqOutside [(F - 32, F)] s s3 := fun a ha => (m3 a (by rw [stk, sp2]; exact ha)).trans (M2 a)
  obtain ⟨s4, a4, p4, r4, m4, v4⟩ := lfB_spec hT s3 (by rw [p3, BitVec.add_assoc]; rfl) (h.keep R3) hl hlf hc' (by decide)
  have R4 : RegsPreserved callerClob s s4 := R3.trans r4 (fun _ h => h) (by decide)
  have M4 : MemEqOutside [(F - 32, F)] s s4 := fun a ha => (m4 a).trans (M3 a ha)
  have V4 : NodeRegs s4 .x10 .x11 .x12 (startOf cs lf c) :=
    ⟨(r4 _ (by decide)).trans v3.1, (r4 _ (by decide)).trans v3.2.1, (r4 _ (by decide)).trans v3.2.2⟩
  have A4 := ((a1.trans a2).trans a3).trans a4
  have P4 : FoldPre s4 3 0 c es := hP.keep hl (R4 _ (by decide)) M4 (by simp only [List.forall_mem_singleton]; omega)

  rw [if_pos rfl] at p4
  obtain ⟨s5,a5,p5,r5,m5,_,_,_,_⟩ := lfG_spec hT s4 p4 (h.keep R4)
  have R5 : RegsPreserved callerClob s s5 := R4.trans r5 (fun _ h => h) (by decide)
  have H := h.keep R5
  have run := SparsePad.saveM_run C p5 H.r2 H.r8 H.r18 H.r19 H.r27 ((r5 _ (by decide)).trans v4)
    ⟨(r5 _ (by decide)).trans V4.1,(r5 _ (by decide)).trans V4.2.1,(r5 _ (by decide)).trans V4.2.2⟩
    (P4.keep (rs := []) hl (r5 _ (by decide)) (fun a _ => m5 a) (by simp)) hR
  refine (SimRun.steps_then (A4.trans a5) run).conseq (by omega) ?_
  rintro t y k ⟨k1,⟨D,cost⟩,_,rfl⟩ _
  refine ⟨D.hp,D.nd,R5.trans D.fr.1 (fun _ h => h) (fun _ h => h),fun z hz => ?_,D.slots,D.pair,
    cost_mono (cost_add (cost_steps _ _) cost) (by omega) le_rfl⟩
  rw [D.fr.2 _ (by simp [SparsePad.changes,SparsePad.scratch] at hz ⊢; tauto),m5,M4 z (by simp at hz ⊢; tauto)]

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
    (hlf : lf < htN 3) (hF8 : F%8 = 0) (hFlo : 0xfcfb00 ≤ F) (hFhi : F+128 ≤ 2^24)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs)
    (i : Nat) (xs : Hist) (t : MachineState) (hi : i < htL 3) (J : Cached F lf cb s i xs t)
    (es : List Node) (hes : foldA 3 ≤ i → es = (xs.map Prod.fst).take (foldA 3)) {r a b : Nat} (hR : Rt 3 i r a b) :
    SimRun signImage t (Sparse.saveM (runM 3 0 lf i es) (startOf cs lf i)) (1575+6*r+b*42)
      (fun u y c => Cached F lf cb s (i+1) (xs ++ [y]) u ∧ Cost c (2205+6*r+b*42) 42) := by
  have I := J.inv
  have C : Context F lf i := ⟨hF8,hFlo,hFhi,hlf,hi⟩
  have pre : FoldPre t 3 0 i es := fun h => by rw [hes h,← without_fst]; exact I.pre (by decide) h
  have hb : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 ∨ cb.toNat = 0x6400 := by rcases hcb with rfl | rfl | rfl <;> decide
  have lf' : lf < 412 := hlf
  have i' : i < 22 := hi
  have run := sparseChain cs es hR t (by rw [I.pc,if_pos hi]) I.regs C hcb
    (coef_keep J.mem hcs hcb (by simp [leafMem,leafArea,addr]; omega)) pre
  refine (SimRun.then_steps_var (M := 10) run ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro u y c ⟨p1,n1,r1,m1,o1,oP,c1⟩ _
  obtain ⟨v,st,p2,r2,m2,x27,x24,g0,g1⟩ := lfH_spec treeAt_SG u p1 (I.regs.keep r1) hi (by decide)
  refine ⟨10,10,v,le_rfl,st,?_,cost_mono (cost_add c1 (cost_steps _ _)) (by omega) (by omega)⟩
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
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000


open SparsePad (W Context row)
open FtsOwn (Nd)
set_option maxHeartbeats 1200000
open SparseAt (addr)
open Corr

def validHist (x : Node × List Node) := InChain x.1 ∧ ∀ n ∈ x.2, InChain n

private theorem lowBound (lf ch : Nat) : ∀ n st nd, InChain nd → PathInv InChain (htChainM 3 0 lf ch st n nd)
  | 0, _, _, h => h
  | n+1, st, _, _ => by rw [htChainM]; intro a; exact lowBound lf ch n (st+1) _ (Corr.inChain_chainNodeOf a)

private theorem highBound (lf ch : Nat) (es : List Node) :
    ∀ n st nd, InChain nd → PathInv InChain (Scheme.Fold.foldChainM 3 0 lf ch es st n nd)
  | 0, _, _, h => h
  | n+1, st, _, _ => by rw [Scheme.Fold.foldChainM]; intro a; exact highBound lf ch es n (st+1) _ (Corr.inChain_chainNodeOf a)

theorem save_in (run : Sparse.Run) (h : ∀ j n x, InChain x → PathInv InChain (run j n x))
    (x : Node) (hx : InChain x) : PathInv validHist (Sparse.saveM run x) := by
  refine PathInv.bind (h _ _ _ hx) fun a ha => PathInv.bind (h _ _ _ ha) fun b hb =>
    PathInv.bind (h _ _ _ hb) fun c hc => PathInv.bind (h _ _ _ hc) fun d hd =>
    PathInv.bind (h _ _ _ hd) fun e he => PathInv.bind (h _ _ _ he) fun y hy => ?_
  change validHist (y,[x,a,b,c,d,e,y])
  simp [validHist,hx,ha,hb,hc,hd,he,hy]

abbrev Res := List Node × Sparse.Slots
def slotsAt (t : MachineState) (lf : Nat) (cache : Sparse.Slots) : Prop :=
  ∀ c < htL 3, ∀ k < 7, InChain (Sparse.read cache c k) ∧ Nd t (addr lf c k) (Sparse.read cache c k)

abbrev lowSave (lf : Nat) (cs : List Nat) (c : Nat) :=
  Sparse.saveM (htChainM 3 0 lf c) (startOf cs lf c)
abbrev highSave (lf : Nat) (cs : List Nat) (es : List Node) (c : Nat) :=
  Sparse.saveM (Scheme.Fold.foldChainM 3 0 lf c es) (startOf cs lf c)

theorem validLoop {f : Nat → OracleComp HashSpec (Node × List Node)} {n i m : Nat}
    {P : MachineState → Hist → ExecCost → Prop} {t : MachineState}
    (h : SimRun signImage t (seqM f n i) m P) (r : ∀ j, PathInv validHist (f j)) :
    SimRun signImage t (seqM f n i) m (fun u xs c => P u xs c ∧ ∀ x ∈ xs, validHist x) := by
  refine h.inv ?_
  clear h
  induction n generalizing i with
  | zero => rw [seqM]; exact fun _ h => nomatch h
  | succ n ih =>
    rw [seqM]
    refine PathInv.bind (r i) fun x hx => PathInv.bind (@ih _) fun xs hxs => ?_
    change ∀ y ∈ x :: xs, validHist y
    exact List.forall_mem_cons.mpr ⟨hx,hxs⟩

section
variable {F lf : Nat} {s : MachineState} {cb : Word} (cs : List Nat) (hlf : lf < htN 3) (f8 : F%8 = 0)
    (hlo : 0xfcfb00 ≤ F) (hi : F+128 ≤ 2^24) (hcb : CBuf cb) (hcs : CoefAt s cb cs)
include hlf f8 hlo hi hcb hcs

theorem lowLoop (t : MachineState) (I0 : Cached F lf cb s 0 [] t) :
    SimRun signImage t (seqM (lowSave lf cs) (foldA 3) 0) (foldA 3*2655) (fun u ws c =>
      Cached F lf cb s (foldA 3) ws u ∧ Cost c (foldA 3*3285) (foldA 3*42) ∧ ∀ x ∈ ws, validHist x) := by
  have step := cached_step (F := F) cs s hlf f8 hlo hi hcb hcs
  have loop1 := seqM_run (image := signImage) (f := lowSave lf cs) (I := Cached F lf cb s)
    (n := foldA 3) (m := 2655) (K := 3285) (B := 42)
    (fun i xs t hi I => by
      have r := step i xs t (lt_trans hi (by decide)) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi,rfl,rfl,rfl⟩)
      have e : runM 3 0 lf i [] = htChainM 3 0 lf i := by funext j n x; simp [runM,hi]
      rw [e] at r; exact r) (foldA 3) 0 [] t rfl I0
  have check : ∀ i, PathInv validHist (lowSave lf cs i) := fun i =>
    save_in (htChainM 3 0 lf i) (fun j n => lowBound lf i n j) (startOf cs lf i) (start_in cs lf i)
  refine (validLoop loop1 check).conseq le_rfl ?_
  rintro u ws c ⟨⟨I,hc⟩,h⟩ _
  exact ⟨by rwa [List.nil_append] at I,hc,h⟩

theorem highLoop (t1 : MachineState) (ws : Hist) (I1 : Cached F lf cb s (foldA 3) ws t1) :
    SimRun signImage t1 (seqM (highSave lf cs (ws.map Prod.fst)) 3 (foldA 3)) (1575+6*221+25*42 + 2*(1575+6*45+25*42))
      (fun u ys c => Cached F lf cb s (htL 3) (ws ++ ys) u ∧ Cost c (2205+6*221+25*42 + 2*(2205+6*45+25*42)) (3*42) ∧
        ∀ x ∈ ys, validHist x) := by
  have step := cached_step (F := F) cs s hlf f8 hlo hi hcb hcs
  have hes : (ws.map Prod.fst).take (foldA 3) = ws.map Prod.fst := List.take_of_length_le (by rw [List.length_map,I1.len])
  let J := fun i xs t => Cached F lf cb s i xs t ∧ foldA 3 ≤ i ∧ (xs.map Prod.fst).take (foldA 3) = ws.map Prod.fst
  have step2 : ∀ {r a b : Nat} i xs t, i < htL 3 → J i xs t → Rt 3 i r a b →
      SimRun signImage t (highSave lf cs (ws.map Prod.fst) i) (1575+6*r+b*42) (fun u y c =>
        (foldA 3 < i+1 ∧ J (i+1) (xs ++ [y]) u) ∧ Cost c (2205+6*r+b*42) 42) := by
    rintro r a b i xs t hi ⟨I,h1,h2⟩ hR
    have r' := step i xs t hi I (ws.map Prod.fst) (fun _ => h2.symm) hR
    have e : runM 3 0 lf i (ws.map Prod.fst) = Scheme.Fold.foldChainM 3 0 lf i (ws.map Prod.fst) := by
      funext j n x; simp [runM,Nat.not_lt.mpr h1]
    rw [e] at r'
    refine r'.conseq le_rfl ?_
    rintro u y c ⟨L,hc⟩ _
    exact ⟨⟨by omega,L,by omega,by rw [List.map_append,List.take_append_of_le_length (by rw [List.length_map,I.len]; exact h1),h2]⟩,hc⟩
  have loop2 := seqM_run_first (image := signImage) (f := highSave lf cs (ws.map Prod.fst)) (n := htL 3)
    (I := fun i xs t => foldA 3 < i ∧ J i xs t)
    (m := 1575+6*45+25*42) (K := 2205+6*45+25*42) (B := 42) (m0 := 1575+6*221+25*42) (K0 := 2205+6*221+25*42)
    (fun i xs t hi ⟨h0,I⟩ => step2 i xs t hi I (Or.inr (Or.inr ⟨h0,rfl,rfl,rfl⟩))) 2 (foldA 3) ws t1 rfl
    (step2 (foldA 3) ws t1 (by decide) ⟨I1,le_rfl,hes⟩ (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)))
  have check : ∀ i, PathInv validHist (highSave lf cs (ws.map Prod.fst) i) := fun i =>
    save_in (Scheme.Fold.foldChainM 3 0 lf i (ws.map Prod.fst)) (fun j n => highBound lf i (ws.map Prod.fst) n j)
      (startOf cs lf i) (start_in cs lf i)
  refine (validLoop loop2 check).conseq le_rfl ?_
  rintro u ys c ⟨⟨⟨_,I,_,_⟩,hc⟩,h⟩ _
  exact ⟨I,hc,h⟩
end

theorem sparseLeaf (s : MachineState) (hpc : s.pc = entSG.ht_leaf)
    (lf : Nat) (cs : List Nat) (cb : Word) (hlf : lf < htN 3) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs) (hsp : StackOK s 160) (hcache : 0xfcfb00+160 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = 3#64) (ha1 : s.getReg .x11 = 0#64)
    (ha2 : s.getReg .x12 = W lf) (ha3 : s.getReg .x13 = 0#64) (ha4 : s.getReg .x14 = W (htL 3))
    (ha5 : s.getReg .x15 = W (htW 3 - 1)) (ha6 : s.getReg .x16 = cb) :
    SimRun signImage s (Sparse.leafM lf cs) 60500 (fun t r c =>
      Ret s t callerClob [(0x1000,0x1060),(0x1600,0x1780),(0x3600,0x38d0),leafArea lf,(0x70000+96*lf,0x70000+96*lf+96),stk s 160] ∧
      staged t lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ slotsAt t lf r.2 ∧ Cost c 74400 924) := by
  obtain ⟨sp8,_,sphi⟩ := hsp
  obtain ⟨F,hF⟩ : ∃ F, (s.getReg .x2).toNat = F+128 := ⟨(s.getReg .x2).toNat-128,by omega⟩
  have hx2 : s.getReg .x2 = W (F+128) := by rw [← hF,W,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [hF] at sp8 sphi
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hlo : 0xfcfb00 ≤ F := by omega
  have hi : F+128 ≤ 2^24 := sphi
  have hl : lf < 412 := hlf
  obtain ⟨t,a1,p1,r1,m1,R1,x24,S1,z1⟩ := lfP_spec (l := 3) (tree := 0) (sv := 0) treeAt_SG s hpc hx2 (by omega) (by omega) sphi ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have I0 : Cached F lf cb s 0 [] t := by
    refine ⟨⟨p1,R1,rfl,x24,r1,fun _ _ => rfl,S1,fun _ h => absurd h (by omega),fun n h1 h2 h3 => z1 n (by omega) h2 h3,
      fun h => absurd rfl h,fun h => absurd h (by decide)⟩,m1.mono fun a ha => ?_,fun _ h => absurd h (by omega)⟩
    simp [leafMem] at ha ⊢
    omega
  have loop1 := lowLoop cs hlf (by omega) hlo hi hcb hcs t I0
  unfold Sparse.leafM
  refine steps_run (m := 19*2655 + ((1575+6*221+25*42 + 2*(1575+6*45+25*42)) + 56)) a1 ?_ (by decide)
  refine VfCommonHelpers.SimRun.bind_flat (m₂ := (1575+6*221+25*42 + 2*(1575+6*45+25*42)) + 56) loop1 ?_
  rintro t1 ws c1 ⟨I1,hc1,rw1⟩ _
  have loop2 := highLoop cs hlf (by omega) hlo hi hcb hcs t1 ws I1
  refine VfCommonHelpers.SimRun.bind_flat (m₂ := 56) loop2 ?_
  rintro u ys c ⟨I,hc,rw2⟩ _
  have hys : ((withoutSlots (ws ++ ys)).drop (foldA 3)).map Prod.fst = ys.map Prod.fst := by
    rw [List.map_drop,without_fst,← List.map_drop,← I1.len,List.drop_left]
  obtain ⟨v,st,q1,q2,q3,q4⟩ := leafTail_spec (F := F) (l := 3) (lf := lf) (tree := 0) (sv := 0) (cb := cb)
    treeAt_SG (regStart s u) (by decide) (by omega) (by omega) (by omega) sphi hx2 (withoutSlots (ws ++ ys)) u I.inv
  rw [hys] at q4
  refine (SimRun.of_steps_val (ys.map Prod.fst,(ws ++ ys).map Prod.snd) st).conseq le_rfl ?_
  rintro v' r c2 ⟨rfl,rfl,rfl⟩ _
  refine ⟨⟨q1,q2,fun a ha => ?_⟩,q4,?_,fun j hj k hk => ?_,?_⟩
  · simp [stk,hF] at ha
    exact (q3 a (by simp [saveR]; omega)).trans (I.mem a (by simp [leafMem]; omega))
  · intro x h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact (rw2 y hy).1
  · have e : ((ws ++ ys).map Prod.snd).getD j [] = ((ws ++ ys).getD j (0,[])).2 := by
      rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]; cases (ws ++ ys)[j]? <;> rfl
    change InChain (Sparse.read ((ws ++ ys).map Prod.snd) j k) ∧ Nd v' _ (Sparse.read ((ws ++ ys).map Prod.snd) j k)
    unfold Sparse.read
    rw [e]
    have hmem : (ws ++ ys).getD j (0,[]) ∈ ws ++ ys := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [I.len]; exact hj)]
      exact List.getElem_mem ..
    have valid : validHist ((ws ++ ys).getD j (0,[])) := (List.mem_append.mp hmem).elim (rw1 _) (rw2 _)
    change j < 22 at hj
    exact ⟨getD_in (L := ((ws ++ ys).getD j (0,[])).2) zero_chain valid.2 k,(I.slots j hj k hk).frame (s := u) q3
      (by unfold addr; omega) (by simp [saveR,addr]; omega)⟩
  · exact cost_mono (cost_add (cost_steps _ _) (cost_add hc1 (cost_add hc (cost_steps _ _)))) (by decide) (by decide)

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

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
open SparseAt (addr)
open FtsOwn (Nd)

abbrev topW (F : Nat) := (0xde0000,0xfcfb00) :: treeW F
abbrev TopCtx (s : MachineState) (F M : Nat) (seed : BitVec 128) :=
  TreeCtx s F 3 0 0x50000 M (-1) (-1) seed

structure Rows (F M : Nat) (s : MachineState) (i : Nat) (xs : List Res) (t : MachineState) : Prop where
  inv : LeavesInv F 3 0 0x50000 M (-1) (-1) (regStart s t) i xs t
  mem : MemEqOutside (topW F) s t
  slots : ∀ j < i, slotsAt t j ((xs.getD j ([],[])).2)

variable {s t : MachineState} {F M : Nat} {seed : BitVec 128} {xs : List Res} {i : Nat}
theorem Rows.len (I : Rows F M s i xs t) : xs.length = i := I.inv.len

theorem metaSame {a b : MachineState} (eq : ∀ x, b.getMem x = a.getMem x) (h : MetaR a M 3) : MetaR b M 3 :=
  ⟨(eq _).trans h.m0,(eq _).trans h.m8,(eq _).trans h.m24,(eq _).trans h.m32,(eq _).trans h.m104,(eq _).trans h.m112⟩

theorem topStill (C : TopCtx s F M seed) (low : 0xfcfb00+160 ≤ F) (mem : MemEqOutside (topW F) s t) :
    TopCtx (regStart s t) F M seed := by
  have K : ∀ a : Word, a.toNat < 0x1000 ∨ F+112 ≤ a.toNat → t.getMem a = s.getMem a := fun a ha =>
    mem a (by simp [topW,treeW]; omega)
  have hM := C.Mlo
  have hi := C.Mhi
  unfold MEMORY_BYTES at hi
  refine ⟨C.hl,C.F8,C.Flo,C.Fhi,C.M8,C.Mlo,C.Mhi,C.hH,?_,?_,C.hpr,C.hprg,C.hop⟩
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

theorem getSparse (C : TopCtx s F M seed) (low : 0xfcfb00+160 ≤ F) (co : List Nat) (cb : Word)
    (hcb : cb = coefBufA ∨ cb = coefBufB) (hi : i < htN 3) (J : Rows F M s i xs t)
    (hpc : t.pc = entSG.ht_tree + 0x84#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    SimRun signImage t (Sparse.leafM i co) 60512 (fun u a c => u.pc = entSG.ht_tree + 0xcc#64 ∧
      staged u i a.1 ∧ RegsPreserved callerClob t u ∧
      MemEqOutside [(0x1000,0x1060),(0x1600,0x1780),(0x3600,0x38d0),leafArea i,(0x70000+96*i,0x70000+96*i+96),(F-160,F)] t u ∧
      (∀ x ∈ a.1, InChain x) ∧ slotsAt u i a.2 ∧ Cost c 74412 924) := by
  have hT := treeAt_SG
  have I := J.inv
  have S1 : MetaR t M 3 := metaSame (a := regStart s t) (fun _ => rfl) (topStill C low J.mem).row
  have ne := C.hpr i (lt_trans hi (by decide))
  obtain ⟨t1,a1,p1,r1,m1⟩ := trD_spec hT t hpc I.regs
  rw [if_neg ne] at p1
  obtain ⟨t2,a2,p2,r2,m2,x13⟩ := trF_spec hT t1 p1 (I.regs.keep r1 (by decide))
  rw [if_neg ne] at p2
  have M2 : ∀ a, t2.getMem a = t.getMem a := fun a => (m2 a).trans (m1 a)
  have R2 : RegsPreserved [.x13] t t2 := r1.trans r2 (by decide) (fun _ h => h)
  have mk : MetaR t2 M 3 := ⟨(M2 _).trans S1.m0,(M2 _).trans S1.m8,(M2 _).trans S1.m24,
    (M2 _).trans S1.m32,(M2 _).trans S1.m104,(M2 _).trans S1.m112⟩
  obtain ⟨t4,a4,p4,r4,m4,x10,x11,x12,x14,x15,x16⟩ := trH_spec hT t2 p2 (I.regs.keep R2 (by decide)) mk C.hl C.M8 C.Mhi
  obtain ⟨t5,a5,p5,ra5,r5,m5⟩ := call_step hT.ht_tree_c1 t4 p4
  have M5 : ∀ a, t5.getMem a = t.getMem a := fun a => (m5 a).trans ((m4 a).trans (M2 a))
  have R5 : RegsPreserved callerClob t t5 := (R2.trans r4 (c := callerClob) (by decide) (by decide)).trans r5 (fun _ h => h) (by decide)
  have k5 : ∀ r ≠ Reg.x1, t5.getReg r = t4.getReg r := fun r hr => r5 r (by simpa using hr)
  have hFh := C.Fhi
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have sp5 : (t5.getReg .x2).toNat = F := by rw [(I.regs.keep R5 (by decide)).r2,BitVec.toNat_ofNat]; omega
  have run := sparseLeaf t5 p5 i co cb hi (cbuf hcb) (coef_keep (rs := []) (fun a _ => M5 a) hco (cbuf hcb) (by simp))
    ⟨by rw [sp5]; exact C.F8,by rw [sp5]; omega,by rw [sp5]; omega⟩ (by rwa [sp5])
    ((k5 _ (by decide)).trans x10) ((k5 _ (by decide)).trans x11) ((k5 _ (by decide)).trans x12)
    ((k5 _ (by decide)).trans ((r4 _ (by decide)).trans x13)) ((k5 _ (by decide)).trans x14)
    ((k5 _ (by decide)).trans x15) ((k5 _ (by decide)).trans (x16.trans ((R2 _ (by decide)).trans h23)))
  refine steps_run (((a1.trans a2).trans a4).trans a5) (run.conseq (m₂ := 60500) le_rfl ?_) (by decide)
  rintro u a c ⟨⟨q1,q2,q3⟩,q4,q5,q6,q7⟩ _
  rw [stk,sp5] at q3
  exact ⟨by rw [q1,ra5,BitVec.add_assoc]; rfl,q4,R5.trans q2 (fun _ h => h) (fun _ h => h),
    fun b hb => (q3 b hb).trans (M5 b),q5,q6,cost_mono (cost_add (cost_steps _ _) q7) (by decide) le_rfl⟩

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

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
open SparseAt (addr)
open FtsOwn (Nd)


variable {s : MachineState} {F M : Nat} {seed : BitVec 128}

theorem rowStep (C : TopCtx s F M seed) (low : 0xfcfb00+160 ≤ F) (co : List Nat) (cb : Word)
    (hcb : cb = coefBufA ∨ cb = coefBufB) (i : Nat) (xs : List Res) (t : MachineState)
    (hi : i < htN 3) (J : Rows F M s i xs t) (hpc : t.pc = entSG.ht_tree + 0x84#64) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    SimRun signImage t (Sparse.leafM i co) 60538 (fun u a c =>
      u.pc = entSG.ht_tree + (if i + 1 < htN 3 then 0x50#64 else 0x118#64) ∧
      Rows F M s (i + 1) (xs ++ [a]) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co ∧ Cost c 74438 924) := by
  have I := J.inv
  have hT := treeAt_SG
  have hN := htN_bd C.hl
  have hi' : i < 412 := hi
  have hF := C.Flo
  have hFh := C.Fhi
  have hmb : MEMORY_BYTES = 16777216 := rfl
  refine (SimRun.then_steps_var (M := 26) (getSparse C low co cb hcb hi J hpc h23 hco) ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t1 a c ⟨p1, v1, r1, m1, lt1, o1, c1⟩ _
  have mem1 : MemEqOutside (topW F) s t1 := fun b h => by
    rw [m1 b, J.mem b h]
    simp [topW,treeW,leafArea,addr] at h ⊢
    omega
  obtain ⟨t2,a2,p2,r2,m2⟩ := trR_spec hT t1 p1
  obtain ⟨t5,a5,p5,r5,m5,z22⟩ := trS_spec hT t2 p2 ((I.regs.keep r1 (by decide)).keep r2 (by decide))
    (metaSame (a := regStart s t2) (fun _ => rfl) (topStill C low (t := t2) (fun b hb => (m2 b).trans (mem1 b hb))).row)
    C.M8 C.Mhi (by omega) hN
  have R5 : RegsPreserved (.x22 :: callerClob) t t5 :=
    (r1.trans r2 (c := callerClob) (fun _ h => h) (by decide)).trans r5 (fun _ h => List.mem_cons_of_mem _ h) (by decide)
  have M5 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), leafArea i, (0x70000+96*i, 0x70000+96*i+96), (F - 160, F)] t t5 :=
    fun b hb => (m5 b).trans ((m2 b).trans (m1 b hb))
  have hlen := I.len
  refine ⟨4, 4, t5, by decide, a2.trans a5, p5, ?_, (R5 _ (by decide)).trans h23, ?_,
    cost_mono (cost_add c1 (cost_steps _ _)) (by omega) (by omega)⟩
  · refine ⟨?_,fun b hb => (m5 b).trans ((m2 b).trans (mem1 b hb)),?_⟩
    · have S := I.regs
      refine ⟨⟨(R5 _ (by decide)).trans S.r2, (R5 _ (by decide)).trans S.r8, (R5 _ (by decide)).trans S.r9, (R5 _ (by decide)).trans S.r18,
        (R5 _ (by decide)).trans S.r19, (R5 _ (by decide)).trans S.r20, (R5 _ (by decide)).trans S.r21, z22⟩,
        I.keep.trans R5 (fun _ h => h) (by decide), fun _ _ => rfl, fun p hp => ?_, ?_, by simp [hlen], fun j hj => ?_⟩
      · have h104 : p.2 ≤ 80 := by revert p; decide
        rw [M5 _ (by unfold leafArea SparseAt.addr; rngs; natw; omega)]
        exact I.saved p hp
      · rw [M5 _ (by unfold leafArea SparseAt.addr; rngs; natw; omega)]
        exact I.tab
      · rw [getD_snoc _ _ _ _ (by omega), hlen]
        split_ifs with h
        · obtain ⟨⟨size, mem⟩, lt⟩ := I.nodes j h
          refine ⟨⟨size, fun k hk => ?_⟩, lt⟩
          have addr : 0x70000 + 96*j + 32*k < 2 ^ 64 := by omega
          have addr8 : 458752+96*j+32*k+8 < 18446744073709551616 := by omega
          have addr16 : 458752+96*j+32*k+16 < 18446744073709551616 := by omega
          refine (mem k hk).of_memEqOutside M5 ?_ ?_ ?_ <;> unfold leafArea SparseAt.addr <;> rngs <;> natw <;> simp only [Nat.mod_eq_of_lt (show 458752 + 96*j + 32*k < 18446744073709551616 from addr), Nat.mod_eq_of_lt addr8, Nat.mod_eq_of_lt addr16] <;> omega
        · obtain rfl : j = i := by omega
          refine ⟨⟨v1.1, fun k hk => ?_⟩, lt1⟩
          obtain ⟨e0, e8, e16⟩ := v1.2 k hk
          exact ⟨(m5 _).trans ((m2 _).trans e0), (m5 _).trans ((m2 _).trans e8), (m5 _).trans ((m2 _).trans e16)⟩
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
        exact (m5 b).trans (m2 b)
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

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
open SparseAt (addr)
open FtsOwn (Nd)


variable {s : MachineState} {F M : Nat} {seed : BitVec 128}


theorem rowsHead {t u : MachineState} {i : Nat} {xs : List Res}
    (low : 0xfcfb00+160 ≤ F) (hi : i < htN 3) (J : Rows F M s i xs t)
    (I : LeavesInv F 3 0 0x50000 M (-1) (-1) (regStart s t) i xs u) :
    Rows F M s i xs u := by
  refine ⟨⟨I.regs,I.keep,fun _ _ => rfl,I.saved,I.tab,I.len,I.nodes⟩,
    fun a ha => (I.mem a (fun b hb => ha b (List.mem_cons_of_mem _ hb))).trans (J.mem a ha),?_⟩
  intro j hj
  refine slotsKeep (lt_trans hj hi) (J.slots j hj) ?_
  intro a ha hb
  have : i < 412 := hi
  apply I.mem
  simp [addr,treeW] at ha hb ⊢
  omega

def groupM (seed : BitVec 128) (g : Nat) :=
  coefsM seed 3 0 g >>= fun co => seqM (fun j => Sparse.leafM (12 * g + j) co) (grpLeaves 3 g) 0

theorem rowsGroup (C : TopCtx s F M seed) (low : 0xfcfb00+160 ≤ F) (g : Nat) (xs : List Res) (t : MachineState)
    (hg : 12 * g < htN 3) (J : Rows F M s (12*g) xs t) (hpc : t.pc = entSG.ht_tree + 0x50#64) :
    SimRun signImage t (groupM seed g) 936514 (fun u ys c =>
      u.pc = entSG.ht_tree + (if 12 * g + grpLeaves 3 g < htN 3 then 0x50#64 else 0x118#64) ∧
      Rows F M s (12 * g + grpLeaves 3 g) (xs ++ ys) u ∧ Cost c (210022+grpLeaves 3 g*74444) (12*924+13)) := by
  have hT := treeAt_SG
  unfold groupM
  have hgl : grpLeaves 3 g = min 12 (htN 3 - 12 * g) := rfl
  refine (VfCommonHelpers.SimRun.bind_flat (m₂ := 12 * 60541) (group_head hT (topStill C low J.mem) g _ t hg J.inv hpc) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro t1 co c1 ⟨p1, I0, ⟨cb, hcb, h23, hco⟩, hc1⟩ _
  have I1 := rowsHead low hg J I0
  have loop := seqM_run (image := signImage) (f := fun j => Sparse.leafM (12 * g + j) co) (n := grpLeaves 3 g) (m := 60541) (K := 74444) (B := 924)
    (I := fun j ys u => u.pc = entSG.ht_tree + (if j < grpLeaves 3 g then 0x84#64 else if 12 * g + j < htN 3 then 0x50#64 else 0x118#64) ∧
      Rows F M s (12 * g + j) (xs ++ ys) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ?_
    (grpLeaves 3 g) 0 [] t1 (by omega) ⟨by rw [p1, if_pos (by omega)], by rwa [List.append_nil], h23, hco⟩
  · have hb1 : grpLeaves 3 g * 60541 ≤ 12 * 60541 := Nat.mul_le_mul_right _ (by omega)
    refine loop.conseq hb1 ?_
    rintro u ys c ⟨⟨q1, q2, _, _⟩, hc⟩ _
    rw [if_neg (by omega)] at q1
    have hb3 : grpLeaves 3 g * (924) ≤ 12 * (924) := Nat.mul_le_mul_right _ (by omega)
    exact ⟨q1, by simpa using q2, cost_mono (cost_add hc1 hc) (by omega) (by omega)⟩
  · rintro j ys u hj ⟨q1, q2, q3, q4⟩
    rw [if_pos hj] at q1
    refine (SimRun.then_steps_var (M := 3) (rowStep C low co cb hcb (12 * g + j) (xs ++ ys) u (by omega) q2 q1 q3 q4) ?_).conseq le_rfl (fun _ _ _ h _ => h)
    rintro v a c ⟨e1, e2, e3, e4, e5⟩ _
    rw [List.append_assoc] at e2
    by_cases hj' : j + 1 < grpLeaves 3 g
    · rw [if_pos (by omega)] at e1
      obtain ⟨w, b1, b2, b3, _, b4⟩ := trA_spec hT v e1 e2.inv.regs (by have := htN_bd C.hl; omega)
      rw [if_neg (by omega)] at b2
      refine ⟨3, 6, w, le_rfl, b1, ⟨by rw [b2, if_pos hj'], ?_, (b3 _ (by decide)).trans e3, coef_keep (rs := []) (fun a _ => b4 a) e4 (cbuf hcb) (by simp)⟩,
        cost_mono (cost_add e5 (cost_steps _ _)) (by omega) (by omega)⟩
      have nk : ∀ {a : Word} {nd : Node}, NodeAt v a nd → NodeAt w a nd := fun h => ⟨(b4 _).trans h.1, (b4 _).trans h.2.1, (b4 _).trans h.2.2⟩
      have E := e2.inv
      refine ⟨⟨E.regs.keep b3 (by decide), E.keep.trans b3 (fun _ h => h) (by decide), fun _ _ => rfl,
        fun p hp => (b4 _).trans (E.saved p hp), (b4 _).trans E.tab, E.len, fun j hj => ⟨⟨(E.nodes j hj).1.1,fun k hk => nk ((E.nodes j hj).1.2 k hk)⟩,(E.nodes j hj).2⟩⟩,
        fun b hb => (b4 b).trans (e2.mem b hb),?_⟩
      exact fun q hq => slotsKeep (by omega : q < htN 3) (e2.slots q hq) (fun a _ _ => b4 a)
    · exact ⟨0, 0, v, by decide, Steps.refl _, ⟨by rw [e1, if_neg hj']; rfl, e2, e3, e4⟩, cost_mono (cost_add e5 (cost_steps _ _)) (by omega) (by omega)⟩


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

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
open SparseAt (addr)
open FtsOwn (Nd)


variable {s : MachineState} {F M : Nat} {seed : BitVec 128}


/-- Charge the fixed call for each group and the leaf work for the remaining rows.
The last group only has four rows, so charging twelve there would exceed the budget. -/
theorem groupsRun (C : TopCtx s F M seed) (low : 0xfcfb00+160 ≤ F) :
    ∀ n g (xs : List Res) (t : MachineState), g+n = 35 →
      Rows F M s (min (12*g) 412) xs t →
      t.pc = entSG.ht_tree + (if 12*g < 412 then 0x50#64 else 0x118#64) →
      SimRun signImage t (seqM (groupM seed) n g) (n*936514) (fun u gs c =>
        u.pc = entSG.ht_tree + 0x118#64 ∧ Rows F M s 412 (xs ++ gs.flatten) u ∧
        Cost c (n*210022 + (412-12*g)*74444) (n*(12*924+13))) := by
  intro n
  induction n with
  | zero =>
    intro g xs t hn J hp
    obtain rfl : g = 35 := by omega
    refine (SimRun.of_steps_val [] (Steps.refl t)).conseq (by decide) ?_
    rintro u a c ⟨rfl,rfl,rfl⟩ _
    exact ⟨hp,by rw [List.flatten_nil,List.append_nil]; exact J, by simp [Cost]⟩
  | succ n ih =>
    intro g xs t hn J hp
    have hg : 12*g < 412 := by omega
    rw [Nat.min_eq_left hg.le] at J
    rw [if_pos hg] at hp
    rw [seqM]
    refine (VfCommonHelpers.SimRun.bind_flat (m₂ := n*936514) (rowsGroup C low g xs t hg J hp)
      (fun u ys c ⟨hpc,I,hc⟩ _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
    have hgl : grpLeaves 3 g = min 12 (412-12*g) := rfl
    have he : 12*g + grpLeaves 3 g = min (12*(g+1)) 412 := by omega
    rw [he] at I
    have ep : u.pc = entSG.ht_tree + (if 12*(g+1) < 412 then 0x50#64 else 0x118#64) := by
      rw [hpc]; change _ + (if 12*g + grpLeaves 3 g < 412 then _ else _) = _
      split_ifs <;> first | rfl | omega
    have next := (ih (g+1) (xs ++ ys) u (by omega) I ep).map (fun zs => ys :: zs)
    rw [map_eq_bind_pure_comp] at next
    refine next.conseq le_rfl ?_
    rintro v gs c' ⟨zs,⟨p,L,hc'⟩,rfl⟩ _
    exact ⟨p,by simpa using L, cost_mono (cost_add hc hc') (by omega) (by omega)⟩

theorem sparseLeaves (C : TopCtx s F M seed) (low : 0xfcfb00+160 ≤ F) (t : MachineState)
    (J : Rows F M s 0 [] t) (hpc : t.pc = entSG.ht_tree + 0x50#64) :
    SimRun signImage t (Sparse.leavesM seed) (nGrps 3 * 936514) (fun u xs c =>
      u.pc = entSG.ht_tree + 0x118#64 ∧ Rows F M s (htN 3) xs u ∧
      Cost c (nGrps 3 * 1098550) (nGrps 3 * (12*(htL 3 * (htW 3 - 1) + 1) + 13))) := by
  have loop := (groupsRun C low 35 0 [] t rfl J hpc).map List.flatten
  rw [map_eq_bind_pure_comp] at loop
  refine loop.conseq le_rfl ?_
  rintro u xs c ⟨gs,⟨hp,I,hc⟩,rfl⟩ _
  exact ⟨hp,by rwa [List.nil_append] at I,cost_mono hc (by decide) (by decide)⟩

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

set_option maxRecDepth 8000

set_option maxHeartbeats 1500000

namespace TreeT

theorem rowsCache {s : MachineState} {F M : Nat} {xs : List Res} {t : MachineState}
    (J : Rows F M s (htN 3) xs t) (p : VT × VT) :
    SparseCacheAt t ⟨p,xs.map Prod.snd⟩ := by
  have E : ∀ i, (xs.map Prod.snd).getD i [] = (xs.getD i ([],[])).2 := by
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

theorem sparseSteps (l : Nat) (hl : l = 3) :
    20 + (nGrps l * 936514 + (4 + (msCyc l + (htShape l).hard + 13))) ≤ trCyc l + msCyc l + trBl l := by
  unfold trCyc trBl; rw [if_pos hl]
  omega

theorem sparseTreeRun {s : MachineState} {F M : Nat} {tab : Word} {seed : BitVec 128}
    (C : TopCtx s F M seed) (low : 0xfcfb00+160 ≤ F)
    (hpc : s.pc = entSG.ht_tree) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112)) (htab : MsTabAt s tab 3) (ht8 : tab.toNat % 8 = 0) (htlo : F + 112 ≤ tab.toNat)
    (hthi : tab.toNat + 640 ≤ MEMORY_BYTES) (ha0 : s.getReg .x10 = BitVec.ofNat 64 3) (ha1 : s.getReg .x11 = BitVec.ofNat 64 0)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 0x50000) (ha3 : s.getReg .x13 = (-1 : Word)) (ha4 : s.getReg .x14 = (-1 : Word)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) (ha6 : s.getReg .x16 = tab) :
    SimRun signImage s (Sparse.treeM searchP seed) (trCyc 3 + msCyc 3 + trBl 3) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), (0x50000 + 64, 0x58000), (0x70000,0x87400),
        (MS_STATE, MS_TAB_END), (0xde0000,0xfcfb00), (F - 160, F + 112)] ∧
      Cost c (trCyc 3 + msCyc 3) (trBl 3) ∧
      match r.1.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t (BitVec.ofNat 64 0x50000) (htShape 3) p ∧ SparseCacheAt t ⟨p,r.2⟩) := by
  have hF := C.Flo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hT := treeAt_SG
  have htr : 0 < 2 ^ 64 := by decide
  have tip : tip0 3 = 412 := rfl
  obtain ⟨t1, a1, p1, r1, m1, R1, S1, z1⟩ := trP_spec hT s hpc hsp C.F8 (by omega) C.Fhi ha0 ha1 ha2 ha3 ha4 ha5
  have I1 : Rows F M s 0 [] t1 := by
    refine ⟨⟨R1,r1,fun _ _ => rfl,S1,z1,rfl,fun _ h => absurd h (by omega)⟩,
      fun b hb => m1 b ?_,fun _ h => absurd h (by omega)⟩
    simp [topW,treeW] at hb ⊢
    omega
  unfold Sparse.treeM
  refine steps_run (m := nGrps 3 * 936514 + (4 + (msCyc 3 + (htShape 3).hard + 13))) a1 ?_ (sparseSteps 3 rfl)
  refine VfCommonHelpers.SimRun.bind_flat (sparseLeaves C low t1 I1 p1) ?_
  rintro t2 xs c2 ⟨p2,J,hc2⟩ _
  have I2 := J.inv
  obtain ⟨t3, a3, p3, r3, m3, x10, x11, x12⟩ := trT_spec hT t2 p2 I2.regs C.F8 C.Fhi
  obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step hT.ht_tree_c3 t3 p3
  have M4 : ∀ b, t4.getMem b = t2.getMem b := fun b => (m4 b).trans (m3 b)
  have R4 : RegsPreserved callerClob t2 t4 := r3.trans r4 (by decide) (by decide)
  have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
  have sp4 : t4.getReg .x2 = BitVec.ofNat 64 F := (R4 _ (by decide)).trans I2.regs.r2
  have sp4n : (t4.getReg .x2).toNat = F := by rw [sp4, BitVec.toNat_ofNat]; omega
  have hlen := I2.len
  have ends : EndsAt t4 3 (xs.map Prod.fst) := by
    have HN : ∀ i < htN 3, staged t2 i ((xs.map Prod.fst).getD i []) ∧ ∀ x ∈ (xs.map Prod.fst).getD i [], InChain x := by
      intro i hi
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; exact hi), List.getElem_map]
      have h := I2.nodes i hi
      rw [List.getD_eq_getElem _ _ (by omega)] at h
      exact h
    refine ⟨by rw [List.length_map, hlen], fun i hi => (HN i hi).1.1, fun i hi => (HN i hi).2, fun i hi j hj => ?_⟩
    obtain ⟨a,b,c⟩ := (HN i hi).1.2 j hj
    exact ⟨(M4 _).trans a,(M4 _).trans b,(M4 _).trans c⟩
  have hHn : (BitVec.ofNat 64 0x50000).toNat = 0x50000 := rfl
  have htab4 : MsTabAt t4 tab 3 := fun i hi => by
    change i < 80 at hi
    have hn : (tab + BitVec.ofNat 64 (8 * i)).toNat = tab.toNat + 8 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [M4,J.mem _ (by simp [topW,treeW,hn]; omega)]
    exact htab i hi
  have run := Sr.TopE.ms_spec_sign t4 0 (xs.map Prod.fst) tab (BitVec.ofNat 64 0x50000) p4 htr htab4 ht8 (by rw [sp4n];omega) hthi
    (.inl rfl) ends
    ⟨by rw [sp4n]; exact hF8, by rw [sp4n]; simp only [MS_TAB_END]; omega, by rw [sp4n]; omega⟩
    ((k4 _ (by decide)).trans (x10.trans (I2.tab.trans ha6))) ((k4 _ (by decide)).trans x11) ((k4 _ (by decide)).trans x12)
  refine steps_run (m := msCyc 3 + (htShape 3).hard + 13) (a3.trans a4) ?_ (by omega)
  have run' := run.map (fun t => ((⟨t⟩ : TreeOut),xs.map Prod.snd))
  rw [map_eq_bind_pure_comp] at run'
  refine (SimRun.then_steps_var (M := 13) run' ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t5 r c5 ⟨top, ⟨⟨p5, r5, m5⟩, hc5, q5⟩, rfl⟩ _
  rw [hHn, stk, sp4n] at m5
  obtain ⟨t6, a6, p6, r6, m6, z2, zs⟩ := trX_spec hT t5 (by rw [p5, ra4, BitVec.add_assoc]; rfl) ((r5 _ (by decide)).trans sp4) C.F8 C.Fhi
  -- memory since the end of the leaf loop
  have M6 : MemEqOutside [(0x1000, 0x1060), (0x50000 + 64, 0x50000 + 64 * tip0 3), (MS_STATE, MS_TAB_END), (F - 144, F)] t2 t6 := fun b hb => by rw [m6, m5 b hb, M4]
  simp only [MS_STATE, MS_TAB_END] at M6 ⊢
  have sv : ∀ p ∈ treeSave, t6.getReg p.1 = s.getReg p.1 := fun p hp => by
    have h104 : p.2 ≤ 80 := by revert p; decide
    rw [zs p hp, ← m6, M6 _ (by rngs; natw; omega)]
    exact I2.saved p hp
  refine ⟨13, 13, t6, le_rfl, a6, ⟨?_, fun r hr => ?_, fun b hb => ?_⟩, ?_, ?_⟩
  · rw [p6, sv (.x1, 0) (by decide)]
  · by_cases h2 : r = .x2
    · rw [h2, z2, hsp]
    by_cases hs : r ∈ treeSave.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      exact sv p hp
    · have h1 : ∀ r ∈ treeAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ treeSave.map Prod.fst := by decide
      have hA : r ∉ treeAll := fun h => (h1 r h).elim hr (fun h => h.elim h2 hs)
      rw [r6 r (by simp only [List.mem_cons, not_or]; exact ⟨h2, hs⟩), r5 r hr, R4 r hr, I2.keep r hA]; rfl
  · simp at hb
    rw [M6 b (by simp [tip]; omega), J.mem b (by simp [topW,treeW]; omega)]
  · refine cost_mono (cost_add (cost_steps _ _) (cost_add hc2 (cost_add (cost_steps _ _) (cost_add hc5 (cost_steps _ _))))) (by decide) (by unfold trBl; rw [if_pos rfl]; omega)
  · have x6 : t6.getReg .x10 = t5.getReg .x10 := r6 _ (by decide)
    cases top with
    | none => exact x6.trans q5
    | some p =>
      refine ⟨x6.trans q5.1,q5.2.congr m6,(rowsCache J p).frame ?_⟩
      intro b hb
      exact M6 b (by simp [tip]; omega)

end TreeT

/-- Top tree construction, including all the checkpoint rows for later openings. -/
theorem sparseTree_spec : SparseTreeSpec := by
  intro s seed m tab hpc hm hm8 hmlo hmhi htab ht8 htlo hthi hseed hsp ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have hl : 3 < 4 := by decide
  have hs : (s.getReg .x2).toNat = RO_R0 := by rw [hsp]; rfl
  have hs8 : (s.getReg .x2).toNat % 8 = 0 := by rw [hs]; decide
  have hslo : 0xfcfb00 + 272 ≤ (s.getReg .x2).toNat := by rw [hs]; decide
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 112 := ⟨(s.getReg .x2).toNat - 112, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : BitVec.ofNat 64 m.toNat = m := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hng : ∀ i < 1000, BitVec.ofNat 64 i ≠ (-1 : Word) := fun i hi e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, show ((-1 : Word)).toNat = 18446744073709551615 from rfl] at this
    omega
  have C : TreeT.TopCtx s F m.toNat seed := by
    refine ⟨hl,by omega,by omega,by omega,hm8,by omega,hmhi,Or.inl rfl,?_,hseed,hng,fun g hg => ?_,hng⟩
    · rw [← hMe] at hm
      exact ⟨(congrArg s.getMem (BitVec.add_zero _).symm).trans (hm.get hl (i := 0) (by decide)), hm.get hl (i := 1) (by decide), hm.get hl (i := 3) (by decide),
        hm.get hl (i := 4) (by decide), hm.get hl (i := 13) (by decide), hm.get hl (i := 14) (by decide)⟩
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat,show (rv64_divu (-1) 12#64).toNat = 1537228672809129301 from rfl] at this
      omega
  have run := TreeT.sparseTreeRun C (by omega) hpc hx2 htab ht8 (by omega) hthi ha0 ha1 ha2 ha3 ha4 (ha5.trans hMe.symm) ha6
  refine run.conseq le_rfl ?_
  rintro t r c ⟨h1,h2⟩ _
  refine ⟨?_,h2⟩
  rw [stk,hF,show F + 112 - 272 = F - 160 by omega]
  exact h1

end ShrincsGolfCandidate.S2769.Machine

end E1SparseTree

/-! ### Recording failed prefixes while retaining successful sparse selections -/

namespace ShrincsGolfCandidate.S2769.Machine.Retry.Failure
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open HtS FtsOwn
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev W := BitVec.ofNat 64
abbrev pc (j : Nat) := W (0x4e38+4*j)
def failJump := [0x22d0106f#32]
def failCode : List (BitVec 32) := [
  0x007402b7#32, 0x4002b503#32, 0x00001337#32, 0x0e033583#32, 0x00200393#32, 0x02757e63#32,
  0x00050863#32, 0x0095d593#32, 0x10028613#32, 0x00c0006f#32, 0x20028613#32, 0x00828293#32,
  0x0182b303#32, 0x00331393#32, 0x00760633#32, 0x00b63023#32, 0x00130313#32, 0x0062bc23#32,
  0x00000513#32, 0xf6cfe06f#32, 0x00750863#32, 0x01c5d593#32, 0x00060637#32, 0x00c0006f#32,
  0x0135d593#32, 0x00061637#32, 0x0065d293#32, 0x00329293#32, 0x00c282b3#32, 0x0002b303#32,
  0x00100393#32, 0x00b393b3#32, 0x00736333#32, 0x0062b023#32, 0xfc1ff06f#32]

structure ImageAt : Prop where
  jump : CodeAt signImage (hsP 122) failJump
  code : CodeAt signImage (pc 0) failCode

theorem installed : ImageAt := ⟨CodeAt.sub codeAt_SG_ht_sign 122 1 (by decide),codeAt_SG_fail⟩

abbrev part (i n : Nat) := (failCode.drop i).take n
shrincs_block jump := symRun {} failJump (hsP 122) 60
shrincs_block start := symRun {} (part 0 6) (pc 0) 60
shrincs_block low := symRun {} (part 6 1) (pc 6) 60
shrincs_block l1 := symRun {} (part 7 3) (pc 7) 60
shrincs_block l0 := symRun {} (part 10 2) (pc 10) 60
shrincs_block push := symRun {} (part 12 6) (pc 12) 60
shrincs_block back := symRun {} (part 18 2) (pc 18) 60
shrincs_block high := symRun {} (part 20 1) (pc 20) 60
shrincs_block l3 := symRun {} (part 21 3) (pc 21) 60
shrincs_block l2 := symRun {} (part 24 2) (pc 24) 60
shrincs_block setBit := symRun {} (part 26 9) (pc 26) 60

variable {s t : MachineState} {p : HTPos} {l n a i : Nat} {c : PrefixCache}

def key (p : HTPos) (l : Nat) :=
  if l = 0 then p.nat else if l = 1 then htTree 0 p.nat else if l = 2 then 512*p.lf3.val+p.lf2.val else p.lf3.val

theorem keys (p : HTPos) : p.nat / 2^28 = key p 3 ∧ p.nat / 2^19 = key p 2 ∧
    key p 3 < 512 ∧ key p 2 < 2^18 := by
  have a : p.lf0.val < 512 := p.lf0.isLt
  have b : p.lf1.val < 992 := p.lf1.isLt
  have c : p.lf2.val < 512 := p.lf2.isLt
  have d : p.lf3.val < 412 := p.lf3.isLt
  change p.nat / 2^28 = p.lf3.val ∧ p.nat / 2^19 = 512*p.lf3.val+p.lf2.val ∧ p.lf3.val < 512 ∧ 512*p.lf3.val+p.lf2.val < 2^18
  unfold HTPos.nat
  omega

abbrev count (l : Nat) := if l = 0 then 0x740020 else 0x740018
abbrev arr (l : Nat) := if l = 0 then 0x740200 else 0x740100
abbrev bits (l : Nat) := if l = 2 then 0x61000 else 0x60000

def Args (s : MachineState) (p : HTPos) (l : Nat) : Prop :=
  s.getReg .x11 = W (key p l) ∧
    if l < 2 then s.pc = pc 12 ∧ s.getReg .x5 = W (count l - 24) ∧ s.getReg .x12 = W (arr l)
    else s.pc = pc 26 ∧ s.getReg .x12 = W (bits l)

section
theorem initial {gd : GoodDigest} (hl : l < 4) (hp : s.pc = hsP 122) (hd : DigestInMem s gd)
    (level : cell s 0x740400 = W l) :
    ∃ u, Steps signImage s 7 7 u ∧ u.pc = (if l < 2 then pc 6 else pc 20) ∧
      u.getReg .x10 = W l ∧ u.getReg .x11 = W gd.pos.nat ∧ u.getReg .x5 = 0x740000#64 ∧
      u.getReg .x7 = 2#64 ∧ RegsPreserved callerClob s u ∧ ∀ b, u.getMem b = s.getMem b := by
  have j := symRun_sound jump installed.jump s hp trivial
  have jp : (jump.res.toState s).pc = pc 0 := rfl
  have z := symRun_sound start (CodeAt.sub installed.code 0 6 (by decide)) _ jp (by ev [start.res])
  have pu : (start.res.toState (jump.res.toState s)).pc = if l < 2 then pc 6 else pc 20 := by
    change s.getMem 0x740400#64 = _ at level
    interval_cases l <;> ev [start.res,jump.res,level] <;> rfl
  have u10 : (start.res.toState (jump.res.toState s)).getReg .x10 = W l := level
  have u11 : (start.res.toState (jump.res.toState s)).getReg .x11 = W gd.pos.nat := hd.pos
  have u5 : (start.res.toState (jump.res.toState s)).getReg .x5 = 0x740000#64 := rfl
  have u7 : (start.res.toState (jump.res.toState s)).getReg .x7 = 2#64 := rfl
  have R : RegsPreserved callerClob s (start.res.toState (jump.res.toState s)) := by
    intro r hr; cases r <;> first | rfl | exact absurd (by decide) hr
  have M : ∀ b, (start.res.toState (jump.res.toState s)).getMem b = s.getMem b := fun _ => rfl
  have Z : Steps signImage s 7 7 (start.res.toState (jump.res.toState s)) := j.trans z
  exact ⟨_,Z,pu,u10,u11,u5,u7,R,M⟩

set_option maxHeartbeats 600000 in
theorem choose {gd : GoodDigest} (hl : l < 4) (hp : s.pc = hsP 122) (hd : DigestInMem s gd)
    (level : cell s 0x740400 = W l) :
    ∃ t k, k ≤ 11 ∧ Steps signImage s k k t ∧ Args t gd.pos l ∧
    RegsPreserved callerClob s t ∧ ∀ y, t.getMem y = s.getMem y := by
  obtain ⟨u,Z,pu,u10,u11,u5,u7,R,M⟩ := initial hl hp hd level
  have pos := posNat_lt gd.pos
  have kt := keys gd.pos
  by_cases e : l < 2
  · rw [if_pos e] at pu
    have y := symRun_sound low (CodeAt.sub installed.code 6 1 (by decide)) _ pu trivial
    have py : (low.res.toState u).pc = if l = 0 then pc 10 else pc 7 := by
      interval_cases l <;> ev [low.res,u10] <;> rfl
    interval_cases l
    · have b := symRun_sound l0 (CodeAt.sub installed.code 10 2 (by decide)) _ (show _ = pc 10 from py) trivial
      exact ⟨_,10,by decide,(Z.trans y).trans b,⟨u11,by rw [if_pos e]; exact ⟨rfl,by ev [l0.res,low.res,u5]; rfl,by ev [l0.res,low.res,u5]; rfl⟩⟩,by
        intro r hr; rw [← R _ hr]; cases r <;> first | rfl | exact absurd (by decide) hr,M⟩
    · have b := symRun_sound l1 (CodeAt.sub installed.code 7 3 (by decide)) _ (show _ = pc 7 from py) trivial
      refine ⟨_,11,le_rfl,(Z.trans y).trans b,⟨?_,?_⟩,?_,M⟩
      · ev [l1.res,low.res,u11,W,show (9#64 : Word).toNat % 64 = 9 from rfl]
        rw [shr_nat _ (by omega)]
        simp only [key,if_pos,if_neg,if_false,show (1:Nat) ≠ 0 by decide, htTree, show htBitOffset 0 + htHeight 0 = 9 from rfl]
      · rw [if_pos e]; refine ⟨rfl,u5,?_⟩; ev [l1.res,low.res,u5]; rfl
      · intro r hr; rw [← R _ hr]; cases r <;> first | rfl | exact absurd (by decide) hr
  · rw [if_neg e] at pu
    have y := symRun_sound high (CodeAt.sub installed.code 20 1 (by decide)) _ pu trivial
    have py : (high.res.toState u).pc = if l = 2 then pc 24 else pc 21 := by
      interval_cases l <;> ev [high.res,u10,u7] <;> rfl
    interval_cases l
    · have b := symRun_sound l2 (CodeAt.sub installed.code 24 2 (by decide)) _ (show _ = pc 24 from py) trivial
      refine ⟨_,10,by decide,(Z.trans y).trans b,⟨?_,by rw [if_neg e]; exact ⟨rfl,rfl⟩⟩,?_,M⟩
      · ev [l2.res,high.res,u11,W,show (19#64 : Word).toNat % 64 = 19 from rfl]
        rw [shr_nat _ (by omega),kt.2.1]
      · intro r hr; rw [← R _ hr]; cases r <;> first | rfl | exact absurd (by decide) hr
    · have b := symRun_sound l3 (CodeAt.sub installed.code 21 3 (by decide)) _ (show _ = pc 21 from py) trivial
      refine ⟨_,11,le_rfl,(Z.trans y).trans b,⟨?_,by rw [if_neg e]; exact ⟨rfl,rfl⟩⟩,?_,M⟩
      · ev [l3.res,high.res,u11,W,show (28#64 : Word).toNat % 64 = 28 from rfl]
        rw [shr_nat _ (by omega),kt.1]
      · intro r hr; rw [← R _ hr]; cases r <;> first | rfl | exact absurd (by decide) hr
theorem leave (hp : s.pc = pc 18) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = hsP 243 ∧ t.getReg .x10 = 0#64 ∧
      RegsPreserved callerClob s t ∧ ∀ y, t.getMem y = s.getMem y :=
  ⟨_,symRun_sound back (CodeAt.sub installed.code 18 2 (by decide)) _ hp trivial,rfl,rfl,
    SymState.regsPreserved rfl _ _,fun _ => rfl⟩

theorem append {b v : Nat} (hp : s.pc = pc 12) (x5 : s.getReg .x5 = W b)
    (x11 : s.getReg .x11 = W v) (x12 : s.getReg .x12 = W a)
    (hb : b = 0x740000 ∨ b = 0x740008) (ha : a = 0x740100 ∨ a = 0x740200)
    (hn : i ≤ REJ_CAP) (num : cell s (b+24) = W i) :
    ∃ t, Steps signImage s 6 6 t ∧ t.pc = pc 18 ∧ RegsPreserved callerClob s t ∧
      cell t (b+24) = W (i+1) ∧ cell t (a+8*i) = W v ∧
      MemEqOutside [(b+24,b+32),(a+8*i,a+8*i+8)] s t := by
  unfold REJ_CAP at hn
  have ne : W (a+8*i) ≠ W (b+24) := ofNat_ne (by omega) (by omega) (by omega)
  unfold cell W at num
  have shift : BitVec.ofNat 64 i <<< 3 = W (8*i) := by rw [shl_nat,Nat.mul_comm]; rfl
  refine ⟨_,symRun_sound push (CodeAt.sub installed.code 12 6 (by decide)) _ hp ?_,rfl,
    SymState.regsPreserved rfl _ _,?_,?_,fun y hy => ?_⟩
  all_goals ev [push.res,x5,x11,x12,cell,W,num,sh3,shift,Nat.add_zero]
  · exact ⟨av8 (by omega) (by omega),av8 (by omega) (by omega)⟩
  · rw [if_pos trivial]
  · rw [if_neg ne,if_pos trivial]
  · rngat hy
    have e : y ≠ W (b+24) := by rintro rfl; rw [W,bv_ofNat_toNat_of_lt (by omega)] at hy; omega
    have f : y ≠ W (a+8*i) := by rintro rfl; rw [W,bv_ofNat_toNat_of_lt (by omega)] at hy; omega
    rw [if_neg e,if_neg f]

theorem ban {v : Nat} (hp : s.pc = pc 26) (x11 : s.getReg .x11 = W v)
    (x12 : s.getReg .x12 = W a) (ha : a = 0x60000 ∨ a = 0x61000) (hv : v < 2^18) :
    ∃ t, Steps signImage s 9 9 t ∧ t.pc = pc 18 ∧ RegsPreserved callerClob s t ∧
      cell t (a+8*(v/64)) = (cell s (a+8*(v/64)) ||| (1#64 <<< (v%64))) ∧
      MemEqOutside [(a+8*(v/64),a+8*(v/64)+8)] s t := by
  have h : (BitVec.ofNat 64 v >>> 6) <<< 3 = BitVec.ofNat 64 (8*(v/64)) := by
    rw [shr_nat _ (by omega),shl_nat,Nat.mul_comm]; rfl
  refine ⟨_,symRun_sound setBit (CodeAt.sub installed.code 26 9 (by decide)) _ hp ?_,rfl,
    SymState.regsPreserved rfl _ _,?_,Open3.memOne (by omega) fun y hy => ?_⟩
  all_goals ev [setBit.res,x11,x12,W,cell,sh3,show (6#64 : Word).toNat % 64 = 6 from rfl,
    h, bv_ofNat_toNat_of_lt (n := v) (by omega),Nat.add_zero,show 8*(v/64)+a = a+8*(v/64) by omega]
  · exact av8 (by omega) (by omega)
  · rw [if_pos trivial]
  · rw [if_neg (hy _ le_rfl (by omega))]
end
abbrev changes : List (Nat × Nat) := [(0x60000,0x69000),(0x740018,0x740028),(0x740100,0x740300)]

theorem keep (h : PrefixAt s n c) (mem : MemEqOutside changes s t) :
    ∀ l < 3, (wins l c.wins).length ≤ n ∧
      cell t (0x740000 + 8*l) = W (wins l c.wins).length ∧ WinList t l (wins l c.wins) := by
  intro l hl
  obtain ⟨sz,cnt,ws⟩ := h.win l hl
  exact ⟨sz, (mem_nat mem (by omega) (by unfold changes; rng; omega)).trans cnt,
    Commit.keepList hl mem (by unfold changes; rng; decide) _ (sz.trans h.count) ws⟩

theorem list_frame (same : ∀ j < i, cell t (a+8*j) = cell s (a+8*j)) :
    ∀ xs : List Nat, xs.length ≤ i → BadList s a xs → BadList t a xs
  | [],_,_ => trivial
  | x::xs,le,h => by
    rw [List.length_cons] at le
    exact ⟨h.1,(same _ (by omega)).trans h.2.1, list_frame same xs (by omega) h.2.2⟩

theorem testBit {v j : Nat} (x : Word) :
    (x ||| (1#64 <<< (v%64))).getLsbD (j%64) =
       (decide (j%64 = v%64) || x.getLsbD (j%64)) := by
  rw [BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_one,Bool.or_comm]
  congr 1
  simp only [decide_eq_true (show j%64 < 64 by omega), decide_true,Bool.true_and]
  by_cases e : j%64 < v%64
  · simp [e, Nat.ne_of_lt e]
  · simp [e, Nat.sub_eq_zero_iff_le]; omega

theorem update_bit {v j : Nat} (ha : a ≤ 0x61000) (hj : j < 2^18)
    (val : cell t (a+8*(v/64)) = (cell s (a+8*(v/64)) ||| (1#64 <<< (v%64))))
    (mem : MemEqOutside [(a+8*(v/64),a+8*(v/64)+8)] s t) :
    bit t a j = (decide (j = v) || bit s a j) := by
  unfold bit
  by_cases b : j / 64 = v / 64
  · rw [b,val,testBit]; congr 1; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  have e : cell t (a+8*(j/64)) = cell s (a+8*(j/64)) := mem_nat mem (by omega) (by rng; omega)
  simp [e,show j ≠ v by omega]

theorem pair_key (p : HTPos) {j : Nat} :
    (decide (j = key p 2)) = ((j/512,j%512) == (p.lf3.val,p.lf2.val)) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq, Prod.mk.injEq]
  have : p.lf2.val < 512 := p.lf2.isLt
  change j = 512*p.lf3.val+p.lf2.val ↔ _
  omega

theorem addBad {level : Nat} (h : Commit.Stage s n level c)
    (hl : l < 2) (sz : i = if l = 0 then c.bad0.length else c.bad1.length)
    (cnt : cell t (count l) = W (i+1)) (v : cell t (arr l + 8*i) = W (key p l))
    (m : MemEqOutside [(count l,count l+8),(arr l+8*i,arr l+8*i+8)] s t) :
    MemEqOutside changes s t ∧ PrefixAt t (n+1) (c.mark p l) := by
  have one := h.one
  have zero := h.zero
  have lim := h.bound
  unfold REJ_CAP at lim
  have bs := h.saved
  have g : MemEqOutside changes s t := by
    intro y hy
    unfold changes at hy
    rngat hy
    apply m
    unfold arr count
    split_ifs at * <;> rng <;> omega
  have b3 : ∀ j < 512, bit t 0x60000 j = c.bad3.contains j := by
    intro j hj
    rw [← bs.b3 j hj,bit,bit,show cell t (0x60000+8*(j/64)) = cell s (0x60000+8*(j/64)) from
      mem_nat m (by omega) (by unfold count arr; split_ifs <;> rng <;> omega)]
  have b2 : ∀ j < 2^18, bit t 0x61000 j = c.bad2.contains (j/512,j%512) := by
    intro j hj
    rw [← bs.b2 j hj,bit,bit,show cell t (0x61000+8*(j/64)) = cell s (0x61000+8*(j/64)) from
      mem_nat m (by omega) (by unfold count arr; split_ifs <;> rng <;> omega)]
  have hp := posNat_lt p
  interval_cases l
  · rw [if_pos rfl] at sz
    subst i
    simp only [PrefixCache.mark]
    rw [show key p 0 = p.nat by simp [key]] at v
    change MemEqOutside [(0x740020,0x740028),(0x740200+8*c.bad0.length,0x740200+8*c.bad0.length+8)] s t at m
    refine ⟨g,bs.count,b3,b2,⟨bs.b1.1,?_,?_⟩,⟨Nat.succ_le_succ zero,cnt,
      ⟨by omega,v,?_⟩⟩,keep (c := c) bs g⟩
    · exact (mem_nat m (by decide) (by rng; omega)).trans bs.b1.2.1
    · exact list_frame (a := 0x740100) (i := c.bad1.length) (fun j hj => mem_nat m (by omega) (by rng; omega)) _ le_rfl bs.b1.2.2
    · exact list_frame (a := 0x740200) (i := c.bad0.length) (fun j hj => mem_nat m (by omega) (by rng; omega)) _ le_rfl bs.b0.2.2
  · rw [if_neg (by decide)] at sz
    subst i
    simp only [PrefixCache.mark]
    rw [show key p 1 = htTree 0 p.nat by simp [key]] at v
    change MemEqOutside [(0x740018,0x740020),(0x740100+8*c.bad1.length,0x740100+8*c.bad1.length+8)] s t at m
    refine ⟨g,bs.count,b3,b2,⟨Nat.succ_le_succ one,cnt,
      ⟨TR.tree_lt p 0,v,?_⟩⟩,⟨bs.b0.1,?_,?_⟩,keep (c := c) bs g⟩
    · exact list_frame (a := 0x740100) (i := c.bad1.length) (fun j hj => mem_nat m (by omega) (by rng; omega)) _ le_rfl bs.b1.2.2
    · exact (mem_nat m (by decide) (by rng; omega)).trans bs.b0.2.1
    · exact list_frame (a := 0x740200) (i := c.bad0.length) (fun j hj => mem_nat m (by omega) (by rng; omega)) _ le_rfl bs.b0.2.2

abbrev loc (p : HTPos) (l : Nat) := bits l + 8*(key p l/64)

theorem addBit (h : PrefixAt s n c) (hl : 2 ≤ l) (hl' : l < 4)
    (v : cell t (loc p l) = (cell s (loc p l) ||| (1#64 <<< (key p l % 64))))
    (m : MemEqOutside [(loc p l, loc p l + 8)] s t) :
    MemEqOutside changes s t ∧ PrefixAt t n (c.mark p l) := by
  obtain ⟨_,_,a,b⟩ := keys p
  have g : MemEqOutside changes s t := by
    intro y hy
    unfold changes at hy
    rngat hy
    apply m
    interval_cases l
    · change ∀ r ∈ [(0x61000+8*(key p 2/64),0x61000+8*(key p 2/64)+8)], _; rng; omega
    · change ∀ r ∈ [(0x60000+8*(key p 3/64),0x60000+8*(key p 3/64)+8)], _; rng; omega
  have same : ∀ j, 0x740018 ≤ j → j < 0x740300 → cell t j = cell s j :=
    fun j hj hj' => mem_nat m (by omega) (by interval_cases l <;> unfold loc bits <;> norm_num <;> omega)
  have w1 := Commit.bad_keep (.inl rfl) same _ (h.b1.1.trans h.count) h.b1.2.2
  have w0 := Commit.bad_keep (.inr rfl) same _ (h.b0.1.trans h.count) h.b0.2.2
  interval_cases l
  all_goals
    refine ⟨g,h.count,fun j hj => ?_,fun j hj => ?_,
      ⟨h.b1.1,(same _ (by decide) (by decide)).trans h.b1.2.1,w1⟩,
      ⟨h.b0.1,(same _ (by decide) (by decide)).trans h.b0.2.1,w0⟩,keep (c := c) h g⟩
  · rw [bit,show cell t (0x60000+8*(j/64)) = cell s (0x60000+8*(j/64)) from
      mem_nat m (by omega) (by unfold loc bits; norm_num; omega)]
    exact h.b3 _ hj
  · rw [update_bit (a := 0x61000) (v := key p 2) (by decide) hj v m,h.b2 _ hj,pair_key]
    have be : ((j/512,j%512) == (p.lf3.val,p.lf2.val)) = decide ((j/512,j%512) = (p.lf3.val,p.lf2.val)) := by apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq,decide_eq_true_eq]
    rw [be]; simp [PrefixCache.mark,List.contains_cons]
  · rw [update_bit (a := 0x60000) (j := j) (v := key p 3) (by decide) (by omega) v m,h.b3 _ hj]
    simp [PrefixCache.mark,List.contains_cons,key]
  · rw [bit,show cell t (0x61000+8*(j/64)) = cell s (0x61000+8*(j/64)) from
      mem_nat m (by omega) (by unfold loc bits; norm_num; omega)]
    exact h.b2 _ hj

section

theorem update {level : Nat} (h : Commit.Stage s n level c) (hl : l < 4)
    (args : Args s p l) :
    ∃ t k, k ≤ 9 ∧ Steps signImage s k k t ∧ t.pc = pc 18 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside changes s t ∧ PrefixAt t (n+1) (c.mark p l) := by
  obtain ⟨x11,cond⟩ := args
  by_cases e : l < 2
  · rw [if_pos e] at cond
    obtain ⟨hp,x5,x12⟩ := cond
    let i := if l = 0 then c.bad0.length else c.bad1.length
    have le : i ≤ n := by unfold i; split; exact h.zero; exact h.one
    have eq : count l - 24 + 24 = count l := Nat.sub_add_cancel (by unfold count; split <;> decide)
    have num : cell s (count l-24+24) = W i := by
      rw [eq]
      unfold i count; split; exact h.saved.b0.2.1; exact h.saved.b1.2.1
    obtain ⟨t,z,pt,r,cnt,v,m⟩ := append hp x5 x11 x12
      (by unfold count; split <;> decide) (by unfold arr; split <;> decide) (le.trans h.bound) num
    rw [eq] at cnt m
    rw [show count l - 24 + 32 = count l + 8 by omega] at m
    exact ⟨t,6,by decide,z,pt,r,addBad h e rfl cnt v m⟩
  rw [if_neg e] at cond
  have kv : key p l < 2^18 := by
    obtain ⟨_,_,a,b⟩ := keys p
    interval_cases l <;> omega
  obtain ⟨t,z,pt,r,v,m⟩ := ban cond.1 x11 cond.2 (by unfold bits; split <;> decide) kv
  exact ⟨t,9,le_rfl,z,pt,r,addBit h.saved (by omega) hl v m⟩

/-- Publish precisely the failed prefix. All previous wins survive,
including those committed earlier during this descent. -/
theorem mark_run {level : Nat} {gd : GoodDigest} (h : Commit.Stage s n level c)
    (hl : l < 4) (hp : s.pc = hsP 122) (hd : DigestInMem s gd)
    (tag : cell s 0x740400 = W l) :
    ∃ t k, k ≤ 22 ∧ Steps signImage s k k t ∧ t.pc = hsP 243 ∧ t.getReg .x10 = 0#64 ∧
      RegsPreserved callerClob s t ∧ MemEqOutside changes s t ∧
      PrefixAt t (n+1) (c.mark gd.pos l) := by
  obtain ⟨u,i,hi,z,ready,r,m⟩ := choose hl hp hd tag
  have hu := h.frame (rs := []) (t := u) (fun a _ => m a) (by simp)
  obtain ⟨v,j,hj,y,pv,r',m',saved⟩ := update hu hl ready
  obtain ⟨t,x,pt,x10,r'',m''⟩ := leave pv
  have rr := r.trans r' (c := callerClob) (fun _ x => x) (fun _ x => x)
  exact ⟨t,_,by omega,(z.trans y).trans x,pt,x10,rr.trans r'' (fun _ x => x) (fun _ x => x),
    fun a ha => (m'' a).trans ((m' a ha).trans (m a)),
    Commit.frame (rs := []) saved (fun a _ => m'' a) (by simp)⟩
end
end ShrincsGolfCandidate.S2769.Machine.Retry.Failure

/-! ### Checking previously failed lower prefixes before the descent -/

namespace ShrincsGolfCandidate.S2769.Machine.Retry.Screen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open HtS FtsOwn
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev W := BitVec.ofNat 64
def checkCode : List (BitVec 32) := [
  0x007402b7#32, 0x00001337#32, 0x0e033683#32, 0x0182b503#32, 0x10028593#32, 0x00800613#32,
  0x0096d693#32, 0xee5ff0ef#32, 0x02051063#32, 0x0e033683#32, 0x0202b503#32, 0x20028593#32,
  0xed1ff0ef#32, 0x00051663#32, 0x00300a13#32, 0xb94fe06f#32, 0x00000513#32, 0xee8fe06f#32]
abbrev pc (j : Nat) := W (0x4ec4+4*j)
abbrev ImageAt := CodeAt signImage (pc 0) checkCode
theorem installed : ImageAt := codeAt_SG_screen
abbrev part (i n : Nat) := (checkCode.drop i).take n
shrincs_block first := symRun {} (part 0 8) (pc 0) 60
shrincs_block check1 := symRun {} (part 8 1) (pc 8) 60
shrincs_block second := symRun {} (part 9 4) (pc 9) 60
shrincs_block check0 := symRun {} (part 13 1) (pc 13) 60
shrincs_block enter := symRun {} (part 14 2) (pc 14) 60
shrincs_block skip := symRun {} (part 16 2) (pc 16) 60

variable {s t : MachineState} {p : HTPos} {n : Nat} {c : PrefixCache}
abbrev cl := Reg.x20 :: callerClob

structure Next (s : MachineState) : Prop where
  a5 : s.getReg .x5 = 0x740000#64
  a6 : s.getReg .x6 = 0x1000#64
  a12 : s.getReg .x12 = 8#64

section

theorem bad1 (hp : s.pc = pc 0) (pos : cell s 0x10e0 = W p.nat) :
    ∃ t, Steps signImage s 8 8 t ∧ t.getReg .x1 = pc 8 ∧
      Probe.Input t 0x740100 8 (cell t 0x740018).toNat (W (htTree 0 p.nat)) ∧ Next t ∧
      RegsPreserved cl s t ∧ ∀ y, t.getMem y = s.getMem y := by
  refine ⟨_,symRun_sound first (CodeAt.sub installed 0 8 (by decide)) _ hp (by ev [first.res]),
    rfl,⟨rfl,?_,rfl,rfl,?_⟩,⟨rfl,rfl,rfl⟩,SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  · simp only [Probe.W,BitVec.ofNat_toNat]
    rfl
  · change s.getMem 0x10e0#64 = _ at pos
    ev [first.res,pos,W,Probe.W,show (9#64 : Word).toNat % 64 = 9 from rfl]
    rw [shr_nat _ (lt_trans (posNat_lt p) (by decide)),htTree,show htBitOffset 0+htHeight 0 = 9 from rfl]

theorem bad0 (hp : s.pc = pc 9) (ready : Next s) (pos : cell s 0x10e0 = W p.nat) :
    ∃ t, Steps signImage s 4 4 t ∧ t.getReg .x1 = pc 13 ∧
      Probe.Input t 0x740200 8 (cell t 0x740020).toNat (W p.nat) ∧
      RegsPreserved cl s t ∧ ∀ y, t.getMem y = s.getMem y := by
  refine ⟨_,symRun_sound second (CodeAt.sub installed 9 4 (by decide)) _ hp ?_,rfl,
    ⟨rfl,?_,?_,ready.a12,?_⟩,SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  all_goals ev [second.res,ready.a5,ready.a6,cell,W,Probe.W,BitVec.ofNat_toNat]
  all_goals first | rfl | exact pos | decide

theorem branch {j : Nat} (hj : j = 8 ∨ j = 13) (hp : s.pc = pc j) {v : Bool}
    (hit : s.getReg .x10 ≠ 0#64 ↔ v = true) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = (if v then pc 16 else pc (j+1)) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ y, t.getMem y = s.getMem y := by
  rcases hj with rfl | rfl
  · refine ⟨_,symRun_sound check1 (CodeAt.sub installed 8 1 (by decide)) _ hp trivial,?_,
      fun r => by cases r <;> rfl,fun _ => rfl⟩
    ev [check1.res,bne_iff_ne,hit]
  · refine ⟨_,symRun_sound check0 (CodeAt.sub installed 13 1 (by decide)) _ hp trivial,?_,
      fun r => by cases r <;> rfl,fun _ => rfl⟩
    ev [check0.res,bne_iff_ne,hit]

theorem finish {v : Bool} (hp : s.pc = if v then pc 16 else pc 14) :
    ∃ t, Steps signImage s 2 2 t ∧ RegsPreserved cl s t ∧ (∀ y, t.getMem y = s.getMem y) ∧
      if v then t.pc = hsP 243 ∧ t.getReg .x10 = 0#64 else t.pc = hsP 28 ∧ t.getReg .x20 = 3#64 := by
  cases v
  · exact ⟨_,symRun_sound enter (CodeAt.sub installed 14 2 (by decide)) _ hp trivial,
      SymState.regsPreserved rfl _ _,fun _ => rfl,⟨rfl,rfl⟩⟩
  · exact ⟨_,symRun_sound skip (CodeAt.sub installed 16 2 (by decide)) _ hp trivial,
      SymState.regsPreserved rfl _ _,fun _ => rfl,⟨rfl,rfl⟩⟩

theorem last (hp : s.pc = pc 9) (ready : Next s) (pos : cell s 0x10e0 = W p.nat)
    (hn : n ≤ REJ_CAP) (h : PrefixAt s n c) :
    ∃ t k j, k ≤ 160 ∧ j ≤ 235 ∧ Steps signImage s k j t ∧
      RegsPreserved cl s t ∧ (∀ y, t.getMem y = s.getMem y) ∧
      if c.bad0.contains p.nat then t.pc = hsP 243 ∧ t.getReg .x10 = 0#64
      else t.pc = hsP 28 ∧ t.getReg .x20 = 3#64 := by
  obtain ⟨u,z,x1,inp,r,m⟩ := bad0 hp ready pos
  have hc := Commit.frame (rs := []) (t := u) h (fun a _ => m a) (by simp)
  obtain ⟨v,k,j,hk,hj,y,pv,r',m',test⟩ := Probe.bad_run (lt_trans (posNat_lt p) (by decide)) (.inr rfl)
    (hc.b0.1.trans hn) hc.b0.2.1 hc.b0.2.2 inp
  rw [x1,show pc 13 &&& ~~~1#64 = pc 13 from rfl] at pv
  obtain ⟨w,b,pw,rb,mb⟩ := branch (.inr rfl) pv test
  obtain ⟨t,x,pt,mt,hout⟩ := finish (v := c.bad0.contains p.nat) pw
  have rr := r.trans r' (c := cl) (fun _ x => x) (by decide)
  have rw' : RegsPreserved cl s w := fun a ha => (rb a).trans (rr a ha)
  exact ⟨t,4+k+1+2,4+j+1+2,by omega,by omega,((z.trans y).trans b).trans x,
    rw'.trans pt (fun _ x => x) (fun _ x => x),
    fun a => (mt a).trans ((mb a).trans ((m' a).trans (m a))),hout⟩

/-- A previously failed lower prefix consumes this attempt without
adding a second record. A miss starts the descent at the fixed top. -/
theorem screen_run {gd : GoodDigest} (hp : s.pc = pc 0) (hd : DigestInMem s gd)
    (hn : n ≤ REJ_CAP) (h : PrefixAt s n c) :
    ∃ t k j, k ≤ 322 ∧ j ≤ 472 ∧ Steps signImage s k j t ∧
      RegsPreserved cl s t ∧ (∀ y, t.getMem y = s.getMem y) ∧
      Commit.Stage t n 3 c ∧
      if c.failed gd.pos then t.pc = hsP 243 ∧ t.getReg .x10 = 0#64
      else t.pc = hsP 28 ∧ t.getReg .x20 = 3#64 := by
  obtain ⟨u,z,x1,inp,ready,r,m⟩ := bad1 (p := gd.pos) hp hd.pos
  have hc := Commit.frame (rs := []) (t := u) h (fun a _ => m a) (by simp)
  obtain ⟨v,k,j,hk,hj,y,pv,r',m',test⟩ := Probe.bad_run (TR.tree_lt gd.pos 0) (.inl rfl)
    (hc.b1.1.trans hn) hc.b1.2.1 hc.b1.2.2 inp
  rw [x1,show pc 8 &&& ~~~1#64 = pc 8 from rfl] at pv
  obtain ⟨w,b,pw,rb,mb⟩ := branch (.inl rfl) pv test
  have rr := r.trans r' (c := cl) (fun _ x => x) (by decide)
  have rw' : RegsPreserved cl s w := fun a ha => (rb a).trans (rr a ha)
  have mw : ∀ a, w.getMem a = s.getMem a := fun a => (mb a).trans ((m' a).trans (m a))
  have sw : Steps signImage s (8+k+1) (8+j+1) w := (z.trans y).trans b
  have hw := Commit.frame (rs := []) (t := w) h (fun a _ => mw a) (by simp)
  unfold PrefixCache.failed
  cases e : c.bad1.contains (htTree 0 gd.pos.nat) <;> rw [e] at pw
  · have nw : Next w := ⟨(rb _).trans ((r' _ (by decide)).trans ready.a5),
      (rb _).trans ((r' _ (by decide)).trans ready.a6),(rb _).trans ((r' _ (by decide)).trans ready.a12)⟩
    obtain ⟨t,i,d,hi,hd',x,rt,mt,out⟩ := last (p := gd.pos) pw nw ((mw _).trans hd.pos) hn hw
    exact ⟨t,8+k+1+i,8+j+1+d,by omega,by omega,sw.trans x,
      rw'.trans rt (fun _ x => x) (fun _ x => x),fun a => (mt a).trans (mw a),
      (Commit.beginStage hn hw).frame (rs := []) (fun a _ => mt a) (by simp),by simpa using out⟩
  · obtain ⟨t,x,rt,mt,out⟩ := finish (v := true) pw
    exact ⟨t,8+k+1+2,8+j+1+2,by omega,by omega,sw.trans x,
      rw'.trans rt (fun _ x => x) (fun _ x => x),fun a => (mt a).trans (mw a),
      (Commit.beginStage hn hw).frame (rs := []) (fun a _ => mt a) (by simp),by simpa using out⟩
end
end ShrincsGolfCandidate.S2769.Machine.Retry.Screen

/-! ### The shared search continuation of the sparse signer -/

namespace ShrincsGolfCandidate.S2769.Machine.Retry.Descend
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open HtS FtsOwn
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev W := BitVec.ofNat 64
open ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Machine

def returnCode : List (BitVec 32) := [
  0x007402b7#32, 0x4002b303#32, 0xf20300e3#32]
abbrev ReturnImage := CodeAt signImage (hsP 207) returnCode
theorem installedReturn : ReturnImage := CodeAt.sub codeAt_SG_ht_sign 207 3 (by decide)
shrincs_block selectReturn := symRun {} returnCode (hsP 207) 60

variable {s t : MachineState} {seed : BitVec 128} {gd : GoodDigest} {t3 : Scheme.Top}
variable {F n l : Nat} {cache : PrefixCache} {up : Node}

theorem route (hl : l < 4) (hp : s.pc = hsP 207) (tag : cell s 0x740400 = W l) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = (if l = 0 then hsP 153 else hsP 210) ∧
      t.getReg .x5 = 0x740000#64 ∧ t.getReg .x6 = W l ∧
      RegsPreserved callerClob s t ∧ ∀ y, t.getMem y = s.getMem y := by
  refine ⟨_,symRun_sound selectReturn installedReturn s hp (by ev [selectReturn.res]),?_,rfl,tag,
    SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  change s.getMem 0x740400#64 = _ at tag
  interval_cases l <;> ev [selectReturn.res,tag] <;> rfl

/-- Neither a cache hit nor a fresh search can overwrite a committed record,
a failure marker or the tag used by the shared search continuation. -/
def Protected (r : Nat × Nat) : Prop :=
  Commit.Disjoint r ∧ Free r ∧ (r.2 ≤ 0x740300 ∨ 0x740408 ≤ r.1)

theorem fresh_safe (hl : l < 3) (hF : Fr F) (lo : 0xfcfb00+304 ≤ F) :
    ∀ r ∈ TR.freshR l F, Protected r := by
  obtain ⟨al,ah,_⟩ := TreeT.Live.bounds hl
  have hi := hF.hi
  have ro : RO_MS = 0xffe7f0 := rfl
  simp only [TR.freshR,TR.finishR,uMem,List.cons_append,List.nil_append,ADDR_UB,MS_STATE,RETRY_END]
  rng
  unfold Protected Commit.Disjoint Free
  simp only
  omega

theorem offer_safe (hF : Fr F) (lo : 0xfcfb00+304 ≤ F) (p : HTPos) :
    ∀ r ∈ Offer.offerR F p.uLog, Protected r := by
  have hi := hF.hi
  have ro : RO_MS = 0xffe7f0 := rfl
  obtain ⟨_,_,_,a,b,_⟩ := pos_nums p (l := 0) (by decide)
  unfold pEnd at b
  unfold Offer.offerR
  rng
  unfold Protected Commit.Disjoint Free slotA mnodeA ADDR_UB MS_STATE
  simp only
  omega

theorem preserved {rs : List (Nat × Nat)} (env : Env s seed t3 gd)
    (h : Commit.Stage s n l cache) (tag : cell s 0x740400 = W l)
    (m : MemEqOutside rs s t) (safe : ∀ r ∈ rs, Protected r) :
    Env t seed t3 gd ∧ Commit.Stage t n l cache ∧ cell t 0x740400 = W l :=
  ⟨env.frame m (fun r hr => (safe r hr).2.1), h.frame m (fun r hr => (safe r hr).1),
    (mem_nat m (by decide) fun r hr => by have := (safe r hr).2.2; omega).trans tag⟩

def Stopped (s : MachineState) (p : HTPos) (n l : Nat) (cache : PrefixCache) : Prop :=
  s.pc = hsP 243 ∧ s.getReg .x10 = 0#64 ∧ PrefixAt s (n+1) (cache.mark p l)

def Tagged (s : MachineState) (l : Nat) := cell s 0x740400 = W l

theorem fail {rs : List (Nat × Nat)} {u : MachineState}
    (hl : l < 4) (hp : u.pc = hsP 122)
    (env : Env u seed t3 gd) (stage : Commit.Stage u n l cache) (tag : Tagged u l)
    (r : RegsPreserved allClob s u) (m : MemEqOutside rs s u) :
    ∃ t k, k ≤ 22 ∧ Steps signImage u k k t ∧ RegsPreserved allClob s t ∧
      MemEqOutside (rs ++ Failure.changes) s t ∧ Stopped t gd.pos n l cache := by
  obtain ⟨t,k,hk,z,pt,x10,r',m',hc⟩ := Failure.mark_run stage hl hp env.gd tag
  refine ⟨t,k,hk,z,?_,?_,pt,x10,hc⟩
  · exact r.trans r' (fun _ x => x) (by decide)
  · intro y hy
    exact (m' y (fun a ha => hy a (List.mem_append_right _ ha))).trans
      (m y (fun a ha => hy a (List.mem_append_left _ ha)))

section
-- Keep the oracle computation abstract during elaboration of the range proof.
attribute [local irreducible] PathInv

/-- The guarded F search either marks this position or leaves the word
for opening layer zero and transfers control to the reopening driver. -/
theorem offer (hF : Fr F) (lo : 0xfcfb00+304 ≤ F) (hp : s.pc = offerPC)
    (env : Env s seed t3 gd) (lr : LR s F 0 0 (topH 0) gd.pos)
    (x8 : s.getReg .x8 = W (auth0Strip 0 up).2)
    (stage : Commit.Stage s n 0 cache) (tag : Tagged s 0) :
    SimRun signImage s (ftsOfferU (againU fullUP) seed gd up) (BG_OWN + BG_BL + 54 + 22)
      (fun t o c => RegsPreserved allClob s t ∧ Cost c (BG_OWN + 76) (BG_BL + 1) ∧
        match o with
        | none => MemEqOutside (Offer.offerR F gd.pos.uLog ++ Failure.changes) s t ∧
          Stopped t gd.pos n 0 cache
        | some (f,ds) => MemEqOutside (Offer.offerR F gd.pos.uLog) s t ∧
          t.pc = Reopen.entry 0 ∧ FtsInMem t gd f ∧ Got t 0 0 ds ∧ SgTop.FtsFine gd.pos.uLog f) := by
  have run := (Offer.offer_run (up := up) Reopen.installedOffer FtsSignP.bgsSign hF hp env lr x8).inv
    (@SgTop.ftsFineU seed gd up)
  rw [← bind_pure (ftsOfferU (againU fullUP) seed gd up)]
  refine SimRun.bind_flat run ?_
  rintro u o c ⟨⟨r,m,cost,out⟩,fine⟩ _
  obtain ⟨e,h,tg⟩ := preserved env stage tag m (offer_safe hF lo gd.pos)
  rcases o with _ | ⟨f,ds⟩
  · obtain ⟨t,k,hk,z,rt,mt,done⟩ := fail (by decide) out e h tg r m
    exact sdone z ⟨rt,cost_mono (cost_add cost (cost_st k k)) (by omega) le_rfl,mt,done⟩ hk
  obtain ⟨pu,hf,d⟩ := out
  obtain ⟨t,z,pt,_,_,rt,mt⟩ := route (by decide) pu tg
  have eq : MemEqOutside [] u t := fun y _ => mt y
  exact sdone z ⟨r.trans rt (fun _ x => x) (by decide),
    cost_mono (cost_add cost (cost_st 3 3)) (by omega) le_rfl,fun y hy => (mt y).trans (m y hy),pt,
    Offer.saved hF hf (fun a _ => mt a), ⟨(mt _).trans d.ctr,
      wdigs_frame eq d.wd (by decide) (by simp),d.lt⟩,fine f ds rfl⟩ (by decide)

theorem existing {p : HTPos} {w : Selected} (hl : l < 3)
    (stage : Commit.Stage t n (l+1) cache)
    (hit : cache.wins.lookup (l,htTree l p.nat) = some w) :
    ∃ i, i < n ∧ WinAt t l i (htTree l p.nat) w := by
  have look := stage.saved.lookup hl (TR.tree_lt p l)
  have size := (stage.saved.win l hl).2.1
  have len := stage.rest l (Nat.lt_succ_self _)
  have bound := stage.bound
  unfold REJ_CAP at bound
  rw [hit,size,bv_ofNat_toNat_of_lt (by omega)] at look
  cases h : scan t (recordAt l) (W (htTree l p.nat)) (wins l cache.wins).length with
  | none => rw [h] at look; contradiction
  | some i =>
    rw [h] at look
    exact ⟨i,lt_of_lt_of_le (Probe.index_lt h) len,look⟩

def Won (t : MachineState) (p : HTPos) (n l : Nat) (cache : PrefixCache)
    (w : Selected) (xs : Active) (c : PrefixCache) : Prop :=
  ActiveAt t l xs ∧ Commit.Stage t n (l+1) cache ∧ Tagged t (l+1) ∧
  match cache.wins.lookup (l,htTree l p.nat) with
  | some old => t.pc = Hit.pc + 52#64 ∧ w = old ∧ c = cache ∧
    ∃ i, i < n ∧ WinAt t l i (htTree l p.nat) w
  | none => t.pc = hsP 210 ∧ t.getReg .x5 = 0x740000#64 ∧ t.getReg .x6 = W (l+1) ∧
    PairAt t ADDR_HT_HEAP (htShape l) w.pair ∧ WDigs t w.word (htL (l+1)) ∧
    WotsOK (l+1) w.word ∧ c = {cache with wins := ((l,htTree l p.nat),w) :: cache.wins}

/-- A fresh failure marks the receiving layer. A successful fresh search
returns its pair and digits for commit, a hit retains the original record. -/
theorem tree {H : Nat} (hF : Fr F) (lo : 0xfcfb00+304 ≤ F) (hl : l < 3)
    (env : Env s seed t3 gd) (stage : Commit.Stage s n (l+1) cache) (tag : Tagged s (l+1))
    (ready : Hit.Ready s gd.pos F l H up cache) :
    SimRun signImage s (signTreeS (againU fullUP) seed gd.pos l up cache)
      (Hit.own l + Hit.blocks l + 22)
      (fun t o c => RegsPreserved allClob s t ∧ Cost c (Hit.own l + 22) (Hit.blocks l) ∧
        match o with
        | none => MemEqOutside (TR.freshR l F ++ Failure.changes) s t ∧
          Stopped t gd.pos n (l+1) cache
        | some (w,xs,c') => MemEqOutside (TR.freshR l F) s t ∧ Won t gd.pos n l cache w xs c') := by
  have run := Hit.signTree_run Reopen.installedHit Reopen.installedFresh htLeaf_active
    (htTreeU_spec htLeaf_active Sr.UO.msU) hF hl env ready
  rw [← bind_pure (signTreeS (againU fullUP) seed gd.pos l up cache)]
  refine SimRun.bind_flat run ?_
  rintro u o c ⟨r,m,cost,out⟩ _
  obtain ⟨e,h,tg⟩ := preserved env stage tag m (fresh_safe hl hF lo)
  unfold Hit.ResultAt at out
  cases hit : cache.wins.lookup (l,htTree l gd.pos.nat) with
  | some old =>
    rw [hit] at out
    obtain ⟨pu,xs,rfl,active⟩ := out
    refine sdone (Steps.refl u) ⟨r,cost_mono (cost_add cost (cost_st 0 0)) (by omega) le_rfl,
      m,active,h,tg,?_⟩ (by decide)
    rw [hit]
    exact ⟨pu,rfl,rfl,existing hl h hit⟩
  | none =>
    rw [hit] at out
    rcases o with _ | ⟨w,xs,c'⟩
    · obtain ⟨t,k,hk,z,rt,mt,done⟩ := fail (by omega) out.1 e h tg r m
      exact sdone z ⟨rt,cost_mono (cost_add cost (cost_st k k)) (by omega) le_rfl,mt,done⟩ hk
    obtain ⟨pu,act,q,wd,ok,_,hc⟩ := out
    obtain ⟨t,z,pt,a,b,rt,mt⟩ := route (by omega) pu tg
    have eq : MemEqOutside [] u t := fun y _ => mt y
    refine sdone z ⟨r.trans rt (fun _ x => x) (by decide),
      cost_mono (cost_add cost (cost_st 3 3)) (by omega) le_rfl,fun y hy => (mt y).trans (m y hy),
      TreeT.Live.preserve hl act (fun y _ _ => mt y),h.frame eq (by simp),(mt _).trans tg,?_⟩ (by decide)
    rw [hit]
    refine ⟨pt,a,b,?_,wdigs_frame eq wd (by interval_cases l <;> decide) (by simp),ok,hc⟩
    exact pair_frame (H := 0x100000) (by omega) (by interval_cases l <;> decide) q eq (by simp)
end
end ShrincsGolfCandidate.S2769.Machine.Retry.Descend

/-! ### Publishing a selected heap and rejoining the hit path -/

namespace ShrincsGolfCandidate.S2769.Machine.Retry.Publish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open HtS FtsOwn
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev W := BitVec.ofNat 64
open ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Machine
def toCommit : List (BitVec 32) := [
  0x1a10106f#32]
def initCode : List (BitVec 32) := [
  0xfff30313#32, 0x00331813#32, 0x00580833#32, 0x00083883#32, 0x000215b7#32, 0x031585b3#32,
  0x00800537#32, 0x00a585b3#32, 0x000206b7#32, 0x00b686b3#32, 0x00831393#32, 0x007686b3#32,
  0x00188893#32, 0x0c013703#32, 0x00100537#32, 0x000017b7#32, 0x02030263#32, 0x00100393#32,
  0x00731a63#32, 0x000083b7#32, 0x00110637#32, 0x30878793#32, 0x0180006f#32, 0x000183b7#32,
  0x0080006f#32, 0x00000393#32, 0x00108637#32, 0x31078793#32, 0x007585b3#32, 0xe71ff0ef#32]
abbrev pc (j : Nat) := W (0x4f0c+4*j)
abbrev part (i n : Nat) := (initCode.drop i).take n
structure ImageAt : Prop where
  jump : CodeAt signImage (hsP 210) toCommit
  body : CodeAt signImage (pc 0) initCode
  resume : CodeAt signImage (pc 30) [0xeb1ff06f#32]
theorem installed : ImageAt :=
  ⟨CodeAt.sub codeAt_SG_ht_sign 210 1 (by decide),codeAt_SG_publish,codeAt_SG_resume⟩
shrincs_block resume := symRun {} [0xeb1ff06f#32] (pc 30) 2
shrincs_block jump := symRun {} toCommit (hsP 210) 60
shrincs_block init := symRun {} (part 0 16) (pc 0) 60
shrincs_block start := symRun {} (part 16 1) (pc 16) 60
shrincs_block one := symRun {} (part 17 2) (pc 17) 60
shrincs_block odd := symRun {} (part 19 4) (pc 19) 60
shrincs_block two := symRun {} (part 23 2) (pc 23) 60
shrincs_block zero := symRun {} (part 25 1) (pc 25) 60
shrincs_block even := symRun {} (part 26 2) (pc 26) 60
shrincs_block call := symRun {} (part 28 2) (pc 28) 60

variable {s t : MachineState} {p : HTPos} {F n l i tree : Nat} {cache : PrefixCache}
variable {w : Selected} {xs : Active}

structure Inputs (s : MachineState) (l i tree : Nat) : Prop where
  here : s.pc = pc 16
  layer : s.getReg .x6 = W l
  src : s.getReg .x10 = W 0x100000
  dst : s.getReg .x11 = W (base i)
  record : s.getReg .x13 = W (recordAt l i)
  key : s.getReg .x14 = W tree
  buf : s.getReg .x15 = W 0x1000
  addr : s.getReg .x16 = W (Commit.counter l)
  cnt : s.getReg .x17 = W (i+1)

section

theorem prepare (hl : l < 3) (hF : Fr F) (hp : s.pc = hsP 210) (sp : s.getReg .x2 = W F)
    (x5 : s.getReg .x5 = 0x740000#64) (x6 : s.getReg .x6 = W (l+1))
    (count : cell s (Commit.counter l) = W i) (key : cell s (F+192) = W tree) :
    ∃ t, Steps signImage s 17 20 t ∧ Inputs t l i tree ∧
      RegsPreserved callerClob s t ∧ ∀ y, t.getMem y = s.getMem y := by
  have z := symRun_sound jump installed.jump s hp trivial
  have jp : (jump.res.toState s).pc = pc 0 := rfl
  have sub : W (l+1) + 18446744073709551615#64 = W l := by
    rw [W,BitVec.ofNat_add,BitVec.add_assoc,show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 from rfl,BitVec.add_zero]
  have addr : W l <<< 3 + 0x740000#64 = W (Commit.counter l) := by
    rw [W,shl_nat,bv_ofNat_add]; unfold Commit.counter; congr 1; omega
  have mult : W 0x21000 * W i + 0x800000#64 = W (base i) := by
    rw [W,bv_ofNat_mul,bv_ofNat_add]; unfold base; congr 1; omega
  have recEq : W 0x21000 * W i + 0x820000#64 + (W l <<< 8) = W (recordAt l i) := by
    unfold W; rw [shl_nat,bv_ofNat_mul,bv_ofNat_add,bv_ofNat_add]; unfold recordAt base; congr 1; omega
  have top := hF.num
  have al := hF.f8
  unfold cell W at count key
  refine ⟨_,z.trans (symRun_sound init (CodeAt.sub installed.body 0 16 (by decide)) _ jp ?_),
    ⟨rfl,?_,rfl,?_,?_,?_,rfl,?_,?_⟩,?_,fun _ => rfl⟩
  all_goals try ev [init.res,jump.res,sp,x5,x6,W,sub,sh3,addr,count,key,mult,recEq,
    show (8#64 : Word).toNat % 64 = 8 from rfl,Nat.add_zero]
  · exact ⟨av8 (by omega) (by omega),av8 (by unfold Commit.counter; omega) (by unfold Commit.counter; omega)⟩
  · have a : RegsPreserved callerClob s (jump.res.toState s) := SymState.regsPreserved rfl _ _
    have b : RegsPreserved callerClob (jump.res.toState s) (init.res.toState (jump.res.toState s)) := SymState.regsPreserved rfl _ _
    exact a.trans b (fun _ x => x) (fun _ x => x)

abbrev offset (l : Nat) := if l = 0 then 0 else if l = 1 then 0x8000 else 0x18000
abbrev temp := [Reg.x7,.x12,.x15]
theorem limits (hl : l < 3) (a : Inputs s l i tree) :
    ∃ t k, k ≤ 7 ∧ Steps signImage s k k t ∧ t.pc = pc 28 ∧ t.getReg .x7 = W (offset l) ∧
      t.getReg .x12 = W (Commit.heapEnd l) ∧ t.getReg .x15 = W (Commit.digitEnd l) ∧
      RegsPreserved temp s t ∧ ∀ y, t.getMem y = s.getMem y := by
  have z := symRun_sound start (CodeAt.sub installed.body 16 1 (by decide)) _ a.here trivial
  have pz : (start.res.toState s).pc = if l = 0 then pc 25 else pc 17 := by
    interval_cases l <;> ev [start.res,a.layer] <;> rfl
  by_cases e : l = 0
  · subst l
    have y := symRun_sound zero (CodeAt.sub installed.body 25 1 (by decide)) _ (show _ = pc 25 from pz) trivial
    have x := symRun_sound even (CodeAt.sub installed.body 26 2 (by decide)) (zero.res.toState (start.res.toState s)) rfl trivial
    refine ⟨_,4,by decide,(z.trans y).trans x,rfl,rfl,rfl,?_,?_,fun _ => rfl⟩
    · ev [even.res,zero.res,start.res,a.buf]; rfl
    · intro r hr; cases r <;> first | exact absurd (by decide) hr | rfl
  rw [if_neg e] at pz
  have y := symRun_sound one (CodeAt.sub installed.body 17 2 (by decide)) _ pz trivial
  have py : (one.res.toState (start.res.toState s)).pc = if l = 1 then pc 19 else pc 23 := by
    interval_cases l <;> ev [one.res,start.res,a.layer] <;> rfl
  have hpos : 1 ≤ l := by omega
  interval_cases l
  · have x := symRun_sound odd (CodeAt.sub installed.body 19 4 (by decide)) _ (show _ = pc 19 from py) trivial
    refine ⟨_,7,le_rfl,(z.trans y).trans x,rfl,rfl,rfl,?_,?_,fun _ => rfl⟩
    · ev [odd.res,one.res,start.res,a.buf]; rfl
    · intro r hr; cases r <;> first | exact absurd (by decide) hr | rfl
  · have x := symRun_sound two (CodeAt.sub installed.body 23 2 (by decide)) _ (show _ = pc 23 from py) trivial
    have w := symRun_sound even (CodeAt.sub installed.body 26 2 (by decide))
      (two.res.toState (one.res.toState (start.res.toState s))) rfl trivial
    refine ⟨_,7,le_rfl,((z.trans y).trans x).trans w,rfl,rfl,rfl,?_,?_,fun _ => rfl⟩
    · ev [even.res,two.res,one.res,start.res,a.buf]; rfl
    · intro r hr; cases r <;> first | exact absurd (by decide) hr | rfl

theorem invoke (hl : l < 3) (a : Inputs s l i tree) :
    ∃ t k, k ≤ 9 ∧ Steps signImage s k k t ∧ Commit.Args t l i tree ∧ t.getReg .x1 = pc 30 ∧
      RegsPreserved callerClob s t ∧ ∀ y, t.getMem y = s.getMem y := by
  obtain ⟨u,k,hk,z,pu,u7,u12,u15,r,m⟩ := limits hl a
  have y := symRun_sound call (CodeAt.sub installed.body 28 2 (by decide)) _ pu trivial
  have r' : RegsPreserved callerClob u (call.res.toState u) := SymState.regsPreserved rfl _ _
  refine ⟨_,k+2,by omega,z.trans y,⟨rfl,(r _ (by decide)).trans a.src,?_,u12,
    (r _ (by decide)).trans a.record,(r _ (by decide)).trans a.key,u15,
    (r _ (by decide)).trans a.addr,(r _ (by decide)).trans a.cnt⟩,rfl,
    r.trans r' (by decide) (fun _ x => x),m⟩
  have u11 := (r .x11 (by decide)).trans a.dst
  ev [call.res,u11,u7,W]; rfl

/-- Use the count of this layer as the slot. The tree key in the caller's
frame survives the winning re-read. No argument depends on a stale register. -/
theorem publish (hl : l < 3) (hF : Fr F) (hp : s.pc = hsP 210) (sp : s.getReg .x2 = W F)
    (x5 : s.getReg .x5 = 0x740000#64) (x6 : s.getReg .x6 = W (l+1))
    (stage : Commit.Stage s n (l+1) cache)
    (idx : i = (wins l cache.wins).length) (key : cell s (F+192) = W (htTree l p.nat))
    (q : PairAt s ADDR_HT_HEAP (htShape l) w.pair)
    (wd : WDigs s w.word (htL (l+1))) (ok : WotsOK (l+1) w.word) (act : ActiveAt s l xs) :
    ∃ t k j, k ≤ 41103 ∧ j ≤ 41106 ∧ Steps signImage s k j t ∧ t.pc = pc 30 ∧
      RegsPreserved callerClob s t ∧ MemEqOutside (Commit.ranges l i) s t ∧
      WinAt t l i (htTree l p.nat) w ∧ ActiveAt t l xs ∧
      Commit.Stage t n l {cache with wins := ((l,htTree l p.nat),w) :: cache.wins} := by
  have count : cell s (Commit.counter l) = W i := by rw [idx]; exact (stage.saved.win l hl).2.1
  obtain ⟨u,z,a,r,m⟩ := prepare hl hF hp sp x5 x6 count key
  obtain ⟨v,k,hk,y,args,x1,r',m'⟩ := invoke hl a
  have same : ∀ b, v.getMem b = s.getMem b := fun b => (m' b).trans (m b)
  have noWrite : MemEqOutside [] s v := fun b _ => same b
  have qv := pair_frame (l := l) (H := 0x100000) (by omega) (by interval_cases l <;> decide) q noWrite (by simp)
  have dv := wdigs_frame noWrite wd (by interval_cases l <;> decide) (by simp)
  obtain ⟨t,d,hd,x,⟨pt,rt,mt⟩,win,st⟩ := Commit.record hl (TR.tree_lt p l)
    (stage.frame noWrite (by simp)) idx args qv dv ok
  rw [x1,show pc 30 &&& ~~~1#64 = pc 30 from rfl] at pt
  have all : MemEqOutside (Commit.ranges l i) s t := fun b hb => (mt b hb).trans (same b)
  have rr := r.trans r' (c := callerClob) (fun _ x => x) (fun _ x => x)
  refine ⟨t,17+k+d,20+k+d,by omega,by omega,(z.trans y).trans x,pt,
    rr.trans rt (fun _ x => x) (fun _ x => x),all,win,TreeT.Live.preserve hl act ?_,st⟩
  intro b _ hi
  have := (TreeT.Live.bounds hl).2.1
  have := Commit.extent hl i
  apply all
  unfold Commit.ranges Commit.counter
  rng; unfold base at *; omega

/-- Join the hit and fresh paths. A hit makes no writes and a fresh win
publishes only its own slot. Both return with the selected heap and word. -/
theorem finish {c : PrefixCache} (hl : l < 3) (hF : Fr F)
    (sp : s.getReg .x2 = W F) (won : Descend.Won s p n l cache w xs c)
    (key : cache.wins.lookup (l,htTree l p.nat) = none →
      cell s (F+192) = W (htTree l p.nat)) :
    ∃ t k j i, k ≤ 41104 ∧ j ≤ 41107 ∧ i ≤ n ∧ Steps signImage s k j t ∧
      t.pc = 0x4e34#64 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside (Commit.ranges l i) s t ∧ WinAt t l i (htTree l p.nat) w ∧
      ActiveAt t l xs ∧ Commit.Stage t n l c ∧
      (cache.wins.lookup (l,htTree l p.nat) = none → i = (wins l cache.wins).length) ∧
      (cache.wins.lookup (l,htTree l p.nat) ≠ none → ∀ y, t.getMem y = s.getMem y) := by
  obtain ⟨act,h,_,out⟩ := won
  cases e : cache.wins.lookup (l,htTree l p.nat) with
  | none =>
    rw [e] at out
    obtain ⟨hp,x5,x6,q,wd,ok,rfl⟩ := out
    obtain ⟨u,k,j,hk,hj,z,pu,r,m,win,active,st⟩ := publish hl hF hp sp x5 x6 h rfl (key e) q wd ok act
    have y := symRun_sound resume installed.resume _ pu trivial
    have r' : RegsPreserved callerClob u (resume.res.toState u) := SymState.regsPreserved rfl _ _
    have eq : MemEqOutside [] u (resume.res.toState u) := fun _ _ => rfl
    exact ⟨_,k+1,j+1,_,by omega,by omega,h.rest l (by omega),z.trans y,rfl,
      r.trans r' (fun _ x => x) (fun _ x => x),fun a ha => m a ha,
      Commit.keepWin hl ((h.rest l (by omega)).trans h.bound) eq (by simp) win,
      TreeT.Live.preserve hl active (fun _ _ _ => rfl),st.frame eq (by simp),
      fun _ => rfl,by simp⟩
  | some old =>
    rw [e] at out
    obtain ⟨hp,_,rfl,i,hi,win⟩ := out
    obtain ⟨t,z,pt,r,m,st⟩ := Commit.hit_next hp h
    have eq : MemEqOutside [] s t := fun a _ => m a
    exact ⟨t,3,3,i,by decide,by decide,by omega,z,pt,r.mono (by decide),fun a _ => m a,
      Commit.keepWin hl (le_trans (Nat.le_of_lt hi) h.bound) eq (by simp) win,
      TreeT.Live.preserve hl act (fun a _ _ => m a),st,by simp,fun _ => m⟩
end
end ShrincsGolfCandidate.S2769.Machine.Retry.Publish

namespace ShrincsGolfCandidate.S2769.Machine.Retry.Descend
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open HtS FtsOwn
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

open ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Machine
variable {s t : MachineState} {seed : BitVec 128} {gd : GoodDigest} {t3 : Scheme.Top}
variable {F n l : Nat} {cache : PrefixCache} {up : Node}

section

/-- A lower layer, including publication. The selected slot and active trace
are available for reopening, and a cache hit makes no writes to the records. -/
theorem layer {H : Nat} (hF : Fr F) (lo : 0xfcfb00+304 ≤ F) (hl : l < 3)
    (env : Env s seed t3 gd) (stage : Commit.Stage s n (l+1) cache) (tag : Tagged s (l+1))
    (ready : Hit.Ready s gd.pos F l H up cache) :
    SimRun signImage s (signTreeS (againU fullUP) seed gd.pos l up cache)
      (Hit.own l + Hit.blocks l + 22 + 41104)
      (fun t o c => RegsPreserved allClob s t ∧ Cost c (Hit.own l + 41129) (Hit.blocks l) ∧
        match o with
        | none => MemEqOutside (TR.freshR l F ++ Failure.changes) s t ∧ Stopped t gd.pos n (l+1) cache
        | some (w,xs,c') => t.pc = 0x4e34#64 ∧ Commit.Stage t n l c' ∧ ActiveAt t l xs ∧
           (∀ ds, SgTop.Fine t3 gd.pos l (openLayer gd.pos l w xs ds)) ∧
           (∀ old, cache.wins.lookup (l,htTree l gd.pos.nat) = some old → w = old) ∧
           ∃ i, i ≤ n ∧ WinAt t l i (htTree l gd.pos.nat) w ∧
             MemEqOutside (TR.freshR l F ++ Commit.ranges l i) s t ∧
             (cache.wins.lookup (l,htTree l gd.pos.nat) = none → i = (wins l cache.wins).length) ∧
             (cache.wins.lookup (l,htTree l gd.pos.nat) ≠ none → MemEqOutside (TR.freshR l F) s t)) := by
  have run := (tree hF lo hl env stage tag ready).inv (SgTop.layerFineU t3 seed gd.pos l up cache hl)
  rw [← bind_pure (signTreeS (againU fullUP) seed gd.pos l up cache)]
  refine SimRun.bind_flat run ?_
  rintro u o c ⟨⟨r,cost,out⟩,fine⟩ _
  rcases o with _ | ⟨w,xs,c'⟩
  · exact sdone (Steps.refl u) ⟨r,cost_mono (cost_add cost (cost_st 0 0)) (by omega) le_rfl,out⟩ (by decide)
  obtain ⟨m,win⟩ := out
  have earlier : ∀ old, cache.wins.lookup (l,htTree l gd.pos.nat) = some old → w = old := by
    intro old found
    have result := win.2.2.2
    rw [found] at result
    exact result.2.1
  have sp : u.getReg .x2 = W F := by
    rw [r _ (by decide)]
    unfold Hit.Ready at ready; split at ready
    · exact ready.2.x2
    · exact ready.2.1.x2
  have target : cache.wins.lookup (l,htTree l gd.pos.nat) = none → cell u (F+192) = W (htTree l gd.pos.nat) := by
    intro e
    unfold Hit.Ready at ready; rw [e] at ready
    have := hF.num
    have a := TreeT.Live.bounds hl
    apply Eq.trans _ ready.2.2.1.tree
    apply mem_nat m (by omega)
    simp only [TR.freshR,TR.finishR,uMem,List.cons_append,List.nil_append,ADDR_UB,MS_STATE,RETRY_END]
    rng; omega
  obtain ⟨t,k,j,i,hk,hj,hi,z,pt,rt,mt,w',act,st,idx,eq⟩ := Publish.finish hl hF sp win target
  refine sdone z ⟨r.trans rt (fun _ x => x) (by decide),
    cost_mono (cost_add cost (cost_st k j)) (by omega) le_rfl,pt,st,act,
    fine w xs c' rfl w'.pair.1,earlier,i,hi,w',?_,idx,?_⟩ hk
  · intro y hy; exact (mt y (fun a ha => hy a (List.mem_append_right _ ha))).trans (m y (fun a ha => hy a (List.mem_append_left _ ha)))
  · exact fun hit y hy => (eq hit y).trans (m y hy)
end

/-- The selected record supplies this layer's heap and the next layer's digits.
The descriptor's digit pointer refers to the previous selection (F for zero). -/
structure Stored (s : MachineState) (p : HTPos) (t3 : Scheme.Top) (l i a : Nat)
    (w : Selected) (xs : Active) : Prop where
  bound : i ≤ REJ_CAP
  win : WinAt s l i (htTree l p.nat) w
  saved : Reopen.Saved s p l (heap l i) a
  active : ActiveAt s l xs
  carry : W2At s (ADDR_CARRY + W (16*(l+1))) (auth0Strip l (sibling p l w.pair)).1
  fine : ∀ ds, SgTop.Fine t3 p l (openLayer p l w xs ds)

theorem Stored.pending {p : HTPos} {i a : Nat} {w : Selected} {xs : Active} {ds : List Nat}
    (h : Stored s p t3 l i a w xs) (hl : l < 3) (di : Deferred.Digits s a l ds) :
    Reopen.Pending s p l w xs ds (heap l i) a ∧
    Deferred.Digits s (recordAt l i + 8) (l+1) w.word :=
  Reopen.selected hl h.bound h.win h.saved h.active di h.carry

/-- After F, consume the chosen records in reverse order of selection. The
four memory and range proofs are indexed by exactly the same output list. -/
theorem reopen {i0 i1 i2 : Nat} {w0 w1 w2 : Selected} {a0 a1 a2 : Active}
    {f : FtsOut} {ds : List Nat} (hF : Fr F) (lo : 0xfcfb00+304 ≤ F)
    (hp : s.pc = Reopen.entry 0) (sp : s.getReg .x2 = W F) (pt : PT s F (laySlot gd.pos 0))
    (env : Env s seed t3 gd) (cache : SparseCacheAt s t3)
    (h0 : Stored s gd.pos t3 0 i0 0x1260 w0 a0)
    (h1 : Stored s gd.pos t3 1 i1 (recordAt 0 i0 + 8) w1 a1)
    (h2 : Stored s gd.pos t3 2 i2 (recordAt 1 i1 + 8) w2 a2)
    (saved : Reopen.Saved s gd.pos 3 (topH 3) (recordAt 2 i2 + 8))
    (car : W2At s (ADDR_CARRY + W (16*(3+1))) (auth0Strip 3 (sibling gd.pos 3 t3.pair)).1)
    (fm : FtsInMem s gd f) (got : Got s 0 0 ds) :
    SimRun signImage s (signTopM seed t3 gd.pos w2.word) 91462 (fun t o c =>
      t.pc = hsP 242 ∧ FtsInMem t gd f ∧
      (∀ l < 4, LayerInMem t gd.pos l (Reopen.layers gd.pos w0 w1 w2 a0 a1 a2 ds o l)) ∧
      (∀ l < 4, SgTop.Fine t3 gd.pos l (Reopen.layers gd.pos w0 w1 w2 a0 a1 a2 ds o l)) ∧
      RegsPreserved allClob s t ∧ MemEqOutside (Reopen.writes gd.pos 0 F) s t ∧ Cost c 91462 154) := by
  obtain ⟨p0,d1⟩ := h0.pending (by decide) (Deferred.fromF got.wd got.lt)
  obtain ⟨p1,d2⟩ := h1.pending (by decide) d1
  obtain ⟨p2,_⟩ := h2.pending (by decide) d2
  have p3 := Reopen.crown h2.bound h2.win saved car
  have run := Reopen.runToPack hF lo hp sp pt env cache fm p0 p1 p2 p3
  have fine := SgTop.topFineU seed t3 gd.pos w2.word env.top.pair.1 cache.range
  refine (run.inv fine).conseq le_rfl ?_
  rintro t o c ⟨⟨pc,hf,layers,r,m,cost⟩,top⟩ _
  refine ⟨pc,hf,layers,fun l hl => ?_,r,m,cost⟩
  interval_cases l
  · exact h0.fine ds
  · exact h1.fine w0.word
  · exact h2.fine w1.word
  · exact top

/-- Charge three publications, all three record scans and both failure
screens. The remaining allowance covers the caller and excludes packing. -/
theorem allowance :
    (Hit.own 2 + 41129) + (Hit.own 1 + 41129) + (Hit.own 0 + 41129) +
      (BG_OWN + 76) + 91462 + 3*228 + 472 + 175435 ≤ attemptOwn ∧
    Hit.blocks 2 + Hit.blocks 1 + Hit.blocks 0 + (BG_BL + 1) + 154 ≤ attemptBlocks := by
  have sum (x y z f : Nat) : (x + 41129) + (y + 41129) + (z + 41129) + (f + 76) +
      91462 + 3*228 + 472 + 175435 = x + y + z + (f + 54) + 91462 + 300000 := by omega
  rw [sum]
  exact Reopen.allowance

end ShrincsGolfCandidate.S2769.Machine.Retry.Descend

namespace ShrincsGolfCandidate.S2769.Machine.Retry.Resume
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open HtS FtsOwn
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

open ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Machine
variable {s t : MachineState} {seed : BitVec 128} {gd : GoodDigest} {t3 : Scheme.Top}
variable {F n l : Nat} {cache : PrefixCache} {up : Node}
abbrev W := BitVec.ofNat 64
def advanceCode : List (BitVec 32) := [0x007402b7#32, 0x4002ba03#32, 0xfffa0a13#32, 0x4142b023#32, 0xafcfe06f#32]
def linkCode : List (BitVec 32) := [0x3190106f#32]
def siblingCode : List (BitVec 32) := [0x007402b7#32, 0x006a1313#32, 0x006282b3#32, 0x3182b283#32, 0x001bc313#32,
  0x00531313#32, 0x006282b3#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32,
  0xb8cfe06f#32]

structure ImageAt : Prop where
  advance : CodeAt signImage 0x4f88#64 advanceCode
  link : CodeAt signImage (hsP 152) linkCode
  read : CodeAt signImage 0x4f9c#64 siblingCode

shrincs_block joinAt := symRun {} [0x1540006f#32] 0x4e34#64 2
shrincs_block nextAt := symRun {} advanceCode 0x4f88#64 20
shrincs_block linkAt := symRun {} linkCode (hsP 152) 2
shrincs_block rowAt := symRun {} (siblingCode.take 4) 0x4f9c#64 20
shrincs_block loadAt := symRun {} (siblingCode.drop 4 |>.take 7) 0x4fac#64 20

section
theorem installed : ImageAt := ⟨codeAt_SG_advance,CodeAt.sub codeAt_SG_ht_sign 152 1 (by decide),codeAt_SG_sibling⟩

theorem advance (hl : l < 3) (hp : s.pc = 0x4e34#64) (tag : Descend.Tagged s (l+1)) :
    ∃ t, Steps signImage s 6 6 t ∧ t.pc = hsP 28 ∧ t.getReg .x20 = W l ∧
      Descend.Tagged t l ∧ RegsPreserved allClob s t ∧
      MemEqOutside [(0x740400,0x740408)] s t := by
  have z := symRun_sound joinAt codeAt_SG_prefix_jump s hp trivial
  have y := symRun_sound nextAt installed.advance (joinAt.res.toState s) rfl (by ev [nextAt.res])
  have r : RegsPreserved [] s (joinAt.res.toState s) := SymState.regsPreserved rfl _ _
  have rt : RegsPreserved [Reg.x5,.x20] (joinAt.res.toState s)
    (nextAt.res.toState (joinAt.res.toState s)) := SymState.regsPreserved rfl _ _
  refine ⟨_,z.trans y,rfl,?_,?_,r.trans rt (by decide) (by decide),fun b hb => ?_⟩
  · change s.getMem 0x740400#64 = _ at tag
    interval_cases l <;> ev [nextAt.res,joinAt.res,tag] <;> rfl
  · change s.getMem 0x740400#64 = _ at tag
    unfold Descend.Tagged cell
    interval_cases l <;> ev [nextAt.res,joinAt.res,tag] <;> rfl
  · have ne : b ≠ 0x740400#64 := by rintro rfl; revert hb; decide
    ev [nextAt.res,joinAt.res,ne,if_false]

theorem row {H : Nat} (hl : l < 3) (hp : s.pc = hsP 152) (h20 : s.getReg .x20 = W l)
    (key : cell s (Reopen.row l + 24) = W H) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = 0x4fac#64 ∧ t.getReg .x5 = W H ∧
      RegsPreserved [Reg.x5,.x6] s t ∧ ∀ b, t.getMem b = s.getMem b := by
  have z := symRun_sound linkAt installed.link s hp trivial
  have r : RegsPreserved [] s (linkAt.res.toState s) := SymState.regsPreserved rfl _ _
  have rt : RegsPreserved [Reg.x5,.x6] (linkAt.res.toState s)
    (rowAt.res.toState (linkAt.res.toState s)) := SymState.regsPreserved rfl _ _
  refine ⟨_,z.trans (symRun_sound rowAt (CodeAt.sub installed.read 0 4 (by decide)) _ rfl ?_),
    rfl,?_,r.trans rt (by decide) (fun _ x => x),fun _ => rfl⟩
  · interval_cases l <;> ev [rowAt.res,linkAt.res,h20] <;> decide
  · interval_cases l <;> ev [rowAt.res,linkAt.res,h20] <;> exact key

theorem load {H : Nat} {nd : Node} (hp : s.pc = 0x4fac#64) (hn : n < 2048)
    (a : H % 8 = 0) (hi : H ≤ 0xde0000)
    (h5 : s.getReg .x5 = W H) (h23 : s.getReg .x23 = W n)
    (hm : NodeAt s (W H + W (32 * (n ^^^ 1))) nd) :
    ∃ t, Steps signImage s 7 7 t ∧ t.pc = hsP 75 ∧ NodeRegs t .x10 .x11 .x12 nd ∧
      RegsPreserved callerClob s t ∧ ∀ b, t.getMem b = s.getMem b := by
  have hx : n ^^^ 1 < 2048 := xor1_lt (k := 11) hn (by decide)
  obtain ⟨m0,m1,m2⟩ := hm
  simp only [W,bv_ofNat_add] at m0 m1 m2
  have e5 := shlN (a := n ^^^ 1) (k := 5) (by decide) (by omega)
  have e : (n ^^^ 1) * 2 ^ 5 = 32 * (n ^^^ 1) := by omega
  refine ⟨_,symRun_sound loadAt (CodeAt.sub installed.read 4 7 (by decide)) _ hp ?_,rfl,⟨?_,?_,?_⟩,
    SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  all_goals ev [loadAt.res,h5,h23,W,xor1N (show n < 2 ^ 16 by omega),sh5,e5,e,m0,m1,m2]
  generalize n ^^^ 1 = y at *
  exact ⟨accN0 (by omega) (by omega),accN0 (by omega) (by omega),accN0 (by omega) (by omega)⟩
end

/-- Recompute the leaf registers after either search path and divide the
sibling of the selected leaf directly from the persistent heap. -/
theorem descendTo (dest : Word)
    (divStep : ∀ {t : MachineState} {nd : Node}, LR t F l l (topH l) gd.pos →
      Env t seed t3 gd → t.pc = hsP 75 → NodeRegs t .x10 .x11 .x12 nd → InMerkle nd →
      ∃ u k c, k ≤ 700 ∧ c ≤ 700 ∧ Steps signImage t k c u ∧ u.pc = dest ∧
        Sib u gd.pos F l nd ∧ u.getReg .x8 = W (auth0Strip l nd).2 ∧ RegsPreserved pClob t u ∧
        MemEqOutside [(0x10a0+16*l,0x10a0+16*l+16),(F+168,F+192)] t u)
    {i : Nat} {w : Selected} (hl : l < 3) (hF : Fr F)
    (hp : s.pc = 0x4e34#64) (sp : s.getReg .x2 = W F) (tag : Descend.Tagged s (l+1))
    (env : Env s seed t3 gd) (hi : i ≤ REJ_CAP)
    (win : WinAt s l i (htTree l gd.pos.nat) w)
    (ptr : cell s (Reopen.row l + 24) = W (heap l i)) :
    ∃ t k j, k ≤ 751 ∧ j ≤ 751 ∧ Steps signImage s k j t ∧
      t.pc = dest ∧ Descend.Tagged t l ∧
      Sib t gd.pos F l (sibling gd.pos l w.pair) ∧
      t.getReg .x8 = W (auth0Strip l (sibling gd.pos l w.pair)).2 ∧ RegsPreserved allClob s t ∧
      MemEqOutside [(0x740400,0x740408),(0x10a0+16*l,0x10a0+16*l+16),(F+168,F+192)] s t := by
  obtain ⟨u,z,pu,x20,tg,r,m⟩ := advance hl hp tag
  have e := env.frame m (by rng; unfold Free; decide)
  have w' := Commit.keepWin hl hi m (by rng; decide) win
  have p' : cell u (Reopen.row l + 24) = W (heap l i) :=
    (mem_nat m (by unfold Reopen.row; omega) (by unfold Reopen.row; rng; omega)).trans ptr
  obtain ⟨v,y,pv,lr,r1,m1⟩ := start_run (by omega) pu ((r _ (by decide)).trans sp) x20 e
  rw [if_neg (by omega)] at pv
  obtain ⟨a,x,pa,x5,r2,m2⟩ := row (H := heap l i) hl pv lr.x20 ((m1 _).trans p')
  have same : ∀ b, a.getMem b = u.getMem b := fun b => (m2 b).trans (m1 b)
  have w'' := Commit.keepWin hl hi (show MemEqOutside [] u a from fun b _ => same b) (by simp) w'
  have bound : heap l i % 8 = 0 ∧ heap l i ≤ 0xde0000 := by
    unfold heap base
    unfold REJ_CAP at hi
    split_ifs <;> omega
  obtain ⟨node,mer⟩ := sibling_at gd.pos (by omega) w''.pair
  have hn := (lfN_lt l (by omega) _ (pos_nums gd.pos (l := l) (by omega)).1).1
  have hlt : 2 * 2 ^ htHeight l ≤ 2048 := by interval_cases l <;> decide
  obtain ⟨b,yb,pb,nr,r3,m3⟩ := load pa (lt_of_lt_of_le hn hlt) bound.1 bound.2 x5
    ((r2 _ (by decide)).trans lr.x23) node
  have rb := r2.trans r3 (c := pClob) (by decide) (by decide)
  have lb : LR b F l l (topH l) gd.pos := by
    rw [topH,if_neg (by omega)]
    exact lr.keep rb
  have mb : ∀ d, b.getMem d = u.getMem d := fun d => (m3 d).trans (same d)
  obtain ⟨t,k,j,hk,hj,zc,pt,sib,x8,rc,mc⟩ := divStep lb (e.same mb) pb nr mer
  have rt := (r.trans r1 (c := allClob) (fun _ x => x) (fun _ x => x)).trans
    (rb.trans rc (c := pClob) (fun _ x => x) (fun _ x => x)) (c := allClob) (fun _ x => x) (by decide)
  have := hF.num
  refine ⟨t,_,_,?_,?_,(((z.trans y).trans x).trans yb).trans zc,pt,?_,sib,x8,rt,?_⟩
  · omega
  · omega
  · exact (mem_nat mc (by decide) (by rng; omega)).trans ((mb _).trans tg)
  · intro d hd
    rngat hd
    exact (mc d (by rng; omega)).trans ((mb d).trans (m d (by rng; omega)))

end ShrincsGolfCandidate.S2769.Machine.Retry.Resume

namespace ShrincsGolfCandidate.S2769.Machine.Retry.Return
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open HtS FtsOwn
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

open ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Machine
variable {s t : MachineState} {seed : BitVec 128} {gd : GoodDigest} {t3 : Scheme.Top}
variable {F n l : Nat} {cache : PrefixCache} {up : Node}

def onSuccess : List (BitVec 32) := [0x1dd0106f#32]
def onEntry : List (BitVec 32) := [0x4350106f#32]
structure ImageAt : Prop where
  screen : CodeAt signImage (hsP 27) onEntry
  pack : CodeAt signImage (hsP 242) onSuccess
  tail : CodeAt signImage 0x4fc8#64 CODE_SG_pack_tail

shrincs_block enterAt := symRun {} onEntry (hsP 27) 2
shrincs_block doneAt := symRun {} onSuccess (hsP 242) 2
shrincs_block callAt := symRun {} (CODE_SG_pack_tail.take 1) 0x4fc8#64 2
shrincs_block backAt := symRun {} (CODE_SG_pack_tail.drop 1 |>.take 2) 0x4fcc#64 4

section
variable (img : ImageAt)
include img

theorem enter (hp : s.pc = hsP 27) (hd : DigestInMem s gd)
    (hn : n ≤ REJ_CAP) (h : PrefixAt s n cache) :
    ∃ t k j, k ≤ 323 ∧ j ≤ 473 ∧ Steps signImage s k j t ∧
      RegsPreserved Screen.cl s t ∧ (∀ y, t.getMem y = s.getMem y) ∧
      Commit.Stage t n 3 cache ∧
      if cache.failed gd.pos then t.pc = hsP 243 ∧ t.getReg .x10 = 0#64
      else t.pc = hsP 28 ∧ t.getReg .x20 = 3#64 := by
  have z := symRun_sound enterAt img.screen s hp trivial
  have eq : MemEqOutside [] s (enterAt.res.toState s) := fun _ _ => rfl
  have d : DigestInMem (enterAt.res.toState s) gd :=
    ⟨hd.pos,hd.leaf,hd.own0,hd.uLog,hd.leaves,hd.owners,hd.words⟩
  obtain ⟨t,k,j,hk,hj,y,r,m,a,b⟩ := Screen.screen_run rfl d hn (Commit.frame h eq (by simp))
  have rr : RegsPreserved [] s (enterAt.res.toState s) := SymState.regsPreserved rfl _ _
  exact ⟨t,1+k,1+j,by omega,by omega,z.trans y,rr.trans r (by decide) (fun _ x => x),m,a,b⟩

end
end ShrincsGolfCandidate.S2769.Machine.Retry.Return

/-! Prepare the child search from the selected parent and retain the opening descriptors. -/
namespace ShrincsGolfCandidate.S2769.Machine.Retry.Lookup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open HtS FtsOwn
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

open ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Machine
variable {s t : MachineState} {seed : BitVec 128} {gd : GoodDigest} {t3 : Scheme.Top}
variable {F n l : Nat} {cache : PrefixCache} {up : Node}
def toLookup : List (BitVec 32) := [0x4550106f#32]

abbrev W := BitVec.ofNat 64
abbrev pc (j : Nat) := W (0x4fd4+4*j)
abbrev part (i n : Nat) := (CODE_SG_lookup.drop i).take n
abbrev ImageAt := CodeAt signImage (pc 0) CODE_SG_lookup
variable {i H : Nat} {p : HTPos}

shrincs_block routeAt := symRun {} (part 0 1) (pc 0) 30
shrincs_block offerAt := symRun {} (part 1 1) (pc 1) 30
shrincs_block tagAt := symRun {} (part 2 4) (pc 2) 30
shrincs_block crownAt := symRun {} (part 6 6) (pc 6) 30
shrincs_block childAt := symRun {} (part 12 12) (pc 12) 30
shrincs_block indexAt := symRun {} (part 24 5) (pc 24) 30
shrincs_block probeAt := symRun {} (part 29 10) (pc 29) 30
shrincs_block testAt := symRun {} (part 39 1) (pc 39) 30
shrincs_block freshAt := symRun {} (part 40 2) (pc 40) 30
shrincs_block locAt := symRun {} (part 42 14) (pc 42) 30
shrincs_block saveAt := symRun {} (part 56 8) (pc 56) 30
shrincs_block branchAt := symRun {} (part 64 1) (pc 64) 30
shrincs_block missAt := symRun {} (part 65 4) (pc 65) 30
shrincs_block hitAt := symRun {} (part 69 7) (pc 69) 30

section
variable (img : ImageAt)
include img

theorem dispatch (hp : s.pc = pc 0) (hl : l < 4) (x : s.getReg .x20 = W l) :
    ∃ t, Steps signImage s (if l = 0 then 2 else 1) (if l = 0 then 2 else 1) t ∧
      t.pc = (if l = 0 then offerPC else pc 2) ∧ (∀ r, t.getReg r = s.getReg r) ∧
      ∀ a, t.getMem a = s.getMem a := by
  have z := symRun_sound routeAt (CodeAt.sub img 0 1 (by decide)) s hp trivial
  have r : RegsPreserved [] s (routeAt.res.toState s) := SymState.regsPreserved rfl _ _
  have pt : (routeAt.res.toState s).pc = if l = 0 then pc 1 else pc 2 := by
    interval_cases l <;> ev [routeAt.res,x] <;> decide
  split_ifs with h
  · rw [if_pos h] at pt
    have y := symRun_sound offerAt (CodeAt.sub img 1 1 (by decide)) _ pt trivial
    have r' : RegsPreserved [] (routeAt.res.toState s) (offerAt.res.toState (routeAt.res.toState s)) :=
      SymState.regsPreserved rfl _ _
    exact ⟨_,z.trans y,rfl,fun a => (r' a (by simp)).trans (r a (by simp)),fun _ => rfl⟩
  · exact ⟨_,z,by rwa [if_neg h] at pt,fun a => r a (by simp),fun _ => rfl⟩

theorem tag (hp : s.pc = pc 2) (hl : l < 3) (x : s.getReg .x20 = W (l+1)) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = (if l = 2 then pc 6 else pc 12) ∧
      t.getReg .x5 = 0x740000#64 ∧ Descend.Tagged t (l+1) ∧
      RegsPreserved callerClob s t ∧ MemEqOutside [(0x740400,0x740408)] s t := by
  refine ⟨_,symRun_sound tagAt (CodeAt.sub img 2 4 (by decide)) _ hp (by ev [tagAt.res]),?_,
    rfl,?_,SymState.regsPreserved rfl _ _,fun a ha => ?_⟩
  · interval_cases l <;> ev [tagAt.res,x] <;> decide
  · unfold Descend.Tagged cell
    ev [tagAt.res,x]; rfl
  · have ne : a ≠ 0x740400#64 := by rintro rfl; revert ha; decide
    ev [tagAt.res,ne,if_false]

theorem crown (hp : s.pc = pc 6) (x : s.getReg .x5 = 0x740000#64)
    (lr : LR s F 3 3 (topH 3) p) :
    ∃ t, Steps signImage s 6 6 t ∧ t.pc = pc 12 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(Reopen.row 3,Reopen.row 3+56)] s t ∧
      Reopen.Saved t p 3 (topH 3) (cell s (Reopen.row 3+40)).toNat := by
  refine ⟨_,symRun_sound crownAt (CodeAt.sub img 6 6 (by decide)) _ hp (by ev [crownAt.res,x]; decide),
    rfl,SymState.regsPreserved rfl _ _,memOne (by decide) fun a ha => ?_,?_⟩
  · ev [crownAt.res,x]
    simp only [if_neg (ha 0x7403f0 (by decide) (by decide)),if_neg (ha 0x7403e0 (by decide) (by decide)),
      if_neg (ha 0x7403d8 (by decide) (by decide)),if_neg (ha 0x7403d0 (by decide) (by decide)),
      if_neg (ha 0x7403c8 (by decide) (by decide)),if_neg (ha 0x7403c0 (by decide) (by decide))]
  · constructor <;> ev [crownAt.res,x,lr.x20,lr.x21,lr.x22,lr.x23,lr.x25,lr.x27,
      Reopen.row,cell,BitVec.ofNat_toNat] <;> rfl
end

structure Fields (s : MachineState) (p : HTPos) (l : Nat) : Prop where
  tree : s.getReg .x13 = W (htTree l p.nat)
  rowPtr : s.getReg .x16 = W (RODATA_LO + 128*l)
  layer : s.getReg .x17 = W l
  leaf : s.getReg .x28 = W (p.leafAt l)

structure Child (s : MachineState) (p : HTPos) (l : Nat) : Prop extends Fields s p l where
  idx : s.getReg .x29 = W (lfN l (p.leafAt l))

abbrev kept := [Reg.x13,.x16,.x17,.x28,.x29]
theorem Child.keep {rs : List Reg} (h : Child s p l) (r : RegsPreserved rs s t)
    (dis : ∀ a ∈ kept, a ∉ rs) : Child t p l :=
  ⟨⟨(r _ (dis _ (by decide))).trans h.tree,(r _ (dis _ (by decide))).trans h.rowPtr,
    (r _ (dis _ (by decide))).trans h.layer,(r _ (dis _ (by decide))).trans h.leaf⟩,
    (r _ (dis _ (by decide))).trans h.idx⟩

section
variable (img : ImageAt)
include img

theorem child (hl : l < 3) (hp : s.pc = pc 12) (lr : LR s F (l+1) (l+1) H gd.pos)
    (env : Env s seed t3 gd) :
    ∃ t, Steps signImage s 12 12 t ∧ t.pc = SG_PC_leaf_pos ∧ t.getReg .x1 = pc 24 ∧
      t.getReg .x10 = W (gd.pos.leafAt l) ∧ t.getReg .x11 = W (htDeep l) ∧
      Fields t gd.pos l ∧ RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have off := (env.mt (l := l+1) (by omega)).off
  have deep := (env.mt (l := l) (by omega)).deep
  have lf := env.gd.leaf l (by omega)
  have pos := env.gd.pos
  have hR : RODATA_LO = 16775792 := rfl
  have e : W (l+1) + 18446744073709551615#64 = W l := by interval_cases l <;> decide
  have u : W (16775792+128*(l+1)) + 18446744073709551488#64 = W (16775792+128*l) := by
    interval_cases l <;> decide
  have a : (W l <<< 3) + 4328#64 = W (4320+(8+8*l)) := by interval_cases l <;> decide
  have de : W (16775792+128*(l+1)+18446744073709551592) = W (16775792+128*l+104) := by interval_cases l <;> decide
  have uu : W (16775792+128*(l+1)+18446744073709551488) = W (16775792+128*l) := by interval_cases l <;> decide
  have b : htBitOffset (l+1) = htBitOffset l + htHeight l := by interval_cases l <;> decide
  have small : htBitOffset (l+1) < 64 := by interval_cases l <;> decide
  have lr27 := lr.x27
  simp only [hR,ADDR_POS,bv_ofNat_add] at off deep lf pos lr27
  refine ⟨_,symRun_sound childAt (CodeAt.sub img 12 12 (by decide)) _ hp ?_,rfl,rfl,?_,?_,
    ⟨?_,?_,?_,?_⟩,SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  all_goals ev [childAt.res,lr.x20,lr27,hR,W,e,u,de,uu,sh3,a,lf,deep,off,pos]
  · interval_cases l <;> decide
  · rw [bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt small,shr_nat _ (lt_trans (posNat_lt gd.pos) (by decide)),b,htTree]

theorem index (hl : l < 3) (hp : s.pc = pc 24) (h : Fields s gd.pos l)
    (env : Env s seed t3 gd) (x : s.getReg .x10 = W (leafIdx l (gd.pos.leafAt l)))
    (y : s.getReg .x11 = W (shallow l (gd.pos.leafAt l))) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = pc 29 ∧ Child t gd.pos l ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have height := (env.mt (l := l) (by omega)).h
  have m := h.rowPtr
  unfold W at m
  rw [← m] at height
  have hh : 9 ≤ htHeight l ∧ htHeight l ≤ 10 := by interval_cases l <;> decide
  have sh := (pos_nums gd.pos (l := l) (by omega)).2.1
  refine ⟨_,symRun_sound indexAt (CodeAt.sub img 24 5 (by decide)) _ hp ?_,rfl,⟨?_,?_⟩,
    SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  · ev [indexAt.res,m]; interval_cases l <;> decide
  · exact ⟨h.tree,h.rowPtr,h.layer,h.leaf⟩
  · ev [indexAt.res,height,x,y,W]
    rw [bv_ofNat_sub (by omega) (by omega),bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt (by omega),
      shlN (a := 1) (by omega) (by rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)),
      bv_ofNat_add,Nat.one_mul]

theorem fields (hl : l < 3) (hp : s.pc = pc 12) (lr : LR s F (l+1) (l+1) H gd.pos)
    (env : Env s seed t3 gd) :
    ∃ t, Steps signImage s 24 24 t ∧ t.pc = pc 29 ∧ Child t gd.pos l ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,z,pu,ra,x,y,h,r,m⟩ := child img hl hp lr env
  obtain ⟨v,q,a,b,pv,r',m'⟩ := leafPos_spec codeAt_SG_leaf_pos u pu l _ (by omega)
    (pos_nums gd.pos (l := l) (by omega)).1 x y
  rw [ra,show pc 24 &&& ~~~1#64 = pc 24 from rfl] at pv
  have eq : ∀ a, v.getMem a = s.getMem a := fun a => (m' a (by simp)).trans (m a)
  have h' : Fields v gd.pos l := ⟨(r' _ (by decide)).trans h.tree,(r' _ (by decide)).trans h.rowPtr,
    (r' _ (by decide)).trans h.layer,(r' _ (by decide)).trans h.leaf⟩
  obtain ⟨t,w,pt,d,rt,mt⟩ := index img hl pv h' (env.same eq) a b
  exact ⟨t,(z.trans q).trans w,pt,d,(r.trans r' (c := callerClob) (fun _ x => x) (by decide)).trans rt
    (fun _ x => x) (fun _ x => x),fun a => (mt a).trans (eq a)⟩
end

/-- The scan chooses the newest saved record, or the next free slot. -/
def Slot (s : MachineState) (p : HTPos) (l i : Nat) (c : PrefixCache) : Prop :=
  match c.wins.lookup (l,htTree l p.nat) with
  | none => i = (wins l c.wins).length
  | some w => i < (wins l c.wins).length ∧ WinAt s l i (htTree l p.nat) w

abbrev flag (s : MachineState) (p : HTPos) (l : Nat) (c : PrefixCache) :=
  s.getReg .x10 = 0#64 ↔ c.wins.lookup (l,htTree l p.nat) = none

section
variable (img : ImageAt)
include img

theorem call (hl : l < 3) (hp : s.pc = pc 29) (h : Child s p l) :
    ∃ t, Steps signImage s 10 10 t ∧ t.getReg .x1 = pc 39 ∧
      Probe.Input t (recordAt l 0) 0x21000 (cell t (Commit.counter l)).toNat (W (htTree l p.nat)) ∧
      t.getReg .x31 = cell s (Commit.counter l) ∧ Child t p l ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have a : W l <<< 3 + 0x740000#64 = W (Commit.counter l) := by interval_cases l <;> decide
  have b : 0x820000#64 + (W l <<< 8) = W (recordAt l 0) := by interval_cases l <;> decide
  have r : RegsPreserved [.x1,.x5,.x6,.x10,.x11,.x12,.x31] s (probeAt.res.toState s) :=
    SymState.regsPreserved rfl _ _
  refine ⟨_,symRun_sound probeAt (CodeAt.sub img 29 10 (by decide)) _ hp ?_,rfl,
    ⟨rfl,?_,?_,rfl,h.tree⟩,?_,h.keep r (by decide),r.mono (by decide),fun _ => rfl⟩
  all_goals ev [probeAt.res,h.layer,sh3,TR.rsh8,W,a,b,cell,Probe.W,BitVec.ofNat_toNat]
  all_goals interval_cases l <;> first | decide | rfl

theorem choose {v : Nat} (hp : s.pc = pc 39) (x11 : s.getReg .x11 = W (recordAt l 0))
    (x12 : s.getReg .x12 = W 0x21000) (x31 : s.getReg .x31 = W v)
    (pick : if s.getReg .x10 = 0#64 then i = v else s.getReg .x14 = W (recordAt l i)) :
    ∃ t k j, k ≤ 3 ∧ j ≤ 6 ∧ Steps signImage s k j t ∧ t.pc = pc 42 ∧
      t.getReg .x14 = W (recordAt l i) ∧ RegsPreserved [.x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have z := symRun_sound testAt (CodeAt.sub img 39 1 (by decide)) s hp trivial
  have r : RegsPreserved [] s (testAt.res.toState s) := SymState.regsPreserved rfl _ _
  split at pick
  next e =>
    subst i
    have q : (testAt.res.toState s).pc = pc 40 := by ev [testAt.res,e]; rfl
    have y := symRun_sound freshAt (CodeAt.sub img 40 2 (by decide)) _ q trivial
    have rt : RegsPreserved [.x14] (testAt.res.toState s) (freshAt.res.toState (testAt.res.toState s)) :=
      SymState.regsPreserved rfl _ _
    refine ⟨_,3,6,le_rfl,le_rfl,z.trans y,rfl,?_,r.trans rt (by decide) (fun _ x => x),fun _ => rfl⟩
    ev [freshAt.res,testAt.res,x31,x11,x12,W,bv_ofNat_mul]
    unfold recordAt base
    congr 1
    omega
  next e =>
    exact ⟨_,1,1,by decide,by decide,z,by ev [testAt.res,bne_iff_ne]; rw [if_pos e],pick,r.mono (by decide),fun _ => rfl⟩

theorem lookup (hl : l < 3) (hp : s.pc = pc 29) (h : Child s p l)
    (st : Commit.Stage s n (l+1) cache) :
    ∃ t k j i, k ≤ 166 ∧ j ≤ 244 ∧ i ≤ n ∧ Steps signImage s k j t ∧ t.pc = pc 42 ∧
      Slot s p l i cache ∧ flag t p l cache ∧ t.getReg .x14 = W (recordAt l i) ∧
      Child t p l ∧ RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,z,ra,inp,cnt,hu,r,m⟩ := call img hl hp h
  have same : MemEqOutside [] s u := fun a _ => m a
  have st' := st.frame same (by simp)
  have size := st.rest l (by omega)
  obtain ⟨v,k,j,hk,hj,y,pv,rv,mv,out⟩ := Probe.lookup_run st'.saved hl (size.trans st.bound)
    (TR.tree_lt p l) inp
  rw [ra,show pc 39 &&& ~~~1#64 = pc 39 from rfl] at pv
  obtain ⟨i,hi,slot,fl,pick⟩ : ∃ i, i ≤ n ∧ Slot s p l i cache ∧ flag v p l cache ∧
      if v.getReg .x10 = 0#64 then i = (wins l cache.wins).length else v.getReg .x14 = W (recordAt l i) := by
    unfold Slot flag
    cases e : cache.wins.lookup (l,htTree l p.nat) with
    | none =>
      rw [e] at out
      exact ⟨_,size,rfl,iff_of_true out.1 rfl,by rw [if_pos out.1]⟩
    | some w =>
      rw [e] at out
      obtain ⟨i,hi,win,num,ptr⟩ := out
      have bound := st.bound
      unfold REJ_CAP at bound
      have ne : v.getReg .x10 ≠ 0#64 := by rw [num]; exact ofNat_ne (by omega) (by decide) (by omega)
      exact ⟨i,by omega,⟨hi,Commit.keepWin hl (by unfold REJ_CAP; omega)
        (rs := []) (fun a _ => (m a).symm) (by simp) win⟩,by simp [ne],by rw [if_neg ne]; exact ptr⟩
  have num : v.getReg .x31 = W (wins l cache.wins).length :=
    (rv _ (by decide)).trans (cnt.trans (st.saved.win l hl).2.1)
  obtain ⟨t,a,b,ha,hb,x,pt,ptr,rt,mt⟩ := choose img pv ((rv _ (by decide)).trans inp.base)
    ((rv _ (by decide)).trans inp.stride) num pick
  exact ⟨t,10+k+a,10+j+b,i,by omega,by omega,hi,(z.trans y).trans x,pt,slot,
    by unfold flag; rw [rt _ (by decide)]; exact fl,ptr,(hu.keep rv (by decide)).keep rt (by decide),
    (r.trans rv (c := callerClob) (fun _ x => x) (by decide)).trans rt (fun _ x => x) (by decide),
    fun d => (mt d).trans ((mv d).trans (m d))⟩
end

structure Ptr (s : MachineState) (p : HTPos) (l i : Nat) : Prop extends Child s p l where
  row : s.getReg .x5 = W (Reopen.row l)
  heapPtr : s.getReg .x6 = W (heap l i)
  digits : s.getReg .x7 = W (recordAt l i + 8)
  first : s.getReg .x15 = W 0x1260

abbrev writes (l : Nat) := [(Reopen.row l,Reopen.row l+56),(Reopen.row (l+1)+40,Reopen.row (l+1)+48)]
abbrev scratch (F : Nat) := [(F+192,F+224)]
abbrev saveCl := [Reg.x5,.x6,.x7,.x15]
section
variable (img : ImageAt)
include img

theorem locate (hl : l < 3) (hp : s.pc = pc 42) (h : Child s p l)
    (ptr : s.getReg .x14 = W (recordAt l i)) :
    ∃ t, Steps signImage s 14 14 t ∧ t.pc = pc 56 ∧ Ptr t p l i ∧
      RegsPreserved saveCl s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have r : RegsPreserved saveCl s (locAt.res.toState s) := SymState.regsPreserved rfl _ _
  refine ⟨_,symRun_sound locAt (CodeAt.sub img 42 14 (by decide)) _ hp trivial,rfl,
    ⟨h.keep r (by decide),?_,?_,?_,rfl⟩,r,fun _ => rfl⟩
  · interval_cases l <;> ev [locAt.res,h.layer] <;> decide
  · have eq : W (heap l i) = W (heap l 0) - W (recordAt l 0) + W (recordAt l i) := by
      unfold heap recordAt base W
      simp only [BitVec.ofNat_add]
      abel
    rw [eq]
    interval_cases l <;> ev [locAt.res,h.layer,ptr] <;> rfl
  · ev [locAt.res,ptr,W]

theorem save (hl : l < 3) (hp : s.pc = pc 56) (h : Ptr s p l i) :
    ∃ t, Steps signImage s 8 8 t ∧ t.pc = pc 64 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      MemEqOutside (writes l) s t ∧ Reopen.Saved t p l (heap l i) 0x1260 ∧
      cell t (Reopen.row (l+1)+40) = W (recordAt l i + 8) := by
  have r : RegsPreserved [] s (saveAt.res.toState s) := SymState.regsPreserved rfl _ _
  refine ⟨_,symRun_sound saveAt (CodeAt.sub img 56 8 (by decide)) _ hp ?_,rfl,
    fun a => r a (by simp),fun a ha => ?_,?_,?_⟩
  · interval_cases l <;> ev [saveAt.res,h.row] <;> decide
  · have ne (j : Nat) (hj : j < 56 ∨ j = 104) : a ≠ W (Reopen.row l+j) := by
      rintro rfl
      unfold writes Reopen.row at ha
      rngat ha
      simp only [W,BitVec.toNat_ofNat] at ha
      omega
    ev [saveAt.res,h.row,W]
    simp only [if_neg (ne 104 (by decide)),if_neg (ne 48 (by decide)),if_neg (ne 40 (by decide)),
      if_neg (ne 32 (by decide)),if_neg (ne 24 (by decide)),if_neg (ne 16 (by decide)),
      if_neg (ne 8 (by decide)),if_neg (show a ≠ BitVec.ofNat 64 (Reopen.row l) from ne 0 (by decide))]
  · constructor <;> interval_cases l <;> ev [saveAt.res,h.row,h.tree,h.leaf,h.idx,h.heapPtr,h.rowPtr,
      h.first,h.layer,W,Reopen.row] <;> rfl
  · interval_cases l <;> ev [saveAt.res,h.row,h.digits,cell,W,Reopen.row] <;> rfl

theorem miss (hp : s.pc = pc 65) (fr : Fr F) (sp : s.getReg .x2 = W F) (h : Child s p l) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = hsP 88 ∧ TR.Target t F l p ∧
      RegsPreserved [] s t ∧ MemEqOutside (scratch F) s t := by
  have b := fr.num
  have f := fr.f8
  refine ⟨_,symRun_sound missAt (CodeAt.sub img 65 4 (by decide)) _ hp ?_,rfl,⟨?_,?_,?_⟩,
    SymState.regsPreserved rfl _ _,memOne (by omega) fun a ha => ?_⟩
  all_goals ev [missAt.res,sp,h.tree,h.leaf,h.rowPtr,W]
  · exact ⟨av8 (by omega) (by omega),av8 (by omega) (by omega),av8 (by omega) (by omega)⟩
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)),if_neg (ofNat_ne (by omega) (by omega) (by omega))]; rfl
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; rfl
  · rfl
  · rw [if_neg (ha _ (by omega) (by omega)),if_neg (ha _ (by omega) (by omega)),if_neg (ha _ (by omega) (by omega))]

theorem hit (hp : s.pc = pc 69) (sp : s.getReg .x2 = W F) (h : Ptr s p l i) :
    ∃ t, Steps signImage s 7 7 t ∧ t.pc = Hit.pc ∧ LR t F l l (heap l i) p ∧
      RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_,symRun_sound hitAt (CodeAt.sub img 69 7 (by decide)) _ hp trivial,rfl,?_,
    SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  constructor <;> ev [hitAt.res,sp,h.tree,h.leaf,h.idx,h.heapPtr,h.rowPtr,h.layer]

end

theorem Ptr.same {i : Nat} (h : Ptr s p l i) (eq : ∀ a, t.getReg a = s.getReg a) : Ptr t p l i :=
  ⟨h.toChild.keep (rs := []) (fun a _ => eq a) (by simp),(eq _).trans h.row,
    (eq _).trans h.heapPtr,(eq _).trans h.digits,(eq _).trans h.first⟩

theorem savedChange {a b : Nat} (h : Reopen.Saved s p l H a)
    (same : ∀ j < 56, j % 8 = 0 → j ≠ 40 → cell t (Reopen.row l+j) = cell s (Reopen.row l+j))
    (arg : cell t (Reopen.row l+40) = W b) :
    Reopen.Saved t p l H b :=
  ⟨(same 0 (by decide) (by decide) (by decide)).trans h.tree,(same 8 (by decide) (by decide) (by decide)).trans h.leaf,
    (same 16 (by decide) (by decide) (by decide)).trans h.idx,(same 24 (by decide) (by decide) (by decide)).trans h.heap,
    (same 32 (by decide) (by decide) (by decide)).trans h.rowPtr,arg,(same 48 (by decide) (by decide) (by decide)).trans h.layer⟩

theorem savedKeep {a : Nat} (h : Reopen.Saved s p l H a)
    (same : ∀ j < 56, cell t (Reopen.row l+j) = cell s (Reopen.row l+j)) :
    Reopen.Saved t p l H a :=
  savedChange h (fun j hj _ _ => same j hj) ((same 40 (by decide)).trans h.args)

section
variable (img : ImageAt)
include img

theorem jump (hp : s.pc = pc 64) (fr : Fr F) (parent : LR s F (l+1) (l+1) H p)
    (cr : s.getReg .x8 = W (auth0Strip (l+1) up).2) (fl : flag s p l cache) (ptr : Ptr s p l i) :
    ∃ t k, k ≤ 8 ∧ Steps signImage s k k t ∧ (∃ h, Hit.Ready t p F l h up cache) ∧
      RegsPreserved allClob s t ∧ MemEqOutside (scratch F) s t := by
  have z := symRun_sound branchAt (CodeAt.sub img 64 1 (by decide)) s hp trivial
  have r : RegsPreserved [] s (branchAt.res.toState s) := SymState.regsPreserved rfl _ _
  have pt := ptr.same (t := branchAt.res.toState s) (fun a => r a (by simp))
  unfold Hit.Ready
  cases e : cache.wins.lookup (l,htTree l p.nat) with
  | none =>
    have pc' : (branchAt.res.toState s).pc = pc 65 := by ev [branchAt.res,fl.mpr e]; rfl
    obtain ⟨t,y,hp',target,rt,mt⟩ := miss img pc' fr ((r _ (by decide)).trans parent.x2) pt.toChild
    have rr := r.trans rt (c := []) (by decide) (by decide)
    exact ⟨t,5,by decide,z.trans y,⟨H,hp',parent.keep (rr.mono (by decide)),target,
      (rr _ (by decide)).trans cr⟩,rr.mono (by decide),mt⟩
  | some w =>
    have ne : s.getReg .x10 ≠ 0#64 := fun v => by have := fl.mp v; rw [e] at this; contradiction
    have pc' : (branchAt.res.toState s).pc = pc 69 := by ev [branchAt.res,bne_iff_ne]; rw [if_pos ne]
    obtain ⟨t,y,hp',lr,rt,mt⟩ := hit img pc' ((r _ (by decide)).trans parent.x2) pt
    exact ⟨t,8,le_rfl,z.trans y,⟨_,hp',lr⟩,r.trans rt (by decide) (fun _ x => x),fun a _ => mt a⟩

theorem prepare {B a : Nat} (hl : l < 3) (fr : Fr F) (hp : s.pc = pc 42)
    (h : Child s p l) (ptr : s.getReg .x14 = W (recordAt l i)) (fl : flag s p l cache)
    (parent : LR s F (l+1) (l+1) H p) (cr : s.getReg .x8 = W (auth0Strip (l+1) up).2)
    (prev : Reopen.Saved s p (l+1) B a) :
    ∃ t k, k ≤ 30 ∧ Steps signImage s k k t ∧ (∃ h, Hit.Ready t p F l h up cache) ∧
      RegsPreserved allClob s t ∧ MemEqOutside (writes l ++ scratch F) s t ∧
      Reopen.Saved t p l (heap l i) 0x1260 ∧ Reopen.Saved t p (l+1) B (recordAt l i+8) := by
  obtain ⟨u,z,pu,d,r,m⟩ := locate img hl hp h ptr
  obtain ⟨v,y,pv,rv,mv,sv,arg⟩ := save img hl pu d
  have rr : RegsPreserved saveCl s v := fun a ha => (rv a).trans (r a ha)
  have f : flag v p l cache := by unfold flag; rw [rr _ (by decide)]; exact fl
  obtain ⟨t,k,hk,x,ready,rt,mt⟩ := jump img pv fr (parent.keep (rr.mono (by decide)))
    ((rr _ (by decide)).trans cr) f (d.same rv)
  have b := fr.num
  have hold : ∀ q < 4, ∀ j < 56, cell t (Reopen.row q+j) = cell v (Reopen.row q+j) := by
    intro q hq j hj
    exact mem_nat mt (by unfold Reopen.row; omega) (by unfold Reopen.row scratch; rng; omega)
  refine ⟨t,14+8+k,by omega,(z.trans y).trans x,ready,rr.trans rt (by decide) (fun _ x => x),
    fun a ha => (mt a (fun b hb => ha b (List.mem_append_right _ hb))).trans
      ((mv a (fun b hb => ha b (List.mem_append_left _ hb))).trans (m a)),
    savedKeep sv (hold _ (by omega)),savedChange prev ?_ ((hold _ (by omega) 40 (by decide)).trans arg)⟩
  intro j hj hj8 ne
  · exact (hold _ (by omega) j hj).trans ((mem_nat mv (by unfold Reopen.row; omega)
      (by unfold writes Reopen.row; rng; omega)).trans (m _))
end

abbrev setupR (l F : Nat) :=
  [(Reopen.row l,Reopen.row (l+2)),(0x740400,0x740408),(F+192,F+224)]

theorem setup_safe (hl : l < 3) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) :
    ∀ a ∈ setupR l F, Free a ∧ Commit.Disjoint a := by
  have b := fr.num
  unfold setupR Reopen.row
  rng
  unfold Free Commit.Disjoint RO_MS
  simp only
  unfold RO_MS at b
  omega

theorem Slot.keep {rs : List (Nat × Nat)} (hl : l < 3) (hi : i ≤ REJ_CAP)
    (h : Slot s p l i cache) (m : MemEqOutside rs s t)
    (safe : ∀ a ∈ rs, Commit.Disjoint a) : Slot t p l i cache := by
  unfold Slot at *
  split at h
  · exact h
  · exact ⟨h.1,Commit.keepWin hl hi m (fun a ha => (safe a ha).2.2) h.2⟩

/-- Only the top descriptor is initialized from the current heap register.
Each other parent already has its selected heap from the preceding probe. -/
def Parent (s : MachineState) (p : HTPos) (l B : Nat) :=
  if l = 2 then B = topH 3 else Reopen.Saved s p (l+1) B 0x1260

section
variable (img : ImageAt)
include img
variable {B : Nat}

theorem init (hl : l < 3) (hp : s.pc = pc 0)
    (lr : LR s F (l+1) (l+1) (topH (l+1)) p) (h : Parent s p l B) :
    ∃ t k, k ≤ 11 ∧ Steps signImage s k k t ∧ t.pc = pc 12 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(Reopen.row (l+1),Reopen.row (l+2)),(0x740400,0x740408)] s t ∧
      Descend.Tagged t (l+1) ∧ ∃ a, Reopen.Saved t p (l+1) B a := by
  obtain ⟨u,z,pu,r,m⟩ := dispatch img hp (by omega) lr.x20
  simp only [Nat.succ_ne_zero,if_false] at pu z
  obtain ⟨v,y,pv,x5,tg,rv,mv⟩ := tag img pu hl ((r _).trans lr.x20)
  have rr : RegsPreserved callerClob s v := fun a ha => (rv a ha).trans (r a)
  have mm : MemEqOutside [(0x740400,0x740408)] s v := fun a ha => (mv a ha).trans (m a)
  unfold Parent at h
  split at h
  next e =>
    subst l B
    rw [if_pos rfl] at pv
    obtain ⟨t,x,pt,rt,mt,sv⟩ := crown img pv x5 (lr.keep (rr.mono (by decide)))
    refine ⟨t,11,le_rfl,(z.trans y).trans x,pt,rr.trans rt (fun _ x => x) (fun _ x => x),
      fun a ha => ?_,?_,_,sv⟩
    · unfold Reopen.row at *
      rngat ha
      exact (mt a (by rng; omega)).trans (mm a (by rng; omega))
    · exact (mem_nat mt (by decide) (by rng; decide)).trans tg
  next e =>
    rw [if_neg e] at pv
    refine ⟨v,5,by decide,z.trans y,pv,rr,fun a ha => mm a (fun b hb => ha b (List.mem_cons_of_mem _ hb)),
      tg,_,savedKeep h ?_⟩
    intro j hj
    exact mem_nat mm (by unfold Reopen.row; omega) (by unfold Reopen.row; rng; omega)

/-- From carry dispatch to a hit or fresh search. The slot number is
retained even on a hit so that repeated keys use the very record found. -/
theorem run (hl : l < 3) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) (hp : s.pc = pc 0)
    (env : Env s seed t3 gd) (stage : Commit.Stage s n (l+1) cache)
    (lr : LR s F (l+1) (l+1) (topH (l+1)) gd.pos)
    (cr : s.getReg .x8 = W (auth0Strip (l+1) up).2) (prev : Parent s gd.pos l B) :
    ∃ t k j i, k ≤ 231 ∧ j ≤ 309 ∧ i ≤ n ∧ Steps signImage s k j t ∧
      RegsPreserved allClob s t ∧ MemEqOutside (setupR l F) s t ∧
      Env t seed t3 gd ∧ Commit.Stage t n (l+1) cache ∧ Descend.Tagged t (l+1) ∧
      (∃ h, Hit.Ready t gd.pos F l h up cache) ∧ Slot t gd.pos l i cache ∧
      Reopen.Saved t gd.pos l (heap l i) 0x1260 ∧ Reopen.Saved t gd.pos (l+1) B (recordAt l i+8) := by
  obtain ⟨u,k,hk,z,pu,r,m,tg,a,sv⟩ := init img hl hp lr prev
  have em := env.frame m (by unfold Reopen.row; rng; unfold Free RO_MS; simp only; omega)
  obtain ⟨v,y,pv,h,rv,mv⟩ := fields img hl pu (lr.keep (r.mono (by decide))) em
  have mv' : MemEqOutside [] u v := fun a _ => mv a
  have st := (stage.frame m (by unfold Reopen.row; rng; unfold Commit.Disjoint; simp only; omega)).frame mv' (by simp)
  obtain ⟨w,d,e,i,hd,he,hi,x,pw,slot,fl,ptr,hw,rw',mw⟩ := lookup img hl pv h st
  have rw0 := (r.trans rv (c := callerClob) (fun _ x => x) (fun _ x => x)).trans rw'
    (c := callerClob) (fun _ x => x) (fun _ x => x)
  have same : ∀ a, w.getMem a = u.getMem a := fun a => (mw a).trans (mv a)
  obtain ⟨t,b,hb,q,ready,rt,mt,sv',prev'⟩ := prepare img hl fr pw hw ptr fl (lr.keep (rw0.mono (by decide)))
    ((rw0 _ (by decide)).trans cr) (savedKeep sv (fun _ _ => same _))
  have mem : MemEqOutside (setupR l F) s t := by
    intro a ha
    unfold setupR Reopen.row at ha
    rngat ha
    simp only [writes, Reopen.row, scratch,List.cons_append,List.nil_append] at mt
    exact (mt a (by rng; omega)).trans ((same a).trans (m a (by unfold Reopen.row; rng; omega)))
  have sf := setup_safe hl fr lo
  have bnd := fr.num
  refine ⟨t,k+24+d+b,k+24+e+b,i,by omega,by omega,hi,((z.trans y).trans x).trans q,
    rw0.trans rt (by decide) (fun _ x => x),mem,env.frame mem (fun a h => (sf a h).1),
    stage.frame mem (fun a h => (sf a h).2),?_,ready,?_,sv',prev'⟩
  · exact (mem_nat mt (by decide) (by simp only [writes, Reopen.row, scratch,List.cons_append,List.nil_append]; rng; omega)).trans ((same _).trans tg)
  · have m' : MemEqOutside (writes l ++ scratch F) v t := fun a ha => (mt a ha).trans (mw a)
    exact slot.keep hl (hi.trans stage.bound) m' (by simp only [writes, Reopen.row, scratch,List.cons_append,List.nil_append]; rng; unfold Commit.Disjoint; simp only; omega)
end

theorem combined {u : MachineState} {r q : List (Nat × Nat)}
    (m : MemEqOutside r s u) (m' : MemEqOutside q u t) : MemEqOutside (r ++ q) s t :=
  fun a ha => (m' a (fun b hb => ha b (List.mem_append_right _ hb))).trans
    (m a (fun b hb => ha b (List.mem_append_left _ hb)))

abbrev selectedR (l i F : Nat) := TR.freshR l F ++ Commit.ranges l i

theorem selectedSafe (hl : l < 3) (hi : i ≤ REJ_CAP) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) :
    ∀ a ∈ selectedR l i F, Free a ∧ (a.2 ≤ 0x740300 ∨ 0x740408 ≤ a.1) := by
  intro a ha
  rcases List.mem_append.mp ha with f|c
  · exact (Descend.fresh_safe hl fr lo a f).2
  · have ext := Commit.extent hl i
    have low : 0x800000 ≤ base i := by unfold base; omega
    have high := (record_room hi).2.2.2.2.2.2
    have len : htL (l+1) ≤ 22 := by interval_cases l <;> decide
    unfold Commit.ranges Commit.counter at c
    simp only [List.mem_cons,List.not_mem_nil,or_false] at c
    rcases c with rfl | rfl | rfl <;> unfold Free RO_MS <;> simp only <;> omega

/-- On a hit, publication does not write the cache. Use the exact slot
returned by the scan even if more than one record has this key. -/
theorem matchSlot {w : Selected} {j : Nat} (hl : l < 3) (hi : i ≤ REJ_CAP)
    (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) (slot : Slot s p l i cache)
    (old : ∀ v, cache.wins.lookup (l,htTree l p.nat) = some v → w = v)
    (win : WinAt t l j (htTree l p.nat) w) (mem : MemEqOutside (selectedR l j F) s t)
    (miss : cache.wins.lookup (l,htTree l p.nat) = none → j = (wins l cache.wins).length)
    (hit : cache.wins.lookup (l,htTree l p.nat) ≠ none → MemEqOutside (TR.freshR l F) s t) :
    WinAt t l i (htTree l p.nat) w ∧ MemEqOutside (selectedR l i F) s t := by
  unfold Slot at slot
  cases e : cache.wins.lookup (l,htTree l p.nat) with
  | none =>
    rw [e] at slot
    have eq : i = j := Eq.trans slot (miss e).symm
    rw [eq]
    exact ⟨win,mem⟩
  | some v =>
    rw [e] at slot
    have same := hit (by rw [e]; simp)
    rw [old v e]
    exact ⟨Commit.keepWin hl hi same (fun a ha => (Descend.fresh_safe hl fr lo a ha).1.2.2) slot.2,
      fun a ha => same a (fun b hb => ha b (List.mem_append_left _ hb))⟩

theorem hold {rs : List (Nat × Nat)} {a : Nat} (hl : l < 4)
    (h : Reopen.Saved s p l H a) (m : MemEqOutside rs s t)
    (safe : ∀ x ∈ rs, x.2 ≤ 0x740300 ∨ 0x740408 ≤ x.1) : Reopen.Saved t p l H a := by
  refine savedKeep h ?_
  intro j hj
  exact mem_nat m (by unfold Reopen.row; omega) (fun x hx => by have := safe x hx; unfold Reopen.row; omega)

section
variable (img : ImageAt)
include img

/-- Execute one complete prefix lookup and selection, through the common
continuation of an active hit or a published new tree. -/
theorem selectLayer {B : Nat} (hl : l < 3) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) (hp : s.pc = pc 0)
    (env : Env s seed t3 gd) (stage : Commit.Stage s n (l+1) cache)
    (lr : LR s F (l+1) (l+1) (topH (l+1)) gd.pos)
    (cr : s.getReg .x8 = W (auth0Strip (l+1) up).2) (prev : Parent s gd.pos l B) :
    SimRun signImage s (signTreeS (againU fullUP) seed gd.pos l up cache)
      (Hit.own l + Hit.blocks l + 41438)
      (fun t o c => RegsPreserved allClob s t ∧ Cost c (Hit.own l + 41438) (Hit.blocks l) ∧
        match o with
        | none => MemEqOutside (setupR l F ++ (TR.freshR l F ++ Failure.changes)) s t ∧
            Descend.Stopped t gd.pos n (l+1) cache
        | some (w,xs,c') => t.pc = 0x4e34#64 ∧ Commit.Stage t n l c' ∧ ActiveAt t l xs ∧
           (∀ ds, SgTop.Fine t3 gd.pos l (openLayer gd.pos l w xs ds)) ∧
           Env t seed t3 gd ∧ Descend.Tagged t (l+1) ∧
           ∃ i, i ≤ n ∧ WinAt t l i (htTree l gd.pos.nat) w ∧
             MemEqOutside (setupR l F ++ selectedR l i F) s t ∧
             Reopen.Saved t gd.pos l (heap l i) 0x1260 ∧
             Reopen.Saved t gd.pos (l+1) B (recordAt l i+8)) := by
  obtain ⟨u,k,j,i,hk,hj,hi,z,r,m,e,st,tg,⟨H,ready⟩,slot,sv,parent⟩ :=
    run img hl fr lo hp env stage lr cr prev
  have y := Descend.layer fr lo hl e st tg ready
  have steps (a : Nat) : k + (a + 22 + 41104) ≤ a + 41438 := by clear * - hk; omega
  have charge (a : Nat) : j + (a + 41129) ≤ a + 41438 := by clear * - hj; omega
  refine srun z (y.conseq le_rfl ?_) (steps _)
  rintro t o c ⟨rt,cost,out⟩ _
  refine ⟨r.trans rt (fun _ x => x) (fun _ x => x),cost_mono (cost_pre cost) (charge _) le_rfl,?_⟩
  rcases o with _|⟨w,xs,c'⟩
  · exact ⟨combined m out.1,out.2⟩
  obtain ⟨pt,stage',act,fine,old,b,_,win,mem,miss,hit⟩ := out
  have bi := hi.trans stage.bound
  obtain ⟨win',mt⟩ := matchSlot hl bi fr lo slot old win mem miss hit
  have sf := selectedSafe hl bi fr lo
  have dis := fun a ha => (sf a ha).2
  exact ⟨pt,stage',act,fine,e.frame mt (fun a ha => (sf a ha).1),
    (mem_nat mt (by decide) fun a ha => by have := dis a ha; omega).trans tg,
    i,hi,win',combined m mt,hold (by omega) sv mt dis,hold (by omega) parent mt dis⟩
end

/-- The carry store is unchanged. The last jump goes to lookup at all
four levels, with the F case dispatched by the first two helper words. -/
abbrev RouteImage := CodeAt signImage (hsP 80) (hsC 80 7 ++ toLookup)
shrincs_block routeCarry := symRun {} (hsC 80 7 ++ toLookup) (hsP 80) 60

theorem storeCarry (img : RouteImage) {s : MachineState} {l : Nat} (hpc : s.pc = hsP 80) (hl : l < 4) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) :
    ∃ t, Steps signImage s 8 8 t ∧ t.pc = pc 0 ∧ t.getReg .x8 = s.getReg .x12 ∧ t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l)) = s.getReg .x10 ∧
      t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l + 8)) = s.getReg .x11 ∧ RegsPreserved [.x5, .x6, .x8] s t ∧ MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16)] s t := by
  have e4 := shlN (a := l) (k := 4) (by decide) (by omega)
  have a0 : l * 2 ^ 4 + 4256 = 0x10a0 + 16 * l := by omega
  have a1 : l * 2 ^ 4 + 4264 = 0x10a0 + 16 * l + 8 := by omega
  refine ⟨_, symRun_sound routeCarry img s hpc ?_, rfl, rfl, ?_, ?_,
    SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [routeCarry.res, h20, sh4, e4, a0, a1, beq_iff_eq]
  · exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact if_pos trivial
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

theorem divide (img : RouteImage) {t : MachineState} {up : Node} (hF : Fr F) (hl : l < 4) (h : LR t F l l (topH l) gd.pos) (henv : Env t seed t3 gd) (hpc : t.pc = hsP 75) (hn : NodeRegs t .x10 .x11 .x12 up)
    (hr : InMerkle up) :
    ∃ u k c, k ≤ 700 ∧ c ≤ 700 ∧ Steps signImage t k c u ∧ u.pc = pc 0 ∧ Sib u gd.pos F l up ∧ u.getReg .x8 = BitVec.ofNat 64 (auth0Strip l up).2 ∧
      RegsPreserved pClob t u ∧ MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16), (F + 168, F + 192)] t u := by
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  obtain ⟨cT0, cT1⟩ := cT_bd hl
  obtain ⟨t1, s1, p1, n1, r1, m1⟩ := b6_run hpc hF.f8 (by omega) h.x2 hn
  have mv : MetaV t1 (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l := (henv.frame m1 (by
    rng; unfold Free; simp only; omega)).mt hl
  obtain ⟨t2, s2, p2, v1, v12, r2, m2⟩ := b6a_run p1 hl ((r1 _ (by decide)).trans h.x27) mv
  obtain ⟨t3, k, c, hk, hc, s3, p3, v10, v11, w12, r3, m3⟩ := S2795.Machine.LeafMathSpecs.divmod128_64_spec codeAt_SG_divmod_128_64 t2 p2 (nodeLo0 up) (nodeLo1 up) (htCarryT l) cT0 cT1
    (by rw [r2 _ (by decide), r1 _ (by decide), hn.1]) (by rw [r2 _ (by decide), r1 _ (by decide), hn.2.1]) v12
  rw [v1, ret_hsP (by decide)] at p3
  rw [node_val hr] at v10 v11 w12
  have R3 : RegsPreserved pClob t t3 := (r1.trans r2 (c := pClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
  obtain ⟨t4, s4, p4, v8, c0, c1, r4, m4⟩ := storeCarry img p3 hl (h.keep R3).x20
  have R : RegsPreserved pClob t t4 := R3.trans r4 (fun _ h => h) (by decide)
  have M : MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16), (F + 168, F + 192)] t t4 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m4 a (by rng; omega), m3, m2, m1 a (by rng; omega)]
  have e16 : ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * l) := by
    rw [show ADDR_CARRY = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]; congr 1; omega
  refine ⟨t4, _, _, ?_, ?_, ((s1.trans s2).trans s3).trans s4, p4, ⟨h.keep R, hr, ?_, ⟨?_, ?_⟩⟩, ?_, R, M⟩
  · omega
  · omega
  · exact node_frame m4 (node_frame (rs := []) (fun a _ => (m3 a).trans (m2 a)) n1 (by omega) (by simp)) (by omega) (by rng; omega)
  · rw [e16, c0, v10]
    apply BitVec.eq_of_toNat_eq; simp [auth0Strip]
  · rw [e16, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, c1, v11]; rfl
  · rw [v8, w12]; rfl

theorem start (img : RouteImage) {s : MachineState} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} {F : Nat}
    (hF : Fr F) (hpc : s.pc = hsP 28) (h2 : s.getReg .x2 = BitVec.ofNat 64 F)
    (h20 : s.getReg .x20 = 3#64) (henv : Env s seed t3 gd) :
    ∃ t k c, k ≤ 750 ∧ c ≤ 750 ∧ Steps signImage s k c t ∧ t.pc = pc 0 ∧
      Sib t gd.pos F 3 (sibling gd.pos 3 t3.pair) ∧
      t.getReg .x8 = BitVec.ofNat 64 (auth0Strip 3 (sibling gd.pos 3 t3.pair)).2 ∧
      RegsPreserved allClob s t ∧ MemEqOutside [(0x10d0,0x10e0),(F+168,F+192)] s t := by
  have hl : 3 < 4 := by decide
  have hlfN := (pos_nums gd.pos hl).1
  obtain ⟨t1, s1, p1, lr1, r1, m1⟩ := start_run hl hpc h2 h20 henv
  have E1 := henv.same m1
  obtain ⟨n1,n2⟩ := sibling_at gd.pos hl E1.top.pair
  change NodeAt t1 (BitVec.ofNat 64 0x50000 + _) _ at n1
  rw [← BitVec.ofNat_add] at n1
  rw [if_pos rfl] at p1
  have n3 : lfN 3 (gd.pos.leafAt 3) < 2048 := lt_of_lt_of_le (lfN_lt 3 hl _ hlfN).1 (by decide)
  obtain ⟨t2, s2, p2, nr, v25, r2, m2⟩ := b3_run p1 n3 lr1.x23 n1
  have lr2 : LR t2 F 3 3 (topH 3) gd.pos := ⟨(r2 _ (by decide)).trans lr1.x2, (r2 _ (by decide)).trans lr1.x20, (r2 _ (by decide)).trans lr1.x21, (r2 _ (by decide)).trans lr1.x22,
      (r2 _ (by decide)).trans lr1.x23, v25, (r2 _ (by decide)).trans lr1.x27⟩
  obtain ⟨u,k,c,hk,hc,s3,p3,sb,v8,r3,m3⟩ := divide img hF hl lr2 (E1.same m2) p2 nr n2
  exact ⟨u,_,_, by omega, by omega, (s1.trans s2).trans s3, p3, sb,v8,
    (r1.trans r2 (c := allClob) (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide),
    fun b hb => (m3 b hb).trans ((m2 b).trans (m1 b))⟩

theorem descend (route : RouteImage) {i : Nat} {w : Selected} (hl : l < 3) (hF : Fr F)
    (hp : s.pc = 0x4e34#64) (sp : s.getReg .x2 = W F) (tag : Descend.Tagged s (l+1))
    (env : Env s seed t3 gd) (hi : i ≤ REJ_CAP)
    (win : WinAt s l i (htTree l gd.pos.nat) w)
    (ptr : cell s (Reopen.row l + 24) = W (heap l i)) :
    ∃ t k j, k ≤ 751 ∧ j ≤ 751 ∧ Steps signImage s k j t ∧
      t.pc = pc 0 ∧ Descend.Tagged t l ∧
      Sib t gd.pos F l (sibling gd.pos l w.pair) ∧
      t.getReg .x8 = W (auth0Strip l (sibling gd.pos l w.pair)).2 ∧ RegsPreserved allClob s t ∧
      MemEqOutside [(0x740400,0x740408),(0x10a0+16*l,0x10a0+16*l+16),(F+168,F+192)] s t :=
  Resume.descendTo _ (fun lr env pc nr mer => divide route hF (by omega) lr env pc nr mer)
    hl hF hp sp tag env hi win ptr


abbrev advanceR (l F : Nat) :=
  [(0x740400,0x740408),(0x10a0+16*l,0x10a0+16*l+16),(F+168,F+192)]

abbrev stepR (l i F : Nat) := (setupR l F ++ selectedR l i F) ++ advanceR l F
abbrev failedR (l F : Nat) := setupR l F ++ (TR.freshR l F ++ Failure.changes)

structure Linked (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest)
    (F n l : Nat) (cache : PrefixCache) (up : Node) : Prop where
  hp : s.pc = pc 0
  env : Env s seed t3 gd
  stage : Commit.Stage s n l cache
  sib : Sib s gd.pos F l up
  cr : s.getReg .x8 = W (auth0Strip l up).2

theorem advanceSafe (hl : l < 3) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) :
    ∀ a ∈ advanceR l F, Free a ∧ Commit.Disjoint a ∧ (a.2 ≤ 0x740300 ∨ 0x740400 ≤ a.1) ∧
      (a.2 ≤ 0x620000 ∨ 0x640000 ≤ a.1) := by
  have b := fr.num
  unfold advanceR
  rng
  unfold Free Commit.Disjoint RO_MS
  unfold RO_MS at b
  simp only
  omega

theorem saveAfter {B a : Nat} {q : Nat} (hl : l < 3) (hq : q < 4) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F)
    (sv : Reopen.Saved s p q B a) (m : MemEqOutside (advanceR l F) s t) :
    Reopen.Saved t p q B a := by
  apply savedKeep sv
  intro j hj
  apply mem_nat m (by unfold Reopen.row; omega)
  intro x hx
  have := (advanceSafe hl fr lo x hx).2.2.1
  unfold Reopen.row
  omega

section
variable (img : ImageAt) (route : RouteImage)
include img route

/-- Select the child, then read the sibling from that selection. Only
after publication can the child's carry be used for the next search. -/
theorem step {B : Nat} (hl : l < 3) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F)
    (h : Linked s seed t3 gd F n (l+1) cache up) (prev : Parent s gd.pos l B) :
    SimRun signImage s (signTreeS (againU fullUP) seed gd.pos l up cache)
      (Hit.own l + Hit.blocks l + 41438 + 751)
      (fun t o c => RegsPreserved allClob s t ∧ Cost c (Hit.own l + 42189) (Hit.blocks l) ∧
        match o with
        | none => MemEqOutside (failedR l F) s t ∧ Descend.Stopped t gd.pos n (l+1) cache
        | some (w,xs,c') => Linked t seed t3 gd F n l c' (sibling gd.pos l w.pair) ∧
           Descend.Tagged t l ∧
           ∃ i, i ≤ n ∧ MemEqOutside (stepR l i F) s t ∧
             Descend.Stored t gd.pos t3 l i 0x1260 w xs ∧
             Reopen.Saved t gd.pos (l+1) B (recordAt l i+8)) := by
  have y := selectLayer img hl fr lo h.hp h.env h.stage h.sib.lr h.cr prev
  rw [← bind_pure (signTreeS (againU fullUP) seed gd.pos l up cache)]
  refine SimRun.bind_flat y ?_
  rintro u o c ⟨r,cost,out⟩ _
  have pay {k j : Nat} (hj : j ≤ 751) :
      Cost (c.add ⟨k,j,0,0⟩) (Hit.own l + 42189) (Hit.blocks l) := by
    refine cost_mono (cost_add cost (cost_st k j)) ?_ le_rfl
    clear * - hj
    omega
  rcases o with _|⟨w,xs,c'⟩
  · exact sdone (Steps.refl u) ⟨r,pay (by decide),out⟩ (by decide)
  obtain ⟨pu,st,act,fine,e,tg,i,hi,win,m,sv,parent⟩ := out
  have bound := hi.trans st.bound
  obtain ⟨t,k,j,hk,hj,z,pt,tag,sib,cr,rt,mt⟩ := descend route hl fr pu
    ((r _ (by decide)).trans h.sib.lr.x2) tg e bound win sv.heap
  have sf := advanceSafe hl fr lo
  have keep := fun a ha => (sf a ha).2.1
  refine sdone z ⟨r.trans rt (fun _ x => x) (fun _ x => x),pay hj,
    ⟨pt,e.frame mt (fun a ha => (sf a ha).1),st.frame mt keep,sib,cr⟩,tag,i,hi,combined m mt,
    ⟨bound,Commit.keepWin hl bound mt (fun a ha => (keep a ha).2.2) win,saveAfter hl (by omega) fr lo sv mt,
      TreeT.Live.preserve hl act ?_,sib.rem,fine⟩,saveAfter hl (by omega) fr lo parent mt⟩ hk
  intro a ha hb
  obtain ⟨low,high,_⟩ := TreeT.Live.bounds hl
  exact mt a (fun x hx => by have := (sf x hx).2.2.2; omega)
end

/-- The scan and publication costs include the multiply penalties. -/
theorem allowance :
    (Hit.own 2 + 42189) + (Hit.own 1 + 42189) + (Hit.own 0 + 42189) +
      (BG_OWN + 78) + 91462 + 27 + 473 + 750 + 4 + 17 + 172000 ≤ attemptOwn ∧
    Hit.blocks 2 + Hit.blocks 1 + Hit.blocks 0 + (BG_BL + 1) + 154 ≤ attemptBlocks := by
  have pay (x y z f a : Nat) (h : (x+41129)+(y+41129)+(z+41129)+(f+76)+91462+3*228+472+175435 ≤ a) :
      (x+42189)+(y+42189)+(z+42189)+(f+78)+91462+27+473+750+4+17+172000 ≤ a := by
    have g (a b c d e g j k m n o : Nat) :
        (x+a)+(y+b)+(z+c)+(f+d)+e+g+j+k+m+n+o =
        (x+y+z+f)+(a+b+c+d+e+g+j+k+m+n+o) := by ac_rfl
    rw [g]
    have h' : (x+y+z+f)+(41129+41129+41129+76+91462+3*228+472+175435) ≤ a := by
      exact le_trans (le_of_eq (by ac_rfl)) h
    exact le_trans (Nat.add_le_add_left (by decide) _) h'
  exact ⟨pay _ _ _ _ _ Descend.allowance.1,Descend.allowance.2⟩

variable {j q a : Nat} {xs : Active} {w : Selected}

/-- A lower selection may append to its own record array, even at the
same numeric index as a saved upper selection. -/
theorem olderWin (hl : l < 3) (hq : q < 3) (lt : l < q) (hi : i ≤ REJ_CAP) (hj : j ≤ REJ_CAP)
    (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) (win : WinAt s q j a w)
    (m : MemEqOutside (stepR l i F) s t) : WinAt t q j a w := by
  obtain ⟨_,_,_,len,low,_,room,_,high,eq⟩ := Commit.layout hq hj
  have ext := Commit.extent hq j
  have hi' := (record_room hj).2.2.2.2.2.2
  have dis : ∀ z ∈ stepR l i F,
      (z.2 ≤ heap q j ∨ heap q j + 64 * 2 ^ htHeight q ≤ z.1) ∧
      (z.2 ≤ recordAt q j ∨ recordAt q j + 184 ≤ z.1) := by
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · rcases List.mem_append.mp h with h|h
      · have := (setup_safe hl fr lo z h).2.2.2
        omega
      · rcases List.mem_append.mp h with h|h
        · have := (Descend.fresh_safe hl fr lo z h).1.2.2
          omega
        · exact Commit.apart hl hq hi hj (.inl (by omega)) z h
    · have := (advanceSafe hl fr lo z h).2.1.2.2
      omega
  refine ⟨win.bound,(mem_nat m (by omega) fun z hz => by have := (dis z hz).2; omega).trans win.key,
    pair_frame (by omega) (by omega) win.pair m (fun z hz => (dis z hz).1),win.size,
    fun c hc => ⟨(win.digit c hc).1,?_⟩⟩
  exact (mem_nat m (by omega) fun z hz => by have := (dis z hz).2; omega).trans (win.digit c hc).2

def Below (z : Nat × Nat) (l : Nat) :=
  (z.2 ≤ 0x620000 ∨ 0x640000 ≤ z.1 ∨ z.2 ≤ activeBase (l+1)) ∧
  (z.2 ≤ 0x10a0+16*(l+1) ∨ 0x10e0 ≤ z.1) ∧
  (z.2 ≤ Reopen.row (l+2) ∨ 0x740400 ≤ z.1)

theorem below (hl : l < 3) (hi : i ≤ REJ_CAP) (_fr : Fr F) (lo : 0xfcfb00+304 ≤ F) :
    ∀ z ∈ stepR l i F, Below z l := by
  obtain ⟨al,ah,_⟩ := TreeT.Live.bounds hl
  obtain ⟨_,_,_,_,low,_,room,_,_,_⟩ := Commit.layout hl hi
  unfold stepR setupR selectedR advanceR
  simp only [TR.freshR,TR.finishR,uMem,List.cons_append,List.nil_append,ADDR_UB,MS_STATE,RETRY_END,
    Commit.ranges,Commit.counter,Reopen.row]
  rng
  unfold Below Reopen.row
  simp only
  omega

theorem olderSaved (hl : l < 3) (hq : q < 4) (lt : l+1 < q) (hi : i ≤ REJ_CAP)
    (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) (sv : Reopen.Saved s p q H a)
    (m : MemEqOutside (stepR l i F) s t) : Reopen.Saved t p q H a := by
  refine savedKeep sv ?_
  intro b hb
  apply mem_nat m (by unfold Reopen.row; omega)
  intro z hz
  have h := (below hl hi fr lo z hz).2.2
  unfold Reopen.row at *
  omega

theorem older {b : Nat} (hl : l < 3) (hq : q < 3) (lt : l < q) (hi : i ≤ REJ_CAP)
    (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) (old : Descend.Stored s p t3 q j a w xs)
    (m : MemEqOutside (stepR l i F) s t) (sv : Reopen.Saved t p q (heap q j) b) :
    Descend.Stored t p t3 q j b w xs := by
  have dis := below hl hi fr lo
  refine ⟨old.bound,olderWin hl hq lt hi old.bound fr lo old.win m,sv,
    TreeT.Live.preserve hq old.active ?_,w2_frame (by omega) m old.carry ?_,old.fine⟩
  · intro addr ha hb
    obtain ⟨al,ah,_⟩ := TreeT.Live.bounds hq
    have le : activeBase (l+1) ≤ activeBase q := by
      interval_cases l <;> interval_cases q <;> first | omega | decide
    exact m addr fun z hz => by have := (dis z hz).1; omega
  · intro z hz
    have := (dis z hz).2.1
    omega

/-- The descent preserves the call frame, path cursor, salt, sparse slots,
and high carry. Publication is bounded by the current attempt number. -/
def area (F n : Nat) : List (Nat × Nat) :=
  [(0x1000,0x1060),(0x1070,0x1090),(0x10a0,0x10d0),(0x1240,0x1310),
   (0x1600,0x1780),(0x1800,0x1fd0),(0x2000,0x3540),(0x3600,0x38d0),
   (0x4000,0x41a0),(0x4500,0x4540),(ADDR_UB,ADDR_UB+0xb8),(0x5c00,0x6328),
   (0x5c200,0x5c600),(0x60000,0x87400),(0xa0000,0xf0000),(0x100000,0x750000),
   (0x800000,base (n+1)),(F-304,F),(F+104,F+152),(F+168,F+224)]

theorem widenStep (hl : l < 3) (hi : i ≤ n)
    (m : MemEqOutside (stepR l i F) s t) : MemEqOutside (area F n) s t := by
  obtain ⟨al,ah,_⟩ := TreeT.Live.bounds hl
  have ext := Commit.extent hl i
  have len : htL (l+1) ≤ 22 := by interval_cases l <;> decide
  have b : base (i+1) ≤ base (n+1) ∧ 0x800000 ≤ base i := by unfold base; omega
  apply m.mono
  intro a ha
  unfold area at ha
  simp only [stepR,setupR,selectedR,advanceR,TR.freshR,TR.finishR,uMem,List.cons_append,
    List.nil_append,ADDR_UB,MS_STATE,RETRY_END,Commit.ranges,Commit.counter,Reopen.row] at ha ⊢
  rngat ha
  omega

theorem widenFail (hl : l < 3) (m : MemEqOutside (failedR l F) s t) :
    MemEqOutside (area F n) s t := by
  obtain ⟨al,ah,_⟩ := TreeT.Live.bounds hl
  apply m.mono
  intro a ha
  unfold area at ha
  simp only [failedR,setupR,TR.freshR,TR.finishR,uMem,List.cons_append,
    List.nil_append,ADDR_UB,MS_STATE,RETRY_END,Failure.changes,Reopen.row] at ha ⊢
  rngat ha
  omega

structure Span (F n : Nat) (s t : MachineState) (c : ExecCost) (A B : Nat) : Prop where
  regs : RegsPreserved allClob s t
  mem : MemEqOutside (area F n) s t
  price : Cost c A B

variable {u : MachineState} {c d : ExecCost} {A B C D : Nat}
theorem Span.trans (x : Span F n s t c A B) (y : Span F n t u d C D) :
    Span F n s u (c.add d) (A+C) (B+D) :=
  ⟨x.regs.trans y.regs (fun _ z => z) (fun _ z => z),
    fun a ha => (y.mem a ha).trans (x.mem a ha),cost_add x.price y.price⟩

theorem Span.extend (x : Span F n s t c A B) (C D : Nat) :
    Span F n s t (c.add ⟨0,0,0,0⟩) (A+C) (B+D) :=
  ⟨x.regs,x.mem,cost_mono (cost_add x.price (cost_st 0 0)) (by omega) (by omega)⟩

structure Chosen where
  w0 : Selected
  w1 : Selected
  w2 : Selected
  a0 : Active
  a1 : Active
  a2 : Active
  cache : PrefixCache

structure AtF (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest)
    (F n : Nat) (x : Chosen) : Prop where
  link : Linked s seed t3 gd F n 0 x.cache (sibling gd.pos 0 x.w0.pair)
  tag : Descend.Tagged s 0
  rows : ∃ i0 i1 i2,
    Descend.Stored s gd.pos t3 0 i0 0x1260 x.w0 x.a0 ∧
    Descend.Stored s gd.pos t3 1 i1 (recordAt 0 i0+8) x.w1 x.a1 ∧
    Descend.Stored s gd.pos t3 2 i2 (recordAt 1 i1+8) x.w2 x.a2 ∧
    Reopen.Saved s gd.pos 3 (topH 3) (recordAt 2 i2+8)

def walk (seed : BitVec 128) (t3 : Scheme.Top) (p : HTPos) (c : PrefixCache) :
    OracleComp HashSpec (PrefixCache ⊕ Chosen) := do
  let some (w2,a2,c2) ← signTreeS (againU fullUP) seed p 2 (sibling p 3 t3.pair) c
    | return .inl (c.mark p 3)
  let some (w1,a1,c1) ← signTreeS (againU fullUP) seed p 1 (sibling p 2 w2.pair) c2
    | return .inl (c2.mark p 2)
  let some (w0,a0,c0) ← signTreeS (againU fullUP) seed p 0 (sibling p 1 w1.pair) c1
    | return .inl (c1.mark p 1)
  return .inr ⟨w0,w1,w2,a0,a1,a2,c0⟩

def own (l : Nat) := Hit.own l + 42189
def fuel (l : Nat) := Hit.own l + Hit.blocks l + 41438 + 751
def walkOwn := own 2 + (own 1 + (own 0 + 0))
def walkBlocks := Hit.blocks 2 + (Hit.blocks 1 + (Hit.blocks 0 + 0))
def walkFuel := fuel 2 + (fuel 1 + (fuel 0 + 0))
def Rejected (s : MachineState) (n : Nat) (c : PrefixCache) :=
  s.pc = hsP 243 ∧ s.getReg .x10 = 0#64 ∧ PrefixAt s (n+1) c

set_option maxHeartbeats 650000 in
/-- Each prefix is charged once. A failed layer exits immediately with
the preceding wins still present. On success all three slots survive. -/
theorem walkRun (img : ImageAt) (route : RouteImage) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F)
    (h : Linked s seed t3 gd F n 3 cache (sibling gd.pos 3 t3.pair)) :
    SimRun signImage s (walk seed t3 gd.pos cache) walkFuel (fun t o c =>
      Span F n s t c walkOwn walkBlocks ∧
      match o with
      | .inl c' => Rejected t n c'
      | .inr x => AtF t seed t3 gd F n x) := by
  unfold walk walkFuel walkOwn walkBlocks
  have two := step img route (B := topH 3) (l := 2) (by decide) fr lo h rfl
  refine SimRun.bind_flat (m₂ := fuel 1 + (fuel 0 + 0)) two ?_
  rintro u o c ⟨r2,cost2,out⟩ _
  rcases o with _|⟨w2,a2,c2⟩
  · have x : Span F n s u c (own 2) (Hit.blocks 2) := ⟨r2,widenFail (by decide) out.1,cost2⟩
    exact sdone (Steps.refl u) ⟨x.extend _ _,out.2⟩ (Nat.zero_le _)
  obtain ⟨hu,_,i2,b2,m2,st2,top⟩ := out
  have x : Span F n s u c (own 2) (Hit.blocks 2) := ⟨r2,widenStep (by decide) b2 m2,cost2⟩
  have one := step img route (B := heap 2 i2) (l := 1) (by decide) fr lo hu st2.saved
  refine SimRun.bind_flat (m₂ := fuel 0 + 0) one ?_
  rintro v o d ⟨r1,cost1,out⟩ _
  rcases o with _|⟨w1,a1,c1⟩
  · have y : Span F n u v d (own 1) (Hit.blocks 1) := ⟨r1,widenFail (by decide) out.1,cost1⟩
    exact sdone (Steps.refl v) ⟨x.trans (y.extend _ _),out.2⟩ (Nat.zero_le _)
  obtain ⟨hv,_,i1,b1,m1,st1,sv2⟩ := out
  have y : Span F n u v d (own 1) (Hit.blocks 1) := ⟨r1,widenStep (by decide) b1 m1,cost1⟩
  have bi1 := b1.trans h.stage.bound
  have st2' := older (by decide) (by decide) (by decide) bi1 fr lo st2 m1 sv2
  have top' := olderSaved (by decide) (by decide) (by decide) bi1 fr lo top m1
  have zero := step img route (B := heap 1 i1) (l := 0) (by decide) fr lo hv st1.saved
  refine SimRun.bind_flat (m₂ := 0) zero ?_
  rintro t o e ⟨r0,cost0,out⟩ _
  rcases o with _|⟨w0,a0,c0⟩
  · have z : Span F n v t e (own 0) (Hit.blocks 0) := ⟨r0,widenFail (by decide) out.1,cost0⟩
    exact sdone (Steps.refl t) ⟨x.trans (y.trans (z.extend 0 0)),out.2⟩ le_rfl
  obtain ⟨ht,tag,i0,b0,m0,st0,sv1⟩ := out
  have z : Span F n v t e (own 0) (Hit.blocks 0) := ⟨r0,widenStep (by decide) b0 m0,cost0⟩
  have bi0 := b0.trans h.stage.bound
  have st1' := older (by decide) (by decide) (by decide) bi0 fr lo st1 m0 sv1
  have sv2' := olderSaved (by decide) (by decide) (by decide) bi0 fr lo st2'.saved m0
  have st2'' := older (by decide) (by decide) (by decide) bi0 fr lo st2' m0 sv2'
  have top'' := olderSaved (by decide) (by decide) (by decide) bi0 fr lo top' m0
  exact sdone (Steps.refl t) ⟨x.trans (y.trans (z.extend 0 0)),
    ⟨ht,tag,i0,i1,i2,st0,st1',st2'',top''⟩⟩ le_rfl


variable {x : Chosen} {r : MRVal}

theorem offerKeep {a : Nat} {xs : Active} {w : Selected} (hl : l < 3)
    (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) (h : Descend.Stored s p t3 l i a w xs)
    (m : MemEqOutside (Offer.offerR F p.uLog) s t) : Descend.Stored t p t3 l i a w xs := by
  have safe := Descend.offer_safe fr lo p
  have ⟨_,_,_,hu,hd,_⟩ := pos_nums p (l := 0) (by decide)
  unfold pEnd at hd
  refine ⟨h.bound,Commit.keepWin hl h.bound m (fun a ha => (safe a ha).1.2.2) h.win,
    hold (by omega) h.saved m (fun a ha => (safe a ha).2.2),TreeT.Live.preserve hl h.active ?_,
    w2_frame (by omega) m h.carry ?_,h.fine⟩
  · intro a ha hb
    have := TreeT.Live.bounds hl
    exact m a (by unfold Offer.offerR slotA mnodeA ADDR_UB MS_STATE; rng; omega)
  · unfold Offer.offerR slotA mnodeA ADDR_UB MS_STATE
    rng
    omega

def topRem (s : MachineState) (p : HTPos) (t3 : Scheme.Top) :=
  W2At s (ADDR_CARRY + W (16*(3+1))) (auth0Strip 3 (sibling p 3 t3.pair)).1

structure Inputs (s : MachineState) (p : HTPos) (t3 : Scheme.Top) (F : Nat) : Prop where
  pt : PT s F (laySlot p 0)
  top : SparseCacheAt s t3
  rem : topRem s p t3

theorem Inputs.keep (fr : Fr F) (lo : 0xfcfb00+304 ≤ F) (hn : n ≤ REJ_CAP)
    (h : Inputs s p t3 F) (m : MemEqOutside (area F n) s t) : Inputs t p t3 F := by
  have b := fr.num
  have hi := (record_room hn).2.2.2.2.2.2
  refine ⟨h.pt.frame m (by omega) ?_, h.top.frame ?_,
    w2_frame (l := 3) (by decide) m h.rem ?_⟩
  · unfold area ADDR_UB; rng; omega
  · rintro a ⟨ha,hb⟩
    exact m a (by unfold area ADDR_UB; rng; omega)
  · unfold area ADDR_UB; rng; omega

theorem widenOffer (p : HTPos)
    (m : MemEqOutside (Offer.offerR F p.uLog ++ Failure.changes) s t) :
    MemEqOutside (area F n) s t := by
  have ⟨_,_,_,hu,hd,_⟩ := pos_nums p (l := 0) (by decide)
  unfold pEnd at hd
  apply m.mono
  intro a ha
  unfold area at ha
  simp only [Offer.offerR,slotA,mnodeA,Failure.changes,List.cons_append,List.nil_append,ADDR_UB,MS_STATE] at ha ⊢
  rngat ha
  omega

theorem offer (img : ImageAt) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F)
    (h : AtF s seed t3 gd F n x) :
    SimRun signImage s (ftsOfferU (againU fullUP) seed gd (sibling gd.pos 0 x.w0.pair))
      (2 + (BG_OWN + BG_BL + 54 + 22))
      (fun t o c => Span F n s t c (BG_OWN+78) (BG_BL+1) ∧
        match o with
        | none => Rejected t n (x.cache.mark gd.pos 0)
        | some (f,ds) => MemEqOutside (Offer.offerR F gd.pos.uLog) s t ∧
          t.pc = Reopen.entry 0 ∧ FtsInMem t gd f ∧ Got t 0 0 ds ∧ SgTop.FtsFine gd.pos.uLog f) := by
  have a := h.link
  obtain ⟨u,z,pu,r,m⟩ := dispatch img (l := 0) a.hp (by decide) a.sib.lr.x20
  have same : MemEqOutside [] s u := fun a _ => m a
  have lr := a.sib.lr.keep (t := u) (fun d _ => r d)
  have st := a.stage.frame same (by simp)
  have run := Descend.offer (up := sibling gd.pos 0 x.w0.pair) fr lo pu (a.env.same m) lr
    ((r _).trans a.cr) st ((m _).trans h.tag)
  refine srun (k := 2) (cyc := 2) z (run.conseq le_rfl ?_) le_rfl
  rintro t o c ⟨rt,cost,out⟩ _
  have pay : Cost ((ExecCost.mk 2 2 0 0).add c) (BG_OWN+78) (BG_BL+1) :=
    cost_mono (cost_pre cost) (by decide) le_rfl
  have regs : RegsPreserved allClob s t := fun a ha => (rt a ha).trans (r a)
  rcases o with _|⟨f,ds⟩
  · exact ⟨⟨regs,widenOffer gd.pos (fun a ha => (out.1 a ha).trans (m a)),pay⟩,out.2⟩
  have mem : MemEqOutside (Offer.offerR F gd.pos.uLog) s t := fun a ha => (out.1 a ha).trans (m a)
  exact ⟨⟨regs,widenOffer gd.pos (fun a ha => mem a fun b hb => ha b (List.mem_append_left _ hb)),pay⟩,
    mem,out.2⟩

def after (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (r : MRVal) (x : Chosen) :
    OracleComp HashSpec (PrefixCache ⊕ Sig) := do
  let some (f,ds) ← ftsOfferU (againU fullUP) seed gd (sibling gd.pos 0 x.w0.pair)
    | return .inl (x.cache.mark gd.pos 0)
  let o ← signTopM seed t3 gd.pos x.w2.word
  return .inr (encodeSig (mkSig r gd.pos f (Reopen.layers gd.pos x.w0 x.w1 x.w2 x.a0 x.a1 x.a2 ds o)))

def core (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (r : MRVal) (cache : PrefixCache) :
    OracleComp HashSpec (PrefixCache ⊕ Sig) := do
  match ← walk seed t3 gd.pos cache with
  | .inl c => return .inl c
  | .inr x => after seed t3 gd r x

theorem attempt_eq :
    signAttemptS searchP (againU fullUP) seed t3 r gd cache =
      if cache.failed gd.pos then pure (.inl cache) else core seed t3 gd r cache := by
  simp only [signAttemptS,core,walk,bind_assoc]
  split
  · rfl
  · congr 1
    funext a
    rcases a with _|⟨w2,a2,c2⟩
    · simp
    simp only [bind_assoc]
    congr 1
    funext b
    rcases b with _|⟨w1,a1,c1⟩
    · simp
    simp only [bind_assoc]
    congr 1
    funext d
    rcases d with _|⟨w0,a0,c0⟩ <;> simp only [pure_bind]; rfl

def finalArea (F n : Nat) := (F+160,F+168) :: area F n
structure Result (s t : MachineState) (F n : Nat) (t3 : Scheme.Top) (gd : GoodDigest)
    (r : MRVal) (out : PrefixCache ⊕ Sig) (c : ExecCost) (A B : Nat) : Prop where
  regs : RegsPreserved allClob s t
  mem : MemEqOutside (finalArea F n) s t
  cost : Cost c A B
  branch : match out with
    | .inl cache => Rejected t n cache
    | .inr sig => t.pc = hsP 242 ∧
        ∃ f o, SgTop.FtsFine gd.pos.uLog f ∧ (∀ l < 4, SgTop.Fine t3 gd.pos l (o l)) ∧
          FtsInMem t gd f ∧ (∀ l < 4, LayerInMem t gd.pos l (o l)) ∧
          sig = encodeSig (mkSig r gd.pos f o)

theorem finalFrame (m : MemEqOutside (area F n) s t) : MemEqOutside (finalArea F n) s t :=
  fun a ha => m a (fun b hb => ha b (List.mem_cons_of_mem _ hb))

theorem openFrame (p : HTPos) (m : MemEqOutside (Reopen.writes p 0 F) s t) :
    MemEqOutside (finalArea F n) s t := by
  apply m.mono
  intro a ha
  have b := rgn p (l := 0) (by decide)
  unfold finalArea area at ha
  unfold Reopen.writes
  rngat ha
  simp only [slotA,mnodeA,htChainOff] at b ⊢
  omega

def afterFuel := (2 + (BG_OWN + BG_BL + 54 + 22)) + (91462 + 0)
def afterOwn := BG_OWN+78+(91462+0)
def afterBlocks := BG_BL+1+(154+0)

theorem afterRun (img : ImageAt) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F)
    (h : AtF s seed t3 gd F n x) (inp : Inputs s gd.pos t3 F) :
    SimRun signImage s (after seed t3 gd r x) afterFuel (fun t o c =>
      Result s t F n t3 gd r o c afterOwn afterBlocks) := by
  unfold after afterFuel afterOwn afterBlocks
  refine SimRun.bind_flat (m₂ := 91462+0) (offer img fr lo h) ?_
  rintro u o c ⟨span,out⟩ _
  rcases o with _|⟨f,ds⟩
  · exact sdone (Steps.refl u) ⟨span.regs,finalFrame span.mem,(span.extend (91462+0) (154+0)).price,out⟩
      (Nat.zero_le _)
  obtain ⟨m,pu,fm,got,fine⟩ := out
  obtain ⟨i0,i1,i2,h0,h1,h2,sv⟩ := h.rows
  have sf := Descend.offer_safe fr lo gd.pos
  have e := h.link.env.frame m (fun a ha => (sf a ha).2.1)
  have sp := (span.regs _ (by decide)).trans h.link.sib.lr.x2
  have io := inp.keep fr lo h.link.stage.bound span.mem
  have run := Descend.reopen fr lo pu sp io.pt e io.top
    (offerKeep (by decide) fr lo h0 m) (offerKeep (by decide) fr lo h1 m) (offerKeep (by decide) fr lo h2 m)
    (hold (by decide) sv m (fun a ha => (sf a ha).2.2)) io.rem fm got
  refine SimRun.bind_flat (m₂ := 0) run ?_
  rintro t o d ⟨pt,hf,layers,ho,rt,mt,pay⟩ _
  have mem := openFrame (n := n) gd.pos mt
  exact sdone (Steps.refl t) ⟨span.regs.trans rt (fun _ x => x) (fun _ x => x),
    fun a ha => (mem a ha).trans (finalFrame span.mem a ha),cost_add span.price (cost_add pay (cost_st 0 0)),
    pt,f,Reopen.layers gd.pos x.w0 x.w1 x.w2 x.a0 x.a1 x.a2 ds o,fine,ho,hf,layers,rfl⟩ le_rfl

theorem coreRun (img : ImageAt) (route : RouteImage) (fr : Fr F) (lo : 0xfcfb00+304 ≤ F)
    (h : Linked s seed t3 gd F n 3 cache (sibling gd.pos 3 t3.pair))
    (inp : Inputs s gd.pos t3 F) :
    SimRun signImage s (core seed t3 gd r cache) (walkFuel+afterFuel)
      (fun t o c => Result s t F n t3 gd r o c (walkOwn+afterOwn) (walkBlocks+afterBlocks)) := by
  unfold core
  refine SimRun.bind_flat (m₂ := afterFuel) (walkRun img route fr lo h) ?_
  rintro u o c ⟨span,out⟩ _
  rcases o with c'|x
  · exact sdone (Steps.refl u) ⟨span.regs,finalFrame span.mem,(span.extend afterOwn afterBlocks).price,out⟩
      (Nat.zero_le _)
  refine (afterRun (r := r) (x := x) img fr lo out (inp.keep fr lo h.stage.bound span.mem)).conseq le_rfl ?_
  rintro t o d ⟨rt,mt,price,br⟩ _
  exact ⟨span.regs.trans rt (fun _ x => x) (fun _ x => x),
    fun a ha => (mt a ha).trans (finalFrame span.mem a ha),cost_add span.price price,br⟩

theorem room :
    1250 + (walkOwn+afterOwn) + 21 ≤ attemptOwn ∧ walkBlocks+afterBlocks ≤ attemptBlocks ∧
    1100 + (walkFuel+afterFuel) + 80021 ≤ attemptOwn + attemptBlocks + 80000 := by
  have sum (x y z f a b d g A B : Nat)
      (h : (x+42189)+(y+42189)+(z+42189)+(f+78)+91462+27+473+750+4+17+172000 ≤ A ∧
        a+b+d+(g+1)+154 ≤ B) :
      1250 + ((x+42189+((y+42189)+(z+42189+0)))+(f+78+(91462+0))) + 21 ≤ A ∧
      a+(b+(d+0))+(g+1+(154+0)) ≤ B ∧
      1100 + ((x+a+41438+751+(y+b+41438+751+(z+d+41438+751+0)))+
        ((2+(f+g+54+22))+(91462+0))) + 80021 ≤ A+B+80000 := by
    have pay : (x+y+z+f)+(42189+42189+42189+78+91462+27+473+750+4+17+172000) ≤ A :=
      le_trans (le_of_eq (by ac_rfl)) h.1
    have blk : (a+b+d+g)+(1+154) ≤ B :=
      le_trans (le_of_eq (by ac_rfl)) h.2
    refine ⟨?_,?_,?_⟩
    · simp only [Nat.add_zero]
      exact le_trans (b := (x+y+z+f)+(1250+42189+42189+42189+78+91462+21))
        (le_of_eq (by ac_rfl)) (le_trans (Nat.add_le_add_left (by decide) _) pay)
    · simp only [Nat.add_zero]
      exact le_trans (le_of_eq (by ac_rfl)) blk
    · simp only [Nat.add_zero]
      have m := Nat.add_le_add_right (Nat.add_le_add pay blk) 80000
      refine le_trans ?_ m
      have regroup (i j k v : Nat) : i+j+(k+v)+80000 = (i+k)+(j+v+80000) := by ac_rfl
      conv => rhs; rw [regroup]
      exact le_trans (b := (x+y+z+f+(a+b+d+g))+
        (1100+41438+751+41438+751+42189+2+54+22+91462+80021))
        (le_of_eq (by ac_rfl)) (by apply Nat.add_le_add_left; decide)
  exact sum _ _ _ _ _ _ _ _ _ _ allowance

variable {s0 : MachineState}

def callerR (s : MachineState) (n : Nat) :=
  [(80, 2856), (0x1000, 0x1060), (0x1070, 0x1090), (0x10a0, 0x10e0),
        (0x1240, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780), (0x1800, 0x1fd0),
        (0x2000, 0x3540), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x4500, 0x4540),
        (ADDR_UB, ADDR_UB + 0xb8), (0x5c00, 0x6328), (0x5c200, 0x5c600),
        (0x60000, 0x87400), (0xa0000, 0xf0000), (0x100000, 0x750000),
        (0x800000, Retry.base (n + 1)), stk s 640]

def Post (s : MachineState) (n : Nat) (t : MachineState) (out : PrefixCache ⊕ Sig) (c : ExecCost) :=
  Ret s t callerClob (callerR s n) ∧
  match out with
  | .inl cache' => t.getReg .x10 = 0#64 ∧ Retry.PrefixAt t (n + 1) cache' ∧ Cost c attemptOwn attemptBlocks
  | .inr sig => t.getReg .x10 = 1#64 ∧ readBuffer t 80 S_BYTES = sig ∧ Cost c (attemptOwn + 80000) attemptBlocks

structure Frame (s0 s : MachineState) (F n : Nat) : Prop where
  fr : Fr F
  lo : 0xfcfb00+304 ≤ F
  hn : n ≤ REJ_CAP
  initial : s0.getReg .x2 = W (F+224)
  sp : s.getReg .x2 = W F
  saved : Sv s0 s F
  regs : RegsPreserved (.x2::allClob) s0 s
  mem : MemEqOutside (callerR s0 n) s0 s

theorem Frame.extend {rs : List (Nat × Nat)} (h : Frame s0 s F n)
    (r : RegsPreserved allClob s t) (m : MemEqOutside rs s t)
    (sv : ∀ a ∈ rs, a.2 ≤ F ∨ F+104 ≤ a.1)
    (inc : MemEqOutside (callerR s0 n) s t) : Frame s0 t F n := by
  refine ⟨h.fr,h.lo,h.hn,h.initial,(r _ (by decide)).trans h.sp,?_,
    h.regs.trans r (fun _ x => x) (by decide),fun a ha => (inc a ha).trans (h.mem a ha)⟩
  intro i hi
  have b := h.fr.num
  exact (mem_nat m (by omega) (fun a ha => by have := sv a ha; omega)).trans (h.saved i hi)

theorem Frame.restore (h : Frame s0 s F n) (hp : s.pc = hsP 243) :
    ∃ t, Steps signImage s 17 17 t ∧ Ret s0 t callerClob (callerR s0 n) ∧
      t.getReg .x10 = s.getReg .x10 ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t,z,pc,flag,rg,mem⟩ := exitSpec s0 s F h.fr hp h.initial h.sp h.saved h.regs
  exact ⟨t,z,⟨pc,rg,fun a ha => (mem a).trans (h.mem a ha)⟩,flag,mem⟩

theorem Frame.safe (h : Frame s0 s F n) :
    ∀ a ∈ callerR s0 n, Free a ∧ (a.2 ≤ 0x1060 ∨ 0x1070 ≤ a.1) ∧
      (a.2 ≤ 0x1090 ∨ 0x10a0 ≤ a.1) := by
  have b := h.fr.num
  have hi := (record_room h.hn).2.2.2.2.2.2
  have bound : F+224 < 2^64 := by omega
  have ro : 0xfd0000 ≤ RO_MS := by decide
  unfold callerR
  simp only [stk,h.initial,W,bv_ofNat_toNat_of_lt bound,ADDR_UB,Free]
  rng
  all_goals omega

theorem Frame.env (h : Frame s0 s F n) (e : Env s0 seed t3 gd) : Env s seed t3 gd :=
  e.frame h.mem (fun a ha => (h.safe a ha).1)

theorem Frame.core (h : Frame s0 s F n) (reg : RegsPreserved allClob s t)
    (m : MemEqOutside (finalArea F n) s t) : Frame s0 t F n := by
  have b := h.fr.num
  have hi := (record_room h.hn).2.2.2.2.2.2
  have lo := h.lo
  have bound : F+224 < 2^64 := by omega
  apply h.extend reg m
  · unfold finalArea area ADDR_UB; rng; omega
  · apply m.mono
    intro a ha
    unfold callerR at ha
    simp only [stk,h.initial,W,bv_ofNat_toNat_of_lt bound] at ha
    unfold finalArea area
    rngat ha
    omega

theorem screenRun (ret : Return.ImageAt) (hp : s.pc = SG_PC_ht_sign)
    (env : Env s seed t3 gd) (top : SparseCacheAt s t3) (stack : StackSign s 640)
    (hi : (s.getReg .x2).toNat ≤ RO_MS) (hn : n ≤ REJ_CAP) (pref : PrefixAt s n cache) :
    ∃ t F k j, k ≤ 350 ∧ j ≤ 500 ∧ Steps signImage s k j t ∧ Frame s t F n ∧
      PT t F (laySlot gd.pos 0) ∧ SparseCacheAt t t3 ∧ Commit.Stage t n 3 cache ∧
      if cache.failed gd.pos then t.pc = hsP 243 ∧ t.getReg .x10 = 0#64
      else t.pc = hsP 28 ∧ t.getReg .x20 = 3#64 := by
  let F := (s.getReg .x2).toNat - 224
  have b := stack.2
  have eq : (s.getReg .x2).toNat = F+224 := by unfold F; omega
  have ini : s.getReg .x2 = W (F+224) := by rw [← eq,W,BitVec.ofNat_toNat]; simp
  have low : 0xfcfb00+304 ≤ F := by omega
  have fr : Fr F := ⟨by have := stack.1.1; omega,by have := stack.1.2.1; omega,by omega⟩
  have a := fr.num
  obtain ⟨u,z,pu,sp,sv,pt,rg,m⟩ := TR.beforeScreen hp fr.f8 (by omega) ini
    (SgTop.uLog_le gd.pos).2 env.gd.uLog (by omega)
  have e := env.frame m (by unfold Free; rng; omega)
  have pr := Commit.frame pref m (by unfold Commit.Disjoint; rng; omega)
  obtain ⟨t,k,j,hk,hj,y,r,mt,st,out⟩ := Return.enter ret pu e.gd hn pr
  have mem : MemEqOutside [(F,F+168)] s t := fun v hv => (mt v).trans (m v hv)
  refine ⟨t,F,_,_,by show 27+k ≤ 350; omega,by show 27+j ≤ 500; omega,z.trans y,
    ⟨fr,low,hn,ini,(r _ (by decide)).trans sp,fun i h => (mt _).trans (sv i h),
    rg.trans r (by decide) (by decide),?_⟩,(mt _).trans pt,top.frame ?_,st,out⟩
  · apply mem.mono
    intro w hw
    unfold callerR at hw
    simp only [stk,eq] at hw
    rngat hw
    omega
  · rintro w ⟨h1,h2⟩
    exact mem w (by rng; omega)

theorem startRun (route : RouteImage) (h : Frame s0 s F n) (env : Env s0 seed t3 gd)
    (pt : PT s F (laySlot gd.pos 0)) (top : SparseCacheAt s t3) (st : Commit.Stage s n 3 cache)
    (hp : s.pc = hsP 28) (tag : s.getReg .x20 = 3#64) :
    ∃ t k j, k ≤ 750 ∧ j ≤ 750 ∧ Steps signImage s k j t ∧ Frame s0 t F n ∧
      Linked t seed t3 gd F n 3 cache (sibling gd.pos 3 t3.pair) ∧ Inputs t gd.pos t3 F := by
  obtain ⟨t,k,j,hk,hj,z,pc,sib,cr,rg,m⟩ := start route h.fr hp h.sp tag (h.env env)
  have b := h.fr.num
  have low := h.lo
  have bound : F+224 < 2^64 := by omega
  have frame := h.extend rg m (by rng; omega) (by
    apply m.mono
    intro a ha
    unfold callerR at ha
    simp only [stk,h.initial,W,bv_ofNat_toNat_of_lt bound] at ha
    rngat ha
    omega)
  refine ⟨t,k,j,hk,hj,z,frame,⟨pc,frame.env env,st.frame m ?_,sib,cr⟩,
    pt.frame m (by omega) (by rng; omega),top.frame ?_,sib.rem⟩
  · unfold Commit.Disjoint; rng; omega
  · rintro a ⟨h1,h2⟩
    exact m a (by rng; omega)

theorem Frame.reject (h : Frame s0 s F n) (bad : Rejected s n cache) :
    ∃ t, Steps signImage s 17 17 t ∧ Ret s0 t callerClob (callerR s0 n) ∧
      t.getReg .x10 = 0#64 ∧ PrefixAt t (n+1) cache := by
  obtain ⟨t,z,ret,flag,mem⟩ := h.restore bad.1
  exact ⟨t,z,ret,flag.trans bad.2.1,Commit.frame (rs := []) bad.2.2
    (fun a _ => mem a) (by simp)⟩

end ShrincsGolfCandidate.S2769.Machine.Retry.Lookup

/-! ### Hybrid VM (`ColdSteps` / `TopRun`) lift of Retry Failure, Screen, Descend, Publish, Resume, Return, Lookup, and `htSign_top` -/

namespace ShrincsGolfCandidate.S2769.Machine.Retry.Hyb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2795.Machine
open HtS FtsOwn

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

private abbrev W := BitVec.ofNat 64

local macro "evs" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval,
    Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, bv_ofNat_add, BitVec.add_zero, and_true, $ts,*])

private theorem topRun_inv {g : MachineState} {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : α → Prop}
    (hr : TopRun g ideal m P) (hq : PathInv Q ideal) :
    TopRun g ideal m (fun t a c => P t a c ∧ Q a) :=
  fun h hm => ((hr h hm).inv hq).conseq le_rfl (fun _ _ _ ⟨⟨g', hm', hp⟩, hq'⟩ _ => ⟨g', hm', hp, hq'⟩)

private theorem topRun_cold_done {s t : MachineState} {k cyc m : Nat} {α : Type} {a : α}
    {P : MachineState → α → ExecCost → Prop}
    (hcs : ColdSteps s k cyc t) (hm : 21 * k ≤ m)
    (hP : ∀ c : ExecCost, c.steps ≤ 21 * k → c.cycles ≤ 20 * k + cyc → c.blocks = 0 → c.calls = 0 → P t a c) :
    TopRun s (pure a) m P :=
  (TopRun.of_cold_steps_val hcs a).conseq hm fun _ _ c ⟨rfl, rfl, h1, h2, h3, h4⟩ _ => hP c h1 h2 h3 h4

private theorem cost_add_cold {c c0 : ExecCost} {K B k cyc K' : Nat}
    (hc : Cost c K B) (hc0c : c0.cycles ≤ 20 * k + cyc) (hc0b : c0.blocks = 0)
    (hK : 20 * k + cyc + K ≤ K') : Cost (c0.add c) K' B := by
  obtain ⟨hca, hcb⟩ := hc
  simp only [Cost, ExecCost.add, hc0b, Nat.zero_add] at *
  exact ⟨by omega, hcb⟩

private theorem cost_post_cold {c : ExecCost} {K B hk hc K' : Nat}
    (h : Cost c K B) (hcle : hc ≤ K' - K) (hK : K ≤ K') :
    Cost (c.add ⟨hk, hc, 0, 0⟩) K' B := by
  obtain ⟨ha, hb⟩ := h
  simp only [Cost, ExecCost.add, Nat.add_zero] at *
  exact ⟨by omega, hb⟩

/-! #### 1. Cold `Failure` (`fail_mark_run_cold`) -/

section ColdFailure
open Failure

variable {s t : MachineState} {p : HTPos} {l n a i : Nat} {c : PrefixCache}

private theorem fail_initial_cold {gd : GoodDigest} (hl : l < 4) (hp : s.pc = hsP 122) (hd : DigestInMem s gd)
    (level : cell s 0x740400 = W l) :
    ∃ u, ColdSteps s 7 7 u ∧ u.pc = (if l < 2 then Failure.pc 6 else Failure.pc 20) ∧
      u.getReg .x10 = W l ∧ u.getReg .x11 = W gd.pos.nat ∧ u.getReg .x5 = 0x740000#64 ∧
      u.getReg .x7 = 2#64 ∧ RegsPreserved callerClob s u ∧ ∀ b, u.getMem b = s.getMem b := by
  have j := symRun_cold_sound Failure.jump Failure.installed.jump s hp trivial (by decide) (by decide)
  have jp : (Failure.jump.res.toState s).pc = Failure.pc 0 := rfl
  have z := symRun_cold_sound Failure.start (CodeAt.sub Failure.installed.code 0 6 (by decide)) _ jp
    (by evs [Failure.start.res]) (by decide) (by decide)
  have pu : (Failure.start.res.toState (Failure.jump.res.toState s)).pc = if l < 2 then Failure.pc 6 else Failure.pc 20 := by
    change s.getMem 0x740400#64 = _ at level
    interval_cases l <;> evs [Failure.start.res, Failure.jump.res, level] <;> rfl
  exact ⟨_, j.trans z, pu, level, hd.pos, rfl, rfl,
    fun r hr => by cases r <;> first | rfl | exact absurd (by decide) hr, fun _ => rfl⟩

private theorem fail_choose_cold {gd : GoodDigest} (hl : l < 4) (hp : s.pc = hsP 122) (hd : DigestInMem s gd)
    (level : cell s 0x740400 = W l) :
    ∃ t k, k ≤ 11 ∧ ColdSteps s k k t ∧ Failure.Args t gd.pos l ∧
      RegsPreserved callerClob s t ∧ ∀ y, t.getMem y = s.getMem y := by
  obtain ⟨u, Z, pu, u10, u11, u5, u7, R, M⟩ := fail_initial_cold hl hp hd level
  have pos := posNat_lt gd.pos
  have kt := Failure.keys gd.pos
  by_cases e : l < 2
  · rw [if_pos e] at pu
    have y := symRun_cold_sound Failure.low (CodeAt.sub Failure.installed.code 6 1 (by decide)) _ pu trivial (by decide) (by decide)
    have py : (Failure.low.res.toState u).pc = if l = 0 then Failure.pc 10 else Failure.pc 7 := by
      interval_cases l <;> evs [Failure.low.res, u10] <;> rfl
    interval_cases l
    · have b := symRun_cold_sound Failure.l0 (CodeAt.sub Failure.installed.code 10 2 (by decide)) _ (show _ = Failure.pc 10 from py) trivial (by decide) (by decide)
      exact ⟨_, 10, by decide, (Z.trans y).trans b, ⟨u11, by rw [if_pos e]; exact ⟨rfl, by evs [Failure.l0.res, Failure.low.res, u5]; rfl, by evs [Failure.l0.res, Failure.low.res, u5]; rfl⟩⟩,
        fun r hr => by rw [← R _ hr]; cases r <;> first | rfl | exact absurd (by decide) hr, M⟩
    · have b := symRun_cold_sound Failure.l1 (CodeAt.sub Failure.installed.code 7 3 (by decide)) _ (show _ = Failure.pc 7 from py) trivial (by decide) (by decide)
      refine ⟨_, 11, le_rfl, (Z.trans y).trans b, ⟨?_, ?_⟩, ?_, M⟩
      · evs [Failure.l1.res, Failure.low.res, u11, W, show (9#64 : Word).toNat % 64 = 9 from rfl]
        rw [shr_nat _ (by omega)]
        simp only [Failure.key, if_pos, if_neg, if_false, show (1:Nat) ≠ 0 by decide, htTree, show htBitOffset 0 + htHeight 0 = 9 from rfl]
      · rw [if_pos e]; refine ⟨rfl, u5, ?_⟩; evs [Failure.l1.res, Failure.low.res, u5]; rfl
      · intro r hr; rw [← R _ hr]; cases r <;> first | rfl | exact absurd (by decide) hr
  · rw [if_neg e] at pu
    have y := symRun_cold_sound Failure.high (CodeAt.sub Failure.installed.code 20 1 (by decide)) _ pu trivial (by decide) (by decide)
    have py : (Failure.high.res.toState u).pc = if l = 2 then Failure.pc 24 else Failure.pc 21 := by
      interval_cases l <;> evs [Failure.high.res, u10, u7] <;> rfl
    interval_cases l
    · have b := symRun_cold_sound Failure.l2 (CodeAt.sub Failure.installed.code 24 2 (by decide)) _ (show _ = Failure.pc 24 from py) trivial (by decide) (by decide)
      refine ⟨_, 10, by decide, (Z.trans y).trans b, ⟨?_, by rw [if_neg e]; exact ⟨rfl, rfl⟩⟩, ?_, M⟩
      · evs [Failure.l2.res, Failure.high.res, u11, W, show (19#64 : Word).toNat % 64 = 19 from rfl]
        rw [shr_nat _ (by omega), kt.2.1]
      · intro r hr; rw [← R _ hr]; cases r <;> first | rfl | exact absurd (by decide) hr
    · have b := symRun_cold_sound Failure.l3 (CodeAt.sub Failure.installed.code 21 3 (by decide)) _ (show _ = Failure.pc 21 from py) trivial (by decide) (by decide)
      refine ⟨_, 11, le_rfl, (Z.trans y).trans b, ⟨?_, by rw [if_neg e]; exact ⟨rfl, rfl⟩⟩, ?_, M⟩
      · evs [Failure.l3.res, Failure.high.res, u11, W, show (28#64 : Word).toNat % 64 = 28 from rfl]
        rw [shr_nat _ (by omega), kt.1]
      · intro r hr; rw [← R _ hr]; cases r <;> first | rfl | exact absurd (by decide) hr

private theorem fail_leave_cold (hp : s.pc = Failure.pc 18) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = hsP 243 ∧ t.getReg .x10 = 0#64 ∧
      RegsPreserved callerClob s t ∧ ∀ y, t.getMem y = s.getMem y :=
  ⟨_, symRun_cold_sound Failure.back (CodeAt.sub Failure.installed.code 18 2 (by decide)) _ hp trivial (by decide) (by decide),
    rfl, rfl, SymState.regsPreserved rfl _ _, fun _ => rfl⟩

private theorem fail_append_cold {b v : Nat} (hp : s.pc = Failure.pc 12) (x5 : s.getReg .x5 = W b)
    (x11 : s.getReg .x11 = W v) (x12 : s.getReg .x12 = W a)
    (hb : b = 0x740000 ∨ b = 0x740008) (ha : a = 0x740100 ∨ a = 0x740200)
    (hn : i ≤ REJ_CAP) (num : cell s (b+24) = W i) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = Failure.pc 18 ∧ RegsPreserved callerClob s t ∧
      cell t (b+24) = W (i+1) ∧ cell t (a+8*i) = W v ∧
      MemEqOutside [(b+24, b+32), (a+8*i, a+8*i+8)] s t := by
  unfold REJ_CAP at hn
  have hvm : VM_LO = 0xfd0000 := rfl
  have ne : W (a+8*i) ≠ W (b+24) := ofNat_ne (by omega) (by omega) (by omega)
  unfold cell W at num
  have shift : BitVec.ofNat 64 i <<< 3 = W (8*i) := by rw [shl_nat, Nat.mul_comm]; rfl
  refine ⟨_, symRun_cold_sound Failure.push (CodeAt.sub Failure.installed.code 12 6 (by decide)) _ hp ?_ (by decide) (by decide),
    rfl, SymState.regsPreserved rfl _ _, ?_, ?_, fun y hy => ?_⟩
  all_goals evs [Failure.push.res, x5, x11, x12, cell, W, num, sh3, shift, Nat.add_zero]
  · exact ⟨accN0_safe_lo (by omega) (by omega), accN0_safe_lo (by omega) (by omega)⟩
  · rw [if_pos trivial]
  · rw [if_neg ne, if_pos trivial]
  · rngat hy
    have e : y ≠ W (b+24) := by rintro rfl; rw [W, bv_ofNat_toNat_of_lt (by omega)] at hy; omega
    have f : y ≠ W (a+8*i) := by rintro rfl; rw [W, bv_ofNat_toNat_of_lt (by omega)] at hy; omega
    rw [if_neg e, if_neg f]

private theorem fail_ban_cold {v : Nat} (hp : s.pc = Failure.pc 26) (x11 : s.getReg .x11 = W v)
    (x12 : s.getReg .x12 = W a) (ha : a = 0x60000 ∨ a = 0x61000) (hv : v < 2^18) :
    ∃ t, ColdSteps s 9 9 t ∧ t.pc = Failure.pc 18 ∧ RegsPreserved callerClob s t ∧
      cell t (a+8*(v/64)) = (cell s (a+8*(v/64)) ||| (1#64 <<< (v%64))) ∧
      MemEqOutside [(a+8*(v/64), a+8*(v/64)+8)] s t := by
  have hvm : VM_LO = 0xfd0000 := rfl
  have h : (BitVec.ofNat 64 v >>> 6) <<< 3 = BitVec.ofNat 64 (8*(v/64)) := by
    rw [shr_nat _ (by omega), shl_nat, Nat.mul_comm]; rfl
  refine ⟨_, symRun_cold_sound Failure.setBit (CodeAt.sub Failure.installed.code 26 9 (by decide)) _ hp ?_ (by decide) (by decide),
    rfl, SymState.regsPreserved rfl _ _, ?_, Open3.memOne (by omega) fun y hy => ?_⟩
  all_goals evs [Failure.setBit.res, x11, x12, W, cell, sh3, show (6#64 : Word).toNat % 64 = 6 from rfl,
    h, bv_ofNat_toNat_of_lt (n := v) (by omega), Nat.add_zero, show 8*(v/64)+a = a+8*(v/64) by omega]
  · exact accN0_safe_lo (by omega) (by omega)
  · rw [if_pos trivial]
  · rw [if_neg (hy _ le_rfl (by omega))]

theorem fail_mark_run_cold {level : Nat} {gd : GoodDigest} (h : Commit.Stage s n level c)
    (hl : l < 4) (hp : s.pc = hsP 122) (hd : DigestInMem s gd) (tag : cell s 0x740400 = W l) :
    ∃ t k, k ≤ 22 ∧ ColdSteps s k k t ∧ t.pc = hsP 243 ∧ t.getReg .x10 = 0#64 ∧
      RegsPreserved callerClob s t ∧ MemEqOutside Failure.changes s t ∧
      PrefixAt t (n+1) (c.mark gd.pos l) := by
  obtain ⟨u, i, hi, z, ready, r, m⟩ := fail_choose_cold hl hp hd tag
  have hu := h.frame (rs := []) (t := u) (fun a _ => m a) (by simp)
  obtain ⟨v, j, hj, y, pv, r', m', saved⟩ : ∃ v j, j ≤ 9 ∧ ColdSteps u j j v ∧ v.pc = Failure.pc 18 ∧
      RegsPreserved callerClob u v ∧ MemEqOutside Failure.changes u v ∧ PrefixAt v (n+1) (c.mark gd.pos l) := by
    obtain ⟨x11, cond⟩ := ready
    by_cases e : l < 2
    · rw [if_pos e] at cond
      obtain ⟨hpu, x5, x12⟩ := cond
      let idx := if l = 0 then c.bad0.length else c.bad1.length
      have le : idx ≤ n := by unfold idx; split; exact hu.zero; exact hu.one
      have eq : Failure.count l - 24 + 24 = Failure.count l := Nat.sub_add_cancel (by unfold Failure.count; split <;> decide)
      have num : cell u (Failure.count l - 24 + 24) = W idx := by
        rw [eq]; unfold idx Failure.count; split; exact hu.saved.b0.2.1; exact hu.saved.b1.2.1
      obtain ⟨v, y, pv, rv, cnt, val, mv⟩ := fail_append_cold hpu x5 x11 x12
        (by unfold Failure.count; split <;> decide) (by unfold Failure.arr; split <;> decide) (le.trans hu.bound) num
      rw [eq] at cnt mv
      rw [show Failure.count l - 24 + 32 = Failure.count l + 8 by omega] at mv
      exact ⟨v, 6, by decide, y, pv, rv, Failure.addBad hu e rfl cnt val mv⟩
    · rw [if_neg e] at cond
      have kv : Failure.key gd.pos l < 2^18 := by obtain ⟨_, _, a, b⟩ := Failure.keys gd.pos; interval_cases l <;> omega
      obtain ⟨v, y, pv, rv, val, mv⟩ := fail_ban_cold cond.1 x11 cond.2 (by unfold Failure.bits; split <;> decide) kv
      exact ⟨v, 9, le_rfl, y, pv, rv, Failure.addBit hu.saved (by omega) hl val mv⟩
  obtain ⟨t, x, pt, x10, r'', m''⟩ := fail_leave_cold pv
  have rr := r.trans r' (c := callerClob) (fun _ x => x) (fun _ x => x)
  exact ⟨t, _, by omega, (z.trans y).trans x, pt, x10, rr.trans r'' (fun _ x => x) (fun _ x => x),
    fun a ha => (m'' a).trans ((m' a ha).trans (m a)),
    Commit.frame (rs := []) saved (fun a _ => m'' a) (by simp)⟩

end ColdFailure

/-! #### 2. Cold `Screen` (`screen_run_cold`) -/

section ColdScreen

variable {s t : MachineState} {p : HTPos} {n : Nat} {c : PrefixCache}

private theorem screen_bad1_cold (hp : s.pc = Screen.pc 0) (pos : cell s 0x10e0 = W p.nat) :
    ∃ t, ColdSteps s 8 8 t ∧ t.getReg .x1 = Screen.pc 8 ∧
      Probe.Input t 0x740100 8 (cell t 0x740018).toNat (W (htTree 0 p.nat)) ∧ Screen.Next t ∧
      RegsPreserved Screen.cl s t ∧ ∀ y, t.getMem y = s.getMem y := by
  refine ⟨_, symRun_cold_sound Screen.first (CodeAt.sub Screen.installed 0 8 (by decide)) _ hp
    (by evs [Screen.first.res]) (by decide) (by decide),
    rfl, ⟨rfl, ?_, rfl, rfl, ?_⟩, ⟨rfl, rfl, rfl⟩, SymState.regsPreserved rfl _ _, fun _ => rfl⟩
  · simp only [Probe.W, BitVec.ofNat_toNat]; rfl
  · change s.getMem 0x10e0#64 = _ at pos
    evs [Screen.first.res, pos, W, Probe.W, show (9#64 : Word).toNat % 64 = 9 from rfl]
    rw [shr_nat _ (lt_trans (posNat_lt p) (by decide)), htTree, show htBitOffset 0 + htHeight 0 = 9 from rfl]

private theorem screen_bad0_cold (hp : s.pc = Screen.pc 9) (ready : Screen.Next s) (pos : cell s 0x10e0 = W p.nat) :
    ∃ t, ColdSteps s 4 4 t ∧ t.getReg .x1 = Screen.pc 13 ∧
      Probe.Input t 0x740200 8 (cell t 0x740020).toNat (W p.nat) ∧
      RegsPreserved Screen.cl s t ∧ ∀ y, t.getMem y = s.getMem y := by
  refine ⟨_, symRun_cold_sound Screen.second (CodeAt.sub Screen.installed 9 4 (by decide)) _ hp ?_ (by decide) (by decide),
    rfl, ⟨rfl, ?_, ?_, ready.a12, ?_⟩, SymState.regsPreserved rfl _ _, fun _ => rfl⟩
  all_goals evs [Screen.second.res, ready.a5, ready.a6, cell, W, Probe.W, BitVec.ofNat_toNat]
  all_goals first | rfl | exact pos | decide

private theorem screen_branch_cold {j : Nat} (hj : j = 8 ∨ j = 13) (hp : s.pc = Screen.pc j) {v : Bool}
    (hit : s.getReg .x10 ≠ 0#64 ↔ v = true) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = (if v then Screen.pc 16 else Screen.pc (j+1)) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ y, t.getMem y = s.getMem y := by
  rcases hj with rfl | rfl
  · refine ⟨_, symRun_cold_sound Screen.check1 (CodeAt.sub Screen.installed 8 1 (by decide)) _ hp trivial (by decide) (by decide),
      ?_, fun r => by cases r <;> rfl, fun _ => rfl⟩
    evs [Screen.check1.res, bne_iff_ne, hit]
  · refine ⟨_, symRun_cold_sound Screen.check0 (CodeAt.sub Screen.installed 13 1 (by decide)) _ hp trivial (by decide) (by decide),
      ?_, fun r => by cases r <;> rfl, fun _ => rfl⟩
    evs [Screen.check0.res, bne_iff_ne, hit]

private theorem screen_finish_cold {v : Bool} (hp : s.pc = if v then Screen.pc 16 else Screen.pc 14) :
    ∃ t, ColdSteps s 2 2 t ∧ RegsPreserved Screen.cl s t ∧ (∀ y, t.getMem y = s.getMem y) ∧
      if v then t.pc = hsP 243 ∧ t.getReg .x10 = 0#64 else t.pc = hsP 28 ∧ t.getReg .x20 = 3#64 := by
  cases v
  · exact ⟨_, symRun_cold_sound Screen.enter (CodeAt.sub Screen.installed 14 2 (by decide)) _ hp trivial (by decide) (by decide),
      SymState.regsPreserved rfl _ _, fun _ => rfl, ⟨rfl, rfl⟩⟩
  · exact ⟨_, symRun_cold_sound Screen.skip (CodeAt.sub Screen.installed 16 2 (by decide)) _ hp trivial (by decide) (by decide),
      SymState.regsPreserved rfl _ _, fun _ => rfl, ⟨rfl, rfl⟩⟩

private theorem screen_last_cold (hp : s.pc = Screen.pc 9) (ready : Screen.Next s) (pos : cell s 0x10e0 = W p.nat)
    (hn : n ≤ REJ_CAP) (h : PrefixAt s n c) :
    ∃ t k j, k ≤ 160 ∧ j ≤ 235 ∧ ColdSteps s k j t ∧
      RegsPreserved Screen.cl s t ∧ (∀ y, t.getMem y = s.getMem y) ∧
      if c.bad0.contains p.nat then t.pc = hsP 243 ∧ t.getReg .x10 = 0#64
      else t.pc = hsP 28 ∧ t.getReg .x20 = 3#64 := by
  obtain ⟨u, z, x1, inp, r, m⟩ := screen_bad0_cold hp ready pos
  have hc := Commit.frame (rs := []) (t := u) h (fun a _ => m a) (by simp)
  obtain ⟨v, k, j, hk, hj, y, pv, r', m', test⟩ := Probe.bad_run_cold (lt_trans (posNat_lt p) (by decide)) (.inr rfl)
    (hc.b0.1.trans hn) hc.b0.2.1 hc.b0.2.2 inp
  rw [x1, show Screen.pc 13 &&& ~~~1#64 = Screen.pc 13 from rfl] at pv
  obtain ⟨w, b, pw, rb, mb⟩ := screen_branch_cold (.inr rfl) pv test
  obtain ⟨t, x, pt, mt, hout⟩ := screen_finish_cold (v := c.bad0.contains p.nat) pw
  have rr := r.trans r' (c := Screen.cl) (fun _ x => x) (by decide)
  have rw' : RegsPreserved Screen.cl s w := fun a ha => (rb a).trans (rr a ha)
  exact ⟨t, 4+k+1+2, 4+j+1+2, by omega, by omega, ((z.trans y).trans b).trans x,
    rw'.trans pt (fun _ x => x) (fun _ x => x),
    fun a => (mt a).trans ((mb a).trans ((m' a).trans (m a))), hout⟩

theorem screen_run_cold {gd : GoodDigest} (hp : s.pc = Screen.pc 0) (hd : DigestInMem s gd)
    (hn : n ≤ REJ_CAP) (h : PrefixAt s n c) :
    ∃ t k j, k ≤ 322 ∧ j ≤ 472 ∧ ColdSteps s k j t ∧
      RegsPreserved Screen.cl s t ∧ (∀ y, t.getMem y = s.getMem y) ∧
      Commit.Stage t n 3 c ∧
      if c.failed gd.pos then t.pc = hsP 243 ∧ t.getReg .x10 = 0#64
      else t.pc = hsP 28 ∧ t.getReg .x20 = 3#64 := by
  obtain ⟨u, z, x1, inp, ready, r, m⟩ := screen_bad1_cold (p := gd.pos) hp hd.pos
  have hc := Commit.frame (rs := []) (t := u) h (fun a _ => m a) (by simp)
  obtain ⟨v, k, j, hk, hj, y, pv, r', m', test⟩ := Probe.bad_run_cold (TR.tree_lt gd.pos 0) (.inl rfl)
    (hc.b1.1.trans hn) hc.b1.2.1 hc.b1.2.2 inp
  rw [x1, show Screen.pc 8 &&& ~~~1#64 = Screen.pc 8 from rfl] at pv
  obtain ⟨w, b, pw, rb, mb⟩ := screen_branch_cold (.inl rfl) pv test
  have rr := r.trans r' (c := Screen.cl) (fun _ x => x) (by decide)
  have rw' : RegsPreserved Screen.cl s w := fun a ha => (rb a).trans (rr a ha)
  have mw : ∀ a, w.getMem a = s.getMem a := fun a => (mb a).trans ((m' a).trans (m a))
  have sw : ColdSteps s (8+k+1) (8+j+1) w := (z.trans y).trans b
  have hw := Commit.frame (rs := []) (t := w) h (fun a _ => mw a) (by simp)
  unfold PrefixCache.failed
  cases e : c.bad1.contains (htTree 0 gd.pos.nat) <;> rw [e] at pw
  · have nw : Screen.Next w := ⟨(rb _).trans ((r' _ (by decide)).trans ready.a5),
      (rb _).trans ((r' _ (by decide)).trans ready.a6), (rb _).trans ((r' _ (by decide)).trans ready.a12)⟩
    obtain ⟨t, i, d, hi, hd', x, rt, mt, out⟩ := screen_last_cold (p := gd.pos) pw nw ((mw _).trans hd.pos) hn hw
    exact ⟨t, 8+k+1+i, 8+j+1+d, by omega, by omega, sw.trans x,
      rw'.trans rt (fun _ x => x) (fun _ x => x), fun a => (mt a).trans (mw a),
      (Commit.beginStage hn hw).frame (rs := []) (fun a _ => mt a) (by simp), by simpa using out⟩
  · obtain ⟨t, x, rt, mt, out⟩ := screen_finish_cold (v := true) pw
    exact ⟨t, 8+k+1+2, 8+j+1+2, by omega, by omega, sw.trans x,
      rw'.trans rt (fun _ x => x) (fun _ x => x), fun a => (mt a).trans (mw a),
      (Commit.beginStage hn hw).frame (rs := []) (fun a _ => mt a) (by simp), by simpa using out⟩

end ColdScreen

/-! #### 3. Cold `Descend.route`, `Descend.fail`, and `Publish.finish` -/

section ColdPublish

variable {s t : MachineState} {seed : BitVec 128} {gd : GoodDigest} {t3 : Scheme.Top}
variable {p : HTPos} {F n l i tree : Nat} {cache : PrefixCache} {w : Selected} {xs : Active}

private theorem descend_route_cold (hl : l < 4) (hp : s.pc = hsP 207) (tag : cell s 0x740400 = W l) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = (if l = 0 then hsP 153 else hsP 210) ∧
      t.getReg .x5 = 0x740000#64 ∧ t.getReg .x6 = W l ∧
      RegsPreserved callerClob s t ∧ ∀ y, t.getMem y = s.getMem y := by
  refine ⟨_, symRun_cold_sound Descend.selectReturn Descend.installedReturn s hp
    (by evs [Descend.selectReturn.res]) (by decide) (by decide),
    ?_, rfl, tag, SymState.regsPreserved rfl _ _, fun _ => rfl⟩
  change s.getMem 0x740400#64 = _ at tag
  interval_cases l <;> evs [Descend.selectReturn.res, tag] <;> rfl

private theorem descend_fail_cold {rs : List (Nat × Nat)} {u : MachineState}
    (hl : l < 4) (hp : u.pc = hsP 122)
    (env : Env u seed t3 gd) (stage : Commit.Stage u n l cache) (tag : Descend.Tagged u l)
    (r : RegsPreserved allClob s u) (m : MemEqOutside rs s u) :
    ∃ t k, k ≤ 22 ∧ ColdSteps u k k t ∧ RegsPreserved allClob s t ∧
      MemEqOutside (rs ++ Failure.changes) s t ∧ Descend.Stopped t gd.pos n l cache := by
  obtain ⟨t, k, hk, z, pt, x10, r', m', hc⟩ := fail_mark_run_cold stage hl hp env.gd tag
  refine ⟨t, k, hk, z, r.trans r' (fun _ x => x) (by decide), ?_, pt, x10, hc⟩
  intro y hy
  exact (m' y (fun a ha => hy a (List.mem_append_right _ ha))).trans
    (m y (fun a ha => hy a (List.mem_append_left _ ha)))

private theorem publish_prepare_cold (hl : l < 3) (hF : Fr F) (hFlo : VM_HI ≤ F)
    (hp : s.pc = hsP 210) (sp : s.getReg .x2 = W F)
    (x5 : s.getReg .x5 = 0x740000#64) (x6 : s.getReg .x6 = W (l+1))
    (count : cell s (Commit.counter l) = W i) (key : cell s (F+192) = W tree) :
    ∃ t, ColdSteps s 17 20 t ∧ Publish.Inputs t l i tree ∧
      RegsPreserved callerClob s t ∧ ∀ y, t.getMem y = s.getMem y := by
  have z := symRun_cold_sound Publish.jump Publish.installed.jump s hp trivial (by decide) (by decide)
  have jp : (Publish.jump.res.toState s).pc = Publish.pc 0 := rfl
  have sub : W (l+1) + 18446744073709551615#64 = W l := by
    rw [W, BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 from rfl, BitVec.add_zero]
  have addr : W l <<< 3 + 0x740000#64 = W (Commit.counter l) := by
    rw [W, shl_nat, bv_ofNat_add]; unfold Commit.counter; congr 1; omega
  have mult : W 0x21000 * W i + 0x800000#64 = W (base i) := by
    rw [W, bv_ofNat_mul, bv_ofNat_add]; unfold base; congr 1; omega
  have recEq : W 0x21000 * W i + 0x820000#64 + (W l <<< 8) = W (recordAt l i) := by
    unfold W; rw [shl_nat, bv_ofNat_mul, bv_ofNat_add, bv_ofNat_add]; unfold recordAt base; congr 1; omega
  have top := hF.num
  have al := hF.f8
  have hvm : VM_LO = 0xfd0000 := rfl
  unfold cell W at count key
  refine ⟨_, z.trans (symRun_cold_sound Publish.init (CodeAt.sub Publish.installed.body 0 16 (by decide)) _ jp ?_ (by decide) (by decide)),
    ⟨rfl, ?_, rfl, ?_, ?_, ?_, rfl, ?_, ?_⟩, ?_, fun _ => rfl⟩
  all_goals try evs [Publish.init.res, Publish.jump.res, sp, x5, x6, W, sub, sh3, addr, count, key, mult, recEq,
    show (8#64 : Word).toNat % 64 = 8 from rfl, Nat.add_zero]
  · exact ⟨accN0_safe_hi (by omega) (by omega) (by omega),
           accN0_safe_lo (by unfold Commit.counter; omega) (by unfold Commit.counter; omega)⟩
  · have a : RegsPreserved callerClob s (Publish.jump.res.toState s) := SymState.regsPreserved rfl _ _
    have b : RegsPreserved callerClob (Publish.jump.res.toState s) (Publish.init.res.toState (Publish.jump.res.toState s)) := SymState.regsPreserved rfl _ _
    exact a.trans b (fun _ x => x) (fun _ x => x)

private theorem publish_limits_cold (hl : l < 3) (a : Publish.Inputs s l i tree) :
    ∃ t k, k ≤ 7 ∧ ColdSteps s k k t ∧ t.pc = Publish.pc 28 ∧ t.getReg .x7 = W (Publish.offset l) ∧
      t.getReg .x12 = W (Commit.heapEnd l) ∧ t.getReg .x15 = W (Commit.digitEnd l) ∧
      RegsPreserved Publish.temp s t ∧ ∀ y, t.getMem y = s.getMem y := by
  have z := symRun_cold_sound Publish.start (CodeAt.sub Publish.installed.body 16 1 (by decide)) _ a.here trivial (by decide) (by decide)
  have pz : (Publish.start.res.toState s).pc = if l = 0 then Publish.pc 25 else Publish.pc 17 := by
    interval_cases l <;> evs [Publish.start.res, a.layer] <;> rfl
  by_cases e : l = 0
  · subst l
    have y := symRun_cold_sound Publish.zero (CodeAt.sub Publish.installed.body 25 1 (by decide)) _ (show _ = Publish.pc 25 from pz) trivial (by decide) (by decide)
    have x := symRun_cold_sound Publish.even (CodeAt.sub Publish.installed.body 26 2 (by decide)) (Publish.zero.res.toState (Publish.start.res.toState s)) rfl trivial (by decide) (by decide)
    refine ⟨_, 4, by decide, (z.trans y).trans x, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
    · evs [Publish.even.res, Publish.zero.res, Publish.start.res, a.buf]; rfl
    · intro r hr; cases r <;> first | exact absurd (by decide) hr | rfl
  rw [if_neg e] at pz
  have y := symRun_cold_sound Publish.one (CodeAt.sub Publish.installed.body 17 2 (by decide)) _ pz trivial (by decide) (by decide)
  have py : (Publish.one.res.toState (Publish.start.res.toState s)).pc = if l = 1 then Publish.pc 19 else Publish.pc 23 := by
    interval_cases l <;> evs [Publish.one.res, Publish.start.res, a.layer] <;> rfl
  have hpos : 1 ≤ l := by omega
  interval_cases l
  · have x := symRun_cold_sound Publish.odd (CodeAt.sub Publish.installed.body 19 4 (by decide)) _ (show _ = Publish.pc 19 from py) trivial (by decide) (by decide)
    refine ⟨_, 7, le_rfl, (z.trans y).trans x, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
    · evs [Publish.odd.res, Publish.one.res, Publish.start.res, a.buf]; rfl
    · intro r hr; cases r <;> first | exact absurd (by decide) hr | rfl
  · have x := symRun_cold_sound Publish.two (CodeAt.sub Publish.installed.body 23 2 (by decide)) _ (show _ = Publish.pc 23 from py) trivial (by decide) (by decide)
    have w := symRun_cold_sound Publish.even (CodeAt.sub Publish.installed.body 26 2 (by decide))
      (Publish.two.res.toState (Publish.one.res.toState (Publish.start.res.toState s))) rfl trivial (by decide) (by decide)
    refine ⟨_, 7, le_rfl, ((z.trans y).trans x).trans w, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
    · evs [Publish.even.res, Publish.two.res, Publish.one.res, Publish.start.res, a.buf]; rfl
    · intro r hr; cases r <;> first | exact absurd (by decide) hr | rfl

private theorem publish_invoke_cold (hl : l < 3) (a : Publish.Inputs s l i tree) :
    ∃ t k, k ≤ 9 ∧ ColdSteps s k k t ∧ Commit.Args t l i tree ∧ t.getReg .x1 = Publish.pc 30 ∧
      RegsPreserved callerClob s t ∧ ∀ y, t.getMem y = s.getMem y := by
  obtain ⟨u, k, hk, z, pu, u7, u12, u15, r, m⟩ := publish_limits_cold hl a
  have y := symRun_cold_sound Publish.call (CodeAt.sub Publish.installed.body 28 2 (by decide)) _ pu trivial (by decide) (by decide)
  have r' : RegsPreserved callerClob u (Publish.call.res.toState u) := SymState.regsPreserved rfl _ _
  refine ⟨_, k+2, by omega, z.trans y, ⟨rfl, (r _ (by decide)).trans a.src, ?_, u12,
    (r _ (by decide)).trans a.record, (r _ (by decide)).trans a.key, u15,
    (r _ (by decide)).trans a.addr, (r _ (by decide)).trans a.cnt⟩, rfl,
    r.trans r' (by decide) (fun _ x => x), m⟩
  have u11 := (r .x11 (by decide)).trans a.dst
  evs [Publish.call.res, u11, u7, W]; rfl

private theorem publish_run_cold (hl : l < 3) (hF : Fr F) (hFlo : VM_HI ≤ F)
    (hp : s.pc = hsP 210) (sp : s.getReg .x2 = W F)
    (x5 : s.getReg .x5 = 0x740000#64) (x6 : s.getReg .x6 = W (l+1))
    (stage : Commit.Stage s n (l+1) cache)
    (idx : i = (wins l cache.wins).length) (key : cell s (F+192) = W (htTree l p.nat))
    (q : PairAt s ADDR_HT_HEAP (htShape l) w.pair)
    (wd : WDigs s w.word (htL (l+1))) (ok : WotsOK (l+1) w.word) (act : ActiveAt s l xs) :
    ∃ t k j, k ≤ 41103 ∧ j ≤ 41106 ∧ ColdSteps s k j t ∧ t.pc = Publish.pc 30 ∧
      RegsPreserved callerClob s t ∧ MemEqOutside (Commit.ranges l i) s t ∧
      WinAt t l i (htTree l p.nat) w ∧ ActiveAt t l xs ∧
      Commit.Stage t n l {cache with wins := ((l, htTree l p.nat), w) :: cache.wins} := by
  have count : cell s (Commit.counter l) = W i := by rw [idx]; exact (stage.saved.win l hl).2.1
  obtain ⟨u, z, a, r, m⟩ := publish_prepare_cold hl hF hFlo hp sp x5 x6 count key
  obtain ⟨v, k, hk, y, args, x1, r', m'⟩ := publish_invoke_cold hl a
  have same : ∀ b, v.getMem b = s.getMem b := fun b => (m' b).trans (m b)
  have noWrite : MemEqOutside [] s v := fun b _ => same b
  have qv := pair_frame (l := l) (H := 0x100000) (by omega) (by interval_cases l <;> decide) q noWrite (by simp)
  have dv := wdigs_frame noWrite wd (by interval_cases l <;> decide) (by simp)
  obtain ⟨t, d, hd, x, ⟨pt, rt, mt⟩, win, st⟩ := Commit.record_cold hl (TR.tree_lt p l)
    (stage.frame noWrite (by simp)) idx args qv dv ok
  rw [x1, show Publish.pc 30 &&& ~~~1#64 = Publish.pc 30 from rfl] at pt
  have all : MemEqOutside (Commit.ranges l i) s t := fun b hb => (mt b hb).trans (same b)
  have rr := r.trans r' (c := callerClob) (fun _ x => x) (fun _ x => x)
  refine ⟨t, 17+k+d, 20+k+d, by omega, by omega, (z.trans y).trans x, pt,
    rr.trans rt (fun _ x => x) (fun _ x => x), all, win, TreeT.Live.preserve hl act ?_, st⟩
  intro b _ hi
  have := (TreeT.Live.bounds hl).2.1
  have := Commit.extent hl i
  apply all
  unfold Commit.ranges Commit.counter
  rng; unfold base at *; omega

theorem publish_finish_cold {c : PrefixCache} (hl : l < 3) (hF : Fr F) (hFlo : VM_HI ≤ F)
    (sp : s.getReg .x2 = W F) (won : Descend.Won s p n l cache w xs c)
    (key : cache.wins.lookup (l, htTree l p.nat) = none → cell s (F+192) = W (htTree l p.nat)) :
    ∃ t k j i, k ≤ 41104 ∧ j ≤ 41107 ∧ i ≤ n ∧ ColdSteps s k j t ∧
      t.pc = 0x4e34#64 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside (Commit.ranges l i) s t ∧ WinAt t l i (htTree l p.nat) w ∧
      ActiveAt t l xs ∧ Commit.Stage t n l c ∧
      (cache.wins.lookup (l, htTree l p.nat) = none → i = (wins l cache.wins).length) ∧
      (cache.wins.lookup (l, htTree l p.nat) ≠ none → ∀ y, t.getMem y = s.getMem y) := by
  obtain ⟨act, h, _, out⟩ := won
  cases e : cache.wins.lookup (l, htTree l p.nat) with
  | none =>
    rw [e] at out
    obtain ⟨hp, x5, x6, q, wd, ok, rfl⟩ := out
    obtain ⟨u, k, j, hk, hj, z, pu, r, m, win, active, st⟩ := publish_run_cold hl hF hFlo hp sp x5 x6 h rfl (key e) q wd ok act
    have y := symRun_cold_sound Publish.resume Publish.installed.resume _ pu trivial (by decide) (by decide)
    have r' : RegsPreserved callerClob u (Publish.resume.res.toState u) := SymState.regsPreserved rfl _ _
    have eq : MemEqOutside [] u (Publish.resume.res.toState u) := fun _ _ => rfl
    exact ⟨_, k+1, j+1, _, by omega, by omega, h.rest l (by omega), z.trans y, rfl,
      r.trans r' (fun _ x => x) (fun _ x => x), fun a ha => m a ha,
      Commit.keepWin hl ((h.rest l (by omega)).trans h.bound) eq (by simp) win,
      TreeT.Live.preserve hl active (fun _ _ _ => rfl), st.frame eq (by simp),
      fun _ => rfl, by simp⟩
  | some old =>
    rw [e] at out
    obtain ⟨hp, _, rfl, i, hi, win⟩ := out
    obtain ⟨t, z, pt, r, m, st⟩ := Commit.hit_next_cold hp h
    have eq : MemEqOutside [] s t := fun a _ => m a
    exact ⟨t, 3, 3, i, by decide, by decide, by omega, z, pt, r.mono (by decide), fun a _ => m a,
      Commit.keepWin hl (le_trans (Nat.le_of_lt hi) h.bound) eq (by simp) win,
      TreeT.Live.preserve hl act (fun a _ _ => m a), st, by simp, fun _ => m⟩

end ColdPublish

/-! #### 4. Cold `Resume` & `Return` -/

section ColdResumeReturn

variable {s t : MachineState} {seed : BitVec 128} {gd : GoodDigest} {t3 : Scheme.Top}
variable {F n l : Nat} {cache : PrefixCache}

private theorem resume_advance_cold (hl : l < 3) (hp : s.pc = 0x4e34#64) (tag : Descend.Tagged s (l+1)) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = hsP 28 ∧ t.getReg .x20 = W l ∧
      Descend.Tagged t l ∧ RegsPreserved allClob s t ∧
      MemEqOutside [(0x740400, 0x740408)] s t := by
  have z := symRun_cold_sound Resume.joinAt codeAt_SG_prefix_jump s hp trivial (by decide) (by decide)
  have y := symRun_cold_sound Resume.nextAt Resume.installed.advance (Resume.joinAt.res.toState s) rfl
    (by evs [Resume.nextAt.res]) (by decide) (by decide)
  have r : RegsPreserved [] s (Resume.joinAt.res.toState s) := SymState.regsPreserved rfl _ _
  have rt : RegsPreserved [Reg.x5, .x20] (Resume.joinAt.res.toState s)
    (Resume.nextAt.res.toState (Resume.joinAt.res.toState s)) := SymState.regsPreserved rfl _ _
  refine ⟨_, z.trans y, rfl, ?_, ?_, r.trans rt (by decide) (by decide), fun b hb => ?_⟩
  · change s.getMem 0x740400#64 = _ at tag
    interval_cases l <;> evs [Resume.nextAt.res, Resume.joinAt.res, tag] <;> rfl
  · change s.getMem 0x740400#64 = _ at tag
    unfold Descend.Tagged cell
    interval_cases l <;> evs [Resume.nextAt.res, Resume.joinAt.res, tag] <;> rfl
  · have ne : b ≠ 0x740400#64 := by rintro rfl; revert hb; decide
    evs [Resume.nextAt.res, Resume.joinAt.res, ne, if_false]

private theorem resume_row_cold {H : Nat} (hl : l < 3) (hp : s.pc = hsP 152) (h20 : s.getReg .x20 = W l)
    (key : cell s (Reopen.row l + 24) = W H) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = 0x4fac#64 ∧ t.getReg .x5 = W H ∧
      RegsPreserved [Reg.x5, .x6] s t ∧ ∀ b, t.getMem b = s.getMem b := by
  have z := symRun_cold_sound Resume.linkAt Resume.installed.link s hp trivial (by decide) (by decide)
  have r : RegsPreserved [] s (Resume.linkAt.res.toState s) := SymState.regsPreserved rfl _ _
  have rt : RegsPreserved [Reg.x5, .x6] (Resume.linkAt.res.toState s)
    (Resume.rowAt.res.toState (Resume.linkAt.res.toState s)) := SymState.regsPreserved rfl _ _
  refine ⟨_, z.trans (symRun_cold_sound Resume.rowAt (CodeAt.sub Resume.installed.read 0 4 (by decide)) _ rfl ?_ (by decide) (by decide)),
    rfl, ?_, r.trans rt (by decide) (fun _ x => x), fun _ => rfl⟩
  · interval_cases l <;> evs [Resume.rowAt.res, Resume.linkAt.res, h20] <;> decide
  · interval_cases l <;> evs [Resume.rowAt.res, Resume.linkAt.res, h20] <;> exact key

private theorem resume_load_cold {H : Nat} {nd : Node} (hp : s.pc = 0x4fac#64) (hn : n < 2048)
    (a : H % 8 = 0) (hi : H ≤ 0xde0000)
    (h5 : s.getReg .x5 = W H) (h23 : s.getReg .x23 = W n)
    (hm : NodeAt s (W H + W (32 * (n ^^^ 1))) nd) :
    ∃ t, ColdSteps s 7 7 t ∧ t.pc = hsP 75 ∧ NodeRegs t .x10 .x11 .x12 nd ∧
      RegsPreserved callerClob s t ∧ ∀ b, t.getMem b = s.getMem b := by
  have hx : n ^^^ 1 < 2048 := xor1_lt (k := 11) hn (by decide)
  have hvm : VM_LO = 0xfd0000 := rfl
  obtain ⟨m0, m1, m2⟩ := hm
  simp only [W, bv_ofNat_add] at m0 m1 m2
  have e5 := shlN (a := n ^^^ 1) (k := 5) (by decide) (by omega)
  have e : (n ^^^ 1) * 2 ^ 5 = 32 * (n ^^^ 1) := by omega
  refine ⟨_, symRun_cold_sound Resume.loadAt (CodeAt.sub Resume.installed.read 4 7 (by decide)) _ hp ?_ (by decide) (by decide),
    rfl, ⟨?_, ?_, ?_⟩, SymState.regsPreserved rfl _ _, fun _ => rfl⟩
  all_goals evs [Resume.loadAt.res, h5, h23, W, xor1N (show n < 2 ^ 16 by omega), sh5, e5, e, m0, m1, m2]
  generalize n ^^^ 1 = y at *
  exact ⟨accN0_safe_lo (by omega) (by omega), accN0_safe_lo (by omega) (by omega), accN0_safe_lo (by omega) (by omega)⟩

private theorem resume_descendTo_cold (dest : Word)
    (divStep : ∀ {t : MachineState} {nd : Node}, LR t F l l (topH l) gd.pos →
      Env t seed t3 gd → t.pc = hsP 75 → NodeRegs t .x10 .x11 .x12 nd → InMerkle nd →
      ∃ u k c, k ≤ 661 ∧ c ≤ 667 ∧ ColdSteps t k c u ∧ u.pc = dest ∧
        Sib u gd.pos F l nd ∧ u.getReg .x8 = W (auth0Strip l nd).2 ∧ RegsPreserved pClob t u ∧
        MemEqOutside [(0x10a0+16*l, 0x10a0+16*l+16), (F+168, F+192)] t u)
    {i : Nat} {w : Selected} (hl : l < 3) (hF : Fr F)
    (hp : s.pc = 0x4e34#64) (sp : s.getReg .x2 = W F) (tag : Descend.Tagged s (l+1))
    (env : Env s seed t3 gd) (hi : i ≤ REJ_CAP)
    (win : WinAt s l i (htTree l gd.pos.nat) w)
    (ptr : cell s (Reopen.row l + 24) = W (heap l i)) :
    ∃ t k j, k ≤ 712 ∧ j ≤ 718 ∧ ColdSteps s k j t ∧
      t.pc = dest ∧ Descend.Tagged t l ∧
      Sib t gd.pos F l (sibling gd.pos l w.pair) ∧
      t.getReg .x8 = W (auth0Strip l (sibling gd.pos l w.pair)).2 ∧ RegsPreserved allClob s t ∧
      MemEqOutside [(0x740400, 0x740408), (0x10a0+16*l, 0x10a0+16*l+16), (F+168, F+192)] s t := by
  obtain ⟨u, z, pu, x20, tg, r, m⟩ := resume_advance_cold hl hp tag
  have e := env.frame m (by rng; unfold Free; decide)
  have w' := Commit.keepWin hl hi m (by rng; decide) win
  have p' : cell u (Reopen.row l + 24) = W (heap l i) :=
    (mem_nat m (by unfold Reopen.row; omega) (by unfold Reopen.row; rng; omega)).trans ptr
  obtain ⟨v, y, pv, lr, r1, m1⟩ := start_run_cold (by omega) pu ((r _ (by decide)).trans sp) x20 e
  rw [if_neg (by omega)] at pv
  obtain ⟨a, x, pa, x5, r2, m2⟩ := resume_row_cold (H := heap l i) hl pv lr.x20 ((m1 _).trans p')
  have same : ∀ b, a.getMem b = u.getMem b := fun b => (m2 b).trans (m1 b)
  have w'' := Commit.keepWin hl hi (show MemEqOutside [] u a from fun b _ => same b) (by simp) w'
  have bound : heap l i % 8 = 0 ∧ heap l i ≤ 0xde0000 := by
    unfold heap base; unfold REJ_CAP at hi; split_ifs <;> omega
  obtain ⟨node, mer⟩ := sibling_at gd.pos (by omega) w''.pair
  have hn := (lfN_lt l (by omega) _ (pos_nums gd.pos (l := l) (by omega)).1).1
  have hlt : 2 * 2 ^ htHeight l ≤ 2048 := by interval_cases l <;> decide
  obtain ⟨b, yb, pb, nr, r3, m3⟩ := resume_load_cold pa (lt_of_lt_of_le hn hlt) bound.1 bound.2 x5
    ((r2 _ (by decide)).trans lr.x23) node
  have rb := r2.trans r3 (c := pClob) (by decide) (by decide)
  have lb : LR b F l l (topH l) gd.pos := by rw [topH, if_neg (by omega)]; exact lr.keep rb
  have mb : ∀ d, b.getMem d = u.getMem d := fun d => (m3 d).trans (same d)
  obtain ⟨t, k, j, hk, hj, zc, pt, sib, x8, rc, mc⟩ := divStep lb (e.same mb) pb nr mer
  have rt := (r.trans r1 (c := allClob) (fun _ x => x) (fun _ x => x)).trans
    (rb.trans rc (c := pClob) (fun _ x => x) (fun _ x => x)) (c := allClob) (fun _ x => x) (by decide)
  have := hF.num
  refine ⟨t, _, _, by omega, by omega, (((z.trans y).trans x).trans yb).trans zc, pt,
    (mem_nat mc (by decide) (by rng; omega)).trans ((mb _).trans tg), sib, x8, rt, fun d hd => ?_⟩
  rngat hd
  exact (mc d (by rng; omega)).trans ((mb d).trans (m d (by rng; omega)))

theorem return_enter_cold (img : Return.ImageAt) (hp : s.pc = hsP 27) (hd : DigestInMem s gd)
    (hn : n ≤ REJ_CAP) (h : PrefixAt s n cache) :
    ∃ t k j, k ≤ 323 ∧ j ≤ 473 ∧ ColdSteps s k j t ∧
      RegsPreserved Screen.cl s t ∧ (∀ y, t.getMem y = s.getMem y) ∧
      Commit.Stage t n 3 cache ∧
      if cache.failed gd.pos then t.pc = hsP 243 ∧ t.getReg .x10 = 0#64
      else t.pc = hsP 28 ∧ t.getReg .x20 = 3#64 := by
  have z := symRun_cold_sound Return.enterAt img.screen s hp trivial (by decide) (by decide)
  have eq : MemEqOutside [] s (Return.enterAt.res.toState s) := fun _ _ => rfl
  have d : DigestInMem (Return.enterAt.res.toState s) gd :=
    ⟨hd.pos, hd.leaf, hd.own0, hd.uLog, hd.leaves, hd.owners, hd.words⟩
  obtain ⟨t, k, j, hk, hj, y, r, m, a, b⟩ := screen_run_cold rfl d hn (Commit.frame h eq (by simp))
  have rr : RegsPreserved [] s (Return.enterAt.res.toState s) := SymState.regsPreserved rfl _ _
  exact ⟨t, 1+k, 1+j, by omega, by omega, z.trans y, rr.trans r (by decide) (fun _ x => x), m, a, b⟩

theorem return_success_top (img : Return.ImageAt) {r : MRVal} {f : FtsOut} {o : Nat → LayerOut}
    (hp : s.pc = hsP 242) (hF : Fr F) (hFlo : VM_HI + 80 ≤ F) (sp : s.getReg .x2 = BitVec.ofNat 64 F)
    (env : Env s seed t3 gd)
    (r0 : s.getMem ADDR_R97 = r.extractLsb' 0 64)
    (r1 : s.getMem (ADDR_R97 + 8#64) = (r.extractLsb' 64 SALT_HI).setWidth 64)
    (carry : W2At s ADDR_CARRY (authTopStrip (topSib t3 gd.pos.lf3.val)).1)
    (hf : SgTop.FtsFine gd.pos.uLog f) (ho : ∀ l < 4, SgTop.Fine t3 gd.pos l (o l))
    (fm : FtsInMem s gd f) (lm : ∀ l < 4, LayerInMem s gd.pos l (o l)) :
    TopRun s (pure ()) (PackP.PACK_HYB_CYC + 84) (fun t _ c =>
      t.pc = hsP 243 ∧ t.getReg .x10 = 1#64 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(80, 2856), (0x1800, 0x1fd0), (0x3600, 0x3810), stk s 80] s t ∧
      Cost c (PackP.PACK_HYB_CYC + 84) 0 ∧
      readBuffer t 80 S_BYTES = encodeSig (mkSig r gd.pos f o)) := by
  have z : ColdSteps s 1 1 (Return.doneAt.res.toState s) :=
    symRun_cold_sound Return.doneAt img.pack s hp trivial (by decide) (by decide)
  have y : ColdSteps (Return.doneAt.res.toState s) 1 1 (Return.callAt.res.toState (Return.doneAt.res.toState s)) :=
    symRun_cold_sound Return.callAt (CodeAt.sub img.tail 0 1 (by decide)) (Return.doneAt.res.toState s) rfl trivial (by decide) (by decide)
  let u := Return.callAt.res.toState (Return.doneAt.res.toState s)
  have ru : RegsPreserved callerClob s u := by
    have r' : RegsPreserved [] s (Return.doneAt.res.toState s) := SymState.regsPreserved rfl _ _
    have a' : RegsPreserved [.x1] (Return.doneAt.res.toState s) u := SymState.regsPreserved rfl _ _
    exact r'.trans a' (by decide) (by decide)
  have e : Env u seed t3 gd := env.same (fun _ => rfl)
  have := hF.num
  have bound := hF.lo
  have us : (u.getReg .x2).toNat = F := by rw [ru _ (by decide), sp, bv_ofNat_toNat_of_lt (by omega)]
  have stack : StackMS u 80 := by unfold StackMS; rw [us]; exact ⟨hF.f8, by omega, by unfold MEMORY_BYTES; omega⟩
  have fu : FtsInMem u gd f := Offer.saved hF fm (fun _ _ => rfl)
  have lu : ∀ l < 4, LayerInMem u gd.pos l (o l) := fun l hl => lim_frame hF hl (lm l hl) (fun _ _ => rfl)
  have hpack := Reopen.pack_top (s := u) rfl e.ro e.gd stack (Or.inr (by rw [us]; exact hFlo))
    (by omega) r0 r1 carry hf ho fu lu
  have ra : u.getReg .x1 = 0x4fcc#64 := by unfold u; evs [Return.callAt.res, Return.doneAt.res]
  refine ((TopRun.steps_then (z.trans y) hpack).then_steps_var (M := 2) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro v _ c ⟨c0, c1, _, hc0c, hc0b, _, ⟨⟨pv, rv, mv⟩, hc1, buf⟩, _, rfl⟩ _
  rw [ra, show 0x4fcc#64 &&& ~~~1#64 = 0x4fcc#64 from rfl] at pv
  have b := symRun_cold_sound Return.backAt (CodeAt.sub img.tail 1 2 (by decide)) v pv trivial (by decide) (by decide)
  have rb : RegsPreserved [.x10] v (Return.backAt.res.toState v) := SymState.regsPreserved rfl _ _
  have a' := ru.trans rv (c := callerClob) (fun _ h => h) (fun _ h => h)
  have hstk : stk u 80 = stk s 80 := by unfold stk; rw [ru _ (by decide)]
  rw [hstk] at mv
  refine ⟨2, 2, Return.backAt.res.toState v, le_rfl, b, fun hk hc _ hcle => ⟨rfl, rfl, a'.trans rb (fun _ h => h) (by decide), mv, ?_, buf⟩⟩
  obtain ⟨hc1a, hc1b⟩ := hc1
  have hc1b0 : c1.blocks = 0 := Nat.eq_zero_of_le_zero hc1b
  simp only [Cost, ExecCost.add, hc0b, hc1b0, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at hc1a hc1b ⊢
  exact ⟨by omega, hc1b⟩

end ColdResumeReturn

/-! #### 5. Cold `Lookup` (`lookup_run_cold`, `lookup_start_cold`, `lookup_descend_cold`) -/

section ColdLookup

variable {s t : MachineState} {seed : BitVec 128} {gd : GoodDigest} {t3 : Scheme.Top}
variable {F n l i H : Nat} {cache : PrefixCache} {p : HTPos} {up : Node}

private theorem lookup_dispatch_cold (img : Lookup.ImageAt) (hp : s.pc = Lookup.pc 0) (hl : l < 4) (x : s.getReg .x20 = W l) :
    ∃ t, ColdSteps s (if l = 0 then 2 else 1) (if l = 0 then 2 else 1) t ∧
      t.pc = (if l = 0 then offerPC else Lookup.pc 2) ∧ (∀ r, t.getReg r = s.getReg r) ∧
      ∀ a, t.getMem a = s.getMem a := by
  have z := symRun_cold_sound Lookup.routeAt (CodeAt.sub img 0 1 (by decide)) s hp trivial (by decide) (by decide)
  have r : RegsPreserved [] s (Lookup.routeAt.res.toState s) := SymState.regsPreserved rfl _ _
  have pt : (Lookup.routeAt.res.toState s).pc = if l = 0 then Lookup.pc 1 else Lookup.pc 2 := by
    interval_cases l <;> evs [Lookup.routeAt.res, x] <;> decide
  split_ifs with h
  · rw [if_pos h] at pt
    have y := symRun_cold_sound Lookup.offerAt (CodeAt.sub img 1 1 (by decide)) _ pt trivial (by decide) (by decide)
    have r' : RegsPreserved [] (Lookup.routeAt.res.toState s) (Lookup.offerAt.res.toState (Lookup.routeAt.res.toState s)) :=
      SymState.regsPreserved rfl _ _
    exact ⟨_, z.trans y, rfl, fun a => (r' a (by simp)).trans (r a (by simp)), fun _ => rfl⟩
  · exact ⟨_, z, by rwa [if_neg h] at pt, fun a => r a (by simp), fun _ => rfl⟩

private theorem lookup_tag_cold (img : Lookup.ImageAt) (hp : s.pc = Lookup.pc 2) (hl : l < 3) (x : s.getReg .x20 = W (l+1)) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = (if l = 2 then Lookup.pc 6 else Lookup.pc 12) ∧
      t.getReg .x5 = 0x740000#64 ∧ Descend.Tagged t (l+1) ∧
      RegsPreserved callerClob s t ∧ MemEqOutside [(0x740400, 0x740408)] s t := by
  refine ⟨_, symRun_cold_sound Lookup.tagAt (CodeAt.sub img 2 4 (by decide)) _ hp
    (by evs [Lookup.tagAt.res]) (by decide) (by decide),
    ?_, rfl, ?_, SymState.regsPreserved rfl _ _, fun a ha => ?_⟩
  · interval_cases l <;> evs [Lookup.tagAt.res, x] <;> decide
  · unfold Descend.Tagged cell; evs [Lookup.tagAt.res, x]; rfl
  · have ne : a ≠ 0x740400#64 := by rintro rfl; revert ha; decide
    evs [Lookup.tagAt.res, ne, if_false]

private theorem lookup_crown_cold (img : Lookup.ImageAt) (hp : s.pc = Lookup.pc 6) (x : s.getReg .x5 = 0x740000#64)
    (lr : LR s F 3 3 (topH 3) p) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = Lookup.pc 12 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(Reopen.row 3, Reopen.row 3+56)] s t ∧
      Reopen.Saved t p 3 (topH 3) (cell s (Reopen.row 3+40)).toNat := by
  refine ⟨_, symRun_cold_sound Lookup.crownAt (CodeAt.sub img 6 6 (by decide)) _ hp
    (by evs [Lookup.crownAt.res, x]; decide) (by decide) (by decide),
    rfl, SymState.regsPreserved rfl _ _, memOne (by decide) fun a ha => ?_, ?_⟩
  · evs [Lookup.crownAt.res, x]
    simp only [if_neg (ha 0x7403f0 (by decide) (by decide)), if_neg (ha 0x7403e0 (by decide) (by decide)),
      if_neg (ha 0x7403d8 (by decide) (by decide)), if_neg (ha 0x7403d0 (by decide) (by decide)),
      if_neg (ha 0x7403c8 (by decide) (by decide)), if_neg (ha 0x7403c0 (by decide) (by decide))]
  · constructor <;> evs [Lookup.crownAt.res, x, lr.x20, lr.x21, lr.x22, lr.x23, lr.x25, lr.x27,
      Reopen.row, cell, BitVec.ofNat_toNat] <;> rfl

private theorem lookup_child_cold (img : Lookup.ImageAt) (hl : l < 3) (hp : s.pc = Lookup.pc 12) (lr : LR s F (l+1) (l+1) H gd.pos)
    (env : Env s seed t3 gd) :
    ∃ t, ColdSteps s 12 12 t ∧ t.pc = SG_PC_leaf_pos ∧ t.getReg .x1 = Lookup.pc 24 ∧
      t.getReg .x10 = W (gd.pos.leafAt l) ∧ t.getReg .x11 = W (htDeep l) ∧
      Lookup.Fields t gd.pos l ∧ RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have off := (env.mt (l := l+1) (by omega)).off
  have deep := (env.mt (l := l) (by omega)).deep
  have lf := env.gd.leaf l (by omega)
  have pos := env.gd.pos
  have hR : RODATA_LO = 16775792 := rfl
  have e : W (l+1) + 18446744073709551615#64 = W l := by interval_cases l <;> decide
  have u : W (16775792+128*(l+1)) + 18446744073709551488#64 = W (16775792+128*l) := by interval_cases l <;> decide
  have a : (W l <<< 3) + 4328#64 = W (4320+(8+8*l)) := by interval_cases l <;> decide
  have de : W (16775792+128*(l+1)+18446744073709551592) = W (16775792+128*l+104) := by interval_cases l <;> decide
  have uu : W (16775792+128*(l+1)+18446744073709551488) = W (16775792+128*l) := by interval_cases l <;> decide
  have b : htBitOffset (l+1) = htBitOffset l + htHeight l := by interval_cases l <;> decide
  have small : htBitOffset (l+1) < 64 := by interval_cases l <;> decide
  have lr27 := lr.x27
  simp only [hR, ADDR_POS, bv_ofNat_add] at off deep lf pos lr27
  refine ⟨_, symRun_cold_sound Lookup.childAt (CodeAt.sub img 12 12 (by decide)) _ hp ?_ (by decide) (by decide),
    rfl, rfl, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, SymState.regsPreserved rfl _ _, fun _ => rfl⟩
  all_goals evs [Lookup.childAt.res, lr.x20, lr27, hR, W, e, u, de, uu, sh3, a, lf, deep, off, pos]
  · interval_cases l <;> decide
  · rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt small, shr_nat _ (lt_trans (posNat_lt gd.pos) (by decide)), b, htTree]

private theorem lookup_index_cold (img : Lookup.ImageAt) (hl : l < 3) (hp : s.pc = Lookup.pc 24) (h : Lookup.Fields s gd.pos l)
    (env : Env s seed t3 gd) (x : s.getReg .x10 = W (leafIdx l (gd.pos.leafAt l)))
    (y : s.getReg .x11 = W (shallow l (gd.pos.leafAt l))) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = Lookup.pc 29 ∧ Lookup.Child t gd.pos l ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have height := (env.mt (l := l) (by omega)).h
  have m := h.rowPtr
  unfold Lookup.W at m
  rw [← m] at height
  have hh : 9 ≤ htHeight l ∧ htHeight l ≤ 10 := by interval_cases l <;> decide
  have sh := (pos_nums gd.pos (l := l) (by omega)).2.1
  refine ⟨_, symRun_cold_sound Lookup.indexAt (CodeAt.sub img 24 5 (by decide)) _ hp ?_ (by decide) (by decide),
    rfl, ⟨?_, ?_⟩, SymState.regsPreserved rfl _ _, fun _ => rfl⟩
  · evs [Lookup.indexAt.res, m]; interval_cases l <;> decide
  · exact ⟨h.tree, h.rowPtr, h.layer, h.leaf⟩
  · evs [Lookup.indexAt.res, height, x, y, W]
    rw [bv_ofNat_sub (by omega) (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      shlN (a := 1) (by omega) (by rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)),
      bv_ofNat_add, Nat.one_mul]

private theorem lookup_fields_cold (img : Lookup.ImageAt) (hl : l < 3) (hp : s.pc = Lookup.pc 12) (lr : LR s F (l+1) (l+1) H gd.pos)
    (env : Env s seed t3 gd) :
    ∃ t, ColdSteps s 24 24 t ∧ t.pc = Lookup.pc 29 ∧ Lookup.Child t gd.pos l ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u, z, pu, ra, x, y, h, r, m⟩ := lookup_child_cold img hl hp lr env
  obtain ⟨v, q, a, b, pv, r', m'⟩ := SgColdLib.leafPos_cold u pu l _ (by omega)
    (pos_nums gd.pos (l := l) (by omega)).1 x y
  rw [ra, show Lookup.pc 24 &&& ~~~1#64 = Lookup.pc 24 from rfl] at pv
  have eq : ∀ a, v.getMem a = s.getMem a := fun a => (m' a (by simp)).trans (m a)
  have h' : Lookup.Fields v gd.pos l := ⟨(r' _ (by decide)).trans h.tree, (r' _ (by decide)).trans h.rowPtr,
    (r' _ (by decide)).trans h.layer, (r' _ (by decide)).trans h.leaf⟩
  obtain ⟨t, w, pt, d, rt, mt⟩ := lookup_index_cold img hl pv h' (env.same eq) a b
  exact ⟨t, (z.trans q).trans w, pt, d, (r.trans r' (c := callerClob) (fun _ x => x) (by decide)).trans rt
    (fun _ x => x) (fun _ x => x), fun a => (mt a).trans (eq a)⟩

private theorem lookup_call_cold (img : Lookup.ImageAt) (hl : l < 3) (hp : s.pc = Lookup.pc 29) (h : Lookup.Child s p l) :
    ∃ t, ColdSteps s 10 10 t ∧ t.getReg .x1 = Lookup.pc 39 ∧
      Probe.Input t (recordAt l 0) 0x21000 (cell t (Commit.counter l)).toNat (W (htTree l p.nat)) ∧
      t.getReg .x31 = cell s (Commit.counter l) ∧ Lookup.Child t p l ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have a : W l <<< 3 + 0x740000#64 = W (Commit.counter l) := by interval_cases l <;> decide
  have b : 0x820000#64 + (W l <<< 8) = W (recordAt l 0) := by interval_cases l <;> decide
  have r : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x31] s (Lookup.probeAt.res.toState s) :=
    SymState.regsPreserved rfl _ _
  refine ⟨_, symRun_cold_sound Lookup.probeAt (CodeAt.sub img 29 10 (by decide)) _ hp ?_ (by decide) (by decide),
    rfl, ⟨rfl, ?_, ?_, rfl, h.tree⟩, ?_, h.keep r (by decide), r.mono (by decide), fun _ => rfl⟩
  all_goals evs [Lookup.probeAt.res, h.layer, sh3, TR.rsh8, W, a, b, cell, Probe.W, BitVec.ofNat_toNat]
  all_goals interval_cases l <;> first | decide | rfl

private theorem lookup_choose_cold (img : Lookup.ImageAt) {v : Nat} (hp : s.pc = Lookup.pc 39)
    (x11 : s.getReg .x11 = W (recordAt l 0)) (x12 : s.getReg .x12 = W 0x21000) (x31 : s.getReg .x31 = W v)
    (pick : if s.getReg .x10 = 0#64 then i = v else s.getReg .x14 = W (recordAt l i)) :
    ∃ t k j, k ≤ 3 ∧ j ≤ 6 ∧ ColdSteps s k j t ∧ t.pc = Lookup.pc 42 ∧
      t.getReg .x14 = W (recordAt l i) ∧ RegsPreserved [.x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have z := symRun_cold_sound Lookup.testAt (CodeAt.sub img 39 1 (by decide)) s hp trivial (by decide) (by decide)
  have r : RegsPreserved [] s (Lookup.testAt.res.toState s) := SymState.regsPreserved rfl _ _
  split at pick
  next e =>
    subst i
    have q : (Lookup.testAt.res.toState s).pc = Lookup.pc 40 := by evs [Lookup.testAt.res, e]; rfl
    have y := symRun_cold_sound Lookup.freshAt (CodeAt.sub img 40 2 (by decide)) _ q trivial (by decide) (by decide)
    have rt : RegsPreserved [.x14] (Lookup.testAt.res.toState s) (Lookup.freshAt.res.toState (Lookup.testAt.res.toState s)) :=
      SymState.regsPreserved rfl _ _
    refine ⟨_, 3, 6, le_rfl, le_rfl, z.trans y, rfl, ?_, r.trans rt (by decide) (fun _ x => x), fun _ => rfl⟩
    evs [Lookup.freshAt.res, Lookup.testAt.res, x31, x11, x12, W, bv_ofNat_mul]
    unfold recordAt base; congr 1; omega
  next e =>
    exact ⟨_, 1, 1, by decide, by decide, z, by evs [Lookup.testAt.res, bne_iff_ne]; rw [if_pos e], pick, r.mono (by decide), fun _ => rfl⟩

private theorem lookup_probe_cold (img : Lookup.ImageAt) (hl : l < 3) (hp : s.pc = Lookup.pc 29) (h : Lookup.Child s p l)
    (st : Commit.Stage s n (l+1) cache) :
    ∃ t k j i, k ≤ 166 ∧ j ≤ 244 ∧ i ≤ n ∧ ColdSteps s k j t ∧ t.pc = Lookup.pc 42 ∧
      Lookup.Slot s p l i cache ∧ Lookup.flag t p l cache ∧ t.getReg .x14 = W (recordAt l i) ∧
      Lookup.Child t p l ∧ RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u, z, ra, inp, cnt, hu, r, m⟩ := lookup_call_cold img hl hp h
  have same : MemEqOutside [] s u := fun a _ => m a
  have st' := st.frame same (by simp)
  have size := st.rest l (by omega)
  obtain ⟨v, k, j, hk, hj, y, pv, rv, mv, out⟩ := Probe.lookup_run_cold st'.saved hl (size.trans st.bound)
    (TR.tree_lt p l) inp
  rw [ra, show Lookup.pc 39 &&& ~~~1#64 = Lookup.pc 39 from rfl] at pv
  obtain ⟨i, hi, slot, fl, pick⟩ : ∃ i, i ≤ n ∧ Lookup.Slot s p l i cache ∧ Lookup.flag v p l cache ∧
      if v.getReg .x10 = 0#64 then i = (wins l cache.wins).length else v.getReg .x14 = W (recordAt l i) := by
    unfold Lookup.Slot Lookup.flag
    cases e : cache.wins.lookup (l, htTree l p.nat) with
    | none => rw [e] at out; exact ⟨_, size, rfl, iff_of_true out.1 rfl, by rw [if_pos out.1]⟩
    | some w =>
      rw [e] at out
      obtain ⟨i, hi, win, num, ptr⟩ := out
      have bound := st.bound; unfold REJ_CAP at bound
      have ne : v.getReg .x10 ≠ 0#64 := by rw [num]; exact ofNat_ne (by omega) (by decide) (by omega)
      exact ⟨i, by omega, ⟨hi, Commit.keepWin hl (by unfold REJ_CAP; omega)
        (rs := []) (fun a _ => (m a).symm) (by simp) win⟩, by simp [ne], by rw [if_neg ne]; exact ptr⟩
  have num : v.getReg .x31 = W (wins l cache.wins).length :=
    (rv _ (by decide)).trans (cnt.trans (st.saved.win l hl).2.1)
  obtain ⟨t, a, b, ha, hb, x, pt, ptr, rt, mt⟩ := lookup_choose_cold img pv ((rv _ (by decide)).trans inp.base)
    ((rv _ (by decide)).trans inp.stride) num pick
  exact ⟨t, 10+k+a, 10+j+b, i, by omega, by omega, hi, (z.trans y).trans x, pt, slot,
    by unfold Lookup.flag; rw [rt _ (by decide)]; exact fl, ptr, (hu.keep rv (by decide)).keep rt (by decide),
    (r.trans rv (c := callerClob) (fun _ x => x) (by decide)).trans rt (fun _ x => x) (by decide),
    fun d => (mt d).trans ((mv d).trans (m d))⟩

private theorem lookup_locate_cold (img : Lookup.ImageAt) (hl : l < 3) (hp : s.pc = Lookup.pc 42) (h : Lookup.Child s p l)
    (ptr : s.getReg .x14 = W (recordAt l i)) :
    ∃ t, ColdSteps s 14 14 t ∧ t.pc = Lookup.pc 56 ∧ Lookup.Ptr t p l i ∧
      RegsPreserved Lookup.saveCl s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have r : RegsPreserved Lookup.saveCl s (Lookup.locAt.res.toState s) := SymState.regsPreserved rfl _ _
  refine ⟨_, symRun_cold_sound Lookup.locAt (CodeAt.sub img 42 14 (by decide)) _ hp trivial (by decide) (by decide),
    rfl, ⟨h.keep r (by decide), ?_, ?_, ?_, rfl⟩, r, fun _ => rfl⟩
  · interval_cases l <;> evs [Lookup.locAt.res, h.layer] <;> decide
  · have eq : W (heap l i) = W (heap l 0) - W (recordAt l 0) + W (recordAt l i) := by
      unfold heap recordAt base W; simp only [BitVec.ofNat_add]; abel
    change (Lookup.locAt.res.toState s).getReg .x6 = W (heap l i)
    rw [eq]; interval_cases l <;> evs [Lookup.locAt.res, h.layer, ptr] <;> rfl
  · evs [Lookup.locAt.res, ptr, W]

private theorem lookup_save_cold (img : Lookup.ImageAt) (hl : l < 3) (hp : s.pc = Lookup.pc 56) (h : Lookup.Ptr s p l i) :
    ∃ t, ColdSteps s 8 8 t ∧ t.pc = Lookup.pc 64 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      MemEqOutside (Lookup.writes l) s t ∧ Reopen.Saved t p l (heap l i) 0x1260 ∧
      cell t (Reopen.row (l+1)+40) = W (recordAt l i + 8) := by
  have r : RegsPreserved [] s (Lookup.saveAt.res.toState s) := SymState.regsPreserved rfl _ _
  refine ⟨_, symRun_cold_sound Lookup.saveAt (CodeAt.sub img 56 8 (by decide)) _ hp ?_ (by decide) (by decide),
    rfl, fun a => r a (by simp), fun a ha => ?_, ?_, ?_⟩
  · interval_cases l <;> evs [Lookup.saveAt.res, h.row] <;> decide
  · have ne (j : Nat) (hj : j < 56 ∨ j = 104) : a ≠ W (Reopen.row l+j) := by
      rintro rfl; unfold Lookup.writes Reopen.row at ha; rngat ha
      simp only [W, BitVec.toNat_ofNat] at ha; omega
    evs [Lookup.saveAt.res, h.row, W]
    simp only [if_neg (ne 104 (by decide)), if_neg (ne 48 (by decide)), if_neg (ne 40 (by decide)),
      if_neg (ne 32 (by decide)), if_neg (ne 24 (by decide)), if_neg (ne 16 (by decide)),
      if_neg (ne 8 (by decide)), if_neg (show a ≠ BitVec.ofNat 64 (Reopen.row l) from ne 0 (by decide))]
  · constructor <;> interval_cases l <;> evs [Lookup.saveAt.res, h.row, h.tree, h.leaf, h.idx, h.heapPtr, h.rowPtr,
      h.first, h.layer, W, Reopen.row] <;> rfl
  · interval_cases l <;> evs [Lookup.saveAt.res, h.row, h.digits, cell, W, Reopen.row] <;> rfl

private theorem lookup_miss_cold (img : Lookup.ImageAt) (hp : s.pc = Lookup.pc 65) (fr : Fr F) (hFlo : VM_HI ≤ F)
    (sp : s.getReg .x2 = W F) (h : Lookup.Child s p l) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = hsP 88 ∧ TR.Target t F l p ∧
      RegsPreserved [] s t ∧ MemEqOutside (Lookup.scratch F) s t := by
  have b := fr.num
  have f := fr.f8
  refine ⟨_, symRun_cold_sound Lookup.missAt (CodeAt.sub img 65 4 (by decide)) _ hp ?_ (by decide) (by decide),
    rfl, ⟨?_, ?_, ?_⟩, SymState.regsPreserved rfl _ _, memOne (by omega) fun a ha => ?_⟩
  all_goals evs [Lookup.missAt.res, sp, h.tree, h.leaf, h.rowPtr, W]
  · exact ⟨accN0_safe_hi (by omega) (by omega) (by omega),
           accN0_safe_hi (by omega) (by omega) (by omega),
           accN0_safe_hi (by omega) (by omega) (by omega)⟩
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega))]; rfl
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; rfl
  · rfl
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

private theorem lookup_hit_cold (img : Lookup.ImageAt) (hp : s.pc = Lookup.pc 69) (sp : s.getReg .x2 = W F) (h : Lookup.Ptr s p l i) :
    ∃ t, ColdSteps s 7 7 t ∧ t.pc = Hit.pc ∧ LR t F l l (heap l i) p ∧
      RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_cold_sound Lookup.hitAt (CodeAt.sub img 69 7 (by decide)) _ hp trivial (by decide) (by decide),
    rfl, ?_, SymState.regsPreserved rfl _ _, fun _ => rfl⟩
  constructor <;> evs [Lookup.hitAt.res, sp, h.tree, h.leaf, h.idx, h.heapPtr, h.rowPtr, h.layer]

private theorem lookup_jump_cold (img : Lookup.ImageAt) (hp : s.pc = Lookup.pc 64) (fr : Fr F) (hFlo : VM_HI ≤ F)
    (parent : LR s F (l+1) (l+1) H p)
    (cr : s.getReg .x8 = W (auth0Strip (l+1) up).2) (fl : Lookup.flag s p l cache) (ptr : Lookup.Ptr s p l i) :
    ∃ t k, k ≤ 8 ∧ ColdSteps s k k t ∧ (∃ h, Hit.Ready t p F l h up cache) ∧
      RegsPreserved allClob s t ∧ MemEqOutside (Lookup.scratch F) s t := by
  have z := symRun_cold_sound Lookup.branchAt (CodeAt.sub img 64 1 (by decide)) s hp trivial (by decide) (by decide)
  have r : RegsPreserved [] s (Lookup.branchAt.res.toState s) := SymState.regsPreserved rfl _ _
  have pt := ptr.same (t := Lookup.branchAt.res.toState s) (fun a => r a (by simp))
  unfold Hit.Ready
  cases e : cache.wins.lookup (l, htTree l p.nat) with
  | none =>
    have pc' : (Lookup.branchAt.res.toState s).pc = Lookup.pc 65 := by evs [Lookup.branchAt.res, fl.mpr e]; rfl
    obtain ⟨t, y, hp', target, rt, mt⟩ := lookup_miss_cold img pc' fr hFlo ((r _ (by decide)).trans parent.x2) pt.toChild
    have rr := r.trans rt (c := []) (by decide) (by decide)
    exact ⟨t, 5, by decide, z.trans y, ⟨H, hp', parent.keep (rr.mono (by decide)), target,
      (rr _ (by decide)).trans cr⟩, rr.mono (by decide), mt⟩
  | some w =>
    have ne : s.getReg .x10 ≠ 0#64 := fun v => by have := fl.mp v; rw [e] at this; contradiction
    have pc' : (Lookup.branchAt.res.toState s).pc = Lookup.pc 69 := by evs [Lookup.branchAt.res, bne_iff_ne]; rw [if_pos ne]
    obtain ⟨t, y, hp', lr, rt, mt⟩ := lookup_hit_cold img pc' ((r _ (by decide)).trans parent.x2) pt
    exact ⟨t, 8, le_rfl, z.trans y, ⟨_, hp', lr⟩, r.trans rt (by decide) (fun _ x => x), fun a _ => mt a⟩

private theorem lookup_prepare_cold (img : Lookup.ImageAt) {B a : Nat} (hl : l < 3) (fr : Fr F) (hFlo : VM_HI ≤ F)
    (hp : s.pc = Lookup.pc 42) (h : Lookup.Child s p l) (ptr : s.getReg .x14 = W (recordAt l i))
    (fl : Lookup.flag s p l cache) (parent : LR s F (l+1) (l+1) H p)
    (cr : s.getReg .x8 = W (auth0Strip (l+1) up).2) (prev : Reopen.Saved s p (l+1) B a) :
    ∃ t k, k ≤ 30 ∧ ColdSteps s k k t ∧ (∃ h, Hit.Ready t p F l h up cache) ∧
      RegsPreserved allClob s t ∧ MemEqOutside (Lookup.writes l ++ Lookup.scratch F) s t ∧
      Reopen.Saved t p l (heap l i) 0x1260 ∧ Reopen.Saved t p (l+1) B (recordAt l i+8) := by
  obtain ⟨u, z, pu, d, r, m⟩ := lookup_locate_cold img hl hp h ptr
  obtain ⟨v, y, pv, rv, mv, sv, arg⟩ := lookup_save_cold img hl pu d
  have rr : RegsPreserved Lookup.saveCl s v := fun a ha => (rv a).trans (r a ha)
  have f : Lookup.flag v p l cache := by unfold Lookup.flag; rw [rr _ (by decide)]; exact fl
  obtain ⟨t, k, hk, x, ready, rt, mt⟩ := lookup_jump_cold img pv fr hFlo (parent.keep (rr.mono (by decide)))
    ((rr _ (by decide)).trans cr) f (d.same rv)
  have b := fr.num
  have hold : ∀ q < 4, ∀ j < 56, cell t (Reopen.row q+j) = cell v (Reopen.row q+j) := fun q hq j hj =>
    mem_nat mt (by unfold Reopen.row; omega) (by unfold Reopen.row Lookup.scratch; rng; omega)
  refine ⟨t, 14+8+k, by omega, (z.trans y).trans x, ready, rr.trans rt (by decide) (fun _ x => x),
    fun a ha => (mt a (fun b hb => ha b (List.mem_append_right _ hb))).trans
      ((mv a (fun b hb => ha b (List.mem_append_left _ hb))).trans (m a)),
    Lookup.savedKeep sv (hold _ (by omega)), Lookup.savedChange prev ?_ ((hold _ (by omega) 40 (by decide)).trans arg)⟩
  intro j hj hj8 ne
  exact (hold _ (by omega) j hj).trans ((mem_nat mv (by unfold Reopen.row; omega)
    (by unfold Lookup.writes Reopen.row; rng; omega)).trans (m _))

private theorem lookup_init_cold (img : Lookup.ImageAt) {B : Nat} (hl : l < 3) (hp : s.pc = Lookup.pc 0)
    (lr : LR s F (l+1) (l+1) (topH (l+1)) p) (h : Lookup.Parent s p l B) :
    ∃ t k, k ≤ 11 ∧ ColdSteps s k k t ∧ t.pc = Lookup.pc 12 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(Reopen.row (l+1), Reopen.row (l+2)), (0x740400, 0x740408)] s t ∧
      Descend.Tagged t (l+1) ∧ ∃ a, Reopen.Saved t p (l+1) B a := by
  obtain ⟨u, z, pu, r, m⟩ := lookup_dispatch_cold img hp (by omega) lr.x20
  simp only [Nat.succ_ne_zero, if_false] at pu z
  obtain ⟨v, y, pv, x5, tg, rv, mv⟩ := lookup_tag_cold img pu hl ((r _).trans lr.x20)
  have rr : RegsPreserved callerClob s v := fun a ha => (rv a ha).trans (r a)
  have mm : MemEqOutside [(0x740400, 0x740408)] s v := fun a ha => (mv a ha).trans (m a)
  unfold Lookup.Parent at h
  split at h
  next e =>
    subst l B
    rw [if_pos rfl] at pv
    obtain ⟨t, x, pt, rt, mt, sv⟩ := lookup_crown_cold img pv x5 (lr.keep (rr.mono (by decide)))
    refine ⟨t, 11, le_rfl, (z.trans y).trans x, pt, rr.trans rt (fun _ x => x) (fun _ x => x),
      fun a ha => ?_, ?_, _, sv⟩
    · unfold Reopen.row at *; rngat ha
      exact (mt a (by rng; omega)).trans (mm a (by rng; omega))
    · exact (mem_nat mt (by decide) (by rng; decide)).trans tg
  next e =>
    rw [if_neg e] at pv
    refine ⟨v, 5, by decide, z.trans y, pv, rr, fun a ha => mm a (fun b hb => ha b (List.mem_cons_of_mem _ hb)),
      tg, _, Lookup.savedKeep h ?_⟩
    intro j hj
    exact mem_nat mm (by unfold Reopen.row; omega) (by unfold Reopen.row; rng; omega)

theorem lookup_run_cold (img : Lookup.ImageAt) {B : Nat} (hl : l < 3) (fr : Fr F) (hFlo : VM_HI ≤ F)
    (lo : 0xfcfb00+304 ≤ F) (hp : s.pc = Lookup.pc 0)
    (env : Env s seed t3 gd) (stage : Commit.Stage s n (l+1) cache)
    (lr : LR s F (l+1) (l+1) (topH (l+1)) gd.pos)
    (cr : s.getReg .x8 = W (auth0Strip (l+1) up).2) (prev : Lookup.Parent s gd.pos l B) :
    ∃ t k j i, k ≤ 231 ∧ j ≤ 309 ∧ i ≤ n ∧ ColdSteps s k j t ∧
      RegsPreserved allClob s t ∧ MemEqOutside (Lookup.setupR l F) s t ∧
      Env t seed t3 gd ∧ Commit.Stage t n (l+1) cache ∧ Descend.Tagged t (l+1) ∧
      (∃ h, Hit.Ready t gd.pos F l h up cache) ∧ Lookup.Slot t gd.pos l i cache ∧
      Reopen.Saved t gd.pos l (heap l i) 0x1260 ∧ Reopen.Saved t gd.pos (l+1) B (recordAt l i+8) := by
  obtain ⟨u, k, hk, z, pu, r, m, tg, a, sv⟩ := lookup_init_cold img hl hp lr prev
  have em := env.frame m (by unfold Reopen.row; rng; unfold Free RO_MS; simp only; omega)
  obtain ⟨v, y, pv, h, rv, mv⟩ := lookup_fields_cold img hl pu (lr.keep (r.mono (by decide))) em
  have mv' : MemEqOutside [] u v := fun a _ => mv a
  have st := (stage.frame m (by unfold Reopen.row; rng; unfold Commit.Disjoint; simp only; omega)).frame mv' (by simp)
  obtain ⟨w, d, e, i, hd, he, hi, x, pw, slot, fl, ptr, hw, rw', mw⟩ := lookup_probe_cold img hl pv h st
  have rw0 := (r.trans rv (c := callerClob) (fun _ x => x) (fun _ x => x)).trans rw'
    (c := callerClob) (fun _ x => x) (fun _ x => x)
  have same : ∀ a, w.getMem a = u.getMem a := fun a => (mw a).trans (mv a)
  obtain ⟨t, b, hb, q, ready, rt, mt, sv', prev'⟩ := lookup_prepare_cold img hl fr hFlo pw hw ptr fl (lr.keep (rw0.mono (by decide)))
    ((rw0 _ (by decide)).trans cr) (Lookup.savedKeep sv (fun _ _ => same _))
  have mem : MemEqOutside (Lookup.setupR l F) s t := by
    intro a ha
    unfold Lookup.setupR Reopen.row at ha; rngat ha
    simp only [Lookup.writes, Reopen.row, Lookup.scratch, List.cons_append, List.nil_append] at mt
    exact (mt a (by rng; omega)).trans ((same a).trans (m a (by unfold Reopen.row; rng; omega)))
  have sf := Lookup.setup_safe hl fr lo
  have bnd := fr.num
  refine ⟨t, k+24+d+b, k+24+e+b, i, by omega, by omega, hi, ((z.trans y).trans x).trans q,
    rw0.trans rt (by decide) (fun _ x => x), mem, env.frame mem (fun a h => (sf a h).1),
    stage.frame mem (fun a h => (sf a h).2), ?_, ready, ?_, sv', prev'⟩
  · exact (mem_nat mt (by decide) (by simp only [Lookup.writes, Reopen.row, Lookup.scratch, List.cons_append, List.nil_append]; rng; omega)).trans ((same _).trans tg)
  · have m' : MemEqOutside (Lookup.writes l ++ Lookup.scratch F) v t := fun a ha => (mt a ha).trans (mw a)
    exact slot.keep hl (hi.trans stage.bound) m' (by simp only [Lookup.writes, Reopen.row, Lookup.scratch, List.cons_append, List.nil_append]; rng; unfold Commit.Disjoint; simp only; omega)

private theorem lookup_storeCarry_cold (img : Lookup.RouteImage) {s : MachineState} {l : Nat}
    (hpc : s.pc = hsP 80) (hl : l < 4) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) :
    ∃ t, ColdSteps s 8 8 t ∧ t.pc = Lookup.pc 0 ∧ t.getReg .x8 = s.getReg .x12 ∧
      t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l)) = s.getReg .x10 ∧
      t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * l + 8)) = s.getReg .x11 ∧
      RegsPreserved [.x5, .x6, .x8] s t ∧ MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16)] s t := by
  have e4 := shlN (a := l) (k := 4) (by decide) (by omega)
  have a0 : l * 2 ^ 4 + 4256 = 0x10a0 + 16 * l := by omega
  have a1 : l * 2 ^ 4 + 4264 = 0x10a0 + 16 * l + 8 := by omega
  have hvm : VM_LO = 0xfd0000 := rfl
  refine ⟨_, symRun_cold_sound Lookup.routeCarry img s hpc ?_ (by decide) (by decide), rfl, rfl, ?_, ?_,
    SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals evs [Lookup.routeCarry.res, h20, sh4, e4, a0, a1, beq_iff_eq]
  · exact ⟨accN0_safe_lo (by omega) (by omega), accN0_safe_lo (by omega) (by omega)⟩
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact if_pos trivial
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

private theorem lookup_divide_cold (img : Lookup.RouteImage) {t : MachineState} {up : Node}
    (hF : Fr F) (hFlo : VM_HI ≤ F) (hl : l < 4) (h : LR t F l l (topH l) gd.pos) (henv : Env t seed t3 gd)
    (hpc : t.pc = hsP 75) (hn : NodeRegs t .x10 .x11 .x12 up) (hr : InMerkle up) :
    ∃ u k c, k ≤ 661 ∧ c ≤ 667 ∧ ColdSteps t k c u ∧ u.pc = Lookup.pc 0 ∧ Sib u gd.pos F l up ∧
      u.getReg .x8 = BitVec.ofNat 64 (auth0Strip l up).2 ∧
      RegsPreserved pClob t u ∧ MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16), (F + 168, F + 192)] t u := by
  obtain ⟨hlo, hhi, hh16⟩ := hF.num
  obtain ⟨cT0, cT1⟩ := cT_bd hl
  obtain ⟨t1, s1, p1, n1, r1, m1⟩ := b6_run_cold hpc hF.f8 hFlo (by omega) h.x2 hn
  have mv : MetaV t1 (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l := (henv.frame m1 (by rng; unfold Free; simp only; omega)).mt hl
  obtain ⟨t2, s2, p2, v1, v12, r2, m2⟩ := b6a_run_cold p1 hl ((r1 _ (by decide)).trans h.x27) mv
  obtain ⟨t3', k, c, hk, hc, s3, p3, v10, v11, w12, r3, m3⟩ :=
    SgColdLib.divmod128_64_cold t2 p2 (nodeLo0 up) (nodeLo1 up) (htCarryT l) cT0 cT1
      (by rw [r2 _ (by decide), r1 _ (by decide), hn.1]) (by rw [r2 _ (by decide), r1 _ (by decide), hn.2.1]) v12
  rw [v1, ret_hsP (by decide)] at p3
  rw [node_val hr] at v10 v11 w12
  have R3 : RegsPreserved pClob t t3' := (r1.trans r2 (c := pClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
  obtain ⟨t4, s4, p4, v8, c0, c1, r4, m4⟩ := lookup_storeCarry_cold img p3 hl (h.keep R3).x20
  have R : RegsPreserved pClob t t4 := R3.trans r4 (fun _ h => h) (by decide)
  have M : MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16), (F + 168, F + 192)] t t4 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m4 a (by rng; omega), m3, m2, m1 a (by rng; omega)]
  have e16 : ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * l) := by
    rw [show ADDR_CARRY = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]; congr 1; omega
  refine ⟨t4, _, _, by omega, by omega, ((s1.trans s2).trans s3).trans s4, p4, ⟨h.keep R, hr, ?_, ⟨?_, ?_⟩⟩, ?_, R, M⟩
  · exact node_frame m4 (node_frame (rs := []) (fun a _ => (m3 a).trans (m2 a)) n1 (by omega) (by simp)) (by omega) (by rng; omega)
  · rw [e16, c0, v10]; apply BitVec.eq_of_toNat_eq; simp [auth0Strip]
  · rw [e16, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, c1, v11]; rfl
  · rw [v8, w12]; rfl

theorem lookup_start_cold (img : Lookup.RouteImage) {s : MachineState} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} {F : Nat}
    (hF : Fr F) (hFlo : VM_HI ≤ F) (hpc : s.pc = hsP 28) (h2 : s.getReg .x2 = BitVec.ofNat 64 F)
    (h20 : s.getReg .x20 = 3#64) (henv : Env s seed t3 gd) :
    ∃ t k c, k ≤ 702 ∧ c ≤ 708 ∧ ColdSteps s k c t ∧ t.pc = Lookup.pc 0 ∧
      Sib t gd.pos F 3 (sibling gd.pos 3 t3.pair) ∧
      t.getReg .x8 = BitVec.ofNat 64 (auth0Strip 3 (sibling gd.pos 3 t3.pair)).2 ∧
      RegsPreserved allClob s t ∧ MemEqOutside [(0x10d0, 0x10e0), (F+168, F+192)] s t := by
  have hl : 3 < 4 := by decide
  have hlfN := (pos_nums gd.pos hl).1
  obtain ⟨t1, s1, p1, lr1, r1, m1⟩ := start_run_cold hl hpc h2 h20 henv
  have E1 := henv.same m1
  obtain ⟨n1, n2⟩ := sibling_at gd.pos hl E1.top.pair
  change NodeAt t1 (BitVec.ofNat 64 0x50000 + _) _ at n1
  rw [← BitVec.ofNat_add] at n1
  rw [if_pos rfl] at p1
  have n3 : lfN 3 (gd.pos.leafAt 3) < 2048 := lt_of_lt_of_le (lfN_lt 3 hl _ hlfN).1 (by decide)
  obtain ⟨t2, s2, p2, nr, v25, r2, m2⟩ := b3_run_cold p1 n3 lr1.x23 n1
  have lr2 : LR t2 F 3 3 (topH 3) gd.pos := ⟨(r2 _ (by decide)).trans lr1.x2, (r2 _ (by decide)).trans lr1.x20, (r2 _ (by decide)).trans lr1.x21,
    (r2 _ (by decide)).trans lr1.x22, (r2 _ (by decide)).trans lr1.x23, v25, (r2 _ (by decide)).trans lr1.x27⟩
  obtain ⟨u, k, c, hk, hc, s3, p3, sb, v8, r3, m3⟩ := lookup_divide_cold img hF hFlo hl lr2 (E1.same m2) p2 nr n2
  exact ⟨u, _, _, by omega, by omega, (s1.trans s2).trans s3, p3, sb, v8,
    (r1.trans r2 (c := allClob) (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide),
    fun b hb => (m3 b hb).trans ((m2 b).trans (m1 b))⟩

theorem lookup_descend_cold (route : Lookup.RouteImage) {i : Nat} {w : Selected} (hl : l < 3) (hF : Fr F) (hFlo : VM_HI ≤ F)
    (hp : s.pc = 0x4e34#64) (sp : s.getReg .x2 = W F) (tag : Descend.Tagged s (l+1))
    (env : Env s seed t3 gd) (hi : i ≤ REJ_CAP)
    (win : WinAt s l i (htTree l gd.pos.nat) w)
    (ptr : cell s (Reopen.row l + 24) = W (heap l i)) :
    ∃ t k j, k ≤ 712 ∧ j ≤ 718 ∧ ColdSteps s k j t ∧
      t.pc = Lookup.pc 0 ∧ Descend.Tagged t l ∧
      Sib t gd.pos F l (sibling gd.pos l w.pair) ∧
      t.getReg .x8 = W (auth0Strip l (sibling gd.pos l w.pair)).2 ∧ RegsPreserved allClob s t ∧
      MemEqOutside [(0x740400, 0x740408), (0x10a0+16*l, 0x10a0+16*l+16), (F+168, F+192)] s t :=
  resume_descendTo_cold _ (fun lr env pc nr mer => lookup_divide_cold route hF hFlo (by omega) lr env pc nr mer)
    hl hF hp sp tag env hi win ptr

end ColdLookup

/-! #### 6. `TopRun` Descent, Walk, Offer, After, Core, and `attempt_top` -/

section TopAttempt

attribute [local irreducible] PathInv

private theorem activeLeaf_top :
    Hit.ActiveLeafSpecTop SgTreeHyb.HTLEAF_ACTIVE_STEPS_HYB SgTreeHyb.HTLEAF_ACTIVE_CYC_HYB :=
  fun s hpc l tree lf cs cb => SgTreeHyb.htLeaf_active_top s hpc l tree lf cs cb

private theorem descend_layer_top {trS trK : Nat → Nat} (hT : TR.HtTreeUSpecHyb trS trK)
    {s : MachineState} {seed : BitVec 128} {gd : GoodDigest} {t3 : Scheme.Top}
    {F n l H : Nat} {cache : PrefixCache} {up : Node}
    (hF : Fr F) (hFlo : VM_HI + 304 ≤ F) (lo : 0xfcfb00 + 304 ≤ F) (hl : l < 3)
    (env : Env s seed t3 gd) (stage : Commit.Stage s n (l+1) cache) (tag : Descend.Tagged s (l+1))
    (ready : Hit.Ready s gd.pos F l H up cache) :
    TopRun s (signTreeS (againU fullUP) seed gd.pos l up cache) (trS l + 959_600)
      (fun t o c => RegsPreserved allClob s t ∧ Cost c (trK l + 1_021_990) (Hit.blocks l) ∧
        match o with
        | none => MemEqOutside (TR.freshR l F ++ Failure.changes) s t ∧ Descend.Stopped t gd.pos n (l+1) cache
        | some (w, xs, c') => t.pc = 0x4e34#64 ∧ Commit.Stage t n l c' ∧ ActiveAt t l xs ∧
           (∀ ds, SgTop.Fine t3 gd.pos l (openLayer gd.pos l w xs ds)) ∧
           (∀ old, cache.wins.lookup (l, htTree l gd.pos.nat) = some old → w = old) ∧
           ∃ i, i ≤ n ∧ WinAt t l i (htTree l gd.pos.nat) w ∧
             MemEqOutside (TR.freshR l F ++ Commit.ranges l i) s t ∧
             (cache.wins.lookup (l, htTree l gd.pos.nat) = none → i = (wins l cache.wins).length) ∧
             (cache.wins.lookup (l, htTree l gd.pos.nat) ≠ none → MemEqOutside (TR.freshR l F) s t)) := by
  have fine := SgTop.layerFineU t3 seed gd.pos l up cache hl
  unfold Hit.Ready at ready
  rcases e : cache.wins.lookup (l, htTree l gd.pos.nat) with _ | old
  · -- Cache MISS: `TR.tree_round_top` + (`fail_cold` | `route_cold` + `publish_finish_cold`)
    rw [e] at ready
    obtain ⟨hp, lr, wt, h8⟩ := ready
    have hc : (auth0Strip (l+1) up).2 < htCarryT (l+1) := Nat.mod_lt _ (cT_bd (l := l+1) (by omega)).1
    have hrun := (TR.tree_round_top Reopen.installedFresh hT hF hFlo hl hp env lr wt h8 hc).map (Hit.pick gd.pos l (auth0Strip (l+1) up).2 cache)
    rw [← Hit.miss_eq seed up e] at hrun
    have hrun' := topRun_inv hrun fine
    rw [← bind_pure (signTreeS (againU fullUP) seed gd.pos l up cache)]
    refine (hrun'.bind_flat (m₂ := 863_247) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro u o c ⟨⟨r0, ⟨r, m, cost, post⟩, rfl⟩, hfine⟩ _
    obtain ⟨eu, hu, tgu⟩ := Descend.preserved env stage tag m (Descend.fresh_safe hl hF lo)
    unfold TR.Returned at post
    rcases eq : r0.top with _ | ⟨q, a⟩
    · rw [eq] at post; simp only [Hit.pick, eq]
      obtain ⟨t, k, hk, z, rt, mt, done⟩ := descend_fail_cold (by omega) post.1 eu hu tgu r m
      refine topRun_cold_done z (by omega) fun c' _ hc'c hc'b _ => ⟨rt, ?_, mt, done⟩
      exact cost_mono (cost_add cost (show Cost c' (21 * 22) 0 by simp only [Cost, hc'b]; omega)) (by omega) le_rfl
    · rw [eq] at post; simp only [Hit.pick, eq]
      obtain ⟨pu, act, pq, wd, ok, _⟩ := post
      obtain ⟨u1, z1, pu1, x5, x6, ru1, mu1⟩ := descend_route_cold (by omega) pu tgu
      have eq1 : MemEqOutside [] u u1 := fun y _ => mu1 y
      have won : Descend.Won u1 gd.pos n l cache ⟨q, (decodeHWotsTarget (l+1) (auth0Strip (l+1) up).2 a).getD []⟩ r0.active
          {cache with wins := ((l, htTree l gd.pos.nat), ⟨q, (decodeHWotsTarget (l+1) (auth0Strip (l+1) up).2 a).getD []⟩) :: cache.wins} := by
        refine ⟨TreeT.Live.preserve hl act (fun y _ _ => mu1 y), hu.frame eq1 (by simp), (mu1 _).trans tgu, ?_⟩
        rw [e]
        exact ⟨pu1, x5, x6, pair_frame (H := 0x100000) (by omega) (by interval_cases l <;> decide) pq eq1 (by simp),
          wdigs_frame eq1 wd (by interval_cases l <;> decide) (by simp), ok, rfl⟩
      have sp1 : u1.getReg .x2 = W F := (ru1 _ (by decide)).trans ((r _ (by decide)).trans lr.x2)
      have target : cache.wins.lookup (l, htTree l gd.pos.nat) = none → cell u1 (F+192) = W (htTree l gd.pos.nat) := fun _ => by
        have := hF.num; have := TreeT.Live.bounds hl
        unfold cell; rw [mu1]
        refine (mem_nat m (by omega) ?_).trans wt.tree
        simp only [TR.freshR, TR.finishR, uMem, List.cons_append, List.nil_append, ADDR_UB, MS_STATE, RETRY_END]
        rng; omega
      obtain ⟨t, k, j, i, hk, hj, hi, z2, pt, rt, mt, win, act', st', idx, hne⟩ :=
        publish_finish_cold hl hF (by omega) sp1 won target
      have R1 := r.trans ru1 (fun _ x => x) (by decide)
      refine topRun_cold_done (z1.trans z2) (by omega) fun c' _ hc'c hc'b _ =>
        ⟨R1.trans rt (fun _ x => x) (by decide), ?_, pt, st', act',
          hfine _ r0.active _ (by simp only [Hit.pick, eq]; rfl) win.pair.1,
          (fun old h => by cases h),
          i, hi, win, fun y hy => (mt y (fun a ha => hy a (List.mem_append_right _ ha))).trans ((mu1 y).trans (m y (fun a ha => hy a (List.mem_append_left _ ha)))),
          (fun _ => idx e), (fun h => absurd rfl h)⟩
      exact cost_mono (cost_add cost (show Cost c' (20 * (3 + k) + (3 + j)) 0 by simp only [Cost, hc'b]; omega)) (by omega) le_rfl
  · -- Cache HIT: `Hit.hit_run_top` + `Commit.hit_next_cold`
    rw [e] at ready
    obtain ⟨hp, lr⟩ := ready
    have hrun := topRun_inv (Hit.hit_run_top Reopen.installedHit activeLeaf_top up hF (by omega) hl hp env lr e) fine
    rw [← bind_pure (signTreeS (againU fullUP) seed gd.pos l up cache)]
    refine (hrun.bind_flat (m₂ := 63) ?_).conseq
      (by unfold SgTreeHyb.HTLEAF_ACTIVE_STEPS_HYB SgFieldHyb.COEFS_STEPS_TOP; omega) (fun _ _ _ h _ => h)
    rintro u o c ⟨⟨pu, r, m, cost, xs, rfl, act⟩, hfine⟩ _
    have hm_all : MemEqOutside (TR.freshR l F) s u := fun b hb => by
      simp only [TR.freshR, TR.finishR, uMem, List.cons_append, List.nil_append] at hb
      rngat hb; exact m b (by unfold Hit.hitR; rng; omega)
    obtain ⟨_, hu, _⟩ := Descend.preserved env stage tag hm_all (Descend.fresh_safe hl hF lo)
    obtain ⟨i, hi, win⟩ := Descend.existing hl hu e
    obtain ⟨t, z, pt, rt, mt, st'⟩ := Commit.hit_next_cold pu hu
    have eq_t : MemEqOutside [] u t := fun y _ => mt y
    have hb : 13 + htL l * (htW l - 1) ≤ Hit.blocks l := by
      have : 1 ≤ nGrps l := by interval_cases l <;> decide
      unfold Hit.blocks trBl
      have := Nat.mul_le_mul_right (12 * (htL l * (htW l - 1) + 1) + 13) this; omega
    refine topRun_cold_done z (by decide) fun c' _ hc'c hc'b _ =>
      ⟨(r.mono (by decide)).trans rt (fun _ x => x) (by decide), ?_, pt, st',
        TreeT.Live.preserve hl act (fun a _ _ => mt a),
        hfine old xs cache rfl (Commit.keepWin hl (le_trans (Nat.le_of_lt hi) hu.bound) eq_t (by simp) win).pair.1,
        fun v hv => Option.some.inj hv,
        i, le_of_lt hi, Commit.keepWin hl (le_trans (Nat.le_of_lt hi) hu.bound) eq_t (by simp) win,
        fun y hy => (mt y).trans (hm_all y (fun a ha => hy a (List.mem_append_left _ ha))),
        (fun h => by cases h),
        fun _ y hy => (mt y).trans (hm_all y hy)⟩
    have hc_ok : SgTreeHyb.HTLEAF_ACTIVE_CYC_HYB + SgFieldHyb.COEFS_CYC_TOP + 483 + 63 ≤ trK l + 1_021_990 := by
      unfold SgTreeHyb.HTLEAF_ACTIVE_CYC_HYB SgFieldHyb.COEFS_CYC_TOP; omega
    exact cost_mono (cost_add cost (show Cost c' 63 0 by simp only [Cost, hc'b]; omega)) hc_ok hb

private theorem nat_cold_step3 {k k0 a b c x : Nat}
    (hk : k ≤ k0) (h : 21 * k0 + a + b ≤ c) : 21 * k + (x + a) + b ≤ x + c := by omega

private theorem nat_cold_cyc2 {k j k0 j0 a b x : Nat}
    (hk : k ≤ k0) (hj : j ≤ j0) (h : 20 * k0 + j0 + a ≤ b) : 20 * k + j + (x + a) ≤ x + b := by omega

private theorem nat_add_le {x a b c : Nat} (h : a + b ≤ c) : (x + a) + b ≤ x + c := by omega

private theorem nat_walk_sum3 {x0 x1 x2 a b : Nat}
    (h : a + a + a ≤ b) : (x2 + a) + ((x1 + a) + (x0 + a)) ≤ x0 + x1 + x2 + b := by omega

private theorem nat_walk_k1 {x0 x1 x2 a b : Nat}
    (h : a ≤ b) : (x2 + a) + 0 ≤ x0 + x1 + x2 + b := by omega

private theorem nat_walk_k2 {x0 x1 x2 a b : Nat}
    (h : a + a ≤ b) : (x2 + a) + ((x1 + a) + 0) ≤ x0 + x1 + x2 + b := by omega

private theorem nat_walk_k3 {x0 x1 x2 a b : Nat}
    (h : a + a + a ≤ b) : (x2 + a) + ((x1 + a) + ((x0 + a) + 0)) ≤ x0 + x1 + x2 + b := by omega

private theorem nat_core_sum {x y a b c : Nat}
    (h : a + b ≤ c) : (x + a) + (y + b) ≤ x + y + c := by omega

private theorem nat_pack_le {x p a b c d : Nat}
    (h : a + b ≤ c + d) : (x + a) + (p + b) ≤ (x + c) + (p + d) := by omega

private theorem lookup_step_top {trS trK : Nat → Nat} (hT : TR.HtTreeUSpecHyb trS trK)
    (img : Lookup.ImageAt) (route : Lookup.RouteImage)
    {s : MachineState} {seed : BitVec 128} {gd : GoodDigest} {t3 : Scheme.Top}
    {F n l B : Nat} {cache : PrefixCache} {up : Node}
    (hl : l < 3) (fr : Fr F) (hFlo : VM_HI + 304 ≤ F) (lo : 0xfcfb00 + 304 ≤ F)
    (h : Lookup.Linked s seed t3 gd F n (l+1) cache up) (prev : Lookup.Parent s gd.pos l B) :
    TopRun s (signTreeS (againU fullUP) seed gd.pos l up cache) (trS l + 979_410)
      (fun t o c => RegsPreserved allClob s t ∧ Cost c (trK l + 1_041_880) (Hit.blocks l) ∧
        match o with
        | none => MemEqOutside (Lookup.failedR l F) s t ∧ Descend.Stopped t gd.pos n (l+1) cache
        | some (w, xs, c') => Lookup.Linked t seed t3 gd F n l c' (sibling gd.pos l w.pair) ∧
           Descend.Tagged t l ∧
           ∃ i, i ≤ n ∧ MemEqOutside (Lookup.stepR l i F) s t ∧
             Descend.Stored t gd.pos t3 l i 0x1260 w xs ∧
             Reopen.Saved t gd.pos (l+1) B (recordAt l i+8)) := by
  obtain ⟨u, k, j, i, hk, hj, hi, z, r, m, e, st, tg, ⟨H, ready⟩, slot, sv, parent⟩ :=
    lookup_run_cold img hl fr (by omega) lo h.hp h.env h.stage h.sib.lr h.cr prev
  have hlayer := descend_layer_top hT fr hFlo lo hl e st tg ready
  have hpre := TopRun.steps_then z hlayer
  rw [← bind_pure (signTreeS (againU fullUP) seed gd.pos l up cache)]
  refine (hpre.bind_flat (m₂ := 14_952) ?_).conseq (nat_cold_step3 hk (by decide)) (fun _ _ _ h _ => h)
  rintro v o c ⟨c0, c1, _, hc0c, hc0b, _, ⟨rv, cost, out⟩, _, rfl⟩ _
  have R1 := r.trans rv (fun _ x => x) (fun _ x => x)
  have cpre : Cost (c0.add c1) (trK l + 1_026_919) (Hit.blocks l) :=
    cost_add_cold cost hc0c hc0b (nat_cold_cyc2 hk hj (by decide))
  rcases o with _ | ⟨w, xs, c'⟩
  · refine topRun_cold_done (PSteps.refl v) (by decide) fun c' _ hc'c hc'b _ =>
      ⟨R1, cost_mono (cost_add cpre (show Cost c' 0 0 by simp only [Cost, hc'b]; omega)) (nat_add_le (by decide)) le_rfl,
       Lookup.combined m out.1, out.2⟩
  · obtain ⟨pv, st', act, fine, old, b, _, win, mv, miss, hit⟩ := out
    have bi := hi.trans h.stage.bound
    obtain ⟨win', mt⟩ := Lookup.matchSlot hl bi fr lo slot old win mv miss hit
    have sf := Lookup.selectedSafe hl bi fr lo
    have dis := fun a ha => (sf a ha).2
    have ev' := e.frame mt (fun a ha => (sf a ha).1)
    have tgv := (mem_nat mt (by decide) fun a ha => by have := dis a ha; omega).trans tg
    have sv' := Lookup.hold (by omega) sv mt dis
    have par' := Lookup.hold (by omega) parent mt dis
    have bound := hi.trans st'.bound
    obtain ⟨t, kd, jd, hkd, hjd, zd, pt, tag', sib, cr', rt, md⟩ :=
      lookup_descend_cold route hl fr (by omega) pv ((R1 _ (by decide)).trans h.sib.lr.x2) tgv ev' bound win' sv'.heap
    have sfa := Lookup.advanceSafe hl fr lo
    have keep := fun a ha => (sfa a ha).2.1
    refine topRun_cold_done zd (Nat.mul_le_mul_left 21 hkd) fun c' _ hc'c hc'b _ =>
      ⟨R1.trans rt (fun _ x => x) (fun _ x => x),
       cost_mono (cost_add cpre (show Cost c' 14_958 0 by
         simp only [Cost, hc'b, Nat.mul_zero, Nat.add_zero]
         exact ⟨Nat.le_trans hc'c (Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 20 hkd) hjd) (by decide)), le_rfl⟩))
         (nat_add_le (by decide)) le_rfl,
       ⟨pt, ev'.frame md (fun a ha => (sfa a ha).1), st'.frame md keep, sib, cr'⟩, tag',
       i, hi, Lookup.combined (Lookup.combined m mt) md,
       ⟨bound, Commit.keepWin hl bound md (fun a ha => (keep a ha).2.2) win',
        Lookup.saveAfter hl (by omega) fr lo sv' md,
        TreeT.Live.preserve hl act (fun a _ _ => md a (fun x hx => by have := (sfa x hx).2.2.2; have := TreeT.Live.bounds hl; omega)),
        sib.rem, fine⟩,
       Lookup.saveAfter hl (by omega) fr lo par' md⟩

private theorem walkRun_top {trS trK : Nat → Nat} (hT : TR.HtTreeUSpecHyb trS trK)
    (img : Lookup.ImageAt) (route : Lookup.RouteImage)
    {s : MachineState} {seed : BitVec 128} {gd : GoodDigest} {t3 : Scheme.Top}
    {F n : Nat} {cache : PrefixCache}
    (fr : Fr F) (hFlo : VM_HI + 304 ≤ F) (lo : 0xfcfb00 + 304 ≤ F)
    (h : Lookup.Linked s seed t3 gd F n 3 cache (sibling gd.pos 3 t3.pair)) :
    TopRun s (Lookup.walk seed t3 gd.pos cache) (trS 0 + trS 1 + trS 2 + 2_938_230)
      (fun t o c => Lookup.Span F n s t c (trK 0 + trK 1 + trK 2 + 3_125_640) Lookup.walkBlocks ∧
        match o with
        | .inl c' => Lookup.Rejected t n c'
        | .inr x => Lookup.AtF t seed t3 gd F n x) := by
  unfold Lookup.walk Lookup.walkBlocks
  have two := lookup_step_top hT img route (B := topH 3) (l := 2) (by decide) fr hFlo lo h rfl
  refine (two.bind_flat (m₂ := trS 1 + 979_410 + (trS 0 + 979_410)) ?_).conseq (nat_walk_sum3 (by decide)) (fun _ _ _ h _ => h)
  rintro u o c ⟨r2, cost2, out⟩ _
  rcases o with _ | ⟨w2, a2, c2⟩
  · have x : Lookup.Span F n s u c (trK 2 + 1_041_880) (Hit.blocks 2) := ⟨r2, Lookup.widenFail (by decide) out.1, cost2⟩
    refine topRun_cold_done (PSteps.refl u) (Nat.zero_le _) fun c' _ hc'c hc'b _ =>
      ⟨⟨x.regs, x.mem, cost_mono (cost_add x.price (show Cost c' 0 0 by simp only [Cost, hc'b]; omega))
        (nat_walk_k1 (by decide)) (by omega)⟩, out.2⟩
  obtain ⟨hu, _, i2, b2, m2, st2, top⟩ := out
  have x : Lookup.Span F n s u c (trK 2 + 1_041_880) (Hit.blocks 2) := ⟨r2, Lookup.widenStep (by decide) b2 m2, cost2⟩
  have one := lookup_step_top hT img route (B := heap 2 i2) (l := 1) (by decide) fr hFlo lo hu st2.saved
  refine one.bind_flat (m₂ := trS 0 + 979_410) ?_
  rintro v o d ⟨r1, cost1, out⟩ _
  rcases o with _ | ⟨w1, a1, c1⟩
  · have y : Lookup.Span F n u v d (trK 1 + 1_041_880) (Hit.blocks 1) := ⟨r1, Lookup.widenFail (by decide) out.1, cost1⟩
    have xy := x.trans y
    refine topRun_cold_done (PSteps.refl v) (Nat.zero_le _) fun c' _ hc'c hc'b _ =>
      ⟨⟨xy.regs, xy.mem, cost_mono (cost_add x.price (cost_add y.price (show Cost c' 0 0 by simp only [Cost, hc'b]; omega)))
        (nat_walk_k2 (by decide)) (by omega)⟩, out.2⟩
  obtain ⟨hv, _, i1, b1, m1, st1, sv2⟩ := out
  have y : Lookup.Span F n u v d (trK 1 + 1_041_880) (Hit.blocks 1) := ⟨r1, Lookup.widenStep (by decide) b1 m1, cost1⟩
  have bi1 := b1.trans h.stage.bound
  have st2' := Lookup.older (by decide) (by decide) (by decide) bi1 fr lo st2 m1 sv2
  have top' := Lookup.olderSaved (by decide) (by decide) (by decide) bi1 fr lo top m1
  have zero := lookup_step_top hT img route (B := heap 1 i1) (l := 0) (by decide) fr hFlo lo hv st1.saved
  refine zero.bind_flat (m₂ := 0) ?_
  rintro t o e ⟨r0, cost0, out⟩ _
  rcases o with _ | ⟨w0, a0, c0⟩
  · have z : Lookup.Span F n v t e (trK 0 + 1_041_880) (Hit.blocks 0) := ⟨r0, Lookup.widenFail (by decide) out.1, cost0⟩
    have xyz := x.trans (y.trans z)
    refine topRun_cold_done (PSteps.refl t) (by decide) fun c' _ hc'c hc'b _ =>
      ⟨⟨xyz.regs, xyz.mem, cost_mono (cost_add x.price (cost_add y.price (cost_add z.price (show Cost c' 0 0 by simp only [Cost, hc'b]; omega))))
        (nat_walk_k3 (by decide)) (by omega)⟩, out.2⟩
  obtain ⟨ht, tag, i0, b0, m0, st0, sv1⟩ := out
  have z : Lookup.Span F n v t e (trK 0 + 1_041_880) (Hit.blocks 0) := ⟨r0, Lookup.widenStep (by decide) b0 m0, cost0⟩
  have xyz := x.trans (y.trans z)
  have bi0 := b0.trans h.stage.bound
  have st1' := Lookup.older (by decide) (by decide) (by decide) bi0 fr lo st1 m0 sv1
  have sv2' := Lookup.olderSaved (by decide) (by decide) (by decide) bi0 fr lo st2'.saved m0
  have st2'' := Lookup.older (by decide) (by decide) (by decide) bi0 fr lo st2' m0 sv2'
  have top'' := Lookup.olderSaved (by decide) (by decide) (by decide) bi0 fr lo top' m0
  refine topRun_cold_done (PSteps.refl t) (by decide) fun c' _ hc'c hc'b _ =>
    ⟨⟨xyz.regs, xyz.mem, cost_mono (cost_add x.price (cost_add y.price (cost_add z.price (show Cost c' 0 0 by simp only [Cost, hc'b]; omega))))
      (nat_walk_k3 (by decide)) (by omega)⟩,
     ⟨ht, tag, i0, i1, i2, st0, st1', st2'', top''⟩⟩

private theorem lookup_offer_top {bgS bgK : Nat} (hBG : Offer.BgsSpecTop bgS bgK) (img : Lookup.ImageAt)
    {s : MachineState} {seed : BitVec 128} {gd : GoodDigest} {t3 : Scheme.Top}
    {F n : Nat} {x : Lookup.Chosen}
    (fr : Fr F) (hFlo : VM_HI + 272 ≤ F) (lo : 0xfcfb00 + 304 ≤ F)
    (h : Lookup.AtF s seed t3 gd F n x) :
    TopRun s (ftsOfferU (againU fullUP) seed gd (sibling gd.pos 0 x.w0.pair)) (bgS + 1_578)
      (fun t o c => Lookup.Span F n s t c (bgK + 1_578) (BG_BL + 1) ∧
        match o with
        | none => Lookup.Rejected t n (x.cache.mark gd.pos 0)
        | some (f, ds) => MemEqOutside (Offer.offerR F gd.pos.uLog) s t ∧
          t.pc = Reopen.entry 0 ∧ FtsInMem t gd f ∧ Got t 0 0 ds ∧ SgTop.FtsFine gd.pos.uLog f) := by
  have a := h.link
  obtain ⟨u, z, pu, r, m⟩ := lookup_dispatch_cold img (l := 0) a.hp (by decide) a.sib.lr.x20
  simp only [↓reduceIte] at z pu
  have same : MemEqOutside [] s u := fun a _ => m a
  have lr := a.sib.lr.keep (t := u) (fun d _ => r d)
  have st := a.stage.frame same (by simp)
  have run := topRun_inv
    (Offer.offer_run_top Reopen.installedOffer hBG (up := sibling gd.pos 0 x.w0.pair) fr hFlo pu (a.env.same m) lr ((r _).trans a.cr))
    (@SgTop.ftsFineU seed gd (sibling gd.pos 0 x.w0.pair))
  have hpre := TopRun.steps_then z run
  rw [← bind_pure (ftsOfferU (againU fullUP) seed gd (sibling gd.pos 0 x.w0.pair))]
  refine (hpre.bind_flat (m₂ := 462) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro v o c ⟨c0, c1, _, hc0c, hc0b, _, ⟨⟨rv, mv, cost, out⟩, fine⟩, _, rfl⟩ _
  have cpre : Cost (c0.add c1) (bgK + 1_116) (BG_BL + 1) := cost_add_cold cost hc0c hc0b (by omega)
  have R1 : RegsPreserved allClob s v := fun d hd => (rv d hd).trans (r d)
  obtain ⟨ev, hv, tgv⟩ := Descend.preserved (a.env.same m) st ((m _).trans h.tag) mv (Descend.offer_safe fr lo gd.pos)
  rcases o with _ | ⟨f, ds⟩
  · obtain ⟨t, k, hk, zf, rt, mt, done⟩ := descend_fail_cold (by decide) out ev hv tgv rv mv
    refine topRun_cold_done zf (by omega) fun c' _ hc'c hc'b _ =>
      ⟨⟨fun d hd => (rt d hd).trans (r d),
        Lookup.widenOffer gd.pos (fun d hd => (mt d hd).trans (m d)),
        cost_mono (cost_add cpre (show Cost c' 462 0 by simp only [Cost, hc'b]; omega)) (by omega) le_rfl⟩, done⟩
  · obtain ⟨pv, hf, d⟩ := out
    obtain ⟨t, zr, pt, _, _, rt, mt⟩ := descend_route_cold (by decide) pv tgv
    have eq : MemEqOutside [] v t := fun y _ => mt y
    have mem : MemEqOutside (Offer.offerR F gd.pos.uLog) s t := fun y hy => (mt y).trans ((mv y hy).trans (m y))
    refine topRun_cold_done zr (by decide) fun c' _ hc'c hc'b _ =>
      ⟨⟨R1.trans rt (fun _ x => x) (by decide),
        Lookup.widenOffer gd.pos (fun y hy => mem y fun b hb => hy b (List.mem_append_left _ hb)),
        cost_mono (cost_add cpre (show Cost c' 63 0 by simp only [Cost, hc'b]; omega)) (by omega) le_rfl⟩,
       mem, pt, Offer.saved fr hf (fun a _ => mt a),
       ⟨(mt _).trans d.ctr, wdigs_frame eq d.wd (by decide) (by simp), d.lt⟩, fine f ds rfl⟩

private theorem afterRun_top {bgS bgK : Nat} (hBG : Offer.BgsSpecTop bgS bgK) (img : Lookup.ImageAt)
    {s : MachineState} {seed : BitVec 128} {gd : GoodDigest} {t3 : Scheme.Top}
    {F n : Nat} {x : Lookup.Chosen} {r : MRVal}
    (fr : Fr F) (hFlo : VM_HI + 272 ≤ F) (lo : 0xfcfb00 + 304 ≤ F)
    (h : Lookup.AtF s seed t3 gd F n x) (inp : Lookup.Inputs s gd.pos t3 F) :
    TopRun s (Lookup.after seed t3 gd r x) (bgS + 157_362) (fun t o c =>
      Lookup.Result s t F n t3 gd r o c (bgK + 154_590) Lookup.afterBlocks) := by
  unfold Lookup.after Lookup.afterBlocks
  refine ((lookup_offer_top hBG img fr hFlo lo h).bind_flat (m₂ := 155_784) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro u o c ⟨span, out⟩ _
  rcases o with _ | ⟨f, ds⟩
  · refine topRun_cold_done (PSteps.refl u) (by decide) fun c' _ hc'c hc'b _ =>
      ⟨span.regs, Lookup.finalFrame span.mem,
       cost_mono (cost_add span.price (show Cost c' 0 0 by simp only [Cost, hc'b]; omega)) (by omega) (by omega), out⟩
  obtain ⟨m, pu, fm, got, fine⟩ := out
  obtain ⟨i0, i1, i2, h0, h1, h2, sv⟩ := h.rows
  have sf := Descend.offer_safe fr lo gd.pos
  have e := h.link.env.frame m (fun a ha => (sf a ha).2.1)
  have sp := (span.regs _ (by decide)).trans h.link.sib.lr.x2
  have io := inp.keep fr lo h.link.stage.bound span.mem
  obtain ⟨p0, d1⟩ := (Lookup.offerKeep (by decide) fr lo h0 m).pending (by decide) (Deferred.fromF got.wd got.lt)
  obtain ⟨p1, d2⟩ := (Lookup.offerKeep (by decide) fr lo h1 m).pending (by decide) d1
  obtain ⟨p2, _⟩ := (Lookup.offerKeep (by decide) fr lo h2 m).pending (by decide) d2
  have p3 := Reopen.crown h2.bound (Lookup.offerKeep (by decide) fr lo h2 m).win
    (Lookup.hold (by decide) sv m (fun a ha => (sf a ha).2.2)) io.rem
  have run := topRun_inv (Reopen.runToPack_top fr (by omega) pu sp io.pt e io.top fm p0 p1 p2 p3)
    (SgTop.topFineU seed t3 gd.pos x.w2.word e.top.pair.1 io.top.range)
  refine run.bind_flat (m₂ := 0) ?_
  rintro t o d ⟨⟨pt, hf, layers, rt, mt, pay⟩, topFine⟩ _
  have mem := Lookup.openFrame (n := n) gd.pos mt
  have ho : ∀ l < 4, SgTop.Fine t3 gd.pos l (Reopen.layers gd.pos x.w0 x.w1 x.w2 x.a0 x.a1 x.a2 ds o l) := fun l hl => by
    interval_cases l
    · exact h0.fine ds
    · exact h1.fine x.w0.word
    · exact h2.fine x.w1.word
    · exact topFine
  refine topRun_cold_done (PSteps.refl t) (by decide) fun c' _ hc'c hc'b _ =>
    ⟨span.regs.trans rt (fun _ x => x) (fun _ x => x),
     fun a ha => (mem a ha).trans (Lookup.finalFrame span.mem a ha),
     cost_mono (cost_add span.price (cost_add pay (show Cost c' 0 0 by simp only [Cost, hc'b]; omega))) (by omega) (by omega),
     pt, f, Reopen.layers gd.pos x.w0 x.w1 x.w2 x.a0 x.a1 x.a2 ds o, fine, ho, hf, layers, rfl⟩

private theorem coreRun_top {trS trK : Nat → Nat} {bgS bgK : Nat}
    (hT : TR.HtTreeUSpecHyb trS trK) (hBG : Offer.BgsSpecTop bgS bgK)
    (img : Lookup.ImageAt) (route : Lookup.RouteImage)
    {s : MachineState} {seed : BitVec 128} {gd : GoodDigest} {t3 : Scheme.Top}
    {F n : Nat} {cache : PrefixCache} {r : MRVal}
    (fr : Fr F) (hFlo : VM_HI + 304 ≤ F) (lo : 0xfcfb00 + 304 ≤ F)
    (h : Lookup.Linked s seed t3 gd F n 3 cache (sibling gd.pos 3 t3.pair))
    (inp : Lookup.Inputs s gd.pos t3 F) :
    TopRun s (Lookup.core seed t3 gd r cache) (trS 0 + trS 1 + trS 2 + bgS + 3_095_592)
      (fun t o c => Lookup.Result s t F n t3 gd r o c
        (trK 0 + trK 1 + trK 2 + bgK + 3_280_230) (Lookup.walkBlocks + Lookup.afterBlocks)) := by
  unfold Lookup.core
  refine ((walkRun_top hT img route fr hFlo lo h).bind_flat (m₂ := bgS + 157_362) ?_).conseq (nat_core_sum (by decide)) (fun _ _ _ h _ => h)
  rintro u o c ⟨span, out⟩ _
  rcases o with c' | x
  · refine topRun_cold_done (PSteps.refl u) (Nat.zero_le _) fun c'' _ hc'c hc'b _ =>
      ⟨span.regs, Lookup.finalFrame span.mem,
       cost_mono (cost_add span.price (show Cost c'' 0 0 by simp only [Cost, hc'b]; omega))
         (Nat.le_trans (Nat.add_zero _).le (Nat.add_le_add (Nat.le_add_right _ _) (by decide))) (by omega), out⟩
  refine (afterRun_top hBG img (r := r) (x := x) fr (by omega) lo out (inp.keep fr lo h.stage.bound span.mem)).conseq le_rfl ?_
  rintro t o d ⟨rt, mt, price, br⟩ _
  exact ⟨span.regs.trans rt (fun _ x => x) (fun _ x => x),
    fun a ha => (mt a ha).trans (Lookup.finalFrame span.mem a ha),
    cost_mono (cost_add span.price price) (nat_core_sum (by decide)) le_rfl, br⟩

private theorem frame_restore_cold {s0 s : MachineState} {F n : Nat}
    (h : Lookup.Frame s0 s F n) (hFlo : VM_HI ≤ F) (hp : s.pc = hsP 243) :
    ∃ t, ColdSteps s 17 17 t ∧ Ret s0 t callerClob (Lookup.callerR s0 n) ∧
      t.getReg .x10 = s.getReg .x10 ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, z, pc, flag, rg, mem⟩ := exitSpec_cold s0 s F h.fr hFlo hp h.initial h.sp h.saved h.regs
  exact ⟨t, z, ⟨pc, rg, fun a ha => (mem a).trans (h.mem a ha)⟩, flag, mem⟩

private theorem frame_reject_cold {s0 s : MachineState} {F n : Nat} {cache : PrefixCache}
    (h : Lookup.Frame s0 s F n) (hFlo : VM_HI ≤ F) (bad : Lookup.Rejected s n cache) :
    ∃ t, ColdSteps s 17 17 t ∧ Ret s0 t callerClob (Lookup.callerR s0 n) ∧
      t.getReg .x10 = 0#64 ∧ PrefixAt t (n+1) cache := by
  obtain ⟨t, z, ret, flag, mem⟩ := frame_restore_cold h hFlo bad.1
  exact ⟨t, z, ret, flag.trans bad.2.1, Commit.frame (rs := []) bad.2.2 (fun a _ => mem a) (by simp)⟩

private theorem frame_pack_top {s0 s : MachineState} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    {r : MRVal} {F n : Nat} {f : FtsOut} {o : Nat → LayerOut}
    (h : Lookup.Frame s0 s F n) (hFlo : VM_HI + 80 ≤ F)
    (ret : Return.ImageAt) (env : Env s0 seed t3 gd)
    (r0 : s0.getMem ADDR_R97 = r.extractLsb' 0 64)
    (r1 : s0.getMem (ADDR_R97 + 8#64) = (r.extractLsb' 64 SALT_HI).setWidth 64)
    (carry : W2At s0 ADDR_CARRY (authTopStrip (topSib t3 gd.pos.lf3.val)).1)
    (hp : s.pc = hsP 242) (hf : SgTop.FtsFine gd.pos.uLog f)
    (ho : ∀ l < 4, SgTop.Fine t3 gd.pos l (o l)) (fm : FtsInMem s gd f)
    (lm : ∀ l < 4, LayerInMem s gd.pos l (o l)) :
    TopRun s (pure ()) (PackP.PACK_HYB_CYC + 441) (fun t _ c =>
      Ret s0 t callerClob (Lookup.callerR s0 n) ∧ t.getReg .x10 = 1#64 ∧
      Cost c (PackP.PACK_HYB_CYC + 441) 0 ∧
      readBuffer t 80 S_BYTES = encodeSig (mkSig r gd.pos f o)) := by
  have salt (a : Word) (ha : 0x1060 ≤ a.toNat ∧ a.toNat < 0x1070) := h.mem a (fun v hv => by have := (h.safe v hv).2.1; omega)
  have up (a : Word) (ha : 0x1090 ≤ a.toNat ∧ a.toNat < 0x10a0) := h.mem a (fun v hv => by have := (h.safe v hv).2.2; omega)
  have hrun := return_success_top ret (r := r) hp h.fr hFlo h.sp (h.env env)
    ((salt _ (by decide)).trans r0) ((salt _ (by decide)).trans r1)
    ⟨(up _ (by decide)).trans carry.1, (up _ (by decide)).trans carry.2⟩ hf ho fm lm
  have b := h.fr.num
  have bound : F+224 < 2^64 := by omega
  have sp : (s.getReg .x2).toNat = F := by rw [h.sp]; exact bv_ofNat_toNat_of_lt (by omega)
  refine (hrun.then_steps_var (M := 17) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro u _ c ⟨pu, flag, rg, m, hc, buf⟩ _
  have fr := h.extend (rg.mono (by decide)) m (by simp only [stk, sp]; rng; omega) (by
    apply m.mono; intro a ha; unfold Lookup.callerR at ha
    simp only [stk, h.initial, Lookup.W, bv_ofNat_toNat_of_lt bound] at ha
    simp only [stk, sp]; rngat ha; omega)
  obtain ⟨t, y, rt, x, mem⟩ := frame_restore_cold fr (by omega) pu
  refine ⟨17, 17, t, le_rfl, y, fun hk hc' _ hcle => ⟨rt, x.trans flag, ?_, ?_⟩⟩
  · obtain ⟨hca, hcb⟩ := hc
    have hcb0 : c.blocks = 0 := Nat.eq_zero_of_le_zero hcb
    simp only [Cost, ExecCost.add, hcb0, Nat.mul_zero, Nat.add_zero] at hca hcb ⊢
    exact ⟨by omega, hcb⟩
  · rw [← buf]; simp only [readBuffer, MachineState.getByte, mem]

private theorem screenRun_cold (ret : Return.ImageAt) {s : MachineState} {seed : BitVec 128}
    {t3 : Scheme.Top} {gd : GoodDigest} {n : Nat} {cache : PrefixCache}
    (hp : s.pc = SG_PC_ht_sign) (env : Env s seed t3 gd) (top : SparseCacheAt s t3)
    (stack : StackSignSafe s 640) (hi : (s.getReg .x2).toNat ≤ RO_MS) (hn : n ≤ REJ_CAP) (pref : PrefixAt s n cache) :
    ∃ t F k j, k ≤ 350 ∧ j ≤ 500 ∧ VM_HI + 416 ≤ F ∧ ColdSteps s k j t ∧ Lookup.Frame s t F n ∧
      PT t F (laySlot gd.pos 0) ∧ SparseCacheAt t t3 ∧ Commit.Stage t n 3 cache ∧
      if cache.failed gd.pos then t.pc = hsP 243 ∧ t.getReg .x10 = 0#64
      else t.pc = hsP 28 ∧ t.getReg .x20 = 3#64 := by
  let F := (s.getReg .x2).toNat - 224
  have b := stack.1.2
  have hs := stack.2
  have eq : (s.getReg .x2).toNat = F+224 := by unfold F; omega
  have ini : s.getReg .x2 = W (F+224) := by rw [← eq, W, BitVec.ofNat_toNat]; simp
  have low : 0xfcfb00+304 ≤ F := by omega
  have hFlo : VM_HI + 416 ≤ F := by omega
  have fr : Fr F := ⟨by have := stack.1.1.1; omega, by have := stack.1.1.2.1; omega, by omega⟩
  have a := fr.num
  obtain ⟨u, z, pu, sp, sv, pt, rg, m⟩ := TR.beforeScreen_cold hp fr.f8 (by omega) (by omega) ini
    (SgTop.uLog_le gd.pos).2 env.gd.uLog
  have e := env.frame m (by unfold Free; rng; omega)
  have pr := Commit.frame pref m (by unfold Commit.Disjoint; rng; omega)
  obtain ⟨t, k, j, hk, hj, y, r, mt, st, out⟩ := return_enter_cold ret pu e.gd hn pr
  have mem : MemEqOutside [(F, F+168)] s t := fun v hv => (mt v).trans (m v hv)
  refine ⟨t, F, _, _, by show 27+k ≤ 350; omega, by show 27+j ≤ 500; omega, hFlo, z.trans y,
    ⟨fr, low, hn, ini, (r _ (by decide)).trans sp, fun i h => (mt _).trans (sv i h),
    rg.trans r (by decide) (by decide), ?_⟩, (mt _).trans pt, top.frame ?_, st, out⟩
  · apply mem.mono; intro w hw; unfold Lookup.callerR at hw; simp only [stk, eq] at hw; rngat hw; omega
  · rintro w ⟨h1, h2⟩; exact mem w (by rng; omega)

private theorem startRun_cold (route : Lookup.RouteImage) {s0 s : MachineState} {seed : BitVec 128}
    {t3 : Scheme.Top} {gd : GoodDigest} {F n : Nat} {cache : PrefixCache}
    (h : Lookup.Frame s0 s F n) (hFlo : VM_HI ≤ F) (env : Env s0 seed t3 gd)
    (pt : PT s F (laySlot gd.pos 0)) (top : SparseCacheAt s t3) (st : Commit.Stage s n 3 cache)
    (hp : s.pc = hsP 28) (tag : s.getReg .x20 = 3#64) :
    ∃ t k j, k ≤ 702 ∧ j ≤ 708 ∧ ColdSteps s k j t ∧ Lookup.Frame s0 t F n ∧
      Lookup.Linked t seed t3 gd F n 3 cache (sibling gd.pos 3 t3.pair) ∧ Lookup.Inputs t gd.pos t3 F := by
  obtain ⟨t, k, j, hk, hj, z, pc, sib, cr, rg, m⟩ := lookup_start_cold route h.fr hFlo hp h.sp tag (h.env env)
  have b := h.fr.num
  have low := h.lo
  have bound : F+224 < 2^64 := by omega
  have frame := h.extend rg m (by rng; omega) (by
    apply m.mono; intro a ha; unfold Lookup.callerR at ha
    simp only [stk, h.initial, Lookup.W, bv_ofNat_toNat_of_lt bound] at ha; rngat ha; omega)
  refine ⟨t, k, j, hk, hj, z, frame, ⟨pc, frame.env env, st.frame m ?_, sib, cr⟩,
    pt.frame m (by omega) (by rng; omega), top.frame ?_, sib.rem⟩
  · unfold Commit.Disjoint; rng; omega
  · rintro a ⟨h1, h2⟩; exact m a (by rng; omega)

private theorem nat_rej_step {k x : Nat} (hk : k ≤ 350) :
    21 * (k + 17) ≤ x + 4_800_000 := by omega

private theorem nat_rej_cyc {k j x : Nat} (hk : k ≤ 350) (hj : j ≤ 500) :
    20 * (k + 17) + (j + 17) ≤ x + 3_303_000 := by omega

theorem attempt_top {trS trK : Nat → Nat} {bgS bgK : Nat}
    (hT : TR.HtTreeUSpecHyb trS trK) (hBG : Offer.BgsSpecTop bgS bgK)
    (ret : Return.ImageAt) (img : Lookup.ImageAt) (route : Lookup.RouteImage) :
    SgTop.SparseHtSignSpecTopAt
      (trK 0 + trK 1 + trK 2 + bgK + 3_303_000)
      (PackP.PACK_HYB_CYC + 100)
      (trS 0 + trS 1 + trS 2 + bgS + 4_800_000) := by
  intro s seed t3 gd r n cache hp ro ms dg sk top sparse dp stack hi salt0 salt1 upper _ hn pref _
  let env : Env s seed t3 gd := ⟨ro, ms, dg, sk, top, dp⟩
  obtain ⟨u, F, k, j, hk, hj, hFlo, z, h, pt, sp, st, out⟩ := screenRun_cold ret hp env sparse stack hi hn pref
  rw [Lookup.attempt_eq]
  by_cases b : cache.failed gd.pos = true <;> simp only [if_pos, if_neg, b, ite_true, ite_false] at out ⊢
  · obtain ⟨t, y, rt, flag, pref'⟩ := frame_reject_cold h (by omega) (cache := cache) ⟨out.1, out.2, st.saved⟩
    refine topRun_cold_done (z.trans y) (nat_rej_step hk) fun c _ hcc hcb _ => ⟨rt, flag, pref', ?_⟩
    simp only [Cost, hcb, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    exact ⟨Nat.le_trans hcc (nat_rej_cyc (x := trK 0 + trK 1 + trK 2 + bgK) hk hj), Nat.zero_le _⟩
  · obtain ⟨v, a, d, ha, hd, y, fr, link, inp⟩ := startRun_cold route h (by omega) env pt sp st out.1 out.2
    have hcore := TopRun.steps_then (z.trans y)
      (coreRun_top hT hBG img route (r := r) fr.fr (by omega) fr.lo link inp)
    rw [← bind_pure (Lookup.core seed t3 gd r cache)]
    refine (hcore.bind_flat (m₂ := PackP.PACK_HYB_CYC + 441) ?_).conseq
      (nat_cold_step3 (Nat.add_le_add hk ha) (by unfold PackP.PACK_HYB_CYC; decide)) (fun _ _ _ h _ => h)
    rintro w out' c ⟨c0, c1, _, hc0c, hc0b, _, post, _, rfl⟩ _
    have frame := fr.core post.regs post.mem
    have cpre : Cost (c0.add c1) (trK 0 + trK 1 + trK 2 + bgK + 3_302_478) attemptBlocks :=
      cost_mono (cost_add_cold post.cost hc0c hc0b (nat_cold_cyc2 (Nat.add_le_add hk ha) (Nat.add_le_add hj hd) (by decide))) le_rfl Lookup.room.2.1
    have br := post.branch
    rcases out' with cache' | sig
    · obtain ⟨t, zr, rt, flag, pref'⟩ := frame_reject_cold frame (by omega) br
      refine topRun_cold_done zr (by unfold PackP.PACK_HYB_CYC; decide) fun c' _ hc'c hc'b _ =>
        ⟨rt, flag, pref', cost_mono (cost_add cpre (show Cost c' 357 0 by simp only [Cost, hc'b]; omega)) (nat_add_le (by decide)) le_rfl⟩
    · obtain ⟨hpw, f, o, hf, ho, fm, lm, eq⟩ := br
      have hpack := (frame_pack_top frame (by omega) ret env salt0 salt1 upper hpw hf ho fm lm).map (fun _ => (Sum.inr sig : PrefixCache ⊕ Sig))
      rw [map_pure] at hpack
      refine hpack.conseq le_rfl ?_
      rintro t _ c' ⟨_, ⟨rt, flag, hc', buf⟩, rfl⟩ _
      exact ⟨rt, flag, buf.trans eq.symm, cost_mono (cost_add cpre hc') (nat_pack_le (by decide)) le_rfl⟩

end TopAttempt

end ShrincsGolfCandidate.S2769.Machine.Retry.Hyb

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Base in
set_option maxRecDepth 16000 in
/-- Hybrid `TopRun` sparse signing attempt (`SparseHtSignSpecTopAt`) for `C6-Gold-v2`,
    combining native/hybrid `htTreeU`, `bgs_sign`, `htLeaf_active`, `open3`, and `pack_sig`
    with cold retry/lookup/commit/reopen glue. -/
theorem htSign_top
    {trS trK : Nat → Nat} {bgS bgK : Nat}
    (hT : HtS.TR.HtTreeUSpecHyb trS trK)
    (hBG : HtS.Offer.BgsSpecTop bgS bgK) :
    SgTop.SparseHtSignSpecTopAt
      (trK 0 + trK 1 + trK 2 + bgK + 3_303_000)
      (PackP.PACK_HYB_CYC + 100)
      (trS 0 + trS 1 + trS 2 + bgS + 4_800_000) :=
  Retry.Hyb.attempt_top hT hBG
    ⟨CodeAt.sub codeAt_SG_ht_sign 27 1 (by decide),
     CodeAt.sub codeAt_SG_ht_sign 242 1 (by decide), codeAt_SG_pack_tail⟩
    codeAt_SG_lookup (CodeAt.sub codeAt_SG_ht_sign 80 8 (by decide))

end ShrincsGolfCandidate.S2769.Machine
