import ShrincsGolfCandidate.Match.Machine.SparsePad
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
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgTreeHyb

open SparseAt (addr)
variable {s u v : MachineState} {lf i F k : Nat}
abbrev cl := Reg.x19 :: .x25 :: callerClob
abbrev row (lf i : Nat) := (addr lf i 0,addr lf i 0 + 224)
abbrev scratch := [(0x1000,0x1060),(0x3600,0x38d0)]
abbrev changes (F lf i : Nat) := row lf i :: (F+104,F+128) :: scratch
abbrev headWord (lf i : Nat) := packHdr0 0 KIND_F_HT 3 lf i 0 0

structure Context (F lf i : Nat) : Prop where
  align : F % 8 = 0
  lo : VM_HI ≤ F
  hi : F + 128 ≤ 2^24
  leaf : lf < htN 3
  ch : i < htL 3

theorem Context.atSlot (h : Context F lf i) (hk : k < 7) :
    addr lf i k + 24 ≤ VM_LO ∧ addr lf i k % 8 = 0 ∧
    0xde0000 ≤ addr lf i k ∧ addr lf i k + 24 ≤ F := by
  obtain ⟨al,_,hi,_⟩ := SparseAt.bounds h.leaf h.ch hk
  have := h.lo
  have hlo : VM_LO = 0xfd0000 := rfl
  have hhi : VM_HI = 0xfe0000 := rfl
  unfold addr at *
  omega

structure Ready (F lf i : Nat) (s : MachineState) (es : List Node) (k j : Nat)
    (xs : List Node) (t : MachineState) (x : Node) : Prop where
  hp : t.pc = pc 14
  sp : t.getReg .x2 = W F
  ra : t.getMem (W (F+104)) &&& ~~~1#64 = SG_PC_ht_leaf + 0x118#64
  hdr : t.getMem (W (F+112)) = headWord lf i
  old : t.getMem (W (F+120)) = s.getReg .x25
  cursor : t.getReg .x19 = W (addr lf i k)
  height : t.getReg .x25 = W j
  nd : NodeRegs t .x10 .x11 .x12 x
  pre : TreeT.FoldPre t 3 0 i es
  pair : k ≠ 0 → foldA 3 ≤ i → PairBlk t 3 0 es
  fr : Fr cl (changes F lf i) s t
  len : xs.length = k
  slots : ∀ n < k, Nd t (addr lf i n) (xs.getD n 0)

variable {j n : Nat} {xs es : List Node} {x : Node}
theorem writeSlot (h : Context F lf i) (hk : k < 7) (hj : j ≤ 42)
    (I : Ready F lf i s es k j xs u x) :
    ∃ t, ColdSteps u 5 5 t ∧ t.pc = (if j = 42 then pc 31 else pc 19) ∧
      t.getReg .x5 = 42#64 ∧ Fr [.x5] [(addr lf i k,addr lf i k + 24)] u t ∧
      ∀ m < k+1, Nd t (addr lf i m) ((xs ++ [x]).getD m 0) := by
  obtain ⟨hi,al,_,_⟩ := h.atSlot hk
  obtain ⟨v,a,p,nd,f⟩ := saveRun hi al I.hp I.cursor I.nd
  obtain ⟨t,b,q,z,g⟩ := checkRun hj p ((f.1 _ (by decide)).trans I.height)
  have w : Fr [.x5] [(addr lf i k,addr lf i k + 24)] u t :=
    (f.weaken (by simp) (FtsOwn.Sub.refl _)).trans (g.weaken (fun _ h => h) (by simp [FtsOwn.Sub]))
  refine ⟨t,a.trans b,q,z,w,fun m hm => ?_⟩
  rw [TreeT.getD_snoc _ _ _ _ (by rw [I.len]; omega),I.len]
  split_ifs with lt
  · have := (h.atSlot (show m < 7 by omega)).1
    have hvl : VM_LO ≤ 2 ^ 24 := by decide
    exact (I.slots m lt).frame w.2 (by omega) (by simp [addr]; omega)
  · obtain rfl : m = k := by omega
    have hvl : VM_LO ≤ 2 ^ 24 := by decide
    exact nd.frame g.2 (by omega) (by simp)

theorem prepare {a : Nat} (h : Context F lf i) (hj : j < 42) (hn : n = min 8 (42-j))
    (p : u.pc = pc 19) (sp : u.getReg .x2 = W F) (z : u.getReg .x5 = 42#64)
    (pos : u.getReg .x19 = W a) (ht : u.getReg .x25 = W j)
    (hdr : u.getMem (W (F+112)) = headWord lf i) (nd : NodeRegs u .x10 .x11 .x12 x) :
    ∃ t d, d ≤ 10 ∧ ColdSteps u d d t ∧ t.pc = pc 29 ∧ t.getReg .x19 = W (a+32) ∧
      t.getReg .x25 = W (j+n) ∧ ChainArgs t 3 0 lf i j n x ∧ Fr cl [] u t := by
  subst n
  obtain ⟨v,b,q,v13,v14,v15,v16,v17,f⟩ := loadRun hj h.lo h.hi h.align p sp z ht
  obtain ⟨w,d,hd,c,r,w16,g⟩ := clipRun q v16
  have fg : Fr [.x6,.x13,.x14,.x15,.x16,.x17] [] u w :=
    f.trans (g.weaken (by decide) (FtsOwn.Sub.refl _))
  obtain ⟨t,e,y,t19,t25,l⟩ := nextRun r ((fg.1 _ (by decide)).trans pos) ((fg.1 _ (by decide)).trans ht) w16
  have gl : RegsPreserved [.x16,.x19,.x25] v t := g.1.trans l.1 (by decide) (by decide)
  have all : Fr [.x6,.x13,.x14,.x15,.x16,.x17,.x19,.x25] [] u t :=
    (fg.weaken (by decide) (FtsOwn.Sub.refl _)).trans (l.weaken (by decide) (FtsOwn.Sub.refl _))
  refine ⟨_,_,?_,(b.trans c).trans e,y,t19,t25,?_,all.weaken (by decide) (FtsOwn.Sub.refl _)⟩
  · omega
  · exact ⟨⟨(all.1 _ (by decide)).trans nd.1,(all.1 _ (by decide)).trans nd.2.1,
      (all.1 _ (by decide)).trans nd.2.2⟩,(gl _ (by decide)).trans (v13.trans hdr),
      (gl _ (by decide)).trans v14,(gl _ (by decide)).trans v15,(l.1 _ (by decide)).trans w16,
      (gl _ (by decide)).trans v17⟩

theorem slotFrame (_h : Context F lf i) (hk : k < 7)
    (f : Fr [.x5] [(addr lf i k,addr lf i k + 24)] u v) : Fr cl (changes F lf i) u v := by
  refine f.weaken (by decide) ?_
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact ⟨row lf i,List.mem_cons_self,by unfold row addr; omega,by unfold row addr; omega⟩

theorem cycle {r a b : Nat} (h : Context F lf i) (hk : k < 6) (hj : j < 42) (hn : n = min 8 (42-j))
    (rt : RtHyb 3 i r a b) (I : Ready F lf i s es k j xs u x) :
    Run u (TreeT.runM 3 0 lf i es j n x) (r + b*n + 432) n
      (Ready F lf i s es (k+1) (j+n) (xs ++ [x])) := by
  obtain ⟨v,z,p,v5,f,slots⟩ := writeSlot h (by omega) (by omega) I
  rw [if_neg (by omega : j ≠ 42)] at p
  obtain ⟨_,_,minA,maxA⟩ := h.atSlot (show k < 7 by omega)
  have vf : ∀ o, o < 128 → v.getMem (W (F+o)) = u.getMem (W (F+o)) :=
    fun o ho => mem_nat f.2 (by have := h.hi; omega) (by simp; omega)
  obtain ⟨w,d,hd,y,pw,w19,w25,args,g⟩ := prepare h hj hn p ((f.1 _ (by decide)).trans I.sp) v5
    ((f.1 _ (by decide)).trans I.cursor) ((f.1 _ (by decide)).trans I.height)
    ((vf _ (by decide)).trans I.hdr) ⟨(f.1 _ (by decide)).trans I.nd.1,
      (f.1 _ (by decide)).trans I.nd.2.1,(f.1 _ (by decide)).trans I.nd.2.2⟩
  have P := (I.pre.keep (by decide) (f.1 _ (by decide)) f.2 (by simp; omega)).keep
    (by decide) (g.1 _ (by decide)) g.2 (by simp)
  have entry := directEntryCold SparseAt.calls.2.2.1 (by simpa using coldRangeBool_spec (pc := SG_PC_open_pad + 116#64) (n := 1) (by decide) 0 (by decide)) w pw 0
  have run := chainCall_hyb (off := 0x1080#64) w entry 3 0 lf i j n x es rt
    (by decide) h.ch (by change _ ≤ 42; omega) P args.node args.hdr args.tree args.st args.n args.z
  have hab : a ≤ b := by rcases rt with q|q|q <;> omega
  have step : Run w (TreeT.runM 3 0 lf i es j n x) (r+b*n) n (fun t res =>
      t.pc = pc 30 ∧ NodeRegs t .x10 .x11 .x12 res ∧ Fr callerClob scratch w t ∧
      (foldA 3 ≤ i → PairBlk t 3 0 es)) := by
    refine HybRun.conseq run (by have := Nat.mul_le_mul_right n hab; omega) ?_
    rintro t res c ⟨pt,nd,fr,mem,pair,cost⟩ _
    exact ⟨⟨pt,nd,⟨fr,mem⟩,pair⟩,cost⟩
  refine (Run.steps (z.trans y) le_rfl (Run.andThen (c := 1) (Q := Ready F lf i s es (k+1) (j+n) (xs ++ [x])) step ?_)).mono
    (by omega) le_rfl (fun _ _ h => h)
  rintro t res ⟨pt,nd,l,pair⟩
  obtain ⟨o,jmp,po,m⟩ := jumpRun pt
  have vo : Fr cl scratch v o :=
    ((g.weaken (fun _ h => h) (by simp [FtsOwn.Sub])).trans
      (l.weaken (by decide) (FtsOwn.Sub.refl _))).trans (m.weaken (by simp) (by simp [FtsOwn.Sub]))
  have uf : ∀ off, off < 128 → o.getMem (W (F+off)) = u.getMem (W (F+off)) := by
    intro off hoff
    have := h.lo; have hvh : VM_HI = 0xfe0000 := rfl
    exact (mem_nat vo.2 (by have := h.hi; omega) (by simp [scratch]; omega)).trans (vf _ hoff)
  have ends : foldA 3 ≤ i → PairBlk o 3 0 es := fun hi =>
    TreeT.pairKeep (by decide) (pair hi) m.2 (by simp)
  refine ⟨o,1,1,le_rfl,le_rfl,jmp,po,(vo.1 _ (by decide)).trans ((f.1 _ (by decide)).trans I.sp),
    by rw [uf 104 (by decide), I.ra],(uf _ (by decide)).trans I.hdr,(uf _ (by decide)).trans I.old,
    ?_,(m.1 _ (by decide)).trans ((l.1 _ (by decide)).trans w25),
    ⟨(m.1 _ (by decide)).trans nd.1,(m.1 _ (by decide)).trans nd.2.1,(m.1 _ (by decide)).trans nd.2.2⟩,
    ?_,fun _ => ends,?_,by simp [I.len],fun o' ho => ?_⟩
  · rw [m.1 _ (by decide),l.1 _ (by decide),w19,show addr lf i k + 32 = addr lf i (k+1) by unfold addr; omega]
  · intro hi
    obtain ⟨len,val⟩ := P hi
    refine ⟨len,?_⟩
    split_ifs at val ⊢
    · exact TreeT.endsKeep (by decide) val ((m.1 _ (by decide)).trans (l.1 _ (by decide)))
        (l.trans (m.weaken (by simp) (by simp [FtsOwn.Sub]))).2 (by decide)
    · exact ends hi
  · refine (I.fr.trans (slotFrame h (by omega) f)).trans (vo.weaken (fun _ h => h) ?_)
    exact fun r hr => ⟨r,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr),le_rfl,le_rfl⟩
  · obtain ⟨a1,_,a2,_⟩ := h.atSlot (show o' < 7 by omega)
    have hvl : VM_LO ≤ 2 ^ 24 := by decide
    exact (slots o' ho).frame vo.2 (by omega) (by simp [scratch]; omega)

end ShrincsGolfCandidate.S2769.Machine.SparsePad
