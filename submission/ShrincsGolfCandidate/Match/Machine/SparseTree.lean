import ShrincsGolfCandidate.Match.Machine.USearch
import ShrincsGolfCandidate.Match.Machine.S54BootLift
import ShrincsGolfCandidate.Match.Machine.S54BootDp
import ShrincsGolfCandidate.Match.Machine.S54BootLz
set_option debug.skipKernelTC true

/-! # Signer transform and top cache

The coefficient PRF and conversion return via x1. The caller supplies the
table address in x3 and the tree in x18. Each transform preserves x7 (the
coset index), x8 (the table) and x2. Copy the full padded output before
the following transform overwrites the work cells. -/

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Starts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Red.Gen (digits)
open ShrincsGolfCandidate.S2769.Scheme
open Ntt.Pass (w ptr)
open CosetNTT (size D cosets)
open TreeT (StartsAt)
open Link

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

abbrev pc (l : Fin 4) (off : Nat := 0) := w (0x7240+132*l.val+off)
abbrev dst (l : Fin 4) (j : Nat) := 0x50000+24*(size l*j)
abbrev resume (l : Fin 4) (j : Nat) := if j = cosets l then pc l 128 else pc l 28

def resetCode : List (BitVec 32) := [0x00018413#32,0x00000393#32]
shrincs_block resetBlock := symRun {} resetCode 0x1000#64 2

def launch (l : Fin 4) : List (BitVec 32) :=
  ![[0x00000437#32,0x00140413#32,0x09300993#32,0x994fa0ef#32],
    [0x00001437#32,0x00140413#32,0x13b00993#32,0x910fa0ef#32],
    [0x00002437#32,0x00140413#32,0x08d00993#32,0x88cfa0ef#32],
    [0x00003437#32,0x00140413#32,0x0a600993#32,0x808fa0ef#32]] l

shrincs_block launch0 := symRun {} (launch 0) 0x00007240#64 4
shrincs_block launch1 := symRun {} (launch 1) 0x000072c4#64 4
shrincs_block launch2 := symRun {} (launch 2) 0x00007348#64 4
shrincs_block launch3 := symRun {} (launch 3) 0x000073cc#64 4

def convert (l : Fin 4) : List (BitVec 32) :=
  ![[0x9f4fa0ef#32],
    [0xa68fa0ef#32],
    [0xadcfa0ef#32],
    [0xb50fa0ef#32]] l

shrincs_block convert0 := symRun {} (convert 0) 0x00007250#64 1
shrincs_block convert1 := symRun {} (convert 1) 0x000072d4#64 1
shrincs_block convert2 := symRun {} (convert 2) 0x00007358#64 1
shrincs_block convert3 := symRun {} (convert 3) 0x000073dc#64 1

def args (l : Fin 4) : List (BitVec 32) :=
  ![[0x20000513#32,0x12300593#32,0x00038613#32,0x0000f6b7#32,0xb5868693#32,0x00d406b3#32,0xd91f90ef#32],
    [0x40000513#32,0x27300593#32,0x00038613#32,0x0000f6b7#32,0xb5868693#32,0x00d406b3#32,0xd0df90ef#32],
    [0x20000513#32,0x11800593#32,0x00038613#32,0x0000f6b7#32,0xb5868693#32,0x00d406b3#32,0xc89f90ef#32],
    [0x20000513#32,0x14900593#32,0x00038613#32,0x0000f6b7#32,0xb5868693#32,0x00d406b3#32,0xc05f90ef#32]] l

shrincs_block args0 := symRun {} (args 0) 0x0000725c#64 7
shrincs_block args1 := symRun {} (args 1) 0x000072e0#64 7
shrincs_block args2 := symRun {} (args 2) 0x00007364#64 7
shrincs_block args3 := symRun {} (args 3) 0x000073e8#64 7

def cursors (l : Fin 4) : List (BitVec 32) :=
  ![[0x00048337#32,0x0004b2b7#32,0x00003e37#32,0x03c38e33#32,0x00050eb7#32,0x01de0e33#32],
    [0x00048337#32,0x0004e2b7#32,0x00006e37#32,0x03c38e33#32,0x00050eb7#32,0x01de0e33#32],
    [0x00048337#32,0x0004b2b7#32,0x00003e37#32,0x03c38e33#32,0x00050eb7#32,0x01de0e33#32],
    [0x00048337#32,0x0004b2b7#32,0x00003e37#32,0x03c38e33#32,0x00050eb7#32,0x01de0e33#32]] l

shrincs_block cursors0 := symRun {} (cursors 0) 0x00007278#64 6
shrincs_block cursors1 := symRun {} (cursors 1) 0x000072fc#64 6
shrincs_block cursors2 := symRun {} (cursors 2) 0x00007380#64 6
shrincs_block cursors3 := symRun {} (cursors 3) 0x00007404#64 6

def advance (l : Fin 4) : List (BitVec 32) :=
  ![[0x00138393#32,0x01500293#32,0xfa5390e3#32],
    [0x00138393#32,0x01600293#32,0xfa5390e3#32],
    [0x00138393#32,0x01500293#32,0xfa5390e3#32],
    [0x00138393#32,0x01200293#32,0xfa5390e3#32]] l

shrincs_block advance0 := symRun {} (advance 0) 0x000072b4#64 3
shrincs_block advance1 := symRun {} (advance 1) 0x00007338#64 3
shrincs_block advance2 := symRun {} (advance 2) 0x000073bc#64 3
shrincs_block advance3 := symRun {} (advance 3) 0x00007440#64 3

abbrev finishTop := 0xf08ff06f#32

def block (l : Fin 4) :=
  launch l ++ (convert l ++ (resetCode ++ (args l ++ (cursors l ++ (TreeT.Scatter.code ++ advance l)))))

structure Placed (im : Image) (l : Fin 4) : Prop where
  core : CodeAt im 0x1004 Ntt.code
  prf : CodeAt im coefPrfEntry TreeField.prfCode
  ret : CodeAt im (coefPrfEntry+92) [0x00008067#32]
  conv : CodeAt im (coefConvertEntry l) (TreeField.conversionCode l)
  back : CodeAt im (coefConvertEntry l+244) [0x00008067#32]
  start : CodeAt im (pc l) (launch l)
  call : CodeAt im (pc l 16) (convert l)
  reset : CodeAt im (pc l 20) resetCode
  arg : CodeAt im (pc l 28) (args l)
  copy : CodeAt im (pc l 56) (cursors l)
  move : CodeAt im (pc l 80) TreeT.Scatter.code
  next : CodeAt im (pc l 116) (advance l)

variable {im : Image} {l : Fin 4} {s t : MachineState} {j X ro : Nat}

theorem launch_run (hc : Placed im l) (hp : s.pc = pc l) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = coefPrfEntry ∧ t.getReg .x1 = pc l 16 ∧
      t.getReg .x8 = TreeField.prfHeader l 0 ∧ t.getReg .x19 = w (TreeField.prfCalls l) ∧
      RegsPreserved [.x1,.x8,.x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  fin_cases l
  · exact ⟨_,symRun_sound launch0 hc.start s hp trivial,rfl,rfl,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound launch1 hc.start s hp trivial,rfl,rfl,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound launch2 hc.start s hp trivial,rfl,rfl,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound launch3 hc.start s hp trivial,rfl,rfl,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩

theorem convert_call (hc : Placed im l) (hp : s.pc = pc l 16) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = coefConvertEntry l ∧ t.getReg .x1 = pc l 20 ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  fin_cases l
  · exact ⟨_,symRun_sound convert0 hc.call s hp trivial,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound convert1 hc.call s hp trivial,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound convert2 hc.call s hp trivial,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound convert3 hc.call s hp trivial,rfl,rfl,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩

theorem ntt_call (hc : Placed im l) (hp : s.pc = pc l 28)
    (base : s.getReg .x8 = w ro) (idx : s.getReg .x7 = w j) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = 0x1004 ∧ t.getReg .x1 = pc l 56 ∧
      t.getReg .x10 = w (size l) ∧ t.getReg .x11 = w (D l) ∧ t.getReg .x12 = w j ∧
      t.getReg .x13 = w (ro+Ntt.twiddleOffset) ∧
      RegsPreserved [.x1,.x10,.x11,.x12,.x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have eq : s.getReg .x8 + w Ntt.twiddleOffset = w (ro+Ntt.twiddleOffset) := by
    rw [base,w,w,bv_ofNat_add]
  fin_cases l
  · exact ⟨_,symRun_sound args0 hc.arg s hp trivial,rfl,rfl,rfl,rfl,idx,eq,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound args1 hc.arg s hp trivial,rfl,rfl,rfl,rfl,idx,eq,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound args2 hc.arg s hp trivial,rfl,rfl,rfl,rfl,idx,eq,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound args3 hc.arg s hp trivial,rfl,rfl,rfl,rfl,idx,eq,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩

theorem copy_base (hc : Placed im l) (hp : s.pc = pc l 56) (idx : s.getReg .x7 = w j) :
    ∃ t, Steps im s 6 9 t ∧ t.pc = pc l 80 ∧ t.getReg .x6 = w 0x48000 ∧
      t.getReg .x5 = w (ptr (size l)) ∧ t.getReg .x28 = w (dst l j) ∧
      RegsPreserved [.x5,.x6,.x28,.x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have eq : s.getReg .x7 * w (24*size l) + w 0x50000 = w (dst l j) := by
    rw [idx,w,w,w,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    congr 1
    unfold dst
    ac_rfl
  fin_cases l
  · exact ⟨_,symRun_sound cursors0 hc.copy s hp trivial,rfl,rfl,rfl,eq,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound cursors1 hc.copy s hp trivial,rfl,rfl,rfl,eq,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound cursors2 hc.copy s hp trivial,rfl,rfl,rfl,eq,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_,symRun_sound cursors3 hc.copy s hp trivial,rfl,rfl,rfl,eq,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩

theorem next_coset (hc : Placed im l) (hp : s.pc = pc l 116) (idx : s.getReg .x7 = w j)
    (hj : j < cosets l) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = resume l (j+1) ∧ t.getReg .x7 = w (j+1) ∧
      RegsPreserved [.x5,.x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have bound : cosets l ≤ 22 := by fin_cases l <;> decide
  have add : s.getReg .x7 + 1#64 = w (j+1) := by
    change s.getReg .x7 + w 1 = _
    rw [idx,w,w,bv_ofNat_add]
  have atEnd : s.getReg .x7 + 1#64 = w (cosets l) ↔ j+1 = cosets l := by
    rw [add,← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
  fin_cases l
  · refine ⟨_,symRun_sound advance0 hc.next s hp trivial,?_,add,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    rw [Result.toState,SymState.toState_pc]
    simp only [advance0.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
    unfold resume
    exact if_congr atEnd rfl rfl
  · refine ⟨_,symRun_sound advance1 hc.next s hp trivial,?_,add,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    rw [Result.toState,SymState.toState_pc]
    simp only [advance1.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
    unfold resume
    exact if_congr atEnd rfl rfl
  · refine ⟨_,symRun_sound advance2 hc.next s hp trivial,?_,add,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    rw [Result.toState,SymState.toState_pc]
    simp only [advance2.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
    unfold resume
    exact if_congr atEnd rfl rfl
  · refine ⟨_,symRun_sound advance3 hc.next s hp trivial,?_,add,
      SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
    rw [Result.toState,SymState.toState_pc]
    simp only [advance3.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
    unfold resume
    exact if_congr atEnd rfl rfl

abbrev frame : List (Nat × Nat) := [(0x1000,0x1040),(0x40000,0xd4000)]

structure State (l : Fin 4) (ro X j : Nat) (sp : Word) (s : MachineState) : Prop where
  pos : s.pc = resume l j
  stack : s.getReg .x2 = sp
  idx : s.getReg .x7 = w j
  base : s.getReg .x8 = w ro
  data : DataAt Ntt.data ro s
  input : ∀ i, Ntt.Prep.Input (l := l) (digits CosetNTT.P (D l) X) j i s
  starts : StartsAt l X j s

theorem room (hj : j < cosets l) : dst l j + 24*size l ≤ 0xd4000 := by
  have cap : size l * cosets l ≤ 22528 := by fin_cases l <;> decide
  have := Nat.mul_le_mul_left (size l) hj
  rw [Nat.mul_succ] at this
  unfold dst
  omega

private theorem next_starts {u v : MachineState} (hj : j < cosets l)
    (old : StartsAt l X j s)
    (m : ∀ p : Word, 0x50000 ≤ p.toNat → u.getMem p = s.getMem p)
    (cur : ∀ x : CosetNTT.Pos l, (CosetNTT.place x).1 = ⟨j,hj⟩ →
      NodeAt u (w (ptr (CosetNTT.place x).2)) (startOf l (coefsOf (htCoefs l) X) x.1 x.2))
    (f : MemEqOutside [(dst l j,dst l j+24*size l)] u v)
    (copy : ∀ i < size l, Ntt.cell v (w (dst l j+24*i)) = Ntt.cell u (w (ptr i))) :
    StartsAt l X (j+1) v := by
  have limit := room hj
  unfold dst at limit
  have prev : StartsAt l X j u := by
    intro x hx
    have pos : 0 < size l := by fin_cases l <;> decide
    have low : CosetNTT.ix x < size l*j := by
      rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul pos).mp hx
    have h := old x hx
    unfold NodeAt
    rw [m,m,m] <;> first | exact h | (simp only [bv_ofNat_add,BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  apply StartsAt.append (l := l) (s := u) ⟨j,hj⟩ prev _ cur
  · intro i hi
    change Ntt.cell v (w (0x50000 + 24*(size l*j+i))) = _
    rw [show 0x50000 + 24*(size l*j+i) = dst l j+24*i by unfold dst; omega]
    exact copy i hi
  · intro a ha hb
    change a < dst l j at hb
    apply f
    simp only [List.forall_mem_singleton,dst] at hb ⊢
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega

variable {sp : Word}

theorem scatter (hc : Placed im l) (hj : j < cosets l) (hp : s.pc = pc l 80)
    (src : s.getReg .x6 = w 0x48000) (stop : s.getReg .x5 = w (ptr (size l)))
    (out : s.getReg .x28 = w (dst l j)) :
    ∃ t, Steps im s (9*size l) (9*size l) t ∧ t.pc = pc l 116 ∧
      RegsPreserved TreeT.Scatter.regs s t ∧ MemEqOutside [(dst l j,dst l j+24*size l)] s t ∧
      ∀ i < size l, Ntt.cell t (w (dst l j+24*i)) = Ntt.cell s (w (ptr i)) := by
  have pos : 0 < size l := by fin_cases l <;> decide
  have lim := room hj
  have sz := Ntt.Pass.size_bound l
  have eq : size l - 1 + 1 = size l := by omega
  have run := TreeT.Scatter.loop hc.move (size l - 1) hp src out
    (by rw [eq]; exact stop) (by decide) (by unfold dst; omega)
    (by unfold dst; omega) (by unfold MEMORY_BYTES; omega)
  rw [eq,show pc l 80 + 36 = pc l 116 by fin_cases l <;> rfl] at run
  exact run

theorem coset_run (hc : Placed im l) (addr : Keygen.Table ro) (hj : j < cosets l)
    (h : State l ro X j sp s) :
    ∃ t n, Steps im s n (Ntt.transformCycles l j + (9*size l+19)) t ∧
      MemEqOutside frame s t ∧ State l ro X (j+1) sp t := by
  obtain ⟨a,sa,ap,ra,len,count,coset,table,ar,am⟩ :=
    ntt_call hc (h.pos.trans (if_neg (by omega))) h.base h.idx
  have load : Ntt.Prep.Loaded ro a := Ntt.Prep.loaded_of_data addr.aligned
    ((by decide : 0x4e000 ≤ 0x100000).trans addr.above) addr.bound
    (fun i hi => (am _).trans (h.data i (by rwa [Ntt.data_length])))
  obtain ⟨b,ab,bp,br,bm,inp,cur⟩ := Ntt.transform_start_run hc.core (l := l) X ⟨j,hj⟩
    ap ((ar _ (by decide)).trans h.base) load len count coset table
    (fun i => (h.input i).same am)
  rw [ra,show pc l 56 &&& ~~~1#64 = pc l 56 by fin_cases l <;> rfl] at bp
  have bj : b.getReg .x7 = w j :=
    (br _ (by decide)).trans ((ar _ (by decide)).trans h.idx)
  obtain ⟨u,bu,up,src,stop,out,ur,um⟩ := copy_base hc bp bj
  obtain ⟨v,uv,vp,vr,vm,copied⟩ := scatter hc hj up src stop out
  obtain ⟨t,vt,tp,tj,tr,tm⟩ := next_coset hc vp
    ((vr _ (by decide)).trans ((ur _ (by decide)).trans bj)) hj
  have mt : MemEqOutside [(dst l j,dst l j+24*size l)] b t :=
    fun p hp => (tm p).trans ((vm p hp).trans (um p))
  have sz := Ntt.Pass.size_bound l
  have dc := (Ntt.Prep.dBound l).1
  have bound := room hj
  have sub : MemEqOutside [(0x44000,0x4e000)] s b := by
    intro p hp
    refine (bm p ?_).trans (am _)
    simp only [Ntt.Prep.frame,Ntt.Prep.coef,TreeField.coefBase,Ntt.Pass.slab,ptr,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hp ⊢
    omega
  have fr : MemEqOutside frame s t := by
    intro p hp
    refine (mt p ?_).trans (sub p ?_) <;>
      simp only [frame,dst,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hp ⊢ <;>
      unfold dst at bound <;> omega
  have keep : ∀ r ∈ [Reg.x2,Reg.x8], t.getReg r = s.getReg r := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [tr,vr,ur,br,ar] <;> decide
    · obtain rfl := List.mem_singleton.mp hr
      rw [tr,vr,ur,br,ar] <;> decide
  refine ⟨t,_,((((sa.trans ab).trans bu).trans uv).trans vt).of_eq rfl ?_,fr,
    tp,(keep _ (by decide)).trans h.stack,tj,(keep _ (by decide)).trans h.base,?_,?_,?_⟩
  · change 7 + Ntt.transformCycles l j + 9 + 9*size l + 3 = _
    omega
  · apply addr.keep h.data
    intro p hp
    apply fr
    have := addr.above
    simp [frame]; omega
  · intro i
    apply (inp i).keep
    intro hi
    apply Ntt.cell_preserved (by unfold Ntt.Prep.coef TreeField.coefBase MEMORY_BYTES; omega) mt
    simp only [List.forall_mem_singleton,Ntt.Prep.coef,TreeField.coefBase,dst]; omega
  · apply next_starts hj h.starts (u := b) _ cur mt
    · intro i hi
      have c := copied i hi
      simp only [Ntt.cell,tm,um] at c ⊢
      exact c
    · intro p hp
      apply sub
      simp only [List.forall_mem_singleton]; omega

def elapsed (l : Fin 4) : Nat → Nat
  | 0 => 0
  | n+1 => elapsed l n + ((if n = 0 then (![347408,774629,347133,348358] : Fin 4 → Nat) l
      else (![387275,860528,385493,393431] : Fin 4 → Nat) l) + (9*size l+19))

theorem cosets_run (hc : Placed im l) (addr : Keygen.Table ro)
    (init : State l ro X 0 sp s) (n : Nat) (hn : n ≤ cosets l) :
    ∃ t k, Steps im s k (elapsed l n) t ∧ MemEqOutside frame s t ∧ State l ro X n sp t := by
  induction n with
  | zero => exact ⟨s,0,Steps.refl _,fun _ _ => rfl,init⟩
  | succ n ih =>
    obtain ⟨u,k,su,um,st⟩ := ih (by omega)
    obtain ⟨t,m,ut,tm,next⟩ := coset_run hc addr hn st
    refine ⟨t,k+m,(su.trans ut).of_eq rfl ?_,fun p hp => (tm p hp).trans (um p hp),next⟩
    rw [Ntt.transform_cycles,elapsed]

theorem reset_run (hc : Placed im l) (hp : s.pc = pc l 20)
    (reg : s.getReg .x3 = w ro) (d : DataAt Ntt.data ro s)
    (coeff : TreeField.CoefficientsAt s 0 (coefsOf (htCoefs l) X)) :
    ∃ t, Steps im s 2 2 t ∧ (∀ a, t.getMem a = s.getMem a) ∧ State l ro X 0 (s.getReg .x2) t := by
  have run := symRun_reloc resetBlock rfl hc.reset s hp trivial
  have mem := SymState.memEq_of_nil (st := resetBlock.res.st) rfl s
    (resetBlock.res.pc.eval s + (pc l 20 - 0x1000#64))
  refine ⟨_,run,mem,?_,rfl,rfl,reg,fun i hi => (mem _).trans (d i hi),?_,StartsAt.empty⟩
  · fin_cases l <;> rfl
  · intro i hi
    rw [if_pos rfl]
    rw [CosetNTT.coefsOf_eq] at coeff
    have h := coeff i (by rw [List.length_ofFn]; exact hi)
    rw [Nat.zero_add,List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hi),List.getElem_ofFn] at h
    exact h

def afterCost (l : Fin 4) := 1+1+TreeField.conversionCycles l+1+2+elapsed l (cosets l)

/-- Return from the PRF, call the converter, and reload the table independently of sp. -/
theorem convert_cosets (hc : Placed im l) (addr : Keygen.Table ro)
    (hp : s.pc = coefPrfEntry+92) (ra : s.getReg .x1 = pc l 16) (reg : s.getReg .x3 = w ro)
    (d : DataAt Ntt.data ro s) {as : List (BitVec 256)}
    (answers : TreeField.PrfAnswers s 0 as) (len : as.length = TreeField.prfCalls l) :
    ∃ t n, Steps im s n (afterCost l) t ∧ MemEqOutside frame s t ∧
      State l ro (S2795.joinAns as) (cosets l) (s.getReg .x2) t := by
  have r := Steps.of_ret hc.ret 0 rfl s (by simpa using hp)
  rw [ra,show pc l 16 &&& ~~~1#64 = pc l 16 by fin_cases l <;> rfl] at r
  obtain ⟨a,sa,ap,ret,ar,am⟩ := convert_call (s := s.setPC (pc l 16)) hc rfl
  have ans : TreeField.PrfAnswers a 0 as := by
    intro i hi
    have old := answers i hi
    simp only [am]
    exact old
  obtain ⟨b,ab,bp,br,coeff,bm⟩ := ans.convert_run l hc.conv ap len
  have back := Steps.of_ret hc.back 0 rfl b (by simpa using bp)
  rw [br _ (by decide),ret,show pc l 20 &&& ~~~1#64 = pc l 20 by fin_cases l <;> rfl] at back
  have sub : MemEqOutside frame s b := by
    intro p hp
    refine (bm p ?_).trans (am _)
    have cap : TreeField.coefficients l ≤ 627 := by fin_cases l <;> decide
    simp [frame,TreeField.rawBase,TreeField.coefBase] at hp ⊢
    omega
  have d' := addr.keep d (t := b) fun p hp => sub p (by
    simp [frame]; have := addr.above; omega)
  have x3 : b.getReg .x3 = w ro := (br _ (by decide)).trans ((ar _ (by decide)).trans reg)
  obtain ⟨u,bu,um,init⟩ := reset_run (s := b.setPC (pc l 20)) hc rfl x3 d' coeff
  have stack : (b.setPC (pc l 20)).getReg .x2 = s.getReg .x2 :=
    (br .x2 (by decide)).trans (ar _ (by decide))
  rw [stack] at init
  obtain ⟨t,n,ut,tm,st⟩ := cosets_run hc addr init _ le_rfl
  exact ⟨t,_,((((r.trans sa).trans ab).trans back).trans bu).trans ut,
    fun p h => (tm p h).trans ((um p).trans (sub p h)),st⟩

private theorem ordinary_bound {k c : Nat} (run : Steps im s k c t) : k ≤ c := by
  induction run with
  | refl => exact le_rfl
  | @step _ _ _ i _ _ _ _ _ ih =>
    have h : 1 ≤ instructionCycles i := by unfold instructionCycles; split <;> decide
    omega

def cycles (l : Fin 4) := 4 + (17 + 135*TreeField.prfCalls l) + afterCost l

theorem prices (l : Fin 4) :
    cycles l = (![16192086,55671882,15518751,17317071] : Fin 4 → Nat) l := by
  rw [cycles,afterCost,TreeField.conversion_cycles]
  fin_cases l <;> rfl

def steps (l : Fin 4) := 4 + (17 + 6*TreeField.prfCalls l) + afterCost l

def Matrix (l : Fin 4) (cs : List Nat) (s : MachineState) :=
  ∀ i < htN l, ∀ c < htL l, NodeAt s (w (TreeT.leafSrc l i + 24*c)) (startOf l cs i c)

theorem matrix (h : StartsAt l X (cosets l) s) :
    Matrix l (coefsOf (htCoefs l) X) s := by
  intro i hi c hc
  apply h.row ⟨i,hi⟩
  have eq : (Fold91.row91 l).size = htL l := by fin_cases l <;> rfl
  rwa [eq]

theorem starts_run (hc : Placed im l) (addr : Keygen.Table ro)
    (d : DataAt Ntt.data ro s) (hp : s.pc = pc l) (base : s.getReg .x3 = w ro)
    (tree : Fin (2^64)) (tr : s.getReg .x18 = w tree)
    (seed : BitVec 128) (lo : s.getMem 16 = seed.extractLsb' 0 64)
    (hi : s.getMem 24 = seed.extractLsb' 64 64) :
    SimRun im s (coefsM seed l tree) (steps l) fun t cs c =>
      t.pc = pc l 128 ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside frame s t ∧
      Matrix l cs t ∧ c.cycles = cycles l ∧
      c.blocks = TreeField.prfCalls l ∧ c.calls = TreeField.prfCalls l := by
  obtain ⟨a,sa,ap,ra,header,count,ar,am⟩ := launch_run hc hp
  have main := TreeField.prf_run hc.prf l tree seed a ap header
    ((ar _ (by decide)).trans tr) count ((am _).trans lo) ((am _).trans hi)
  refine SimRun.then_steps_var (M := afterCost l) (SimRun.steps_then sa main) ?_
  rintro b cs c ⟨c',⟨bp,br,⟨as,len,ans,csEq⟩,bm,costEq⟩,_,totalEq⟩ _
  have f : MemEqOutside frame s b := by
    intro p hp
    refine (bm p ?_).trans (am _)
    have cap : TreeField.prfCalls l ≤ 315 := by fin_cases l <;> decide
    simp [frame,TreeField.rawBase] at hp ⊢
    omega
  have data := addr.keep d (t := b) fun p hp => f p (by
    simp [frame]; have := addr.above; omega)
  obtain ⟨t,n,bt,tm,st⟩ := convert_cosets hc addr bp ((br _ (by decide)).trans ra)
    ((br _ (by decide)).trans ((ar _ (by decide)).trans base)) data ans len
  rw [totalEq,costEq,csEq]
  exact ⟨n,afterCost l,t,ordinary_bound bt,bt,st.pos.trans (if_pos rfl),
    st.stack.trans ((br _ (by decide)).trans (ar _ (by decide))),
    fun p h => (tm p h).trans (f p h),matrix st.starts,rfl,by simp [ExecCost.add,TreeField.prfCost],
    by simp [ExecCost.add,TreeField.prfCost]⟩

theorem placed (body : List (BitVec 32)) (extra : List Byte)
    (he : extra.length ≤ 63776) (ha : extra.length%16 = 0)
    (h : CodeAt (convertImage body extra) (pc l) (block l)) :
    Placed (convertImage body extra) l := by
  obtain ⟨start,q⟩ := Fold91.split_code h
  obtain ⟨call,q⟩ := Fold91.split_code q
  obtain ⟨reset,q⟩ := Fold91.split_code q
  obtain ⟨arg,q⟩ := Fold91.split_code q
  obtain ⟨copy,q⟩ := Fold91.split_code q
  obtain ⟨move,next⟩ := Fold91.split_code q
  refine ⟨(Link.linked (conversions body) extra he ha).1,coefPrf_code (conversions body) extra,
    coefPrf_ret (conversions body) extra,coefConvert_code body extra l,coefConvert_ret body extra l,
    start,?_,?_,?_,?_,?_,?_⟩
  · fin_cases l <;> exact call
  · fin_cases l <;> exact reset
  · fin_cases l <;> exact arg
  · fin_cases l <;> exact copy
  · fin_cases l <;> exact move
  · fin_cases l <;> exact next

theorem data_layout (body : List (BitVec 32)) (extra : List Byte)
    (he : extra.length ≤ 63776) (ha : extra.length%16 = 0) :
    Keygen.Table (dataBase (convertImage body extra)) ∧
    dataBase (convertImage body extra) + (convertImage body extra).data.length = MEMORY_BYTES := by
  have len : (convertImage body extra).data.length = 109408+extra.length+1728+32+208448 := by
    change (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ (extra ++ fTables)) ++
      (offerBytes ++ verifyData)).length = _
    simp only [List.length_append,List.length_replicate,Ntt.data_length,fTables_length,
      show offerBytes.length = 32 from rfl,verifyData_length]
    omega
  simp only [dataBase,len,MEMORY_BYTES]
  exact ⟨⟨by omega,by omega,by unfold MEMORY_BYTES; omega⟩,by omega⟩

theorem ntt_data (body : List (BitVec 32)) (extra : List Byte)
    (h : DataAt (convertImage body extra).data ro s) : DataAt Ntt.data ro s := by
  change DataAt (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ (extra ++ fTables)) ++
      (offerBytes ++ verifyData)) ro s at h
  intro i hi
  have len := Ntt.data_length
  have read := h i (by simp only [List.length_append]; omega)
  rw [List.append_assoc,List.append_assoc,Machine.drop_take_left (by omega)] at read
  exact read

open Sr.UO.Retry
open Sr.Packed

shrincs_block topJump := symRun {} [finishTop] 0x744c#64 1

theorem top_scatter (hc : Placed im 3) (jump : CodeAt im (pc 3 128) [finishTop])
    (addr : Keygen.Table ro) (d : DataAt Ntt.data ro s)
    (tables : Survive.RodataAt s) (book : DataAt (Setup.book 3) (Lower.addr 3) s)
    (hp : s.pc = pc 3) (base : s.getReg .x3 = w ro) (tr : s.getReg .x18 = 0)
    (seed : BitVec 128) (lo : s.getMem 16 = seed.extractLsb' 0 64)
    (hi : s.getMem 24 = seed.extractLsb' 64 64) :
    Lower.Scatter im s seed (steps 3+1) := by
  refine (starts_run hc addr d hp base 0 tr seed lo hi).then_steps_var ?_
  rintro t cs c ⟨pos,stack,fr,st,cyc,blocks,_⟩ _
  have run := symRun_sound topJump jump t pos trivial
  refine ⟨1,1,_,le_rfl,run,rfl,stack,?_,?_,?_,?_,?_,blocks.le⟩
  · intro p out
    apply fr
    simp [SFit.treeFrame,frame] at out ⊢
    omega
  · intro i hi c hc
    have cell := st i hi c hc
    change NodeAt t (w (Fold91.Trace.TopLoop.src i+24*c)) _
    rw [show Fold91.Trace.TopLoop.src i = TreeT.leafSrc 3 i by
      change 0x50000+528*i = 0x50000+24*(i*22); omega]
    exact cell
  · intro i hi
    rw [verifyData_length] at hi
    refine (fr _ ?_).trans (tables i (by rwa [verifyData_length]))
    simp only [frame,RO_FOLD_ODD,bv_ofNat_toNat_of_lt (by omega : 0xfcd1c0+8*i < 2^64)]
    simp; omega
  · intro i hi
    refine (fr _ ?_).trans (book i hi)
    change 8*i < 864 at hi
    rw [show Lower.addr 3 = 0xfcc780 from rfl,bv_ofNat_toNat_of_lt (by omega)]
    simp [frame]; omega
  · change c.cycles + 1 + 60981128 ≤ SFit.fresh 3
    rw [cyc,prices]
    decide

/-- The caller supplies one exit word per lower tree. T3 always continues
at the cache loop. All four blocks have the same size, including exit. -/
def drivers (exit : Fin 3 → BitVec 32) (rest : List (BitVec 32)) :=
  block 0 ++ ([exit 0] ++ (block 1 ++ ([exit 1] ++ (block 2 ++ ([exit 2] ++
    (block 3 ++ ([finishTop] ++ rest)))))))

def boot : List (BitVec 32) := [0x00010193#32,0x00fa0137#32,0x00000913#32,0xf71ff06f#32]
abbrev bootJump := 0x5800506f#32

structure Parts where
  scan : List (BitVec 32)
  batch : List (BitVec 32)
  fail : BitVec 32
  win : BitVec 32
  stop : BitVec 32
  exit : Fin 3 → BitVec 32
  rest : List (BitVec 32)
  extra : List Byte

namespace Parts
variable (p : Parts)

def batchTail := [0x2240006f#32] ++ drivers p.exit (boot ++ p.rest)
def tail := Lower.route p.stop (Sr.TopE.Select.code 0xf2dff06f p.batchTail)
def specImage := Lower.image p.scan p.batch bootJump p.fail p.win p.tail p.extra
def image := BootLz.lzSgImage p.specImage
def body := wotsBody Sr.UO.offerPre (fallbackMid p.scan p.batch)
    (Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x2980006f
      (Sr.UO.Guard.block (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
        Twins.start p.win (lowerFolds (savedFolds (Lower.bodyCode p.tail)))))))))

theorem specImage_eq : p.specImage = convertImage p.body (p.extra ++ Lower.books) := rfl

structure Fits : Prop where
  space : p.scan.length + p.batch.length = 95
  small : p.extra.length ≤ 60640
  align : p.extra.length%16 = 0
  noExtra : p.extra = []
  limit : 348448+4*p.rest.length+p.extra.length < MAX_PROGRAM_BYTES

theorem length : p.tail.length = 339+p.rest.length := by
  have n (l : Fin 4) : (block l).length = 32 := by fin_cases l <;> rfl
  simp only [tail,Lower.route,Sr.TopE.Select.code_length,batchTail,drivers,List.length_append,List.length_cons,List.length_nil,n,show boot.length = 4 from rfl]
  omega

theorem spec_data_length (h : p.Fits) : p.specImage.data.length = 322752 := by
  rw [p.specImage_eq]
  change (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ ((p.extra ++ Lower.books) ++ fTables)) ++
    (offerBytes ++ verifyData)).length = _
  simp only [List.length_append,List.length_replicate,h.noExtra,List.length_nil,
    Lower.books_length,Ntt.data_length,fTables_length,verifyData_length,
    show offerBytes.length = 32 from rfl]

theorem spec_byteSize (h : p.Fits) :
    p.specImage.byteSize = 348448+4*p.rest.length+p.extra.length := by
  rw [specImage,Lower.size _ _ _ _ _ _ _ h.space,p.length]
  omega

theorem spec_code_length (h : p.Fits) :
    p.specImage.code.length = 6424 + p.rest.length := by
  have hsz := p.spec_byteSize h
  have hd := p.spec_data_length h
  rw [Riscv.Image.byteSize,hd,h.noExtra,List.length_nil] at hsz
  omega

theorem byteSize (h : p.Fits) :
    p.image.byteSize = 32440+4*p.rest.length+p.extra.length := by
  have hc := p.spec_code_length h
  unfold image BootLz.lzSgImage Riscv.Image.byteSize
  have hclen : ((0x4540b06f#32 :: p.specImage.code.tail) ++ BootDp.sgBootCode ++ BootLz.sgLzBootCode).length =
      6424 + p.rest.length + 309 + 45 := by
    rw [List.length_append,List.length_append,List.length_cons,List.length_tail,hc,
      BootDp.sgBootCode_length,BootLz.sgLzBootCode_length]
    omega
  rw [hclen,BootLz.sgLzData_length,h.noExtra,List.length_nil]
  omega

theorem spec_valid (h : p.Fits) : p.specImage.Valid ⟨2754⟩ layout69 := by
  apply Lower.valid _ _ _ _ _ _ _ h.space h.small h.align
  rw [p.length]
  have := h.limit
  omega

theorem valid (h : p.Fits) : p.image.Valid ⟨2754⟩ layout69 := by
  refine ⟨?_,?_⟩
  · rw [p.byteSize h]
    have := h.limit
    omega
  · unfold image LayoutValid
    rw [BootLz.lzSgImage_dataBase p.specImage]
    decide

theorem data_fit (h : p.Fits) :
    (p.extra ++ Lower.books).length ≤ 63776 ∧ (p.extra ++ Lower.books).length%16 = 0 := by
  rw [List.length_append,Lower.books_length]
  have := h.small
  have := h.align
  omega

structure LinkAt (im : Image) : Prop where
  lower : Lower.At im
  route : CodeAt im 0x6f14 p.tail
  picker : CodeAt im 0x6f1c (Sr.TopE.Select.code 0xf2dff06f p.batchTail)
  children : CodeAt im 0x723c [0x2240006f#32]
  transform : ∀ l, Placed im l
  lowerExit : ∀ l : Fin 3, CodeAt im (pc ⟨l.val,by omega⟩ 128) [p.exit l]
  topExit : CodeAt im (pc 3 128) [finishTop]
  entry : CodeAt im Sr.UO.startPC [bootJump]
  beginAt : CodeAt im 0x7450 boot
  rest : CodeAt im 0x7460 p.rest

theorem spec_link (h : p.Fits) : p.LinkAt p.specImage := by
  have bound : 5564+p.tail.length < 2^32 := by
    have := h.limit
    unfold MAX_PROGRAM_BYTES at this
    rw [p.length]; omega
  obtain ⟨lower,_,_,_,entry,_,_,route⟩ :=
    Lower.linked p.scan p.batch bootJump p.fail p.win p.tail p.extra h.space bound
  obtain ⟨_,_,sel⟩ := Lower.routed lower route
  have pick : CodeAt p.specImage 0x6f1c (Sr.TopE.Select.code 0xf2dff06f p.batchTail) := sel
  have next := (Sr.TopE.Select.install pick (stop := 0x6f18)
    ⟨BitVec.ofNat 21 (2^21-212),rfl,rfl⟩).2
  obtain ⟨children,start⟩ := Fold91.split_code next
  change CodeAt p.specImage 0x7240 (drivers p.exit (boot ++ p.rest)) at start
  obtain ⟨b0,q⟩ := Fold91.split_code start
  obtain ⟨e0,q⟩ := Fold91.split_code q
  obtain ⟨b1,q⟩ := Fold91.split_code q
  obtain ⟨e1,q⟩ := Fold91.split_code q
  obtain ⟨b2,q⟩ := Fold91.split_code q
  obtain ⟨e2,q⟩ := Fold91.split_code q
  obtain ⟨b3,q⟩ := Fold91.split_code q
  obtain ⟨e3,last⟩ := Fold91.split_code q
  obtain ⟨startBoot,rest⟩ := Fold91.split_code last
  refine ⟨lower,route,pick,children,fun l => ?_,fun l => ?_,e3,entry,startBoot,rest⟩
  · rw [p.specImage_eq]
    apply placed _ _ (p.data_fit h).1 (p.data_fit h).2
    fin_cases l
    · exact b0
    · exact b1
    · exact b2
    · exact b3
  · fin_cases l
    · exact e0
    · exact e1
    · exact e2

private theorem step1_of_codeTailEq {oldImg newImg : Image}
    (heq : BootLift.CodeTailEq oldImg newImg)
    {s u : MachineState} {c : Nat} (hne : s.pc ≠ 0x1000#64) (h : Steps oldImg s 1 c u) :
    Steps newImg s 1 c u := by
  cases h with
  | step hf hs tail =>
    cases tail with
    | refl =>
      have hf' : fetch newImg s = some _ :=
        (BootLift.fetch_eq_of_codeTailEq heq hne (by rw [hf]; rfl)).trans hf
      exact Steps.step hf' hs (Steps.refl _)

private theorem wotsAt_of_codeTailEq {oldImg newImg : Image}
    (heq : BootLift.CodeTailEq oldImg newImg) {b : Word}
    (hb0 : 0x1004 ≤ b.toNat)
    (hb1 : 0x1004 ≤ (b + WOTS_unrank_wots).toNat)
    (hb2 : 0x1004 ≤ (b + WOTS_unrank_half).toNat)
    (h : Survive.WotsAt oldImg b) : Survive.WotsAt newImg b :=
  ⟨BootLift.codeAt_of_codeTailEq heq hb0 h.1,
   BootLift.codeAt_of_codeTailEq heq hb1 h.2,
   BootLift.codeAt_of_codeTailEq heq hb2 h.3⟩

private theorem offerAt_of_codeTailEq {oldImg newImg : Image}
    (heq : BootLift.CodeTailEq oldImg newImg)
    (h : Sr.UO.OfferAt oldImg) : Sr.UO.OfferAt newImg :=
  ⟨BootLift.codeAt_of_codeTailEq heq (by decide) h.1,
   BootLift.codeAt_of_codeTailEq heq (by decide) h.2,
   BootLift.codeAt_of_codeTailEq heq (by decide) h.3,
   wotsAt_of_codeTailEq heq (by decide) (by decide) (by decide) h.4⟩

private theorem partnersAt_of_codeTailEq {oldImg newImg : Image}
    (heq : BootLift.CodeTailEq oldImg newImg)
    (h : Sr.UO.PartnersAt oldImg) : Sr.UO.PartnersAt newImg :=
  ⟨offerAt_of_codeTailEq heq h.1,
   BootLift.codeAt_of_codeTailEq heq (by decide) h.2⟩

private theorem retryLinked_of_codeTailEq {oldImg newImg : Image}
    (heq : BootLift.CodeTailEq oldImg newImg)
    (h : Sr.UO.Retry.Linked oldImg) : Sr.UO.Retry.Linked newImg :=
  ⟨partnersAt_of_codeTailEq heq h.1,
   BootLift.codeAt_of_codeTailEq heq (by decide) h.2,
   BootLift.codeAt_of_codeTailEq heq (by decide) h.3,
   BootLift.codeAt_of_codeTailEq heq (by decide) h.4,
   BootLift.codeAt_of_codeTailEq heq (by decide) h.5,
   BootLift.codeAt_of_codeTailEq heq (by decide) h.6,
   BootLift.codeAt_of_codeTailEq heq (by decide) h.7,
   BootLift.codeAt_of_codeTailEq heq (by decide) h.8,
   fun s =>
     ⟨fun hp => step1_of_codeTailEq heq (by rw [hp]; decide) ((h.9 s).1 hp),
      fun hp => step1_of_codeTailEq heq (by rw [hp]; decide) ((h.9 s).2 hp)⟩⟩

private theorem twinsInstalled_of_codeTailEq {oldImg newImg : Image}
    (heq : BootLift.CodeTailEq oldImg newImg)
    (h : Sr.UO.Retry.Twins.Installed oldImg) : Sr.UO.Retry.Twins.Installed newImg :=
  ⟨BootLift.codeAt_of_codeTailEq heq (by decide) h.1,
   BootLift.codeAt_of_codeTailEq heq (by decide) h.2,
   BootLift.codeAt_of_codeTailEq heq (by decide) h.3⟩

private theorem lowerAt_of_codeTailEq {oldImg newImg : Image}
    (heq : BootLift.CodeTailEq oldImg newImg)
    (h : Lower.At oldImg) : Lower.At newImg := by
  refine ⟨⟨⟨fun l hl => ?_, fun l hl => ?_⟩, fun l => ?_, fun l => ?_,
      BootLift.codeAt_of_codeTailEq heq (by decide) h.1.flush,
      BootLift.codeAt_of_codeTailEq heq (by decide) h.1.done⟩,
    ⟨twinsInstalled_of_codeTailEq heq h.2.toInstalled,
      retryLinked_of_codeTailEq heq h.2.retry,
      BootLift.codeAt_of_codeTailEq heq (by decide) h.2.clear,
      BootLift.codeAt_of_codeTailEq heq (by decide) h.2.setup⟩,
    BootLift.codeAt_of_codeTailEq heq (by decide) h.3,
    BootLift.codeAt_of_codeTailEq heq (by decide) h.4,
    BootLift.codeAt_of_codeTailEq heq (by decide) h.5,
    BootLift.codeAt_of_codeTailEq heq (by decide) h.6,
    BootLift.codeAt_of_codeTailEq heq (by decide) h.7,
    BootLift.codeAt_of_codeTailEq heq (by decide) h.8,
    BootLift.codeAt_of_codeTailEq heq (by decide) h.9⟩
  · have hc := h.1.fold l hl
    fin_cases l <;> first | contradiction | exact BootLift.codeAt_of_codeTailEq heq (by decide) hc
  · have hc := h.1.ret l hl
    fin_cases l <;> first | contradiction | exact BootLift.codeAt_of_codeTailEq heq (by decide) hc
  · have hc := h.1.save l
    fin_cases l <;> exact BootLift.codeAt_of_codeTailEq heq (by decide) hc
  · have hc := h.1.back l
    fin_cases l <;> exact BootLift.codeAt_of_codeTailEq heq (by decide) hc

theorem link (h : p.Fits) : p.LinkAt p.image := by
  have hs := p.spec_link h
  have hpos : 0 < p.specImage.code.length := by rw [p.spec_code_length h]; omega
  have heq : BootLift.CodeTailEq p.specImage p.image := BootLz.lzSgImage_code_eq hpos
  refine ⟨lowerAt_of_codeTailEq heq hs.lower,
    BootLift.codeAt_of_codeTailEq heq (by decide) hs.route,
    BootLift.codeAt_of_codeTailEq heq (by decide) hs.picker,
    BootLift.codeAt_of_codeTailEq heq (by decide) hs.children,
    fun l => ?_, fun l => ?_,
    BootLift.codeAt_of_codeTailEq heq (by decide) hs.topExit,
    BootLift.codeAt_of_codeTailEq heq (by decide) hs.entry,
    BootLift.codeAt_of_codeTailEq heq (by decide) hs.beginAt,
    BootLift.codeAt_of_codeTailEq heq (by decide) hs.rest⟩
  · have ht := hs.transform l
    refine ⟨BootLift.codeAt_of_codeTailEq heq (by decide) ht.core,
      BootLift.codeAt_of_codeTailEq heq (by decide) ht.prf,
      BootLift.codeAt_of_codeTailEq heq (by decide) ht.ret,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases l <;> exact BootLift.codeAt_of_codeTailEq heq (by decide) ht.conv
    · fin_cases l <;> exact BootLift.codeAt_of_codeTailEq heq (by decide) ht.back
    · fin_cases l <;> exact BootLift.codeAt_of_codeTailEq heq (by decide) ht.start
    · fin_cases l <;> exact BootLift.codeAt_of_codeTailEq heq (by decide) ht.call
    · fin_cases l <;> exact BootLift.codeAt_of_codeTailEq heq (by decide) ht.reset
    · fin_cases l <;> exact BootLift.codeAt_of_codeTailEq heq (by decide) ht.arg
    · fin_cases l <;> exact BootLift.codeAt_of_codeTailEq heq (by decide) ht.copy
    · fin_cases l <;> exact BootLift.codeAt_of_codeTailEq heq (by decide) ht.move
    · fin_cases l <;> exact BootLift.codeAt_of_codeTailEq heq (by decide) ht.next
  · fin_cases l <;> exact BootLift.codeAt_of_codeTailEq heq (by decide) (hs.lowerExit _)

theorem spec_layout (h : p.Fits) : Keygen.Table (dataBase p.specImage) ∧
    dataBase p.specImage + p.specImage.data.length = MEMORY_BYTES := by
  rw [p.specImage_eq]
  exact data_layout _ _ (p.data_fit h).1 (p.data_fit h).2

theorem data_at (h : p.Fits) (d : DataAt p.specImage.data (dataBase p.specImage) s) :
    DataAt Ntt.data (dataBase p.specImage) s ∧ Survive.RodataAt s ∧
    ∀ l, DataAt (Setup.book l) (Lower.addr l) s :=
  ⟨ntt_data p.body (p.extra ++ Lower.books) d, loaded_ro (p.extra ++ Lower.books) p.body (p.data_fit h).1 (p.data_fit h).2 d,
    Lower.loaded (extra := p.extra) h.small h.align (body := p.body) d⟩

open ShrincsGolfCandidate.S2795.Machine.RodInit (dataSt load_ne load_word load_bytes seed_lo seed_hi len_bytes)

theorem read_initial (addr : Keygen.Table (dataBase im))
    (sz : dataBase im+im.data.length = MEMORY_BYTES) (sub : Submission) (sk : SecretKey) (msg : Message)
    (lay : sub.layout = layout69) (code : sub.image .sign = im) :
    let s := initialState sub .sign (sk,msg)
    s.pc = 0x1000 ∧ s.getReg .x2 = w (dataBase im) ∧
      DataAt im.data (dataBase im) s ∧
      s.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 ∧
      s.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 ∧
      (∀ i < 4, s.getMem (w (8*i)) = sk.extractLsb' (64*i) 64) ∧
      (∀ i < 4, s.getMem (w (48+8*i)) = msg.extractLsb' (64*i) 64) := by
  let base := dataBase im
  let a := dataSt base im.data
  let b := a.writeBytesAsWords (w 0) (bytes sk)
  let c := b.writeBytesAsWords (w 48) (bytes msg)
  have init : initialState sub .sign (sk,msg) = c.setReg .x2 (w base) := by
    simp only [initialState,code,inputBuffers,lay,List.foldl_cons,List.foldl_nil]
    rfl
  have bound : base+im.data.length = 2^24 := sz
  have above : 0x100000 ≤ base := addr.above
  have keep (q : Word) (hq : q.toNat < 48 ∨ 80 ≤ q.toNat) : c.getMem q = b.getMem q :=
    load_ne b 48 32 _ q (len_bytes msg) (by decide) hq
  dsimp only
  rw [init]
  refine ⟨?_,MachineState.getReg_setReg_eq (by decide),?_,
    (keep 16 (by decide)).trans ((load_bytes a 0 sk rfl (by decide) 2 (by decide)).trans (seed_lo sk)),
    (keep 24 (by decide)).trans ((load_bytes a 0 sk rfl (by decide) 3 (by decide)).trans (seed_hi sk)),?_,?_⟩
  · simp only [c,b,a,dataSt,MachineState.pc_setReg,MachineState.pc_writeBytesAsWords]; rfl
  · intro j hj
    have hi : 80 ≤ (w (base+8*j)).toNat := by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega
    exact (keep _ (.inr hi)).trans ((load_ne a 0 32 _ _ (len_bytes sk) (by decide)
      (Or.inr (by omega))).trans (load_word im.data j base initialMachine (by omega) hj))
  · intro i hi
    have k := keep (w (8*i)) (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega)
    exact k.trans (by
      simpa only [Nat.zero_add] using load_bytes a 0 sk rfl (by decide) i (by omega))
  · intro i hi
    exact load_bytes b 48 msg rfl (by decide) i (by omega)

shrincs_block bootBlock := symRun {} boot 0x7450#64 4

theorem boot_run (h : p.Fits) (hlen : p.specImage.code.length = 11232)
    {sub : Submission} (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    ∃ k cyc t, k ≤ 1560008 ∧ cyc ≤ 1790008 ∧ Steps p.image s k cyc t ∧
      t.pc = pc 3 ∧ t.getReg .x3 = w (dataBase p.specImage) ∧
      t.getReg .x2 = 0xfa0000 ∧ t.getReg .x18 = 0 ∧
      DataAt p.specImage.data (dataBase p.specImage) t ∧
      (∀ i < 4, t.getMem (w (8*i)) = sk.extractLsb' (64*i) 64) ∧
      (∀ i < 4, t.getMem (w (48+8*i)) = msg.extractLsb' (64*i) 64) ∧
      t.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 ∧
      t.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 := by
  have hd : p.specImage.data.length = 322752 := p.spec_data_length h
  have hdb : dataBase p.specImage = 0xfb1340 := by
    unfold dataBase; rw [hd]; rfl
  have hntt : p.specImage.data.take 109408 = Ntt.data ++ List.replicate 8 0 := by
    rw [p.specImage_eq]
    change (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ ((p.extra ++ Lower.books) ++ fTables)) ++
      (offerBytes ++ verifyData)).take 109408 = _
    rw [List.append_assoc, List.take_left' (by rw [List.length_append, List.length_replicate, Ntt.data_length])]
  have hdp : (p.specImage.data.drop 117808).take 192512 = BootDp.sgDpConcat := by
    rw [p.specImage_eq]
    change ((((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ ((p.extra ++ Lower.books) ++ fTables)) ++
      (offerBytes ++ verifyData)).drop 117808).take 192512 = _
    have hpre : ((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ ((p.extra ++ Lower.books) ++ fTables)).length = 114272 := by
      simp only [List.length_append, List.length_replicate, h.noExtra, List.length_nil,
        Lower.books_length, Ntt.data_length, fTables_length]
    have hvo : offerBytes.length = 32 := rfl
    have hlay : (dataSections.map (fun q => (q.1, q.2.length))).take 2 =
        [(RO_FOLD_ODD, 1552), (RO_FOLD_EVEN, 1952)] := by
      rw [dataSections_layout]; rfl
    have hpre2_len : ((dataSections.take 2).flatMap Prod.snd).length = 3504 := by
      rw [List.length_flatMap]
      have h2 : (dataSections.take 2).map (fun a => a.2.length) = [1552, 1952] := by
        have h1 : (dataSections.take 2).map (fun q => (q.1, q.2.length)) =
            [(RO_FOLD_ODD, 1552), (RO_FOLD_EVEN, 1952)] := by
          rw [← List.map_take] at hlay; exact hlay
        simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) h1
      rw [h2]; decide
    have hmid : ((dataSections.drop 2).take 4).flatMap Prod.snd = BootDp.sgDpConcat := by
      simp only [dataSections, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
        List.take_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_assoc, BootDp.sgDpConcat]
    have hds_split : dataSections = dataSections.take 2 ++ (dataSections.drop 2).take 4 ++ dataSections.drop 6 := by
      calc dataSections
          = dataSections.take 2 ++ dataSections.drop 2 := (List.take_append_drop 2 dataSections).symm
        _ = dataSections.take 2 ++ ((dataSections.drop 2).take 4 ++ (dataSections.drop 2).drop 4) := by
              rw [List.take_append_drop 4 (dataSections.drop 2)]
        _ = dataSections.take 2 ++ (dataSections.drop 2).take 4 ++ dataSections.drop 6 := by
              rw [← List.append_assoc, List.drop_drop]
    have hvf : verifyData = (dataSections.take 2).flatMap Prod.snd ++
        (BootDp.sgDpConcat ++ (dataSections.drop 6).flatMap Prod.snd) := by
      unfold verifyData
      conv_lhs => rw [hds_split, List.flatMap_append, List.flatMap_append, hmid, List.append_assoc]
    have hjoin : ((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ ((p.extra ++ Lower.books) ++ fTables)) ++
        (offerBytes ++ ((dataSections.take 2).flatMap Prod.snd ++
          (BootDp.sgDpConcat ++ (dataSections.drop 6).flatMap Prod.snd))) =
        ((((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ ((p.extra ++ Lower.books) ++ fTables)) ++
          offerBytes) ++ (dataSections.take 2).flatMap Prod.snd) ++
          (BootDp.sgDpConcat ++ (dataSections.drop 6).flatMap Prod.snd) := by
      simp only [List.append_assoc]
    have hplen : (((((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ ((p.extra ++ Lower.books) ++ fTables)) ++
        offerBytes) ++ (dataSections.take 2).flatMap Prod.snd)).length = 117808 := by
      simp only [List.length_append, hpre, hvo, hpre2_len]
    rw [hvf, hjoin, List.drop_left' hplen, List.take_left' BootDp.sgDpConcat_length]
  have hmt : BootDp.sgMidTailData p.specImage.data = BootLz.sgTargetData := by
    have hntt_len : (Ntt.data ++ List.replicate 8 (0 : Byte)).length = 109408 := by
      rw [List.length_append, List.length_replicate, Ntt.data_length]
    have hpre_mid : (Ntt.data ++ List.replicate 8 (0 : Byte)) ++ ((p.extra ++ Lower.books) ++ fTables) =
        Ntt.data ++ List.replicate 8 (0 : Byte) ++ Lower.books ++ fTables := by
      rw [h.noExtra, List.nil_append]; simp only [List.append_assoc]
    have hvf : verifyData = (dataSections.take 2).flatMap Prod.snd ++
        (BootDp.sgDpConcat ++ (dataSections.drop 6).flatMap Prod.snd) := by
      unfold verifyData
      have hmid : ((dataSections.drop 2).take 4).flatMap Prod.snd = BootDp.sgDpConcat := by
        simp only [dataSections, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
          List.take_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.append_assoc, BootDp.sgDpConcat]
      have hds_split : dataSections = dataSections.take 2 ++ (dataSections.drop 2).take 4 ++ dataSections.drop 6 := by
        calc dataSections
            = dataSections.take 2 ++ dataSections.drop 2 := (List.take_append_drop 2 dataSections).symm
          _ = dataSections.take 2 ++ ((dataSections.drop 2).take 4 ++ (dataSections.drop 2).drop 4) := by
                rw [List.take_append_drop 4 (dataSections.drop 2)]
          _ = dataSections.take 2 ++ (dataSections.drop 2).take 4 ++ dataSections.drop 6 := by
                rw [← List.append_assoc, List.drop_drop]
      conv_lhs => rw [hds_split, List.flatMap_append, List.flatMap_append, hmid, List.append_assoc]
    have hlay : (dataSections.map (fun q => (q.1, q.2.length))).take 2 =
        [(RO_FOLD_ODD, 1552), (RO_FOLD_EVEN, 1952)] := by
      rw [dataSections_layout]; rfl
    have hpre2_len : ((dataSections.take 2).flatMap Prod.snd).length = 3504 := by
      rw [List.length_flatMap]
      have h2 : (dataSections.take 2).map (fun a => a.2.length) = [1552, 1952] := by
        have h1 : (dataSections.take 2).map (fun q => (q.1, q.2.length)) =
            [(RO_FOLD_ODD, 1552), (RO_FOLD_EVEN, 1952)] := by
          rw [← List.map_take] at hlay; exact hlay
        simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) h1
      rw [h2]; decide
    have hmid8400_len : (Lower.books ++ fTables ++ offerBytes ++ (dataSections.take 2).flatMap Prod.snd).length = 8400 := by
      simp only [List.length_append, Lower.books_length, fTables_length,
        show offerBytes.length = 32 from rfl, hpre2_len]
    have hsplit : p.specImage.data =
        (Ntt.data ++ List.replicate 8 (0 : Byte)) ++
          ((Lower.books ++ fTables ++ offerBytes ++ (dataSections.take 2).flatMap Prod.snd) ++
            (BootDp.sgDpConcat ++ (dataSections.drop 6).flatMap Prod.snd)) := by
      rw [p.specImage_eq]
      change ((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ ((p.extra ++ Lower.books) ++ fTables)) ++
        (offerBytes ++ verifyData) = _
      rw [h.noExtra, List.nil_append, hvf]
      simp only [List.append_assoc]
    have hdrop109 : p.specImage.data.drop 109408 =
        (Lower.books ++ fTables ++ offerBytes ++ (dataSections.take 2).flatMap Prod.snd) ++
          (BootDp.sgDpConcat ++ (dataSections.drop 6).flatMap Prod.snd) := by
      rw [hsplit, List.drop_left' hntt_len]
    have hmid_part : (p.specImage.data.drop 109408).take 8400 =
        Lower.books ++ fTables ++ offerBytes ++ (dataSections.take 2).flatMap Prod.snd := by
      rw [hdrop109, List.take_left' hmid8400_len]
    have htail_part : p.specImage.data.drop 310320 = (dataSections.drop 6).flatMap Prod.snd := by
      rw [show (310320 : Nat) = 109408 + 8400 + 192512 by decide, ← List.drop_drop, ← List.drop_drop,
        hdrop109, List.drop_left' hmid8400_len, List.drop_left' BootDp.sgDpConcat_length]
    unfold BootDp.sgMidTailData BootLz.sgTargetData
    rw [hmid_part, htail_part]
  obtain ⟨a, kb, cycb, hkb, hcycb, hboot, hapc, hax2, hadata, hask, hamsg, haslo, hashi⟩ :=
    BootLz.lz_sg_boot_run p.specImage hlen hd hntt hdp hmt sub sk msg lay code
  have heq : BootLift.CodeTailEq p.specImage p.image :=
    BootLz.lzSgImage_code_eq (by rw [hlen]; decide)
  have h1Old : CodeAt p.specImage 0x13dc#64 [0x0640006f#32] := by
    rw [p.specImage_eq]
    exact ⟨by decide, by decide, by decide, ⟨TreeField.prfCode ++ (0x00008067#32 :: conversions p.body), rfl⟩⟩
  have h2Old : CodeAt p.specImage bodyEntry [0x3e40006f#32] := by
    rw [p.specImage_eq]
    exact ⟨by decide, by decide, by decide, ⟨(conversions p.body).tail, rfl⟩⟩
  have hb : p.body.length < 2 ^ 32 := by
    have cap := (p.spec_valid h).1
    rw [p.specImage_eq, convert_byteSize] at cap
    unfold MAX_PROGRAM_BYTES at cap
    omega
  have hgoOld : CodeAt p.specImage mainEntry [0x6ac0006f#32] :=
    CodeAt.sub (main_code p.body (p.extra ++ Lower.books) hb) 0 1 (by
      change 0+1 ≤ (wotsBody Sr.UO.offerPre _ _).length
      simp only [wotsBody,List.length_append,show Sr.UO.offerPre.length = 92 from rfl]; omega)
  have h1 := BootLift.codeAt_of_codeTailEq heq (by decide) h1Old
  have h2 := BootLift.codeAt_of_codeTailEq heq (by decide) h2Old
  have hgo := BootLift.codeAt_of_codeTailEq heq (by decide) hgoOld
  have link := p.link h
  have hf1 : fetch p.image a = some (.base (.JAL .x0 100#21)) := by
    rw [CodeAt.fetch_at h1 0 0x0640006f#32 rfl a (hapc.trans (BitVec.add_zero _).symm)]; rfl
  let s1 := a.setPC (a.pc + signExtend21 100#21)
  have hs1 : Steps p.image a 1 1 s1 := Steps.of_j hf1
  have hs1_pc : s1.pc = bodyEntry := by change a.pc + signExtend21 100#21 = bodyEntry; rw [hapc]; rfl
  have hf2 : fetch p.image s1 = some (.base (.JAL .x0 996#21)) := by
    rw [CodeAt.fetch_at h2 0 0x3e40006f#32 rfl s1 (hs1_pc.trans (BitVec.add_zero _).symm)]; rfl
  let s2 := s1.setPC (s1.pc + signExtend21 996#21)
  have hs2 : Steps p.image s1 1 1 s2 := Steps.of_j hf2
  have hs2_pc : s2.pc = mainEntry := by change s1.pc + signExtend21 996#21 = mainEntry; rw [hs1_pc]; rfl
  have hs3 : Steps p.image s2 1 1 (s2.setPC Sr.UO.startPC) :=
    Sr.UO.Retry.jump hgo 0x6ac rfl hs2_pc
  have hs4 : Steps p.image (s2.setPC Sr.UO.startPC) 1 1 ((s2.setPC Sr.UO.startPC).setPC 0x7450#64) :=
    Sr.UO.Retry.jump link.entry 0x5580 rfl rfl
  let s4 := (s2.setPC Sr.UO.startPC).setPC 0x7450#64
  have hrun := symRun_sound bootBlock link.beginAt s4 rfl trivial
  let t := bootBlock.res.toState s4
  have ht_mem : ∀ q, t.getMem q = a.getMem q := fun q => by
    have hm4 : (bootBlock.res.toState s4).getMem q = s4.getMem q :=
      SymState.memEq_of_nil rfl s4 _ q
    exact hm4.trans (by dsimp only [s4, s2, s1]; simp only [MachineState.getMem_setPC])
  have hx2_s4 : s4.getReg .x2 = w (dataBase p.specImage) := by
    dsimp only [s4, s2, s1]
    simp only [MachineState.getReg_setPC, hax2, hdb]
  have ht_x3 : t.getReg .x3 = w (dataBase p.specImage) := by
    change s4.getReg .x2 = w (dataBase p.specImage)
    exact hx2_s4
  exact ⟨kb + 8, cycb + 8, t, by omega, by omega,
    ((((hboot.trans hs1).trans hs2).trans hs3).trans hs4).trans hrun,
    rfl, ht_x3, rfl, rfl,
    fun i hi => (ht_mem _).trans (hdb ▸ hadata i hi),
    fun i hi => (ht_mem _).trans (hask i hi),
    fun i hi => (ht_mem _).trans (hamsg i hi),
    (ht_mem 16).trans haslo, (ht_mem 24).trans hashi⟩

def Inputs (s : MachineState) (sk : SecretKey) (msg : Message) : Prop :=
  DataAt p.specImage.data (dataBase p.specImage) s ∧
  (∀ i < 4, s.getMem (w (8*i)) = sk.extractLsb' (64*i) 64) ∧
  (∀ i < 4, s.getMem (w (48+8*i)) = msg.extractLsb' (64*i) 64)

theorem inputs_keep (h : p.Fits) {sk : SecretKey} {msg : Message} (a : p.Inputs s sk msg)
    (fr : MemEqOutside (SFit.treeFrame 3 false ++ Lower.searchFrame) s t) :
    p.Inputs t sk msg := by
  have bound : dataBase p.specImage+p.specImage.data.length = 2^24 := (p.spec_layout h).2
  have base : 0xfa2660 ≤ dataBase p.specImage := by
    rw [p.specImage_eq]
    exact (Link.linked (conversions p.body) _ (p.data_fit h).1 (p.data_fit h).2).2.2.1
  refine ⟨fun i hi => (fr _ ?_).trans (a.1 i hi),fun i hi => (fr _ ?_).trans (a.2.1 i hi),
    fun i hi => (fr _ ?_).trans (a.2.2 i hi)⟩
  all_goals
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [SFit.treeFrame,Lower.searchFrame,show SFit.cacheEnd = 0x6fe5d0 from rfl]; omega

variable {sub : Submission} {sk : SecretKey} {msg : Message}

/-- Allow one saved active leaf, including its return. A fresh tree also
executes each ordinary leaf once, with 512 cycles per ordinary caller.
Both paths retain 800 cycles for setup and the active caller. -/
def leafBudget (l : Fin 4) (lf : Nat) (cached : Bool) :=
  (Fold91.Trace.price l (Fold91.Trace.first l lf) (Fold91.row91 l).size).cycles + 1 + 800 +
    if cached then 0 else
      (htN l - 1) * ((Fold91.total l (Fold91.row91 l).size).cycles + 1 + 512)

theorem lower_room (hl : l.val < 3) (lf : Nat) (cached : Bool) :
    cycles l + leafBudget l lf cached ≤ (if cached then SFit.hit l else SFit.fresh l) := by
  rw [prices,leafBudget,Fold91.Trace.active_charge l hl,Fold91.leaf_charge]
  fin_cases l <;> first | contradiction | cases cached <;> decide

/-- On either retry path recover the seed from the preserved input.
Stop on the layer's exit word, before launching any leaf. -/
theorem lower_run (h : p.Fits) (hl : l.val < 3) (inp : p.Inputs s sk msg)
    (hp : s.pc = pc l) (base : s.getReg .x3 = w (dataBase p.specImage))
    (tree : Fin (2^64)) (tr : s.getReg .x18 = w tree) :
    SimRun p.image s (coefsM (S2795.skSeedOf sk) l tree) (steps l) fun t cs c =>
      t.pc = pc l 128 ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside frame s t ∧
      p.Inputs t sk msg ∧ Matrix l cs t ∧ c.cycles = cycles l ∧
      c.blocks = TreeField.prfCalls l ∧ c.calls = TreeField.prfCalls l ∧
      ∀ lf cached, c.cycles + leafBudget l lf cached ≤
        (if cached then SFit.hit l else SFit.fresh l) := by
  have run := starts_run ((p.link h).transform l) (p.spec_layout h).1 (p.data_at h inp.1).1 hp
    base tree tr (S2795.skSeedOf sk) ((inp.2.1 2 (by decide)).trans (seed_lo sk))
      ((inp.2.1 3 (by decide)).trans (seed_hi sk))
  refine run.conseq le_rfl ?_
  rintro t cs c ⟨pos,stack,fr,cells,cyc,blocks,calls⟩ _
  refine ⟨pos,stack,fr,p.inputs_keep h inp ?_,cells,cyc,blocks,calls,?_⟩
  · intro q hq
    apply fr
    simp [SFit.treeFrame,Lower.searchFrame,frame] at hq ⊢
    omega
  · rw [cyc]
    exact lower_room hl

theorem scatter_initial (h : p.Fits) (hlen : p.specImage.code.length = 11232)
    (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    ∃ k cyc a, k ≤ 1560008 ∧ cyc ≤ 1790008 ∧ Steps p.image s k cyc a ∧
      a.getReg .x2 = 0xfa0000 ∧ p.Inputs a sk msg ∧
      Lower.Scatter p.image a (S2795.skSeedOf sk) (steps 3+1) := by
  obtain ⟨table,bound⟩ := p.spec_layout h
  obtain ⟨k,cyc,a,hk,hcyc,sa,ap,base,stack,x18,d',key,message,lo,hi⟩ :=
    p.boot_run h hlen lay code sk msg
  obtain ⟨ntt,ro,book⟩ := p.data_at h d'
  have link := p.link h
  exact ⟨k,cyc,a,hk,hcyc,sa,stack,⟨d',key,message⟩,
    top_scatter (link.transform 3) link.topExit table ntt ro (book 3) ap base x18 _ lo hi⟩

def cacheSteps := 1560008 + (steps 3+1+(10730309+3))

/-- The signer has executed all coefficient queries and all 412 saved leaves.
No search continuation is needed to reach this point. -/
theorem initial_leaves (h : p.Fits) (hlen : p.specImage.code.length = 11232)
    (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    SimRun p.image s (Sparse.leavesM (S2795.skSeedOf sk)) cacheSteps fun t ys k =>
      t.pc = 0x6c20 ∧ t.getReg .x2 = 0xfa0000 ∧ t.getReg .x3 = w (Lower.addr 3) ∧
      t.getReg .x12 = 0 ∧ DataAt (Setup.book 3) (Lower.addr 3) t ∧
      StagedEnds Setup.d3.top t (ys.map Prod.fst) ∧ Fold91.Trace.TopLoop.CacheAt t (ys.map Prod.snd) ∧
      k.blocks ≤ 380854 ∧ k.cycles ≤ 1790008+SFit.fresh 3 := by
  obtain ⟨k,cyc,a,hk,hcyc,sa,stack,_,pre⟩ := p.scatter_initial h hlen lay code sk msg
  refine (SimRun.steps_then sa (Lower.leaves_run (p.link h).lower pre)).conseq (Nat.add_le_add_right hk _) ?_
  rintro t ys k' ⟨c,⟨pos,reg,tree,book,staged,save,⟨sp,cap,_⟩,blocks⟩,_,rfl⟩ _
  simp only [Bool.false_eq_true, ↓reduceIte] at cap
  exact ⟨pos,sp.trans stack,reg,tree,book,staged,save,
    by simpa only [ExecCost.add,Nat.zero_add] using blocks,
    by simpa only [ExecCost.add] using Nat.add_le_add hcyc cap⟩

open ShrincsGolfCandidate.S2795.Machine.Specs

/-- Both search outcomes preserve the key, message and private tables.
The shared child runs after the packed walk are supplied by RVK. -/
theorem driver_of_children (h : p.Fits)
    (children : Sr.TopE.Select.Children p.image 0x6f1c sp) : Lower.Driver p.image sp :=
  Sr.TopE.Select.signer (p.link h).picker children

theorem sparseTree_spec (h : p.Fits) (hlen : p.specImage.code.length = 11232)
    (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (children : Sr.TopE.Select.Children p.image 0x6f1c 0xfa0000) (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    SimRun p.image s (Sparse.treeM searchP (S2795.skSeedOf sk)) (1560008+(steps 3+1+(10730309+3)+SFit.lists 3))
      fun t z c => Sr.TopE.Picked 0x6f18 0xfa0000 t z.1.top ∧
        (∀ pair, z.1.top = some pair → FitPair (htShape 3) pair) ∧ Fold91.Trace.TopLoop.CacheAt t z.2 ∧
        p.Inputs t sk msg ∧ c.blocks ≤ 492598 ∧ c.cycles ≤ 1790008+SFit.layer 3 := by
  obtain ⟨k,cyc,a,hk,hcyc,sa,stack,inp,pre⟩ := p.scatter_initial h hlen lay code sk msg
  have link := p.link h
  have run := Lower.tree_run link.lower link.route pre (by rw [stack]; exact p.driver_of_children h children)
  refine (SimRun.steps_then sa run).conseq (Nat.add_le_add_right hk _) ?_
  rintro t z k' ⟨c,⟨picked,fit,cache,fr,blocks,cap⟩,_,rfl⟩ _
  rw [stack] at picked
  exact ⟨picked,fit,cache,p.inputs_keep h inp fr,
    by simpa only [ExecCost.add,Nat.zero_add] using blocks,
    by simpa only [ExecCost.add] using Nat.add_le_add hcyc cap⟩

end Parts
end ShrincsGolfCandidate.S2769.Machine.Survive.Starts

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Scheme
open Survive Packed Retry
open Retry.Lower (W)
open ShrincsGolfCandidate.S2795.Machine.Specs

/-- Signer entry to the packed lower search. The attached image supplies all
four books, the mask rows, and the shared unranking tables. The caller
provides the staged ends and parent parameters, with 48 bytes free below
the stack pointer and 144 above. The legacy mask interface remains in
Machine.IfaceSign for its existing consumers. -/
def MsUSpec (im specIm : Image) : Prop :=
  ∀ (s : MachineState) (l : Fin 4) (tree tr lf cr F : Nat) (ends : List (List Node)),
    s.pc = 0x6aa4 → l.val < 3 → tree < 2^64 → tr < 2^64 →
    lf < htN (l.val+1) → cr < htCarryT (l.val+1) →
    DataAt specIm.data (dataBase specIm) s → StagedEnds (Setup.plan l tree) s ends →
    s.getReg .x3 = W (Lower.addr l) → s.getReg .x12 = W tree →
    s.getReg .x10 = W (TAG_H_WOTS + (l.val+1)*2^8 + lf*2^12) →
    s.getReg .x11 = W tr → s.getReg .x28 = W cr → s.getReg .x29 = W (RO_META+128*(l.val+1)) →
    s.getReg .x2 = W F → F%8 = 0 → MS_TAB_END+48 ≤ F → F+144 ≤ 0xfa0000 →
    SimRun im s (fullUP (upCtx (htCtx l tree ends) (htHeight l) (l.val+1) tr lf)
      (accU (skipOK (l.val+1)) (l.val+1) cr) (htShape l) (htHeight l)) (Lower.price l)
      fun t y c => MemEqOutside (Lower.frame (Setup.plan l tree) F) s t ∧
        t.getReg .x2 = s.getReg .x2 ∧ DataAt specIm.data (dataBase specIm) t ∧
        c.blocks ≤ (htShape l).lazyHard (fun _ => 1) (htHeight l) + mTop l ∧
        c.cycles + 104568 ≤ Lower.price l ∧
        match y with
        | none => t.pc = outPC ∧ t.getReg .x10 = 0
        | some (pair,ans) => t.pc = 0x26d0 ∧ t.getReg .x10 = 1 ∧ PairAt t 0x60000 (htShape l) pair ∧
            WDigs t ((decodeHWotsTarget (l.val+1) cr ans).getD []) (htL (l.val+1))

theorem search_data {im : Image} {s t : MachineState} {d : WalkPlan} {F : Nat}
    (hi : F+144 ≤ 0xfa0000) (lo : 0xfa0000 ≤ dataBase im)
    (bound : dataBase im+im.data.length = MEMORY_BYTES)
    (data : DataAt im.data (dataBase im) s) (fr : MemEqOutside (Lower.frame d F) s t) :
    DataAt im.data (dataBase im) t := by
  intro i hi'
  refine (fr _ ?_).trans (data i hi')
  unfold MEMORY_BYTES at bound
  rw [bv_ofNat_toNat_of_lt (by omega)]
  obtain ⟨_,width,lim,_,last⟩ := d.bounds
  simp [Lower.frame,UB,rootRange,Twins.ranges,Twins.cell,stateAddr]
  omega

theorem msU (p : Starts.Parts) (h : p.Fits) : MsUSpec p.image p.specImage := by
  intro s l tree tr lf cr F ends pos hl _ _ le carry data staged reg word header parent value rowAddr sp al lo hi
  obtain ⟨_,ro,book⟩ := p.data_at h data
  have a : Lower.Parent s (Lower.parent l tr lf cr) := ⟨header,parent,value,rowAddr,rfl,ro⟩
  have run := Lower.msU_run (p.link h).lower pos hl le carry reg (book l) a staged sp al lo
    (hi.trans (by decide)) word
  refine run.conseq le_rfl ?_
  rintro t y c ⟨fr,stack,count,cap,post⟩ _
  have base : 0xfa0000 ≤ dataBase p.specImage := by
    rw [p.specImage_eq]
    exact (by decide : 0xfa0000 ≤ 0xfa2660).trans
      (Link.linked (Link.conversions p.body) _ (p.data_fit h).1 (p.data_fit h).2).2.2.1
  exact ⟨fr,stack,search_data hi base (p.spec_layout h).2 data fr,count,cap,post⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.UO
