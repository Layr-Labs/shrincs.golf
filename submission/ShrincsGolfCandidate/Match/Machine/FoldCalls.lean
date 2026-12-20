-- Modified 2026-12-19 (Yukon, signer 2B): the walks return through `T` (no `ret` word); `fee`/`plainFee` follow `cost`/`ordCost`; `body_eq` over `basePrice`.
-- Modified 2026-12-19 (Yukon, signer M1): `piece_run`/`prefix_run`/`leaf_run` and the ordinary walks run the chain loop; new `fee`/`plainFee` and `body_eq`.
-- Modified 2026-12-16 by PiHiker. Use the same list of chain calls with or without recording.
import ShrincsGolfCandidate.Match.Machine.FoldStart

/-! # Two streams of calls serve all four layers

The head block takes fifteen steps through the indirection at x8. The walk
returns through x4. All chain-end stores and their proofs are unchanged.
-/
namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Survive.Fold91
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers


namespace Trace.Compact

open SFit (activeBase activeCount bitmap cacheEnd points)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
variable {image : Image} {base : Word} {l : Fin 4} {c tree lf src dst i j n : Nat}
    {s t u : MachineState} {x : S54F.Sends} {v : S54F.Table}

abbrev clob : List Reg := .x4 :: Trace.clob

structure Move (l : Fin 4) (dst i j : Nat) (s t : MachineState) : Prop where
  regs : RegsPreserved clob s t
  mem : MemEqOutside (frame l dst) s t
  cursor : Cursor l j t
  keep : ∀ a < i, ∀ y, Point l i a s y → Point l j a t y
  le : i ≤ j

theorem Move.trans (a : Move l dst i j s t) (b : Move l dst j n t u) : Move l dst i n s u :=
  ⟨a.regs.trans b.regs (fun _ z => z) (fun _ z => z),a.mem.trans b.mem,b.cursor,
    fun k hk y h => b.keep k (hk.trans_le a.le) y (a.keep k hk y h),a.le.trans b.le⟩


private theorem weaken (h : Trace.Move l dst i j s t) : Move l dst i j s t :=
  ⟨h.regs.mono (by decide),h.mem,h.cursor,h.keep,h.le⟩


theorem linkedGen {tab : Nat} (a : Word) (g : GenAtBase tab l tree lf src dst x c v s) :
    GenAtBase tab l tree lf src dst x c v (s.setReg .x4 a) :=
  ⟨g.inputs,⟨g.bufs.ro,g.bufs.treeWord,g.bufs.zeros,fun j hj =>
    let p := g.bufs.pairs j hj
    ⟨p.treeWord,p.fst,p.snd,p.bits⟩⟩,g.zeros,g.outs,
    g.x5,g.x9,g.x11,g.x12,g.x21,g.x22,g.x23,g.x24,g.x25,g.x26,g.x27⟩

theorem linkedMode (s : MachineState) (a : Word) : RegsPreserved [.x4] s (s.setReg .x4 a) := by
  intro r h
  have hn : r ≠ .x4 := by intro e; subst r; exact h (by decide)
  simp [MachineState.getReg,MachineState.setReg,hn]

theorem linkedMove (a : Word) (cur : Cursor l i s) : Move l dst i i s (s.setReg .x4 a) := by
  refine ⟨(linkedMode s a).mono (by decide),fun _ _ => rfl,?_,?_,le_rfl⟩
  · simpa [Cursor,MachineState.getReg,MachineState.getMem,MachineState.setReg] using cur
  · intro j hj y p
    simpa [Point,acc,lowAt,NodeAt,MachineState.getReg,MachineState.getMem,MachineState.setReg] using p
theorem leave_gen {tab : Nat} (a : Word) (g : GenAtBase tab l tree lf src dst x c v s) :
    GenAtBase tab l tree lf src dst x c v (s.setPC a) :=
  ⟨g.inputs,⟨g.bufs.ro,g.bufs.treeWord,g.bufs.zeros,fun j hj =>
    let p := g.bufs.pairs j hj
    ⟨p.treeWord,p.fst,p.snd,p.bits⟩⟩,g.zeros,g.outs,
    g.x5,g.x9,g.x11,g.x12,g.x21,g.x22,g.x23,g.x24,g.x25,g.x26,g.x27⟩

/-- `GenAtBase` does not read `x8`. -/
theorem x8Gen {tab : Nat} (a : Word) (g : GenAtBase tab l tree lf src dst x c v (s.setReg .x8 a)) :
    GenAtBase tab l tree lf src dst x c v s :=
  ⟨g.inputs,⟨g.bufs.ro,g.bufs.treeWord,g.bufs.zeros,fun j hj =>
    let p := g.bufs.pairs j hj
    ⟨p.treeWord,p.fst,p.snd,p.bits⟩⟩,g.zeros,g.outs,
    g.x5,g.x9,g.x11,g.x12,g.x21,g.x22,g.x23,g.x24,g.x25,g.x26,g.x27⟩

/-- Where chain `c` starts: the loop head with `c` in `x8`, or the exit with `x8` restored. -/
def At (l : Fin 4) (tr : Bool) (c : Nat) (s : MachineState) : Prop :=
  if c < (row91 l).size then s.pc = 0x2a20#64 ∧ s.getReg .x8 = key l tr c
  else s.pc = 0x2b58#64 ∧ s.getReg .x8 = anchor l tr

theorem At.next {tr : Bool} (hc : c < (row91 l).size)
    (nxt : c + 1 < (row91 l).size → t.pc = 0x2a20#64 ∧ t.getReg .x8 = key l tr (c+1))
    (fin : c + 1 = (row91 l).size → t.pc = 0x2b58#64 ∧ t.getReg .x8 = anchor l tr) : At l tr (c+1) t := by
  unfold At; split
  · exact nxt ‹_›
  · exact fin (by omega)

theorem At.head {tr : Bool} (h : At l tr c s) (hc : c < (row91 l).size) :
    s.pc = 0x2a20#64 ∧ s.getReg .x8 = key l tr c := by
  unfold At at h; rwa [if_pos hc] at h

theorem At.zero {tr : Bool} (pc : s.pc = 0x2a20#64) (mode : s.getReg .x8 = anchor l tr) : At l tr 0 s := by
  have : 0 < (row91 l).size := by unfold S54F.Row.size; omega
  unfold At; rw [if_pos this,key,mode]
  exact ⟨pc,by simp [W]⟩

theorem At.last {tr : Bool} (h : At l tr (row91 l).size s) : s.pc = 0x2b58#64 ∧ s.getReg .x8 = anchor l tr := by
  unfold At at h; rwa [if_neg (lt_irrefl _)] at h

structure Move8 (l : Fin 4) (dst i j : Nat) (s t : MachineState) : Prop where
  regs : RegsPreserved (.x8 :: clob) s t
  mem : MemEqOutside (frame l dst) s t
  cursor : Cursor l j t
  keep : ∀ a < i, ∀ y, Point l i a s y → Point l j a t y
  le : i ≤ j

theorem Move8.trans (a : Move8 l dst i j s t) (b : Move8 l dst j n t u) : Move8 l dst i n s u :=
  ⟨a.regs.trans b.regs (fun _ z => z) (fun _ z => z),a.mem.trans b.mem,b.cursor,
    fun k hk y h => b.keep k (hk.trans_le a.le) y (a.keep k hk y h),a.le.trans b.le⟩

def fee (l : Fin 4) (i c : Nat) : ExecCost :=
  ((ExecCost.mk (headSteps l c) (headCycles l c) 0 0).add (cost l c i ((row91 l).top c))).add
    ⟨tailSteps l c,tailSteps l c,0,0⟩

def bodyPrice (l : Fin 4) (i : Nat) : Nat → ExecCost
  | 0 => ⟨0,0,0,0⟩
  | c+1 => (bodyPrice l i c).add (fee l (i+offset l c) c)

def price (l : Fin 4) (i c : Nat) : ExecCost :=
  (ExecCost.mk 1 1 0 0).add (bodyPrice l i c)

theorem setX8_regs {y : MachineState} (t : MachineState) (a : Word) (h : RegsPreserved (.x8 :: walkRegs) y t)
    (e : y.getReg .x8 = a) : RegsPreserved walkRegs y (t.setReg .x8 a) := by
  intro r hr
  by_cases e8 : r = .x8
  · subst e8; rw [MachineState.getReg_setReg_eq (by decide),e]
  · rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm e8)]
    exact h r (by simp only [List.mem_cons,not_or] at hr ⊢; exact ⟨e8,hr⟩)

theorem saved_x8 {r : S54F.Row} {z : Node} (h : Saved dst r c u t z) (a : Word) :
    Saved dst r c u (t.setReg .x8 a) z := by
  unfold Saved at h ⊢
  by_cases e : c < r.plain+6
  · rw [if_pos e] at h ⊢; exact ⟨h.mem,h.low,h.bits⟩
  · rw [if_neg e] at h ⊢; exact ⟨h.mem,h.node⟩

theorem piece_run (sp : Space src dst) (hlo : lf < 1024) (hc : c < (row91 l).size)
    (bankAt : Sites image) (code : CodeAt image 0x2a20 (leafCode l)) (pos : At l true c s)
    (hi : i+(row91 l).top c < limit l)
    (g : GenAt l tree lf src dst x c v s) (cur : Cursor l i s) :
    SimRun image s ((row91 l).walkM (address tree lf) v c ((row91 l).top c)
      ((row91 l).start (row91 l).top c) (x c)) (fee l i c).steps fun t w k =>
      At l true (c+1) t ∧ GenAt l tree lf src dst x (c+1) (Function.update v c w) t ∧
      Move8 l dst i (i+(row91 l).top c+1) s t ∧
      (∀ j < htWidth l c, Point l (i+(row91 l).top c+1) (i+j) t (w j)) ∧ k = fee l i c := by
  obtain ⟨pc,mode⟩ := pos.head hc
  obtain ⟨m1,m2⟩ := mode_ok l true c (Or.inl rfl) hc
  obtain ⟨u,run,wu,ru,mu⟩ := head_run sp hlo hc (tr := true) (Or.inl rfl) bankAt code pc mode g rfl
  let a := s.setReg .x4 0x2ab0#64
  have fr : WalkFrame l c a u := ⟨ru,fun j _ => mu j⟩
  have ga := linkedGen 0x2ab0#64 g
  have gu := retain sp hc.le ga (ru.mono (by decide)) (fun j _ => mu j)
    (ga.bufs.keep (tabBounds l) fr) fr.padding
  have mv := linkedMove (dst := dst) 0x2ab0#64 cur
  have m := move_same sp mv.cursor (by omega) ru (fun j _ => mu j)
  have nz : (row91 l).top c ≠ 0 := by
    have := (row91 l).shape.2.2.1
    unfold S54F.Row.top S54F.Row.width; split <;> omega
  have u8 : u.getReg .x8 = key l true c := (ru .x8 (by decide)).trans mode
  have u4 : u.getReg .x4 = 0x2ab0#64 := (ru .x4 (by decide)).trans (MachineState.getReg_setReg_eq (by decide))
  have eq : resumePC (wbase l c) (some true) ((row91 l).top c) = walkPC l c true := by
    generalize (row91 l).top c = n at *
    cases n
    · contradiction
    · exact resume_walk _
  have walk := walk_run sp hlo hc bankAt (by simpa using m1) (by simpa using m2) (st := 0) (Nat.zero_add _) hi gu
    m.cursor u8 u4 (by rw [eq]; exact wu)
  rw [S54F.Row.start,Nat.sub_self]
  refine (SimRun.steps_then run walk).then_steps_var (M := tailSteps l c) ?_
  rintro y w k ⟨_,⟨py,node,gy,my,pts,rfl⟩,_,rfl⟩ _
  have py' : y.pc = 0x2ab0#64 := by rw [py]; decide
  have y8 : y.getReg .x8 = key l true c := (my.regs .x8 (by decide)).trans u8
  obtain ⟨t,st,rt,out,nxt,fin⟩ := tail_run sp hc (Or.inl rfl) code py' y8 gy.x9 gy.x22 node
  have rt' : RegsPreserved walkRegs y (t.setReg .x8 (key l true c)) := setX8_regs t _ rt y8
  have gt := GenAtBase.advance (tabBounds l) sp hc gy
    ⟨RegsPreserved.refl _ _,fun _ _ => rfl⟩ rt' (saved_x8 out _)
  have mt := move_same sp my.cursor hi rt' (Saved.frame sp (saved_x8 out (key l true c)) hc).1
  have all := ((mv.trans (weaken m)).trans (weaken my)).trans (weaken mt)
  refine ⟨_,_,_,le_rfl,st,At.next hc nxt fin,x8Gen _ gt,⟨?_,all.mem,?_,?_,all.le⟩,?_,?_⟩
  · intro r hr
    have e8 : r ≠ .x8 := fun e => hr (e ▸ List.mem_cons_self ..)
    have := all.regs r (fun h => hr (List.mem_cons_of_mem _ h))
    rwa [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm e8)] at this
  · simpa [Cursor,MachineState.getReg,MachineState.getMem,MachineState.setReg] using all.cursor
  · intro a' ha y' p
    simpa [Point,acc,lowAt,NodeAt,MachineState.getReg,MachineState.getMem,MachineState.setReg] using all.keep a' ha y' p
  · intro j hj
    rw [← width] at hj
    simpa [Point,acc,lowAt,NodeAt,MachineState.getReg,MachineState.getMem,MachineState.setReg] using
      mt.keep _ (by omega) _ (by simpa using pts j (by omega))
  · simp only [fee,ExecCost.add]

theorem prefix_run (sp : Space src dst) (hlo : lf < 1024)
    (sites : Sites image) (code : CodeAt image 0x2a20 (leafCode l)) (pos : At l true 0 s)
    (g : GenAt l tree lf src dst x 0 (fun _ _ => 0) s)
    (cur : Cursor l i s) (hc : c ≤ (row91 l).size) (hi : i+offset l c ≤ limit l) :
    SimRun image s ((row91 l).runM (address tree lf) (row91 l).top x c) (bodyPrice l i c).steps
      fun t v k => At l true c t ∧ GenAt l tree lf src dst x c v t ∧
        Move8 l dst i (i+offset l c) s t ∧
        (∀ a < c, ∀ j < htWidth l a, Point l (i+offset l c) (i+offset l a+j) t (v a j)) ∧
        k = bodyPrice l i c := by
  induction c with
  | zero =>
    rw [S54F.Row.runM]
    refine (SimRun.of_steps_val (fun _ _ : Nat => (0 : Node)) (Steps.refl s)).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    exact ⟨pos,g,⟨RegsPreserved.refl _ _,MemEqOutside.refl _ _,cur,
      fun _ _ _ z => z,le_rfl⟩,fun _ h => False.elim (by omega),rfl⟩
  | succ c ih =>
    rw [S54F.Row.runM,bodyPrice,offset,← Nat.add_assoc,← Nat.add_assoc]
    rw [offset] at hi
    refine ((ih (by omega) (by omega)).bind (fun t v _ h _ =>
      simMapBind (piece_run sp hlo hc sites code h.1 (by omega) h.2.1 h.2.2.1.cursor)
        (fun w => Function.update v c w))).conseq le_rfl ?_
    rintro u _ k ⟨t,v,k1,k2,⟨_,_,m,prev,rfl⟩,_,⟨w,⟨p,g',m',pts,rfl⟩,rfl⟩,_,rfl⟩ _
    refine ⟨p,g',m.trans m',?_,rfl⟩
    intro a ha j hj
    by_cases h : a = c
    · subst a
      rw [Function.update_self]
      exact pts j hj
    rw [Function.update_of_ne h]
    have earlier := offset_mono l (show a+1 ≤ c by omega)
    rw [offset] at earlier
    rw [← width] at hj
    exact m'.keep _ (by omega) _ (prev a (by omega) j (by rwa [width] at hj))

theorem leaf_run {co : List Nat} (sp : Space src dst) (hlo : lf < htN l)
    (sites : Sites image) (origin : base = core l) (mode : s.getReg .x8 = saved l)
    (link : CodeAt image base (leafCode l)) (pc : s.pc = base)
    (g : GenAt l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) s)
    (cur : Cursor l (first l lf) s) :
    SimRun image s (htLeafM l tree lf co true) (bodyPrice l (first l lf) (row91 l).size).steps
      fun t y k => t.pc = next base (leafCode l) ∧ y.1.length = 3 ∧
        (∀ i < 3, NodeAt t (W (dst+24*i)) (y.1.getD i 0)) ∧
        Buffers l tree 0 (fun _ _ => 0) t ∧ Move l dst (first l lf) (afterLeaf l lf) s t ∧
        Recorded l lf y.2 t ∧ k = bodyPrice l (first l lf) (row91 l).size := by
  have bound : lf < 1024 := hlo.trans_le (by fin_cases l <;> decide)
  have size : (row91 l).size = htL l := (row91 l).shape.2.1
  have hi : first l lf + offset l (row91 l).size ≤ limit l := by
    rw [count,first,limit]
    split
    next h =>
      have : l = 3 := Fin.ext (of_decide_eq_true h)
      subst l
      change lf < 412 at hlo
      change lf*946+946 ≤ 389752
      omega
    · simp
  subst origin
  rw [generate_eq]
  refine (simMapBind (prefix_run sp bound sites link (At.zero pc mode) g cur le_rfl hi) _).conseq le_rfl ?_
  rintro t y k ⟨v,⟨pt,g',m,p,e⟩,rfl⟩ _
  obtain ⟨pt,t8⟩ := pt.last
  rw [count] at m p
  refine ⟨pt,rfl,?_,g'.restart,⟨?_,m.mem,m.cursor,m.keep,m.le⟩,⟨?_,?_,?_⟩,e⟩
  · intro j hj
    have nd := g'.outs j (by unfold S54F.Row.size; omega)
    interval_cases j <;> exact nd
  · intro r hr
    by_cases e8 : r = .x8
    · subst e8; rw [t8,mode]; rfl
    · exact m.regs r (by simp only [List.mem_cons,not_or] at hr ⊢; exact ⟨e8,hr⟩)
  · simp [Scheme.saved]
  · intro c hc
    change ((Scheme.saved l v).getD c []).length = _
    rw [saved_chain v hc]; simp
  · intro c hc j hj
    change Point _ _ _ _ (((Scheme.saved l v).getD c []).getD j 0)
    rw [saved_chain v hc]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hj,if_true,
      Option.map_some,Option.getD_some]
    exact p c (by omega) j hj


/-! Ordinary walks use the same loop and roots as the recorded walks. -/

variable {tab : Nat}

def plainFee (l : Fin 4) (c : Nat) : ExecCost :=
  ((ExecCost.mk (headSteps l c) (headCycles l c) 0 0).add (ordCost l c ((row91 l).top c))).add
    ⟨tailSteps l c,tailSteps l c,0,0⟩

def plainPrice (l : Fin 4) : Nat → ExecCost
  | 0 => ⟨0,0,0,0⟩
  | c+1 => (plainPrice l c).add (plainFee l c)

/-- A recorded leaf's price without its trace steps. -/
def baseFee (l : Fin 4) (c : Nat) : ExecCost :=
  let n := (row91 l).top c
  let p := plainAt l c
  ((ExecCost.mk (headSteps l c) (headCycles l c) 0 0).add
    ⟨stepsPer p*n+exitJump l c,cyclesPer p*n+exitJump l c,n,n⟩).add ⟨tailSteps l c,tailSteps l c,0,0⟩

def basePrice (l : Fin 4) : Nat → ExecCost
  | 0 => ⟨0,0,0,0⟩
  | c+1 => (basePrice l c).add (baseFee l c)

theorem body_eq (l : Fin 4) (i c : Nat) : bodyPrice l i c =
    (basePrice l c).add ⟨putCost l (i+offset l c) - putCost l i,putCost l (i+offset l c) - putCost l i,0,0⟩ := by
  induction c with
  | zero => simp [bodyPrice,basePrice,offset,ExecCost.add]
  | succ c ih =>
    have h := put_mono l (show i ≤ i+offset l c by omega)
    have k := put_mono l (show i+offset l c ≤ i+offset l c+(row91 l).top c+1 by omega)
    simp only [bodyPrice,basePrice,ih,fee,baseFee,cost,ExecCost.add,offset,← Nat.add_assoc,ExecCost.mk.injEq]
    generalize putCost l i = B at *
    generalize putCost l (i + offset l c) = A at *
    generalize putCost l (i + offset l c + (row91 l).top c + 1) = D at *
    generalize stepsPer (plainAt l c) * (row91 l).top c = S
    generalize cyclesPer (plainAt l c) * (row91 l).top c = Y
    refine ⟨by omega,by omega,trivial,trivial⟩

theorem ordinary_piece (valid : Site tab l) (space : Space src dst)
    (hlo : lf < 1024) (hc : c < (row91 l).size)
    (bankAt : Sites image) (code : CodeAt image 0x2a20 (leafCode l))
    (low : l.val < 3) (pos : At l false c s)
    (h : GenAtBase tab l tree lf src dst x c v s) :
    SimRun image s ((row91 l).walkM (address tree lf) v c ((row91 l).top c)
      ((row91 l).start (row91 l).top c) (x c)) (plainFee l c).steps fun t w k =>
      At l false (c+1) t ∧ GenAtBase tab l tree lf src dst x (c+1) (Function.update v c w) t ∧
      RegsPreserved (.x8 :: clob) s t ∧ MemEqOutside (genRange dst) s t ∧ k = plainFee l c := by
  obtain ⟨pc,mode⟩ := pos.head hc
  obtain ⟨m1,_⟩ := mode_ok l false c (Or.inr low) hc
  obtain ⟨u,run,wu,ru,mu⟩ := head_run space hlo hc (tr := false) (Or.inr low) bankAt code pc mode h rfl
  let a := s.setReg .x4 0x2ab0#64
  have fr : WalkFrame l c a u := ⟨ru,fun j _ => mu j⟩
  have ga := linkedGen 0x2ab0#64 h
  have nz : (row91 l).top c ≠ 0 := by
    have := (row91 l).shape.2.2.1
    unfold S54F.Row.top S54F.Row.width; split <;> omega
  have u8 : u.getReg .x8 = key l false c := (ru .x8 (by decide)).trans mode
  have u4 : u.getReg .x4 = 0x2ab0#64 := (ru .x4 (by decide)).trans (MachineState.getReg_setReg_eq (by decide))
  have eq : resumePC (wbase l c) (some true) ((row91 l).top c) = walkPC l c false := by
    generalize (row91 l).top c = n at *
    cases n
    · contradiction
    · exact resume_walk _
  have walk := ord_walk valid bankAt (by simpa using m1) hlo hc ((row91 l).top c) 0 (Nat.zero_add _) u8 u4
    (ga.bufs.keep valid fr) (by rw [eq]; exact wu)
  rw [S54F.Row.start,Nat.sub_self]
  refine (SimRun.steps_then run walk).then_steps_var (M := tailSteps l c) ?_
  rintro y w _ ⟨_,⟨py,node,fy,rfl⟩,_,rfl⟩ _
  have f := fr.trans fy
  have py' : y.pc = 0x2ab0#64 := by rw [py]; decide
  have y8 : y.getReg .x8 = key l false c := (fy.1 .x8 (by decide)).trans u8
  obtain ⟨t,st,rt,out,nxt,fin⟩ := tail_run space hc (Or.inr low) code py' y8
    ((f.1 .x9 (by decide)).trans ga.x9) ((f.1 .x22 (by decide)).trans ga.x22) node
  have rt' : RegsPreserved walkRegs y (t.setReg .x8 (key l false c)) := setX8_regs t _ rt y8
  refine ⟨_,_,_,le_rfl,st,At.next hc nxt fin,x8Gen _ (ga.advance valid space hc f rt' (saved_x8 out _)),?_,?_,?_⟩
  · intro r hr
    have e8 : r ≠ .x8 := fun e => hr (e ▸ List.mem_cons_self ..)
    have hr' : r ∉ clob := fun h => hr (List.mem_cons_of_mem _ h)
    have := ((linkedMode s 0x2ab0#64).trans (f.1.trans (c := walkRegs) rt' (fun _ z => z) (fun _ z => z))
      (c := clob) (by decide) (by decide)) r hr'
    rwa [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm e8)] at this
  · exact (f.mem.mono (fun _ ha r hr => ha r (List.mem_cons_of_mem _ hr))).trans
      (Saved.frame space out hc).1
  · simp only [plainFee,ExecCost.add]

theorem ordinary_prefix (valid : Site tab l) (space : Space src dst) (hlo : lf < 1024)
    (sites : Sites image) (code : CodeAt image 0x2a20 (leafCode l)) (low : l.val < 3)
    (pos : At l false 0 s) (h : GenAtBase tab l tree lf src dst x 0 (fun _ _ => 0) s)
    (c : Nat) (hc : c ≤ (row91 l).size) :
    SimRun image s ((row91 l).runM (address tree lf) (row91 l).top x c) (plainPrice l c).steps
      fun t v k => At l false c t ∧ GenAtBase tab l tree lf src dst x c v t ∧
        RegsPreserved (.x8 :: clob) s t ∧ MemEqOutside (genRange dst) s t ∧ k = plainPrice l c := by
  induction c with
  | zero =>
    rw [S54F.Row.runM,show plainPrice l 0 = ⟨0,0,0,0⟩ from rfl]
    refine (SimRun.of_steps_val (fun _ _ : Nat => (0 : Node)) (Steps.refl s)).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    exact ⟨pos,h,RegsPreserved.refl _ _,MemEqOutside.refl _ _,rfl⟩
  | succ c ih =>
    rw [S54F.Row.runM,plainPrice]
    refine ((ih (by omega)).bind (fun t v _ ht _ =>
      simMapBind (ordinary_piece valid space hlo hc sites code low ht.1 ht.2.1) (fun w => Function.update v c w))).conseq le_rfl ?_
    rintro u _ k ⟨t,v,k1,k2,⟨_,_,r1,m1,rfl⟩,_,⟨w,⟨p,h',r2,m2,rfl⟩,rfl⟩,_,rfl⟩ _
    exact ⟨p,h',r1.trans r2 (fun _ z => z) (fun _ z => z),m1.trans m2,rfl⟩

/-- Entire generation body, from the first start load through the last
root store. Only the two scratch regions and the 72-byte output may change. -/
theorem ordinary_leaf (valid : Site tab l) {co : List Nat} (space : Space src dst) (hlo : lf < 1024)
    (sites : Sites image) (origin : base = core l) (low : l.val < 3) (mode : s.getReg .x8 = ordinary l)
    (link : CodeAt image base (leafCode l)) (pc : s.pc = base)
    (h : GenAtBase tab l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) s) :
    SimRun image s (htLeafM l tree lf co false) (plainPrice l (row91 l).size).steps fun t y k =>
      t.pc = next base (leafCode l) ∧ y.1.length = 3 ∧ y.2 = [] ∧
      (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
      BuffersBase tab l tree 0 (fun _ _ => 0) t ∧ RegsPreserved clob s t ∧
      MemEqOutside (genRange dst) s t ∧ k = plainPrice l (row91 l).size := by
  subst origin
  have m0 : s.getReg .x8 = anchor l false := mode
  rw [generate_eq]
  refine (simMapBind (ordinary_prefix valid space hlo sites link low (At.zero pc m0) h _ le_rfl) _).conseq le_rfl ?_
  rintro t y k ⟨v,⟨p,g,rg,m,e⟩,rfl⟩ _
  obtain ⟨pt,t8⟩ := p.last
  refine ⟨pt,rfl,rfl,?_,g.restart,?_,m,e⟩
  · intro i hi
    have endAt := g.outs i (by unfold S54F.Row.size; omega)
    interval_cases i <;> exact endAt
  · intro r hr
    by_cases e8 : r = .x8
    · subst e8; rw [t8,m0]
    · exact rg r (by simp only [List.mem_cons,not_or] at hr ⊢; exact ⟨e8,hr⟩)


end Trace.Compact
end Survive.Fold91
end ShrincsGolfCandidate.S2769.Machine
