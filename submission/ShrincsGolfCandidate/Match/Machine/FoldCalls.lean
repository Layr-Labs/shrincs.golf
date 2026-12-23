-- Modified 2026-12-18 by Kasimir for the paired HT0 signer.
-- Modified 2026-12-16 by PiHiker. Use the same list of chain calls with or without recording.
import ShrincsGolfCandidate.Match.Machine.FoldStart
set_option debug.skipKernelTC true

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

theorem return_step (link : CodeAt image base ret) (h : s.pc = base) :
    Steps image s 1 1 (s.setPC (s.getReg .x4 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x4 0#12)) :=
    (CodeAt.fetch_at link 0 0x00020067#32 rfl s (by simpa using h)).trans rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x4 0#12)) =
      some (s.setPC (s.getReg .x4 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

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

def extras (l : Fin 4) : Nat → Nat
  | 0 => 0
  | c+1 => extras l c + (which l c).extra

def bodyPrice (l : Fin 4) (i c : Nat) : ExecCost :=
  let d := putCost l (i+offset l c) - putCost l i
  (total l c).add ⟨d+extras l c,d+extras l c,0,0⟩

def price (l : Fin 4) (i c : Nat) : ExecCost :=
  (ExecCost.mk 1 1 0 0).add (bodyPrice l i c)

def fee (l : Fin 4) (i c : Nat) : ExecCost :=
  let m := (endCode (row91 l) c).length
  ((ExecCost.mk (7+(which l c).extra) (7+(which l c).extra) 0 0).add (cost l c i ((row91 l).top c))).add ⟨1+m,1+m,0,0⟩

theorem price_succ (l : Fin 4) (i c : Nat) :
    bodyPrice l i (c+1) = (bodyPrice l i c).add (fee l (i+offset l c) c) := by
  have h := put_mono l (show i ≤ i+offset l c by omega)
  have k := put_mono l (show i+offset l c ≤ i+offset l c+(row91 l).top c+1 by omega)
  simp only [bodyPrice,extras,fee,total,charge,cost,ExecCost.add,offset,← Nat.add_assoc,ExecCost.mk.injEq]
  omega


theorem piece_run (sp : Space src dst) (hlo : lf < 1024) (hc : c < (row91 l).size)
    (bankAt : Sites image) (atBase : base = next (core l) (prefixCode l c))
    (mode : s.getReg .x8 = saved l)
    (link : CodeAt image base (chainCode l c)) (pc : s.pc = base)
    (hi : i+(row91 l).top c < limit l)
    (g : GenAt l tree lf src dst x c v s) (cur : Cursor l i s) :
    SimRun image s ((row91 l).walkM (address tree lf) v c ((row91 l).top c)
      ((row91 l).start (row91 l).top c) (x c)) (fee l i c).steps fun t w k =>
      t.pc = next base (chainCode l c) ∧ GenAt l tree lf src dst x (c+1) (Function.update v c w) t ∧
      Move l dst i (i+(row91 l).top c+1) s t ∧
      (∀ j < PairedVerify.NewRow.width l c, Point l (i+(row91 l).top c+1) (i+j) t (w j)) ∧ k = fee l i c := by
  obtain ⟨start,tail⟩ := split_code link
  obtain ⟨call,finish⟩ := split_code tail

  obtain ⟨body,back⟩ := split_code (bankAt.traceBody l c)
  have pos : next base (operands l c) = site l c := by rw [atBase,site_eq]
  obtain ⟨u,run,wu,ru,mu⟩ := drive sp hlo hc (tr := true) (Or.inl rfl) bankAt pos
    start call pc mode g (show target l c = _ from rfl)
  let a := s.setReg .x4 (site l c+4)
  have fr : WalkFrame l c a u := ⟨ru,fun j _ => mu j⟩
  have ga := linkedGen (site l c+4) g
  have gu := retain sp hc.le ga (ru.mono (by decide)) (fun j _ => mu j)
    (ga.bufs.keep (tabBounds l) fr) fr.padding
  have mv := linkedMove (dst := dst) (site l c+4) cur
  have m := move_same sp mv.cursor (by omega) ru (fun j _ => mu j)
  have nz : (row91 l).top c ≠ 0 := by
    have := (row91 l).shape.2.2.1
    unfold S54F.Row.top S54F.Row.width; split <;> omega
  have eq (b : Word) : entry b l ((row91 l).top c) = b := by
    generalize (row91 l).top c = n at *
    cases n
    · contradiction
    · exact entry_pos

  have walk := walk_run sp hlo hc body (st := 0) (Nat.zero_add _) hi gu m.cursor (by rw [eq]; exact wu)
  rw [S54F.Row.start,Nat.sub_self]
  refine (SimRun.steps_then run walk).then_steps_var (M := 1+(endCode (row91 l) c).length) ?_
  rintro y w k ⟨_,⟨py,node,gy,my,pts,rfl⟩,_,rfl⟩ _
  let pc' := next (next base (operands l c)) [callWord l c]
  have rb : Steps image y 1 1 (y.setPC pc') := by
    have retpc : y.getReg .x4 &&& ~~~1#64 = pc' := by
      rw [my.regs .x4 (by decide),ru .x4 (by decide)]
      unfold pc'
      rw [pos]
      exact (checked l c hc).2.2
    exact retpc ▸ return_step back py
  have nd : NodeRegs (y.setPC pc') .x28 .x29 .x30 (w ((row91 l).top c)) := by
    simpa [NodeRegs] using node
  obtain ⟨t,st,pt,rt,out⟩ := end_run sp hc finish (show (y.setPC pc').pc = pc' from rfl)
    gy.x9 gy.x22 nd
  have mr : Trace.Move l dst (i+(row91 l).top c+1) (i+(row91 l).top c+1) y (y.setPC pc') :=
    move_same sp my.cursor hi (by intro r _; rfl) (fun _ _ => rfl)
  have mt := move_same sp mr.cursor hi rt (Saved.frame sp out hc).1
  refine ⟨_,_,_,le_rfl,rb.trans st,?_,
    GenAtBase.advance (tabBounds l) sp hc (leave_gen pc' gy) ⟨RegsPreserved.refl _ _,fun _ _ => rfl⟩ rt out,
    ((mv.trans (weaken m)).trans (weaken my)).trans (weaken (mr.trans mt)),?_,rfl⟩
  · rw [chainCode,next_append,next_append]; exact pt
  · intro j hj
    rw [← width] at hj
    exact (mr.trans mt).keep _ (by omega) _ (by simpa using pts j (by omega))

theorem prefix_run (sp : Space src dst) (hlo : lf < 1024)
    (sites : Sites image) (origin : base = core l) (mode : s.getReg .x8 = saved l) (pc : s.pc = base) (g : GenAt l tree lf src dst x 0 (fun _ _ => 0) s)
    (cur : Cursor l i s) (hc : c ≤ (row91 l).size) (hi : i+offset l c ≤ limit l)
    (link : CodeAt image base (prefixCode l c)) :
    SimRun image s ((row91 l).runM (address tree lf) (row91 l).top x c) (bodyPrice l i c).steps
      fun t v k => t.pc = next base (prefixCode l c) ∧ GenAt l tree lf src dst x c v t ∧
        Move l dst i (i+offset l c) s t ∧
        (∀ a < c, ∀ j < PairedVerify.NewRow.width l a, Point l (i+offset l c) (i+offset l a+j) t (v a j)) ∧
        k = bodyPrice l i c := by
  induction c with
  | zero =>
    rw [S54F.Row.runM]
    have zero : bodyPrice l i 0 = ⟨0,0,0,0⟩ := by simp [bodyPrice,extras,total,offset,ExecCost.add]
    rw [zero]
    refine (SimRun.of_steps_val (fun _ _ : Nat => (0 : Node)) (Steps.refl s)).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simpa [next,prefixCode],g,⟨RegsPreserved.refl _ _,MemEqOutside.refl _ _,cur,
      fun _ _ _ z => z,le_rfl⟩,fun _ h => False.elim (by omega),rfl⟩
  | succ c ih =>
    rw [prefixCode] at link
    obtain ⟨pre,last⟩ := split_code link
    rw [S54F.Row.runM,prefixCode,next_append,price_succ,offset,← Nat.add_assoc,← Nat.add_assoc]
    rw [offset] at hi
    refine ((ih (by omega) (by omega) pre).bind (fun t v _ h _ =>
      simMapBind (piece_run sp hlo hc sites (by rw [origin]) ((h.2.2.1.regs .x8 (by decide)).trans mode) last h.1 (by omega) h.2.1 h.2.2.1.cursor)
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
    SimRun image s (PairedVerify.NewRow.htLeafM l tree lf co true) (bodyPrice l (first l lf) (row91 l).size).steps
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
  rw [generate_eq]
  refine (simMapBind (prefix_run sp bound sites origin mode pc g cur le_rfl hi link) _).conseq le_rfl ?_
  rintro t y k ⟨v,⟨pt,g',m,p,e⟩,rfl⟩ _
  rw [count] at m p
  refine ⟨pt,rfl,?_,g'.restart,m,⟨?_,?_,?_⟩,e⟩
  · intro j hj
    have nd := g'.outs j (by unfold S54F.Row.size; omega)
    interval_cases j <;> exact nd
  · simp [PairedVerify.NewRow.saved]
  · intro c hc
    change ((PairedVerify.NewRow.saved l v).getD c []).length = _
    rw [saved_chain v hc]; simp
  · intro c hc j hj
    change Point _ _ _ _ (((PairedVerify.NewRow.saved l v).getD c []).getD j 0)
    rw [saved_chain v hc]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hj,if_true,
      Option.map_some,Option.getD_some]
    exact p c (by omega) j hj


/-! Ordinary walks use the same chain calls and roots as the recorded walks. -/

variable {tab : Nat}

def plainFee (l : Fin 4) (c : Nat) := (charge l c).add ⟨(which l c).extra,(which l c).extra,0,0⟩
def plainPrice (l : Fin 4) (c : Nat) := (total l c).add ⟨extras l c,extras l c,0,0⟩

theorem plainPrice_succ (l : Fin 4) (c : Nat) :
    plainPrice l (c+1) = (plainPrice l c).add (plainFee l c) := by
  simp only [plainPrice,extras,plainFee,total,ExecCost.add,ExecCost.mk.injEq]; omega

theorem ordinary_piece (valid : Site tab l) (space : Space src dst)
    (hlo : lf < 1024) (hc : c < (row91 l).size)
    (bankAt : Sites image) (atBase : base = next (core l) (prefixCode l c))
    (low : l.val < 3) (mode : s.getReg .x8 = ordinary l)
    (link : CodeAt image base (chainCode l c)) (pc : s.pc = base)
    (h : GenAtBase tab l tree lf src dst x c v s) :
    SimRun image s ((row91 l).walkM (address tree lf) v c ((row91 l).top c)
      ((row91 l).start (row91 l).top c) (x c)) (plainFee l c).steps fun t w k =>
      t.pc = next base (chainCode l c) ∧ GenAtBase tab l tree lf src dst x (c+1) (Function.update v c w) t ∧
      RegsPreserved clob s t ∧ MemEqOutside (genRange dst) s t ∧ k = plainFee l c := by
  obtain ⟨start,tail⟩ := split_code link
  obtain ⟨call,finish⟩ := split_code tail
  obtain ⟨body,back⟩ := split_code (bankAt.ordinaryBody (plainAt l c))
  have pos : next base (operands l c) = site l c := by rw [atBase,site_eq]
  obtain ⟨u,run,wu,ru,mu⟩ := drive space hlo hc (tr := false) (Or.inr low) bankAt pos
    start call pc mode h (show plainTarget l c = _ from rfl)
  let a := s.setReg .x4 (site l c+4)
  have fr : WalkFrame l c a u := ⟨ru,fun j _ => mu j⟩
  have ga := linkedGen (site l c+4) h
  have walk := run_chain_base l c valid body (tree := tree) hlo hc ((row91 l).top c) 0 (Nat.zero_add _)
    (ga.bufs.keep valid fr) wu
  rw [S54F.Row.start,Nat.sub_self]
  have steps : (plainFee l c).steps = (7+(which l c).extra)+stepsPer (plainAt l c)*(row91 l).top c+
      (1+(endCode (row91 l) c).length) := by simp only [plainFee,charge,ExecCost.add]; omega
  rw [steps]
  refine (SimRun.steps_then run walk).then_steps_var (M := 1+(endCode (row91 l) c).length) ?_
  rintro y w _ ⟨_,⟨py,node,fy,rfl⟩,_,rfl⟩ _
  have f := fr.trans fy
  let pc' := next (next base (operands l c)) [callWord l c]
  have rb : Steps image y 1 1 (y.setPC pc') := by
    have retpc : y.getReg .x4 &&& ~~~1#64 = pc' := by
      rw [f.1 .x4 (by decide)]
      unfold pc'
      rw [pos]
      exact (checked l c hc).2.2
    have py' : y.pc = next (plainTarget l c) (loopCode (plainAt l c)) := by
      rw [py]; unfold plainTarget; cases plainAt l c <;> rfl
    exact retpc ▸ return_step back py'
  have nd : NodeRegs (y.setPC pc') .x28 .x29 .x30 (w ((row91 l).top c)) := by
    simpa [NodeRegs] using node
  obtain ⟨t,st,pt,rg,out⟩ := end_run space hc finish (show (y.setPC pc').pc = pc' from rfl)
    ((f.1 .x9 (by decide)).trans ga.x9) ((f.1 .x22 (by decide)).trans ga.x22) nd
  have f' : WalkFrame l c a (y.setPC pc') := ⟨f.1,fun i h => f.2 i h⟩
  refine ⟨_,_,_,le_rfl,rb.trans st,?_,ga.advance valid space hc f' rg out,?_,?_,?_⟩
  · rw [chainCode,next_append,next_append]; exact pt
  · exact (linkedMode s (site l c + 4)).trans
      (f'.1.trans (c := walkRegs) rg (fun _ z => z) (fun _ z => z)) (by decide) (by decide)
  · exact (f'.mem.mono (fun _ ha r hr => ha r (List.mem_cons_of_mem _ hr))).trans
      (Saved.frame space out hc).1
  · simp only [plainFee,charge,ExecCost.add,ExecCost.mk.injEq]; omega

theorem ordinary_prefix (valid : Site tab l) (space : Space src dst) (hlo : lf < 1024)
    (sites : Sites image) (origin : base = core l) (low : l.val < 3) (mode : s.getReg .x8 = ordinary l)
    (pc : s.pc = base) (h : GenAtBase tab l tree lf src dst x 0 (fun _ _ => 0) s)
    (c : Nat) (hc : c ≤ (row91 l).size) (link : CodeAt image base (prefixCode l c)) :
    SimRun image s ((row91 l).runM (address tree lf) (row91 l).top x c) (plainPrice l c).steps
      fun t v k => t.pc = next base (prefixCode l c) ∧ GenAtBase tab l tree lf src dst x c v t ∧
        RegsPreserved clob s t ∧ MemEqOutside (genRange dst) s t ∧ k = plainPrice l c := by
  induction c with
  | zero =>
    rw [S54F.Row.runM,show plainPrice l 0 = ⟨0,0,0,0⟩ from rfl]
    refine (SimRun.of_steps_val (fun _ _ : Nat => (0 : Node)) (Steps.refl s)).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simpa [next,prefixCode],h,RegsPreserved.refl _ _,MemEqOutside.refl _ _,rfl⟩
  | succ c ih =>
    rw [prefixCode] at link
    obtain ⟨pre,last⟩ := split_code link
    rw [S54F.Row.runM,prefixCode,next_append,plainPrice_succ]
    refine ((ih (by omega) pre).bind (fun t v _ ht _ =>
      simMapBind (ordinary_piece valid space hlo hc sites (by rw [origin]) low ((ht.2.2.1 .x8 (by decide)).trans mode) last ht.1 ht.2.1) (fun w => Function.update v c w))).conseq le_rfl ?_
    rintro u _ k ⟨t,v,k1,k2,⟨_,_,r1,m1,rfl⟩,_,⟨w,⟨p,h',r2,m2,rfl⟩,rfl⟩,_,rfl⟩ _
    exact ⟨p,h',r1.trans r2 (fun _ z => z) (fun _ z => z),m1.trans m2,rfl⟩

/-- Entire generation body, from the first start load through the last
root store. Only the two scratch regions and the 72-byte output may change. -/
theorem ordinary_leaf (valid : Site tab l) {co : List Nat} (space : Space src dst) (hlo : lf < 1024)
    (sites : Sites image) (origin : base = core l) (low : l.val < 3) (mode : s.getReg .x8 = ordinary l)
    (link : CodeAt image base (leafCode l)) (pc : s.pc = base)
    (h : GenAtBase tab l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) s) :
    SimRun image s (PairedVerify.NewRow.htLeafM l tree lf co false) (plainPrice l (row91 l).size).steps fun t y k =>
      t.pc = next base (leafCode l) ∧ y.1.length = 3 ∧ y.2 = [] ∧
      (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
      BuffersBase tab l tree 0 (fun _ _ => 0) t ∧ RegsPreserved clob s t ∧
      MemEqOutside (genRange dst) s t ∧ k = plainPrice l (row91 l).size := by
  rw [generate_eq]
  refine (simMapBind (ordinary_prefix valid space hlo sites origin low mode pc h _ le_rfl link) _).conseq le_rfl ?_
  rintro t y k ⟨v,⟨p,g,r,m,e⟩,rfl⟩ _
  refine ⟨p,rfl,rfl,?_,g.restart,r,m,e⟩
  intro i hi
  have endAt := g.outs i (by unfold S54F.Row.size; omega)
  interval_cases i <;> exact endAt


end Trace.Compact
end Survive.Fold91
end ShrincsGolfCandidate.S2769.Machine
