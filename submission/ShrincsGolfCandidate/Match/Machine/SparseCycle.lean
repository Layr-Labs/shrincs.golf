-- Modified 2026-12-22 (Yukon, MG: one `sgS` for the walk's packet+hash and F2's; ours): `msU_run_fixed` takes `sgS`.
-- Modified 2026-12-21 (Yukon, S5: unified Row/Winner/FreshRows/Store/Carry loop at 0x47ac..0x4ac4; signer 21648 -> 20876 bytes; ours)
import ShrincsGolfCandidate.Match.Machine.SignTopAtt


namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.FreshRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (seqM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open Ntt.Pass (w)
open Starts (Parts Matrix)
open Fold91
open TreeT (leafSrc leafDst)
open Winner (layer savedCost)

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def beginCode : List (BitVec 32) := [0x00098a13#32, 0x00000993#32]
def chooseBr : List (BitVec 32) := [0x01498463#32]
def chooseSub : List (BitVec 32) := [0xfe840413#32]
def call : List (BitVec 32) := [0x000400e7#32]
def nextHead : List (BitVec 32) :=
  [0x00198993#32, 0x0001a2b7#32, 0x0402b283#32, 0x20000313#32, 0x00100393#32, 0x00729463#32]
def nextOdd : List (BitVec 32) := [0x3e000313#32]
def nextTail : List (BitVec 32) := [0xfc699ae3#32]
def nextRow : List (BitVec 32) := nextHead ++ (nextOdd ++ nextTail)
def rowCode : List (BitVec 32) :=
  [0x1f8000ef#32] ++ (chooseBr ++ (chooseSub ++ (call ++ nextRow)))
def freshCode : List (BitVec 32) := beginCode ++ rowCode

theorem freshCode_length : freshCode.length = 14 := rfl

shrincs_block firstBlock := symRun {} beginCode 0x4874#64 2
shrincs_block branchBlock := symRun {} chooseBr 0x4880#64 1
shrincs_block subBlock := symRun {} chooseSub 0x4884#64 1
shrincs_block nextHeadBlk := symRun {} nextHead 0x488c#64 6
shrincs_block nextOddBlk := symRun {} nextOdd 0x48a4#64 1
shrincs_block nextTailBlk := symRun {} nextTail 0x48a8#64 1

def target (l : Fin 3) (lf i : Nat) : Word :=
  if lf = i then Link.savedEntry (layer l) else Link.foldEntry (layer l)

variable {im : Image} {s t : MachineState} {l : Fin 3}
    {tree lf i n : Nat} {co : List Nat}

theorem rows_bound (l : Fin 3) : htN l ≤ 1024 := by fin_cases l <;> decide

theorem choose_run (hc : CodeAt im 0x4874 freshCode) (hp : s.pc = 0x4880)
    (hi : i < htN l) (hl : lf < htN l) (r : s.getReg .x19 = w i)
    (a : s.getReg .x20 = w lf) (e : s.getReg .x8 = Link.savedEntry (layer l)) :
    ∃ t k, k ≤ 2 ∧ Steps im s k k t ∧ t.pc = 0x4888 ∧ t.getReg .x8 = target l lf i ∧
      RegsPreserved [.x8] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have hbr : CodeAt im 0x4880 chooseBr := CodeAt.sub hc 3 1 (by decide)
  have hsub : CodeAt im 0x4884 chooseSub := CodeAt.sub hc 4 1 (by decide)
  have st1 := symRun_sound branchBlock hbr s hp trivial
  set u := branchBlock.res.toState s with hu
  have eq : w i = w lf ↔ lf = i := by
    have := rows_bound l
    rw [← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega),eq_comm]
  have pu : u.pc = if lf = i then 0x4888 else 0x4884 := by
    simp only [hu,Result.toState_pc,branchBlock.res,E.eval,CmpOp.eval,beq_iff_eq,r,a,eq]
    split <;> rfl
  have r1 : RegsPreserved [] s u := SymState.regsPreserved rfl s _
  have m1 : ∀ q, u.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  unfold target
  split_ifs at pu ⊢
  · exact ⟨u,1,by decide,st1,pu,(r1 .x8 (by decide)).trans e,r1.mono (by decide),m1⟩
  · have st2 := symRun_sound subBlock hsub u pu trivial
    set v := subBlock.res.toState u with hv
    have r2 : RegsPreserved [.x8] u v := SymState.regsPreserved rfl u _
    have m2 : ∀ q, v.getMem q = u.getMem q := SymState.memEq_of_nil rfl u _
    have x8v : v.getReg .x8 = Link.foldEntry (layer l) := by
      simp only [hv,Result.toState_getReg,subBlock.res,RegFile.get,E.eval,BinOp.eval,
        r1 .x8 (by decide),e]
      fin_cases l <;> rfl
    exact ⟨v,2,by decide,st1.trans st2,rfl,x8v,r1.trans r2 (by decide) (by decide),
      fun q => (m2 q).trans (m1 q)⟩

theorem invoke (hc : CodeAt im 0x4874 freshCode) (hp : s.pc = 0x4888)
    (dst : s.getReg .x8 = target l lf i) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = target l lf i ∧
      t.getReg .x1 &&& ~~~1#64 = 0x488c ∧ RegsPreserved [.x1] s t ∧
      ∀ q, t.getMem q = s.getMem q := by
  have hcall : CodeAt im 0x4888 call := CodeAt.sub hc 5 1 (by decide)
  have fetch := (CodeAt.fetch_at hcall 0 0x000400e7#32 rfl s (hp.trans (BitVec.add_zero _).symm)).trans
    (show decodeInstruction 0x000400e7#32 = some (.base (.JALR .x1 .x8 0)) from rfl)
  let t := (s.setReg .x1 (s.pc+4)).setPC (target l lf i)
  have st : ordinaryStep s (.base (.JALR .x1 .x8 0)) = some t := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,dst,t]
    unfold target
    split <;> fin_cases l <;> rfl
  refine ⟨t,Steps.step fetch st (Steps.refl _),rfl,?_,
    fun k hk => setReg_regsPreserved (clob := [.x1]) (rd := .x1) (by decide) s (s.pc+4) k hk,
    fun _ => rfl⟩
  change (s.pc+4) &&& ~~~1#64 = _; rw [hp]; rfl

def resume (l : Fin 3) (i : Nat) : Word := if i = htN l then 0x48ac else 0x487c

theorem advance (hc : CodeAt im 0x4874 freshCode) (hp : s.pc = 0x488c)
    (tag : s.getMem 0x1a040 = w l.val) (hi : i < htN l) (r : s.getReg .x19 = w i) :
    ∃ t k, k ≤ 8 ∧ Steps im s k k t ∧ t.pc = resume l (i+1) ∧ t.getReg .x19 = w (i+1) ∧
      t.getReg .x5 = w l.val ∧ t.getReg .x7 = 1#64 ∧
      RegsPreserved [.x5,.x6,.x7,.x19] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have hh : CodeAt im 0x488c nextHead := CodeAt.sub hc 6 6 (by decide)
  have ho : CodeAt im 0x48a4 nextOdd := CodeAt.sub hc 12 1 (by decide)
  have ht : CodeAt im 0x48a8 nextTail := CodeAt.sub hc 13 1 (by decide)
  have tag' : s.getMem 0x1a040#64 = w l.val := tag
  have st1 := symRun_sound nextHeadBlk hh s hp (by simp only [Result.obligs,nextHeadBlk.res,Oblig.all])
  set u1 := nextHeadBlk.res.toState s with hu1
  have r1 : RegsPreserved [.x5,.x6,.x7,.x19] s u1 := SymState.regsPreserved rfl s _
  have m1 : ∀ q, u1.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have u1_19 : u1.getReg .x19 = w (i+1) := by
    simp only [hu1,Result.toState_getReg,nextHeadBlk.res,RegFile.get,E.eval,BinOp.eval,r]
    exact bv_ofNat_add i 1
  have u1_5 : u1.getReg .x5 = w l.val := by
    simp only [hu1,Result.toState_getReg,nextHeadBlk.res,RegFile.get,E.eval,tag']
  have u1_6 : u1.getReg .x6 = 0x200#64 := rfl
  have u1_7 : u1.getReg .x7 = 1#64 := rfl
  have mid : ∃ u2 k2, k2 ≤ 7 ∧ Steps im s k2 k2 u2 ∧ u2.pc = 0x48a8 ∧
      u2.getReg .x19 = w (i+1) ∧ u2.getReg .x5 = w l.val ∧ u2.getReg .x6 = w (htN l) ∧
      u2.getReg .x7 = 1#64 ∧ RegsPreserved [.x5,.x6,.x7,.x19] s u2 ∧
      ∀ q, u2.getMem q = s.getMem q := by
    fin_cases l
    · have p1 : u1.pc = 0x48a8 := by
        simp only [hu1,Result.toState_pc,nextHeadBlk.res,E.eval,CmpOp.eval,tag']; decide
      exact ⟨u1,6,by decide,st1,p1,u1_19,u1_5,u1_6,u1_7,r1,m1⟩
    · have p1 : u1.pc = 0x48a4 := by
        simp only [hu1,Result.toState_pc,nextHeadBlk.res,E.eval,CmpOp.eval,tag']; decide
      have st2 := symRun_sound nextOddBlk ho u1 p1 trivial
      set u2 := nextOddBlk.res.toState u1 with hu2
      have r2 : RegsPreserved [.x6] u1 u2 := SymState.regsPreserved rfl u1 _
      have m2 : ∀ q, u2.getMem q = u1.getMem q := SymState.memEq_of_nil rfl u1 _
      exact ⟨u2,7,by decide,st1.trans st2,rfl,(r2 .x19 (by decide)).trans u1_19,
        (r2 .x5 (by decide)).trans u1_5,rfl,(r2 .x7 (by decide)).trans u1_7,
        r1.trans r2 (by decide) (by decide),fun q => (m2 q).trans (m1 q)⟩
    · have p1 : u1.pc = 0x48a8 := by
        simp only [hu1,Result.toState_pc,nextHeadBlk.res,E.eval,CmpOp.eval,tag']; decide
      exact ⟨u1,6,by decide,st1,p1,u1_19,u1_5,u1_6,u1_7,r1,m1⟩
  obtain ⟨u2,k2,hk2,s2,p2,x19,x5,x6,x7,r2,m2⟩ := mid
  have st3 := symRun_sound nextTailBlk ht u2 p2 trivial
  set t := nextTailBlk.res.toState u2 with ht'
  have r3 : RegsPreserved [] u2 t := SymState.regsPreserved rfl u2 _
  have m3 : ∀ q, t.getMem q = u2.getMem q := SymState.memEq_of_nil rfl u2 _
  have eq : w (i+1) = w (htN l) ↔ i+1 = htN l := by
    have := rows_bound l
    rw [← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
  have pt : t.pc = resume l (i+1) := by
    simp only [ht',Result.toState_pc,nextTailBlk.res,E.eval,CmpOp.eval,x19,x6,bne_iff_ne,ne_eq,eq,ite_not,resume]
    split <;> rfl
  exact ⟨t,k2+1,by omega,s2.trans st3,pt,(r3 .x19 (by decide)).trans x19,
    (r3 .x5 (by decide)).trans x5,(r3 .x7 (by decide)).trans x7,
    r2.trans r3 (by decide) (by decide),fun q => (m3 q).trans (m2 q)⟩

abbrev Ready (l : Fin 3) (tree i : Nat) (co : List Nat) (s : MachineState) :=
  GenAt (layer l) tree i (leafSrc (layer l) i) (leafDst i)
    (startOf l co i) 0 (fun _ _ => 0) s

theorem ready_keep (a : Ready l tree i co s) (r : RegsPreserved [.x1,.x8] s t)
    (m : ∀ q, t.getMem q = s.getMem q) : Ready l tree i co t := by
  refine ⟨?_,?_,fun j h => (m _).trans (a.zeros j h),fun j hj => by omega,
    (r _ (by decide)).trans a.x5,(r _ (by decide)).trans a.x9,
    (r _ (by decide)).trans a.x11,(r _ (by decide)).trans a.x12,
    (r _ (by decide)).trans a.x21,(r _ (by decide)).trans a.x22,
    (r _ (by decide)).trans a.x23,(r _ (by decide)).trans a.x24,
    (r _ (by decide)).trans a.x25,(r _ (by decide)).trans a.x26,
    (r _ (by decide)).trans a.x27⟩
  · intro j hj
    simp only [NodeAt,m]
    exact a.inputs j hj
  · refine Buffers.init (table_keep_high a.bufs.ro fun q _ => m q)
      ((m _).trans a.bufs.treeWord) (fun j h => (m _).trans (a.zeros j h))
      (fun j hj => (m _).trans (a.bufs.pairs j hj).treeWord) ?_
    intro j hj pad
    have low := (a.bufs.pairs j hj).snd (.inl pad)
    rw [S54F.Row.pair,if_pos pad] at low
    exact ⟨(m _).trans low.1,(m _).trans low.2⟩

structure Regs (tree lf i : Nat) (s : MachineState) : Prop where
  treeAt : s.getReg .x18 = w tree
  index : s.getReg .x19 = w i
  selected : s.getReg .x20 = w lf

def Table (l : Fin 3) (s : MachineState) :=
  DataAt (paddedFoldTable (row91 (layer l))) (tabBase (layer l)) s

theorem enter (hw : Winner.At im) (hc : CodeAt im 0x4874 freshCode) (hp : s.pc = 0x487c)
    (tag : s.getMem 0x1a040 = w l.val) (hi : i < htN l) (hl : lf < htN l)
    (r : Regs tree lf i s) (start : Winner.Input l i co s) (ro : Table l s) :
    ∃ t k, k ≤ 80 ∧ Steps im s k (k+6) t ∧ t.pc = target l lf i ∧ t.getReg .x8 = target l lf i ∧
      t.getReg .x1 &&& ~~~1#64 = 0x488c ∧ t.getReg .x2 = s.getReg .x2 ∧
      Regs tree lf i t ∧ MemEqOutside chRng s t ∧ Ready l tree i co t ∧
      Trace.Cursor (layer l) (Trace.first (layer l) i) t := by
  have hcall : CodeAt im 0x487c [0x1f8000ef#32] := CodeAt.sub hc 2 1 (by decide)
  obtain ⟨u,j,hj,su,pu,sp,tu,iu,ku,fr,entry,g,cur⟩ :=
    Winner.shared_run (off := 0x1f8#21) hw.hsub hw.htail hcall rfl rfl rfl hp tag r.treeAt r.index hi start ro
  have ix := iu.trans r.index
  have key := ku.trans r.selected
  obtain ⟨b,k,bound,ub,pb,e,reg,mem⟩ := choose_run hc pu hi hl ix key entry
  obtain ⟨t,bt,pt,ra,regs,mm⟩ := invoke hc pb e
  have keep : RegsPreserved [.x1,.x8] u t := reg.trans regs (by decide) (by decide)
  have same (q) := (mm q).trans (mem q)
  have run := (su.trans ub).trans bt
  rw [show j+6+k+1 = j+k+1+6 by omega] at run
  refine ⟨_,_,by omega,run,pt,(regs .x8 (by decide)).trans e,ra,(keep _ (by decide)).trans sp,
    ⟨(keep _ (by decide)).trans (tu.trans r.treeAt),(keep _ (by decide)).trans ix,
      (keep _ (by decide)).trans key⟩,fun q hq => (same q).trans (fr q hq),
    ready_keep g keep same,?_⟩
  have low : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
  simp only [Trace.Cursor,low,Bool.false_eq_true,if_false] at cur ⊢
  exact (keep _ (by decide)).trans cur

open ShrincsGolfCandidate.S2795 (Node skSeedOf)

abbrev Leaf := List Node × Active

def Roots (i : Nat) (s : MachineState) (xs : List Node) :=
  xs.length = 3 ∧ ∀ j < 3, NodeAt s (w (leafDst i+24*j)) (xs.getD j 0)

def plainCost (l : Fin 3) := Trace.Compact.plainPrice (layer l) (row91 (layer l)).size

def Writes (l : Fin 3) (lf i : Nat) (s t : MachineState) :=
  ∀ q : Word, (q.toNat < 0x1000 ∨ 0x1060 ≤ q.toNat) →
    (q.toNat < 0x3600 ∨ 0x38d0 ≤ q.toNat) →
    (q.toNat < leafDst i ∨ 0x100000 ≤ q.toNat) →
    (q.toNat < SFit.activeBase l ∨ SFit.activeBase (l.val+1) ≤ q.toNat ∨ lf < i) →
    t.getMem q = s.getMem q

theorem slab_room (l : Fin 3) :
    0x28000 ≤ SFit.activeBase l ∧ SFit.activeBase (l.val+1) ≤ 0x3c000 := by
  fin_cases l <;> decide

theorem Writes.matrix (fr : Writes l lf i s t) (h : Matrix (layer l) co s) :
    Matrix (layer l) co t := by
  intro j hj c hc
  have sp := TreeT.leafSpace (l := layer l) ⟨j,hj⟩
  have lo : 0x3c000 ≤ leafSrc (layer l) j := sp.srcLo
  have up : leafSrc (layer l) j+528 ≤ 0xd4000 := sp.srcHi
  have size : htL (layer l) ≤ 22 := by fin_cases l <;> decide
  have := slab_room l
  apply node_keep (by omega) (h j hj c hc)
  intro q hq hq'
  apply fr <;> (try unfold leafDst) <;> omega

theorem Writes.table (fr : Writes l lf i s t) (h : Table l s) : Table l t := by
  have := slab_room l
  exact table_keep_high h fun q hq => fr q (by omega) (by omega) (by omega) (by omega)

theorem recorded_keep {a : Active}
    (fr : ∀ q : Word, SFit.activeBase l ≤ q.toNat → q.toNat < SFit.activeBase (l.val+1) →
      t.getMem q = s.getMem q)
    (h : Trace.Recorded (layer l) lf a s) :
    Trace.Recorded (layer l) lf a t := by
  refine ⟨h.len,h.size,?_⟩
  intro c hc j hj
  have low : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
  have old := h.point c hc j hj
  simp only [Trace.Point,Trace.first,low,Bool.false_eq_true,if_false,Nat.zero_add,Trace.W,
    Trace.wide] at old ⊢
  have size : (row91 (layer l)).size = htL (layer l) := by fin_cases l <;> rfl
  have bound := Trace.offset_mono (layer l) (show c+1 ≤ (row91 (layer l)).size by omega)
  rw [Trace.count,Trace.offset,Nat.add_assoc,Trace.width] at bound
  have room := SFit.active_room l l.isLt
  have := slab_room l
  have base : SFit.activeBase (layer l) = SFit.activeBase l := rfl
  rw [base] at old ⊢
  change Trace.offset (layer l) c + PairedVerify.NewRow.width (layer l) c ≤ SFit.activeCount l at bound
  apply node_keep (by omega) old
  intro q hq hq'
  apply fr <;> omega

theorem Writes.recorded {a : Active} (fr : Writes l lf i s t)
    (ok : lf < i) (h : Trace.Recorded (layer l) lf a s) :
    Trace.Recorded (layer l) lf a t := by
  refine recorded_keep ?_ h
  have := slab_room l
  intro q hq hq'
  apply fr <;> (try unfold leafDst) <;> omega

structure Folded (l : Fin 3) (lf i : Nat) (s t : MachineState) (y : Leaf) (c : ExecCost) : Prop where
  back : t.pc = s.getReg .x1 &&& ~~~1#64
  regs : RegsPreserved Trace.Compact.clob s t
  mem : Writes l lf i s t
  roots : Roots i t y.1
  saved : if lf = i then Trace.Recorded (layer l) lf y.2 t else y.2 = []
  cycles : c.cycles = (plainCost l).cycles + 2 + (if lf = i then 5*SFit.activeCount l else 0)
  calls : c.calls = (plainCost l).calls
  blocks : c.blocks = c.calls

theorem fold_run (sites : Link.SavedAt im) (hi : i < htN l)
    (hp : s.pc = target l lf i) (mode : s.getReg .x8 = target l lf i) (g : Ready l tree i co s)
    (cur : Trace.Cursor (layer l) (Trace.first (layer l) i) s) :
    SimRun im s (PairedVerify.NewRow.htLeafM l tree i co (some lf == some i)) 32000 (Folded l lf i s) := by
  have sp := TreeT.leafSpace (l := layer l) ⟨i,hi⟩
  have up : leafDst i + 72 ≤ 0x100000 := sp.dstHi
  by_cases eq : lf = i
  · subst lf
    rw [target,if_pos rfl] at hp mode
    rw [beq_self_eq_true]
    refine (Trace.leaf_return (l := layer l) (base := Link.savedEntry (layer l)) sp hi (Trace.Compact.signSites sites.bank) rfl (sites.fold _) (sites.ret _) hp mode g cur).conseq ?_ ?_
    · rw [Trace.active_charge _ l.isLt]; fin_cases l <;> decide
    rintro t y c ⟨pos,len,roots,_,move,recAt,rfl⟩ _
    refine ⟨pos,move.regs,?_,⟨len,roots⟩,by rw [if_pos rfl]; exact recAt,?_,?_,?_⟩
    · have low : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
      intro q a b d e
      apply move.mem
      simp [Trace.frame,Trace.slab,low,genRange,chRng]
      omega
    all_goals rw [Trace.active_charge _ l.isLt]
    all_goals first | rw [plainCost,Trace.Compact.plainPrice,leaf_charge] | skip
    all_goals try rw [if_pos rfl]
    all_goals fin_cases l <;> rfl
  · rw [target,if_neg eq] at hp mode
    have test : (some lf == some i) = false := by simp [eq]
    rw [test]
    refine (sites.toLowerAt.leaf_return l.isLt sp hi hp mode g).conseq ?_ ?_
    · rw [Trace.Compact.plainPrice,leaf_charge]; fin_cases l <;> decide
    rintro t y c ⟨pos,len,empty,roots,_,regs,mem,rfl⟩ _
    refine ⟨pos,regs.mono (by decide),?_,⟨len,roots⟩,by rw [if_neg eq]; exact empty,?_,?_,?_⟩
    · intro q a b d _
      apply mem
      simp [genRange,chRng]; omega
    · simp only [plainCost,ExecCost.add,if_neg eq,Nat.add_zero]
    · simp only [plainCost,ExecCost.add,if_neg eq,Nat.add_zero]
    · rw [Trace.Compact.plainPrice,leaf_charge]; split_ifs <;> rfl

structure State (l : Fin 3) (tree lf i : Nat) (co : List Nat) (s : MachineState) : Prop where
  pos : s.pc = resume l i
  tag : s.getMem 0x1a040 = w l.val
  regs : Regs tree lf i s
  matrix : Matrix (layer l) co s
  table : Table l s

def unitCycles (l : Fin 3) := (plainCost l).cycles + 96

structure Turn (l : Fin 3) (tree lf i : Nat) (co : List Nat)
    (s t : MachineState) (y : Leaf) (c : ExecCost) : Prop where
  state : State l tree lf (i+1) co t
  x5 : t.getReg .x5 = w l.val
  x7 : t.getReg .x7 = 1#64
  stack : t.getReg .x2 = s.getReg .x2
  mem : Writes l lf i s t
  roots : Roots i t y.1
  saved : if lf = i then Trace.Recorded (layer l) lf y.2 t else y.2 = []
  cycles : c.cycles ≤ unitCycles l + (if lf = i then 5*SFit.activeCount l else 0)
  calls : c.calls = (plainCost l).calls
  blocks : c.blocks = c.calls

theorem turn (hw : Winner.At im) (sites : Link.SavedAt im) (hc : CodeAt im 0x4874 freshCode)
    (hi : i < htN l) (hl : lf < htN l) (h : State l tree lf i co s) :
    SimRun im s (PairedVerify.NewRow.htLeafM l tree i co (some lf == some i)) 32088 (Turn l tree lf i co s) := by
  have pos := h.pos
  rw [resume,if_neg hi.ne] at pos
  obtain ⟨v,k,hk,pre,pv,mode,ra,sp,r,m,g,cur⟩ :=
    enter hw hc pos h.tag hi hl h.regs (h.matrix i hi) h.table
  refine SimRun.conseq (SimRun.then_steps_var (M := 8)
    (Q := Turn l tree lf i co s) (SimRun.steps_then pre (fold_run sites hi pv mode g cur)) ?_)
    (by omega) (fun _ _ _ a _ => a)
  rintro t y _ ⟨c,f,_,rfl⟩ _
  have := slab_room l
  have h1a : (0x1a040 : Word).toNat = 0x1a040 := rfl
  have tagt : t.getMem 0x1a040 = w l.val :=
    (f.mem _ (by decide) (by decide) (by unfold leafDst; rw [h1a]; omega) (by rw [h1a]; omega)).trans
      ((m _ (by simp [chRng])).trans h.tag)
  obtain ⟨u,ka,hka,last,pu,ix,x5,x7,reg,mem⟩ := advance hc (f.back.trans ra) tagt hi
    ((f.regs _ (by decide)).trans r.index)
  have fr : Writes l lf i s u := by
    intro q a b d e
    exact (mem q).trans ((f.mem q a b d e).trans (m q (by simp [chRng]; omega)))
  refine ⟨ka,ka,u,hka,last,⟨pu,(mem _).trans tagt,⟨(reg _ (by decide)).trans
    ((f.regs _ (by decide)).trans r.treeAt),ix,(reg _ (by decide)).trans
    ((f.regs _ (by decide)).trans r.selected)⟩,fr.matrix h.matrix,fr.table h.table⟩,x5,x7,
    (reg _ (by decide)).trans ((f.regs _ (by decide)).trans sp),fr,
    ⟨f.roots.1,?_⟩,?_,?_,?_,?_⟩
  · intro j hj
    simp only [NodeAt,mem]
    exact f.roots.2 j hj
  · have a := f.saved
    split_ifs at a ⊢
    · exact Writes.recorded (i := lf+1) (fun q _ _ _ _ => mem q) (by omega) a
    · exact a
  · simp only [ExecCost.add,f.cycles,unitCycles]; omega
  · simp only [ExecCost.add,f.calls,Nat.zero_add,Nat.add_zero]
  · simp only [ExecCost.add,f.blocks]

theorem Writes.roots {xs : List Node} (fr : Writes l lf (i+1) s t)
    (hi : i < htN l) (h : Roots i s xs) : Roots i t xs := by
  refine ⟨h.1,?_⟩
  intro j hj
  have up : leafDst i + 72 ≤ 0x100000 := (TreeT.leafSpace (l := layer l) ⟨i,hi⟩).dstHi
  have := slab_room l
  apply node_keep (by omega) (h.2 j hj)
  intro q hq hq'
  unfold leafDst at hq hq'
  apply fr <;> (try unfold leafDst) <;> omega

structure Finished (l : Fin 3) (lf i n : Nat)
    (s t : MachineState) (ys : List Leaf) (c : ExecCost) : Prop where
  pos : t.pc = 0x48ac
  exitRegs : 0 < n → t.getReg .x5 = w l.val ∧ t.getReg .x7 = 1#64
  stack : t.getReg .x2 = s.getReg .x2
  mem : Writes l lf i s t
  roots : ∀ j < n, Roots (i+j) t ((ys.map Prod.fst).getD j [])
  saved : if i ≤ lf then Trace.Recorded (layer l) lf (ys.flatMap Prod.snd) t
    else ys.flatMap Prod.snd = []
  cycles : c.cycles ≤ n*unitCycles l + (if i ≤ lf then 5*SFit.activeCount l else 0)
  calls : c.calls = n*(plainCost l).calls
  blocks : c.blocks = c.calls

theorem Finished.cons {u : MachineState} {y : Leaf} {ys : List Leaf} {b c : ExecCost}
    (tail : Finished l lf (i+1) n t u ys c) (hi : i < htN l)
    (head : Turn l tree lf i co s t y b)
    (h0 : n = 0 → u = t) :
    Finished l lf i (n+1) s u (y::ys) (b.add c) := by
  refine ⟨tail.pos,?_,tail.stack.trans head.stack,?_,?_,?_,?_,?_,?_⟩
  · intro _
    cases n with
    | zero => rw [h0 rfl]; exact ⟨head.x5, head.x7⟩
    | succ n => exact tail.exitRegs (Nat.succ_pos n)
  · intro q a b d e
    refine (tail.mem q a b ?_ ?_).trans (head.mem q a b d e)
    · unfold leafDst at d ⊢; omega
    · omega
  · rintro (_|j) hj
    · rw [Nat.add_zero,List.map_cons,List.getD_cons_zero]
      exact tail.mem.roots hi head.roots
    · rw [List.map_cons,List.getD_cons_succ,show i+(j+1) = i+1+j by omega]
      exact tail.roots j (by omega)
  · have a := head.saved
    have d := tail.saved
    rw [List.flatMap_cons]
    by_cases eq : lf = i
    · rw [if_pos eq] at a
      rw [if_neg (by omega)] at d
      rw [if_pos (by omega),d,List.append_nil]
      exact tail.mem.recorded (by omega) a
    · rw [if_neg eq] at a
      rw [a,List.nil_append]
      split_ifs at d ⊢ <;> first | exact d | omega
  · have a := head.cycles
    have d := tail.cycles
    simp only [ExecCost.add,Nat.succ_mul]
    split_ifs at a d ⊢ <;> omega
  · simp only [ExecCost.add,head.calls,tail.calls,Nat.succ_mul,Nat.add_comm]
  · simp only [ExecCost.add,head.blocks,tail.blocks]

theorem loop (hw : Winner.At im) (sites : Link.SavedAt im) (hc : CodeAt im 0x4874 freshCode) (n : Nat)
    (endAt : i+n = htN l) (hl : lf < htN l) (h : State l tree lf i co s) :
    SimRun im s (seqM (fun j => PairedVerify.NewRow.htLeafM l tree j co (some lf == some j)) n i)
      (n*32088) (fun t ys c => Finished l lf i n s t ys c ∧ (n = 0 → t = s)) := by
  induction n generalizing i s with
  | zero =>
    rw [seqM,Nat.zero_mul]
    refine (SimRun.of_steps_val [] (Steps.refl _)).conseq le_rfl ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    refine ⟨⟨?_,fun h0 => by omega,rfl,fun _ _ _ _ _ => rfl,fun _ h => by omega,?_,Nat.zero_le _,?_,rfl⟩,fun _ => rfl⟩
    · simpa only [resume,show i = htN l by omega,if_true] using h.pos
    · rw [if_neg (by omega)]; rfl
    · rw [Nat.zero_mul]
  | succ n ih =>
    rw [seqM]
    have hi : i < htN l := by omega
    refine ((turn hw sites hc hi hl h).bind
      (fun t y _ ht _ => simMapBind (ih (i := i+1) (by omega) ht.state)
        (fun ys => y :: ys))).conseq (by omega) ?_
    rintro u _ k ⟨t,y,k1,k2,head,_,⟨ys,⟨tail,h0⟩,rfl⟩,_,rfl⟩ _
    exact ⟨tail.cons hi head h0, fun h => by cases h⟩

open Sr.Packed (StagedEnds)
open Sr.Packed.Setup (plan)

theorem run (hw : Winner.At im) (sites : Link.SavedAt im) (hc : CodeAt im 0x4874 freshCode)
    (hp : s.pc = 0x4874) (tag : s.getMem 0x1a040 = w l.val)
    (hl : lf < htN l) (tr : s.getReg .x18 = w tree) (leaf : s.getReg .x19 = w lf)
    (start : Matrix (layer l) co s) (ro : Table l s) :
    SimRun im s (seqM (fun j => PairedVerify.NewRow.htLeafM l tree j co (some lf == some j)) (htN l) 0)
      (2+htN l*32088) fun t ys c =>
        t.pc = 0x48ac ∧ t.getReg .x5 = w l.val ∧ t.getReg .x7 = 1#64 ∧
        t.getReg .x2 = s.getReg .x2 ∧ Writes l lf 0 s t ∧
        StagedEnds (plan (layer l) tree) t (ys.map Prod.fst) ∧
        Trace.Recorded (layer l) lf (ys.flatMap Prod.snd) t ∧
        c.cycles ≤ 2+htN l*unitCycles l+5*SFit.activeCount l ∧
        c.calls = htN l*(plainCost l).calls ∧ c.calls = c.blocks := by
  have first : CodeAt im 0x4874 beginCode := CodeAt.sub hc 0 2 (by decide)
  have setup : ∃ v, Steps im s 2 2 v ∧ State l tree lf 0 co v ∧
      v.getReg .x2 = s.getReg .x2 ∧ ∀ q, v.getMem q = s.getMem q := by
    refine ⟨_,symRun_sound firstBlock first s hp trivial,⟨?_,tag,⟨tr,rfl,leaf⟩,?_,?_⟩,rfl,
      fun _ => rfl⟩
    · rw [resume,if_neg (by omega)]; rfl
    · exact fun j hj k hk => start j hj k hk
    · exact table_keep_high ro (fun _ _ => rfl)
  obtain ⟨v,pre,h,sp,mem⟩ := setup
  refine (SimRun.steps_then pre (loop hw sites hc _ (Nat.zero_add _) hl h)).conseq le_rfl ?_
  rintro t ys _ ⟨c,⟨f,_⟩,_,rfl⟩ _
  have roots (j : Nat) (hj : j < htN l) : Roots j t ((ys.map Prod.fst).getD j []) := by
    simpa only [Nat.zero_add] using f.roots j hj
  have charge := f.cycles
  rw [if_pos (Nat.zero_le _)] at charge
  have ⟨x5, x7⟩ := f.exitRegs (by fin_cases l <;> decide)
  refine ⟨f.pos,x5,x7,f.stack.trans sp,
    fun q a b d e => (f.mem q a b d e).trans (mem q),
    ⟨fun j hj => (roots j hj).1,fun j hj => (roots j hj).2⟩,?_,?_,?_,?_⟩
  · have out := f.saved
    rwa [if_pos (Nat.zero_le _)] at out
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add,Nat.zero_add,f.calls]
  · simp only [ExecCost.add,f.blocks]

def freshCycles (l : Fin 3) :=
  Starts.cycles (layer l) + 260 + (2+htN l*unitCycles l+5*SFit.activeCount l)
def freshCalls (l : Fin 3) :=
  TreeField.prfCalls (layer l) + htN l*(plainCost l).calls

theorem costs (l : Fin 3) :
    Starts.steps (layer l)+182+(2+htN l*32088) ≤ SFit.fresh l ∧
    freshCycles l ≤ SFit.fresh l ∧
    freshCalls l = (![563866,914939,569485] : Fin 3 → Nat) l := by
  unfold freshCycles freshCalls unitCycles plainCost Trace.Compact.plainPrice
  rw [Starts.prices,leaf_charge]
  fin_cases l <;> decide +kernel

theorem frame {u : MachineState} (old : MemEqOutside Starts.frame s t)
    (fr : Writes l lf 0 t u) : MemEqOutside (SFit.treeFrame l false) s u := by
  have ne : l.val ≠ 3 := by omega
  intro q hq
  refine (fr q ?_ ?_ ?_ ?_).trans (old q ?_)
  all_goals simp [SFit.treeFrame,ne,Starts.frame,leafDst] at hq ⊢; omega

variable {p : Parts} {gd : PairedVerify.Item} {sk : SecretKey} {msg : Message}
    {cache : PrefixCache} {j : Nat}

def Miss (l : Fin 3) (tree lf : Nat) (s t : MachineState)
    (y : List (List Node) × Active) (c : ExecCost) :=
  t.pc = 0x48ac ∧ t.getReg .x5 = w l.val ∧ t.getReg .x7 = 1#64 ∧
  SFit.treePost l false s t c.cycles ∧
  StagedEnds (plan (layer l) tree) t y.1 ∧ Trace.Recorded (layer l) lf y.2 t ∧
  c.cycles ≤ freshCycles l ∧ c.calls = freshCalls l ∧ c.calls = c.blocks

theorem fresh_run (hw : Winner.At p.image) (hc : CodeAt p.image 0x4874 freshCode) (fit : p.Fits)
    (d : BitVec 21) (dec : decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)))
    (targetPC : Starts.pc (layer l) 56 + signExtend21 d = 0x484c)
    (hp : s.pc = Starts.pc (layer l) ∧ s.getReg .x2 = 0xfa0000) (tag : s.getMem 0x1a040 = w l.val) (inp : p.Inputs s sk msg)
    (base : s.getReg .x3 = w (dataBase p.runtime)) (tr : s.getReg .x18 = w (htTree l gd.pos.nat))
    (dg : Mid.DigMem s gd) (a : Retry.PrefixAt s j cache)
    (empty : cache.wins.lookup (l.val,htTree l gd.pos.nat) = none) :
    SimRun p.image s (PairedVerify.NewRow.htLeavesM (skSeedOf sk) l (htTree l gd.pos.nat) (some (gd.pos.leafAt l)))
      (SFit.fresh l) (Miss l (htTree l gd.pos.nat) (gd.pos.leafAt l) s) := by
  have pre := Winner.miss_run hw fit d dec targetPC hp tag inp base tr dg a empty
  unfold PairedVerify.NewRow.htLeavesM
  refine SimRun.conseq (SimRun.bind_flat (m₂ := 2+htN l*32088)
    (Q := Miss l (htTree l gd.pos.nat) (gd.pos.leafAt l) s) pre ?_) (costs l).1
      (fun _ _ _ a _ => a)
  rintro t co c ⟨pos,stack,key,leaf,old,mat,cy,ca,bl⟩ _
  have ro : Table l t := table_keep_high (loaded (p.data_at fit inp.1).2.1 (layer l))
    fun q hq => old q (by simp [Starts.frame]; omega)
  have tagt : t.getMem 0x1a040 = w l.val := (old _ (by simp [Starts.frame])).trans tag
  have work := run hw (p.link fit).lower.folds hc pos tagt (Winner.leaf_lt gd.pos l) key leaf mat ro
  refine (simMapBind work _).conseq le_rfl ?_
  rintro u _ k ⟨ys,⟨last,x5,x7,sp,mem,ends,save,price,calls,blocks⟩,rfl⟩ _
  have charge : (c.add k).cycles ≤ freshCycles l := by
    unfold freshCycles
    simp only [ExecCost.add]; omega
  exact ⟨last,x5,x7,⟨sp.trans stack,charge.trans (costs l).2.1,frame old mem⟩,ends,save,charge,
    by simp only [ExecCost.add,ca,calls,freshCalls],by simp only [ExecCost.add,bl,blocks]⟩


open ShrincsGolfCandidate.S2795 (TAG_H_WOTS)
open Sr.UO.Retry
variable {cr : Nat}

def gpPart0 : List (BitVec 32) := [0x00ff31b7#32, 0x97018193#32, 0x00028863#32]
def gpPart1 : List (BitVec 32) := [0x2a018193#32, 0x00728463#32]
def gpPart2 : List (BitVec 32) := [0x3a018193#32]
def gpOk1 : List (BitVec 32) :=
  [0x00fa0137#32, 0xf7010113#32, 0x00729313#32, 0x01000eb7#32, 0xaf0e8e93#32, 0x006e8eb3#32]
def gpOk2 : List (BitVec 32) :=
  [0x0001a337#32, 0x03833e03#32, 0x00090613#32, 0x00938393#32, 0x007655b3#32, 0x00329393#32,
   0x00720333#32, 0x0f033503#32, 0x00c51513#32, 0x00829393#32, 0x00750533#32, 0x10450513#32]
def searchCode : List (BitVec 32) :=
  gpPart0 ++ (gpPart1 ++ (gpPart2 ++ (gpOk1 ++ ([0xf15ff0ef#32] ++ (gpOk2 ++ [0xf00fe06f#32])))))

theorem searchCode_length : searchCode.length = 26 := rfl

shrincs_block gp0Blk := symRun {} gpPart0 0x48ac#64 3
shrincs_block gp1Blk := symRun {} gpPart1 0x48b8#64 2
shrincs_block gp2Blk := symRun {} gpPart2 0x48c0#64 1
shrincs_block gpOk1Blk := symRun {} gpOk1 0x48c4#64 6
shrincs_block gpOk2Blk := symRun {} gpOk2 0x48e0#64 12

structure Params (l : Fin 3) (pos : HTPos) (cr : Nat) (s : MachineState) : Prop where
  book : s.getReg .x3 = w (Sr.UO.Retry.Lower.addr (layer l))
  stack : s.getReg .x2 = w 0xf9ff70
  word : s.getReg .x12 = w (htTree l pos.nat)
  packet : s.getReg .x10 = w (TAG_H_WOTS + (l.val+1)*2^8 + pos.leafAt (l.val+1)*2^12)
  parent : s.getReg .x11 = w (htTree (l.val+1) pos.nat)
  value : s.getReg .x28 = w cr
  metadata : s.getReg .x29 = w (RO_META+128*(l.val+1))

theorem parent_lt (l : Fin 3) (pos : HTPos) : pos.leafAt (l.val+1) < htN (l.val+1) := by
  fin_cases l
  · exact pos.lf1.isLt
  · exact pos.lf2.isLt
  · exact pos.lf3.isLt

theorem search_entry (hls : CodeAt im 0x47f0 Winner.loadLShift)
    (hc : CodeAt im 0x48ac searchCode) (hp : s.pc = 0x48ac)
    (tag : s.getMem 0x1a040 = w l.val) (x5 : s.getReg .x5 = w l.val) (x7 : s.getReg .x7 = 1#64)
    (dg : Mid.DigMem s gd) (carry : s.getMem 0x1a038 = w cr) :
    ∃ t k, k ≤ 37 ∧ Steps im s k k t ∧ t.pc = 0x3010 ∧
      (∀ q, t.getMem q = s.getMem q) ∧ Params l gd.pos cr t := by
  have hg0 : CodeAt im 0x48ac gpPart0 := CodeAt.sub hc 0 3 (by decide)
  have hg1 : CodeAt im 0x48b8 gpPart1 := CodeAt.sub hc 3 2 (by decide)
  have hg2 : CodeAt im 0x48c0 gpPart2 := CodeAt.sub hc 5 1 (by decide)
  have hok1 : CodeAt im 0x48c4 gpOk1 := CodeAt.sub hc 6 6 (by decide)
  have hcls : CodeAt im 0x48dc [0xf15ff0ef#32] := CodeAt.sub hc 12 1 (by decide)
  have hok2 : CodeAt im 0x48e0 gpOk2 := CodeAt.sub hc 13 12 (by decide)
  have hjmp : CodeAt im 0x4910 [0xf00fe06f#32] := CodeAt.sub hc 25 1 (by decide)
  have s0 := symRun_sound gp0Blk hg0 s hp trivial
  set v0 := gp0Blk.res.toState s with hv0
  have r0 : RegsPreserved [.x3] s v0 := SymState.regsPreserved rfl s _
  have m0 : ∀ q, v0.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  have v0_3 : v0.getReg .x3 = 0xff2970#64 := rfl
  have v0_5 : v0.getReg .x5 = w l.val := (r0 .x5 (by decide)).trans x5
  have v0_7 : v0.getReg .x7 = 1#64 := (r0 .x7 (by decide)).trans x7
  have gp_done : ∃ a ka, ka ≤ 6 ∧ Steps im s ka ka a ∧ a.pc = 0x48c4 ∧
      a.getReg .x3 = w (Sr.UO.Retry.Lower.addr (layer l)) ∧
      a.getReg .x5 = w l.val ∧ ∀ q, a.getMem q = s.getMem q := by
    fin_cases l
    · have p0 : v0.pc = 0x48c4 := by
        simp only [hv0,Result.toState_pc,gp0Blk.res,E.eval,CmpOp.eval,x5]; decide
      exact ⟨v0,3,by decide,s0,p0,v0_3,v0_5,m0⟩
    · have p0 : v0.pc = 0x48b8 := by
        simp only [hv0,Result.toState_pc,gp0Blk.res,E.eval,CmpOp.eval,x5]; decide
      have s1 := symRun_sound gp1Blk hg1 v0 p0 trivial
      set v1 := gp1Blk.res.toState v0 with hv1
      have r1 : RegsPreserved [.x3] v0 v1 := SymState.regsPreserved rfl v0 _
      have m1 : ∀ q, v1.getMem q = v0.getMem q := SymState.memEq_of_nil rfl v0 _
      have p1 : v1.pc = 0x48c4 := by
        simp only [hv1,Result.toState_pc,gp1Blk.res,E.eval,CmpOp.eval,v0_5,v0_7]; decide
      have v1_3 : v1.getReg .x3 = w (Sr.UO.Retry.Lower.addr (layer 1)) := by
        simp only [hv1,Result.toState_getReg,gp1Blk.res,RegFile.get,E.eval,BinOp.eval,v0_3]; rfl
      exact ⟨v1,5,by decide,s0.trans s1,p1,v1_3,(r1 .x5 (by decide)).trans v0_5,
        fun q => (m1 q).trans (m0 q)⟩
    · have p0 : v0.pc = 0x48b8 := by
        simp only [hv0,Result.toState_pc,gp0Blk.res,E.eval,CmpOp.eval,x5]; decide
      have s1 := symRun_sound gp1Blk hg1 v0 p0 trivial
      set v1 := gp1Blk.res.toState v0 with hv1
      have r1 : RegsPreserved [.x3] v0 v1 := SymState.regsPreserved rfl v0 _
      have m1 : ∀ q, v1.getMem q = v0.getMem q := SymState.memEq_of_nil rfl v0 _
      have p1 : v1.pc = 0x48c0 := by
        simp only [hv1,Result.toState_pc,gp1Blk.res,E.eval,CmpOp.eval,v0_5,v0_7]; decide
      have v1_3 : v1.getReg .x3 = 0xff2c10#64 := by
        simp only [hv1,Result.toState_getReg,gp1Blk.res,RegFile.get,E.eval,BinOp.eval,v0_3]; rfl
      have s2 := symRun_sound gp2Blk hg2 v1 p1 trivial
      set v2 := gp2Blk.res.toState v1 with hv2
      have r2 : RegsPreserved [.x3] v1 v2 := SymState.regsPreserved rfl v1 _
      have m2 : ∀ q, v2.getMem q = v1.getMem q := SymState.memEq_of_nil rfl v1 _
      have v2_3 : v2.getReg .x3 = w (Sr.UO.Retry.Lower.addr (layer 2)) := by
        simp only [hv2,Result.toState_getReg,gp2Blk.res,RegFile.get,E.eval,BinOp.eval,v1_3]; rfl
      exact ⟨v2,6,by decide,(s0.trans s1).trans s2,rfl,v2_3,
        (r2 .x5 (by decide)).trans ((r1 .x5 (by decide)).trans v0_5),
        fun q => (m2 q).trans ((m1 q).trans (m0 q))⟩
  obtain ⟨a,ka,hka,sa,pa,a3,a5,ma⟩ := gp_done
  have sb := symRun_sound gpOk1Blk hok1 a pa trivial
  set b := gpOk1Blk.res.toState a with hb
  have rb : RegsPreserved [.x2,.x6,.x29] a b := SymState.regsPreserved rfl a _
  have mb : ∀ q, b.getMem q = a.getMem q := SymState.memEq_of_nil rfl a _
  have pb : b.pc = 0x48dc := rfl
  have b2 : b.getReg .x2 = w 0xf9ff70 := rfl
  have b3 : b.getReg .x3 = w (Sr.UO.Retry.Lower.addr (layer l)) := (rb .x3 (by decide)).trans a3
  have b29 : b.getReg .x29 = w (RO_META+128*(l.val+1)) := by
    simp only [hb,Result.toState_getReg,gpOk1Blk.res,RegFile.get,E.eval,BinOp.eval,a5]
    fin_cases l <;> rfl
  have fj : fetch im b = some (.base (.JAL .x1 0x1fff14#21)) :=
    (CodeAt.fetch_at hcls 0 0xf15ff0ef#32 rfl b (pb.trans (BitVec.add_zero _).symm)).trans rfl
  have sc := Steps.of_jal_ra fj
  set c := (b.setReg .x1 (b.pc + 4#64)).setPC (b.pc + signExtend21 0x1fff14#21) with hc'
  have pc : c.pc = 0x47f0 := by rw [hc']; change b.pc + signExtend21 0x1fff14#21 = _; rw [pb]; rfl
  have rac : c.getReg .x1 &&& ~~~1#64 = 0x48e0 := by rw [hc',jal_getReg_x1,pb]; rfl
  have mc : ∀ q, c.getMem q = s.getMem q := fun q => (mb q).trans (ma q)
  obtain ⟨d,sd,pd,d4,d5,d7,d18,rd,md⟩ :=
    Winner.loadLShift_run hls pc ((mc _).trans tag) ((mc _).trans dg.pos)
  rw [rac] at pd
  have hob : gpOk2Blk.res.obligs d := by
    simp only [Result.obligs,gpOk2Blk.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,d4,d5]
    fin_cases l <;> decide
  have se := symRun_sound gpOk2Blk hok2 d pd hob
  set e := gpOk2Blk.res.toState d with he
  have re : RegsPreserved [.x6,.x7,.x10,.x11,.x12,.x28] d e := SymState.regsPreserved rfl d _
  have me : ∀ q, e.getMem q = d.getMem q := SymState.memEq_of_nil rfl d _
  have pe : e.pc = 0x4910 := rfl
  have sf := Sr.UO.Retry.jump hjmp 0x1fe700#21 rfl pe
  set t := e.setPC (0x4910#64 + signExtend21 0x1fe700#21) with ht'
  have pt : t.pc = 0x3010 := rfl
  have mt : ∀ q, t.getMem q = s.getMem q := fun q => (me q).trans ((md q).trans (mc q))
  have leaf := dg.leaf (l.val+1) (by omega)
  have bound := parent_lt l gd.pos
  have n : htN (l.val+1) ≤ 1024 := by fin_cases l <;> decide
  have e3 : e.getReg .x3 = w (Sr.UO.Retry.Lower.addr (layer l)) :=
    (re .x3 (by decide)).trans ((rd .x3 (by decide)).trans ((jal_getReg_ne _ _ _ (by decide)).trans b3))
  have e2 : e.getReg .x2 = w 0xf9ff70 :=
    (re .x2 (by decide)).trans ((rd .x2 (by decide)).trans ((jal_getReg_ne _ _ _ (by decide)).trans b2))
  have e29 : e.getReg .x29 = w (RO_META+128*(l.val+1)) :=
    (re .x29 (by decide)).trans ((rd .x29 (by decide)).trans ((jal_getReg_ne _ _ _ (by decide)).trans b29))
  have e12 : e.getReg .x12 = w (htTree l gd.pos.nat) := by
    simp only [he,Result.toState_getReg,gpOk2Blk.res,RegFile.get,E.eval,d18]
  have e28 : e.getReg .x28 = w cr := by
    simp only [he,Result.toState_getReg,gpOk2Blk.res,RegFile.get,E.eval,md,mc]; exact carry
  have e11 : e.getReg .x11 = w (htTree (l.val+1) gd.pos.nat) := by
    simp only [he,Result.toState_getReg,gpOk2Blk.res,RegFile.get,E.eval,BinOp.eval,d18,d7]
    fin_cases l
    · change w (htTree 0 gd.pos.nat) >>> 10 = w (htTree 1 gd.pos.nat)
      rw [w,bv_shr_ofNat_eq _ _ (show htTree 0 gd.pos.nat < 2^64 from lt_of_le_of_lt (Nat.div_le_self _ _) (Short.pos_lt gd.pos))]
      simp only [htTree,htBitOffset,htHeight,Nat.div_div_eq_div_mul]; rfl
    · change w (htTree 1 gd.pos.nat) >>> 9 = w (htTree 2 gd.pos.nat)
      rw [w,bv_shr_ofNat_eq _ _ (show htTree 1 gd.pos.nat < 2^64 from lt_of_le_of_lt (Nat.div_le_self _ _) (Short.pos_lt gd.pos))]
      simp only [htTree,htBitOffset,htHeight,Nat.div_div_eq_div_mul]; rfl
    · change w (htTree 2 gd.pos.nat) >>> 9 = w (htTree 3 gd.pos.nat)
      rw [w,bv_shr_ofNat_eq _ _ (show htTree 2 gd.pos.nat < 2^64 from lt_of_le_of_lt (Nat.div_le_self _ _) (Short.pos_lt gd.pos))]
      simp only [htTree,htBitOffset,htHeight,Nat.div_div_eq_div_mul]; rfl
  have e10 : e.getReg .x10 = w (TAG_H_WOTS + (l.val+1)*2^8 + gd.pos.leafAt (l.val+1)*2^12) := by
    simp only [he,Result.toState_getReg,gpOk2Blk.res,RegFile.get,E.eval,BinOp.eval,d4,d5,md,mc]
    fin_cases l <;> (dsimp only at bound n ⊢; norm_num at bound n ⊢)
    · change (s.getMem 0x10f0#64 <<< 12) + 0x104#64 = _
      have lf0 : s.getMem 0x10f0#64 = w (gd.pos.leafAt 1) := leaf
      rw [lf0,w,bv_shl_ofNat_eq _ _ (by decide) (by omega)]
      change w _ + w 260 = w _; rw [w,w,w,bv_ofNat_add]; congr 1; omega
    · change ((s.getMem 0x10f8#64 <<< 12) + 0x100#64) + 0x104#64 = _
      have lf1 : s.getMem 0x10f8#64 = w (gd.pos.leafAt 2) := leaf
      rw [lf1,w,bv_shl_ofNat_eq _ _ (by decide) (by omega),BitVec.add_assoc]
      change w _ + w 516 = w _; rw [w,w,w,bv_ofNat_add]; congr 1; omega
    · change ((s.getMem 0x1100#64 <<< 12) + 0x200#64) + 0x104#64 = _
      have lf2 : s.getMem 0x1100#64 = w (gd.pos.leafAt 3) := leaf
      rw [lf2,w,bv_shl_ofNat_eq _ _ (by decide) (by omega),BitVec.add_assoc]
      change w _ + w 772 = w _; rw [w,w,w,bv_ofNat_add]; congr 1; omega
  refine ⟨t,ka+6+1+11+12+1,by omega,(((((sa.trans sb).trans sc).trans sd).trans se).trans sf),
    pt,mt,e3,e2,e12,e10,e11,e28,e29⟩

def searchFrame : List (Nat × Nat) :=
  [(0x1000,0x1060),(0x1260,0x1310),(0x4900,0x4990),(0x40000,0x100000),
   (0x700000,0xb80000),(0xeda000,0xf0a000),(0xf9ff30,0xfa0000)]

theorem short_frame {tree : Nat}
    (m : MemEqOutside (Lower.frame (plan (layer l) tree) 0xf9ff70) s t) :
    MemEqOutside searchFrame s t := by
  let d := plan (layer l) tree
  have limit : d.limit = 0xb80000 := if_neg (by change l.val ≠ 3; omega)
  have size := d.bounds
  change MemEqOutside (Lower.frame d _) s t at m
  intro q hq
  apply m
  simp [searchFrame,Lower.frame,Sr.UO.UB,Sr.UO.rootRange,Twins.ranges,Twins.cell,
    Sr.Packed.stateAddr,limit] at hq ⊢
  omega

def upper (pos : HTPos) (l : Fin 3) (ends : List (List Node)) :=
  upCtx (htCtx l (htTree l pos.nat) ends) (htHeight l) (l.val+1)
    (htTree (l.val+1) pos.nat) (pos.leafAt (l.val+1))

def Result (l : Fin 3) (cr : Nat) (t : MachineState) :
    Option ((VT × VT) × BitVec 256) → Prop
  | none => t.pc = outPC ∧ t.getReg .x10 = 0
  | some (pair,ans) => t.pc = 0x26d0 ∧ t.getReg .x10 = 1 ∧
      Machine.PairAt t 0x60000 (htShape l) pair ∧
      WDigs t ((decodeHWotsTarget (l.val+1) cr ans).getD []) (htL (l.val+1))

def parentAt (l : Fin 3) (pos : HTPos) (cr : Nat) :=
  Lower.parent (layer l) (htTree (l.val+1) pos.nat) (pos.leafAt (l.val+1)) cr

theorem search_run {ends : List (List Node)} (fit : p.Fits)
    (hls : CodeAt p.image 0x47f0 Winner.loadLShift) (hc : CodeAt p.image 0x48ac searchCode)
    (hp : s.pc = 0x48ac) (tag : s.getMem 0x1a040 = w l.val)
    (x5 : s.getReg .x5 = w l.val) (x7 : s.getReg .x7 = 1#64)
    (dg : Mid.DigMem s gd) (carry : s.getMem 0x1a038 = w cr) (lt : cr < htCarryT (l.val+1))
    (data : DataAt p.runtime.data (dataBase p.runtime) s)
    (roots : StagedEnds (plan (layer l) (htTree l gd.pos.nat)) s ends) :
    SimRun p.image s (fullUP (upper gd.pos l ends)
      (accU (skipOK (l.val+1)) (l.val+1) cr) (htShape l) (htHeight l))
      (37 + Lower.price (layer l)) fun t y c =>
        Sr.UO.OfferFix (parentAt l gd.pos cr) t ∧ MemEqOutside searchFrame s t ∧ t.getReg .x2 = w 0xf9ff70 ∧
        DataAt p.runtime.data (dataBase p.runtime) t ∧
        c.blocks ≤ (htShape l).lazyHard (fun _ => 1) (htHeight l) + mTop l ∧
        c.cycles + 104495 ≤ Lower.price (layer l) ∧ Result l cr t y := by
  obtain ⟨v,kv,hkv,st,pos,mem,r⟩ := search_entry hls hc hp tag x5 x7 dg carry
  have endsAt : StagedEnds (plan (layer l) (htTree l gd.pos.nat)) v ends := by
    refine ⟨roots.size,?_⟩
    intro i hi j hj
    simp only [NodeAt,mem]
    exact roots.mem i hi j hj
  have dv : DataAt p.runtime.data (dataBase p.runtime) v := fun i hi => (mem _).trans (data i hi)
  obtain ⟨_,ro,book⟩ := p.data_at fit dv
  obtain ⟨_,tables,_,clip⟩ := p.table_at fit dv
  have par : Lower.Parent v (parentAt l gd.pos cr) := ⟨r.packet,r.parent,r.value,r.metadata,rfl,ro,tables,clip⟩
  have run := Lower.msU_run_fixed (p.link fit).lower (p.disp_at fit) (p.indexSub_at fit) (p.pubSub_at fit) (Fold91.split_code (p.sgS_at fit)).1 (p.sel_at fit) pos l.isLt (parent_lt l gd.pos) lt
    r.book (book _) par endsAt r.stack (by decide) (by decide) (by decide) (by decide) (by decide) r.word
  have bound : 0xfa0000 ≤ dataBase p.runtime := by
    rw [p.image_eq]
    exact (by decide : 0xfa0000 ≤ 0xfa2660).trans
      (Link.linked (Link.conversions p.body) _ (p.data_fit fit).1 (p.data_fit fit).2).2.2.1
  refine (SimRun.steps_then st run).conseq (by omega) ?_
  rintro t y _ ⟨c,⟨fixed,fr,sp,b,cy,out⟩,_,rfl⟩ _
  have small := short_frame fr
  have dt := Sr.UO.search_data (by decide) bound (p.layout fit).2 dv fr
  refine ⟨fixed,fun q hq => (small q hq).trans (mem q),sp.trans r.stack,dt,?_,?_,?_⟩
  · simpa only [ExecCost.add,Nat.zero_add] using b
  · simp only [ExecCost.add]; omega
  · cases y with
    | none => exact out
    | some z => rcases z with ⟨pair,ans⟩; exact out

theorem digest_search (fr : MemEqOutside searchFrame s t) (dg : Mid.DigMem s gd) : Mid.DigMem t gd := by
  refine ⟨(fr _ (by decide)).trans dg.pos,fun l hl => (fr _ ?_).trans (dg.leaf l hl),
    (fr _ (by decide)).trans dg.own0,(fr _ (by decide)).trans dg.uLog,
    fun r hr => (fr _ ?_).trans (dg.leaves r hr),fun r hr => (fr _ ?_).trans (dg.owners r hr),
    fun r => (fr _ ?_).trans (dg.words r)⟩
  all_goals
    simp [searchFrame,S2795.Machine.Img.ADDR_POS,S2795.Machine.Img.ADDR_LEAVES,
      S2795.Machine.Img.ADDR_OWNERS,S2795.Machine.Img.ADDR_BGS_RK,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

def workFrame (l : Fin 3) := SFit.treeFrame l false ++ searchFrame

theorem tree_keep {top : Scheme.Top} {x : BitVec 256} {fuel : Nat} (fit : p.Fits)
    (fr : MemEqOutside (workFrame l) s t)
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos)
    (prefixAt : Retry.PrefixAt s n cache) :
    Resume.Saved p t sk msg top x fuel i j gd.pos ∧ Retry.PrefixAt t n cache := by
  have ne : l.val ≠ 3 := by omega
  have := slab_room l
  constructor
  · apply sv.keep fit
    intro q hq
    apply fr
    simp [workFrame,SFit.treeFrame,ne,searchFrame]; omega
  · apply prefixAt.keep
    intro k hk
    apply fr
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [workFrame,SFit.treeFrame,ne,searchFrame]; omega

def treeBudget (l : Fin 3) := SFit.fresh l + (37 + Lower.price (layer l))

structure Searched (p : Parts) (l : Fin 3) (gd : PairedVerify.Item) (cr : Nat)
    (s t : MachineState) (y : TreeU) (c : ExecCost) : Prop where
  stack : t.getReg .x2 = w 0xf9ff70
  frame : MemEqOutside (workFrame l) s t
  data : DataAt p.runtime.data (dataBase p.runtime) t
  digest : Mid.DigMem t gd
  saved : Trace.Recorded (layer l) (gd.pos.leafAt l) y.active t
  blocks : c.blocks ≤ freshCalls l + ((htShape l).lazyHard (fun _ => 1) (htHeight l) + mTop l)
  cycles : c.cycles + 104495 ≤ SFit.fresh l + Lower.price (layer l)
  offer : Sr.UO.OfferFix (parentAt l gd.pos cr) t
  out : Result l cr t y.top

theorem tree_run (hw : Winner.At p.image) (hf : CodeAt p.image 0x4874 freshCode)
    (hs : CodeAt p.image 0x48ac searchCode) (fit : p.Fits)
    (d : BitVec 21) (dec : decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)))
    (targetPC : Starts.pc (layer l) 56 + signExtend21 d = 0x484c)
    (hp : s.pc = Starts.pc (layer l) ∧ s.getReg .x2 = 0xfa0000) (tag : s.getMem 0x1a040 = w l.val) (inp : p.Inputs s sk msg)
    (base : s.getReg .x3 = w (dataBase p.runtime)) (tr : s.getReg .x18 = w (htTree l gd.pos.nat))
    (dg : Mid.DigMem s gd) (a : Retry.PrefixAt s j cache)
    (empty : cache.wins.lookup (l.val,htTree l gd.pos.nat) = none)
    (carry : s.getMem 0x1a038 = w cr) (lt : cr < htCarryT (l.val+1)) :
    SimRun p.image s (pairedTreeU fullUP (skSeedOf sk) l (htTree l gd.pos.nat)
      (gd.pos.leafAt l) (htTree (l.val+1) gd.pos.nat) (gd.pos.leafAt (l.val+1)) cr)
      (treeBudget l) (Searched p l gd cr s) := by
  have rows := fresh_run hw hf fit d dec targetPC hp tag inp base tr dg a empty
  unfold pairedTreeU treeBudget
  refine SimRun.bind_flat rows ?_
  rintro t y c ⟨pos,x5,x7,⟨_,cap,fr⟩,roots,saved,_,calls,blocks⟩ _
  have ne : l.val ≠ 3 := by omega
  have bounds := slab_room l
  have dig := Winner.digest_keep (t := t) dg (fun q lo hi => fr q (by
    simp [SFit.treeFrame,ne]; omega))
  have tagt : t.getMem 0x1a040 = w l.val := (fr _ (by simp [SFit.treeFrame,ne]; omega)).trans tag
  have read : t.getMem 0x1a038 = w cr := (fr _ (by simp [SFit.treeFrame,ne]; omega)).trans carry
  have data : DataAt p.runtime.data (dataBase p.runtime) t :=
    (Release.inputs fit inp (fun q hq => fr q (by simp [SFit.treeFrame,ne]; omega))).1
  refine (simMapBind (search_run fit hw.lshift hs pos tagt x5 x7 dig read lt data roots) _).conseq le_rfl ?_
  rintro u _ k ⟨pair,⟨fixed,m,sp,ro,b,cy,out⟩,rfl⟩ _
  refine ⟨sp,?_,ro,digest_search m dig,recorded_keep ?_ saved,?_,?_,fixed,out⟩
  · intro q hq
    simp only [workFrame,List.forall_mem_append] at hq
    exact (m q hq.2).trans (fr q hq.1)
  · intro q lo hi
    apply m
    simp [searchFrame]; omega
  · simp only [ExecCost.add,← blocks,calls]
    exact Nat.add_le_add_left b _
  · change c.cycles ≤ SFit.fresh l at cap
    simp only [ExecCost.add]; omega

open ShrincsGolfCandidate.S2795.Wire (wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open OracleComp OracleSpec

def payload : List (BitVec 32) := [
  0x00005537,0x90050513,0x04000593,0x04050613,0x00000293,0x00060337,
  0x04033383,0x00753823,0x04833383,0x00753c23,0x06033383,0x02753023,
  0x06833383,0x02753423]
def reread := payload ++ [0x73]

shrincs_block payloadBlock := symRun {} payload 0x1000#64 14

theorem root {v : VT} {tr : Tr} {i : Nat} (h : Fit tr v) (atV : VTAt s 0x60000 v i) :
    InMerkle v.val ∧ NodeAt s (0x60000+w (32*i)) v.val := by
  cases v <;> cases tr <;> simp only [Fit] at h <;> first | contradiction | exact ⟨h.1,atV.1⟩

theorem roots {tr : Tr} {q : VT × VT} (a : Machine.PairAt s 0x60000 tr q) :
    (InMerkle q.1.val ∧ NodeAt s 0x60040 q.1.val) ∧
    (InMerkle q.2.val ∧ NodeAt s 0x60060 q.2.val) := by
  cases tr with
  | tip => exact False.elim a.fit
  | join => exact ⟨root a.fit.1 a.left,root a.fit.2 a.right⟩

theorem payload_run {pc : Word} (hc : CodeAt im pc payload) (hp : s.pc = pc)
    {tr : Tr} {q : VT × VT} (a : Machine.PairAt s 0x60000 tr q) :
    ∃ t, Steps im s 14 14 t ∧ t.pc = pc+56 ∧ t.getReg .x5 = 0 ∧
      t.getReg .x10 = 0x4900 ∧ t.getReg .x11 = 64 ∧ t.getReg .x12 = 0x4940 ∧
      Sr.Val t 0x4910 q.1.val ∧ Sr.Val t 0x4920 q.2.val ∧
      t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside [(0x4910,0x4930)] s t := by
  obtain ⟨⟨ha,la⟩,⟨hb,lb⟩⟩ := roots a
  refine ⟨_,symRun_reloc payloadBlock rfl hc s hp trivial,
    bv_reloc_pc0 pc 56,rfl,rfl,rfl,rfl,⟨la.1,la.2.1,merkle_hiBit_zero ha⟩,
    ⟨lb.1,lb.2.1,merkle_hiBit_zero hb⟩,rfl,?_⟩
  exact SymState.memEqOutside _ _ fun kv hkv q hq => by
    have out := hq _ (List.mem_singleton.2 rfl)
    simp only [payloadBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at out

def readFrame : List (Nat × Nat) := [(0x4910,0x4930),(0x4940,0x4960)]

theorem reread_run {pc : Word} {q : VT × VT} {U : Sr.UO.Up}
    (hc : CodeAt im pc reread) (hp : s.pc = pc)
    (a : Machine.PairAt s 0x60000 (htShape l) q)
    (ok : Sr.UO.UpOK U) (fix : Sr.UO.OfferFix U s) :
    SimRun im s (hQuery (wireHWots U.y U.tree U.lf 0 q.1.val q.2.val)) 15
      fun t _ c => t.pc = pc+60 ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x10 = 0x4900 ∧ MemEqOutside readFrame s t ∧ c = ⟨15,144,1,1⟩ := by
  obtain ⟨u,st,pos,h5,h10,h11,h12,va,vb,sp,mem⟩ :=
    payload_run (split_code hc).1 hp a
  have fx := fix.placed (t := u) fun x hx => mem x (by
    simp [Sr.UO.placed,Sr.UO.UB] at hx ⊢; exact hx.1)
  have fetch := (CodeAt.fetch_at hc 14 0x73 rfl u pos).trans decode_ecall
  have valid := hashArgumentsValid_of u _ _ 1 h10 h11 h12 le_rfl (by decide)
    (by decide) (by decide) (by decide)
  have input : hashInput u = wireHWots U.y U.tree U.lf 0 q.1.val q.2.val :=
    Sr.UO.msg_input u U 0x4920 _ _ ok fx (.inr rfl) h10 h11 vb va
  refine (SimRun.steps_then st (SimRun.of_hash fetch h5 valid input)).conseq le_rfl ?_
  rintro _ ans _ ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  refine ⟨?_,(writeHash_getReg u ans _).trans sp,(writeHash_getReg u ans _).trans h10,?_,rfl⟩
  · rw [writeHash_pc,pos,BitVec.add_assoc]; rfl
  · intro x hx
    simp only [readFrame,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at hx
    refine Eq.trans ?_ (mem x (by simpa using hx.1))
    have out := hx.2
    apply writeHash_getMem_ne <;> rw [h12] <;> rintro rfl <;> revert out <;> decide

def askTop (tr lf l : Nat) (r : TreeU) : OracleComp HashSpec TreeU :=
  match r.top with
  | none => pure r
  | some (q, _) => do
    let _ ← hQuery (wireHWots (l + 1) tr lf 0 q.1.val q.2.val)
    pure r

theorem tree_again (U : WordFn) (seed : BitVec 128) (l tree opn tr lf cr : Nat) :
    pairedTreeU (againU U) seed l tree opn tr lf cr =
    pairedTreeU U seed l tree opn tr lf cr >>= askTop tr lf l := by
  simp only [pairedTreeU, againU, bind_assoc]
  refine bind_congr fun lv => bind_congr fun r => ?_
  rcases r with _ | ⟨q, a⟩
  · simp only [pure_bind, askTop]
  · simp only [pure_bind, bind_assoc, askTop, upCtx, if_true]

theorem win_at (fit : p.Fits) : CodeAt p.image 0x26d0 [p.win] := by
  have bound : 1816+p.tail.length < 2^32 := by
    have := fit.limit
    unfold MAX_PROGRAM_BYTES at this
    rw [p.length]; omega
  refine p.lift_hi ?_ (by decide)
  exact (Lower.linked p.scan p.batch Starts.bootJump p.fail p.win p.tail p.extra
    fit.space bound).2.2.2.2.2.2.1

def Exit (l : Fin 3) (cr : Nat) (next : Word) (t : MachineState) :
    Option ((VT × VT) × BitVec 256) → Prop
  | none => t.pc = outPC ∧ t.getReg .x10 = 0
  | some (pair,ans) => t.pc = next ∧ t.getReg .x10 = 0x4900 ∧
      Machine.PairAt t 0x60000 (htShape l) pair ∧
      WDigs t ((decodeHWotsTarget (l.val+1) cr ans).getD []) (htL (l.val+1))

theorem ask_run {y : TreeU} {pc : Word} (fit : p.Fits) (hc : CodeAt p.image pc reread)
    (d : BitVec 21) (dec : decodeInstruction p.win = some (.base (.JAL .x0 d)))
    (target : 0x26d0 + signExtend21 d = pc)
    (lt : cr < htCarryT (l.val+1)) (fix : Sr.UO.OfferFix (parentAt l gd.pos cr) s)
    (r : Result l cr s y.top) :
    SimRun p.image s (askTop (htTree (l.val+1) gd.pos.nat) (gd.pos.leafAt (l.val+1)) l y)
      16 fun t z c => z = y ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside readFrame s t ∧
        Exit l cr (pc+60) t z.top ∧ c.cycles ≤ 145 ∧ c.blocks ≤ 1 ∧ c.blocks = c.calls := by
  unfold askTop
  cases eq : y.top with
  | none =>
    rw [eq] at r
    refine (SimRun.of_steps_val y (Steps.refl _)).conseq (by decide) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨rfl,rfl,fun _ _ => rfl,by rw [eq]; exact r,by decide,by decide,rfl⟩
  | some z =>
    rcases z with ⟨q,ans⟩
    rw [eq] at r
    obtain ⟨pos,_,a,dig⟩ := r
    have step := Sr.UO.Retry.jump (win_at fit) d dec pos
    let u := s.setPC (0x26d0 + signExtend21 d)
    have pair : Machine.PairAt u 0x60000 (htShape l) q :=
      Release.pair (s := s) (a := 0x60000) (b := 0x60000) (by omega) (fun _ _ => rfl) a
    have ok : Sr.UO.UpOK (parentAt l gd.pos cr) :=
      Lower.parent_ok l.isLt (parent_lt l gd.pos) lt
    have work := reread_run hc (show u.pc = pc from target) pair ok (fix.placed (fun _ _ => rfl))
    refine (simMapBind (SimRun.steps_then step work) (fun _ => y)).conseq le_rfl ?_
    rintro t _ _ ⟨_,⟨_,⟨endAt,sp,x10,mem,rfl⟩,_,rfl⟩,rfl⟩ _
    refine ⟨rfl,sp,fun x hx => mem x hx,?_,by decide,by decide,rfl⟩
    rw [eq]
    refine ⟨endAt,x10,Release.pair (a := 0x60000) (b := 0x60000) (by omega) ?_ pair,?_⟩
    · intro k hk
      have max : Release.words l ≤ 8192 := by fin_cases l <;> decide
      apply mem
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp [readFrame]; omega
    · intro k hk
      have max : htL (l.val+1) ≤ 22 := by fin_cases l <;> decide
      refine (mem _ ?_).trans (dig k hk)
      simp [readFrame,S2795.Machine.Img.ADDR_WOTS_DIGS,BitVec.toNat_add,BitVec.toNat_ofNat]
      omega

structure Queried (l : Fin 3) (gd : PairedVerify.Item) (cr : Nat) (next : Word)
    (s t : MachineState) (y : TreeU) (c : ExecCost) : Prop where
  stack : t.getReg .x2 = w 0xf9ff70
  frame : MemEqOutside (workFrame l) s t
  digest : Mid.DigMem t gd
  saved : Trace.Recorded (layer l) (gd.pos.leafAt l) y.active t
  blocks : c.blocks ≤ freshCalls l + ((htShape l).lazyHard (fun _ => 1) (htHeight l) + mTop l) + 1
  cycles : c.cycles + 104350 ≤ SFit.fresh l + Lower.price (layer l)
  out : Exit l cr next t y.top

theorem again_run (hw : Winner.At p.image) (hf : CodeAt p.image 0x4874 freshCode)
    (hs : CodeAt p.image 0x48ac searchCode) {win : Word} (read : CodeAt p.image win reread)
    (off : BitVec 21) (jump : decodeInstruction p.win = some (.base (.JAL .x0 off)))
    (target : 0x26d0 + signExtend21 off = win) (fit : p.Fits)
    (d : BitVec 21) (dec : decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)))
    (targetPC : Starts.pc (layer l) 56 + signExtend21 d = 0x484c)
    (hp : s.pc = Starts.pc (layer l) ∧ s.getReg .x2 = 0xfa0000) (tag : s.getMem 0x1a040 = w l.val) (inp : p.Inputs s sk msg)
    (base : s.getReg .x3 = w (dataBase p.runtime)) (tr : s.getReg .x18 = w (htTree l gd.pos.nat))
    (dg : Mid.DigMem s gd) (a : Retry.PrefixAt s j cache)
    (empty : cache.wins.lookup (l.val,htTree l gd.pos.nat) = none)
    (carry : s.getMem 0x1a038 = w cr) (lt : cr < htCarryT (l.val+1)) :
    SimRun p.image s (pairedTreeU (againU fullUP) (skSeedOf sk) l (htTree l gd.pos.nat)
      (gd.pos.leafAt l) (htTree (l.val+1) gd.pos.nat) (gd.pos.leafAt (l.val+1)) cr)
      (treeBudget l + 16) (Queried l gd cr (win+60) s) := by
  rw [tree_again]
  refine SimRun.bind_flat (tree_run hw hf hs fit d dec targetPC hp tag inp base tr dg a empty carry lt) ?_
  intro t y c h _
  refine (ask_run (gd := gd) (y := y) fit read off jump target lt h.offer h.out).conseq le_rfl ?_
  rintro u _ k ⟨rfl,sp,mem,out,cy,b,_⟩ _
  have sub : MemEqOutside searchFrame t u := by
    intro q hq
    apply mem
    simp [searchFrame,readFrame] at hq ⊢
    omega
  refine ⟨sp.trans h.stack,?_,digest_search sub h.digest,recorded_keep ?_ h.saved,
    Nat.add_le_add h.blocks b,?_,out⟩
  · intro q hq
    exact (sub q ((List.forall_mem_append.mp hq).2)).trans (h.frame q hq)
  · intro q lo hi
    apply mem
    have := slab_room l
    simp [readFrame]; omega
  · have := h.cycles
    simp only [ExecCost.add]; omega

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.FreshRows
