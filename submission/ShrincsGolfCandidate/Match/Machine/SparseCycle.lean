-- Modified 2026-12-21 (Yukon, S4b: four runs identical in the three Row blocks (carry residue+save, setup tag/stack, the driver's carry and tree-word loads, the stage tail) become calls to one shared copy at 0x4c00; the rows are packed from 0x47ac and the image end's `setup` and `carryCode` (49 words) move into the freed words at 0x4c98; signer 21844 -> 21648 bytes; ours): `args` = `argsA` + call to `dBody` (0x4c3c) + `argsB` (`DAt`); driver 44 words; `search_entry` 19 steps; tree budget +2 (`treeBudget`, 104544/104399).
-- Modified 2026-12-21 (Yukon, S4a: the four layer drivers share one NTT front and one scatter routine (132 -> 81 words); the image's last 38 words (twins tail, walk enter/return block, twins words 0..20) move into the freed words at 0x3888, the twins check's three far branches through jumps at 0x3920; signer 21996 -> 21844 bytes; ours): layer exits at `Starts.pc l 56`; `p.length` takes `Fits.mlen`.
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18): the lower search's entry takes 2 more steps (word 106 and the top's packet set-up), so its cycle reserves are 104546 and 104401.
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, S-Wa: the signer's plain and absorbing walks merged behind one gate word; ours, after the key generator's v7)
-- Modified 2026-12-19 (Yukon, S-La: the signer's leaf chain calls rolled into one loop; ours)
-- Modified 2026-12-19 (Yukon, R-t1: shared twins check): the lower search gets `sel_at`.
-- Modified 2026-12-19 (Yukon, R-s: the top search's program copy jumps to the shared one; the paths head moves into its words; idea: Yukon K5): cycle reserves 3 lower (104548, 104403).
-- Modified 2026-12-18 (Yukon, R-p1: the grid put shares the walk's copy via an sp dispatcher)
-- R-p1: the lower search gets the dispatcher (`disp_at`) and sp 0xf9ff70 ≥ 0xf91000.
-- Modified 2026-12-18 (Yukon, R-e: one walk copy, chains block in the lower search's old walk words; idea: RKursatV, submission 9f8877ef): signer 26188 bytes, total 43841 (92 words fewer).
-- Modified 2026-12-18 (Yukon, merge M: hashsmasher420's gen-in-holes from PR 1017 (submission dff842df) on ty-perbole's PR 1016 (1faf5c68)): `win_at` lifts through `lift_hi` (its word lies above both holes). This file is the PR 1017 version, unchanged.
-- Modified 2026-12-17 (Yukon, gen in holes on PR 1008): `win_at` lifts through `lift_hi` (its word lies above the patched holes).
-- Modified 2026-12-16. Call the shared leaf initializer and relink the fresh-row loop.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Adjust address loads to the shared data layout. Relocate absolute addresses for shared width-43 tables. Select the relocated upper and lower book pointer words together. Relink three book pointers together.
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

def beginCode : List (BitVec 32) := [0x00098a13,0x00000993]
def choose : List (BitVec 32) := [0x01498663]
def plain (l : Fin 3) : List (BitVec 32) :=
  if l.val = 1 then [0x00003437,0x93c40413] else [0x00003437,0x93040413]
def call : List (BitVec 32) := [0x000400e7]
def nextRow (l : Fin 3) : List (BitVec 32) :=
  [0x00198993,if l.val = 1 then 0x3e000313 else 0x20000313,0xfe6992e3]
def row (l : Fin 3) :=
  [Winner.initCall l true] ++ (choose ++ (plain l ++ (call ++ nextRow l)))
def code (l : Fin 3) := beginCode ++ row l

theorem length (l : Fin 3) : (code l).length = 10 := by fin_cases l <;> rfl

structure At (im : Image) (pc : Word) (l : Fin 3) : Prop where
  args : CodeAt im pc [Winner.initCall l true]
  sharedInit : CodeAt im 0x4d5c Winner.helpers
  place : pc = Winner.callPC l true
  test : CodeAt im (pc+4) choose
  ordinary : CodeAt im (pc+8) (plain l)
  jump : CodeAt im (pc+16) call
  again : CodeAt im (pc+20) (nextRow l)

variable {im : Image} {pc : Word} {s t : MachineState} {l : Fin 3}
    {tree lf i n : Nat} {co : List Nat}

theorem placed (sharedInit : CodeAt im 0x4d5c Winner.helpers)
    (place : pc = Winner.callPC l true) (a : CodeAt im pc (row l)) : At im pc l := by
  obtain ⟨args,r⟩ := split_code a
  change CodeAt im (pc+4) _ at r
  obtain ⟨test,r⟩ := split_code r
  change CodeAt im (pc+4+4) _ at r
  rw [BitVec.add_assoc] at r
  obtain ⟨ordinary,r⟩ := split_code r
  have len : (plain l).length = 2 := by unfold plain; split <;> rfl
  rw [Fold91.next,len,BitVec.add_assoc] at r
  obtain ⟨jump,again⟩ := split_code r
  change CodeAt im (pc+16+4) _ at again
  rw [BitVec.add_assoc] at again
  exact ⟨args,sharedInit,place,test,ordinary,jump,again⟩

shrincs_block firstBlock := symRun {} beginCode 0x1000#64 2
shrincs_block branchBlock := symRun {} choose 0x1000#64 1
shrincs_block evenBlock := symRun {} (plain 0) 0x1000#64 2
shrincs_block oddBlock := symRun {} (plain 1) 0x1000#64 2
shrincs_block evenNext := symRun {} (nextRow 0) 0x1000#64 3
shrincs_block oddNext := symRun {} (nextRow 1) 0x1000#64 3

def target (l : Fin 3) (lf i : Nat) : Word :=
  if lf = i then Link.savedEntry (layer l) else Link.foldEntry (layer l)

theorem plain_run (hc : CodeAt im pc (plain l)) (hp : s.pc = pc) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ t.getReg .x8 = Link.foldEntry (layer l) ∧
      RegsPreserved [.x8] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  fin_cases l
  · exact ⟨_,symRun_reloc evenBlock rfl hc s hp trivial,bv_reloc_pc0 pc 8,rfl,
      SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc oddBlock rfl hc s hp trivial,bv_reloc_pc0 pc 8,rfl,
      SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc evenBlock rfl hc s hp trivial,bv_reloc_pc0 pc 8,rfl,
      SymState.regsPreserved rfl s _,fun _ => rfl⟩

theorem rows_bound (l : Fin 3) : htN l ≤ 1024 := by fin_cases l <;> decide

theorem choose_run (hc : At im pc l) (hp : s.pc = pc+4)
    (hi : i < htN l) (hl : lf < htN l) (r : s.getReg .x19 = w i)
    (a : s.getReg .x20 = w lf) (e : s.getReg .x8 = Link.savedEntry (layer l)) :
    ∃ t k, k ≤ 3 ∧ Steps im s k k t ∧ t.pc = pc+16 ∧ t.getReg .x8 = target l lf i ∧
      RegsPreserved [.x8] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have test : ∃ t, Steps im s 1 1 t ∧ t.pc = (if lf = i then pc+16 else pc+8) ∧
      RegsPreserved [] s t ∧ ∀ q, t.getMem q = s.getMem q := by
    refine ⟨_,symRun_reloc branchBlock rfl hc.test s hp trivial,?_,
      SymState.regsPreserved rfl s _,fun _ => rfl⟩
    have := rows_bound l
    have eq : w i = w lf ↔ lf = i := by
      rw [← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega),eq_comm]
    simp only [SymState.toState_pc,branchBlock.res,E.eval,CmpOp.eval,beq_iff_eq,r,a,eq]
    split
    · exact bv_reloc_off pc 4 4108 16 rfl
    · exact bv_reloc_off pc 4 4100 8 rfl
  obtain ⟨u,st,pos,reg,mem⟩ := test
  unfold target
  split_ifs at pos ⊢
  · exact ⟨_,1,by decide,st,pos,(reg _ (by decide)).trans e,reg.mono (by decide),mem⟩
  · obtain ⟨v,uv,pv,dst,regs,m⟩ := plain_run hc.ordinary pos
    exact ⟨_,3,by decide,st.trans uv,pv.trans (BitVec.add_assoc pc 8 8),dst,
      reg.trans regs (by decide) (by decide),fun q => (m q).trans (mem q)⟩

theorem invoke (hc : At im pc l) (hp : s.pc = pc+16)
    (dst : s.getReg .x8 = target l lf i) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = target l lf i ∧
      t.getReg .x1 &&& ~~~1#64 = pc+20 ∧ RegsPreserved [.x1] s t ∧
      ∀ q, t.getMem q = s.getMem q := by
  have fetch := (CodeAt.fetch_at hc.jump 0 0x000400e7 rfl s (by simpa using hp)).trans
    (show decodeInstruction 0x000400e7 = some (.base (.JALR .x1 .x8 0)) from rfl)
  let t := (s.setReg .x1 (s.pc+4)).setPC (target l lf i)
  have st : ordinaryStep s (.base (.JALR .x1 .x8 0)) = some t := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,dst,t]
    unfold target
    split <;> fin_cases l <;> rfl
  refine ⟨_,Steps.step fetch st (Steps.refl _),rfl,?_,fun k hk => setReg_regsPreserved (clob := [.x1]) (rd := .x1) (by decide) s (s.pc+4) k hk,
    fun _ => rfl⟩
  change (s.pc+4) &&& ~~~1#64 = _
  rw [hp,BitVec.add_assoc]
  apply bv_and_not_one_of_even
  have := hc.args.2.1
  rw [BitVec.toNat_add]
  change (pc.toNat+20)%2^64%2 = 0
  omega

def resume (l : Fin 3) (pc : Word) (i : Nat) := if i = htN l then pc+32 else pc

theorem advance (hc : At im pc l) (hp : s.pc = pc+20)
    (hi : i < htN l) (r : s.getReg .x19 = w i) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = resume l pc (i+1) ∧ t.getReg .x19 = w (i+1) ∧
      RegsPreserved [.x6,.x19] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have inc : s.getReg .x19 + 1#64 = w (i+1) := by rw [r,w,w,BitVec.ofNat_add]
  have eq : s.getReg .x19 + 1#64 = w (htN l) ↔ i+1 = htN l := by
    have := rows_bound l
    rw [inc,← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
  have out : (if s.getReg .x19 + 1#64 != w (htN l) then 4076#64 else 4108#64) +
      (pc+20-4096) = resume l pc (i+1) := by
    simp only [bne_iff_ne,ne_eq,eq,ite_not,resume]
    split
    · exact bv_reloc_off pc 20 4108 32 rfl
    · exact (bv_reloc_off pc 20 4076 0 rfl).trans (BitVec.add_zero _)
  fin_cases l
  · exact ⟨_,symRun_reloc evenNext rfl hc.again s hp trivial,out,inc,
      SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc oddNext rfl hc.again s hp trivial,out,inc,
      SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc evenNext rfl hc.again s hp trivial,out,inc,
      SymState.regsPreserved rfl s _,fun _ => rfl⟩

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

theorem enter (hc : At im pc l) (hp : s.pc = pc)
    (hi : i < htN l) (hl : lf < htN l) (r : Regs tree lf i s)
    (start : Winner.Input l i co s) (ro : Table l s) :
    ∃ t k, k ≤ 70 ∧ Steps im s k (k+6) t ∧ t.pc = target l lf i ∧ t.getReg .x8 = target l lf i ∧
      t.getReg .x1 &&& ~~~1#64 = pc+20 ∧ t.getReg .x2 = s.getReg .x2 ∧
      Regs tree lf i t ∧ MemEqOutside chRng s t ∧ Ready l tree i co t ∧
      Trace.Cursor (layer l) (Trace.first (layer l) i) t := by
  obtain ⟨u,j,hj,su,pu,sp,tu,iu,ku,fr,entry,g,cur⟩ :=
    Winner.shared_run (fresh := true) hc.sharedInit hc.place hc.args hp r.treeAt r.index hi start ro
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
  change Trace.offset (layer l) c + htWidth (layer l) c ≤ SFit.activeCount l at bound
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
  cycles : c.cycles = (plainCost l).cycles + 2 + (if lf = i then 4*SFit.activeCount l else 0)
  calls : c.calls = (plainCost l).calls
  blocks : c.blocks = c.calls

theorem fold_run (sites : Link.SavedAt im) (hi : i < htN l)
    (hp : s.pc = target l lf i) (mode : s.getReg .x8 = target l lf i) (g : Ready l tree i co s)
    (cur : Trace.Cursor (layer l) (Trace.first (layer l) i) s) :
    SimRun im s (htLeafM l tree i co (some lf == some i)) 28561 (Folded l lf i s) := by
  have sp := TreeT.leafSpace (l := layer l) ⟨i,hi⟩
  have up : leafDst i + 72 ≤ 0x100000 := sp.dstHi
  by_cases eq : lf = i
  · subst lf
    rw [target,if_pos rfl] at hp mode
    rw [beq_self_eq_true]
    refine (Trace.leaf_return (l := layer l) (base := Link.savedEntry (layer l)) sp hi (Trace.Compact.sites sites.bank) rfl (sites.fold _) (sites.ret _) hp mode g cur).conseq ?_ ?_
    · rw [Trace.active_charge _ l.isLt]; split <;> decide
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
    · simp only [plainCost,ExecCost.add,Nat.add_zero]
    · rw [Trace.Compact.plainPrice,leaf_charge]; split_ifs <;> rfl

structure State (l : Fin 3) (pc : Word) (tree lf i : Nat) (co : List Nat) (s : MachineState) : Prop where
  pos : s.pc = resume l pc i
  regs : Regs tree lf i s
  matrix : Matrix (layer l) co s
  table : Table l s

def unitCycles (l : Fin 3) := (plainCost l).cycles + 81

structure Turn (l : Fin 3) (pc : Word) (tree lf i : Nat) (co : List Nat)
    (s t : MachineState) (y : Leaf) (c : ExecCost) : Prop where
  state : State l pc tree lf (i+1) co t
  stack : t.getReg .x2 = s.getReg .x2
  mem : Writes l lf i s t
  roots : Roots i t y.1
  saved : if lf = i then Trace.Recorded (layer l) lf y.2 t else y.2 = []
  cycles : c.cycles ≤ unitCycles l + (if lf = i then 4*SFit.activeCount l else 0)
  calls : c.calls = (plainCost l).calls
  blocks : c.blocks = c.calls

theorem turn (sites : Link.SavedAt im) (hc : At im pc l) (hi : i < htN l)
    (hl : lf < htN l) (h : State l pc tree lf i co s) :
    SimRun im s (htLeafM l tree i co (some lf == some i)) 28634 (Turn l pc tree lf i co s) := by
  have pos := h.pos
  rw [resume,if_neg hi.ne] at pos
  obtain ⟨v,k,hk,pre,pv,mode,ra,sp,r,m,g,cur⟩ :=
    enter hc pos hi hl h.regs (h.matrix i hi) h.table
  refine SimRun.conseq (SimRun.then_steps_var (M := 3)
    (Q := Turn l pc tree lf i co s) (SimRun.steps_then pre (fold_run sites hi pv mode g cur)) ?_)
    (by omega) (fun _ _ _ a _ => a)
  rintro t y _ ⟨c,f,_,rfl⟩ _
  obtain ⟨u,last,pu,ix,reg,mem⟩ := advance hc (f.back.trans ra) hi
    ((f.regs _ (by decide)).trans r.index)
  have fr : Writes l lf i s u := by
    intro q a b d e
    exact (mem q).trans ((f.mem q a b d e).trans (m q (by simp [chRng]; omega)))
  refine ⟨3,3,u,le_rfl,last,⟨pu,⟨(reg _ (by decide)).trans
    ((f.regs _ (by decide)).trans r.treeAt),ix,(reg _ (by decide)).trans
    ((f.regs _ (by decide)).trans r.selected)⟩,fr.matrix h.matrix,fr.table h.table⟩,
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

structure Finished (l : Fin 3) (pc : Word) (lf i n : Nat)
    (s t : MachineState) (ys : List Leaf) (c : ExecCost) : Prop where
  pos : t.pc = pc+32
  stack : t.getReg .x2 = s.getReg .x2
  mem : Writes l lf i s t
  roots : ∀ j < n, Roots (i+j) t ((ys.map Prod.fst).getD j [])
  saved : if i ≤ lf then Trace.Recorded (layer l) lf (ys.flatMap Prod.snd) t
    else ys.flatMap Prod.snd = []
  cycles : c.cycles ≤ n*unitCycles l + (if i ≤ lf then 4*SFit.activeCount l else 0)
  calls : c.calls = n*(plainCost l).calls
  blocks : c.blocks = c.calls

theorem Finished.cons {u : MachineState} {y : Leaf} {ys : List Leaf} {b c : ExecCost}
    (tail : Finished l pc lf (i+1) n t u ys c) (hi : i < htN l)
    (head : Turn l pc tree lf i co s t y b) :
    Finished l pc lf i (n+1) s u (y::ys) (b.add c) := by
  refine ⟨tail.pos,tail.stack.trans head.stack,?_,?_,?_,?_,?_,?_⟩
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

theorem loop (sites : Link.SavedAt im) (hc : At im pc l) (n : Nat)
    (endAt : i+n = htN l) (hl : lf < htN l) (h : State l pc tree lf i co s) :
    SimRun im s (seqM (fun j => htLeafM l tree j co (some lf == some j)) n i)
      (n*28634) (Finished l pc lf i n s) := by
  induction n generalizing i s with
  | zero =>
    rw [seqM,Nat.zero_mul]
    refine (SimRun.of_steps_val [] (Steps.refl _)).conseq le_rfl ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    refine ⟨?_,rfl,fun _ _ _ _ _ => rfl,fun _ h => by omega,?_,Nat.zero_le _,?_,rfl⟩
    · simpa only [resume,show i = htN l by omega,if_true] using h.pos
    · rw [if_neg (by omega)]; rfl
    · rw [Nat.zero_mul]
  | succ n ih =>
    rw [seqM]
    have hi : i < htN l := by omega
    refine ((turn sites hc hi hl h).bind
      (fun t y _ ht _ => simMapBind (ih (i := i+1) (by omega) ht.state)
        (fun ys => y :: ys))).conseq (by omega) ?_
    rintro u _ k ⟨t,y,k1,k2,head,_,⟨ys,tail,rfl⟩,_,rfl⟩ _
    exact tail.cons hi head

open Sr.Packed (StagedEnds)
open Sr.Packed.Setup (plan)

theorem run (sharedInit : CodeAt im 0x4d5c Winner.helpers)
    (place : pc+8 = Winner.callPC l true) (sites : Link.SavedAt im) (hc : CodeAt im pc (code l)) (hp : s.pc = pc)
    (hl : lf < htN l) (tr : s.getReg .x18 = w tree) (leaf : s.getReg .x19 = w lf)
    (start : Matrix (layer l) co s) (ro : Table l s) :
    SimRun im s (seqM (fun j => htLeafM l tree j co (some lf == some j)) (htN l) 0)
      (2+htN l*28634) fun t ys c =>
        t.pc = pc+40 ∧ t.getReg .x2 = s.getReg .x2 ∧ Writes l lf 0 s t ∧
        StagedEnds (plan (layer l) tree) t (ys.map Prod.fst) ∧
        Trace.Recorded (layer l) lf (ys.flatMap Prod.snd) t ∧
        c.cycles ≤ 2+htN l*unitCycles l+4*SFit.activeCount l ∧
        c.calls = htN l*(plainCost l).calls ∧ c.calls = c.blocks := by
  obtain ⟨first,body⟩ := split_code hc
  change CodeAt im (pc+8) (row l) at body
  have setup : ∃ v, Steps im s 2 2 v ∧ State l (pc+8) tree lf 0 co v ∧
      v.getReg .x2 = s.getReg .x2 ∧ ∀ q, v.getMem q = s.getMem q := by
    refine ⟨_,symRun_reloc firstBlock rfl first s hp trivial,⟨?_,⟨tr,rfl,leaf⟩,?_,?_⟩,rfl,
      fun _ => rfl⟩
    · rw [resume,if_neg (by omega)]
      exact bv_reloc_pc0 pc 8
    · exact fun j hj k hk => start j hj k hk
    · exact table_keep_high ro (fun _ _ => rfl)
  obtain ⟨v,pre,h,sp,mem⟩ := setup
  refine (SimRun.steps_then pre (loop sites (placed sharedInit place body) _ (Nat.zero_add _) hl h)).conseq le_rfl ?_
  rintro t ys _ ⟨c,f,_,rfl⟩ _
  have roots (j : Nat) (hj : j < htN l) : Roots j t ((ys.map Prod.fst).getD j []) := by
    simpa only [Nat.zero_add] using f.roots j hj
  have charge := f.cycles
  rw [if_pos (Nat.zero_le _)] at charge
  refine ⟨f.pos.trans (BitVec.add_assoc pc 8 32),f.stack.trans sp,
    fun q a b d e => (f.mem q a b d e).trans (mem q),
    ⟨fun j hj => (roots j hj).1,fun j hj => (roots j hj).2⟩,?_,?_,?_,?_⟩
  · have out := f.saved
    rwa [if_pos (Nat.zero_le _)] at out
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add,Nat.zero_add,f.calls]
  · simp only [ExecCost.add,f.blocks]

def both (l : Fin 3) (hit : BitVec 32) :=
  Winner.body l 0x0100006f ++ ([hit] ++ code l)

theorem both_length (l : Fin 3) (hit : BitVec 32) : (both l hit).length = 30 := by
  rw [both,List.length_append,Winner.body_length,List.length_append,length]; rfl

theorem both_at {hit : BitVec 32} (hc : CodeAt im pc (both l hit)) :
    CodeAt im pc (Winner.body l 0x0100006f) ∧ CodeAt im (pc+76) [hit] ∧
    CodeAt im (pc+80) (code l) := by
  obtain ⟨body,r⟩ := split_code hc
  change CodeAt im (pc+76) _ at r
  obtain ⟨branch,rows⟩ := split_code r
  change CodeAt im (pc+76+4) _ at rows
  rw [BitVec.add_assoc] at rows
  exact ⟨body,branch,rows⟩

def freshCycles (l : Fin 3) :=
  Starts.cycles (layer l) + 246 + (2+htN l*unitCycles l+4*SFit.activeCount l)
def freshCalls (l : Fin 3) :=
  TreeField.prfCalls (layer l) + htN l*(plainCost l).calls

theorem costs (l : Fin 3) :
    Starts.steps (layer l)+168+(2+htN l*28634) ≤ SFit.fresh l ∧
    freshCycles l ≤ SFit.fresh l ∧
    freshCalls l = (![569491,914939,569485] : Fin 3 → Nat) l := by
  unfold freshCycles freshCalls unitCycles plainCost Trace.Compact.plainPrice
  rw [Starts.prices,leaf_charge]
  fin_cases l <;> decide +kernel

theorem frame {u : MachineState} (old : MemEqOutside Starts.frame s t)
    (fr : Writes l lf 0 t u) : MemEqOutside (SFit.treeFrame l false) s u := by
  have ne : l.val ≠ 3 := by omega
  intro q hq
  refine (fr q ?_ ?_ ?_ ?_).trans (old q ?_)
  all_goals simp [SFit.treeFrame,ne,Starts.frame,leafDst] at hq ⊢; omega

variable {p : Parts} {gd : GoodDigest} {sk : SecretKey} {msg : Message}
    {cache : PrefixCache} {j : Nat} {hit : BitVec 32}

def Miss (l : Fin 3) (tree lf : Nat) (pc : Word) (s t : MachineState)
    (y : List (List Node) × Active) (c : ExecCost) :=
  t.pc = pc+120 ∧ SFit.treePost l false s t c.cycles ∧
    StagedEnds (plan (layer l) tree) t y.1 ∧ Trace.Recorded (layer l) lf y.2 t ∧
    c.cycles ≤ freshCycles l ∧ c.calls = freshCalls l ∧ c.calls = c.blocks

theorem fresh_run (sharedInit : CodeAt p.image 0x4d5c Winner.helpers)
    (freshPC : pc+88 = Winner.callPC l true) (fit : p.Fits) (hc : CodeAt p.image pc (both l hit))
    (d : BitVec 21) (dec : decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)))
    (targetPC : Starts.pc (layer l) 56 + signExtend21 d = pc)
    (hp : s.pc = Starts.pc (layer l)) (inp : p.Inputs s sk msg)
    (base : s.getReg .x3 = w (dataBase p.runtime)) (tr : s.getReg .x18 = w (htTree l gd.pos.nat))
    (dg : DigMem s gd) (a : Retry.PrefixAt s j cache)
    (empty : cache.wins.lookup (l.val,htTree l gd.pos.nat) = none) :
    SimRun p.image s (htLeavesM (skSeedOf sk) l (htTree l gd.pos.nat) (some (gd.pos.leafAt l)))
      (SFit.fresh l) (Miss l (htTree l gd.pos.nat) (gd.pos.leafAt l) pc s) := by
  obtain ⟨body,_,rows⟩ := both_at hc
  have pre := Winner.miss_run fit body d 16 dec targetPC rfl hp inp base tr dg a empty
  unfold htLeavesM
  refine SimRun.conseq (SimRun.bind_flat (m₂ := 2+htN l*28634)
    (Q := Miss l (htTree l gd.pos.nat) (gd.pos.leafAt l) pc s) pre ?_) (costs l).1
      (fun _ _ _ a _ => a)
  rintro t co c ⟨pos,stack,key,leaf,old,mat,cy,ca,bl⟩ _
  rw [BitVec.add_assoc] at pos
  have ro : Table l t := table_keep_high (loaded (p.data_at fit inp.1).2.1 (layer l))
    fun q hq => old q (by simp [Starts.frame]; omega)
  have place : pc+80+8 = Winner.callPC l true := (BitVec.add_assoc pc 80 8).trans freshPC
  have work := run sharedInit place (p.link fit).lower.folds rows pos (Winner.leaf_lt gd.pos l) key leaf mat ro
  refine (simMapBind work _).conseq le_rfl ?_
  rintro u _ k ⟨ys,⟨last,sp,mem,ends,save,price,calls,blocks⟩,rfl⟩ _
  have charge : (c.add k).cycles ≤ freshCycles l := by
    unfold freshCycles
    simp only [ExecCost.add]; omega
  exact ⟨last.trans (BitVec.add_assoc pc 80 40),
    ⟨sp.trans stack,charge.trans (costs l).2.1,frame old mem⟩,ends,save,charge,
    by simp only [ExecCost.add,ca,calls,freshCalls],by simp only [ExecCost.add,bl,blocks]⟩


open ShrincsGolfCandidate.S2795 (TAG_H_WOTS)
open Sr.UO.Retry
variable {cr : Nat}

/-- Yukon S4b: words 6..9 of the old 16-word `args` (the carry and tree-word loads) are the shared `dBody` at 0x4c3c,
reached by `jal x1`. -/
def argsA (l : Fin 3) : List (BitVec 32) :=
  [![0x00ff31b7,0x00ff31b7,0x00ff31b7] l,![0x97018193,0xc1018193,0xfb018193] l,0x00fa0137,0xf7010113,
   0x01000eb7,![0xaf0e8e93,0xb70e8e93,0xbf0e8e93] l]
def callD (l : Fin 3) : BitVec 32 := ![0x0b0000ef,0x224000ef,0x398000ef] l
/-- The offset of `callD l` (from the call word, `args` word 6, to `dBody` at 0x4c3c). -/
def offD (l : Fin 3) : BitVec 21 := ![0x0b0#21,0x224#21,0x398#21] l
def argsB (l : Fin 3) : List (BitVec 32) :=
  [![0x01365593,0x01c65593,0x02565593] l,
   ![0x00965613,0x01365613,0x01c65613] l,![0x0f033503,0x0f833503,0x10033503] l,
   0x00c51513,![0x10450513,0x20450513,0x30450513] l,0x00003237]
def args (l : Fin 3) : List (BitVec 32) := argsA l ++ ([callD l] ++ argsB l)
def dHead : List (BitVec 32) := [0x0001a337,0x03833e03,0x00001337,0x0e033603]
def dBody : List (BitVec 32) := dHead ++ [0x00008067#32]
def search (l : Fin 3) := args l ++ [0x01020067#32]
def driver (l : Fin 3) (hit : BitVec 32) := both l hit ++ search l

theorem driver_length (l : Fin 3) (hit : BitVec 32) : (driver l hit).length = 44 := by
  rw [driver,List.length_append,both_length]; fin_cases l <;> rfl

shrincs_block argA0 := symRun {} (argsA 0) 0x1000#64 6
shrincs_block argA1 := symRun {} (argsA 1) 0x1000#64 6
shrincs_block argA2 := symRun {} (argsA 2) 0x1000#64 6
shrincs_block argB0 := symRun {} (argsB 0) 0x1000#64 6
shrincs_block argB1 := symRun {} (argsB 1) 0x1000#64 6
shrincs_block argB2 := symRun {} (argsB 2) 0x1000#64 6
shrincs_block dBlock := symRun {} dHead 0x4c3c#64 4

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

theorem args_run (hc : CodeAt im pc (args l)) (hD : CodeAt im 0x4c3c dBody)
    (place : pc+24+signExtend21 (offD l) = 0x4c3c)
    (al : (pc+24+4#64) &&& ~~~1#64 = pc+28) (hp : s.pc = pc)
    (dg : DigMem s gd) (carry : s.getMem 0x1a038 = w cr) :
    ∃ t, Steps im s 18 18 t ∧ t.pc = pc+52 ∧ t.getReg .x4 = 0x3000 ∧
      (∀ q, t.getMem q = s.getMem q) ∧ Params l gd.pos cr t := by
  have pos : s.getMem 0x10e0 = w gd.pos.nat := dg.pos
  have leaf := dg.leaf (l.val+1) (by omega)
  have bound := parent_lt l gd.pos
  have n : htN (l.val+1) ≤ 1024 := by fin_cases l <;> decide
  have hdr : (s.getMem (0x10e0 + w (8+8*(l.val+1))) <<< 12) +
      w (TAG_H_WOTS + (l.val+1)*2^8) =
      w (TAG_H_WOTS + (l.val+1)*2^8 + gd.pos.leafAt (l.val+1)*2^12) := by
    change s.getMem (0x10e0 + w (8+8*(l.val+1))) = w _ at leaf
    rw [leaf,w,w,w,bv_shl_ofNat_eq _ _ (by decide) (by omega),bv_ofNat_add,Nat.add_comm]
  have tree (k : Nat) : s.getMem 0x10e0 >>> (htBitOffset k + htHeight k) = w (htTree k gd.pos.nat) := by
    rw [pos,w,bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)]; rfl
  obtain ⟨ha,r⟩ := split_code hc
  change CodeAt im (pc+24) _ at r
  obtain ⟨hj,hb⟩ := split_code r
  change CodeAt im (pc+24+4) _ at hb
  obtain ⟨hd,hr⟩ := split_code hD
  change CodeAt im (0x4c3c+16) _ at hr
  fin_cases l
  · have sa := symRun_reloc argA0 rfl ha s hp (by simp only [Result.obligs,argA0.res,Oblig.all])
    have pa : (argA0.res.st.toState s (E.eval s argA0.res.pc + (pc - 4096#64))).pc = pc+24 := by
      rw [SymState.toState_pc]; exact bv_reloc_pc0 pc 24
    set a := argA0.res.st.toState s (E.eval s argA0.res.pc + (pc - 4096#64)) with ha'
    have fj := (CodeAt.fetch_at hj 0 (callD 0) rfl a (by rw [pa]; exact (BitVec.add_zero _).symm)).trans
      (rfl : decodeInstruction (callD 0) = some (.base (.JAL .x1 0x0b0#21)))
    have sb := Steps.of_jal_ra fj
    set b := (a.setReg .x1 (a.pc + 4#64)).setPC (a.pc + signExtend21 0x0b0#21) with hb'
    have pb : b.pc = 0x4c3c := by rw [hb']; change a.pc + signExtend21 0x0b0#21 = _; rw [pa]; exact place
    have sc := symRun_sound dBlock hd b pb (by simp only [Result.obligs,dBlock.res,Oblig.all])
    set c := dBlock.res.toState b with hc'
    have back := Steps.of_ret hr 0 rfl c (by rw [hc',Result.toState_pc]; rfl)
    have x1 : c.getReg .x1 &&& ~~~1#64 = pc+28 := by
      rw [hc',Result.toState_getReg]; change (a.pc + 4#64) &&& ~~~1#64 = _; rw [pa]; exact al
    rw [x1] at back
    set d := c.setPC (pc+28) with hd'
    have se := symRun_reloc argB0 rfl hb d (by rw [hd']; change pc+28 = pc+24+4; rw [BitVec.add_assoc]; rfl)
      (by simp only [Result.obligs,argB0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
          rw [hd',MachineState.getReg_setPC,hc',Result.toState_getReg]
          simp only [dBlock.res,RegFile.get,E.eval]; decide)
    refine ⟨_,((sa.trans sb).trans sc).trans (back.trans se),?_,rfl,fun _ => rfl,rfl,rfl,tree 0,hdr,tree 1,carry,rfl⟩
    rw [SymState.toState_pc]
    change 4096#64 + 24 + (pc + 24 + 4 - 4096#64) = _
    rw [bv_reloc_pc0]; simp only [BitVec.add_assoc]; rfl
  · have sa := symRun_reloc argA1 rfl ha s hp (by simp only [Result.obligs,argA1.res,Oblig.all])
    have pa : (argA1.res.st.toState s (E.eval s argA1.res.pc + (pc - 4096#64))).pc = pc+24 := by
      rw [SymState.toState_pc]; exact bv_reloc_pc0 pc 24
    set a := argA1.res.st.toState s (E.eval s argA1.res.pc + (pc - 4096#64)) with ha'
    have fj := (CodeAt.fetch_at hj 0 (callD 1) rfl a (by rw [pa]; exact (BitVec.add_zero _).symm)).trans
      (rfl : decodeInstruction (callD 1) = some (.base (.JAL .x1 0x224#21)))
    have sb := Steps.of_jal_ra fj
    set b := (a.setReg .x1 (a.pc + 4#64)).setPC (a.pc + signExtend21 0x224#21) with hb'
    have pb : b.pc = 0x4c3c := by rw [hb']; change a.pc + signExtend21 0x224#21 = _; rw [pa]; exact place
    have sc := symRun_sound dBlock hd b pb (by simp only [Result.obligs,dBlock.res,Oblig.all])
    set c := dBlock.res.toState b with hc'
    have back := Steps.of_ret hr 0 rfl c (by rw [hc',Result.toState_pc]; rfl)
    have x1 : c.getReg .x1 &&& ~~~1#64 = pc+28 := by
      rw [hc',Result.toState_getReg]; change (a.pc + 4#64) &&& ~~~1#64 = _; rw [pa]; exact al
    rw [x1] at back
    set d := c.setPC (pc+28) with hd'
    have se := symRun_reloc argB1 rfl hb d (by rw [hd']; change pc+28 = pc+24+4; rw [BitVec.add_assoc]; rfl)
      (by simp only [Result.obligs,argB1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
          rw [hd',MachineState.getReg_setPC,hc',Result.toState_getReg]
          simp only [dBlock.res,RegFile.get,E.eval]; decide)
    refine ⟨_,((sa.trans sb).trans sc).trans (back.trans se),?_,rfl,fun _ => rfl,rfl,rfl,tree 1,hdr,tree 2,carry,rfl⟩
    rw [SymState.toState_pc]
    change 4096#64 + 24 + (pc + 24 + 4 - 4096#64) = _
    rw [bv_reloc_pc0]; simp only [BitVec.add_assoc]; rfl
  · have sa := symRun_reloc argA2 rfl ha s hp (by simp only [Result.obligs,argA2.res,Oblig.all])
    have pa : (argA2.res.st.toState s (E.eval s argA2.res.pc + (pc - 4096#64))).pc = pc+24 := by
      rw [SymState.toState_pc]; exact bv_reloc_pc0 pc 24
    set a := argA2.res.st.toState s (E.eval s argA2.res.pc + (pc - 4096#64)) with ha'
    have fj := (CodeAt.fetch_at hj 0 (callD 2) rfl a (by rw [pa]; exact (BitVec.add_zero _).symm)).trans
      (rfl : decodeInstruction (callD 2) = some (.base (.JAL .x1 0x398#21)))
    have sb := Steps.of_jal_ra fj
    set b := (a.setReg .x1 (a.pc + 4#64)).setPC (a.pc + signExtend21 0x398#21) with hb'
    have pb : b.pc = 0x4c3c := by rw [hb']; change a.pc + signExtend21 0x398#21 = _; rw [pa]; exact place
    have sc := symRun_sound dBlock hd b pb (by simp only [Result.obligs,dBlock.res,Oblig.all])
    set c := dBlock.res.toState b with hc'
    have back := Steps.of_ret hr 0 rfl c (by rw [hc',Result.toState_pc]; rfl)
    have x1 : c.getReg .x1 &&& ~~~1#64 = pc+28 := by
      rw [hc',Result.toState_getReg]; change (a.pc + 4#64) &&& ~~~1#64 = _; rw [pa]; exact al
    rw [x1] at back
    set d := c.setPC (pc+28) with hd'
    have se := symRun_reloc argB2 rfl hb d (by rw [hd']; change pc+28 = pc+24+4; rw [BitVec.add_assoc]; rfl)
      (by simp only [Result.obligs,argB2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
          rw [hd',MachineState.getReg_setPC,hc',Result.toState_getReg]
          simp only [dBlock.res,RegFile.get,E.eval]; decide)
    refine ⟨_,((sa.trans sb).trans sc).trans (back.trans se),?_,rfl,fun _ => rfl,rfl,rfl,tree 2,hdr,tree 3,carry,rfl⟩
    rw [SymState.toState_pc]
    change 4096#64 + 24 + (pc + 24 + 4 - 4096#64) = _
    rw [bv_reloc_pc0]; simp only [BitVec.add_assoc]; rfl

/-- Yukon S4b: where `args`' call to `dBody` lands and returns. -/
structure DAt (im : Image) (pc : Word) (l : Fin 3) : Prop where
  body : CodeAt im 0x4c3c dBody
  place : pc+24+signExtend21 (offD l) = 0x4c3c
  al : (pc+24+4#64) &&& ~~~1#64 = pc+28

theorem search_entry (hc : CodeAt im pc (search l)) (hD : DAt im pc l) (hp : s.pc = pc)
    (dg : DigMem s gd) (carry : s.getMem 0x1a038 = w cr) :
    ∃ t, Steps im s 19 19 t ∧ t.pc = 0x3010 ∧
      (∀ q, t.getMem q = s.getMem q) ∧ Params l gd.pos cr t := by
  obtain ⟨arg,go⟩ := split_code hc
  obtain ⟨u,st,pos,dst,mem,r⟩ := args_run arg hD.body hD.place hD.al hp dg carry
  change CodeAt im (pc+52) _ at go
  have fetch := (CodeAt.fetch_at go 0 0x01020067 rfl u (by simpa using pos)).trans
    (show decodeInstruction 0x01020067 = some (.base (.JALR .x0 .x4 0x010)) from rfl)
  have step : ordinaryStep u (.base (.JALR .x0 .x4 0x010)) = some (u.setPC 0x3010) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12,dst]
  exact ⟨_,st.trans (Steps.step fetch step (Steps.refl _)),rfl,mem,
    r.book,r.stack,r.word,r.packet,r.parent,r.value,r.metadata⟩

def searchFrame : List (Nat × Nat) :=
  [(0x1000,0x1060),(0x1260,0x1310),(0x4900,0x4990),(0x40000,0x100000),
   (0x700000,0xb80000),(0xeda000,0xf0a000),(0xf9ff40,0xfa0000)]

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
    (hc : CodeAt p.image pc (search l)) (hD : DAt p.image pc l) (hp : s.pc = pc)
    (dg : DigMem s gd) (carry : s.getMem 0x1a038 = w cr) (lt : cr < htCarryT (l.val+1))
    (data : DataAt p.runtime.data (dataBase p.runtime) s)
    (roots : StagedEnds (plan (layer l) (htTree l gd.pos.nat)) s ends) :
    SimRun p.image s (fullUP (upper gd.pos l ends)
      (accU (skipOK (l.val+1)) (l.val+1) cr) (htShape l) (htHeight l))
      (19 + Lower.price (layer l)) fun t y c =>
        Sr.UO.OfferFix (parentAt l gd.pos cr) t ∧ MemEqOutside searchFrame s t ∧ t.getReg .x2 = w 0xf9ff70 ∧
        DataAt p.runtime.data (dataBase p.runtime) t ∧
        c.blocks ≤ (htShape l).lazyHard (fun _ => 1) (htHeight l) + mTop l ∧
        c.cycles + 104544 ≤ Lower.price (layer l) ∧ Result l cr t y := by
  obtain ⟨v,st,pos,mem,r⟩ := search_entry hc hD hp dg carry
  have endsAt : StagedEnds (plan (layer l) (htTree l gd.pos.nat)) v ends := by
    refine ⟨roots.size,?_⟩
    intro i hi j hj
    simp only [NodeAt,mem]
    exact roots.mem i hi j hj
  have dv : DataAt p.runtime.data (dataBase p.runtime) v := fun i hi => (mem _).trans (data i hi)
  obtain ⟨_,ro,book⟩ := p.data_at fit dv
  have par : Lower.Parent v (parentAt l gd.pos cr) := ⟨r.packet,r.parent,r.value,r.metadata,rfl,ro⟩
  have run := Lower.msU_run_fixed (p.link fit).lower (p.disp_at fit) (p.sel_at fit) pos l.isLt (parent_lt l gd.pos) lt
    r.book (book _) par endsAt r.stack (by decide) (by decide) (by decide) (by decide) (by decide) r.word
  have bound : 0xfa0000 ≤ dataBase p.runtime := by
    rw [p.image_eq]
    exact (by decide : 0xfa0000 ≤ 0xfa2660).trans
      (Link.linked (Link.conversions p.body) _ (p.data_fit fit).1 (p.data_fit fit).2).2.2.1
  refine (SimRun.steps_then st run).conseq le_rfl ?_
  rintro t y _ ⟨c,⟨fixed,fr,sp,b,cy,out⟩,_,rfl⟩ _
  have small := short_frame fr
  have dt := Sr.UO.search_data (by decide) bound (p.layout fit).2 dv fr
  refine ⟨fixed,fun q hq => (small q hq).trans (mem q),sp.trans r.stack,dt,?_,?_,?_⟩
  · simpa only [ExecCost.add,Nat.zero_add] using b
  · simp only [ExecCost.add]; omega
  · cases y with
    | none => exact out
    | some z => rcases z with ⟨pair,ans⟩; exact out

theorem driver_at (hc : CodeAt im pc (driver l hit)) :
    CodeAt im pc (both l hit) ∧ CodeAt im (pc+120) (search l) := by
  obtain ⟨a,b⟩ := split_code hc
  rw [Fold91.next,both_length] at b
  exact ⟨a,b⟩

theorem digest_search (fr : MemEqOutside searchFrame s t) (dg : DigMem s gd) : DigMem t gd := by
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

def treeBudget (l : Fin 3) := SFit.fresh l + (19 + Lower.price (layer l))

structure Searched (p : Parts) (l : Fin 3) (gd : GoodDigest) (cr : Nat)
    (s t : MachineState) (y : TreeU) (c : ExecCost) : Prop where
  stack : t.getReg .x2 = w 0xf9ff70
  frame : MemEqOutside (workFrame l) s t
  data : DataAt p.runtime.data (dataBase p.runtime) t
  digest : DigMem t gd
  saved : Trace.Recorded (layer l) (gd.pos.leafAt l) y.active t
  blocks : c.blocks ≤ freshCalls l + ((htShape l).lazyHard (fun _ => 1) (htHeight l) + mTop l)
  cycles : c.cycles + 104544 ≤ SFit.fresh l + Lower.price (layer l)
  offer : Sr.UO.OfferFix (parentAt l gd.pos cr) t
  out : Result l cr t y.top

theorem tree_run (sharedInit : CodeAt p.image 0x4d5c Winner.helpers)
    (freshPC : pc+88 = Winner.callPC l true) (fit : p.Fits) (hc : CodeAt p.image pc (driver l hit))
    (hD : DAt p.image (pc+120) l) (d : BitVec 21) (dec : decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)))
    (targetPC : Starts.pc (layer l) 56 + signExtend21 d = pc)
    (hp : s.pc = Starts.pc (layer l)) (inp : p.Inputs s sk msg)
    (base : s.getReg .x3 = w (dataBase p.runtime)) (tr : s.getReg .x18 = w (htTree l gd.pos.nat))
    (dg : DigMem s gd) (a : Retry.PrefixAt s j cache)
    (empty : cache.wins.lookup (l.val,htTree l gd.pos.nat) = none)
    (carry : s.getMem 0x1a038 = w cr) (lt : cr < htCarryT (l.val+1)) :
    SimRun p.image s (htTreeU fullUP (skSeedOf sk) l (htTree l gd.pos.nat)
      (gd.pos.leafAt l) (htTree (l.val+1) gd.pos.nat) (gd.pos.leafAt (l.val+1)) cr)
      (treeBudget l) (Searched p l gd cr s) := by
  obtain ⟨bothAt,searchAt⟩ := driver_at hc
  have rows := fresh_run sharedInit freshPC fit bothAt d dec targetPC hp inp base tr dg a empty
  unfold htTreeU treeBudget
  refine SimRun.bind_flat rows ?_
  rintro t y c ⟨pos,⟨_,cap,fr⟩,roots,saved,_,calls,blocks⟩ _
  have ne : l.val ≠ 3 := by omega
  have bounds := slab_room l
  have dig := Winner.digest_keep (t := t) dg (fun q lo hi => fr q (by
    simp [SFit.treeFrame,ne]; omega))
  have read : t.getMem 0x1a038 = w cr := by
    refine (fr _ ?_).trans carry
    simp [SFit.treeFrame,ne]; omega
  have data : DataAt p.runtime.data (dataBase p.runtime) t :=
    (Release.inputs fit inp (fun q hq => fr q (by simp [SFit.treeFrame,ne]; omega))).1
  refine (simMapBind (search_run fit searchAt hD pos dig read lt data roots) _).conseq le_rfl ?_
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

theorem payload_run (hc : CodeAt im pc payload) (hp : s.pc = pc)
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

theorem reread_run {q : VT × VT} {U : Sr.UO.Up}
    (hc : CodeAt im pc reread) (hp : s.pc = pc)
    (a : Machine.PairAt s 0x60000 (htShape l) q)
    (ok : Sr.UO.UpOK U) (fix : Sr.UO.OfferFix U s) :
    SimRun im s (hQuery (wireHWots U.y U.tree U.lf 0 q.1.val q.2.val)) 15
      fun t _ c => t.pc = pc+60 ∧ t.getReg .x2 = s.getReg .x2 ∧
        MemEqOutside readFrame s t ∧ c = ⟨15,144,1,1⟩ := by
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
  refine ⟨?_,(writeHash_getReg u ans _).trans sp,?_,rfl⟩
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
    htTreeU (againU U) seed l tree opn tr lf cr =
    htTreeU U seed l tree opn tr lf cr >>= askTop tr lf l := by
  simp only [htTreeU, againU, bind_assoc]
  refine bind_congr fun lv => bind_congr fun r => ?_
  rcases r with _ | ⟨q, a⟩
  · simp only [pure_bind, askTop]
  · simp only [pure_bind, bind_assoc, askTop, upCtx, if_true]

theorem win_at (fit : p.Fits) : CodeAt p.image 0x26d0 [p.win] := by
  have bound : 1816+p.tail.length < 2^32 := by
    have := fit.limit
    unfold MAX_PROGRAM_BYTES at this
    rw [p.length fit.mlen]; omega
  refine p.lift_hi ?_ (by decide)
  exact (Lower.linked p.scan p.batch Starts.bootJump p.fail p.win p.tail p.extra
    fit.space bound).2.2.2.2.2.2.1

def Exit (l : Fin 3) (cr : Nat) (next : Word) (t : MachineState) :
    Option ((VT × VT) × BitVec 256) → Prop
  | none => t.pc = outPC ∧ t.getReg .x10 = 0
  | some (pair,ans) => t.pc = next ∧ Machine.PairAt t 0x60000 (htShape l) pair ∧
      WDigs t ((decodeHWotsTarget (l.val+1) cr ans).getD []) (htL (l.val+1))

theorem ask_run {y : TreeU} (fit : p.Fits) (hc : CodeAt p.image pc reread)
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
    rintro t _ _ ⟨_,⟨_,⟨endAt,sp,mem,rfl⟩,_,rfl⟩,rfl⟩ _
    refine ⟨rfl,sp,fun x hx => mem x hx,?_,by decide,by decide,rfl⟩
    rw [eq]
    refine ⟨endAt,Release.pair (a := 0x60000) (b := 0x60000) (by omega) ?_ pair,?_⟩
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

structure Queried (l : Fin 3) (gd : GoodDigest) (cr : Nat) (next : Word)
    (s t : MachineState) (y : TreeU) (c : ExecCost) : Prop where
  stack : t.getReg .x2 = w 0xf9ff70
  frame : MemEqOutside (workFrame l) s t
  digest : DigMem t gd
  saved : Trace.Recorded (layer l) (gd.pos.leafAt l) y.active t
  blocks : c.blocks ≤ freshCalls l + ((htShape l).lazyHard (fun _ => 1) (htHeight l) + mTop l) + 1
  cycles : c.cycles + 104399 ≤ SFit.fresh l + Lower.price (layer l)
  out : Exit l cr next t y.top

theorem again_run (sharedInit : CodeAt p.image 0x4d5c Winner.helpers)
    (freshPC : pc+88 = Winner.callPC l true) {win : Word} (read : CodeAt p.image win reread)
    (off : BitVec 21) (jump : decodeInstruction p.win = some (.base (.JAL .x0 off)))
    (target : 0x26d0 + signExtend21 off = win)
    (fit : p.Fits) (hc : CodeAt p.image pc (driver l hit)) (hD : DAt p.image (pc+120) l)
    (d : BitVec 21) (dec : decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)))
    (targetPC : Starts.pc (layer l) 56 + signExtend21 d = pc)
    (hp : s.pc = Starts.pc (layer l)) (inp : p.Inputs s sk msg)
    (base : s.getReg .x3 = w (dataBase p.runtime)) (tr : s.getReg .x18 = w (htTree l gd.pos.nat))
    (dg : DigMem s gd) (a : Retry.PrefixAt s j cache)
    (empty : cache.wins.lookup (l.val,htTree l gd.pos.nat) = none)
    (carry : s.getMem 0x1a038 = w cr) (lt : cr < htCarryT (l.val+1)) :
    SimRun p.image s (htTreeU (againU fullUP) (skSeedOf sk) l (htTree l gd.pos.nat)
      (gd.pos.leafAt l) (htTree (l.val+1) gd.pos.nat) (gd.pos.leafAt (l.val+1)) cr)
      (treeBudget l + 16) (Queried l gd cr (win+60) s) := by
  rw [tree_again]
  refine SimRun.bind_flat (tree_run sharedInit freshPC fit hc hD d dec targetPC hp inp base tr dg a empty carry lt) ?_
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
