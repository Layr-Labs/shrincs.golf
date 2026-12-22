-- Modified 2026-12-21 (Yukon, P5f / S-ROW-STAGE harvest: Row.body 110w holes filled with remaining ownerCode and prepareCode tail; ours)
-- Modified 2026-12-21 (Yukon, P5a / S-MOD-SELECT + S-TWINS-16W: shared 20w/13w modular slot indexer and 16w twins unpack; ownerCode tail relocated into freed holes; ours)
-- Modified 2026-12-21 (Yukon, P5b / S-ROW-STAGE: shared Store.stage lookup/fresh and Carry code inside Row.body; ours)
-- Modified 2026-12-21 (Yukon, P4b / S-FOLD-BANK + S-PREP-C1-ADD: shared Compact.bank walk loops and RvsPrepare bRLBody calling CODE_hout_node_c1; ownerCode tail relocated into freed holes; ours)
-- Modified 2026-12-21 (Yukon, P2: S4a + S4b merge; idea: RKursatV, submission 89350212): `Starts.pc (layer l) 56`.
-- Modified 2026-12-21 (Yukon, P2b / S4b: shared stage-row runs R/S/D/A; setup and carryCode moved into Row.body; idea: RKursatV, submission 89350212)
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
def choose : List (BitVec 32) := [0x01498463]
def plain : List (BitVec 32) := [0xfe840413]
def call : List (BitVec 32) := [0x000400e7]
def nextRow : List (BitVec 32) :=
  [0x00198993,0x20000313,0x00447393,0x00038463,0x3e000313,0xfc699ee3]
def row : List (BitVec 32) :=
  [0x37c000ef#32] ++ (choose ++ (plain ++ (call ++ nextRow)))
def stageMiss : List (BitVec 32) := beginCode ++ (row ++ [0x00018067#32])

theorem stageMiss_length : stageMiss.length = 13 := rfl

structure At (im : Image) : Prop where
  args : CodeAt im 0x49f8 [0x37c000ef#32]
  sharedInit : CodeAt im 0x4d74 Winner.helpers
  test : CodeAt im 0x49fc choose
  ordinary : CodeAt im 0x4a00 plain
  jump : CodeAt im 0x4a04 call
  again : CodeAt im 0x4a08 nextRow

variable {im : Image} {pc : Word} {s t : MachineState} {l : Fin 3}
    {tree lf i n : Nat} {co : List Nat}

theorem placed (sharedInit : CodeAt im 0x4d74 Winner.helpers)
    (a : CodeAt im 0x49f8 row) : At im := by
  obtain ⟨args,r⟩ := split_code a
  change CodeAt im 0x49fc _ at r
  obtain ⟨test,r⟩ := split_code r
  change CodeAt im 0x4a00 _ at r
  obtain ⟨ordinary,r⟩ := split_code r
  change CodeAt im 0x4a04 _ at r
  obtain ⟨jump,again⟩ := split_code r
  change CodeAt im 0x4a08 _ at again
  exact ⟨args,sharedInit,test,ordinary,jump,again⟩

shrincs_block firstBlock := symRun {} beginCode 0x1000#64 2
shrincs_block branchBlock := symRun {} choose 0x1000#64 1
shrincs_block plainBlock := symRun {} plain 0x1000#64 1
shrincs_block advPre := symRun {} (nextRow.take 4) 0x1000#64 4
shrincs_block advOdd := symRun {} [0x3e000313#32] 0x1000#64 1
shrincs_block advCmp := symRun {} [0xfc699ee3#32] 0x1000#64 1

def target (l : Fin 3) (lf i : Nat) : Word :=
  if lf = i then Link.savedEntry (layer l) else Link.foldEntry (layer l)

theorem plain_run (hc : CodeAt im pc plain) (hp : s.pc = pc)
    (e : s.getReg .x8 = Link.savedEntry (layer l)) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+4 ∧ t.getReg .x8 = Link.foldEntry (layer l) ∧
      RegsPreserved [.x8] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  refine ⟨_,symRun_reloc plainBlock rfl hc s hp trivial,bv_reloc_pc0 pc 4,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  simp only [SymState.toState_getReg,plainBlock.res,RegFile.get,E.eval,BinOp.eval,e]
  fin_cases l <;> rfl

theorem rows_bound (l : Fin 3) : htN l ≤ 1024 := by fin_cases l <;> decide

theorem choose_run (hc : At im) (hp : s.pc = 0x49fc)
    (hi : i < htN l) (hl : lf < htN l) (r : s.getReg .x19 = w i)
    (a : s.getReg .x20 = w lf) (e : s.getReg .x8 = Link.savedEntry (layer l)) :
    ∃ t k, k ≤ 2 ∧ Steps im s k k t ∧ t.pc = 0x4a04 ∧ t.getReg .x8 = target l lf i ∧
      RegsPreserved [.x8] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have test : ∃ t, Steps im s 1 1 t ∧ t.pc = (if lf = i then 0x4a04 else 0x4a00) ∧
      RegsPreserved [] s t ∧ ∀ q, t.getMem q = s.getMem q := by
    refine ⟨_,symRun_reloc branchBlock rfl hc.test s hp trivial,?_,
      SymState.regsPreserved rfl s _,fun _ => rfl⟩
    have := rows_bound l
    have eq : w i = w lf ↔ lf = i := by
      rw [← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega),eq_comm]
    simp only [SymState.toState_pc,branchBlock.res,E.eval,CmpOp.eval,beq_iff_eq,r,a,eq]
    split <;> rfl
  obtain ⟨u,st,pos,reg,mem⟩ := test
  unfold target
  split_ifs at pos ⊢
  · exact ⟨_,1,by decide,st,pos,(reg _ (by decide)).trans e,reg.mono (by decide),mem⟩
  · obtain ⟨v,uv,pv,dst,regs,m⟩ := plain_run (l := l) hc.ordinary pos ((reg _ (by decide)).trans e)
    exact ⟨_,2,by decide,st.trans uv,pv,dst,
      reg.trans regs (by decide) (by decide),fun q => (m q).trans (mem q)⟩

theorem invoke (hc : At im) (hp : s.pc = 0x4a04)
    (dst : s.getReg .x8 = target l lf i) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = target l lf i ∧
      t.getReg .x1 &&& ~~~1#64 = 0x4a08 ∧ RegsPreserved [.x1] s t ∧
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
  rw [hp]; rfl

def resume (l : Fin 3) (i : Nat) : Word := if i = htN l then 0x4a20 else 0x49f8

theorem advance (hc : At im) (hp : s.pc = 0x4a08)
    (hi : i < htN l) (r : s.getReg .x19 = w i) (hx8 : s.getReg .x8 = target l lf i) :
    ∃ t k, k ≤ 6 ∧ Steps im s k k t ∧ t.pc = resume l (i+1) ∧ t.getReg .x19 = w (i+1) ∧
      RegsPreserved [.x6,.x7,.x19] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have inc : s.getReg .x19 + 1#64 = w (i+1) := by rw [r,w,w,BitVec.ofNat_add]
  have bit4 : s.getReg .x8 &&& 4#64 = if l.val = 1 then 4#64 else 0#64 := by
    rw [hx8]; unfold target; split <;> fin_cases l <;> rfl
  have cPre : CodeAt im 0x4a08 (nextRow.take 4) := CodeAt.sub hc.again 0 4 (by decide)
  have cOdd : CodeAt im 0x4a18 [0x3e000313#32] := CodeAt.sub hc.again 4 1 (by decide)
  have cCmp : CodeAt im 0x4a1c [0xfc699ee3#32] := CodeAt.sub hc.again 5 1 (by decide)
  have sPre := symRun_reloc advPre rfl cPre s hp trivial
  let u := advPre.res.st.toState s (advPre.res.pc.eval s + (0x4a08#64 - 0x1000#64))
  have ru : RegsPreserved [.x6,.x7,.x19] s u := SymState.regsPreserved rfl s _
  have u19 : u.getReg .x19 = w (i+1) := inc
  have u6 : u.getReg .x6 = 512#64 := rfl
  have eq : w (i+1) = w (htN l) ↔ i+1 = htN l := by
    have := rows_bound l
    rw [← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
  fin_cases l
  · have pu : u.pc = 0x4a1c := by
      simp [u,SymState.toState_pc,advPre.res,E.eval,BinOp.eval,CmpOp.eval,bit4]
    have sCmp := symRun_reloc advCmp rfl cCmp u pu trivial
    let v := advCmp.res.st.toState u (advCmp.res.pc.eval u + (0x4a1c#64 - 0x1000#64))
    refine ⟨v,5,by decide,sPre.trans sCmp,?_,u19,
      ru.trans (SymState.regsPreserved (clob := [.x6,.x7,.x19]) rfl u _) (by decide) (by decide),fun _ => rfl⟩
    simp only [v,SymState.toState_pc,advCmp.res,E.eval,CmpOp.eval,u19,u6,bne_iff_ne,ne_eq,ite_not,resume]
    dsimp only at eq; rw [show (512#64 : Word) = w (htN 0) from rfl]; simp only [eq]; split <;> rfl
  · have pu : u.pc = 0x4a18 := by
      simp [u,SymState.toState_pc,advPre.res,E.eval,BinOp.eval,CmpOp.eval,bit4]
    have sOdd := symRun_reloc advOdd rfl cOdd u pu trivial
    let u1 := advOdd.res.st.toState u (advOdd.res.pc.eval u + (0x4a18#64 - 0x1000#64))
    have ru1 : RegsPreserved [.x6,.x7,.x19] s u1 :=
      ru.trans (SymState.regsPreserved (clob := [.x6,.x7,.x19]) rfl u _) (by decide) (by decide)
    have sCmp := symRun_reloc advCmp rfl cCmp u1 rfl trivial
    let v := advCmp.res.st.toState u1 (advCmp.res.pc.eval u1 + (0x4a1c#64 - 0x1000#64))
    refine ⟨v,6,by decide,(sPre.trans sOdd).trans sCmp,?_,u19,
      ru1.trans (SymState.regsPreserved (clob := [.x6,.x7,.x19]) rfl u1 _) (by decide) (by decide),fun _ => rfl⟩
    simp only [v,SymState.toState_pc,advCmp.res,E.eval,CmpOp.eval,show u1.getReg .x19 = w (i+1) from u19,
      show u1.getReg .x6 = 992#64 from rfl,bne_iff_ne,ne_eq,ite_not,resume]
    dsimp only at eq; rw [show (992#64 : Word) = w (htN 1) from rfl]; simp only [eq]; split <;> rfl
  · have pu : u.pc = 0x4a1c := by
      simp [u,SymState.toState_pc,advPre.res,E.eval,BinOp.eval,CmpOp.eval,bit4]
    have sCmp := symRun_reloc advCmp rfl cCmp u pu trivial
    let v := advCmp.res.st.toState u (advCmp.res.pc.eval u + (0x4a1c#64 - 0x1000#64))
    refine ⟨v,5,by decide,sPre.trans sCmp,?_,u19,
      ru.trans (SymState.regsPreserved (clob := [.x6,.x7,.x19]) rfl u _) (by decide) (by decide),fun _ => rfl⟩
    simp only [v,SymState.toState_pc,advCmp.res,E.eval,CmpOp.eval,u19,u6,bne_iff_ne,ne_eq,ite_not,resume]
    dsimp only at eq; rw [show (512#64 : Word) = w (htN 2) from rfl]; simp only [eq]; split <;> rfl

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

structure Regs (l : Fin 3) (retPC : Word) (tree lf i : Nat) (s : MachineState) : Prop where
  treeAt : s.getReg .x18 = w tree
  index : s.getReg .x19 = w i
  selected : s.getReg .x20 = w lf
  layerReg : (s.getReg .x24 >>> 12) &&& 3#64 = w l.val
  retReg : s.getReg .x3 = retPC

theorem layer_bits (l : Fin 3) {i : Nat} (_hi : i < 1024) :
    (((w l.val <<< 12) ||| (w i <<< 16)) >>> 12) &&& 3#64 = w l.val := by
  apply BitVec.eq_of_getLsbD_eq
  intro k _hklt
  by_cases hk : k < 2
  · have hk1 : k = 0 ∨ k = 1 := by omega
    rcases hk1 with rfl | rfl <;> (fin_cases l <;> simp [w])
  · simp only [BitVec.getLsbD_and,w,BitVec.getLsbD_ofNat]
    have h4 : 4 ≤ 2 ^ k := by
      simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ k by omega)
    have h3 : Nat.testBit 3 k = false := Nat.testBit_lt_two_pow (by omega)
    have hl : Nat.testBit l.val k = false := Nat.testBit_lt_two_pow (by have := l.isLt; omega)
    simp [h3,hl]

def Table (l : Fin 3) (s : MachineState) :=
  DataAt (paddedFoldTable (row91 (layer l))) (tabBase (layer l)) s

theorem enter {retPC : Word} (hc : At im) (hp : s.pc = 0x49f8)
    (hi : i < htN l) (hl : lf < htN l) (r : Regs l retPC tree lf i s)
    (start : Winner.Input l i co s) (ro : Table l s) :
    ∃ t k, k ≤ 75 ∧ Steps im s k (k+6) t ∧ t.pc = target l lf i ∧ t.getReg .x8 = target l lf i ∧
      t.getReg .x1 &&& ~~~1#64 = 0x4a08 ∧ t.getReg .x2 = s.getReg .x2 ∧
      Regs l retPC tree lf i t ∧ MemEqOutside chRng s t ∧ Ready l tree i co t ∧
      Trace.Cursor (layer l) (Trace.first (layer l) i) t := by
  obtain ⟨u,j,hj,su,pu,sp,u3,tu,iu,ku,fr,entry,g,cur⟩ :=
    Winner.shared_run hc.sharedInit hc.args
      (show decodeInstruction 0x37c000ef#32 = some (.base (.JAL .x1 0x37c)) from rfl)
      rfl rfl hp r.treeAt r.index r.layerReg hi start ro
  have ix := iu.trans r.index
  have key := ku.trans r.selected
  have hb := rows_bound l
  have u24 : (u.getReg .x24 >>> 12) &&& 3#64 = w l.val := by
    rw [g.x24]; exact layer_bits l (by omega)
  obtain ⟨b,k,bound,ub,pb,e,reg,mem⟩ := choose_run (l := l) hc pu hi hl ix key entry
  obtain ⟨t,bt,pt,ra,regs,mm⟩ := invoke hc pb e
  have keep : RegsPreserved [.x1,.x8] u t := reg.trans regs (by decide) (by decide)
  have same (q) := (mm q).trans (mem q)
  have run := (su.trans ub).trans bt
  rw [show j+6+k+1 = j+k+1+6 by omega] at run
  refine ⟨_,_,by omega,run,pt,(regs .x8 (by decide)).trans e,ra,(keep _ (by decide)).trans sp,
    ⟨(keep _ (by decide)).trans (tu.trans r.treeAt),(keep _ (by decide)).trans ix,
      (keep _ (by decide)).trans key,by rw [keep .x24 (by decide)]; exact u24,
      (keep _ (by decide)).trans (u3.trans r.retReg)⟩,
    fun q hq => (same q).trans (fr q hq),ready_keep g keep same,?_⟩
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
  cycles : c.cycles = (plainCost l).cycles + 2 + (if lf = i then 5*SFit.activeCount l else 0)
  calls : c.calls = (plainCost l).calls
  blocks : c.blocks = c.calls

theorem fold_run (sites : Link.SavedAt im) (hi : i < htN l)
    (hp : s.pc = target l lf i) (mode : s.getReg .x8 = target l lf i) (g : Ready l tree i co s)
    (cur : Trace.Cursor (layer l) (Trace.first (layer l) i) s) :
    SimRun im s (htLeafM l tree i co (some lf == some i)) 31918 (Folded l lf i s) := by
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

structure State (l : Fin 3) (retPC : Word) (tree lf i : Nat) (co : List Nat) (s : MachineState) : Prop where
  pos : s.pc = resume l i
  regs : Regs l retPC tree lf i s
  matrix : Matrix (layer l) co s
  table : Table l s

def unitCycles (l : Fin 3) := (plainCost l).cycles + 89

structure Turn (l : Fin 3) (retPC : Word) (tree lf i : Nat) (co : List Nat)
    (s t : MachineState) (y : Leaf) (c : ExecCost) : Prop where
  state : State l retPC tree lf (i+1) co t
  stack : t.getReg .x2 = s.getReg .x2
  mem : Writes l lf i s t
  roots : Roots i t y.1
  saved : if lf = i then Trace.Recorded (layer l) lf y.2 t else y.2 = []
  cycles : c.cycles ≤ unitCycles l + (if lf = i then 5*SFit.activeCount l else 0)
  calls : c.calls = (plainCost l).calls
  blocks : c.blocks = c.calls

theorem turn {retPC : Word} (sites : Link.SavedAt im) (hc : At im) (hi : i < htN l)
    (hl : lf < htN l) (h : State l retPC tree lf i co s) :
    SimRun im s (htLeafM l tree i co (some lf == some i)) 32000 (Turn l retPC tree lf i co s) := by
  have pos := h.pos
  rw [resume,if_neg hi.ne] at pos
  obtain ⟨v,k,hk,pre,pv,mode,ra,sp,r,m,g,cur⟩ :=
    enter hc pos hi hl h.regs (h.matrix i hi) h.table
  refine SimRun.conseq (SimRun.then_steps_var (M := 6)
    (Q := Turn l retPC tree lf i co s) (SimRun.steps_then pre (fold_run sites hi pv mode g cur)) ?_)
    (by omega) (fun _ _ _ a _ => a)
  rintro t y _ ⟨c,f,_,rfl⟩ _
  obtain ⟨u,ka,hka,last,pu,ix,reg,mem⟩ := advance (l := l) (lf := lf) hc (f.back.trans ra) hi
    ((f.regs _ (by decide)).trans r.index) ((f.regs _ (by decide)).trans mode)
  have fr : Writes l lf i s u := by
    intro q a b d e
    exact (mem q).trans ((f.mem q a b d e).trans (m q (by simp [chRng]; omega)))
  refine ⟨ka,ka,u,hka,last,⟨pu,⟨(reg _ (by decide)).trans
    ((f.regs _ (by decide)).trans r.treeAt),ix,(reg _ (by decide)).trans
    ((f.regs _ (by decide)).trans r.selected),
    by rw [reg .x24 (by decide),f.regs .x24 (by decide)]; exact r.layerReg,
    (reg _ (by decide)).trans ((f.regs _ (by decide)).trans r.retReg)⟩,
    fr.matrix h.matrix,fr.table h.table⟩,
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

structure Finished (l : Fin 3) (retPC : Word) (lf i n : Nat)
    (s t : MachineState) (ys : List Leaf) (c : ExecCost) : Prop where
  pos : t.pc = 0x4a20
  retReg : t.getReg .x3 = retPC
  stack : t.getReg .x2 = s.getReg .x2
  mem : Writes l lf i s t
  roots : ∀ j < n, Roots (i+j) t ((ys.map Prod.fst).getD j [])
  saved : if i ≤ lf then Trace.Recorded (layer l) lf (ys.flatMap Prod.snd) t
    else ys.flatMap Prod.snd = []
  cycles : c.cycles ≤ n*unitCycles l + (if i ≤ lf then 5*SFit.activeCount l else 0)
  calls : c.calls = n*(plainCost l).calls
  blocks : c.blocks = c.calls

theorem Finished.cons {retPC : Word} {u : MachineState} {y : Leaf} {ys : List Leaf} {b c : ExecCost}
    (tail : Finished l retPC lf (i+1) n t u ys c) (hi : i < htN l)
    (head : Turn l retPC tree lf i co s t y b) :
    Finished l retPC lf i (n+1) s u (y::ys) (b.add c) := by
  refine ⟨tail.pos,tail.retReg,tail.stack.trans head.stack,?_,?_,?_,?_,?_,?_⟩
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

theorem loop {retPC : Word} (sites : Link.SavedAt im) (hc : At im) (n : Nat)
    (endAt : i+n = htN l) (hl : lf < htN l) (h : State l retPC tree lf i co s) :
    SimRun im s (seqM (fun j => htLeafM l tree j co (some lf == some j)) n i)
      (n*32000) (Finished l retPC lf i n s) := by
  induction n generalizing i s with
  | zero =>
    rw [seqM,Nat.zero_mul]
    refine (SimRun.of_steps_val [] (Steps.refl _)).conseq le_rfl ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    refine ⟨?_,h.regs.retReg,rfl,fun _ _ _ _ _ => rfl,fun _ h => by omega,?_,Nat.zero_le _,?_,rfl⟩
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

theorem run {retPC : Word} (sharedInit : CodeAt im 0x4d74 Winner.helpers)
    (sites : Link.SavedAt im) (hc : CodeAt im 0x49f0 stageMiss) (hp : s.pc = 0x49f0)
    (hl : lf < htN l) (tr : s.getReg .x18 = w tree) (leaf : s.getReg .x19 = w lf)
    (hx24 : (s.getReg .x24 >>> 12) &&& 3#64 = w l.val) (hx3 : s.getReg .x3 = retPC)
    (al : retPC &&& ~~~1#64 = retPC)
    (start : Matrix (layer l) co s) (ro : Table l s) :
    SimRun im s (seqM (fun j => htLeafM l tree j co (some lf == some j)) (htN l) 0)
      (2+htN l*32000+1) fun t ys c =>
        t.pc = retPC ∧ t.getReg .x2 = s.getReg .x2 ∧ Writes l lf 0 s t ∧
        StagedEnds (plan (layer l) tree) t (ys.map Prod.fst) ∧
        Trace.Recorded (layer l) lf (ys.flatMap Prod.snd) t ∧
        c.cycles ≤ 3+htN l*unitCycles l+5*SFit.activeCount l ∧
        c.calls = htN l*(plainCost l).calls ∧ c.calls = c.blocks := by
  obtain ⟨first,rest⟩ := split_code hc
  change CodeAt im 0x49f8 _ at rest
  obtain ⟨body,retAt⟩ := split_code rest
  change CodeAt im 0x4a20 [0x00018067#32] at retAt
  have setup : ∃ v, Steps im s 2 2 v ∧ State l retPC tree lf 0 co v ∧
      v.getReg .x2 = s.getReg .x2 ∧ ∀ q, v.getMem q = s.getMem q := by
    refine ⟨_,symRun_reloc firstBlock rfl first s hp trivial,⟨?_,⟨tr,rfl,leaf,hx24,hx3⟩,?_,?_⟩,rfl,
      fun _ => rfl⟩
    · rw [resume,if_neg (by omega)]; rfl
    · exact fun j hj k hk => start j hj k hk
    · exact table_keep_high ro (fun _ _ => rfl)
  obtain ⟨v,pre,h,sp,mem⟩ := setup
  refine (SimRun.then_steps_var (M := 1)
    (SimRun.steps_then pre (loop sites (placed sharedInit body) _ (Nat.zero_add _) hl h)) ?_).conseq
    le_rfl (fun _ _ _ a _ => a)
  rintro t ys _ ⟨c,f,_,rfl⟩ _
  have fetchRet : fetch im t = some (.base (.JALR .x0 .x3 0#12)) :=
    (CodeAt.fetch_at retAt 0 0x00018067#32 rfl t (by simpa using f.pos)).trans rfl
  have stepRet : Steps im t 1 1 (t.setPC retPC) := by
    refine Steps.step fetchRet ?_ (Steps.refl _)
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12,f.retReg]
    exact congrArg t.setPC al
  have roots (j : Nat) (hj : j < htN l) : Roots j t ((ys.map Prod.fst).getD j []) := by
    simpa only [Nat.zero_add] using f.roots j hj
  have charge := f.cycles
  rw [if_pos (Nat.zero_le _)] at charge
  refine ⟨1,1,_,le_rfl,stepRet,rfl,f.stack.trans sp,
    fun q a b d e => (f.mem q a b d e).trans (mem q),
    ⟨fun j hj => (roots j hj).1,fun j hj => (roots j hj).2⟩,?_,?_,?_,?_⟩
  · have out := f.saved
    rw [if_pos (Nat.zero_le _)] at out
    exact ⟨out.len,out.size,out.point⟩
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add,Nat.zero_add,Nat.add_zero,f.calls]
  · simp only [ExecCost.add,f.blocks]

def freshCycles (l : Fin 3) :=
  Starts.cycles (layer l) + 259 + (3+htN l*unitCycles l+5*SFit.activeCount l)
def freshCalls (l : Fin 3) :=
  TreeField.prfCalls (layer l) + htN l*(plainCost l).calls

theorem costs (l : Fin 3) :
    Starts.steps (layer l)+181+(2+htN l*32000+1) ≤ SFit.fresh l ∧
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
    {cache : PrefixCache} {j : Nat}

def Miss (l : Fin 3) (tree lf : Nat) (pc : Word) (s t : MachineState)
    (y : List (List Node) × Active) (c : ExecCost) :=
  t.pc = pc+8 ∧ SFit.treePost l false s t c.cycles ∧
    StagedEnds (plan (layer l) tree) t y.1 ∧ Trace.Recorded (layer l) lf y.2 t ∧
    c.cycles ≤ freshCycles l ∧ c.calls = freshCalls l ∧ c.calls = c.blocks

theorem fresh_run (headAt : CodeAt p.image 0x4978 Winner.headSub)
    (frontAt : CodeAt p.image 0x49c8 Winner.stageFront)
    (missAt : CodeAt p.image 0x49f0 stageMiss)
    (sharedInit : CodeAt p.image 0x4d74 Winner.helpers)
    (place : pc = Winner.entryPC l) (fit : p.Fits) (hc : CodeAt p.image pc (Winner.stageEntry l))
    (d : BitVec 21) (dec : decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)))
    (targetPC : Starts.pc (layer l) 56 + signExtend21 d = pc)
    (hp : s.pc = Starts.pc (layer l)) (inp : p.Inputs s sk msg)
    (base : s.getReg .x3 = w (dataBase p.runtime)) (tr : s.getReg .x18 = w (htTree l gd.pos.nat))
    (dg : DigMem s gd) (a : Retry.PrefixAt s j cache)
    (empty : cache.wins.lookup (l.val,htTree l gd.pos.nat) = none) :
    SimRun p.image s (htLeavesM (skSeedOf sk) l (htTree l gd.pos.nat) (some (gd.pos.leafAt l)))
      (SFit.fresh l) (Miss l (htTree l gd.pos.nat) (gd.pos.leafAt l) pc s) := by
  have pre := Winner.miss_run headAt frontAt place fit hc d dec targetPC hp inp base tr dg a empty
  unfold htLeavesM
  refine SimRun.conseq (SimRun.bind_flat (m₂ := 2+htN l*32000+1)
    (Q := Miss l (htTree l gd.pos.nat) (gd.pos.leafAt l) pc s) pre ?_) (costs l).1
      (fun _ _ _ a _ => a)
  rintro t co c ⟨pos,stack,t3,t24,key,leaf,old,mat,cy,ca,bl⟩ _
  have ro : Table l t := table_keep_high (loaded (p.data_at fit inp.1).2.1 (layer l))
    fun q hq => old q (by simp [Starts.frame]; omega)
  have hx24 : (t.getReg .x24 >>> 12) &&& 3#64 = w l.val := by
    rw [t24]; fin_cases l <;> rfl
  have al : (pc+8) &&& ~~~1#64 = pc+8 := by rw [place]; fin_cases l <;> rfl
  have work := run sharedInit (p.link fit).lower.folds missAt pos (Winner.leaf_lt gd.pos l)
    key leaf hx24 t3 al mat ro
  refine (simMapBind work _).conseq le_rfl ?_
  rintro u _ k ⟨ys,⟨last,sp,mem,ends,save,price,calls,blocks⟩,rfl⟩ _
  have charge : (c.add k).cycles ≤ freshCycles l := by
    unfold freshCycles
    simp only [ExecCost.add]; omega
  exact ⟨last,⟨sp.trans stack,charge.trans (costs l).2.1,frame old mem⟩,ends,save,charge,
    by simp only [ExecCost.add,ca,calls,freshCalls],by simp only [ExecCost.add,bl,blocks]⟩

open ShrincsGolfCandidate.S2795 (TAG_H_WOTS)
open Sr.UO.Retry
variable {cr : Nat}

def dBody : List (BitVec 32) :=
  [0x00ff31b7,0x00fa0137,0xf7010113,0x01000eb7,0x0001a337,0x03833e03,0x00001337,0x0e033603,0x00008067]

theorem dBody_length : dBody.length = 9 := rfl

def searchPC (l : Fin 3) : Word := ![0x4908,0x4874,0x4804] l
def callD (l : Fin 3) : BitVec 32 := ![0x2e4000ef,0x378000ef,0x3e8000ef] l
def dOff (l : Fin 3) : BitVec 21 := ![0x2e4,0x378,0x3e8] l
def argsTail (l : Fin 3) : List (BitVec 32) :=
  [![0x97018193,0xc1018193,0xfb018193] l,![0xaf0e8e93,0xb70e8e93,0xbf0e8e93] l,
   ![0x01365593,0x01c65593,0x02565593] l,![0x00965613,0x01365613,0x01c65613] l,
   ![0x0f033503,0x0f833503,0x10033503] l,0x00c51513,![0x10450513,0x20450513,0x30450513] l]
def jumpSearch (l : Fin 3) : BitVec 32 := ![0xee8fe06f,0xf7cfe06f,0xfecfe06f] l
def jumpSearchOff (l : Fin 3) : BitVec 21 := ![0x1fe6e8,0x1fe77c,0x1fe7ec] l
def search (l : Fin 3) := [callD l] ++ (argsTail l ++ [jumpSearch l])
def driver (l : Fin 3) := Winner.stageEntry l ++ search l

theorem driver_length (l : Fin 3) : (driver l).length = 11 := by
  rw [driver,List.length_append,Winner.stageEntry_length]; rfl

shrincs_block dPre := symRun {} (dBody.take 8) 0x1000#64 8
shrincs_block arg0 := symRun {} (argsTail 0) 0x1000#64 7
shrincs_block arg1 := symRun {} (argsTail 1) 0x1000#64 7
shrincs_block arg2 := symRun {} (argsTail 2) 0x1000#64 7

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

theorem dBody_run (hd : CodeAt im 0x4bec dBody) (hp : s.pc = 0x4bec)
    {retPC : Word} (ra : s.getReg .x1 &&& ~~~1#64 = retPC)
    (dg : DigMem s gd) (carry : s.getMem 0x1a038 = w cr) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = retPC ∧
      t.getReg .x3 = 0xff3000 ∧ t.getReg .x2 = w 0xf9ff70 ∧ t.getReg .x29 = 0x1000000 ∧
      t.getReg .x28 = w cr ∧ t.getReg .x6 = 0x1000 ∧ t.getReg .x12 = w gd.pos.nat ∧
      ∀ q, t.getMem q = s.getMem q := by
  have hpre : CodeAt im 0x4bec (dBody.take 8) := by
    simpa using CodeAt.sub hd 0 8 (by decide)
  have st := symRun_reloc dPre rfl hpre s hp (by simp only [Result.obligs,dPre.res,Oblig.all])
  let u := dPre.res.st.toState s (dPre.res.pc.eval s + (0x4bec#64 - 0x1000#64))
  have hret := Steps.of_ret hd 8 rfl u (bv_reloc_pc0 0x4bec#64 32)
  have hx1 : u.getReg .x1 = s.getReg .x1 := rfl
  rw [hx1,ra] at hret
  exact ⟨_,st.trans hret,rfl,rfl,rfl,rfl,carry,rfl,dg.pos,fun _ => rfl⟩

theorem argsTail_run (hc : CodeAt im pc (argsTail l)) (hp : s.pc = pc)
    (h3 : s.getReg .x3 = 0xff3000) (h2 : s.getReg .x2 = w 0xf9ff70)
    (h29 : s.getReg .x29 = 0x1000000) (h28 : s.getReg .x28 = w cr)
    (h6 : s.getReg .x6 = 0x1000) (h12 : s.getReg .x12 = w gd.pos.nat)
    (dg : DigMem s gd) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = pc+28 ∧
      (∀ q, t.getMem q = s.getMem q) ∧ Params l gd.pos cr t := by
  have leaf := dg.leaf (l.val+1) (by omega)
  have bound := parent_lt l gd.pos
  have n : htN (l.val+1) ≤ 1024 := by fin_cases l <;> decide
  have hdr : (s.getMem (0x10e0 + w (8+8*(l.val+1))) <<< 12) +
      w (TAG_H_WOTS + (l.val+1)*2^8) =
      w (TAG_H_WOTS + (l.val+1)*2^8 + gd.pos.leafAt (l.val+1)*2^12) := by
    change s.getMem (0x10e0 + w (8+8*(l.val+1))) = w _ at leaf
    rw [leaf,w,w,w,bv_shl_ofNat_eq _ _ (by decide) (by omega),bv_ofNat_add,Nat.add_comm]
  have tree (k : Nat) : w gd.pos.nat >>> (htBitOffset k + htHeight k) = w (htTree k gd.pos.nat) := by
    rw [w,bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)]; rfl
  have ob : ∀ o : Word, (o = 240#64 ∨ o = 248#64 ∨ o = 256#64) → accessValid (s.getReg .x6 + o) 8 = true := by
    intro o ho; rw [h6]; rcases ho with rfl | rfl | rfl <;> decide
  fin_cases l
  · refine ⟨_,symRun_reloc arg0 rfl hc s hp (by simp only [Result.obligs,arg0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]; exact ob 240 (Or.inl rfl)),
      bv_reloc_pc0 pc 28,fun _ => rfl,by simp only [SymState.toState_getReg,arg0.res,RegFile.get,E.eval,BinOp.eval,h3]; rfl,
      h2,by simp only [SymState.toState_getReg,arg0.res,RegFile.get,E.eval,BinOp.eval,h12]; exact tree 0,
      by simp only [SymState.toState_getReg,arg0.res,RegFile.get,E.eval,BinOp.eval,h6]; exact hdr,
      by simp only [SymState.toState_getReg,arg0.res,RegFile.get,E.eval,BinOp.eval,h12]; exact tree 1,
      h28,by simp only [SymState.toState_getReg,arg0.res,RegFile.get,E.eval,BinOp.eval,h29]; rfl⟩
  · refine ⟨_,symRun_reloc arg1 rfl hc s hp (by simp only [Result.obligs,arg1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]; exact ob 248 (Or.inr (Or.inl rfl))),
      bv_reloc_pc0 pc 28,fun _ => rfl,by simp only [SymState.toState_getReg,arg1.res,RegFile.get,E.eval,BinOp.eval,h3]; rfl,
      h2,by simp only [SymState.toState_getReg,arg1.res,RegFile.get,E.eval,BinOp.eval,h12]; exact tree 1,
      by simp only [SymState.toState_getReg,arg1.res,RegFile.get,E.eval,BinOp.eval,h6]; exact hdr,
      by simp only [SymState.toState_getReg,arg1.res,RegFile.get,E.eval,BinOp.eval,h12]; exact tree 2,
      h28,by simp only [SymState.toState_getReg,arg1.res,RegFile.get,E.eval,BinOp.eval,h29]; rfl⟩
  · refine ⟨_,symRun_reloc arg2 rfl hc s hp (by simp only [Result.obligs,arg2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]; exact ob 256 (Or.inr (Or.inr rfl))),
      bv_reloc_pc0 pc 28,fun _ => rfl,by simp only [SymState.toState_getReg,arg2.res,RegFile.get,E.eval,BinOp.eval,h3]; rfl,
      h2,by simp only [SymState.toState_getReg,arg2.res,RegFile.get,E.eval,BinOp.eval,h12]; exact tree 2,
      by simp only [SymState.toState_getReg,arg2.res,RegFile.get,E.eval,BinOp.eval,h6]; exact hdr,
      by simp only [SymState.toState_getReg,arg2.res,RegFile.get,E.eval,BinOp.eval,h12]; exact tree 3,
      h28,by simp only [SymState.toState_getReg,arg2.res,RegFile.get,E.eval,BinOp.eval,h29]; rfl⟩

theorem search_entry (hd : CodeAt im 0x4bec dBody) (place : pc = searchPC l)
    (hc : CodeAt im pc (search l)) (hp : s.pc = pc)
    (dg : DigMem s gd) (carry : s.getMem 0x1a038 = w cr) :
    ∃ t, Steps im s 18 18 t ∧ t.pc = 0x3010 ∧
      (∀ q, t.getMem q = s.getMem q) ∧ Params l gd.pos cr t := by
  obtain ⟨cD,r⟩ := split_code hc
  change CodeAt im (pc+4) _ at r
  obtain ⟨arg,go⟩ := split_code r
  change CodeAt im (pc+4+28) _ at go
  rw [BitVec.add_assoc, show (4 : Word) + 28 = 32 from rfl] at go
  have decD : decodeInstruction (callD l) = some (.base (.JAL .x1 (dOff l))) := by fin_cases l <;> rfl
  have tgtD : pc + signExtend21 (dOff l) = 0x4bec := by rw [place]; fin_cases l <;> rfl
  have jD := Steps.of_jal_ra ((CodeAt.fetch_at cD 0 (callD l) rfl s
    (hp.trans (BitVec.add_zero _).symm)).trans decD)
  rw [hp,tgtD] at jD
  let a := (s.setReg .x1 (pc+4)).setPC 0x4bec
  change Steps im s 1 1 a at jD
  have ra : a.getReg .x1 &&& ~~~1#64 = pc+4 := by
    change (pc+4) &&& ~~~1#64 = pc+4
    rw [place]; fin_cases l <;> rfl
  obtain ⟨b,sb,pb,h3,h2,h29,h28,h6,h12,mb⟩ := dBody_run hd rfl ra (Winner.digest_keep dg (fun _ _ _ => rfl)) carry
  obtain ⟨u,su,pu,mu,pr⟩ := argsTail_run arg pb h3 h2 h29 h28 h6 h12
    (Winner.digest_keep dg (fun q _ _ => mb q))
  have pu' : u.pc = pc+32 := pu.trans (by rw [BitVec.add_assoc]; rfl)
  have decJ : decodeInstruction (jumpSearch l) = some (.base (.JAL .x0 (jumpSearchOff l))) := by
    fin_cases l <;> rfl
  have tgtJ : pc+32 + signExtend21 (jumpSearchOff l) = 0x3010 := by rw [place]; fin_cases l <;> rfl
  have step := Sr.UO.Retry.jump go (jumpSearchOff l) decJ pu'
  rw [tgtJ] at step
  exact ⟨_,((jD.trans sb).trans su).trans step,rfl,fun q => (mu q).trans (mb q),⟨pr.1,pr.2,pr.3,pr.4,pr.5,pr.6,pr.7⟩⟩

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

theorem search_run {ends : List (List Node)} (hd : CodeAt p.image 0x4bec dBody)
    (place : pc = searchPC l) (fit : p.Fits)
    (hc : CodeAt p.image pc (search l)) (hp : s.pc = pc)
    (dg : DigMem s gd) (carry : s.getMem 0x1a038 = w cr) (lt : cr < htCarryT (l.val+1))
    (data : DataAt p.runtime.data (dataBase p.runtime) s)
    (roots : StagedEnds (plan (layer l) (htTree l gd.pos.nat)) s ends) :
    SimRun p.image s (fullUP (upper gd.pos l ends)
      (accU (skipOK (l.val+1)) (l.val+1) cr) (htShape l) (htHeight l))
      (18 + Lower.price (layer l)) fun t y c =>
        Sr.UO.OfferFix (parentAt l gd.pos cr) t ∧ MemEqOutside searchFrame s t ∧ t.getReg .x2 = w 0xf9ff70 ∧
        DataAt p.runtime.data (dataBase p.runtime) t ∧
        c.blocks ≤ (htShape l).lazyHard (fun _ => 1) (htHeight l) + mTop l ∧
        c.cycles + 104545 ≤ Lower.price (layer l) ∧ Result l cr t y := by
  obtain ⟨v,st,pos,mem,r⟩ := search_entry hd place hc hp dg carry
  have endsAt : StagedEnds (plan (layer l) (htTree l gd.pos.nat)) v ends := by
    refine ⟨roots.size,?_⟩
    intro i hi j hj
    simp only [NodeAt,mem]
    exact roots.mem i hi j hj
  have dv : DataAt p.runtime.data (dataBase p.runtime) v := fun i hi => (mem _).trans (data i hi)
  obtain ⟨_,ro,book⟩ := p.data_at fit dv
  have par : Lower.Parent v (parentAt l gd.pos cr) := ⟨r.packet,r.parent,r.value,r.metadata,rfl,ro⟩
  have run := Lower.msU_run_fixed (p.link fit).lower (p.disp_at fit) (p.indexSub_at fit) (p.pubSub_at fit) (p.sel_at fit) pos l.isLt (parent_lt l gd.pos) lt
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

theorem driver_at (hc : CodeAt im pc (driver l)) :
    CodeAt im pc (Winner.stageEntry l) ∧ CodeAt im (pc+8) (search l) := by
  obtain ⟨a,b⟩ := split_code hc
  rw [Fold91.next,Winner.stageEntry_length] at b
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

def treeBudget (l : Fin 3) := SFit.fresh l + (18 + Lower.price (layer l))

structure Searched (p : Parts) (l : Fin 3) (gd : GoodDigest) (cr : Nat)
    (s t : MachineState) (y : TreeU) (c : ExecCost) : Prop where
  stack : t.getReg .x2 = w 0xf9ff70
  frame : MemEqOutside (workFrame l) s t
  data : DataAt p.runtime.data (dataBase p.runtime) t
  digest : DigMem t gd
  saved : Trace.Recorded (layer l) (gd.pos.leafAt l) y.active t
  blocks : c.blocks ≤ freshCalls l + ((htShape l).lazyHard (fun _ => 1) (htHeight l) + mTop l)
  cycles : c.cycles + 104545 ≤ SFit.fresh l + Lower.price (layer l)
  offer : Sr.UO.OfferFix (parentAt l gd.pos cr) t
  out : Result l cr t y.top

theorem tree_run (headAt : CodeAt p.image 0x4978 Winner.headSub)
    (frontAt : CodeAt p.image 0x49c8 Winner.stageFront)
    (missAt : CodeAt p.image 0x49f0 stageMiss)
    (sharedInit : CodeAt p.image 0x4d74 Winner.helpers)
    (hd : CodeAt p.image 0x4bec dBody) (place : pc = Winner.entryPC l)
    (searchPlace : pc+8 = searchPC l) (fit : p.Fits) (hc : CodeAt p.image pc (driver l))
    (d : BitVec 21) (dec : decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)))
    (targetPC : Starts.pc (layer l) 56 + signExtend21 d = pc)
    (hp : s.pc = Starts.pc (layer l)) (inp : p.Inputs s sk msg)
    (base : s.getReg .x3 = w (dataBase p.runtime)) (tr : s.getReg .x18 = w (htTree l gd.pos.nat))
    (dg : DigMem s gd) (a : Retry.PrefixAt s j cache)
    (empty : cache.wins.lookup (l.val,htTree l gd.pos.nat) = none)
    (carry : s.getMem 0x1a038 = w cr) (lt : cr < htCarryT (l.val+1)) :
    SimRun p.image s (htTreeU fullUP (skSeedOf sk) l (htTree l gd.pos.nat)
      (gd.pos.leafAt l) (htTree (l.val+1) gd.pos.nat) (gd.pos.leafAt (l.val+1)) cr)
      (treeBudget l) (Searched p l gd cr s) := by
  obtain ⟨entryAt,searchAt⟩ := driver_at hc
  have rows := fresh_run headAt frontAt missAt sharedInit place fit entryAt d dec targetPC hp inp base tr dg a empty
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
  refine (simMapBind (search_run hd searchPlace fit searchAt pos dig read lt data roots) _).conseq le_rfl ?_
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
    rw [p.length]; omega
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
  cycles : c.cycles + 104400 ≤ SFit.fresh l + Lower.price (layer l)
  out : Exit l cr next t y.top

theorem again_run (headAt : CodeAt p.image 0x4978 Winner.headSub)
    (frontAt : CodeAt p.image 0x49c8 Winner.stageFront)
    (missAt : CodeAt p.image 0x49f0 stageMiss)
    (sharedInit : CodeAt p.image 0x4d74 Winner.helpers)
    (hd : CodeAt p.image 0x4bec dBody) (place : pc = Winner.entryPC l)
    (searchPlace : pc+8 = searchPC l) {win : Word} (read : CodeAt p.image win reread)
    (off : BitVec 21) (jump : decodeInstruction p.win = some (.base (.JAL .x0 off)))
    (target : 0x26d0 + signExtend21 off = win)
    (fit : p.Fits) (hc : CodeAt p.image pc (driver l))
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
  refine SimRun.bind_flat (tree_run headAt frontAt missAt sharedInit hd place searchPlace fit hc d dec targetPC hp inp base tr dg a empty carry lt) ?_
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
