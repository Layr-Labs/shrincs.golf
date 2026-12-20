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
  sharedInit : CodeAt im 0x5020 Winner.helpers
  place : pc = Winner.callPC l true
  test : CodeAt im (pc+4) choose
  ordinary : CodeAt im (pc+8) (plain l)
  jump : CodeAt im (pc+16) call
  again : CodeAt im (pc+20) (nextRow l)

variable {im : Image} {pc : Word} {s t : MachineState} {l : Fin 3}
    {tree lf i n : Nat} {co : List Nat}

theorem placed (sharedInit : CodeAt im 0x5020 Winner.helpers)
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

theorem frame {u : MachineState} (old : MemEqOutside Starts.frame s t)
    (fr : Writes l lf 0 t u) : MemEqOutside (SFit.treeFrame l false) s u := by
  have ne : l.val ≠ 3 := by omega
  intro q hq
  refine (fr q ?_ ?_ ?_ ?_).trans (old q ?_)
  all_goals simp [SFit.treeFrame,ne,Starts.frame,leafDst] at hq ⊢; omega

open ShrincsGolfCandidate.S2795 (TAG_H_WOTS)
open Sr.UO.Retry
open Sr.Packed (StagedEnds)
open Sr.Packed.Setup (plan)
variable {p : Parts} {gd : GoodDigest} {sk : SecretKey} {msg : Message}
  {cache : PrefixCache} {j cr : Nat}

def args (l : Fin 3) : List (BitVec 32) :=
  [![0x00ff31b7,0x00ff31b7,0x00ff31b7] l,![0x97018193,0xc1018193,0xfb018193] l,0x00fa0137,0xf7010113,
   0x01000eb7,![0xaf0e8e93,0xb70e8e93,0xbf0e8e93] l,0x0001a337,0x03833e03,
   0x00001337,0x0e033603,![0x01365593,0x01c65593,0x02565593] l,
   ![0x00965613,0x01365613,0x01c65613] l,![0x0f033503,0x0f833503,0x10033503] l,
   0x00c51513,![0x10450513,0x20450513,0x30450513] l,0x00003237]
def search (l : Fin 3) := args l ++ [0x01020067#32]
shrincs_block arg0 := symRun {} (args 0) 0x1000#64 16
shrincs_block arg1 := symRun {} (args 1) 0x1000#64 16
shrincs_block arg2 := symRun {} (args 2) 0x1000#64 16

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

def freshCalls (l : Fin 3) :=
  TreeField.prfCalls (layer l) + htN l*(plainCost l).calls

def treeBudget (l : Fin 3) := Sr.UO.Retry.Lower.SFit2.fresh l + (28 + Lower.price (layer l))

structure Searched (p : Parts) (l : Fin 3) (gd : GoodDigest) (cr : Nat)
    (s t : MachineState) (y : TreeU) (c : ExecCost) : Prop where
  stack : t.getReg .x2 = w 0xf9ff70
  frame : MemEqOutside (workFrame l) s t
  data : DataAt p.runtime.data (dataBase p.runtime) t
  digest : DigMem t gd
  saved : Trace.Recorded (layer l) (gd.pos.leafAt l) y.active t
  blocks : c.blocks ≤ freshCalls l + ((htShape l).lazyHard (fun _ => 1) (htHeight l) + mTop l)
  cycles : c.cycles + 104538 ≤ Sr.UO.Retry.Lower.SFit2.fresh l + Lower.price (layer l)
  offer : Sr.UO.OfferFix (parentAt l gd.pos cr) t
  out : Result l cr t y.top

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
  exact (Lower.linked p.scan p.batch Starts.bootJump p.fail p.win p.hole1 p.hole2 p.tail p.extra
    fit.space fit.h1 fit.h2 bound).2.2.2.2.2.2.2.2.1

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
  cycles : c.cycles + 104393 ≤ Sr.UO.Retry.Lower.SFit2.fresh l + Lower.price (layer l)
  out : Exit l cr next t y.top

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.FreshRows

/-! # Layout E' shared `stage_pre_common` (114 words at `0x4b00..0x4cc8`) -/
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Pre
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
open Retry (WinAt recordAt)
open Sr.UO.Retry
open FreshRows (Table Ready ready_keep Roots Writes plainCost freshCalls
  Params parent_lt short_frame Result parentAt Exit workFrame searchFrame
  digest_search tree_keep tree_again Searched Queried ask_run)

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

private theorem unified_ord_steps_0 : Fold91.Unified.unifiedLeafSteps 0 false = 28809 := by decide +kernel
private theorem unified_ord_steps_1 : Fold91.Unified.unifiedLeafSteps 1 false = 24106 := by decide +kernel
private theorem unified_ord_steps_2 : Fold91.Unified.unifiedLeafSteps 2 false = 28809 := by decide +kernel
private theorem unified_tr_steps_0 : Fold91.Unified.unifiedLeafSteps 0 true = 43538 := by decide +kernel
private theorem unified_tr_steps_1 : Fold91.Unified.unifiedLeafSteps 1 true = 36378 := by decide +kernel
private theorem unified_tr_steps_2 : Fold91.Unified.unifiedLeafSteps 2 true = 43538 := by decide +kernel
private theorem unified_ord_cycles_0 : Fold91.Unified.unifiedLeafCycles 0 false = 175719 := by decide +kernel
private theorem unified_ord_cycles_1 : Fold91.Unified.unifiedLeafCycles 1 false = 145942 := by decide +kernel
private theorem unified_ord_cycles_2 : Fold91.Unified.unifiedLeafCycles 2 false = 175719 := by decide +kernel
private theorem unified_tr_cycles_0 : Fold91.Unified.unifiedLeafCycles 0 true = 190448 := by decide +kernel
private theorem unified_tr_cycles_1 : Fold91.Unified.unifiedLeafCycles 1 true = 158214 := by decide +kernel
private theorem unified_tr_cycles_2 : Fold91.Unified.unifiedLeafCycles 2 true = 190448 := by decide +kernel

private theorem leaf_steps_le (l : Fin 3) (b : Bool) :
    Fold91.Unified.unifiedLeafSteps (layer l) b ≤ 43538 := by
  fin_cases l <;> cases b <;> dsimp only
  · rw [show Fold91.Unified.unifiedLeafSteps (layer ⟨0, by decide⟩) false = 28809 from unified_ord_steps_0]; decide
  · rw [show Fold91.Unified.unifiedLeafSteps (layer ⟨0, by decide⟩) true = 43538 from unified_tr_steps_0]
  · rw [show Fold91.Unified.unifiedLeafSteps (layer ⟨1, by decide⟩) false = 24106 from unified_ord_steps_1]; decide
  · rw [show Fold91.Unified.unifiedLeafSteps (layer ⟨1, by decide⟩) true = 36378 from unified_tr_steps_1]; decide
  · rw [show Fold91.Unified.unifiedLeafSteps (layer ⟨2, by decide⟩) false = 28809 from unified_ord_steps_2]; decide
  · rw [show Fold91.Unified.unifiedLeafSteps (layer ⟨2, by decide⟩) true = 43538 from unified_tr_steps_2]

def preStubPC (l : Fin 3) : Word := ![0x4f0c#64, 0x4aec#64, 0x4a9c#64] l
def hitExitPC (l : Fin 3) : Word := ![0x4f20#64, 0x4dd8#64, 0x4ab0#64] l
def preStub (l : Fin 3) : List (BitVec 32) :=
  ![[0x00000513#32, 0xbf1ff06f#32],
    [0x00100513#32, 0x0100006f#32],
    [0x00200513#32, 0x0600006f#32]] l

theorem preStub_length (l : Fin 3) : (preStub l).length = 2 := by fin_cases l <;> rfl

def preCommon : List (BitVec 32) := [
   0x00050e93#32, 0x00050237#32, 0xfea23423#32, 0x003e9f93#32, 0x00001237#32, 0x0e023903#32,
   0x00900313#32, 0x00100393#32, 0x007e9463#32, 0x01300313#32, 0x00200393#32, 0x007e9463#32,
   0x01c00313#32, 0x00695933#32, 0x01f20333#32, 0x0e833983#32, 0x00018f37#32, 0x01ff0f33#32,
   0x040f3f03#32, 0x000213b7#32, 0x00ba0fb7#32, 0x008e9313#32, 0x006f8fb3#32, 0x000f0e63#32,
   0xffff0f13#32, 0x027f0a33#32, 0x01fa0a33#32, 0x000a3303#32, 0xff2316e3#32, 0x0080006f#32,
   0x0500006f#32, 0x00100313#32, 0x006e8a63#32, 0x00200313#32, 0x006e8a63#32, 0x4dc000ef#32,
   0x0100006f#32, 0x4b0000ef#32, 0x0080006f#32, 0x484000ef#32, 0x000400e7#32, 0x00050237#32,
   0xfe823e83#32, 0x00100313#32, 0x006e8863#32, 0x00200313#32, 0x006e8663#32, 0x3640006f#32,
   0x2180006f#32, 0xeedff06f#32, 0x00098a13#32, 0x00000993#32, 0x00100313#32, 0x006e8a63#32,
   0x00200313#32, 0x006e8a63#32, 0x488000ef#32, 0x0100006f#32, 0x45c000ef#32, 0x0080006f#32,
   0x430000ef#32, 0x03498063#32, 0x00100313#32, 0x006e8863#32, 0x00003437#32, 0x9f440413#32,
   0x00c0006f#32, 0x00003437#32, 0x9fc40413#32, 0x000400e7#32, 0x00050237#32, 0xfe823e83#32,
   0x00198993#32, 0x20000313#32, 0x00100393#32, 0x007e9463#32, 0x3e000313#32, 0xf8699ee3#32,
   0x00ff31b7#32, 0x00fa0137#32, 0xf7010113#32, 0x0001a337#32, 0x03833e03#32, 0x00001337#32,
   0x0e033603#32, 0x003e9393#32, 0x00730333#32, 0x0f033503#32, 0x00c51513#32, 0x008e9393#32,
   0x00750533#32, 0x10450513#32, 0x00100393#32, 0x027e8263#32, 0x00200393#32, 0x027e8a63#32,
   0x97018193#32, 0x01365593#32, 0x00965613#32, 0x01000eb7#32, 0xaf0e8e93#32, 0x0300006f#32,
   0xc1018193#32, 0x01c65593#32, 0x01365613#32, 0x01000eb7#32, 0xb70e8e93#32, 0x0180006f#32,
   0xfb018193#32, 0x02565593#32, 0x01c65613#32, 0x01000eb7#32, 0xbf0e8e93#32, 0xb4cfe06f#32]

theorem preCommon_length : preCommon.length = 114 := rfl

-- Sub-slices of `preCommon` (at 0x4b00)
abbrev preHead := preCommon.take 23               -- 0x4b00..0x4b5c
abbrev preLookup := (preCommon.drop 23).take 8    -- 0x4b5c..0x4b7c
abbrev preHit := (preCommon.drop 31).take 19      -- 0x4b7c..0x4bc8
abbrev preFresh := (preCommon.drop 50).take 28    -- 0x4bc8..0x4c38
abbrev preArgs := preCommon.drop 78               -- 0x4c38..0x4cc8

-- Straight-line sub-blocks of `preHead`
shrincs_block phA := symRun {} (preHead.take 9) 0x4b00#64 9
shrincs_block phB := symRun {} ((preHead.drop 10).take 2) 0x4b28#64 2
shrincs_block phC := symRun {} (preHead.drop 13) 0x4b34#64 10

-- Straight-line sub-blocks of `hitDisp` (0x4b7c..0x4ba0) and `hitTail` (0x4ba4..0x4bc8)
shrincs_block hd0 := symRun {} (preHit.take 2) 0x4b7c#64 2
shrincs_block hd1 := symRun {} ((preHit.drop 2).take 2) 0x4b84#64 2
shrincs_block ht0 := symRun {} (preHit.drop 10 |>.take 4) 0x4ba4#64 4
shrincs_block ht1 := symRun {} (preHit.drop 14 |>.take 2) 0x4bb4#64 2

-- Straight-line sub-blocks of `preFresh` (0x4bc8..0x4c38)
shrincs_block fi0 := symRun {} (preFresh.take 2) 0x4bc8#64 2
shrincs_block fd0 := symRun {} ((preFresh.drop 2).take 2) 0x4bd0#64 2
shrincs_block fd1 := symRun {} ((preFresh.drop 4).take 2) 0x4bd8#64 2
shrincs_block fp0 := symRun {} ((preFresh.drop 12).take 2) 0x4bf8#64 2
shrincs_block fpE := symRun {} ((preFresh.drop 14).take 2) 0x4c00#64 2
shrincs_block fpO := symRun {} ((preFresh.drop 17).take 2) 0x4c0c#64 2
shrincs_block fn0 := symRun {} ((preFresh.drop 20).take 6) 0x4c18#64 6

-- Straight-line sub-blocks of `preArgs` (0x4c38..0x4cc8)
shrincs_block pa0 := symRun {} (preArgs.take 16) 0x4c38#64 16
shrincs_block pa1 := symRun {} ((preArgs.drop 16).take 2) 0x4c78#64 2
shrincs_block paL0 := symRun {} ((preArgs.drop 18).take 5) 0x4c80#64 5
shrincs_block paL1 := symRun {} ((preArgs.drop 24).take 5) 0x4c98#64 5
shrincs_block paL2 := symRun {} ((preArgs.drop 30).take 5) 0x4cb0#64 5

variable {im : Image} {s t : MachineState} {l : Fin 3} {gd : GoodDigest}
  {cache : PrefixCache} {j tree lf i cr : Nat} {co : List Nat}

private theorem step_addi {pc : Word} {op : BitVec 32} {rd rs : Reg} {imm : BitVec 12}
    (hc : CodeAt im pc [op]) (dec : decodeInstruction op = some (.base (.ADDI rd rs imm)))
    (hp : s.pc = pc) :
    Steps im s 1 1 ((s.setReg rd (s.getReg rs + signExtend12 imm)).setPC (pc + 4)) := by
  have f := (CodeAt.fetch_at hc 0 op rfl s (hp.trans (BitVec.add_zero _).symm)).trans dec
  refine Steps.step f ?_ (Steps.refl _)
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hp]

private theorem step_jal {pc : Word} {op : BitVec 32} {off : BitVec 21}
    (hc : CodeAt im pc [op]) (dec : decodeInstruction op = some (.base (.JAL .x0 off)))
    (hp : s.pc = pc) :
    Steps im s 1 1 (s.setPC (pc + signExtend21 off)) := by
  simpa only [hp] using Sr.UO.Retry.jump hc off dec hp

private theorem step_beq {pc : Word} {op : BitVec 32} {rs1 rs2 : Reg} {off : BitVec 13}
    (hc : CodeAt im pc [op]) (dec : decodeInstruction op = some (.base (.BEQ rs1 rs2 off)))
    (hp : s.pc = pc) :
    Steps im s 1 1 (s.setPC (if s.getReg rs1 = s.getReg rs2 then pc + signExtend13 off else pc + 4)) := by
  have f := (CodeAt.fetch_at hc 0 op rfl s (hp.trans (BitVec.add_zero _).symm)).trans dec
  refine Steps.step f ?_ (Steps.refl _)
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hp]
  split_ifs <;> rfl

private theorem step_bne {pc : Word} {op : BitVec 32} {rs1 rs2 : Reg} {off : BitVec 13}
    (hc : CodeAt im pc [op]) (dec : decodeInstruction op = some (.base (.BNE rs1 rs2 off)))
    (hp : s.pc = pc) :
    Steps im s 1 1 (s.setPC (if s.getReg rs1 ≠ s.getReg rs2 then pc + signExtend13 off else pc + 4)) := by
  have f := (CodeAt.fetch_at hc 0 op rfl s (hp.trans (BitVec.add_zero _).symm)).trans dec
  refine Steps.step f ?_ (Steps.refl _)
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hp]
  split_ifs <;> rfl

theorem preStub_run (hc : CodeAt im (preStubPC l) (preStub l)) (hp : s.pc = preStubPC l) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = 0x4b00#64 ∧ t.getReg .x10 = w l.val ∧
      RegsPreserved [.x10] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  fin_cases l
  · have a : CodeAt im 0x4f0c#64 [0x00000513#32] := CodeAt.sub hc 0 1 (by decide)
    have b : CodeAt im (0x4f0c#64 + 4) [0xbf1ff06f#32] := CodeAt.sub hc 1 1 (by decide)
    have s1 := step_addi (rd := .x10) (rs := .x0) (imm := 0) a rfl hp
    have s2 := step_jal (s := (s.setReg .x10 (s.getReg .x0 + signExtend12 0)).setPC (0x4f0c#64 + 4))
      b (off := -1040) rfl rfl
    refine ⟨_, s1.trans s2, rfl, rfl, fun r hr => by cases r <;> first | rfl | exact absurd (by decide) hr,
      fun _ => rfl⟩
  · have a : CodeAt im 0x4aec#64 [0x00100513#32] := CodeAt.sub hc 0 1 (by decide)
    have b : CodeAt im (0x4aec#64 + 4) [0x0100006f#32] := CodeAt.sub hc 1 1 (by decide)
    have s1 := step_addi (rd := .x10) (rs := .x0) (imm := 1) a rfl hp
    have s2 := step_jal (s := (s.setReg .x10 (s.getReg .x0 + signExtend12 1)).setPC (0x4aec#64 + 4))
      b (off := 16) rfl rfl
    refine ⟨_, s1.trans s2, rfl, rfl, fun r hr => by cases r <;> first | rfl | exact absurd (by decide) hr,
      fun _ => rfl⟩
  · have a : CodeAt im 0x4a9c#64 [0x00200513#32] := CodeAt.sub hc 0 1 (by decide)
    have b : CodeAt im (0x4a9c#64 + 4) [0x0600006f#32] := CodeAt.sub hc 1 1 (by decide)
    have s1 := step_addi (rd := .x10) (rs := .x0) (imm := 2) a rfl hp
    have s2 := step_jal (s := (s.setReg .x10 (s.getReg .x0 + signExtend12 2)).setPC (0x4a9c#64 + 4))
      b (off := 96) rfl rfl
    refine ⟨_, s1.trans s2, rfl, rfl, fun r hr => by cases r <;> first | rfl | exact absurd (by decide) hr,
      fun _ => rfl⟩

theorem preHead_run (hc : CodeAt im 0x4b00#64 preCommon) (hp : s.pc = 0x4b00#64)
    (hl : s.getReg .x10 = w l.val) (dg : DigMem s gd) :
    ∃ t k, k ≤ 22 ∧ Steps im s k k t ∧ t.pc = 0x4b5c#64 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x29 = w l.val ∧
      t.getMem 0x4ffe8#64 = w l.val ∧
      t.getReg .x18 = w (htTree l.val gd.pos.nat) ∧
      t.getReg .x19 = w (gd.pos.leafAt l.val) ∧
      t.getReg .x30 = Retry.cell s (0x18040 + 8 * l.val) ∧
      t.getReg .x31 = w (recordAt l.val 0) ∧ t.getReg .x7 = w 0x21000 ∧
      (∀ q, q ≠ 0x4ffe8#64 → t.getMem q = s.getMem q) := by
  have cA : CodeAt im 0x4b00#64 (preHead.take 9) := CodeAt.sub hc 0 9 (by decide)
  have c9 : CodeAt im 0x4b24#64 [0x01300313#32] := CodeAt.sub hc 9 1 (by decide)
  have cB : CodeAt im 0x4b28#64 ((preHead.drop 10).take 2) := CodeAt.sub hc 10 2 (by decide)
  have c12 : CodeAt im 0x4b30#64 [0x01c00313#32] := CodeAt.sub hc 12 1 (by decide)
  have cC : CodeAt im 0x4b34#64 (preHead.drop 13) := CodeAt.sub hc 13 10 (by decide)
  have sA := symRun_sound phA cA s hp (by simp [Result.obligs, phA.res, Oblig.all])
  let u := phA.res.toState s
  have memU : ∀ q : Word, q ≠ 0x4ffe8#64 → u.getMem q = s.getMem q := by
    intro q hq
    simp [u, Result.toState, SymState.toState_getMem, phA.res, memEval, Addr.eval, E.eval, hq]
  have u_spill : u.getMem 0x4ffe8#64 = w l.val := by
    change s.getReg .x10 = _
    exact hl
  have u_x29 : u.getReg .x29 = w l.val := hl
  have u_x6 : u.getReg .x6 = 9#64 := rfl
  have u_x4 : u.getReg .x4 = 0x1000#64 := rfl
  have u_x31 : u.getReg .x31 = w (8 * l.val) := by
    change s.getReg .x10 <<< 3 = _
    rw [hl, w, w, bv_shl_ofNat_eq _ _ (by decide) (by omega)]; congr 1; omega
  have u_x18 : u.getReg .x18 = w gd.pos.nat := by
    change s.getMem 0x10e0#64 = _
    exact dg.pos
  have u_x2 : u.getReg .x2 = s.getReg .x2 := rfl
  have finish {v : MachineState} {k : Nat} (hk : k ≤ 3) (sv : Steps im u k k v)
      (pv : v.pc = 0x4b34#64) (vx2 : v.getReg .x2 = s.getReg .x2)
      (vx29 : v.getReg .x29 = w l.val) (vx4 : v.getReg .x4 = 0x1000#64)
      (vx31 : v.getReg .x31 = w (8 * l.val)) (vx18 : v.getReg .x18 = w gd.pos.nat)
      (vx6 : v.getReg .x6 = w (htBitOffset l.val + htHeight l.val))
      (mv : ∀ q, v.getMem q = u.getMem q) :
      ∃ t k', k' ≤ 22 ∧ Steps im s k' k' t ∧ t.pc = 0x4b5c#64 ∧
        t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x29 = w l.val ∧
        t.getMem 0x4ffe8#64 = w l.val ∧
        t.getReg .x18 = w (htTree l.val gd.pos.nat) ∧
        t.getReg .x19 = w (gd.pos.leafAt l.val) ∧
        t.getReg .x30 = Retry.cell s (0x18040 + 8 * l.val) ∧
        t.getReg .x31 = w (recordAt l.val 0) ∧ t.getReg .x7 = w 0x21000 ∧
        (∀ q, q ≠ 0x4ffe8#64 → t.getMem q = s.getMem q) := by
    have sC := symRun_sound phC cC v pv (by
      simp only [Result.obligs, phC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, vx4, vx31]
      fin_cases l <;> decide)
    let t := phC.res.toState v
    refine ⟨t, 9 + k + 10, by omega, (sA.trans sv).trans sC, rfl, vx2, vx29,
      (mv _).trans u_spill, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · simp only [t, Result.toState, SymState.toState_getReg, phC.res, RegFile.get, E.eval, BinOp.eval, vx18, vx6]
      fin_cases l
      · exact bv_shr_ofNat_eq gd.pos.nat 9 (Short.pos_lt gd.pos)
      · exact bv_shr_ofNat_eq gd.pos.nat 19 (Short.pos_lt gd.pos)
      · exact bv_shr_ofNat_eq gd.pos.nat 28 (Short.pos_lt gd.pos)
    · simp only [t, Result.toState, SymState.toState_getReg, phC.res, RegFile.get, E.eval, BinOp.eval, vx4, vx31]
      have addrEq : (w (8 * l.val) + 4328#64 : Word) = w (0x10e8 + 8 * l.val) := by
        fin_cases l <;> decide
      have addrEq2 : (0x1000#64 + w (8 * l.val) + 232#64 : Word) = w (0x10e8 + 8 * l.val) := by
        fin_cases l <;> decide
      have ne : w (0x10e8 + 8 * l.val) ≠ 0x4ffe8#64 := by fin_cases l <;> decide
      simp only [mv, addrEq, addrEq2, memU _ ne]
      have lfEq := dg.leaf l.val (by omega)
      fin_cases l <;> simpa [S2795.Machine.Img.ADDR_POS, S2795.Machine.Img.ADDR_LEAVES, w] using lfEq
    · simp only [t, Result.toState, SymState.toState_getReg, phC.res, RegFile.get, E.eval, BinOp.eval, vx31]
      have addrEq : (w (8 * l.val) + 98368#64 : Word) = w (0x18040 + 8 * l.val) := by
        fin_cases l <;> decide
      have addrEq2 : (0x18000#64 + w (8 * l.val) + 64#64 : Word) = w (0x18040 + 8 * l.val) := by
        fin_cases l <;> decide
      have ne : w (0x18040 + 8 * l.val) ≠ 0x4ffe8#64 := by fin_cases l <;> decide
      simp only [mv, addrEq, addrEq2, memU _ ne]
      rfl
    · simp only [t, Result.toState, SymState.toState_getReg, phC.res, RegFile.get, E.eval, BinOp.eval, vx29]
      fin_cases l <;> rfl
    · intro q ne
      exact (mv q).trans (memU q ne)
  fin_cases l
  · -- l = 0: bne taken (0 ≠ 1) -> 0x4b28; bne taken (0 ≠ 2) -> 0x4b34
    have pu : u.pc = 0x4b28#64 := by simp [u, Result.toState, phA.res, E.eval, CmpOp.eval, hl]
    have sB := symRun_sound phB cB u pu (by simp [Result.obligs, phB.res, Oblig.all])
    let v := phB.res.toState u
    have pv : v.pc = 0x4b34#64 := by simp [v, Result.toState, phB.res, RegFile.get, E.eval, CmpOp.eval, u_x29]; decide
    exact finish (by decide) sB pv u_x2 u_x29 u_x4 u_x31 u_x18 u_x6 (fun _ => rfl)
  · -- l = 1: bne not taken -> 0x4b24 (x6 := 19) -> 0x4b28; bne taken (1 ≠ 2) -> 0x4b34
    have pu : u.pc = 0x4b24#64 := by simp [u, Result.toState, phA.res, E.eval, CmpOp.eval, hl]
    have s9 := step_addi (rd := .x6) (rs := .x0) (imm := 19) c9 rfl pu
    let u1 := (u.setReg .x6 (u.getReg .x0 + signExtend12 19)).setPC (0x4b24#64 + 4)
    have pu1 : u1.pc = 0x4b28#64 := rfl
    have sB := symRun_sound phB cB u1 pu1 (by simp [Result.obligs, phB.res, Oblig.all])
    let v := phB.res.toState u1
    have u1_29 : u1.getReg .x29 = w 1 := u_x29
    have pv : v.pc = 0x4b34#64 := by
      simp [v, Result.toState, phB.res, RegFile.get, E.eval, CmpOp.eval, u1_29]; decide
    exact finish (by decide) (s9.trans sB) pv u_x2 u_x29 u_x4 u_x31 u_x18 rfl (fun _ => rfl)
  · -- l = 2: bne taken (2 ≠ 1) -> 0x4b28; bne not taken -> 0x4b30 (x6 := 28) -> 0x4b34
    have pu : u.pc = 0x4b28#64 := by simp [u, Result.toState, phA.res, E.eval, CmpOp.eval, hl]; decide
    have sB := symRun_sound phB cB u pu (by simp [Result.obligs, phB.res, Oblig.all])
    let v0 := phB.res.toState u
    have pv0 : v0.pc = 0x4b30#64 := by simp [v0, Result.toState, phB.res, RegFile.get, E.eval, CmpOp.eval, u_x29]
    have s12 := step_addi (rd := .x6) (rs := .x0) (imm := 28) c12 rfl pv0
    exact finish (by decide) (sB.trans s12) rfl u_x2 u_x29 u_x4 u_x31 u_x18 rfl (fun _ => rfl)

theorem preLookup_run {s0 : MachineState} (hc : CodeAt im 0x4b00#64 preCommon) (hp : s.pc = 0x4b5c#64)
    (dg : DigMem s gd)
    (same : ∀ q, q ≠ 0x4ffe8#64 → s.getMem q = s0.getMem q)
    (a0 : Retry.PrefixAt s0 j cache)
    (key : s.getReg .x18 = w (htTree l.val gd.pos.nat))
    (cnt : s.getReg .x30 = Retry.cell s0 (0x18040 + 8 * l.val))
    (ptr : s.getReg .x31 = w (recordAt l.val 0))
    (stride : s.getReg .x7 = w 0x21000) :
    ∃ t k c, k ≤ 158 ∧ c ≤ 236 ∧ Steps im s k c t ∧
      RegsPreserved [.x6, .x20, .x30] s t ∧ (∀ q, t.getMem q = s.getMem q) ∧
      match cache.wins.lookup (l.val, htTree l.val gd.pos.nat) with
      | none => t.pc = 0x4bc8#64
      | some win => t.pc = 0x4b7c#64 ∧ ∃ idx < 26, t.getReg .x20 = w (recordAt l.val idx) ∧
          WinAt s0 l.val idx (htTree l.val gd.pos.nat) win := by
  have probeAt : CodeAt im 0x4b5c#64 Winner.probe := CodeAt.sub hc 23 6 (by decide)
  have jHit : CodeAt im 0x4b74#64 [0x0080006f#32] := CodeAt.sub hc 29 1 (by decide)
  have jMiss : CodeAt im 0x4b78#64 [0x0500006f#32] := CodeAt.sub hc 30 1 (by decide)
  have cap : j ≤ 26 := a0.count
  have wl := a0.win l l.isLt
  have hn : (Retry.cell s0 (0x18040 + 8 * l.val)).toNat ≤ 26 := by
    rw [wl.2.1, bv_ofNat_toNat_of_lt (by omega)]; omega
  have keepRec : ∀ r : Word, 0xb80000 ≤ r.toNat → r.toNat < 0xeda000 → s.getMem r = s0.getMem r := by
    intro r lo hi; exact same r (by rintro rfl; simp at lo)
  have sameScan : ∀ n, n ≤ 26 → Retry.scan s (recordAt l.val) (w (htTree l.val gd.pos.nat)) n =
      Retry.scan s0 (recordAt l.val) (w (htTree l.val gd.pos.nat)) n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hle
      simp only [Retry.scan, ih (by omega)]
      have eqc : Retry.cell s (recordAt l.val n) = Retry.cell s0 (recordAt l.val n) := by
        apply keepRec <;> unfold recordAt Retry.base SFit.retry <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
      rw [eqc]
  obtain ⟨u, k, c, hk, hc', st, ku, ex⟩ :=
    Winner.scan_run (s := s) (t := s) probeAt hp (fun _ => rfl) hn key
      (by rw [cnt, w, BitVec.ofNat_toNat, BitVec.setWidth_eq]) ptr stride
  rw [sameScan _ hn] at ex
  have ht := lt_of_le_of_lt (Nat.div_le_self gd.pos.nat (2^(htBitOffset l+htHeight l))) (Short.pos_lt gd.pos)
  have f := a0.lookup (tree := htTree l.val gd.pos.nat) l.isLt ht
  cases hidx : Retry.scan s0 (recordAt l.val) (w (htTree l.val gd.pos.nat)) (Retry.cell s0 (0x18040+8*l)).toNat with
  | none =>
    rw [hidx] at f ex
    cases e : cache.wins.lookup (l.val, htTree l.val gd.pos.nat) <;> rw [e] at f
    · have sj := step_jal jMiss rfl ex
      exact ⟨_, k+1, c+1, by omega, by omega, st.trans sj, ku.1, ku.2, rfl⟩
    · contradiction
  | some idx =>
    rw [hidx] at f ex
    cases e : cache.wins.lookup (l.val, htTree l.val gd.pos.nat) <;> rw [e] at f
    · contradiction
    · have sj := step_jal jHit rfl ex.1
      exact ⟨_, k+1, c+1, by omega, by omega, st.trans sj, ku.1, ku.2, rfl, idx,
        lt_of_lt_of_le (Winner.index_lt _ _ _ _ _ hidx) hn, ex.2, f⟩

private theorem helper_target (l : Fin 3) (pc0 : Word) (op : BitVec 32) (off : BitVec 21)
    (h : (pc0, op, off) =
      ![(0x4b8c#64, 0x4dc000ef#32, 0x4dc), (0x4b94#64, 0x4b0000ef#32, 0x4b0), (0x4b9c#64, 0x484000ef#32, 0x484)] l ∨
      (pc0, op, off) =
      ![(0x4be0#64, 0x488000ef#32, 0x488), (0x4be8#64, 0x45c000ef#32, 0x45c), (0x4bf0#64, 0x430000ef#32, 0x430)] l) :
    decodeInstruction op = some (.base (.JAL .x1 off)) ∧ pc0 + signExtend21 off = Winner.helperPC l := by
  rcases h with h | h <;> fin_cases l <;> cases h <;> exact ⟨rfl, rfl⟩

private theorem gen_setPC {l : Fin 4} {tr i src dst : Nat} {co : S54F.Sends}
    {s : MachineState} {pc : Word}
    (g : GenAt l tr i src dst co 0 (fun _ _ => 0) s) :
    GenAt l tr i src dst co 0 (fun _ _ => 0) (s.setPC pc) :=
  ⟨fun j hj => by simpa [NodeAt] using g.inputs j hj,
   Buffers.init (s := s.setPC pc) (table_keep_high g.bufs.ro fun _ _ => rfl) g.bufs.treeWord g.zeros
     (fun j hj => (g.bufs.pairs j hj).treeWord)
     (fun j hj pad => by
       have low := (g.bufs.pairs j hj).snd (.inl pad)
       rw [S54F.Row.pair, if_pos pad] at low
       exact ⟨low.1, low.2⟩),
   g.zeros, g.outs, g.x5, g.x9, g.x11, g.x12, g.x21, g.x22, g.x23, g.x24, g.x25, g.x26, g.x27⟩

private theorem hitDisp_run (hc : CodeAt im 0x4b00#64 preCommon) (shared : CodeAt im 0x5020 Winner.helpers)
    (hp : s.pc = 0x4b7c#64) (hl29 : s.getReg .x29 = w l.val)
    (tr : s.getReg .x18 = w tree) (leaf : s.getReg .x19 = w lf) (hl : lf < htN l)
    (start : Winner.Input l lf co s) (ro : Table l s) :
    ∃ t k, k ≤ 51 ∧ Steps im s k (k+6) t ∧ t.pc = 0x4ba0#64 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x18 = s.getReg .x18 ∧
      t.getReg .x19 = s.getReg .x19 ∧ t.getReg .x20 = s.getReg .x20 ∧
      MemEqOutside chRng s t ∧ t.getReg .x8 = Link.savedEntry (layer l) ∧
      GenAt (layer l) tree lf (leafSrc (layer l) lf) (leafDst lf)
        (startOf l co lf) 0 (fun _ _ => 0) t ∧ Trace.Cursor (layer l) (Trace.first (layer l) lf) t := by
  have c0 : CodeAt im 0x4b7c#64 (preHit.take 2) := CodeAt.sub hc 31 2 (by decide)
  have c1 : CodeAt im 0x4b84#64 ((preHit.drop 2).take 2) := CodeAt.sub hc 33 2 (by decide)
  have s0 := symRun_sound hd0 c0 s hp (by simp [Result.obligs, hd0.res, Oblig.all])
  let u := hd0.res.toState s
  have hs0 : Steps im s 2 2 u := s0
  have memU : ∀ q, u.getMem q = s.getMem q := fun _ => rfl
  have rU : RegsPreserved [.x6] s u := fun r hr => by
    cases r <;> first | rfl | exact absurd (by decide) hr
  have inpU : Winner.Input l lf co u := fun i hi => by simpa [NodeAt, memU] using start i hi
  have roU : Table l u := table_keep_high ro (fun _ _ => memU _)
  fin_cases l
  · have pu : u.pc = 0x4b84#64 := by simp [u, Result.toState, hd0.res, E.eval, CmpOp.eval, hl29]
    have s1 := symRun_sound hd1 c1 u pu (by simp [Result.obligs, hd1.res, Oblig.all])
    let v := hd1.res.toState u
    have hs1 : Steps im u 2 2 v := s1
    have rV : RegsPreserved [.x6] u v := fun r hr => by
      cases r <;> first | rfl | exact absurd (by decide) hr
    have memV : ∀ q, v.getMem q = s.getMem q := memU
    have inpV : Winner.Input 0 lf co v := inpU
    have roV : Table 0 v := roU
    have pv : v.pc = 0x4b8c#64 := by simp [v, Result.toState, hd1.res, RegFile.get, E.eval, CmpOp.eval, rU .x29 (by decide), hl29]; decide
    have call : CodeAt im 0x4b8c#64 [0x4dc000ef#32] := CodeAt.sub hc 35 1 (by decide)
    have j : CodeAt im 0x4b90#64 [0x0100006f#32] := CodeAt.sub hc 36 1 (by decide)
    obtain ⟨w, k, hk, sw, pw, sp, tv, iv, kv, mw, en, g, cur⟩ :=
      Winner.shared_call (l := 0) (callPC := 0x4b8c#64) (off := 0x4dc) shared call rfl rfl pv
        ((rV .x18 (by decide)).trans ((rU .x18 (by decide)).trans tr))
        ((rV .x19 (by decide)).trans ((rU .x19 (by decide)).trans leaf)) hl inpV roV
    have sj := step_jal (off := 0x10) j rfl pw
    refine ⟨_, 2+2+k+1, by omega, Steps.of_eq (((hs0.trans hs1).trans sw).trans sj) rfl (by omega), rfl,
      sp.trans ((rV .x2 (by decide)).trans (rU .x2 (by decide))),
      tv.trans ((rV .x18 (by decide)).trans (rU .x18 (by decide))),
      iv.trans ((rV .x19 (by decide)).trans (rU .x19 (by decide))),
      kv.trans ((rV .x20 (by decide)).trans (rU .x20 (by decide))),
      fun q hq => (mw q hq).trans (memV q), en, by dsimp only; exact gen_setPC g, by dsimp only; exact cur⟩
  · have pu : u.pc = 0x4b94#64 := by simp [u, Result.toState, hd0.res, E.eval, CmpOp.eval, hl29]
    have call : CodeAt im 0x4b94#64 [0x4b0000ef#32] := CodeAt.sub hc 37 1 (by decide)
    have j : CodeAt im 0x4b98#64 [0x0080006f#32] := CodeAt.sub hc 38 1 (by decide)
    obtain ⟨w, k, hk, sw, pw, sp, tv, iv, kv, mw, en, g, cur⟩ :=
      Winner.shared_call (l := 1) (callPC := 0x4b94#64) (off := 0x4b0) shared call rfl rfl pu
        ((rU .x18 (by decide)).trans tr) ((rU .x19 (by decide)).trans leaf) hl inpU roU
    have sj := step_jal (off := 0x8) j rfl pw
    refine ⟨_, 2+k+1, by omega, Steps.of_eq ((hs0.trans sw).trans sj) rfl (by omega), rfl,
      sp.trans (rU .x2 (by decide)),
      tv.trans (rU .x18 (by decide)),
      iv.trans (rU .x19 (by decide)),
      kv.trans (rU .x20 (by decide)),
      fun q hq => (mw q hq).trans (memU q), en, by dsimp only; exact gen_setPC g, by dsimp only; exact cur⟩
  · have pu : u.pc = 0x4b84#64 := by simp [u, Result.toState, hd0.res, E.eval, CmpOp.eval, hl29]; decide
    have s1 := symRun_sound hd1 c1 u pu (by simp [Result.obligs, hd1.res, Oblig.all])
    let v := hd1.res.toState u
    have hs1 : Steps im u 2 2 v := s1
    have rV : RegsPreserved [.x6] u v := fun r hr => by
      cases r <;> first | rfl | exact absurd (by decide) hr
    have memV : ∀ q, v.getMem q = s.getMem q := memU
    have inpV : Winner.Input 2 lf co v := inpU
    have roV : Table 2 v := roU
    have pv : v.pc = 0x4b9c#64 := by simp [v, Result.toState, hd1.res, RegFile.get, E.eval, CmpOp.eval, rU .x29 (by decide), hl29]
    have call : CodeAt im 0x4b9c#64 [0x484000ef#32] := CodeAt.sub hc 39 1 (by decide)
    obtain ⟨w, k, hk, sw, pw, sp, tv, iv, kv, mw, en, g, cur⟩ :=
      Winner.shared_call (l := 2) (callPC := 0x4b9c#64) (off := 0x484) shared call rfl rfl pv
        ((rV .x18 (by decide)).trans ((rU .x18 (by decide)).trans tr))
        ((rV .x19 (by decide)).trans ((rU .x19 (by decide)).trans leaf)) hl inpV roV
    refine ⟨w, 2+2+k, by omega, Steps.of_eq ((hs0.trans hs1).trans sw) rfl (by omega), pw,
      sp.trans ((rV .x2 (by decide)).trans (rU .x2 (by decide))),
      tv.trans ((rV .x18 (by decide)).trans (rU .x18 (by decide))),
      iv.trans ((rV .x19 (by decide)).trans (rU .x19 (by decide))),
      kv.trans ((rV .x20 (by decide)).trans (rU .x20 (by decide))),
      fun q hq => (mw q hq).trans (memV q), en, by dsimp only; exact gen_setPC g, by dsimp only; exact cur⟩

private theorem init_frame_x29 (pc : Word) (s : MachineState) :
    MemEqOutside chRng s (Winner.buf.res.st.toState s pc) := by
  apply SymState.memEqOutside
  have avoid (a b : Word) (ha : ∀ r ∈ chRng, a.toNat < r.1 ∨ r.2 ≤ a.toNat)
      (hb : (0x1000 ≤ b.toNat ∧ b.toNat < 0x1060) ∨ (0x3600 ≤ b.toNat ∧ b.toNat < 0x38d0)) :
      a ≠ b := by
    rintro rfl; simp [chRng] at ha; omega
  intro kv hk a ha
  apply avoid a _ ha
  simp only [Winner.buf.res, List.mem_cons, List.not_mem_nil, or_false] at hk
  repeat' rcases hk with rfl | hk
  all_goals simp only [Addr.eval]; decide

private theorem shared_call_x29 {callPC : Word} {op : BitVec 32} {off : BitVec 21}
    (shared : CodeAt im 0x5020 Winner.helpers)
    (hc : CodeAt im callPC [op]) (dec : decodeInstruction op = some (.base (.JAL .x1 off)))
    (target : callPC + signExtend21 off = Winner.helperPC l) (hp : s.pc = callPC)
    (tr : s.getReg .x18 = w tree) (leaf : s.getReg .x19 = w i)
    (hi : i < htN l) (start : Winner.Input l i co s) (ro : Table l s) :
    ∃ t k, k ≤ 45 ∧ Steps im s k (k+6) t ∧ t.pc = callPC+4 ∧ t.getReg .x2 = s.getReg .x2 ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = s.getReg .x19 ∧
      t.getReg .x20 = s.getReg .x20 ∧ t.getReg .x29 = s.getReg .x29 ∧
      MemEqOutside chRng s t ∧ t.getReg .x8 = Link.savedEntry (layer l) ∧
      GenAt (layer l) tree i (leafSrc (layer l) i) (leafDst i)
        (startOf l co i) 0 (fun _ _ => 0) t ∧ Trace.Cursor (layer l) (Trace.first (layer l) i) t := by
  have jump := Steps.of_jal_ra ((CodeAt.fetch_at hc 0 op rfl s
    (hp.trans (BitVec.add_zero _).symm)).trans dec)
  rw [hp, target] at jump
  let a := (s.setReg .x1 (callPC+4)).setPC (Winner.helperPC l)
  change Steps im s 1 1 a at jump
  have dst : a.getReg .x19 * 72#64 + 0xd4000#64 = w (leafDst i) := by
    change s.getReg .x19 * w 72 + w 0xd4000 = _
    rw [leaf, w, w, w, w, bv_ofNat_mul, bv_ofNat_add]; congr 1; unfold leafDst; omega
  have src : a.getReg .x19 * w (24*htL l) + w 0x50000 = w (leafSrc (layer l) i) := by
    change s.getReg .x19 * w (24*htL l) + w 0x50000 = _
    rw [leaf, w, w, w, w, bv_ofNat_mul, bv_ofNat_add]; congr 1; unfold leafSrc CosetNTT.chains layer; dsimp; ring
  have last : CodeAt im 0x5088 Winner.initSuffix := CodeAt.sub shared 26 9 (by decide)
  have params : ∃ v k, k ≤ 18 ∧ Steps im a k (k+6) v ∧ v.pc = 0x50ac ∧ v.getReg .x1 = a.getReg .x1 ∧
      v.getReg .x2 = a.getReg .x2 ∧ v.getReg .x18 = a.getReg .x18 ∧
      v.getReg .x19 = a.getReg .x19 ∧ v.getReg .x20 = a.getReg .x20 ∧ v.getReg .x29 = a.getReg .x29 ∧
      (∀ q, v.getMem q = a.getMem q) ∧ Winner.Params l i v := by
    fin_cases l
    · have pre := symRun_reloc Winner.p0 rfl (CodeAt.sub shared 18 8 (by decide)) a rfl trivial
      let v0 := Winner.p0.res.st.toState a (Winner.p0.res.pc.eval a + (0x5068#64 - 0x1000#64))
      have post := symRun_reloc Winner.initEnd rfl last v0 rfl trivial
      exact ⟨_, 17, by decide, pre.trans post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl,
        rfl, dst, src, rfl, congrArg (fun x : Word => (w 0 <<< 12) ||| (x <<< 16)) leaf, rfl⟩
    · have pre := symRun_reloc Winner.p1 rfl (CodeAt.sub shared 9 9 (by decide)) a rfl trivial
      let v0 := Winner.p1.res.st.toState a (Winner.p1.res.pc.eval a + (0x5044#64 - 0x1000#64))
      have post := symRun_reloc Winner.initEnd rfl last v0 rfl trivial
      exact ⟨_, 18, by decide, pre.trans post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl,
        rfl, dst, src, rfl, congrArg (fun x : Word => (w 1 <<< 12) ||| (x <<< 16)) leaf, rfl⟩
    · have pre := symRun_reloc Winner.p2 rfl (CodeAt.sub shared 0 9 (by decide)) a rfl trivial
      let v0 := Winner.p2.res.st.toState a (Winner.p2.res.pc.eval a + (0x5020#64 - 0x1000#64))
      have post := symRun_reloc Winner.initEnd rfl last v0 rfl trivial
      exact ⟨_, 18, by decide, pre.trans post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl,
        rfl, dst, src, rfl, congrArg (fun x : Word => (w 2 <<< 12) ||| (x <<< 16)) leaf, rfl⟩
  obtain ⟨v, k, hk, sv, pv, ra, sp, tv, iv, kv, x29v, mv, args⟩ := params
  have ini : CodeAt im 0x50ac Winner.init := CodeAt.sub shared 35 25 (by decide)
  have ret : CodeAt im 0x5110 [0x00008067#32] := CodeAt.sub shared 60 1 (by decide)
  have stepI := symRun_reloc Winner.buf rfl ini v pv (by simp only [Result.obligs, Winner.buf.res, Oblig.all])
  let u := Winner.buf.res.st.toState v (Winner.buf.res.pc.eval v + (0x50ac#64 - 0x1000#64))
  have hstepI : Steps im v 25 25 u := stepI
  have mU := init_frame_x29 (Winner.buf.res.pc.eval v + (0x50ac#64 - 0x1000#64)) v
  have back : u.getReg .x1 &&& ~~~1#64 = callPC+4 := by
    change v.getReg .x1 &&& ~~~1#64 = _
    rw [ra]
    change (callPC+4) &&& ~~~1#64 = callPC+4
    apply bv_and_not_one_of_even
    have := hc.2.1; rw [BitVec.toNat_add]; change (callPC.toNat+4)%2^64%2 = 0; omega
  have ut := Steps.of_ret ret 0 rfl u (bv_reloc_pc0 0x50ac#64 100)
  rw [back] at ut
  have gU : GenAt (layer l) tree i (leafSrc (layer l) i) (leafDst i)
      (startOf l co i) 0 (fun _ _ => 0) u := by
    refine ⟨?_, ?_, ?_, fun j hj => by omega, rfl, args.out, rfl, rfl, args.src, rfl, args.tab, args.hdr, rfl, rfl, rfl⟩
    · intro j hj
      have size : (row91 (layer l)).size = htL l := by fin_cases l <;> rfl
      rw [size] at hj
      have len : htL l ≤ 22 := by fin_cases l <;> decide
      have space := TreeT.leafSpace (l := layer l) ⟨i, hi⟩
      have lo : 0x3c000 ≤ leafSrc (layer l) i := space.srcLo
      have up : leafSrc (layer l) i + 528 ≤ 0xd4000 := space.srcHi
      refine node_keep (by omega) (by simpa [NodeAt, mv] using start j hj) ?_
      intro z zlo zhi; exact (mU z (by simp [chRng]; omega)).trans (mv z)
    · apply Buffers.init
      · exact table_keep_high (table_keep_high ro (fun _ _ => mv _)) (fun q hq => mU q (by simp [chRng]; omega))
      · exact tv.trans tr
      · intro j hj; interval_cases j <;> rfl
      · intro j hj
        have max : (row91 (layer l)).m + 3 ≤ 10 := by fin_cases l <;> decide
        have : j < 10 := by omega
        interval_cases j <;> exact tv.trans tr
      · intro j _ pad
        have : j = 6 := by
          fin_cases l <;> first | change j < 6 ∧ 12 ≤ 2*j+1 at pad; omega
                                | change j < 7 ∧ 13 ≤ 2*j+1 at pad; omega
        subst j; exact ⟨rfl, rfl⟩
    · intro j hj; interval_cases j <;> rfl
  have curU : Trace.Cursor (layer l) (Trace.first (layer l) i) u := by
    have low : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
    simp only [Trace.Cursor, Trace.first, low, Bool.false_eq_true, if_false, Trace.wide, Nat.mul_zero, Nat.add_zero]
    exact args.cursor
  have mw : MemEqOutside chRng s u := fun q hq => (mU q hq).trans (mv q)
  have htot : Steps im s (1 + k + 25 + 1) (1 + (k + 6) + 25 + 1) (u.setPC (callPC + 4)) :=
    ((jump.trans sv).trans hstepI).trans ut
  have fin (t0 : MachineState)
      (hs : Steps im s (1 + k + 25 + 1) (1 + (k + 6) + 25 + 1) (t0.setPC (callPC + 4)))
      (sp0 : t0.getReg .x2 = s.getReg .x2) (tv0 : t0.getReg .x18 = s.getReg .x18)
      (iv0 : t0.getReg .x19 = s.getReg .x19) (kv0 : t0.getReg .x20 = s.getReg .x20)
      (x290 : t0.getReg .x29 = s.getReg .x29) (mw0 : MemEqOutside chRng s t0)
      (en0 : t0.getReg .x8 = Link.savedEntry (layer l))
      (g0 : GenAt (layer l) tree i (leafSrc (layer l) i) (leafDst i) (startOf l co i) 0 (fun _ _ => 0) t0)
      (cur0 : Trace.Cursor (layer l) (Trace.first (layer l) i) t0) :
      ∃ t k, k ≤ 45 ∧ Steps im s k (k+6) t ∧ t.pc = callPC+4 ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = s.getReg .x19 ∧
        t.getReg .x20 = s.getReg .x20 ∧ t.getReg .x29 = s.getReg .x29 ∧
        MemEqOutside chRng s t ∧ t.getReg .x8 = Link.savedEntry (layer l) ∧
        GenAt (layer l) tree i (leafSrc (layer l) i) (leafDst i)
          (startOf l co i) 0 (fun _ _ => 0) t ∧ Trace.Cursor (layer l) (Trace.first (layer l) i) t :=
    ⟨t0.setPC (callPC + 4), 1+k+25+1, by omega, Steps.of_eq hs rfl (by omega), rfl,
      sp0, tv0, iv0, kv0, x290, (by intro q hq; rw [MachineState.getMem_setPC]; exact mw0 q hq),
      en0, Trace.Compact.leave_gen (callPC + 4) g0, cur0⟩
  exact fin u htot sp tv iv kv x29v mw args.entry gU curU

private theorem freshDisp_run (hc : CodeAt im 0x4b00#64 preCommon) (shared : CodeAt im 0x5020 Winner.helpers)
    (hp : s.pc = 0x4bd0#64) (hl29 : s.getReg .x29 = w l.val)
    (tr : s.getReg .x18 = w tree) (leaf : s.getReg .x19 = w i) (hi : i < htN l)
    (start : Winner.Input l i co s) (ro : Table l s) :
    ∃ t k, k ≤ 51 ∧ Steps im s k (k+6) t ∧ t.pc = 0x4bf4#64 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x18 = s.getReg .x18 ∧
      t.getReg .x19 = s.getReg .x19 ∧ t.getReg .x20 = s.getReg .x20 ∧ t.getReg .x29 = s.getReg .x29 ∧
      MemEqOutside chRng s t ∧ t.getReg .x8 = Link.savedEntry (layer l) ∧
      GenAt (layer l) tree i (leafSrc (layer l) i) (leafDst i)
        (startOf l co i) 0 (fun _ _ => 0) t ∧ Trace.Cursor (layer l) (Trace.first (layer l) i) t := by
  have c0 : CodeAt im 0x4bd0#64 ((preFresh.drop 2).take 2) := CodeAt.sub hc 52 2 (by decide)
  have c1 : CodeAt im 0x4bd8#64 ((preFresh.drop 4).take 2) := CodeAt.sub hc 54 2 (by decide)
  have s0 := symRun_sound fd0 c0 s hp (by simp [Result.obligs, fd0.res, Oblig.all])
  let u := fd0.res.toState s
  have hs0 : Steps im s 2 2 u := s0
  have memU : ∀ q, u.getMem q = s.getMem q := fun _ => rfl
  have rU : RegsPreserved [.x6] s u := fun r hr => by
    cases r <;> first | rfl | exact absurd (by decide) hr
  have inpU : Winner.Input l i co u := fun k hk => by simpa [NodeAt, memU] using start k hk
  have roU : Table l u := table_keep_high ro (fun _ _ => memU _)
  fin_cases l
  · have pu : u.pc = 0x4bd8#64 := by simp [u, Result.toState, fd0.res, E.eval, CmpOp.eval, hl29]
    have s1 := symRun_sound fd1 c1 u pu (by simp [Result.obligs, fd1.res, Oblig.all])
    let v := fd1.res.toState u
    have hs1 : Steps im u 2 2 v := s1
    have rV : RegsPreserved [.x6] u v := fun r hr => by
      cases r <;> first | rfl | exact absurd (by decide) hr
    have memV : ∀ q, v.getMem q = s.getMem q := memU
    have inpV : Winner.Input 0 i co v := inpU
    have roV : Table 0 v := roU
    have pv : v.pc = 0x4be0#64 := by simp [v, Result.toState, fd1.res, RegFile.get, E.eval, CmpOp.eval, rU .x29 (by decide), hl29]; decide
    obtain ⟨w, k, hk, sw, pw, sp, tv, iv, kv, x29v, mw, en, g, cur⟩ :=
      shared_call_x29 (l := 0) (callPC := 0x4be0#64) (off := 0x488) shared (CodeAt.sub hc 56 1 (by decide)) rfl rfl pv
        ((rV .x18 (by decide)).trans ((rU .x18 (by decide)).trans tr))
        ((rV .x19 (by decide)).trans ((rU .x19 (by decide)).trans leaf)) hi inpV roV
    have sj := step_jal (off := 0x10) (CodeAt.sub hc 57 1 (by decide)) rfl pw
    refine ⟨_, 2+2+k+1, by omega, Steps.of_eq (((hs0.trans hs1).trans sw).trans sj) rfl (by omega), rfl,
      sp.trans ((rV .x2 (by decide)).trans (rU .x2 (by decide))),
      tv.trans ((rV .x18 (by decide)).trans (rU .x18 (by decide))),
      iv.trans ((rV .x19 (by decide)).trans (rU .x19 (by decide))),
      kv.trans ((rV .x20 (by decide)).trans (rU .x20 (by decide))),
      x29v.trans ((rV .x29 (by decide)).trans (rU .x29 (by decide))),
      fun q hq => (mw q hq).trans (memV q), en, by dsimp only; exact gen_setPC g, by dsimp only; exact cur⟩
  · have pu : u.pc = 0x4be8#64 := by simp [u, Result.toState, fd0.res, E.eval, CmpOp.eval, hl29]
    obtain ⟨w, k, hk, sw, pw, sp, tv, iv, kv, x29v, mw, en, g, cur⟩ :=
      shared_call_x29 (l := 1) (callPC := 0x4be8#64) (off := 0x45c) shared (CodeAt.sub hc 58 1 (by decide)) rfl rfl pu
        ((rU .x18 (by decide)).trans tr) ((rU .x19 (by decide)).trans leaf) hi inpU roU
    have sj := step_jal (off := 0x8) (CodeAt.sub hc 59 1 (by decide)) rfl pw
    refine ⟨_, 2+k+1, by omega, Steps.of_eq ((hs0.trans sw).trans sj) rfl (by omega), rfl,
      sp.trans (rU .x2 (by decide)),
      tv.trans (rU .x18 (by decide)),
      iv.trans (rU .x19 (by decide)),
      kv.trans (rU .x20 (by decide)),
      x29v.trans (rU .x29 (by decide)),
      fun q hq => (mw q hq).trans (memU q), en, by dsimp only; exact gen_setPC g, by dsimp only; exact cur⟩
  · have pu : u.pc = 0x4bd8#64 := by simp [u, Result.toState, fd0.res, E.eval, CmpOp.eval, hl29]; decide
    have s1 := symRun_sound fd1 c1 u pu (by simp [Result.obligs, fd1.res, Oblig.all])
    let v := fd1.res.toState u
    have hs1 : Steps im u 2 2 v := s1
    have rV : RegsPreserved [.x6] u v := fun r hr => by
      cases r <;> first | rfl | exact absurd (by decide) hr
    have memV : ∀ q, v.getMem q = s.getMem q := memU
    have inpV : Winner.Input 2 i co v := inpU
    have roV : Table 2 v := roU
    have pv : v.pc = 0x4bf0#64 := by simp [v, Result.toState, fd1.res, RegFile.get, E.eval, CmpOp.eval, rU .x29 (by decide), hl29]
    obtain ⟨w, k, hk, sw, pw, sp, tv, iv, kv, x29v, mw, en, g, cur⟩ :=
      shared_call_x29 (l := 2) (callPC := 0x4bf0#64) (off := 0x430) shared (CodeAt.sub hc 60 1 (by decide)) rfl rfl pv
        ((rV .x18 (by decide)).trans ((rU .x18 (by decide)).trans tr))
        ((rV .x19 (by decide)).trans ((rU .x19 (by decide)).trans leaf)) hi inpV roV
    refine ⟨w, 2+2+k, by omega, Steps.of_eq ((hs0.trans hs1).trans sw) rfl (by omega), pw,
      sp.trans ((rV .x2 (by decide)).trans (rU .x2 (by decide))),
      tv.trans ((rV .x18 (by decide)).trans (rU .x18 (by decide))),
      iv.trans ((rV .x19 (by decide)).trans (rU .x19 (by decide))),
      kv.trans ((rV .x20 (by decide)).trans (rU .x20 (by decide))),
      x29v.trans ((rV .x29 (by decide)).trans (rU .x29 (by decide))),
      fun q hq => (mw q hq).trans (memV q), en, by dsimp only; exact gen_setPC g, by dsimp only; exact cur⟩

private theorem hitTail_run (hc : CodeAt im 0x4b00#64 preCommon) (hp : s.pc = 0x4ba4#64)
    (spill : s.getMem 0x4ffe8#64 = w l.val) :
    ∃ t k, k ≤ 7 ∧ Steps im s k k t ∧ t.pc = hitExitPC l ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x20 = s.getReg .x20 ∧
      ∀ q, t.getMem q = s.getMem q := by
  have c0 : CodeAt im 0x4ba4#64 (preHit.drop 10 |>.take 4) := CodeAt.sub hc 41 4 (by decide)
  have c1 : CodeAt im 0x4bb4#64 (preHit.drop 14 |>.take 2) := CodeAt.sub hc 45 2 (by decide)
  have s0 := symRun_sound ht0 c0 s hp (by simp [Result.obligs, ht0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
  let u := ht0.res.toState s
  have x29 : u.getReg .x29 = w l.val := by
    simp only [u, Result.toState, SymState.toState_getReg, ht0.res, RegFile.get, E.eval, BinOp.eval, spill]
  fin_cases l
  · have pu : u.pc = 0x4bb4#64 := by simp [u, Result.toState, ht0.res, RegFile.get, E.eval, CmpOp.eval, spill]
    have s1 := symRun_sound ht1 c1 u pu (by simp [Result.obligs, ht1.res, Oblig.all])
    let v := ht1.res.toState u
    have pv : v.pc = 0x4bbc#64 := by simp [v, Result.toState, ht1.res, RegFile.get, E.eval, CmpOp.eval, x29]; decide
    have sj := step_jal (CodeAt.sub hc 47 1 (by decide)) rfl pv
    exact ⟨_, 7, le_rfl, (s0.trans s1).trans sj, rfl, rfl, rfl, fun _ => rfl⟩
  · have pu : u.pc = 0x4bc0#64 := by simp [u, Result.toState, ht0.res, RegFile.get, E.eval, CmpOp.eval, spill]
    have sj := step_jal (CodeAt.sub hc 48 1 (by decide)) rfl pu
    exact ⟨_, 5, by decide, s0.trans sj, rfl, rfl, rfl, fun _ => rfl⟩
  · have pu : u.pc = 0x4bb4#64 := by simp [u, Result.toState, ht0.res, RegFile.get, E.eval, CmpOp.eval, spill]; decide
    have s1 := symRun_sound ht1 c1 u pu (by simp [Result.obligs, ht1.res, Oblig.all])
    let v := ht1.res.toState u
    have pv : v.pc = 0x4bc4#64 := by simp [v, Result.toState, ht1.res, RegFile.get, E.eval, CmpOp.eval, x29]
    have sj := step_jal (CodeAt.sub hc 49 1 (by decide)) rfl pv
    exact ⟨_, 7, le_rfl, (s0.trans s1).trans sj, rfl, rfl, rfl, fun _ => rfl⟩

private theorem freshPick_run (hc : CodeAt im 0x4b00#64 preCommon) (hp : s.pc = 0x4bf4#64)
    (hi : i < htN l) (hlf : lf < htN l)
    (r19 : s.getReg .x19 = w i) (r20 : s.getReg .x20 = w lf) (r8 : s.getReg .x8 = Link.savedEntry (layer l))
    (spill : s.getMem 0x4ffe8#64 = w l.val) (hl29 : s.getReg .x29 = w l.val) :
    ∃ t k, k ≤ 6 ∧ Steps im s k k t ∧ t.pc = 0x4c14#64 ∧
      t.getReg .x8 = (0x29f4#64 + BitVec.ofNat 64 (4 * Fold91.Unified.entryOff (layer l) (i == lf))) ∧
      RegsPreserved [.x6, .x8] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have bEq := step_beq (rs1 := .x19) (rs2 := .x20) (off := 32) (CodeAt.sub hc 61 1 (by decide)) rfl hp
  have rowB : htN l ≤ 992 := by fin_cases l <;> decide
  by_cases eq : i = lf
  · subst i
    rw [r19, r20, if_pos rfl] at bEq
    refine ⟨_, 1, by decide, bEq, rfl, ?_, fun _ _ => rfl, fun _ => rfl⟩
    simpa [Link.savedEntry] using r8
  · have ne : s.getReg .x19 ≠ s.getReg .x20 := by
      rw [r19, r20, ne_eq, ← BitVec.toNat_inj, w, w,
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact eq
    rw [if_neg ne] at bEq
    let u := s.setPC (0x4bf4#64 + 4)
    have c0 : CodeAt im 0x4bf8#64 ((preFresh.drop 12).take 2) := CodeAt.sub hc 62 2 (by decide)
    have s0 := symRun_sound fp0 c0 u rfl (by simp [Result.obligs, fp0.res, Oblig.all])
    let v := fp0.res.toState u
    have beqF : (i == lf) = false := beq_false_of_ne eq
    rw [beqF]
    fin_cases l
    · have pv : v.pc = 0x4c00#64 := by simp [v, Result.toState, fp0.res, E.eval, CmpOp.eval, u, hl29]
      have sE := symRun_sound fpE (CodeAt.sub hc 64 2 (by decide)) v pv (by simp [Result.obligs, fpE.res, Oblig.all])
      have sj := step_jal (CodeAt.sub hc 66 1 (by decide)) rfl (show (fpE.res.toState v).pc = 0x4c08#64 from rfl)
      refine ⟨_, 6, le_rfl, ((bEq.trans s0).trans sE).trans sj, rfl, rfl, fun r hr => ?_, fun _ => rfl⟩
      cases r <;> first | rfl | exact absurd (by decide) hr
    · have pv : v.pc = 0x4c0c#64 := by simp [v, Result.toState, fp0.res, E.eval, CmpOp.eval, u, hl29]
      have sO := symRun_sound fpO (CodeAt.sub hc 67 2 (by decide)) v pv (by simp [Result.obligs, fpO.res, Oblig.all])
      refine ⟨_, 5, by decide, (bEq.trans s0).trans sO, rfl, rfl, fun r hr => ?_, fun _ => rfl⟩
      cases r <;> first | rfl | exact absurd (by decide) hr
    · have pv : v.pc = 0x4c00#64 := by simp [v, Result.toState, fp0.res, E.eval, CmpOp.eval, u, hl29]; decide
      have sE := symRun_sound fpE (CodeAt.sub hc 64 2 (by decide)) v pv (by simp [Result.obligs, fpE.res, Oblig.all])
      have sj := step_jal (CodeAt.sub hc 66 1 (by decide)) rfl (show (fpE.res.toState v).pc = 0x4c08#64 from rfl)
      refine ⟨_, 6, le_rfl, ((bEq.trans s0).trans sE).trans sj, rfl, rfl, fun r hr => ?_, fun _ => rfl⟩
      cases r <;> first | rfl | exact absurd (by decide) hr

private theorem freshNext_run (hc : CodeAt im 0x4b00#64 preCommon) (hp : s.pc = 0x4c18#64)
    (hi : i < htN l) (r19 : s.getReg .x19 = w i) (spill : s.getMem 0x4ffe8#64 = w l.val) :
    ∃ t k, k ≤ 8 ∧ Steps im s k k t ∧ t.pc = (if i + 1 = htN l then 0x4c38#64 else 0x4bd0#64) ∧
      t.getReg .x19 = w (i + 1) ∧ t.getReg .x29 = w l.val ∧
      RegsPreserved [.x4, .x6, .x7, .x19, .x29] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have c0 : CodeAt im 0x4c18#64 ((preFresh.drop 20).take 6) := CodeAt.sub hc 70 6 (by decide)
  have s0 := symRun_sound fn0 c0 s hp (by simp [Result.obligs, fn0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
  let u := fn0.res.toState s
  have x29 : u.getReg .x29 = w l.val := by
    simp only [u, Result.toState, SymState.toState_getReg, fn0.res, RegFile.get, E.eval, BinOp.eval, spill]
  have x19 : u.getReg .x19 = w (i + 1) := by
    change s.getReg .x19 + 1#64 = _
    rw [r19, w, w, BitVec.ofNat_add]
  have rowB : htN l ≤ 992 := by fin_cases l <;> decide
  have rU : RegsPreserved [.x4, .x6, .x7, .x19, .x29] s u := fun r hr => by
    cases r <;> first | rfl | exact absurd (by decide) hr
  fin_cases l
  · have pu : u.pc = 0x4c34#64 := by simp [u, Result.toState, fn0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, spill]
    have b := step_bne (CodeAt.sub hc 77 1 (by decide)) rfl pu
    have eq : u.getReg .x19 ≠ u.getReg .x6 ↔ i + 1 ≠ htN 0 := by
      rw [x19, show u.getReg .x6 = w (htN 0) from rfl, ne_eq, ne_eq, ← BitVec.toNat_inj,
        w, w, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    refine ⟨_, 7, by decide, s0.trans b, ?_, x19, x29, rU, fun _ => rfl⟩
    change (if u.getReg .x19 ≠ u.getReg .x6 then 0x4bd0#64 else 0x4c38#64) = _
    by_cases h : i + 1 = htN 0
    · rw [if_pos h, if_neg (by rw [eq]; exact not_not.mpr h)]
    · rw [if_neg h, if_pos ((eq).mpr h)]
  · have pu : u.pc = 0x4c30#64 := by simp [u, Result.toState, fn0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, spill]
    have a := step_addi (CodeAt.sub hc 76 1 (by decide)) rfl pu
    let v := (u.setReg .x6 (u.getReg .x0 + signExtend12 992)).setPC (0x4c30#64 + 4)
    have b := step_bne (CodeAt.sub hc 77 1 (by decide)) rfl (s := v) rfl
    have eq : v.getReg .x19 ≠ v.getReg .x6 ↔ i + 1 ≠ htN 1 := by
      rw [show v.getReg .x19 = w (i + 1) from x19, show v.getReg .x6 = w (htN 1) from rfl,
        ne_eq, ne_eq, ← BitVec.toNat_inj, w, w, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    refine ⟨_, 8, le_rfl, (s0.trans a).trans b, ?_, x19, x29, fun r hr => ?_, fun _ => rfl⟩
    · change (if v.getReg .x19 ≠ v.getReg .x6 then 0x4bd0#64 else 0x4c38#64) = _
      by_cases h : i + 1 = htN 1
      · rw [if_pos h, if_neg (by rw [eq]; exact not_not.mpr h)]
      · rw [if_neg h, if_pos ((eq).mpr h)]
    · exact (by cases r <;> first | rfl | exact absurd (by decide) hr : v.getReg r = u.getReg r).trans (rU r hr)
  · have pu : u.pc = 0x4c34#64 := by simp [u, Result.toState, fn0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, spill]; decide
    have b := step_bne (CodeAt.sub hc 77 1 (by decide)) rfl pu
    have eq : u.getReg .x19 ≠ u.getReg .x6 ↔ i + 1 ≠ htN 2 := by
      rw [x19, show u.getReg .x6 = w (htN 2) from rfl, ne_eq, ne_eq, ← BitVec.toNat_inj,
        w, w, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    refine ⟨_, 7, by decide, s0.trans b, ?_, x19, x29, rU, fun _ => rfl⟩
    change (if u.getReg .x19 ≠ u.getReg .x6 then 0x4bd0#64 else 0x4c38#64) = _
    by_cases h : i + 1 = htN 2
    · rw [if_pos h, if_neg (by rw [eq]; exact not_not.mpr h)]
    · rw [if_neg h, if_pos ((eq).mpr h)]

private theorem leaf_cycles_eq (l : Fin 3) (b : Bool) :
    Fold91.Unified.unifiedLeafCycles (layer l) b =
      if b then (if l.val = 1 then 158214 else 190448)
      else (if l.val = 1 then 145942 else 175719) := by
  fin_cases l <;> cases b <;> dsimp only
  · exact unified_ord_cycles_0
  · exact unified_tr_cycles_0
  · exact unified_ord_cycles_1
  · exact unified_tr_cycles_1
  · exact unified_ord_cycles_2
  · exact unified_tr_cycles_2

private theorem writes_of_gen {s t : MachineState} {i lf : Nat} (hi : i < htN l)
    (fr : MemEqOutside (genRange (leafDst i)) s t) : Writes l lf i s t := by
  have sp := TreeT.leafSpace (l := layer l) ⟨i, hi⟩
  have hlo : 0xd4000 ≤ leafDst i := sp.dstLo
  have hhi : leafDst i + 72 ≤ 0x100000 := sp.dstHi
  intro q h1 h2 h3 _
  apply fr; simp [genRange, chRng]; omega

private theorem writes_of_trace {s t : MachineState} {lf : Nat} (hlf : lf < htN l)
    (fr : MemEqOutside (Trace.frame (layer l) (leafDst lf)) s t) : Writes l lf lf s t := by
  have low : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
  have sp := TreeT.leafSpace (l := layer l) ⟨lf, hlf⟩
  have hlo : 0xd4000 ≤ leafDst lf := sp.dstLo
  have hhi : leafDst lf + 72 ≤ 0x100000 := sp.dstHi
  intro q h1 h2 h3 h4
  apply fr; simp [Trace.frame, Trace.slab, low, genRange, chRng]; omega

private theorem writes_trans {s t u : MachineState} {i lf : Nat}
    (a : Writes l lf i s t) (b : Writes l lf (i+1) t u) : Writes l lf i s u := by
  intro q h1 h2 h3 h4
  have h3' : q.toNat < leafDst (i+1) ∨ 0x100000 ≤ q.toNat := by unfold leafDst at h3 ⊢; omega
  have h4' : q.toNat < SFit.activeBase l ∨ SFit.activeBase (l.val+1) ≤ q.toNat ∨ lf < i+1 := by omega
  exact (b q h1 h2 h3' h4').trans (a q h1 h2 h3 h4)

private theorem preHit_run (hc : CodeAt im 0x4b00#64 preCommon) (shared : CodeAt im 0x5020 Winner.helpers)
    (sites : Link.SavedAt im) (hp : s.pc = 0x4b7c#64) (hl29 : s.getReg .x29 = w l.val)
    (spill : s.getMem 0x4ffe8#64 = w l.val) (tr : s.getReg .x18 = w tree)
    (leaf : s.getReg .x19 = w lf) (hl : lf < htN l)
    (start : Winner.Input l lf co s) (ro : Table l s) :
    SimRun im s (htLeafM l tree lf co true) (59 + Fold91.Unified.unifiedLeafSteps (layer l) true)
      fun t y c => t.pc = hitExitPC l ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x20 = s.getReg .x20 ∧
        MemEqOutside (Trace.frame (layer l) (leafDst lf)) s t ∧
        Trace.Recorded (layer l) lf y.2 t ∧ y.1.length = 3 ∧
        (∀ k < 3, NodeAt t (w (leafDst lf + 24 * k)) (y.1.getD k 0)) ∧
        c.cycles ≤ 65 + Fold91.Unified.unifiedLeafCycles (layer l) true ∧
        c.calls = (savedCost l lf).calls ∧ c.blocks = (savedCost l lf).blocks := by
  obtain ⟨v, k, hk, sv, pv, sp1, _, _, kv, mv, en, g, cur⟩ :=
    hitDisp_run hc shared hp hl29 tr leaf hl start ro
  have callAt : CodeAt im 0x4ba0#64 [0x000400e7#32] := CodeAt.sub hc 40 1 (by decide)
  have act := Winner.active_call (jalrPC := 0x4ba0#64) sites callAt pv en hl g cur
  have spV : v.getMem 0x4ffe8#64 = w l.val := (mv _ (by simp [chRng])).trans spill
  refine (SimRun.then_steps_var (M := 7) (SimRun.steps_then sv act) ?_).conseq
    (show k + (1 + Fold91.Unified.unifiedLeafSteps (layer l) true) + 7 ≤
      59 + Fold91.Unified.unifiedLeafSteps (layer l) true by omega) (fun _ _ _ x _ => x)
  rintro u y c ⟨k', ⟨pu, spu, r20u, memu, recAt, len, out, hcy, hca, hbl⟩, _, rfl⟩ _
  have spU : u.getMem 0x4ffe8#64 = w l.val := by
    have low : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
    have sp := TreeT.leafSpace (l := layer l) ⟨lf, hl⟩
    have hlo : 0xd4000 ≤ leafDst lf := sp.dstLo
    have sr := FreshRows.slab_room l
    exact (memu _ (by simp [Trace.frame, Trace.slab, low, genRange, chRng]; omega)).trans spV
  obtain ⟨t, kt, hkt, st, pt, spt, r20t, mt⟩ := hitTail_run hc (show u.pc = 0x4ba4#64 from pu) spU
  refine ⟨kt, kt, t, hkt, st, pt, spt.trans (spu.trans sp1), r20t.trans (r20u.trans kv), ?_,
    FreshRows.recorded_keep (fun q _ _ => mt q) recAt, len,
    fun j hj => by simpa [NodeAt, mt] using out j hj, ?_, ?_, ?_⟩
  · intro q hq
    refine (mt q).trans ((memu q hq).trans (mv q ?_))
    intro r hr; exact hq r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add, Nat.zero_add, hca]; rfl
  · simp only [ExecCost.add, Nat.zero_add, hbl]; rfl

private theorem preFresh_step (hc : CodeAt im 0x4b00#64 preCommon) (shared : CodeAt im 0x5020 Winner.helpers)
    (sites : Link.SavedAt im) (hp : s.pc = 0x4bd0#64) (hi : i < htN l) (hlf : lf < htN l)
    (r18 : s.getReg .x18 = w tree) (r19 : s.getReg .x19 = w i) (r20 : s.getReg .x20 = w lf)
    (r29 : s.getReg .x29 = w l.val) (spill : s.getMem 0x4ffe8#64 = w l.val)
    (mat : Matrix (layer l) co s) (ro : Table l s) :
    SimRun im s (htLeafM l tree i co (some lf == some i)) (66 + 43538) fun t y c =>
      t.pc = (if i + 1 = htN l then 0x4c38#64 else 0x4bd0#64) ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x18 = w tree ∧
      t.getReg .x19 = w (i + 1) ∧ t.getReg .x20 = w lf ∧ t.getReg .x29 = w l.val ∧
      t.getMem 0x4ffe8#64 = w l.val ∧
      Writes l lf i s t ∧ Roots i t y.1 ∧
      (if lf = i then Trace.Recorded (layer l) lf y.2 t else y.2 = []) ∧
      c.cycles ≤ (if lf = i then Fold91.Unified.unifiedLeafCycles (layer l) true + 1 + 72
                  else Fold91.Unified.unifiedLeafCycles (layer l) false + 1 + 72) ∧
      c.calls = (plainCost l).calls ∧ c.blocks = c.calls := by
  have inp : Winner.Input l i co s := fun a ha => mat i hi a ha
  obtain ⟨v, k1, hk1, sv, pv, sp1, tv1, iv1, kv1, x29v, mv1, en1, g1, cur1⟩ :=
    freshDisp_run hc shared hp r29 r18 r19 hi inp ro
  have spV : v.getMem 0x4ffe8#64 = w l.val := (mv1 _ (by simp [chRng])).trans spill
  obtain ⟨u, k2, hk2, su, pu, r8u, ru, mu⟩ :=
    freshPick_run hc pv hi hlf (iv1.trans r19) (kv1.trans r20) en1 spV (x29v.trans r29)
  have spU : u.getMem 0x4ffe8#64 = w l.val := (mu _).trans spV
  have gU : GenAt (layer l) tree i (leafSrc (layer l) i) (leafDst i)
      (startOf l co i) 0 (fun _ _ => 0) u :=
    ⟨fun a ha => by simpa [NodeAt, mu] using g1.inputs a ha,
     Buffers.init (table_keep_high g1.bufs.ro fun _ _ => mu _) ((mu _).trans g1.bufs.treeWord)
       (fun a ha => (mu _).trans (g1.zeros a ha))
       (fun a ha => (mu _).trans (g1.bufs.pairs a ha).treeWord)
       (fun a ha pad => by
         have low := (g1.bufs.pairs a ha).snd (.inl pad)
         rw [S54F.Row.pair, if_pos pad] at low; exact ⟨(mu _).trans low.1, (mu _).trans low.2⟩),
     fun a ha => (mu _).trans (g1.zeros a ha), fun a ha => by omega,
     (ru _ (by decide)).trans g1.x5, (ru _ (by decide)).trans g1.x9,
     (ru _ (by decide)).trans g1.x11, (ru _ (by decide)).trans g1.x12,
     (ru _ (by decide)).trans g1.x21, (ru _ (by decide)).trans g1.x22,
     (ru _ (by decide)).trans g1.x23, (ru _ (by decide)).trans g1.x24,
     (ru _ (by decide)).trans g1.x25, (ru _ (by decide)).trans g1.x26,
     (ru _ (by decide)).trans g1.x27⟩
  have callAt : CodeAt im 0x4c14#64 [0x000400e7#32] := CodeAt.sub hc 69 1 (by decide)
  have fetch := (CodeAt.fetch_at callAt 0 0x000400e7#32 rfl u (by simpa using pu)).trans
    (show decodeInstruction 0x000400e7#32 = some (.base (.JALR .x1 .x8 0)) from rfl)
  let tgt := 0x29f4#64 + BitVec.ofNat 64 (4 * Fold91.Unified.entryOff (layer l) (i == lf))
  let z := (u.setReg .x1 (0x4c14#64 + 4)).setPC tgt
  have stepJ : ordinaryStep u (.base (.JALR .x1 .x8 0)) = some z := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, signExtend12, r8u, tgt, z, pu]
    cases (i == lf) <;> fin_cases l <;> rfl
  have sj : Steps im u 1 1 z := Steps.step fetch stepJ (Steps.refl _)
  have raZ : z.getReg .x1 &&& ~~~1#64 = 0x4c18#64 := by change (0x4c14#64 + 4) &&& ~~~1#64 = 0x4c18#64; decide
  have gZ : GenAt (layer l) tree i (leafSrc (layer l) i) (leafDst i)
      (startOf l co i) 0 (fun _ _ => 0) z :=
    ⟨gU.inputs, Buffers.init (table_keep_high gU.bufs.ro fun _ _ => rfl) gU.bufs.treeWord gU.zeros
      (fun a ha => (gU.bufs.pairs a ha).treeWord) (fun a ha pad => by
        have low := (gU.bufs.pairs a ha).snd (.inl pad)
        rw [S54F.Row.pair, if_pos pad] at low; exact ⟨low.1, low.2⟩),
      gU.zeros, gU.outs, gU.x5, gU.x9, gU.x11, gU.x12, gU.x21, gU.x22, gU.x23, gU.x24, gU.x25, gU.x26, gU.x27⟩
  have curZ : Trace.Cursor (layer l) (Trace.first (layer l) i) z := by
    have low : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
    simp only [Trace.Cursor, low, Bool.false_eq_true, if_false] at cur1 ⊢
    exact (ru .x31 (by decide)).trans cur1
  have pre := (sv.trans su).trans sj
  have w1 : Writes l lf i s v := fun q h1 h2 _ _ => mv1 q (by simp [chRng]; omega)
  have sr := FreshRows.slab_room l
  have spSpace := TreeT.leafSpace (l := layer l) ⟨i, hi⟩
  have spLo : 0xd4000 ≤ leafDst i := spSpace.dstLo
  have spHi : leafDst i + 72 ≤ 0x100000 := spSpace.dstHi
  by_cases eq : lf = i
  · subst i
    have run := Fold91.Unified.unified_traced_leaf_return (l := layer l) (lf := lf) (base := 0x29f4#64)
      sites.unified spSpace hlf (by dsimp only [z, tgt]; rw [beq_self_eq_true]; rfl) gZ curZ
    have stepBd := leaf_steps_le l true
    rw [beq_self_eq_true]
    refine (SimRun.then_steps_var (M := 8) (SimRun.steps_then pre run) ?_).conseq (by omega) (fun _ _ _ a _ => a)
    rintro stW y c ⟨k', ⟨pw, len, out, _, move, recAt, hst, hcy, hca, hbl⟩, _, rfl⟩ _
    have spW : stW.getMem 0x4ffe8#64 = w l.val := by
      have low : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
      exact (move.mem _ (by simp [Trace.frame, Trace.slab, low, genRange, chRng]; omega)).trans spU
    obtain ⟨t, kt, hkt, st, pt, i19t, x29t, rt, mt⟩ :=
      freshNext_run hc (pw.trans raZ) hlf ((move.regs _ (by decide)).trans ((ru _ (by decide)).trans (iv1.trans r19))) spW
    refine ⟨kt, kt, t, hkt, st, pt,
      (rt _ (by decide)).trans ((move.regs _ (by decide)).trans ((ru _ (by decide)).trans sp1)),
      (rt _ (by decide)).trans ((move.regs _ (by decide)).trans ((ru _ (by decide)).trans (tv1.trans r18))),
      i19t,
      (rt _ (by decide)).trans ((move.regs _ (by decide)).trans ((ru _ (by decide)).trans (kv1.trans r20))),
      x29t, (mt _).trans spW, ?_, ⟨len, fun j hj => by simpa [NodeAt, mt, Fold91.Unified.W, w] using out j hj⟩,
      by rw [if_pos rfl]; exact FreshRows.recorded_keep (fun q _ _ => mt q) recAt, ?_, ?_, ?_⟩
    · intro q h1 h2 h3 h4
      exact (mt q).trans ((writes_of_trace hlf move.mem q h1 h2 h3 h4).trans ((mu q).trans (w1 q h1 h2 h3 h4)))
    · rw [if_pos rfl]; simp only [ExecCost.add]; omega
    · simp only [ExecCost.add, Nat.zero_add, hca, plainCost, Trace.Compact.plainPrice,
        Trace.active_charge (layer l) l.isLt]; fin_cases l <;> rfl
    · simp only [ExecCost.add, Nat.zero_add, hbl, hca]
  · have neq : (i == lf) = false := beq_false_of_ne (Ne.symm eq)
    have run := Fold91.Unified.unified_ordinary_leaf_return (l := layer l) (lf := i) (base := 0x29f4#64)
      sites.unified l.isLt spSpace hi (by dsimp only [z, tgt]; rw [neq]; rfl) gZ
    have stepBd := leaf_steps_le l false
    have test : (some lf == some i) = false := by simp [eq]
    rw [test]
    refine (SimRun.then_steps_var (M := 8) (SimRun.steps_then pre run) ?_).conseq (by omega) (fun _ _ _ a _ => a)
    rintro stW y c ⟨k', ⟨pw, len, emp, out, _, regs, mem, hst, hcy, hca, hbl⟩, _, rfl⟩ _
    have spW : stW.getMem 0x4ffe8#64 = w l.val :=
      (mem _ (by simp [genRange, chRng]; omega)).trans spU
    obtain ⟨t, kt, hkt, st, pt, i19t, x29t, rt, mt⟩ :=
      freshNext_run hc (pw.trans raZ) hi ((regs _ (by decide)).trans ((ru _ (by decide)).trans (iv1.trans r19))) spW
    refine ⟨kt, kt, t, hkt, st, pt,
      (rt _ (by decide)).trans ((regs _ (by decide)).trans ((ru _ (by decide)).trans sp1)),
      (rt _ (by decide)).trans ((regs _ (by decide)).trans ((ru _ (by decide)).trans (tv1.trans r18))),
      i19t,
      (rt _ (by decide)).trans ((regs _ (by decide)).trans ((ru _ (by decide)).trans (kv1.trans r20))),
      x29t, (mt _).trans spW, ?_, ⟨len, fun j hj => by simpa [NodeAt, mt, Fold91.Unified.W, w] using out j hj⟩,
      by rw [if_neg eq]; exact emp, ?_, ?_, ?_⟩
    · intro q h1 h2 h3 h4
      exact (mt q).trans ((writes_of_gen hi mem q h1 h2 h3 h4).trans ((mu q).trans (w1 q h1 h2 h3 h4)))
    · rw [if_neg eq]; simp only [ExecCost.add]; omega
    · simp only [ExecCost.add, Nat.zero_add, hca, plainCost]; fin_cases l <;> rfl
    · simp only [ExecCost.add, Nat.zero_add, hbl, hca]

private theorem preFresh_loop (hc : CodeAt im 0x4b00#64 preCommon) (shared : CodeAt im 0x5020 Winner.helpers)
    (sites : Link.SavedAt im) (n : Nat) (endAt : i + n = htN l) (hlf : lf < htN l)
    (hp : s.pc = (if n = 0 then 0x4c38#64 else 0x4bd0#64)) (r18 : s.getReg .x18 = w tree) (r19 : s.getReg .x19 = w i)
    (r20 : s.getReg .x20 = w lf) (r29 : s.getReg .x29 = w l.val) (spill : s.getMem 0x4ffe8#64 = w l.val)
    (mat : Matrix (layer l) co s) (ro : Table l s) :
    SimRun im s (seqM (fun j => htLeafM l tree j co (some lf == some j)) n i) (n * (66 + 43538))
      fun t ys c =>
        t.pc = 0x4c38#64 ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x29 = w l.val ∧
        Writes l lf i s t ∧
        (∀ j < n, Roots (i + j) t ((ys.map Prod.fst).getD j [])) ∧
        (if i ≤ lf then Trace.Recorded (layer l) lf (ys.flatMap Prod.snd) t else ys.flatMap Prod.snd = []) ∧
        c.cycles ≤ n * (Fold91.Unified.unifiedLeafCycles (layer l) false + 1 + 72) +
          (if i ≤ lf then Fold91.Unified.unifiedLeafCycles (layer l) true - Fold91.Unified.unifiedLeafCycles (layer l) false else 0) ∧
        c.calls = n * (plainCost l).calls ∧ c.calls = c.blocks := by
  induction n generalizing i s with
  | zero =>
    rw [seqM, Nat.zero_mul]
    rw [if_pos rfl] at hp
    refine (SimRun.of_steps_val [] (Steps.refl _)).conseq le_rfl ?_
    rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
    exact ⟨hp, rfl, r29, fun _ _ _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      by rw [if_neg (by omega)]; rfl, Nat.zero_le _, by simp, rfl⟩
  | succ n ih =>
    rw [seqM]
    rw [if_neg (Nat.succ_ne_zero n)] at hp
    have hi : i < htN l := by omega
    have step := preFresh_step hc shared sites hp hi hlf r18 r19 r20 r29 spill mat ro
    refine ((step.bind fun t y _ ht _ =>
      let ⟨pt0, _, t180, i190, k200, x290, spT0, wrT0, _, _, _, _, _⟩ := ht
      simMapBind (ih (i := i+1) (by omega)
        (by by_cases hz : n = 0
            · subst n; rw [if_pos rfl]; rwa [if_pos (by omega)] at pt0
            · rw [if_neg hz]; rwa [if_neg (by omega)] at pt0)
        t180 i190 k200 x290 spT0 (wrT0.matrix mat) (wrT0.table ro))
        (fun ys => y :: ys))).conseq (by omega) ?_
    rintro u _ k ⟨t, y, k1, k2, ht, _, ⟨ys, hu, rfl⟩, _, rfl⟩ _
    obtain ⟨pt, spt, t18, i19t, k20t, x29t, spT, wrT, rts, sv1, cy1, ca1, bl1⟩ := ht
    obtain ⟨pu, spu, x29u, wrU, rtsU, sv2, cy2, ca2, bl2⟩ := hu
    refine ⟨pu, spu.trans spt, x29u, writes_trans wrT wrU, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [List.map_cons, List.getD_cons_zero, Nat.add_zero]
        have sp := TreeT.leafSpace (l := layer l) ⟨i, hi⟩
        have lo : 0xd4000 ≤ leafDst i := sp.dstLo
        have up : leafDst i + 72 ≤ 0x100000 := sp.dstHi
        have sr := FreshRows.slab_room l
        refine ⟨rts.1, fun a ha => node_keep (by omega) (rts.2 a ha) fun q hq hq' => ?_⟩
        exact wrU q (by omega) (by omega) (by unfold leafDst at hq hq' ⊢; omega) (by omega)
      | succ j =>
        simp only [List.map_cons, List.getD_cons_succ]
        rw [show i + (j + 1) = i + 1 + j by omega]
        exact rtsU j (by omega)
    · simp only [List.flatMap_cons]
      by_cases eq : lf = i
      · subst i
        rw [if_pos le_rfl]
        rw [if_pos rfl] at sv1
        rw [if_neg (by omega)] at sv2
        rw [sv2, List.append_nil]
        exact FreshRows.Writes.recorded wrU (by omega) sv1
      · rw [if_neg eq] at sv1
        rw [sv1, List.nil_append]
        by_cases le : i ≤ lf
        · rw [if_pos le]; rw [if_pos (by omega)] at sv2; exact sv2
        · rw [if_neg le]; rw [if_neg (by omega)] at sv2; exact sv2
    · have ord_le : Fold91.Unified.unifiedLeafCycles (layer l) false ≤
          Fold91.Unified.unifiedLeafCycles (layer l) true := by
        fin_cases l <;> dsimp only
        · rw [show Fold91.Unified.unifiedLeafCycles (layer ⟨0, by decide⟩) false = 175719 from unified_ord_cycles_0,
              show Fold91.Unified.unifiedLeafCycles (layer ⟨0, by decide⟩) true = 190448 from unified_tr_cycles_0]; decide
        · rw [show Fold91.Unified.unifiedLeafCycles (layer ⟨1, by decide⟩) false = 145942 from unified_ord_cycles_1,
              show Fold91.Unified.unifiedLeafCycles (layer ⟨1, by decide⟩) true = 158214 from unified_tr_cycles_1]; decide
        · rw [show Fold91.Unified.unifiedLeafCycles (layer ⟨2, by decide⟩) false = 175719 from unified_ord_cycles_2,
              show Fold91.Unified.unifiedLeafCycles (layer ⟨2, by decide⟩) true = 190448 from unified_tr_cycles_2]; decide
      simp only [ExecCost.add]
      rw [Nat.succ_mul]
      by_cases eq : lf = i
      · subst i; rw [if_pos rfl] at cy1; rw [if_neg (by omega)] at cy2; rw [if_pos le_rfl]; omega
      · rw [if_neg eq] at cy1
        by_cases le : i ≤ lf
        · rw [if_pos le]; rw [if_pos (by omega)] at cy2; omega
        · rw [if_neg le]; rw [if_neg (by omega)] at cy2; omega
    · simp only [ExecCost.add, ca1, ca2]; ring
    · simp only [ExecCost.add, bl1, bl2, ca1]

theorem preFresh_run (hc : CodeAt im 0x4b00#64 preCommon) (shared : CodeAt im 0x5020 Winner.helpers)
    (sites : Link.SavedAt im) (hp : s.pc = 0x4bc8#64) (hlf : lf < htN l)
    (r18 : s.getReg .x18 = w tree) (r19 : s.getReg .x19 = w lf)
    (r29 : s.getReg .x29 = w l.val) (spill : s.getMem 0x4ffe8#64 = w l.val)
    (mat : Matrix (layer l) co s) (ro : Table l s) :
    SimRun im s (seqM (fun j => htLeafM l tree j co (some lf == some j)) (htN l) 0)
      (2 + htN l * (66 + 43538)) fun t ys c =>
        t.pc = 0x4c38#64 ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x29 = w l.val ∧
        Writes l lf 0 s t ∧ Sr.Packed.StagedEnds (Sr.Packed.Setup.plan (layer l) tree) t (ys.map Prod.fst) ∧
        Trace.Recorded (layer l) lf (ys.flatMap Prod.snd) t ∧
        c.cycles ≤ 2 + htN l * (Fold91.Unified.unifiedLeafCycles (layer l) false + 1 + 72) +
          (Fold91.Unified.unifiedLeafCycles (layer l) true - Fold91.Unified.unifiedLeafCycles (layer l) false) ∧
        c.calls = htN l * (plainCost l).calls ∧ c.calls = c.blocks := by
  have cI : CodeAt im 0x4bc8#64 (preFresh.take 2) := CodeAt.sub hc 50 2 (by decide)
  have sI : Steps im s 2 2 (fi0.res.toState s) :=
    symRun_sound fi0 cI s hp (by simp [Result.obligs, fi0.res, Oblig.all])
  let v := fi0.res.toState s
  have nz : htN l ≠ 0 := by fin_cases l <;> decide
  have loop := preFresh_loop (s := v) hc shared sites (htN l) (Nat.zero_add _) hlf
    (by rw [if_neg nz]; rfl) r18 rfl r19 r29 spill mat ro
  refine (SimRun.steps_then sI loop).conseq le_rfl ?_
  rintro t ys _ ⟨c, ⟨pt, sp, x29t, wr, rts, sv, cy, ca, bl⟩, _, rfl⟩ _
  rw [if_pos (Nat.zero_le _)] at sv cy
  refine ⟨pt, sp, x29t, wr, ⟨fun j hj => by simpa only [Nat.zero_add] using (rts j hj).1,
    fun j hj => by simpa only [Nat.zero_add, leafDst] using (rts j hj).2⟩, sv, ?_, ?_, ?_⟩
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add, Nat.zero_add, ca]
  · simp only [ExecCost.add, bl]

theorem preArgs_run (hc : CodeAt im 0x4b00#64 preCommon) (hp : s.pc = 0x4c38#64)
    (hl29 : s.getReg .x29 = w l.val) (dg : DigMem s gd) (carry : s.getMem 0x1a038 = w cr) :
    ∃ t k, k ≤ 27 ∧ Steps im s k k t ∧ t.pc = 0x3010#64 ∧
      (∀ q, t.getMem q = s.getMem q) ∧ Params l gd.pos cr t := by
  have c0 : CodeAt im 0x4c38#64 (preArgs.take 16) := CodeAt.sub hc 78 16 (by decide)
  have c1 : CodeAt im 0x4c78#64 ((preArgs.drop 16).take 2) := CodeAt.sub hc 94 2 (by decide)
  have cL0 : CodeAt im 0x4c80#64 ((preArgs.drop 18).take 5) := CodeAt.sub hc 96 5 (by decide)
  have cJ0 : CodeAt im 0x4c94#64 [0x0300006f#32] := CodeAt.sub hc 101 1 (by decide)
  have cL1 : CodeAt im 0x4c98#64 ((preArgs.drop 24).take 5) := CodeAt.sub hc 102 5 (by decide)
  have cJ1 : CodeAt im 0x4cac#64 [0x0180006f#32] := CodeAt.sub hc 107 1 (by decide)
  have cL2 : CodeAt im 0x4cb0#64 ((preArgs.drop 30).take 5) := CodeAt.sub hc 108 5 (by decide)
  have cExit : CodeAt im 0x4cc4#64 [0xb4cfe06f#32] := CodeAt.sub hc 113 1 (by decide)
  have s0 := symRun_sound pa0 c0 s hp (by
    simp only [Result.obligs, pa0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hl29]
    fin_cases l <;> decide)
  let u := pa0.res.toState s
  have memU : ∀ q, u.getMem q = s.getMem q := fun _ => rfl
  have pos : s.getMem 0x10e0 = w gd.pos.nat := dg.pos
  have leaf := dg.leaf (l.val+1) (by omega)
  have bound := parent_lt l gd.pos
  have nB : htN (l.val+1) ≤ 1024 := by fin_cases l <;> decide
  have u_x10 : u.getReg .x10 = w (TAG_H_WOTS + (l.val+1)*2^8 + gd.pos.leafAt (l.val+1)*2^12) := by
    have raw : u.getReg .x10 = ((s.getMem ((s.getReg .x29 <<< 3) + 4336#64) <<< 12) +
        (s.getReg .x29 <<< 8)) + 260#64 := by
      simp only [u, Result.toState, SymState.toState_getReg, pa0.res, RegFile.get, E.eval, BinOp.eval]
      simp [BitVec.add_assoc, BitVec.add_comm]
    rw [raw, hl29]
    have lfEq : s.getMem ((w l.val <<< 3) + 4336#64) = w (gd.pos.leafAt (l.val+1)) := by
      have ae : (w l.val <<< 3) + 4336#64 = w (0x10f0 + 8 * l.val) := by fin_cases l <;> decide
      rw [ae]
      fin_cases l <;> simpa [S2795.Machine.Img.ADDR_POS, S2795.Machine.Img.ADDR_LEAVES, w] using leaf
    rw [lfEq, w, w, bv_shl_ofNat_eq _ _ (by decide) (by omega)]
    fin_cases l
    · rw [show (0#64 : Word) <<< 8 = 0#64 from rfl, BitVec.add_zero, show (260#64 : Word) = BitVec.ofNat 64 260 from rfl, bv_ofNat_add]; congr 1; simp only [TAG_H_WOTS]; omega
    · rw [show (1#64 : Word) <<< 8 = BitVec.ofNat 64 256 from rfl, show (260#64 : Word) = BitVec.ofNat 64 260 from rfl, bv_ofNat_add, bv_ofNat_add]; congr 1; simp only [TAG_H_WOTS]; omega
    · rw [show (2#64 : Word) <<< 8 = BitVec.ofNat 64 512 from rfl, show (260#64 : Word) = BitVec.ofNat 64 260 from rfl, bv_ofNat_add, bv_ofNat_add]; congr 1; simp only [TAG_H_WOTS]; omega
  have u_x12 : u.getReg .x12 = w gd.pos.nat := pos
  have u_x28 : u.getReg .x28 = w cr := carry
  have u_x2 : u.getReg .x2 = w 0xf9ff70 := rfl
  have u_x3 : u.getReg .x3 = w 0xff3000 := rfl
  have u_x29 : u.getReg .x29 = w l.val := hl29
  have treeSh (k : Nat) : w gd.pos.nat >>> k = w (gd.pos.nat / 2 ^ k) := by
    rw [w, bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)]
  fin_cases l
  · have pu : u.pc = 0x4c78#64 := by simp [u, Result.toState, pa0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hl29]
    have s1 := symRun_sound pa1 c1 u pu (by simp [Result.obligs, pa1.res, Oblig.all])
    let v := pa1.res.toState u
    have v_x2 : v.getReg .x2 = w 0xf9ff70 := u_x2
    have v_x3 : v.getReg .x3 = w 0xff3000 := u_x3
    have v_x10 : v.getReg .x10 = w (TAG_H_WOTS + (0+1)*2^8 + gd.pos.leafAt (0+1)*2^12) := u_x10
    have v_x12 : v.getReg .x12 = w gd.pos.nat := u_x12
    have v_x28 : v.getReg .x28 = w cr := u_x28
    have pv : v.pc = 0x4c80#64 := by simp [v, Result.toState, pa1.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, u_x29]; decide
    have sL := symRun_sound paL0 cL0 v pv (by simp [Result.obligs, paL0.res, Oblig.all])
    have sJ := step_jal cJ0 rfl (show (paL0.res.toState v).pc = 0x4c94#64 from rfl)
    have sE := step_jal cExit rfl (show ((paL0.res.toState v).setPC 0x4cc4#64).pc = 0x4cc4#64 from rfl)
    have t3 : ((paL0.res.toState v).setPC 0x4cc4#64).getReg .x3 = w (Sr.UO.Retry.Lower.addr (layer 0)) := by
      simp only [Result.toState, SymState.toState_getReg, paL0.res, RegFile.get, E.eval, BinOp.eval, MachineState.getReg_setPC, v_x3]; decide
    have t2 : ((paL0.res.toState v).setPC 0x4cc4#64).getReg .x2 = w 0xf9ff70 := by
      simp only [Result.toState, SymState.toState_getReg, paL0.res, RegFile.get, E.eval, MachineState.getReg_setPC, v_x2]
    have t10 : ((paL0.res.toState v).setPC 0x4cc4#64).getReg .x10 = w (TAG_H_WOTS + (0+1)*2^8 + gd.pos.leafAt (0+1)*2^12) := by
      simp only [Result.toState, SymState.toState_getReg, paL0.res, RegFile.get, E.eval, MachineState.getReg_setPC, v_x10]
    have t11 : ((paL0.res.toState v).setPC 0x4cc4#64).getReg .x11 = w (htTree 1 gd.pos.nat) := by
      simp only [Result.toState, SymState.toState_getReg, paL0.res, RegFile.get, E.eval, BinOp.eval, MachineState.getReg_setPC, v_x12]
      exact treeSh 19
    have t12 : ((paL0.res.toState v).setPC 0x4cc4#64).getReg .x12 = w (htTree 0 gd.pos.nat) := by
      simp only [Result.toState, SymState.toState_getReg, paL0.res, RegFile.get, E.eval, BinOp.eval, MachineState.getReg_setPC, v_x12]
      exact treeSh 9
    have t28 : ((paL0.res.toState v).setPC 0x4cc4#64).getReg .x28 = w cr := by
      simp only [Result.toState, SymState.toState_getReg, paL0.res, RegFile.get, E.eval, MachineState.getReg_setPC, v_x28]
    have t29 : ((paL0.res.toState v).setPC 0x4cc4#64).getReg .x29 = w (RO_META+128*(0+1)) := by
      simp only [Result.toState, SymState.toState_getReg, paL0.res, RegFile.get, E.eval, MachineState.getReg_setPC]
    refine ⟨_, 25, by decide, (((s0.trans s1).trans sL).trans sJ).trans sE, rfl, fun _ => rfl,
      t3, t2, t12, t10, t11, t28, t29⟩
  · have pu : u.pc = 0x4c98#64 := by simp [u, Result.toState, pa0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hl29]
    have sL := symRun_sound paL1 cL1 u pu (by simp [Result.obligs, paL1.res, Oblig.all])
    have sJ := step_jal cJ1 rfl (show (paL1.res.toState u).pc = 0x4cac#64 from rfl)
    have sE := step_jal cExit rfl (show ((paL1.res.toState u).setPC 0x4cc4#64).pc = 0x4cc4#64 from rfl)
    have t3 : ((paL1.res.toState u).setPC 0x4cc4#64).getReg .x3 = w (Sr.UO.Retry.Lower.addr (layer 1)) := by
      simp only [Result.toState, SymState.toState_getReg, paL1.res, RegFile.get, E.eval, BinOp.eval, MachineState.getReg_setPC, u_x3]; decide
    have t2 : ((paL1.res.toState u).setPC 0x4cc4#64).getReg .x2 = w 0xf9ff70 := by
      simp only [Result.toState, SymState.toState_getReg, paL1.res, RegFile.get, E.eval, MachineState.getReg_setPC, u_x2]
    have t10 : ((paL1.res.toState u).setPC 0x4cc4#64).getReg .x10 = w (TAG_H_WOTS + (1+1)*2^8 + gd.pos.leafAt (1+1)*2^12) := by
      simp only [Result.toState, SymState.toState_getReg, paL1.res, RegFile.get, E.eval, MachineState.getReg_setPC, u_x10]
    have t11 : ((paL1.res.toState u).setPC 0x4cc4#64).getReg .x11 = w (htTree 2 gd.pos.nat) := by
      simp only [Result.toState, SymState.toState_getReg, paL1.res, RegFile.get, E.eval, BinOp.eval, MachineState.getReg_setPC, u_x12]
      exact treeSh 28
    have t12 : ((paL1.res.toState u).setPC 0x4cc4#64).getReg .x12 = w (htTree 1 gd.pos.nat) := by
      simp only [Result.toState, SymState.toState_getReg, paL1.res, RegFile.get, E.eval, BinOp.eval, MachineState.getReg_setPC, u_x12]
      exact treeSh 19
    have t28 : ((paL1.res.toState u).setPC 0x4cc4#64).getReg .x28 = w cr := by
      simp only [Result.toState, SymState.toState_getReg, paL1.res, RegFile.get, E.eval, MachineState.getReg_setPC, u_x28]
    have t29 : ((paL1.res.toState u).setPC 0x4cc4#64).getReg .x29 = w (RO_META+128*(1+1)) := by
      simp only [Result.toState, SymState.toState_getReg, paL1.res, RegFile.get, E.eval, MachineState.getReg_setPC]
    refine ⟨_, 23, by decide, ((s0.trans sL).trans sJ).trans sE, rfl, fun _ => rfl,
      t3, t2, t12, t10, t11, t28, t29⟩
  · have pu : u.pc = 0x4c78#64 := by simp [u, Result.toState, pa0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hl29]; decide
    have s1 := symRun_sound pa1 c1 u pu (by simp [Result.obligs, pa1.res, Oblig.all])
    let v := pa1.res.toState u
    have v_x2 : v.getReg .x2 = w 0xf9ff70 := u_x2
    have v_x3 : v.getReg .x3 = w 0xff3000 := u_x3
    have v_x10 : v.getReg .x10 = w (TAG_H_WOTS + (2+1)*2^8 + gd.pos.leafAt (2+1)*2^12) := u_x10
    have v_x12 : v.getReg .x12 = w gd.pos.nat := u_x12
    have v_x28 : v.getReg .x28 = w cr := u_x28
    have pv : v.pc = 0x4cb0#64 := by simp [v, Result.toState, pa1.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, u_x29]
    have sL := symRun_sound paL2 cL2 v pv (by simp [Result.obligs, paL2.res, Oblig.all])
    have sE := step_jal cExit rfl (show (paL2.res.toState v).pc = 0x4cc4#64 from rfl)
    have t3 : ((paL2.res.toState v).setPC 0x4cc4#64).getReg .x3 = w (Sr.UO.Retry.Lower.addr (layer 2)) := by
      simp only [Result.toState, SymState.toState_getReg, paL2.res, RegFile.get, E.eval, BinOp.eval, MachineState.getReg_setPC, v_x3]; decide
    have t2 : ((paL2.res.toState v).setPC 0x4cc4#64).getReg .x2 = w 0xf9ff70 := by
      simp only [Result.toState, SymState.toState_getReg, paL2.res, RegFile.get, E.eval, MachineState.getReg_setPC, v_x2]
    have t10 : ((paL2.res.toState v).setPC 0x4cc4#64).getReg .x10 = w (TAG_H_WOTS + (2+1)*2^8 + gd.pos.leafAt (2+1)*2^12) := by
      simp only [Result.toState, SymState.toState_getReg, paL2.res, RegFile.get, E.eval, MachineState.getReg_setPC, v_x10]
    have t11 : ((paL2.res.toState v).setPC 0x4cc4#64).getReg .x11 = w (htTree 3 gd.pos.nat) := by
      simp only [Result.toState, SymState.toState_getReg, paL2.res, RegFile.get, E.eval, BinOp.eval, MachineState.getReg_setPC, v_x12]
      exact treeSh 37
    have t12 : ((paL2.res.toState v).setPC 0x4cc4#64).getReg .x12 = w (htTree 2 gd.pos.nat) := by
      simp only [Result.toState, SymState.toState_getReg, paL2.res, RegFile.get, E.eval, BinOp.eval, MachineState.getReg_setPC, v_x12]
      exact treeSh 28
    have t28 : ((paL2.res.toState v).setPC 0x4cc4#64).getReg .x28 = w cr := by
      simp only [Result.toState, SymState.toState_getReg, paL2.res, RegFile.get, E.eval, MachineState.getReg_setPC, v_x28]
    have t29 : ((paL2.res.toState v).setPC 0x4cc4#64).getReg .x29 = w (RO_META+128*(2+1)) := by
      simp only [Result.toState, SymState.toState_getReg, paL2.res, RegFile.get, E.eval, MachineState.getReg_setPC]
    refine ⟨_, 24, by decide, ((s0.trans s1).trans sL).trans sE, rfl, fun _ => rfl,
      t3, t2, t12, t10, t11, t28, t29⟩


private theorem pre_search_run {p : Parts} {ends : List (List Node)} (fit : p.Fits)
    (hc : CodeAt p.image 0x4b00#64 preCommon) (hp : s.pc = 0x4c38#64)
    (hl29 : s.getReg .x29 = w l.val) (dg : DigMem s gd) (carry : s.getMem 0x1a038 = w cr)
    (lt : cr < htCarryT (l.val+1)) (data : DataAt p.runtime.data (dataBase p.runtime) s)
    (roots : Sr.Packed.StagedEnds (Sr.Packed.Setup.plan (layer l) (htTree l gd.pos.nat)) s ends) :
    SimRun p.image s (fullUP (FreshRows.upper gd.pos l ends)
      (accU (skipOK (l.val+1)) (l.val+1) cr) (htShape l) (htHeight l))
      (27 + Lower.price (layer l)) fun t y c =>
        Sr.UO.OfferFix (parentAt l gd.pos cr) t ∧ MemEqOutside searchFrame s t ∧ t.getReg .x2 = w 0xf9ff70 ∧
        DataAt p.runtime.data (dataBase p.runtime) t ∧
        c.blocks ≤ (htShape l).lazyHard (fun _ => 1) (htHeight l) + mTop l ∧
        c.cycles + 104538 ≤ Lower.price (layer l) ∧ Result l cr t y := by
  obtain ⟨v, k, hk, st, pos, mem, r⟩ := preArgs_run hc hp hl29 dg carry
  have endsAt : Sr.Packed.StagedEnds (Sr.Packed.Setup.plan (layer l) (htTree l gd.pos.nat)) v ends :=
    ⟨roots.size, fun a ha b hb => by simp only [NodeAt, mem]; exact roots.mem a ha b hb⟩
  have dv : DataAt p.runtime.data (dataBase p.runtime) v := fun a ha => (mem _).trans (data a ha)
  obtain ⟨_, ro, book⟩ := p.data_at fit dv
  have par : Lower.Parent v (parentAt l gd.pos cr) := ⟨r.packet, r.parent, r.value, r.metadata, rfl, ro⟩
  have run := Lower.msU_run_fixed (p.link fit).lower (p.disp_at fit) (p.sel_at fit) pos l.isLt (parent_lt l gd.pos) lt
    r.book (book _) par endsAt r.stack (by decide) (by decide) (by decide) (by decide) (by decide) r.word
  have bound : 0xfa0000 ≤ dataBase p.runtime := by
    rw [p.image_eq]
    exact (by decide : 0xfa0000 ≤ 0xfa2660).trans
      (Link.linked (Link.conversions p.body) _ (p.data_fit fit).1 (p.data_fit fit).2).2.2.1
  refine (SimRun.steps_then st run).conseq (by omega) ?_
  rintro t y _ ⟨c, ⟨fixed, fr, sp, b, cy, out⟩, _, rfl⟩ _
  have small := short_frame fr
  have dt := Sr.UO.search_data (by decide) bound (p.layout fit).2 dv fr
  refine ⟨fixed, fun q hq => (small q hq).trans (mem q), sp.trans r.stack, dt, ?_, ?_, ?_⟩
  · simpa only [ExecCost.add, Nat.zero_add] using b
  · simp only [ExecCost.add]; omega
  · cases y with
    | none => exact out
    | some z => rcases z with ⟨pair, ans⟩; exact out

private theorem hit_budget_ok (l : Fin 3) :
    Starts.steps (layer l) + (1 + 2 + 22 + 158 + (59 + Fold91.Unified.unifiedLeafSteps (layer l) true)) ≤
      Sr.UO.Retry.Lower.SFit2.hit l ∧
    Starts.cycles (layer l) + (1 + 2 + 22 + 236 + (65 + Fold91.Unified.unifiedLeafCycles (layer l) true)) ≤
      Sr.UO.Retry.Lower.SFit2.hit l := by
  rw [Starts.prices]
  fin_cases l <;> dsimp only
  · rw [show Fold91.Unified.unifiedLeafSteps (layer ⟨0, by decide⟩) true = 43538 from unified_tr_steps_0,
        show Fold91.Unified.unifiedLeafCycles (layer ⟨0, by decide⟩) true = 190448 from unified_tr_cycles_0]; decide
  · rw [show Fold91.Unified.unifiedLeafSteps (layer ⟨1, by decide⟩) true = 36378 from unified_tr_steps_1,
        show Fold91.Unified.unifiedLeafCycles (layer ⟨1, by decide⟩) true = 158214 from unified_tr_cycles_1]; decide
  · rw [show Fold91.Unified.unifiedLeafSteps (layer ⟨2, by decide⟩) true = 43538 from unified_tr_steps_2,
        show Fold91.Unified.unifiedLeafCycles (layer ⟨2, by decide⟩) true = 190448 from unified_tr_cycles_2]; decide

private theorem fresh_budget_ok (l : Fin 3) :
    Starts.steps (layer l) + (1 + 2 + 22 + 158 + (2 + htN l * (66 + 43538)) + 27) ≤
      Sr.UO.Retry.Lower.SFit2.fresh l ∧
    Starts.cycles (layer l) + (1 + 2 + 22 + 236 +
      (2 + htN l * (Fold91.Unified.unifiedLeafCycles (layer l) false + 1 + 72) +
        (Fold91.Unified.unifiedLeafCycles (layer l) true - Fold91.Unified.unifiedLeafCycles (layer l) false)) + 27) ≤
      Sr.UO.Retry.Lower.SFit2.fresh l := by
  rw [Starts.prices]
  fin_cases l <;> dsimp only
  · rw [show Fold91.Unified.unifiedLeafCycles (layer ⟨0, by decide⟩) false = 175719 from unified_ord_cycles_0,
        show Fold91.Unified.unifiedLeafCycles (layer ⟨0, by decide⟩) true = 190448 from unified_tr_cycles_0]; decide
  · rw [show Fold91.Unified.unifiedLeafCycles (layer ⟨1, by decide⟩) false = 145942 from unified_ord_cycles_1,
        show Fold91.Unified.unifiedLeafCycles (layer ⟨1, by decide⟩) true = 158214 from unified_tr_cycles_1]; decide
  · rw [show Fold91.Unified.unifiedLeafCycles (layer ⟨2, by decide⟩) false = 175719 from unified_ord_cycles_2,
        show Fold91.Unified.unifiedLeafCycles (layer ⟨2, by decide⟩) true = 190448 from unified_tr_cycles_2]; decide

def PreHit (s t : MachineState) (l : Fin 3) (tree lf : Nat) (win : Selected)
    (cache : PrefixCache) (y : Option (Selected × Active × PrefixCache)) (c : ExecCost) : Prop :=
  t.pc = hitExitPC l ∧ Winner.treePost2 l true s t c.cycles ∧
  (∃ i < 26, t.getReg .x20 = w (recordAt l i) ∧ WinAt s l i tree win) ∧
  (∃ a, y = some (win, a, cache) ∧ Trace.Recorded (layer l) lf a t) ∧
  c.calls = TreeField.prfCalls (layer l) + (savedCost l lf).calls ∧ c.calls = c.blocks

variable {p : Parts} {sk : SecretKey} {msg : Message} {win : Selected} {up : Node}

private theorem frame_keep_pre (hl : lf < htN l) (m : MemEqOutside Starts.frame s t)
    {u : MachineState} (fr : MemEqOutside [(0x4ffe8, 0x4fff0)] t u)
    {v : MachineState} (fw : MemEqOutside (Trace.frame (layer l) (leafDst lf)) u v) :
    MemEqOutside (SFit.treeFrame l true) s v := by
  have sp := TreeT.leafSpace (l := layer l) ⟨lf, hl⟩
  have lo : 0xd4000 ≤ leafDst lf := sp.dstLo
  have up : leafDst lf + 72 ≤ 0x100000 := sp.dstHi
  have ne : l.val ≠ 3 := by omega
  have low : Trace.isTop (layer l) = false := decide_eq_false ne
  have sr := FreshRows.slab_room l
  intro q hq
  refine (fw q ?_).trans ((fr q ?_).trans (m q ?_))
  · simp [Trace.frame, Trace.slab, low, genRange, chRng, SFit.treeFrame, ne, layer] at hq ⊢; omega
  · simp [SFit.treeFrame, ne] at hq ⊢; omega
  · simp [SFit.treeFrame, ne, Starts.frame] at hq ⊢; omega

theorem hit_run (fit : p.Fits) (shared : CodeAt p.image 0x5020 Winner.helpers)
    (stubAt : CodeAt p.image (preStubPC l) (preStub l))
    (hc : CodeAt p.image 0x4b00#64 preCommon)
    (d : BitVec 21) (dec : decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)))
    (target : Starts.pc (layer l) 8 + signExtend21 d = preStubPC l)
    (hp : s.pc = Starts.pc (layer l)) (inp : p.Inputs s sk msg)
    (base : s.getReg .x3 = w (dataBase p.runtime)) (tr : s.getReg .x18 = w (htTree l gd.pos.nat))
    (dg : DigMem s gd) (a : Retry.PrefixAt s j cache)
    (hit : cache.wins.lookup (l.val, htTree l gd.pos.nat) = some win) :
    SimRun p.image s (signTreeS (againU fullUP) (skSeedOf sk) gd.pos l up cache)
      (Sr.UO.Retry.Lower.SFit2.hit l)
      fun t y c => PreHit s t l (htTree l gd.pos.nat) (gd.pos.leafAt l) win cache y c := by
  have tree_lt : htTree l gd.pos.nat < 2^64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (Short.pos_lt gd.pos)
  have link := p.link fit
  have lower := p.lower_run fit (l := layer l) l.isLt inp hp base ⟨_, tree_lt⟩ tr
  have hl := Winner.leaf_lt gd.pos l
  have bd := hit_budget_ok l
  have hcb : (savedCost l (gd.pos.leafAt l)).calls = (savedCost l (gd.pos.leafAt l)).blocks := by
    rw [savedCost, Trace.active_charge _ l.isLt]; fin_cases l <;> rfl
  simp only [signTreeS, hit]
  refine (SimRun.bind_flat
    (m₂ := 1 + 2 + 22 + 158 + (59 + Fold91.Unified.unifiedLeafSteps (layer l) true))
    (Q := fun t y c => PreHit s t l (htTree l gd.pos.nat) (gd.pos.leafAt l) win cache y c) lower ?_).conseq
    bd.1 (fun _ _ _ x _ => x)
  rintro t co c ⟨pos, stack, fr, inputs, mat, cy, bl, ca, _⟩ _
  have jump := Sr.UO.Retry.jump (link.lowerExit l) d dec pos
  rw [target] at jump
  obtain ⟨u1, s1, p1, x10, r1, m1⟩ := preStub_run stubAt (show (t.setPC (preStubPC l)).pc = preStubPC l from rfl)
  have dig := Winner.digest_keep dg (t := u1) (fun q lo hi => (m1 q).trans (fr q (by simp [Starts.frame]; omega)))
  obtain ⟨u2, k2, hk2, s2, p2, sp2, x29, spill, r18, r19, x30, r31, r7, m2⟩ :=
    preHead_run hc p1 x10 dig
  have sameU2 : ∀ q : Word, q ≠ 0x4ffe8#64 → u2.getMem q = t.getMem q := fun q hq =>
    (m2 q hq).trans (m1 q)
  have dig2 : DigMem u2 gd := Winner.digest_keep dig (fun q lo hi => m2 q (by rintro rfl; have h0 : (0x4ffe8#64 : Word).toNat = 0x4ffe8 := rfl; omega))
  have aT : Retry.PrefixAt t j cache := a.keep (Winner.protect fr)
  have x30t : u2.getReg .x30 = Retry.cell t (0x18040 + 8 * l.val) := by
    rw [x30]; unfold Retry.cell; exact m1 _
  obtain ⟨u3, k3, c3, hk3, hc3, s3, r3, m3, lk⟩ :=
    preLookup_run hc p2 dig2 sameU2 aT r18 x30t r31 r7
  rw [hit] at lk
  obtain ⟨p3, idx, hidx, r20, winAt⟩ := lk
  have start : Winner.Input l (gd.pos.leafAt l) co u3 := fun r hr => by
    have sp := TreeT.leafSpace (l := layer l) ⟨gd.pos.leafAt l, hl⟩
    have hlo : 0x50000 ≤ leafSrc (layer l) (gd.pos.leafAt l) := by unfold leafSrc; omega
    have hhi : leafSrc (layer l) (gd.pos.leafAt l) + 528 ≤ 0xd4000 := sp.srcHi
    have hlen : htL l ≤ 22 := by fin_cases l <;> decide
    exact node_keep (by omega) (mat _ hl r hr)
      (fun q hq hq' => (m3 q).trans (sameU2 q (by rintro rfl; have h0 : (0x4ffe8#64 : Word).toNat = 0x4ffe8 := rfl; omega)))
  have ro : Table l u3 := table_keep_high (loaded (p.data_at fit inputs.1).2.1 (layer l))
    (fun q hq => (m3 q).trans (sameU2 q (by rintro rfl; simp at hq)))
  have act := preHit_run hc shared link.lower.folds p3 ((r3 _ (by decide)).trans x29)
    ((m3 _).trans spill) ((r3 _ (by decide)).trans r18) ((r3 _ (by decide)).trans r19) hl start ro
  have pre := ((jump.trans s1).trans s2).trans s3
  refine (simMapBind (SimRun.steps_then pre act) _).conseq (by omega) ?_
  rintro b y _ ⟨val, ⟨k', ⟨last, spB, r20B, memB, recAt, _, _, hcy, hca, hbl⟩, _, rfl⟩, rfl⟩ _
  have sr := FreshRows.slab_room l
  have hmaxW : Release.words l ≤ 8192 := by fin_cases l <;> decide
  have hmaxL : htL (l.val+1) ≤ 22 := by fin_cases l <;> decide
  have hidxB : idx ≤ 25 := by omega
  have winS : WinAt s l idx (htTree l gd.pos.nat) win := by
    have keep : ∀ q : Word, 0xb80000 ≤ q.toNat → q.toNat < 0xeda000 → t.getMem q = s.getMem q :=
      fun q lo hi => fr q (by simp [Starts.frame]; omega)
    refine ⟨winAt.bound, (keep _ (by unfold recordAt Retry.base SFit.retry; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by unfold recordAt Retry.base SFit.retry; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).symm.trans winAt.key,
      Release.pair (a := Retry.heap l idx) (b := Retry.heap l idx) (s := t) (by omega)
        (fun a ha => by
          have haB : 8 * a < (if l.val = 1 then 65536 else 32768) := by
            have hw : 8 * Release.words l ≤ (if l.val = 1 then 65536 else 32768) := by fin_cases l <;> decide
            omega
          have hlo : 0xb80000 ≤ Retry.heap l idx + 8 * a := by
            unfold Retry.heap Retry.base SFit.retry; split_ifs <;> omega
          have hhi : Retry.heap l idx + 8 * a < 0xeda000 := by
            fin_cases l <;> (simp only [Retry.heap, Retry.base, SFit.retry] at haB ⊢; split_ifs at haB ⊢ <;> omega)
          exact (keep _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
            (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).symm) winAt.pair,
      winAt.size, fun r hr => ⟨(winAt.digit r hr).1,
        (keep _ (by unfold recordAt Retry.base SFit.retry; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          (by unfold recordAt Retry.base SFit.retry; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).symm.trans (winAt.digit r hr).2⟩⟩
  refine ⟨last, ⟨spB.trans ((r3 _ (by decide)).trans (sp2.trans ((r1 _ (by decide)).trans stack))), ?_,
    frame_keep_pre hl fr (fun q hq => (m3 q).trans ((m2 q (by rintro rfl; have := hq (0x4ffe8, 0x4fff0) (List.mem_cons_self ..); simp at this)).trans (m1 q))) memB⟩,
    ⟨idx, hidx, r20B.trans r20, winS⟩, ⟨_, rfl, recAt⟩, ?_, ?_⟩
  · simp only [ExecCost.add, if_true]; omega
  · simp only [ExecCost.add, ca, hca, Nat.zero_add]
  · simp only [ExecCost.add, ca, bl, hca, hbl, Nat.zero_add, hcb]

theorem tree_run (fit : p.Fits) (shared : CodeAt p.image 0x5020 Winner.helpers)
    (stubAt : CodeAt p.image (preStubPC l) (preStub l))
    (hc : CodeAt p.image 0x4b00#64 preCommon)
    (d : BitVec 21) (dec : decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)))
    (target : Starts.pc (layer l) 8 + signExtend21 d = preStubPC l)
    (hp : s.pc = Starts.pc (layer l)) (inp : p.Inputs s sk msg)
    (base : s.getReg .x3 = w (dataBase p.runtime)) (tr : s.getReg .x18 = w (htTree l gd.pos.nat))
    (dg : DigMem s gd) (a : Retry.PrefixAt s j cache)
    (empty : cache.wins.lookup (l.val, htTree l gd.pos.nat) = none)
    (carry : s.getMem 0x1a038 = w cr) (lt : cr < htCarryT (l.val+1)) :
    SimRun p.image s (htTreeU fullUP (skSeedOf sk) l (htTree l gd.pos.nat)
      (gd.pos.leafAt l) (htTree (l.val+1) gd.pos.nat) (gd.pos.leafAt (l.val+1)) cr)
      (FreshRows.treeBudget l) (Searched p l gd cr s) := by
  have tree_lt : htTree l gd.pos.nat < 2^64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (Short.pos_lt gd.pos)
  have link := p.link fit
  have lower := p.lower_run fit (l := layer l) l.isLt inp hp base ⟨_, tree_lt⟩ tr
  have hl := Winner.leaf_lt gd.pos l
  have bd := fresh_budget_ok l
  unfold htTreeU htLeavesM FreshRows.treeBudget
  dsimp only
  simp only [bind_assoc, pure_bind]
  refine (SimRun.bind_flat
    (m₂ := (1 + 2 + 22 + 158 + (2 + htN l * (66 + 43538)) + 27) + Lower.price (layer l))
    (Q := Searched p l gd cr s) lower ?_).conseq
    (show Starts.steps (layer l) + ((1 + 2 + 22 + 158 + (2 + htN l * (66 + 43538)) + 27) + Lower.price (layer l)) ≤
      Sr.UO.Retry.Lower.SFit2.fresh l + (28 + Lower.price (layer l)) by have := bd.1; omega)
    (fun _ _ _ x _ => x)
  rintro t co c ⟨pos, stack, fr, inputs, mat, cy, bl, ca, _⟩ _
  have jump := Sr.UO.Retry.jump (link.lowerExit l) d dec pos
  rw [target] at jump
  obtain ⟨u1, s1, p1, x10, r1, m1⟩ := preStub_run stubAt (show (t.setPC (preStubPC l)).pc = preStubPC l from rfl)
  have dig := Winner.digest_keep dg (t := u1) (fun q lo hi => (m1 q).trans (fr q (by simp [Starts.frame]; omega)))
  obtain ⟨u2, k2, hk2, s2, p2, sp2, x29, spill, r18, r19, x30, r31, r7, m2⟩ :=
    preHead_run hc p1 x10 dig
  have sameU2 : ∀ q : Word, q ≠ 0x4ffe8#64 → u2.getMem q = t.getMem q := fun q hq =>
    (m2 q hq).trans (m1 q)
  have dig2 : DigMem u2 gd := Winner.digest_keep dig (fun q lo hi => m2 q (by rintro rfl; have h0 : (0x4ffe8#64 : Word).toNat = 0x4ffe8 := rfl; omega))
  have aT : Retry.PrefixAt t j cache := a.keep (Winner.protect fr)
  have x30t : u2.getReg .x30 = Retry.cell t (0x18040 + 8 * l.val) := by
    rw [x30]; unfold Retry.cell; exact m1 _
  obtain ⟨u3, k3, c3, hk3, hc3, s3, r3, m3, lk⟩ :=
    preLookup_run hc p2 dig2 sameU2 aT r18 x30t r31 r7
  rw [empty] at lk
  have mat3 : Matrix (layer l) co u3 := fun a ha b hb =>
    have sp := TreeT.leafSpace (l := layer l) ⟨a, ha⟩
    have hlo : 0x50000 ≤ leafSrc (layer l) a := by unfold leafSrc; omega
    have hhi : leafSrc (layer l) a + 528 ≤ 0xd4000 := sp.srcHi
    have hlen : (row91 (layer l)).size = htL l := by fin_cases l <;> rfl
    have hmax : htL l ≤ 22 := by fin_cases l <;> decide
    have hb' : b < 22 := lt_of_lt_of_le (hlen ▸ hb) hmax
    node_keep (by omega) (mat a ha b hb)
      (fun q hq hq' => (m3 q).trans (sameU2 q (by rintro rfl; have h0 : (0x4ffe8#64 : Word).toNat = 0x4ffe8 := rfl; omega)))
  have ro3 : Table l u3 := table_keep_high (loaded (p.data_at fit inputs.1).2.1 (layer l))
    (fun q hq => (m3 q).trans (sameU2 q (by rintro rfl; simp at hq)))
  have pre := ((jump.trans s1).trans s2).trans s3
  have rows := preFresh_run hc shared link.lower.folds lk hl
    ((r3 _ (by decide)).trans r18) ((r3 _ (by decide)).trans r19)
    ((r3 _ (by decide)).trans x29) ((m3 _).trans spill) mat3 ro3
  refine (SimRun.bind_flat (m₂ := 27 + Lower.price (layer l)) (SimRun.steps_then pre rows) ?_).conseq (by omega) (fun _ _ _ x _ => x)
  rintro stW ys _ ⟨kw, ⟨pw, spW, x29W, wrW, ends, save, cyW, caW, blW⟩, _, rfl⟩ _
  have ne : l.val ≠ 3 := by omega
  have sr := FreshRows.slab_room l
  have frW : MemEqOutside (SFit.treeFrame l false) s stW := by
    intro q hq
    refine (wrW q ?_ ?_ ?_ ?_).trans ((m3 q).trans ((m2 q (by rintro rfl; simp [SFit.treeFrame, ne] at hq)).trans ((m1 q).trans (fr q ?_))))
    all_goals simp [SFit.treeFrame, ne, Starts.frame, leafDst] at hq ⊢; omega
  have digW := Winner.digest_keep (t := stW) dg (fun q lo hi => frW q (by simp [SFit.treeFrame, ne]; omega))
  have readW : stW.getMem 0x1a038 = w cr := (frW _ (by simp [SFit.treeFrame, ne]; omega)).trans carry
  have dataW : DataAt p.runtime.data (dataBase p.runtime) stW :=
    (Release.inputs fit inp (fun q hq => frW q (by simp [SFit.treeFrame, ne]; omega))).1
  refine (simMapBind (pre_search_run fit hc pw x29W digW readW lt dataW ends) _).conseq le_rfl ?_
  rintro u _ ks ⟨pair, ⟨fixed, mS, spS, roS, bS, cyS, out⟩, rfl⟩ _
  refine ⟨spS, ?_, roS, digest_search mS digW, FreshRows.recorded_keep ?_ save, ?_, ?_, fixed, out⟩
  · intro q hq
    simp only [workFrame, List.forall_mem_append] at hq
    exact (mS q hq.2).trans (frW q hq.1)
  · intro q lo hi; apply mS; simp [searchFrame]; omega
  · simp only [ExecCost.add, ← blW, caW, ca, freshCalls, Nat.zero_add]; omega
  · simp only [ExecCost.add]; omega

theorem again_run (fit : p.Fits) (shared : CodeAt p.image 0x5020 Winner.helpers)
    (stubAt : CodeAt p.image (preStubPC l) (preStub l))
    (hc : CodeAt p.image 0x4b00#64 preCommon)
    (read : CodeAt p.image 0x411c#64 FreshRows.reread)
    (off : BitVec 21) (jump : decodeInstruction p.win = some (.base (.JAL .x0 off)))
    (targetW : 0x26d0 + signExtend21 off = 0x411c#64)
    (d : BitVec 21) (dec : decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)))
    (targetPC : Starts.pc (layer l) 8 + signExtend21 d = preStubPC l)
    (hp : s.pc = Starts.pc (layer l)) (inp : p.Inputs s sk msg)
    (base : s.getReg .x3 = w (dataBase p.runtime)) (tr : s.getReg .x18 = w (htTree l gd.pos.nat))
    (dg : DigMem s gd) (a : Retry.PrefixAt s j cache)
    (empty : cache.wins.lookup (l.val, htTree l gd.pos.nat) = none)
    (carry : s.getMem 0x1a038 = w cr) (lt : cr < htCarryT (l.val+1)) :
    SimRun p.image s (htTreeU (againU fullUP) (skSeedOf sk) l (htTree l gd.pos.nat)
      (gd.pos.leafAt l) (htTree (l.val+1) gd.pos.nat) (gd.pos.leafAt (l.val+1)) cr)
      (FreshRows.treeBudget l + 16) (Queried l gd cr (0x411c#64 + 60) s) := by
  rw [tree_again]
  refine SimRun.bind_flat (tree_run fit shared stubAt hc d dec targetPC hp inp base tr dg a empty carry lt) ?_
  intro t y c h _
  refine (ask_run (gd := gd) (y := y) fit read off jump targetW lt h.offer h.out).conseq le_rfl ?_
  rintro u _ k ⟨rfl, sp, mem, out, cy, b, _⟩ _
  have sub : MemEqOutside searchFrame t u := by
    intro q hq; apply mem; simp [searchFrame, FreshRows.readFrame] at hq ⊢; omega
  refine ⟨sp.trans h.stack, ?_, digest_search sub h.digest, FreshRows.recorded_keep ?_ h.saved,
    Nat.add_le_add h.blocks b, ?_, out⟩
  · intro q hq; exact (sub q ((List.forall_mem_append.mp hq).2)).trans (h.frame q hq)
  · intro q lo hi; apply mem; have := FreshRows.slab_room l; simp [FreshRows.readFrame]; omega
  · have := h.cycles; simp only [ExecCost.add]; omega

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Pre
