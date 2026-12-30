import ShrincsGolfCandidate.Match.Machine.KeygenSelect
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

namespace Sr.TopE.Select.Fallback
open Packed UO UO.Retry.Twins
open Packed.Setup (d3)
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxHeartbeats 900000
set_option maxRecDepth 8000

variable {im : Image} {pc : Word} {s t u orig : MachineState} {i j eb n : Nat}
  {d : WalkPlan} {es : List PEnt} {ys : List (List Node)} {k x cap : Nat}
  {m : Nat} {l r : Tr} {st nl nr : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
  {L R : PSt} {aux : MachineState → Nat → Prop}
variable {tip : Bool}
variable {start : Nat}

def candidates (eb : Nat) := 0xa30000 + 8*(eb/16)

theorem candidates_before {b : Nat} (h : eb+24*n ≤ b) :
    candidates eb+8*n ≤ candidates b := by unfold candidates; omega

theorem candidates_space (lo : 0x700000 ≤ eb) (hi : eb+24*n ≤ 0x98ec00) :
    candidates eb%8 = 0 ∧ 0xdb0000 ≤ candidates eb ∧ candidates eb+8*n ≤ 0xf00000 := by
  unfold candidates
  omega

/-- Yukon R-d: the 72 words after the signer's order subroutine (not run: the subroutine calls the
selector's `CODE_sort` at 0x3500, `sortSiteS`). -/
-- Yukon R-b1 (idea: RKursatV, submission 0ba8e4cd): the 10 pad words hold the books generator's piece `Lz.bP` (P, Hd and the head value; not run from here).
-- Yukon R-d header part (idea: iwantaname21, submission b2b61243; extended by Yukon): the signer's header block and 10 pad words after the order
def orderTail : List (BitVec 32) := List.replicate 62 0x00000013#32 ++
  [0x001f1693#32, 0x00d636b3#32, 0x0016c693#32, 0x00df1f33#32, 0x01c69693#32, 0x40df8fb3#32, 0x41e606b3#32, 0x01069693#32, 0x01f686b3#32, 0x6a80106f#32]

/-- Yukon R-d (idea: iwantaname21, submission b2b61243): the sorter reached by the signer's `jal x1,-2080`
at `p+52`. -/
def sortSiteS (p : Word) : Word := p + 52 + signExtend21 (2095084#21)

def orderCode : List (BitVec 32) := [
  0x0084ea83#32,0x0184ec83#32,0x0204bb03#32,
  0x004ad313#32,0x00331313#32,0x00a30bb7#32,0x006b8bb3#32,
  0x00f00537#32,0x00f295b7#32,0x000a8693#32,0x00000893#32,0x00f52a37#32,0x00000c13#32,
  0xfecff0ef#32] ++ batchUsableCode ++ [0x000d8067#32] ++ orderTail

shrincs_block orderLoad := symRun {} (orderCode.take 3) 0x1000#64 3
shrincs_block orderSetup := symRun {} ((orderCode.drop 3).take 10) 0x1000#64 10

theorem order_load (hc : CodeAt im pc orderCode) (hp : s.pc = pc)
    (hi : i < 824) (row : s.getReg .x9 = W (stateAddr i))
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb)
    (cnt : countAt s (stateAddr i) = n)
    (last : s.getMem (W (stateAddr i+32)) = W (candidates eb+8*j)) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+12 ∧ RegsPreserved [.x21,.x22,.x25] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x21 = W eb ∧
      t.getReg .x25 = W n ∧ t.getReg .x22 = W (candidates eb+8*j) := by
  have link : CodeAt im pc (orderCode.take 3) := by
    simpa using CodeAt.sub hc 0 3 (by decide)
  have run := symRun_reloc orderLoad rfl link s hp (by
    simp only [Result.obligs,orderLoad.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_pc0 pc 12,SymState.regsPreserved rfl s _,fun _ => rfl,?_,?_,?_⟩
  all_goals
    simp only [SymState.toState_getReg,orderLoad.res,RegFile.get,E.eval,BinOp.eval,row,W,
      bv_ofNat_add (stateAddr i) 8,bv_ofNat_add (stateAddr i) 24,bv_ofNat_add (stateAddr i) 32]
  · rw [← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,W]
  · rw [← cnt,countAt]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord]
  · exact last

def orderClob := [Reg.x1,.x6,.x10,.x11,.x13,.x17,.x20,.x23,.x24]

theorem candidate_index (addr : Word) (ptr : addr = W eb) (hi : eb < MEMORY_BYTES) :
    0xa30000#64 + ((addr >>> 4) <<< 3) = W (candidates eb) := by
  rw [ptr]
  apply BitVec.eq_of_toNat_eq
  unfold MEMORY_BYTES at hi
  simp [W,candidates,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem order_index (s : MachineState) (x : Word) :
    (orderSetup.res.st.toState s x).getReg .x23 =
      0xa30000#64 + ((s.getReg .x21 >>> 4) <<< 3) := by
  simp only [SymState.toState_getReg,orderSetup.res,RegFile.get,E.eval,BinOp.eval]

  exact BitVec.add_comm _ _

theorem order_setup (hc : CodeAt im pc orderCode) (hp : s.pc = pc+12)
    (ptr : s.getReg .x21 = W eb) (hi : eb < MEMORY_BYTES) :
    ∃ t, Steps im s 11 11 t ∧ t.pc = sortSiteS pc ∧ RegsPreserved orderClob s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x1 &&& ~~~1#64 = pc+56 ∧
      t.getReg .x10 = 0xf00000 ∧ t.getReg .x11 = 0xf29000 ∧
      t.getReg .x13 = W eb ∧ t.getReg .x17 = 0 ∧ t.getReg .x20 = 0xf52000 ∧
      t.getReg .x23 = W (candidates eb) ∧ t.getReg .x24 = 0 := by
  have step := symRun_reloc orderSetup rfl (CodeAt.sub hc 3 10 (by decide)) s hp trivial
  let v := orderSetup.res.st.toState s (orderSetup.res.pc.eval s + ((pc+12)-4096#64))
  have pv : v.pc = pc+52 := bv_reloc_off pc 12 4136 52 rfl
  have go := Steps.of_jal_ra (off := 2095084) ((CodeAt.fetch_at hc 13 0xfecff0ef#32 rfl v pv).trans rfl)
  refine ⟨_,step.trans go,?_,?_,fun _ => rfl,?_,rfl,rfl,ptr,rfl,rfl,?_,rfl⟩
  · change v.pc + signExtend21 2095084 = _
    rw [pv]; rfl
  · have g : RegsPreserved [.x6,.x10,.x11,.x13,.x17,.x20,.x23,.x24] s v :=
      SymState.regsPreserved rfl s _
    intro r hr
    exact (jal_getReg_ne v _ _ (by intro eq; subst r; simp [orderClob] at hr)).trans
      (g _ (fun h => hr (List.mem_cons_of_mem _ h)))
  · change (v.pc+4#64) &&& ~~~1#64 = _
    rw [pv,BitVec.add_assoc]
    apply bv_and_not_one_of_even
    have := hc.2.1
    rw [BitVec.toNat_add,show (52+4#64).toNat = 56 from rfl]; omega
  · change v.getReg .x23 = _
    exact (order_index s _).trans (candidate_index _ ptr hi)

theorem order_return (hc : CodeAt im pc orderCode) (hp : s.pc = pc+56+60) :
    Steps im s 1 1 (s.setPC (s.getReg .x27 &&& ~~~1#64)) := by
  have hf : fetch im s = some (.base (.JALR .x0 .x27 0)) :=
    (CodeAt.fetch_at hc 29 0x000d8067#32 rfl s (by rw [hp,BitVec.add_assoc]; rfl)).trans rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x27 0)) =
      some (s.setPC (s.getReg .x27 &&& ~~~1#64)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12]
  exact Steps.step hf hs (Steps.refl _)

structure Waiting (s : MachineState) (i cap : Nat) (tip : Bool) (es : List PEnt)
    (U : List Nat) : Prop where
  ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = d3.entry i
  count : countAt s (stateAddr i) = es.length
  data : Marked s (d3.entry i) (es.mapIdx (record tip))
  space : d3.entry i+24*es.length ≤ d3.bucket 1
  room : es.length ≤ 2*cap
  list : ∃ J : List Nat, J.Nodup ∧ (∀ j ∈ J, j < es.length) ∧ J.length ≤ cap ∧
    U = loneP es J ∧ Arr s (candidates (d3.entry i)) J ∧
    s.getMem (W (stateAddr i+32)) = W (candidates (d3.entry i)+8*J.length)

theorem Waiting.payload {U : List Nat} {tip : Bool} (h : Waiting s i cap tip es U)
    (rows : Eqr s t (stateAddr i) (stateAddr i+40))
    (p : Payload s t (d3.entry i) es.length) (c : Eqr s t 0xdb0000 0xf00000)
    (il : 2 ≤ i) (hi : i < 824) : Waiting t i cap tip es U := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry i := (v.1 i il hi).2.1
  obtain ⟨J,nd,ok,le,eq,src,last⟩ := h.list
  have size : J.length ≤ es.length := by
    have sub : J ⊆ List.range es.length := fun j hj => List.mem_range.mpr (ok j hj)
    simpa using List.Nodup.length_le_of_subset nd sub
  have room := h.space
  rw [Setup.top_bounds.1] at room
  have a := candidates_space (n := J.length) lo (by omega)
  refine ⟨?_,?_,h.data.payload (by simpa using p),h.space,h.room,J,nd,ok,le,eq,?_,?_⟩
  · rw [W,rows _ (by omega) (by omega)]; exact h.ptr
  · unfold countAt; rw [rows _ (by omega) (by omega)]; exact h.count
  · intro j hj
    exact (c _ (by omega) (by omega)).trans (src j hj)
  · rw [W,rows _ (by omega) (by omega)]; exact last

def orderWrites (i n : Nat) := [(d3.entry i,d3.entry i+24*n),(0xf00000,0xf58000)]
def orderRegs := [Reg.x1,.x20,.x21,.x22,.x23,.x24,.x25] ++ leafClob

structure Ordered (s : MachineState) (i : Nat) (tip : Bool) (es : List PEnt)
    (U : List Nat) : Prop where
  data : EntsAt s (d3.entry i) (es.mapIdx (record tip))
  upper : ∀ j ∈ U, fld 48 s (d3.entry i) j = 0
  chain : Chain 32 s (d3.entry i) U
  distinct : U.Nodup
  valid : ∀ j ∈ U, j < es.length
  head : s.getReg .x24 = W (hd1 U)
  last : s.getReg .x20 = W (0xf52000+2*U.length)
  indices : ∀ j < U.length, (s.getHalfword (W (0xf52000+2*j))).toNat = U.reverse.getD j 0+1

theorem order_run (hc : CodeAt im pc orderCode) (sa : CodeAt im (sortSiteS pc) CODE_sort) (hp : s.pc = pc)
    {U : List Nat} {tip : Bool} (il : 2 ≤ i) (hi : i < 824) (small : cap ≤ 10260)
    (row : s.getReg .x9 = W (stateAddr i)) (h : Waiting s i cap tip es U) :
    ∃ t n, Steps im s n n t ∧ n ≤ SFit.sortCost (2*cap)+15*cap+8 ∧
      t.pc = s.getReg .x27 &&& ~~~1#64 ∧ RegsPreserved orderRegs s t ∧
      MemEqOutside (orderWrites i es.length) s t ∧ Ordered t i tip es U := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have al : d3.entry i%8 = 0 := (v.1 i il hi).1
  have lo : 0x700000 ≤ d3.entry i := (v.1 i il hi).2.1
  have bound := h.space
  rw [Setup.top_bounds.1] at bound
  have len := h.room
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨J,nd,ok,le,rfl,src,last⟩ := h.list
  have size : J.length ≤ es.length := by
    have sub : J ⊆ List.range es.length := fun j hj => List.mem_range.mpr (ok j hj)
    simpa using List.Nodup.length_le_of_subset nd sub
  obtain ⟨ca,cl,cu⟩ := candidates_space (n := J.length) lo (by omega)
  obtain ⟨u,load,pu,gu,mu,ptr,cnt,idx⟩ := order_load hc hp hi row h.ptr h.count last
  obtain ⟨w,setup,pw,gw,mw,ra,a,b,slab,flag,dst,base,empty⟩ :=
    order_setup hc pu ptr (by omega)
  have mem (p : Word) : w.getMem p = s.getMem p := (mw _).trans (mu _)
  let F := es.mapIdx (record tip)
  have lf : F.length = es.length := by simp [F]
  have geo : Geo 0xf00000 0xf29000 (d3.entry i) F.length :=
    ⟨by decide,by decide,al,by omega,by omega,by omega,.inl (by omega),.inr (by omega),.inr (by omega)⟩
  have scan : UsableLayout (candidates (d3.entry i)) 0xf52000 (d3.entry i) J.length F.length :=
    ⟨ca,by decide,al,by omega,by omega,by omega,.inr (by omega),.inl (by omega),.inr (by omega)⟩
  have data := h.data.move (t := w) (fun _ _ _ => mem _)
  have sort : CodeAt im (sortSiteS pc) CODE_sort := sa
  have usable : CodeAt im (pc+56) batchUsableCode := CodeAt.sub hc 14 15 (by decide)
  obtain ⟨z,k,run,price,pz,_,head,stop,ents,upper,chain,gz,mz,ix⟩ :=
    batch_sort_usable_run sort usable (es := F) J geo scan (.inl cu) (.inl (by omega))
      (by omega) nd (by rwa [lf]) pw ra (by rw [lf,gw _ (by decide),cnt]) a b slab flag
      data.1 data.2 ((gw _ (by decide)).trans idx) base ((gw _ (by decide)).trans ptr)
      dst empty (fun j hj => (mem _).trans (src j hj))
  have exit := order_return hc pz
  have g : RegsPreserved orderRegs s z :=
    (gu.trans gw (by decide) (by decide) : RegsPreserved orderRegs s w).trans gz
      (fun _ h => h) (by decide)
  have eq : loneP F J = loneP es J := Top.stored_lone tip es J
  rw [eq] at head stop upper chain ix price
  have ul : (loneP es J).length ≤ J.length := List.length_filter_le _ _
  have bill := sort_cost len
  rw [lf] at price
  refine ⟨_,_,((load.trans setup).trans run).trans exit,by omega,
    congrArg (· &&& ~~~1#64) (g .x27 (by decide)),fun r hr => g r hr,?_,
    ⟨fun j hj => ents j hj,fun j hj => upper j hj,?_,nd.filter _,fun j hj =>
      ok j (List.mem_of_mem_filter hj),head,stop,fun j hj => ix j hj⟩⟩
  · intro p out
    refine (mz p ?_).trans (mem p)
    simp only [orderWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out ⊢
    omega
  · exact Chain.frameZ (s := z) (t := z.setPC (z.getReg .x27 &&& ~~~1#64))
      (n := es.length) (fun _ _ => rfl) _
      (fun j hj => ok j (List.mem_of_mem_filter hj)) chain

structure Completed (s : MachineState) (i : Nat) (old : PSt) (a : Top.Child) : Prop where
  pre : old.es <+: a.1.es
  lower : old.es.length ≤ a.2.1
  upper : a.2.1 ≤ a.1.es.length
  small : a.2.1 ≤ d3.capacity i
  fit : a.1.es.length ≤ (if i < 412 then 2 else 1)*d3.capacity i
  links : clearFrom s (d3.entry i) old.es.length a.2.1
  waiting : ∃ tip, Waiting s i (d3.capacity i) tip a.1.es a.2.2

section Children
variable {A B : PSt} {a b : Top.Child} {q : List (Nat × Nat)} {F : List PEnt}

theorem Completed.child (h : Completed s i A a) : ChildAt s i a.1 := by
  obtain ⟨tip,w⟩ := h.waiting
  exact ⟨w.ptr,w.space,tip,w.data.1⟩

theorem Completed.short (h : Completed s i A a) (il : 2 ≤ i) (hi : i < 824) :
    a.2.1 ≤ 65535 :=
  h.small.trans (((show d3.Valid from Setup.plan_valid 3 0).1 i il hi).2.2.2.1.le)

theorem Progress.waiting {start : Nat} (h : Progress orig i m cap start L R nl nr t st)
    (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m) (size : d3.capacity i = cap)
    (la : ChildAt orig (2*i) L) (ra : ChildAt orig (2*i+1) R)
    (le : nl ≤ L.es.length) (re : nr ≤ R.es.length)
    {j : Nat} {C : PSt} {U : List Nat} (ij : i < j) (jh : j < 824)
    (pay : Payload orig t (d3.entry j) C.es.length)
    (w : ∃ tip, Waiting orig j (d3.capacity j) tip C.es U) :
    ∃ tip, Waiting t j (d3.capacity j) tip C.es U := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry i := (v.1 _ il (by change i < 824; omega)).2.1
  have l1 : 0x700000 ≤ d3.entry (2*i) := (v.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have l2 : 0x700000 ≤ d3.entry (2*i+1) := (v.1 _ (by omega) (by change 2*i+1 < 824; omega)).2.1
  obtain ⟨bl,bu⟩ := Plan.bucket_room v (by omega) hi
  have p := Plan.entry_room v il (by omega)
  have pl := la.high
  have pr := ra.high
  rw [md] at bu
  rw [size] at p
  have := Setup.top_bounds.1
  obtain ⟨tip,data⟩ := w
  refine ⟨tip,data.payload ?_ pay ?_ (by omega) jh⟩
  all_goals
    intro z zl zh
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by first | omega | unfold stateAddr at zh; omega)]
    simp only [moreArea,linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at zl zh ⊢
    omega

structure Filled (s t : MachineState) (i m cap : Nat) (es F : List PEnt)
    (a b : Top.Child) : Prop where
  pre : es <+: F
  fresh : clearFrom t (d3.entry i) es.length F.length
  left : ∃ tip, Waiting t (2*i) (d3.capacity (2*i)) tip a.1.es a.2.2
  right : ∃ tip, Waiting t (2*i+1) (d3.capacity (2*i+1)) tip b.1.es b.2.2
  post : ∃ step, Prefix (Progress s i m cap es.length a.1 b.1 a.2.1 b.2.1)
    i cap a.2.1 b.2.1 t F step

theorem join_from_children (hc : CodeAt im pc completionCode)
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (wl : Wf l a.1) (wr : Wf r b.1)
    (hp : s.pc = pc) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (a.2.1+b.2.1))
    (left : s.getReg .x3 = W a.2.1) (right : s.getReg .x4 = W b.2.1)
    (ca : Completed s (2*i) A a) (cb : Completed s (2*i+1) B b)
    (queues : Packed.Children d3 s i m A B)
    (even : A.es.length = (st+1)/2 ∧ B.es.length = st/2)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap A.es.length B.es.length es st q) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x a.1 b.1 (a.1.es.take a.2.1) (b.1.es.take b.2.1)
      (cap+a.2.1+b.2.1) es st q) (77*(cap-es.length)+167*(a.2.1+b.2.1-st)+16)
      fun t F _ calls => t.pc = pc+704 ∧ F.length = es.length+calls ∧ Filled s t i m cap es F a b := by
  have hi : i < 412 := rows.2.1
  have md : d3.modulus i = m := rows.2.2.2.1
  have size : d3.capacity i = cap := rows.2.2.1
  have sum : st ≤ a.2.1+b.2.1 := by have := ca.lower; have := cb.lower; omega
  have front := front_of_children queues even ca.pre cb.pre ca.lower cb.lower ca.links cb.links
  have run := complete_join hc il loc ca.upper cb.upper
    ⟨ca.short (by omega) (by omega),cb.short (by omega) (by omega)⟩
    (child_separation il hi ca.fit) wl wr hp id cur index total left right front
    ca.child cb.child rows slab (mi.mono ca.lower cb.lower) sum
  refine (Wk.Amt.inv run (Wk.more_pre _ _ _ _ _ _ _ _ _ _ _ _)).mono le_rfl ?_
  rintro t F c calls price ⟨⟨pt,len,step,post⟩,pre⟩
  have z := post.keep.fresh
  rw [post.slab.count] at z
  exact ⟨pt,len,pre,z,
    post.keep.waiting il hi md size ca.child cb.child ca.upper cb.upper
      (C := a.1) (by omega) (by omega) post.keep.ldata ca.waiting,
    post.keep.waiting il hi md size ca.child cb.child ca.upper cb.upper
      (C := b.1) (by omega) (by omega) post.keep.rdata cb.waiting,step,post⟩

end Children

def tipIndices : List (BitVec 32) := [
  0x00040937#32,0x00641493#32,0x012484b3#32,0x0084ea83#32,
  0x004ad313#32,0x00331313#32,0x00a30bb7#32,0x006b8bb3#32,
  0x000bb023#32,0x00100313#32,0x006bb423#32,0x00200313#32,0x006bb823#32,
  0x00300313#32,0x006bbc23#32,0x00400313#32,0x026bb023#32,0x028b8b13#32,0x0364b023#32]

shrincs_block tipRow := symRun {} (tipIndices.take 3) 0x1000#64 3
shrincs_block tipBase := symRun {} ((tipIndices.drop 3).take 5) 0x1000#64 5
shrincs_block tipStores := symRun {} ((tipIndices.drop 8).take 11) 0x1000#64 11

theorem tip_base (hc : CodeAt im pc tipIndices) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (hi : i < 824)
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb) (bound : eb < MEMORY_BYTES) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pc+32 ∧ t.getReg .x9 = W (stateAddr i) ∧
      t.getReg .x23 = W (candidates eb) ∧ RegsPreserved [.x6,.x9,.x18,.x21,.x23] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  have link : CodeAt im pc (tipIndices.take 3) := by simpa using CodeAt.sub hc 0 3 (by decide)
  have run := symRun_reloc tipRow rfl link s hp trivial
  let v := tipRow.res.st.toState s (tipRow.res.pc.eval s + (pc-4096#64))
  have pv : v.pc = pc+12 := bv_reloc_pc0 pc 12
  have gv : RegsPreserved [.x9,.x18] s v := SymState.regsPreserved rfl s _
  have row : v.getReg .x9 = W (stateAddr i) := by
    change (s.getReg .x8 <<< 6) + 0x40000#64 = _
    rw [id,BitVec.add_comm]
    unfold W stateAddr
    rw [← bv_ofNat_add]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]; omega
  have step := symRun_reloc tipBase rfl (CodeAt.sub hc 3 5 (by decide)) v pv (by
    simp only [Result.obligs,tipBase.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let t := tipBase.res.st.toState v (tipBase.res.pc.eval v + (pc+12-4096#64))
  have gt : RegsPreserved [.x6,.x21,.x23] v t := SymState.regsPreserved rfl v _
  have addr : t.getReg .x21 = W eb := by
    simp only [t,SymState.toState_getReg,tipBase.res,RegFile.get,E.eval,BinOp.eval,row,W,
      bv_ofNat_add (stateAddr i) 8]
    rw [← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,W]
    rfl
  refine ⟨t,run.trans step,bv_reloc_off pc 12 4116 32 rfl,row,?_,
    gv.trans gt (by decide) (by decide),fun _ => rfl⟩
  refine Eq.trans ?_ (candidate_index _ addr bound)
  simp only [t,SymState.toState_getReg,tipBase.res,RegFile.get,E.eval,BinOp.eval]
  exact BitVec.add_comm _ _

def tipArea (i dst : Nat) := [(stateAddr i+32,stateAddr i+40),(dst,dst+40)]

theorem tip_stores (hc : CodeAt im pc tipIndices) (hp : s.pc = pc+32)
    (hi : i < 824) (row : s.getReg .x9 = W (stateAddr i)) {dst : Nat}
    (da : dst%8 = 0) (lo : 0xdb0000 ≤ dst) (bound : dst+40 ≤ 0xf00000)
    (base : s.getReg .x23 = W dst) :
    ∃ t, Steps im s 11 11 t ∧ t.pc = pc+76 ∧ RegsPreserved [.x6,.x22] s t ∧
      MemEqOutside (tipArea i dst) s t ∧ Arr t dst (List.range 5) ∧
      t.getMem (W (stateAddr i+32)) = W (dst+40) := by
  have run := symRun_reloc tipStores rfl (CodeAt.sub hc 8 11 (by decide)) s hp (by
    simp only [Result.obligs,tipStores.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,base,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let t := tipStores.res.st.toState s (tipStores.res.pc.eval s + (pc+32-4096#64))
  have mem (p : Word) : t.getMem p =
      if p = W (stateAddr i+32) then W (dst+40) else
      if p = W (dst+32) then 4 else if p = W (dst+24) then 3 else
      if p = W (dst+16) then 2 else if p = W (dst+8) then 1 else
      if p = W dst then 0 else s.getMem p := by
    simp only [t,SymState.toState_getMem,tipStores.res,memEval,Addr.eval,E.eval,BinOp.eval,
      row,base,W,BitVec.add_zero,bv_ofNat_add (stateAddr i) 32,bv_ofNat_add dst 32,
      bv_ofNat_add dst 24,bv_ofNat_add dst 16,bv_ofNat_add dst 8,bv_ofNat_add dst 40]
    rfl
  refine ⟨t,run,bv_reloc_off pc 32 4140 76 rfl,SymState.regsPreserved rfl s _,?_,?_,
    by rw [mem,if_pos rfl]⟩
  · intro p out
    simp only [tipArea,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at out
    rw [mem]
    split_ifs <;> first | rfl | (subst p; unfold W at out; rw [bv_ofNat_toNat_of_lt
      (by first | omega | unfold stateAddr; omega)] at out; omega)
  · intro j hj
    rw [List.length_range] at hj
    rw [mem,List.getElem_range]
    simp only [W,← BitVec.toNat_inj,BitVec.toNat_ofNat,stateAddr]
    split_ifs <;> try simp only [show (4 : Word).toNat = 4 from rfl,show (3 : Word).toNat = 3 from rfl,
      show (2 : Word).toNat = 2 from rfl,show (1 : Word).toNat = 1 from rfl,show (0 : Word).toNat = 0 from rfl]
    all_goals omega

def childCode := completionCode ++ [0x19c00313#32,0x04646863#32] ++ tipIndices
theorem child_completion (hc : CodeAt im pc childCode) : CodeAt im pc completionCode := by
  rw [← BitVec.add_zero pc]
  exact CodeAt.sub hc 0 176 (by decide)

shrincs_block whichChild := symRun {} [0x19c00313#32,0x04646863#32] 0x1000#64 2

theorem child_dispatch (hc : CodeAt im pc childCode) (hp : s.pc = pc+704)
    (id : s.getReg .x8 = W i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i < 412 then pc+788 else pc+712) ∧
      RegsPreserved [.x6] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc whichChild rfl (CodeAt.sub hc 176 2 (by decide)) s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if (s.getReg .x8).ult 412#64 then 4180#64 else 4104#64) + (pc+704-4096#64) = _
  have lt : (s.getReg .x8).ult 412#64 = true ↔ i < 412 := by
    simp [id,W,BitVec.ult]; omega
  by_cases h : i < 412
  · rw [if_pos (lt.mpr h),if_pos h]; exact bv_reloc_off pc 704 4180 788 rfl
  · rw [if_neg (mt lt.mp h),if_neg h]; exact bv_reloc_off pc 704 4104 712 rfl

def tipWrites (i old : Nat) :=
  [(0x1000,0x1060),(stateAddr i+24,stateAddr i+40),
    (d3.entry i+24*old,d3.entry i+24*5),(candidates (d3.entry i),candidates (d3.entry i)+40)]

theorem tip_child (hc : CodeAt im pc childCode)
    (hp : s.pc = pc) (loc : Located 3 (.tip cap) i k x) (id : s.getReg .x8 = W i)
    (hd : d3.top.Descriptors s ys) (rows : Rows d3.top s ys (.tip cap) i k x)
    (ev : Even (.tip cap) (.tip es)) (rest : Restored d3.top s (.tip cap) i (.tip es)) :
    Amt im s (batchP (htCtx 3 0 ys) (.tip cap) k x (.tip es)) (34+62*(cap-es.length))
      fun t a _ calls =>
        calls+es.length = cap ∧ t.pc = pc+788 ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x8 = W i ∧ d3.top.Descriptors t ys ∧ Completed t i (.tip es) a ∧
        Batch t (.tip cap) i a.1 ∧ MemEqOutside (tipWrites i es.length) s t := by
  have five : cap = 5 := loc.tip.1
  subst cap
  have run := Wk.Amt.inv (complete_tip (child_completion hc) hp loc id hd rows ev rest) (Wk.batch_pre _ _ _ _)
  rw [← bind_pure (batchP _ _ _ _ _)]
  refine Amt.bind run (by omega) ?_
  rintro u a c calls price ⟨⟨num,pu,sp,idx,desc,done,fresh,mu⟩,pre⟩
  obtain ⟨F,rfl,len,slab,ih,size,il,room,data⟩ := done
  have hi : i < 824 := ih
  have limit : d3.capacity i = 5 := size
  have bound := room
  rw [Setup.top_bounds.1,len] at bound
  obtain ⟨al,lo,last⟩ := candidates_space (n := 5) slab.lo bound
  have hm : MEMORY_BYTES = 2^24 := rfl
  have indices : CodeAt im (pc+712) tipIndices := CodeAt.sub hc 178 19 (by decide)
  obtain ⟨w,go,pw,gw,mw⟩ := child_dispatch hc pu idx hi
  have large : 412 ≤ i := rows.1
  rw [if_neg (by omega)] at pw
  obtain ⟨v,a,pv,row,base,gv,mv⟩ := tip_base indices pw ((gw _ (by decide)).trans idx)
    hi (eb := d3.entry i) (by rw [mw]; exact slab.ptr) (by omega)
  obtain ⟨t,b,pt,gt,mt,arr,stop⟩ := tip_stores indices pv hi row al lo last base
  have mem : MemEqOutside (tipArea i (candidates (d3.entry i))) u t :=
    fun p h => (mt p h).trans ((mv p).trans (mw p))
  have frame : RowFrame d3.top u t := by
    constructor
    · intro j jh o oh side
      change j < 824 at jh
      apply mem
      rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
      simp only [tipArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
    · intro z zl zh
      apply mem
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp only [tipArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
  have lo' := slab.lo
  have same : Eqr u t (d3.entry i) (d3.entry i+24*5) := by
    intro z zl zh
    apply mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [tipArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have marked := slab.data.move (t := t) (by rwa [List.length_mapIdx,len])
  have ptr : (extractWord32 (t.getMem (W (stateAddr i+8))) 0).toNat = d3.entry i :=
    ((frame.descriptors desc).2 _ (by omega) ih).2
  have cnt : countAt t (stateAddr i) = F.length := by
    unfold countAt
    rw [mem]; exact slab.count
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [tipArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have g : RegsPreserved [.x6,.x9,.x18,.x21,.x22,.x23] u t :=
    (gw.trans gv (by decide) (by decide) : RegsPreserved [.x6,.x9,.x18,.x21,.x23] u v).trans
      gt (by decide) (by decide)
  refine (Amt.steps (k1 := 21) (K := 0) ((go.trans a).trans b) le_rfl le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ h => h)
  rw [BitVec.add_assoc] at pt
  refine ⟨num,pt,(g _ (by decide)).trans sp,(g _ (by decide)).trans idx,frame.descriptors desc,
    ⟨pre,ev,len.ge,limit.ge,?_,fresh.move same,true,ptr,cnt,marked,room,?_,
      List.range 5,List.nodup_range,?_,by rw [List.length_range,limit],rfl,arr,?_⟩,
    ⟨ih,size,il,room,ptr,data.high,marked.1,by simp⟩,?_⟩
  · change F.length ≤ _
    rw [limit,len]; split <;> decide
  · change F.length ≤ _
    omega
  · intro j hj
    change j < F.length
    rw [len]
    exact List.mem_range.mp hj
  · rw [List.length_range]; exact stop
  · intro p out
    rw [mem,mu]
    all_goals
      simp only [tipWrites,tipArea,changes,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at out ⊢
      omega

section Arrange
variable {a b : Top.Child} {tl tr : Bool}

def arrangeCode : List (BitVec 32) := [
  0x00741493#32,0x012484b3#32,0x01800def#32,
  0x0084e203#32,0x000c0193#32,0x04048493#32,0x00800def#32,0x19c0006f#32] ++
  orderCode ++ [
  0x0084e503#32,0x00020a93#32,0x00018c13#32,0x00641493#32,0x012484b3#32,
  0x00f525b7#32,0x00100893#32,0x00c4e303#32,0x0044e383#32,0x00339393#32,
  0x007303b3#32] ++ clearCode

shrincs_block toFirst := symRun {} (arrangeCode.take 2) 0x1000#64 2
shrincs_block toSecond := symRun {} ((arrangeCode.drop 3).take 3) 0x1000#64 3
shrincs_block pastSort := symRun {} [0x19c0006f#32] 0x1000#64 1
shrincs_block toParent := symRun {} ((arrangeCode.drop 110).take 7) 0x1000#64 7
shrincs_block limits := symRun {} ((arrangeCode.drop 117).take 4) 0x1000#64 4

theorem to_first (hc : CodeAt im pc arrangeCode) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ RegsPreserved [.x9] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x9 = W (stateAddr (2*i)) := by
  have link : CodeAt im pc (arrangeCode.take 2) := by simpa using CodeAt.sub hc 0 2 (by decide)
  refine ⟨_,symRun_reloc toFirst rfl link s hp trivial,bv_reloc_pc0 pc 8,
    SymState.regsPreserved rfl s _,fun _ => rfl,?_⟩
  change (s.getReg .x8 <<< 7) + s.getReg .x18 = _
  rw [id,tbl,BitVec.add_comm]
  unfold W stateAddr
  rw [← bv_ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]; omega

theorem to_second (hc : CodeAt im pc arrangeCode) (hp : s.pc = pc+12)
    (hi : i < 412) (row : s.getReg .x9 = W (stateAddr (2*i)))
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i)+8))) 0).toNat = d3.entry (2*i)) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+24 ∧ RegsPreserved [.x3,.x4,.x9] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x9 = W (stateAddr (2*i+1)) ∧
      t.getReg .x4 = W (d3.entry (2*i)) ∧ t.getReg .x3 = s.getReg .x24 := by
  have run := symRun_reloc toSecond rfl (CodeAt.sub hc 3 3 (by decide)) s hp (by
    simp only [Result.obligs,toSecond.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_off pc 12 4108 24 rfl,SymState.regsPreserved rfl s _,
    fun _ => rfl,?_,?_,rfl⟩
  · change s.getReg .x9 + 64#64 = _
    rw [row,W,bv_ofNat_add (stateAddr (2*i)) 64]
    congr 1
  · simp only [SymState.toState_getReg,toSecond.res,RegFile.get,E.eval,BinOp.eval,row,W,
      bv_ofNat_add (stateAddr (2*i)) 8]
    rw [← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,W]

theorem Waiting.same {U : List Nat} (h : Waiting s i cap tl es U)
    (eq : ∀ p, t.getMem p = s.getMem p) : Waiting t i cap tl es U := by
  obtain ⟨J,nd,ok,le,hu,arr,last⟩ := h.list
  refine ⟨?_,?_,h.data.move (fun _ _ _ => eq _),h.space,h.room,
    J,nd,ok,le,hu,fun j hj => (eq _).trans (arr j hj),(eq _).trans last⟩
  · rw [eq]; exact h.ptr
  · unfold countAt; rw [eq]; exact h.count

def sortBill (i : Nat) := SFit.sortCost (2*d3.capacity i)+15*d3.capacity i+9

theorem call_order (hc : CodeAt im pc arrangeCode) (sa : CodeAt im (sortSiteS (pc+32)) CODE_sort) (hp : s.pc = pc+8 ∨ s.pc = pc+24)
    {U : List Nat} (il : 2 ≤ i) (hi : i < 824) (small : d3.capacity i ≤ 10260)
    (row : s.getReg .x9 = W (stateAddr i)) (h : Waiting s i (d3.capacity i) tl es U) :
    ∃ t n, Steps im s n n t ∧ n ≤ sortBill i ∧ t.pc = s.pc+4 ∧
      RegsPreserved (.x27 :: orderRegs) s t ∧
      MemEqOutside (orderWrites i es.length) s t ∧ Ordered t i tl es U := by
  have call : ∃ off : BitVec 21, fetch im s = some (.base (.JAL .x27 off)) ∧
      s.pc + signExtend21 off = pc+32 := by
    rcases hp with h|h
    · exact ⟨24,(CodeAt.fetch_at hc 2 _ rfl s h).trans rfl,by rw [h,BitVec.add_assoc]; rfl⟩
    · exact ⟨8,(CodeAt.fetch_at hc 6 _ rfl s h).trans rfl,by rw [h,BitVec.add_assoc]; rfl⟩
  obtain ⟨off,hf,target⟩ := call
  let v := (s.setReg .x27 (s.pc+4)).setPC (pc+32)
  have step : ordinaryStep s (.base (.JAL .x27 off)) = some v := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,v,target]
  have run : Steps im s 1 1 v := Steps.step hf step (Steps.refl _)
  have ret : v.getReg .x27 &&& ~~~1#64 = s.pc+4 := by
    change (s.pc+4) &&& ~~~1#64 = _
    apply bv_and_not_one_of_even
    have := hc.2.1
    rcases hp with h|h
    · rw [h,BitVec.add_assoc,BitVec.toNat_add]; change (pc.toNat+12)%2^64%2=0; omega
    · rw [h,BitVec.add_assoc,BitVec.toNat_add]; change (pc.toNat+28)%2^64%2=0; omega
  have link : CodeAt im (pc+32) orderCode := CodeAt.sub hc 8 102 (by decide)
  obtain ⟨t,n,sort,price,pt,g,m,o⟩ :=
    order_run link sa (s := v) rfl il hi small row (h.same (fun _ => rfl))
  have gv : RegsPreserved [.x27] s v := setReg_regsPreserved (clob := [.x27]) (rd := .x27) (by decide) s (s.pc+4)
  exact ⟨t,_,run.trans sort,by unfold sortBill; omega,pt.trans ret,
    gv.trans g (by decide) (by decide),fun p out => m p out,o⟩

theorem to_parent (hc : CodeAt im pc arrangeCode) (hp : s.pc = pc+28)
    (hi : i < 412) (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (row : s.getReg .x9 = W (stateAddr (2*i+1)))
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i+1)+8))) 0).toNat = d3.entry (2*i+1)) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pc+468 ∧ RegsPreserved [.x9,.x10,.x11,.x17,.x21,.x24] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ Here t i ∧
      t.getReg .x10 = W (d3.entry (2*i+1)) ∧ t.getReg .x11 = 0xf52000 ∧
      t.getReg .x17 = 1 ∧ t.getReg .x21 = s.getReg .x4 ∧ t.getReg .x24 = s.getReg .x3 := by
  have jump := symRun_reloc pastSort rfl (CodeAt.sub hc 7 1 (by decide)) s hp trivial
  let v := pastSort.res.st.toState s (pastSort.res.pc.eval s + ((pc+28)-4096#64))
  have pv : v.pc = pc+440 := bv_reloc_off pc 28 4508 440 rfl
  have vr : v.getReg .x9 = W (stateAddr (2*i+1)) := row
  have run := symRun_reloc toParent rfl (CodeAt.sub hc 110 7 (by decide)) v pv (by
    simp only [Result.obligs,toParent.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,vr,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  have g : RegsPreserved [.x9,.x10,.x11,.x17,.x21,.x24] v
      (toParent.res.st.toState v (toParent.res.pc.eval v + ((pc+440)-4096#64))) :=
    SymState.regsPreserved rfl v _
  refine ⟨_,jump.trans run,bv_reloc_off pc 440 4124 468 rfl,fun r h => (g r h).trans (by cases r <;> rfl),fun _ => rfl,
    ⟨id,?_,tbl⟩,?_,rfl,rfl,rfl,rfl⟩
  · change (s.getReg .x8 <<< 6) + s.getReg .x18 = _
    rw [id,tbl,BitVec.add_comm]
    unfold W stateAddr
    rw [← bv_ofNat_add]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]; omega
  · change (extractWord32 (s.getMem (s.getReg .x9+8#64)) 0).zeroExtend 64 = _
    rw [row,W,bv_ofNat_add (stateAddr (2*i+1)) 8,← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [W]

theorem clear_parent (hc : CodeAt im pc arrangeCode) (hp : s.pc = pc+468)
    {bucket : Nat} (hm : 0 < m) (ba : bucket%8 = 0) (be : bucket+8*m ≤ MEMORY_BYTES)
    (row : Packed.RowAt s (stateAddr i) m bucket) (base : s.getReg .x9 = W (stateAddr i)) :
    ∃ t, Steps im s (4+3*m) (4+3*m) t ∧ t.pc = pc+496 ∧ RegsPreserved [.x6,.x7] s t ∧
      (∀ j < m, t.getMem (W (bucket+8*j)) = 0) ∧
      MemEqOutside [(bucket,bucket+8*m)] s t := by
  have ha := row.align
  have hb := row.bound
  have setup := symRun_reloc limits rfl (CodeAt.sub hc 117 4 (by decide)) s hp (by
    simp only [Result.obligs,limits.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base,W,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let v := limits.res.st.toState s (limits.res.pc.eval s + ((pc+468)-4096#64))
  have pv : v.pc = pc+484 := bv_reloc_off pc 468 4112 484 rfl
  have gv : RegsPreserved [.x6,.x7] s v := SymState.regsPreserved rfl s _
  have addr : (extractWord32 (s.getMem (s.getReg .x9+8#64)) 1).zeroExtend 64 = W bucket := by
    rw [base,W,bv_ofNat_add (stateAddr i) 8,← row.buckets]
    apply BitVec.eq_of_toNat_eq
    simp
  have len : (extractWord32 (s.getMem (s.getReg .x9)) 1).zeroExtend 64 = W m := by
    rw [base,← row.modulus]
    apply BitVec.eq_of_toNat_eq
    simp
  have last : v.getReg .x7 = W (bucket+8*m) := by
    change (extractWord32 (s.getMem (s.getReg .x9+8#64)) 1).zeroExtend 64 +
      ((extractWord32 (s.getMem (s.getReg .x9)) 1).zeroExtend 64 <<< 3) = _
    rw [addr,len]
    apply BitVec.eq_of_toNat_eq
    simp only [W,BitVec.toNat_shiftLeft,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    omega
  have link : CodeAt im (pc+484) clearCode := CodeAt.sub hc 121 3 (by decide)
  obtain ⟨t,run,pt,_,g,zero,mem⟩ := clear_run link m hm bucket _ ba be rfl v pv addr last
  rw [BitVec.add_assoc] at pt
  exact ⟨t,setup.trans run,pt,gv.trans g (by decide) (by decide),zero,fun p out => mem p out⟩

structure LeftList (s : MachineState) (i : Nat) (tl : Bool) (a : Top.Child) : Prop where
  data : EntsAt s (d3.entry i) (a.1.es.mapIdx (record tl))
  upper : ∀ j ∈ a.2.2, fld 48 s (d3.entry i) j = 0
  chain : Chain 32 s (d3.entry i) a.2.2
  distinct : a.2.2.Nodup
  valid : ∀ j ∈ a.2.2, j < a.1.es.length

theorem LeftList.move (h : LeftList s i tl a)
    (eq : Eqr s t (d3.entry i) (d3.entry i+24*a.1.es.length)) : LeftList t i tl a :=
  ⟨h.data.congr (by simpa using eq),
    fun j hj => (fld_congr eq (h.valid j hj)).trans (h.upper j hj),
    Chain.congr (fun j hj => fld_congr eq (h.valid j hj)) h.chain,h.distinct,h.valid⟩

theorem Waiting.after_order (h : Waiting s j (d3.capacity j) tr b.1.es b.2.2)
    (il : 2 ≤ i) (hi : i < j) (jh : j < 824) (sep : d3.entry i+24*n ≤ d3.entry j)
    (mem : MemEqOutside (orderWrites i n) s t) :
    Waiting t j (d3.capacity j) tr b.1.es b.2.2 := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry i := (v.1 _ il (by change i < 824; omega)).2.1
  have bound := h.space
  rw [Setup.top_bounds.1] at bound
  have hm : MEMORY_BYTES = 2^24 := rfl
  apply h.payload _ (payload_of_mem _) _ (by omega) jh
  all_goals
    apply Eqr.of_out mem (by first | omega | unfold stateAddr; omega)
    simp only [orderWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true,stateAddr]
    omega

def pairWrites (i nl nr : Nat) := [(d3.entry (2*i),d3.entry (2*i)+24*nl),
  (d3.entry (2*i+1),d3.entry (2*i+1)+24*nr),(0xf00000,0xf58000)]

def pairRegs := [Reg.x3,.x4,.x9,.x27] ++ orderRegs

structure TwoLists (s : MachineState) (i : Nat) (tl tr : Bool) (a b : Top.Child) : Prop where
  left : LeftList s (2*i) tl a
  right : Ordered s (2*i+1) tr b.1.es b.2.2
  row : s.getReg .x9 = W (stateAddr (2*i+1))
  ptr : s.getReg .x4 = W (d3.entry (2*i))
  head : s.getReg .x3 = W (hd1 a.2.2)

theorem order_both (hc : CodeAt im pc arrangeCode) (sa : CodeAt im (sortSiteS (pc+32)) CODE_sort) (hp : s.pc = pc)
    (il : 1 ≤ i) (hi : i < 412) (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2)
    (sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1))
    (lc : d3.capacity (2*i) ≤ 10260) (rc : d3.capacity (2*i+1) ≤ 10260) :
    ∃ t n, Steps im s n n t ∧ n ≤ sortBill (2*i)+sortBill (2*i+1)+5 ∧ t.pc = pc+28 ∧
      RegsPreserved pairRegs s t ∧ MemEqOutside (pairWrites i a.1.es.length b.1.es.length) s t ∧
      TwoLists t i tl tr a b := by
  obtain ⟨u,first,pu,gu,mu,ru⟩ := to_first hc hp id tbl
  obtain ⟨v,n,ls,ln,pv,gv,mv,lv⟩ :=
    call_order hc sa (.inl pu) (by omega) (by omega) lc ru (left.same mu)
  rw [pu,BitVec.add_assoc] at pv
  have hm : MEMORY_BYTES = 2^24 := rfl
  have bound := left.space
  rw [Setup.top_bounds.1] at bound
  have val : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry (2*i) := (val.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have msv : MemEqOutside (orderWrites (2*i) a.1.es.length) s v :=
    fun p out => (mv p out).trans (mu p)
  have rows : Eqr s v 0x40000 0x60000 := Eqr.of_out msv (by decide)
    (by simp [orderWrites]; omega)
  have ptr := (rows (stateAddr (2*i)+8) (by first | omega | unfold stateAddr; omega) (by first | omega | unfold stateAddr; omega))
  obtain ⟨w,second,pw,gw,mw,rw,slab,head⟩ :=
    to_second hc pv hi ((gv _ (by decide)).trans ru) (by rw [W,ptr]; exact left.ptr)
  have wr := right.after_order (b := b) (by omega) (by omega) (by omega) sep msv
  obtain ⟨t,k,rs,rn,pt,gt,mt,rt⟩ :=
    call_order hc sa (.inr pw) (by omega) (by omega) rc rw (wr.same mw)
  rw [pw,BitVec.add_assoc] at pt
  have eq : Eqr v t (d3.entry (2*i)) (d3.entry (2*i)+24*a.1.es.length) := by
    have e := Eqr.of_out (x := d3.entry (2*i)) (y := d3.entry (2*i)+24*a.1.es.length)
      mt (by omega) (by simp [orderWrites]; omega)
    exact fun p h1 h2 => (e p h1 h2).trans (mw _)
  have chain : LeftList v (2*i) tl a := ⟨lv.data,lv.upper,lv.chain,lv.distinct,lv.valid⟩
  have g : RegsPreserved pairRegs s v := gu.trans gv (by decide) (by decide)
  have g' : RegsPreserved pairRegs v t := gw.trans gt (by decide) (by decide)
  refine ⟨t,_,((first.trans ls).trans second).trans rs,by omega,pt,
    g.trans g' (fun _ h => h) (fun _ h => h),?_,chain.move eq,rt,
    (gt _ (by decide)).trans rw,(gt _ (by decide)).trans slab,
    (gt _ (by decide)).trans (head.trans lv.head)⟩
  intro p out
  refine ((mt p ?_).trans (mw p)).trans (msv p ?_)
  all_goals
    simp only [pairWrites,orderWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out ⊢
    tauto

structure Bounds (i m : Nat) (a b : Top.Child) : Prop where
  low : 1 ≤ i
  high : i < 412
  positive : 0 < m
  le : m ≤ 2^20
  align : d3.bucket i % 8 = 0
  above : d3.bucket 1 ≤ d3.bucket i
  stop : d3.bucket i+8*m ≤ 0xdad2a0
  left : d3.entry (2*i) % 8 = 0
  right : d3.entry (2*i+1) % 8 = 0
  first : 0x700000 ≤ d3.entry (2*i)
  sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1)
  last : d3.entry (2*i+1)+24*b.1.es.length ≤ d3.bucket 1
  small : b.1.es.length < 65536
  room : 0xf52000+2*b.2.2.length ≤ MEMORY_BYTES

theorem bounds (il : 1 ≤ i) (hi : i < 412) (md : d3.modulus i = m)
    (sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1))
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2)
    (rc : d3.capacity (2*i+1) ≤ 10260) : Bounds i m a b := by
  have v : d3.Valid := Setup.plan_valid 3 0
  obtain ⟨ba,hp,le,_⟩ := v.2 i il hi
  obtain ⟨lo,hu⟩ := Plan.bucket_room v il hi
  have l := v.1 (2*i) (by omega) (by change 2*i < 824; omega)
  have r := v.1 (2*i+1) (by omega) (by change 2*i+1 < 824; omega)
  subst m
  refine ⟨il,hi,hp,le,ba,lo,hu,l.1,r.1,l.2.1,sep,right.space,?_,?_⟩
  · have := right.room; omega
  · obtain ⟨J,_,_,le,eq,_⟩ := right.list
    have h : b.2.2.length ≤ J.length := by rw [eq]; exact List.length_filter_le _ _
    unfold MEMORY_BYTES; omega

def arrangeWrites (i m nl nr : Nat) :=
  (d3.bucket i,d3.bucket i+8*m) :: pairWrites i nl nr

structure Arranged (s : MachineState) (i m : Nat) (tl tr : Bool) (a b : Top.Child) : Prop where
  bounds : Bounds i m a b
  here : Here s i
  row : Packed.RowAt s (stateAddr i) m (d3.bucket i)
  left : LeftList s (2*i) tl a
  right : EntsAt s (d3.entry (2*i+1)) (b.1.es.mapIdx (record tr))
  distinct : b.2.2.Nodup
  valid : ∀ j ∈ b.2.2, j < b.1.es.length
  slab : s.getReg .x10 = W (d3.entry (2*i+1))
  scan : s.getReg .x11 = 0xf52000
  side : s.getReg .x17 = 1
  last : s.getReg .x20 = W (0xf52000+2*b.2.2.length)
  base : s.getReg .x21 = W (d3.entry (2*i))
  head : s.getReg .x24 = W (hd1 a.2.2)
  indices : ∀ j < b.2.2.length, (s.getHalfword (W (0xf52000+2*j))).toNat =
    b.2.2.reverse.getD j 0+1
  clear : ∀ j < m, s.getMem (W (d3.bucket i+8*j)) = 0

theorem row_move (hi : i < 412) (row : Packed.RowAt s (stateAddr i) m eb)
    (eq : Eqr s t 0x40000 0x60000) : Packed.RowAt t (stateAddr i) m eb := by
  refine ⟨row.align,row.bound,?_,?_,?_⟩
  · rw [eq _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]; exact row.modulus
  · rw [eq _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]; exact row.buckets
  · rw [eq _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]; exact row.radix

theorem pair_rows (h : Bounds i m a b)
    (mem : MemEqOutside (pairWrites i a.1.es.length b.1.es.length) s t) :
    Eqr s t 0x40000 0x60000 := by
  have := h.first
  have := h.sep
  exact Eqr.of_out mem (by decide) (by simp [pairWrites]; omega)

theorem TwoLists.finish (hc : CodeAt im pc arrangeCode) (hp : s.pc = pc+28)
    (h : TwoLists s i tl tr a b) (g : Bounds i m a b)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i+1)+8))) 0).toNat = d3.entry (2*i+1))
    (row : Packed.RowAt s (stateAddr i) m (d3.bucket i)) :
    ∃ t, Steps im s (8+(4+3*m)) (8+(4+3*m)) t ∧ t.pc = pc+496 ∧
      RegsPreserved pairRegs s t ∧ MemEqOutside [(d3.bucket i,d3.bucket i+8*m)] s t ∧
      Arranged t i m tl tr a b := by
  have hi := g.high
  have hm : MEMORY_BYTES = 2^24 := rfl
  have be := g.stop
  have lo := g.above
  have last := g.last
  have sep := g.sep
  have root := Setup.top_bounds.1
  obtain ⟨u,prep,pu,gu,mu,here,slab,scan,side,base,head⟩ := to_parent hc hp hi id tbl h.row ptr
  obtain ⟨t,run,pt,gt,clear,mt⟩ := clear_parent hc pu g.positive g.align (by omega)
    (row_move hi row (fun _ _ _ => mu _)) here.row
  have mem : MemEqOutside [(d3.bucket i,d3.bucket i+8*m)] s t :=
    fun p out => (mt p out).trans (mu p)
  have same : Eqr s t 0 (d3.bucket 1) := Eqr.of_out mem (by omega) (by simp; omega)
  have regs : RegsPreserved pairRegs s t := gu.trans gt (by decide) (by decide)
  refine ⟨t,prep.trans run,pt,regs,mem,g,⟨(regs _ (by decide)).trans id,
    (gt _ (by decide)).trans here.row,(regs _ (by decide)).trans tbl⟩,
    row_move hi row (fun p _ h => same p (by omega) (by omega)),
    h.left.move (fun p _ h => same p (by omega) (by omega)),
    h.right.data.congr ?_,h.right.distinct,h.right.valid,
    (gt _ (by decide)).trans slab,(gt _ (by decide)).trans scan,(gt _ (by decide)).trans side,
    (gt _ (by decide)).trans ((gu _ (by decide)).trans h.right.last),
    (gt _ (by decide)).trans (base.trans h.ptr),(gt _ (by decide)).trans (head.trans h.head),
    ?_,clear⟩
  · rw [List.length_mapIdx]; exact fun p _ h => same p (by omega) (by omega)
  · intro j hj
    have room := g.room
    rw [MachineState.getHalfword,mem]
    · exact h.right.indices j hj
    simp only [List.mem_singleton,forall_eq,W]
    rw [alignToDword_toNat,bv_ofNat_toNat_of_lt (by omega)]
    omega

def arrangeBill (i m : Nat) := sortBill (2*i)+sortBill (2*i+1)+17+3*m

theorem arrange_run (hc : CodeAt im pc arrangeCode) (sa : CodeAt im (sortSiteS (pc+32)) CODE_sort) (hp : s.pc = pc)
    (il : 1 ≤ i) (hi : i < 412) (md : d3.modulus i = m)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (row : Packed.RowAt s (stateAddr i) m (d3.bucket i))
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2)
    (sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1))
    (lc : d3.capacity (2*i) ≤ 10260) (rc : d3.capacity (2*i+1) ≤ 10260) :
    ∃ t n, Steps im s n n t ∧ n ≤ arrangeBill i m ∧ t.pc = pc+496 ∧
      RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Arranged t i m tl tr a b := by
  have g := bounds (a := a) (b := b) il hi md sep right rc
  obtain ⟨u,n,run,price,pu,gu,mu,lists⟩ :=
    order_both (a := a) (b := b) hc sa hp il hi id tbl left right sep lc rc
  have eq := pair_rows g mu
  obtain ⟨t,fin,pt,gt,mt,ready⟩ :=
    lists.finish hc pu g ((gu _ (by decide)).trans id) ((gu _ (by decide)).trans tbl)
      (by rw [W,eq _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]; exact right.ptr)
      (row_move hi row eq)
  refine ⟨t,_,run.trans fin,by unfold arrangeBill; omega,pt,
    gu.trans gt (fun _ h => h) (fun _ h => h),?_,ready⟩
  intro p out
  exact (mt p (by simpa only [List.mem_singleton,forall_eq] using out _ (List.mem_cons_self ..))).trans
    (mu p (fun r hr => out r (List.mem_cons_of_mem _ hr)))

theorem Waiting.retag {U : List Nat} (h : Waiting s i cap tl es U)
    (e : EntsAt s (d3.entry i) (es.mapIdx (record tr))) : Waiting s i cap tr es U := by
  refine ⟨h.ptr,h.count,⟨e,?_⟩,h.space,h.room,h.list⟩
  intro j hj nt
  apply h.data.2 j (by simpa using hj)
  rw [List.length_mapIdx] at hj
  simp only [Twin,Top.stored_values] at nt ⊢
  simpa [List.getD_eq_getElem?_getD,hj,record] using nt

theorem Arranged.root (h : Arranged s 1 m false false a b)
    (go : t.pc = pc) (regs : RegsPreserved [] s t) (mem : ∀ p, t.getMem p = s.getMem p) :
    Top.RootInputAt pc d3 m 0xf52000 a.1 b.1 a.2.2 b.2.2 t := by
  have g := h.bounds
  have first := g.first
  have sep := g.sep
  have stop := g.stop
  refine ⟨go,g.positive,g.le,g.align,by unfold MEMORY_BYTES; omega,g.left,g.right,
    sep,g.last,g.small,by change stateAddr 1+56 ≤ d3.entry (2*1+1); unfold stateAddr; omega,h.distinct,by decide,g.room,.inr (by omega),
    (regs _ (by decide)).trans h.scan,(regs _ (by decide)).trans h.last,?_,
    row_move (by decide) h.row (fun _ _ _ => mem _),(regs _ (by decide)).trans h.here.row,
    (regs _ (by decide)).trans h.base,(regs _ (by decide)).trans h.head,
    (regs _ (by decide)).trans h.slab,(regs _ (by decide)).trans h.side,
    h.left.data.congr (fun _ _ _ => mem _),h.right.congr (fun _ _ _ => mem _),
    Chain.frameZ (fun _ _ => mem _) _ h.left.valid h.left.chain,?_,
    fun j hj => (mem _).trans (h.clear j hj)⟩
  · intro j hj; rw [MachineState.getHalfword,mem]; exact h.indices j hj
  · intro j hj; unfold fld lw; rw [mem]; exact h.left.upper j hj

structure Queued (s : MachineState) (i m : Nat) (tl tr : Bool) (a b : Top.Child) : Prop where
  bounds : Bounds i m a b
  here : Here s i
  row : Packed.RowAt s (stateAddr i) m (d3.bucket i)
  left : LeftList s (2*i) tl a
  right : EntsAt s (d3.entry (2*i+1)) (b.1.es.mapIdx (record tr))
  valid : ∀ j ∈ b.2.2, j < b.1.es.length
  slab : s.getReg .x10 = W (d3.entry (2*i+1))
  base : s.getReg .x21 = W (d3.entry (2*i))
  head : s.getReg .x24 = W (hd1 a.2.2)
  buckets : BatchBuckets s (d3.bucket i) m (d3.entry (2*i+1)) b.1 b.2.2

theorem Arranged.build (hc : CodeAt im pc batchBuildCode) (hp : s.pc = pc)
    (h : Arranged s i m tl tr a b) (wf : Wf r b.1) :
    ∃ t, Steps im s (37*b.2.2.length+1) (52*b.2.2.length+1) t ∧ t.pc = pc+148 ∧
      RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Queued t i m tl tr a b := by
  let stored := PSt.tip (b.1.es.mapIdx (record tr))
  have len : stored.es.length = b.1.es.length := by simp [stored,PSt.es]
  have val (j : Nat) : (stored.es.getD j default).v = (b.1.es.getD j default).v := by
    change ((b.1.es.mapIdx (record tr)).getD j default).v = _
    by_cases hj : j < b.1.es.length
    · simp [List.getD_eq_getElem?_getD,hj,record]
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hj)]
  have g := h.bounds
  have hm : MEMORY_BYTES = 2^24 := rfl
  have hi := g.high
  have lo := g.first
  have sep := g.sep
  have bound := g.stop
  have endR := g.last
  have above := g.above
  have root := Setup.top_bounds.1
  have be : d3.bucket i+8*m ≤ MEMORY_BYTES := by omega
  have ok (j : Nat) (hj : j ∈ b.2.2.reverse) :
      j < stored.es.length ∧ (InMerkle (stored.at' j) ∨ m=1) := by
    have lt := h.valid j (List.mem_reverse.mp hj)
    refine ⟨len.symm ▸ lt,.inl ?_⟩
    change InMerkle (stored.es.getD j default).v
    rw [val]
    exact node_at wf lt
  obtain ⟨t,run,pt,gt,mem,pay,_,buckets⟩ :=
    batch_build_run hc g.positive g.le g.align be g.right stored (by rw [len]; omega)
      (by rw [len]; exact g.small) (by unfold stateAddr; omega) b.2.2.reverse []
      (by simpa using h.distinct) ok (by simp) s hp 0xf52000 _ (by decide)
      (by rw [List.length_reverse]) g.room (.inr (by omega)) h.scan h.last
      (by simpa only [List.length_reverse] using h.indices) h.row h.here.row h.slab h.side h.right
      (batch_buckets_clear g.align be h.clear)
  rw [List.length_reverse] at run
  rw [len] at mem pay
  rw [List.reverse_reverse,List.append_nil] at buckets
  have same : Eqr s t 0 (d3.entry (2*i+1)) :=
    Eqr.of_out mem (by omega) (by simp; omega)
  refine ⟨t,run,pt,gt.mono (by decide),?_,g,⟨(gt _ (by decide)).trans h.here.id,
    (gt _ (by decide)).trans h.here.row,(gt _ (by decide)).trans h.here.base⟩,
    row_move hi h.row (fun p _ h => same p (by omega) (by omega)),
    h.left.move (fun p _ h => same p (by omega) (by omega)),?_,h.valid,
    (gt _ (by decide)).trans h.slab,(gt _ (by decide)).trans h.base,
    (gt _ (by decide)).trans h.head,?_⟩
  · intro p out
    apply mem
    simp only [arrangeWrites,pairWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out ⊢
    exact ⟨out.2.2.1,out.1⟩
  · intro j hj
    obtain ⟨h0,h1,h2,_⟩ := pay j (by simpa using hj)
    simp only [EntAt,Val,h0,h1,h2]
    exact h.right j hj
  · simpa only [BatchBuckets,inResidue,val] using buckets

def queueCode (w : BitVec 32) :=
  arrangeCode ++ [0x00100313#32,0x00641463#32,w] ++ batchBuildCode

variable {w : BitVec 32}

theorem queue_arrange (hc : CodeAt im pc (queueCode w)) : CodeAt im pc arrangeCode := by
  rw [← BitVec.add_zero pc]
  exact CodeAt.sub hc 0 124 (by change _ ≤ 164; decide)

shrincs_block queueChoice := symRun {} [0x00100313#32,0x00641463#32] 0x1000#64 2

theorem Arranged.branch (hc : CodeAt im pc (queueCode w)) (hp : s.pc = pc+496)
    (h : Arranged s i m tl tr a b) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i = 1 then pc+504 else pc+508) ∧
      RegsPreserved [.x6] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧ Arranged t i m tl tr a b := by
  have link : CodeAt im (pc+496) [0x00100313#32,0x00641463#32] :=
    CodeAt.sub hc 124 2 (by change _ ≤ 164; decide)
  have run := symRun_reloc queueChoice rfl link s hp trivial
  let t := queueChoice.res.st.toState s (queueChoice.res.pc.eval s + ((pc+496)-4096#64))
  have g : RegsPreserved [.x6] s t := SymState.regsPreserved rfl s _
  refine ⟨t,run,?_,g,fun _ => rfl,h.bounds,⟨h.here.id,h.here.row,h.here.base⟩,
    row_move h.bounds.high h.row (fun _ _ _ => rfl),h.left.move (fun _ _ _ => rfl),
    h.right.congr (fun _ _ _ => rfl),h.distinct,h.valid,h.slab,h.scan,h.side,h.last,h.base,
    h.head,fun j hj => h.indices j hj,fun j hj => h.clear j hj⟩
  change (if s.getReg .x8 != 1#64 then 4108#64 else 4104#64) + (pc+496-4096#64) = _
  have hi := h.bounds.high
  have eq : s.getReg .x8 = 1#64 ↔ i = 1 := by
    rw [h.here.id,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]
    rfl
  by_cases one : i = 1
  · rw [if_pos one,if_neg (by simp [eq,one])]
    exact bv_reloc_off pc 496 4104 504 rfl
  · rw [if_neg one,if_pos (by simp [eq,one])]
    exact bv_reloc_off pc 496 4108 508 rfl

def MatchJump (pc target : Word) (w : BitVec 32) :=
  ∃ off, decodeInstruction w = some (.base (.JAL .x0 off)) ∧ pc+504+signExtend21 off = target

theorem Arranged.match_jump {target : Word} (hc : CodeAt im pc (queueCode w))
    (jump : MatchJump pc target w) (hp : s.pc = pc+496)
    (h : Arranged s 1 m false false a b) :
    ∃ t, Steps im s 3 3 t ∧ RegsPreserved [.x6] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      Top.RootInputAt target d3 m 0xf52000 a.1 b.1 a.2.2 b.2.2 t := by
  obtain ⟨u,run,pu,gu,mu,hu⟩ := h.branch hc hp
  rw [if_pos rfl] at pu
  obtain ⟨off,dec,addr⟩ := jump
  have fetch := (CodeAt.fetch_at hc 126 w rfl u pu).trans dec
  have go : ordinaryStep u (.base (.JAL .x0 off)) = some (u.setPC target) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,pu]
    exact congrArg u.setPC addr
  have last : Steps im u 1 1 (u.setPC target) := Steps.step fetch go (Steps.refl _)
  exact ⟨_,run.trans last,fun r h => gu r h,mu,
    hu.root rfl (fun _ _ => rfl) (fun _ => rfl)⟩

theorem Arranged.interior (hc : CodeAt im pc (queueCode w)) (hp : s.pc = pc+496)
    (il : 2 ≤ i) (h : Arranged s i m tl tr a b) (wf : Wf r b.1) :
    ∃ t, Steps im s (2+(37*b.2.2.length+1)) (2+(52*b.2.2.length+1)) t ∧
      t.pc = pc+656 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Queued t i m tl tr a b := by
  obtain ⟨u,run,pu,gu,mu,hu⟩ := h.branch hc hp
  rw [if_neg (by omega)] at pu
  have link : CodeAt im (pc+508) batchBuildCode :=
    CodeAt.sub hc 127 37 (by change _ ≤ 164; decide)
  obtain ⟨t,build,pt,gt,mt,done⟩ := hu.build link pu wf
  rw [BitVec.add_assoc] at pt
  exact ⟨_,run.trans build,pt,gu.trans gt (by decide) (fun _ h => h),
    fun p out => (mt p out).trans (mu p),done⟩

def childQueueCode (leave root : BitVec 32) :=
  childCode ++ [0x19c00313#32,0x00646463#32,leave] ++ queueCode root

variable {leave : BitVec 32}

theorem child_queue_link (hc : CodeAt im pc (childQueueCode leave w)) :
    CodeAt im pc childCode ∧ CodeAt im (pc+800) (queueCode w) := by
  constructor
  · rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 197 (by change _ ≤ 364; decide)
  · exact CodeAt.sub hc 200 164 (by change _ ≤ 364; decide)

shrincs_block tipReturn := symRun {} [0x19c00313#32,0x00646463#32] 0x1000#64 2

theorem child_route (hc : CodeAt im pc (childQueueCode leave w)) (hp : s.pc = pc+788)
    (id : s.getReg .x8 = W i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i < 412 then pc+800 else pc+796) ∧
      RegsPreserved [.x6] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc tipReturn rfl (CodeAt.sub hc 197 2 (by change _ ≤ 364; decide)) s hp trivial,
    ?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if (s.getReg .x8).ult 412#64 then 4108#64 else 4104#64) + (pc+788-4096#64) = _
  have lt : (s.getReg .x8).ult 412#64 = true ↔ i < 412 := by
    simp [id,W,BitVec.ult]; omega
  by_cases h : i < 412
  · rw [if_pos (lt.mpr h),if_pos h]; exact bv_reloc_off pc 788 4108 800 rfl
  · rw [if_neg (mt lt.mp h),if_neg h]; exact bv_reloc_off pc 788 4104 796 rfl

theorem join_route (hc : CodeAt im pc (childQueueCode leave w)) (hp : s.pc = pc+704)
    (id : s.getReg .x8 = W i) (hi : i < 412) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pc+800 ∧
      RegsPreserved [.x6] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨u,first,pu,gu,mu⟩ := child_dispatch (child_queue_link hc).1 hp id (by omega)
  rw [if_pos hi] at pu
  obtain ⟨t,last,pt,gt,mt⟩ := child_route hc pu ((gu _ (by decide)).trans id) (by omega)
  rw [if_pos hi] at pt
  exact ⟨t,first.trans last,pt,gu.trans gt (by decide) (by decide),fun p => (mt p).trans (mu p)⟩

theorem queue_run (hc : CodeAt im pc (queueCode w)) (sa : CodeAt im (sortSiteS (pc+32)) CODE_sort) (hp : s.pc = pc)
    (il : 2 ≤ i) (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2)
    (sep : d3.entry (2*i)+24*a.1.es.length ≤ d3.entry (2*i+1))
    (lc : Room l) (rc : Room r) (wf : Wf r b.1) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ arrangeBill i m+53*b.2.2.length+3 ∧
      t.pc = pc+656 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      Queued t i m tl tr a b := by
  obtain ⟨lo,hi,_,md,row,_,_,lr,rr⟩ := rows
  obtain ⟨u,n,run,price,pu,gu,mu,arr⟩ :=
    arrange_run (a := a) (b := b) (queue_arrange hc) sa hp lo hi md id tbl row left right sep
      (lr.cap.trans_le lc.cap) (rr.cap.trans_le rc.cap)
  obtain ⟨t,build,pt,gt,mt,res⟩ := arr.interior hc pu il wf
  exact ⟨t,_,_,run.trans build,by omega,by omega,pt,
    gu.trans gt (fun _ h => h) (fun _ h => h),mu.trans mt,res⟩

theorem Bounds.preserved (g : Bounds i m a b)
    (mem : MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t) :
    Eqr s t 0 (d3.entry (2*i)) := by
  have := g.sep
  have := g.last
  have := g.above
  have := Setup.top_bounds.1
  apply Eqr.of_out mem (by unfold MEMORY_BYTES; omega)
  simp only [arrangeWrites,pairWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true]
  omega

theorem Slab.below {F : List PEnt} (h : Slab s i eb cap false F) (lo : 0x700000 ≤ j)
    (room : eb+24*cap ≤ j) (same : Eqr s t 0 j) : Slab t i eb cap false F := by
  have := h.len
  have := h.high
  refine ⟨h.high,h.align,h.lo,h.room,h.small,h.len,?_,?_,?_,h.data.move ?_⟩
  · unfold countAt
    rw [same _ (by omega) (by unfold stateAddr; omega)]; exact h.count
  · rw [W,same _ (by omega) (by unfold stateAddr; omega)]; exact h.limit
  · rw [W,same _ (by omega) (by unfold stateAddr; omega)]; exact h.ptr
  · rw [List.length_mapIdx]; exact fun p _ h => same p (by omega) (by omega)

structure ForMarks (s : MachineState) (i m cap start : Nat) (F : List PEnt)
    (a b : Top.Child) : Prop where
  queued : ∃ tl tr, Queued s i m tl tr a b
  slab : Slab s i (d3.entry i) cap false F
  fresh : clearFrom s (d3.entry i) start F.length
  room : d3.entry i+48*cap ≤ d3.entry (2*i)
  tree : s.getMem 0x1008 = 0

theorem parent_space (il : 2 ≤ i) (hi : i < 412) (size : d3.capacity i = cap) :
    d3.entry i+48*cap ≤ d3.entry (2*i) := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have before : d3.entry (i+1)+24*d3.capacity (i+1) ≤ d3.entry (2*i) :=
    WalkPlan.slab_before (d := d3.top) v (by omega) (by omega) (by change 2*i < 824; omega)
  rw [slab_next il (by omega),if_pos hi,size] at before
  omega

variable {F : List PEnt}

theorem Filled.queue_tagged (hc : CodeAt im pc (childQueueCode leave w)) (sa : CodeAt im (sortSiteS (pc+800+32)) CODE_sort) (hp : s.pc = pc+704)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (lc : Room l) (rc : Room r) (wf : Wf r b.1)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ arrangeBill i m+53*b.2.2.length+7 ∧
      t.pc = pc+1456 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      ForMarks t i m cap es.length F a b ∧ Queued t i m tl tr a b := by
  have hi : i < 412 := rows.2.1
  obtain ⟨step,post⟩ := h.post
  obtain ⟨u,go,pu,gu,mu⟩ := join_route hc hp post.ctx.id hi
  have frame : RowFrame d3.top s u := ⟨fun _ _ _ _ _ => mu _,fun _ _ _ => mu _⟩
  have ru := frame.rows ((post.keep.inputs il hi).rows rows)
  obtain ⟨t,n,c,run,price,le,pt,gt,mt,done⟩ :=
    queue_run (a := a) (b := b) (child_queue_link hc).2 sa pu il ((gu _ (by decide)).trans post.ctx.id)
      ((gu _ (by decide)).trans post.ctx.base) ru (left.same mu) (right.same mu)
      (child_separation il hi fit) lc rc wf
  rw [BitVec.add_assoc] at pt
  have mem : MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t :=
    fun p out => (mt p out).trans (mu p)
  have same := done.bounds.preserved mem
  have room := parent_space il hi rows.2.2.1
  have low := done.bounds.first
  have len := post.slab.len
  refine ⟨t,_,_,go.trans run,by omega,by omega,pt,gu.trans gt (by decide) (fun _ h => h),
    mem,⟨⟨tl,tr,done⟩,post.slab.below low (by omega) same,
    h.fresh.move (fun p _ h => same p (by omega) (by omega)),room,?_⟩,done⟩
  exact (same 0x1008 (by decide) (by omega)).trans post.ctx.tree

theorem Filled.queue (hc : CodeAt im pc (childQueueCode leave w)) (sa : CodeAt im (sortSiteS (pc+800+32)) CODE_sort) (hp : s.pc = pc+704)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (lc : Room l) (rc : Room r) (wf : Wf r b.1) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ arrangeBill i m+53*b.2.2.length+7 ∧
      t.pc = pc+1456 ∧ RegsPreserved pairRegs s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length) s t ∧
      ForMarks t i m cap es.length F a b := by
  obtain ⟨_,left⟩ := h.left
  obtain ⟨_,right⟩ := h.right
  obtain ⟨t,n,c,run,le,price,pt,gt,mem,done,_⟩ :=
    h.queue_tagged hc sa hp il rows fit lc rc wf left right
  exact ⟨t,n,c,run,le,price,pt,gt,mem,done⟩

theorem root_data (h : Batch s l i L) (hi : i < 4) :
    EntsAt s (d3.entry i) (L.es.mapIdx (record false)) := by
  cases l <;> cases L
  · have := h.2.2.1; omega
  · exact h.elim
  · exact h.elim
  · exact h.2.2.2.1.data

theorem root_batch (data : Batch s l i L) (il : 2 ≤ i)
    (rows : Eqr s t 0x40000 0x60000) (rest : Eqr s t (d3.entry 4) (d3.bucket 1))
    (top : i < 4 → EntsAt t (d3.entry i) (L.es.mapIdx (record false))) :
    Batch t l i L := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have move {j : Nat} {xs : List PEnt} {tag : Bool} (hi : j < 824)
      (room : d3.entry j+24*xs.length ≤ d3.bucket 1)
      (read : ListAt d3.top false s j (xs.mapIdx (record tag)))
      (head : j < 4 → EntsAt t (d3.entry j) (xs.mapIdx (record tag))) :
      ListAt d3.top false t j (xs.mapIdx (record tag)) := by
    refine ⟨?_,read.high,?_,by simp⟩
    · rw [W,rows _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]; exact read.ptr
    by_cases small : j < 4
    · exact head small
    have ge : d3.entry 4 ≤ d3.entry j := by
      rcases eq_or_lt_of_le (Nat.le_of_not_gt small) with rfl | lt
      · exact le_rfl
      exact (Nat.le_add_right ..).trans (WalkPlan.slab_before (d := d3.top) v (by decide) lt hi)
    refine read.data.congr ?_
    rw [List.length_mapIdx]; exact fun p lo hi => rest p (ge.trans lo) (lt_of_lt_of_le hi room)
  induction l generalizing i L with
  | tip =>
    cases L with
    | join => exact data.elim
    | tip es =>
      obtain ⟨hi,cap,lo,end',read⟩ := data
      exact ⟨hi,cap,lo,end',move hi end' read (by omega)⟩
  | join m n l r hl hr =>
    cases L with
    | tip => exact data.elim
    | join es x y _ _ =>
      obtain ⟨hi,cap,end',read,left,right⟩ := data
      change i < 412 at hi
      exact ⟨hi,cap,end',move (by omega) end' read top,
        hl left (by omega) (by omega),hr right (by omega) (by omega)⟩

theorem root_frame (h : Bounds 1 m a b) (next : d3.entry 3+24*b.1.es.length ≤ d3.entry 4)
    (mem : MemEqOutside (arrangeWrites 1 m a.1.es.length b.1.es.length) s t) :
    MemEqOutside writes s t ∧ Eqr s t 0x40000 0x60000 ∧ Eqr s t (d3.entry 4) (d3.bucket 1) := by
  have first : 0x700000 ≤ d3.entry 2 := h.first
  have sep : d3.entry 2+24*a.1.es.length ≤ d3.entry 3 := h.sep
  have stop := h.stop
  have last : d3.entry 3+24*b.1.es.length ≤ d3.bucket 1 := h.last
  have root := Setup.top_bounds.1
  refine ⟨?_,Eqr.of_out mem (by decide) ?_,Eqr.of_out mem (by unfold MEMORY_BYTES; omega) ?_⟩
  · intro p out
    apply mem
    simp [writes,arrangeWrites,pairWrites] at out ⊢
    omega
  all_goals simp [arrangeWrites,pairWrites]; omega

variable {base sp : Word} {A B : PSt}

theorem root_from_children (hc : CodeAt im pc (queueCode w)) (sa : CodeAt im (sortSiteS (pc+32)) CODE_sort) (hp : s.pc = pc)
    (jump : MatchJump pc (base+504) w) (shape : htShape 3 = .join m n l r)
    (id : s.getReg .x8 = 1) (tbl : s.getReg .x18 = 0x40000)
    (desc : d3.top.Descriptors s ys) (data : PairData sp orig s l r a.1 b.1)
    (ca : Completed s 2 A a) (cb : Completed s 3 B b) :
    ∃ t k, Steps im s k k t ∧ k ≤ arrangeBill 1 m+3 ∧
      PairData sp orig t l r a.1 b.1 ∧
      Top.RootInputAt (base+504) d3 m 0xf52000 a.1 b.1 a.2.2 b.2.2 t := by
  obtain ⟨tl,wl⟩ := ca.waiting
  obtain ⟨tr,wr⟩ := cb.waiting
  have left := wl.retag (root_data data.left (by decide))
  have right := wr.retag (root_data data.right (by decide))
  have rows : Rows d3.top s ys (.join m n l r) 1 9 0 := shape ▸ desc.1
  obtain ⟨lo,hi,_,md,row,_,_,lr,rr⟩ := rows
  obtain ⟨lc,rc,_⟩ := rooms shape
  have sep : d3.entry 2+24*a.1.es.length ≤ d3.entry 3 := by
    have fit : a.1.es.length ≤ 2*d3.capacity 2 := ca.fit
    have eq : d3.entry 3 = d3.entry 2+48*d3.capacity 2 :=
      slab_next (i := 2) (by decide) (by decide)
    omega
  obtain ⟨u,n,run,price,pu,gu,mu,arr⟩ :=
    arrange_run (a := a) (b := b) (queue_arrange hc) sa hp lo hi md id tbl row left right sep
      (lr.cap.trans_le lc.cap) (rr.cap.trans_le rc.cap)
  obtain ⟨t,go,gt,mt,ready⟩ := arr.match_jump hc jump pu
  obtain ⟨mem,rows,below⟩ := root_frame arr.bounds data.next
    (t := t) (fun p out => (mt p).trans (mu p out))
  exact ⟨_,_,run.trans go,by omega,⟨(gt _ (by decide)).trans ((gu _ (by decide)).trans data.stack),
    data.mem.trans mem,root_batch data.left (by decide) rows below (fun _ => ready.leftData),
    root_batch data.right (by decide) rows below (fun _ => ready.rightData),data.next⟩,ready⟩

section Heads

def headsCode := bs 188 12

def headPad : Nat := 0xf00000

def links : Nat := 0xf29000

def headRegs := [Reg.x5,.x6,.x7,.x28,.x29,.x30]

theorem heads_gate (hc : CodeAt im pc headsCode) (hp : s.pc = pc) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if s.getReg .x5 = 0#64 then pc+48 else pc+4) ∧
      RegsPreserved [] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have link : CodeAt im pc (bs 188 1) := by
    rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 1 (by decide)
  refine ⟨_,symRun_reloc ms2H rfl link s hp trivial,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  dsimp only [ms2H.res,E.eval]
  simp only [CmpOp.eval,beq_iff_eq]
  by_cases z : s.getReg .x5 = 0#64
  · rw [if_pos z,if_pos z]; exact bv_reloc_pc0 pc 48
  · rw [if_neg z,if_neg z]; exact bv_reloc_pc0 pc 4

theorem heads_step (hc : CodeAt im pc headsCode) (hp : s.pc = pc+4)
    {value addr : Word} (hw : s.getMem (s.getReg .x6 + 18446744073709551608#64) = value)
    (he : s.getReg .x31 + hlA value = addr)
    (h1 : Ok (s.getReg .x6 + 18446744073709551608#64)) (h2 : Ok addr)
    (h3 : Ok (s.getReg .x30 + 18446744073709551608#64)) :
    ∃ t, Steps im s 11 11 t ∧ t.pc = pc ∧ RegsPreserved headRegs s t ∧
      t.getReg .x5 = s.getReg .x5 + 18446744073709551615#64 ∧
      t.getReg .x6 = s.getReg .x6 + 18446744073709551592#64 ∧
      t.getReg .x30 = s.getReg .x30 + 18446744073709551608#64 ∧
      ∀ p, t.getMem p = if p = addr then s.getReg .x5 else
        if p = s.getReg .x30 + 18446744073709551608#64 then s.getMem addr else s.getMem p := by
  subst hw; subst he
  have link : CodeAt im (pc+4) (bs 189 11) := CodeAt.sub hc 1 11 (by decide)
  refine ⟨_,symRun_reloc ms2H1 rfl link s hp (by sr_ev ms2H1.res; exact ⟨h3,h2,h1⟩),
    ?_,SymState.regsPreserved rfl s _,rfl,rfl,rfl,fun _ => by sr_ev ms2H1.res⟩
  rw [SymState.toState_pc]
  dsimp only [ms2H1.res,E.eval]
  simpa only [BitVec.add_zero] using bv_reloc_off pc 4 4092#64 0#64 rfl

def Heads (s : MachineState) (F : List PEnt) (nx m : Nat) :=
  ∀ x < nx, BatchMarkLinks s links (s.getMem (W (headPad+8*(x+1)))).toNat (wl F x m)

theorem links_keep {U : List Nat} (h : BatchMarkLinks s links n U)
    (eq : ∀ j ∈ U, t.getMem (W (links+8*j)) = s.getMem (W (links+8*j))) :
    BatchMarkLinks t links n U := by
  induction U generalizing n with
  | nil => exact h
  | cons j U ih =>
    refine ⟨h.1,?_⟩
    rw [eq j List.mem_cons_self]
    exact ih h.2 (fun k hk => eq k (List.mem_cons_of_mem _ hk))

def headWrites (nx m : Nat) := [(headPad+8,headPad+8*(nx+1)),(links,links+8*m)]

theorem head_read (a : Marked s eb (F.mapIdx (record false))) (hj : j < F.length) :
    hlA (s.getMem (W (eb+24*j+16))) = W (8*((F.getD j default).li+1)) := by
  have hw := a.1.lws j (by simpa using hj)
  have he : (F.mapIdx (record false)).getD j default = record false j (F.getD j default) := by
    simp [List.getD_eq_getElem?_getD,hj]
  rw [he] at hw
  obtain ⟨lo,lt,_⟩ := hw
  simp only [record,Bool.false_eq_true,if_false,lw] at lo lt
  rw [hlA_eq]
  unfold W
  congr 1
  omega

variable {nx : Nat}

theorem heads_update (h : Heads s F nx (j+1)) (jlt : j < F.length)
    (bound : F.length ≤ 10260) (limit : nx ≤ 20520)
    (hx : (F.getD j default).li < nx)
    (write : ∀ p, t.getMem p =
      if p = W (headPad+8*((F.getD j default).li+1)) then W (j+1) else
      if p = W (links+8*j) then s.getMem (W (headPad+8*((F.getD j default).li+1)))
      else s.getMem p) :
    Heads t F nx j ∧ MemEqOutside (headWrites nx F.length) s t := by
  have ha : headPad = 0xf00000 := rfl
  have la : links = 0xf29000 := rfl
  have hm : MEMORY_BYTES = 2^24 := rfl
  constructor
  · intro x hl
    have old := h x hl
    have tail : BatchMarkLinks t links (s.getMem (W (headPad+8*(x+1)))).toNat (wl F x (j+1)) := by
      apply links_keep old
      intro k hk
      obtain ⟨le,lt⟩ := mem_wl hk
      unfold W at write ⊢
      rw [write,if_neg (ne' (by omega) (by omega) (by omega)),if_neg (ne' (by omega) (by omega) (by omega))]
    rw [wl_step jlt]
    split_ifs with eq
    · subst x
      rw [write,if_pos rfl]
      refine ⟨tn (by omega),?_⟩
      unfold W at write
      rw [write,if_neg (ne' (by omega) (by omega) (by omega)),if_pos rfl]
      exact tail
    · unfold W at write ⊢
      rw [write,if_neg (ne' (by omega) (by omega) (by omega)),if_neg (ne' (by omega) (by omega) (by omega))]
      exact tail
  · intro p out
    simp only [headWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out
    rw [write,if_neg,if_neg]
    all_goals
      rintro rfl
      unfold W at out
      rw [tn (by omega)] at out
      omega

theorem heads_loop (hc : CodeAt im pc headsCode)
    (ea : eb%8 = 0) (endF : eb+24*F.length ≤ headPad)
    (bound : F.length ≤ 10260) (limit : nx ≤ 20520)
    (valid : ∀ k < F.length, (F.getD k default).li < nx)
    (j : Nat) (hj : j ≤ F.length) (hp : s.pc = pc)
    (r5 : s.getReg .x5 = W j) (r6 : s.getReg .x6 = W (eb+24*j))
    (r30 : s.getReg .x30 = W (links+8*j)) (r31 : s.getReg .x31 = W headPad)
    (data : Marked s eb (F.mapIdx (record false))) (h : Heads s F nx j) :
    ∃ t, Steps im s (12*j+1) (12*j+1) t ∧ t.pc = pc+48 ∧ RegsPreserved headRegs s t ∧
      MemEqOutside (headWrites nx F.length) s t ∧ Heads t F nx 0 := by
  have ha : headPad = 0xf00000 := rfl
  have la : links = 0xf29000 := rfl
  have hm : MEMORY_BYTES = 2^24 := rfl
  induction j generalizing s with
  | zero =>
    obtain ⟨t,run,pt,gt,mt⟩ := heads_gate hc hp
    rw [if_pos r5] at pt
    refine ⟨t,run,pt,gt.mono (by decide),fun p _ => mt p,?_⟩
    intro x hx
    rw [mt]
    exact links_keep (h x hx) (fun _ _ => mt _)
  | succ j ih =>
    obtain ⟨u,gate,pu,gu,mu⟩ := heads_gate hc hp
    have ne : s.getReg .x5 ≠ 0#64 := by
      rw [r5]; exact ne' (y := 0) (by omega) (by omega) (by omega)
    rw [if_neg ne] at pu
    have hx := valid j hj
    have a6 : u.getReg .x6 + 18446744073709551608#64 = BitVec.ofNat 64 (eb+24*j+16) := by
      rw [gu _ (by decide),r6,show eb+24*(j+1) = eb+24*j+16+8 by omega]
      exact sub8 _ (by decide)
    have a30 : u.getReg .x30 + 18446744073709551608#64 = BitVec.ofNat 64 (links+8*j) := by
      rw [gu _ (by decide),r30,show links+8*(j+1) = links+8*j+8 by omega]
      exact sub8 _ (by decide)
    obtain ⟨v,run,pv,gv,v5,v6,v30,mv⟩ := heads_step hc pu
      (value := s.getMem (W (eb+24*j+16))) (addr := W (headPad+8*((F.getD j default).li+1)))
      (by rw [a6,mu])
      (by rw [gu _ (by decide),r31,head_read data hj]; exact bv_ofNat_add _ _)
      (by rw [a6]; exact ok (by omega) (by omega))
      (ok (by omega) (by omega)) (by rw [a30]; exact ok (by omega) (by omega))
    rw [a30,gu _ (by decide),r5] at mv
    obtain ⟨heads,mem⟩ := heads_update (t := v) h hj bound limit hx
      (fun p => by rw [mv,mu,mu])
    have copy : Eqr s v eb (eb+24*F.length) :=
      Eqr.of_out mem (by omega) (by simp [headWrites]; omega)
    obtain ⟨t,rest,pt,gt,mt,done⟩ := ih (by omega) pv
      (by rw [v5,gu _ (by decide),r5]; exact sub8 _ (by decide))
      (by rw [v6,gu _ (by decide),r6,show eb+24*(j+1) = eb+24*j+24 by omega]; exact sub8 _ (by decide))
      (by rw [v30,a30]) (by rw [gv _ (by decide),gu _ (by decide),r31])
      (data.move (by rwa [List.length_mapIdx])) heads
    have regs : RegsPreserved headRegs s v := gu.trans gv (by decide) (fun _ h => h)
    rw [show 12*(j+1)+1 = 1+11+(12*j+1) by omega]
    exact ⟨t,(gate.trans run).trans rest,pt,regs.trans gt (fun _ h => h) (fun _ h => h),
      mem.trans mt,done⟩

def markPad : Nat := 0xf3e000

def tablesCode : List (BitVec 32) := [
  0x00741993#32,0x012989b3#32,0x0189e383#32,0x00f00337#32,
  0x00339393#32,0x006383b3#32,0x00838393#32] ++ clearCode ++ [
  0x0589e383#32,0x00f3e337#32,0x00339393#32,0x006383b3#32,0x00838393#32] ++ clearCode ++ [
  0x0184e283#32,0x0084e303#32,0x00329393#32,0x00f29f37#32,0x007f0f33#32,
  0x00730333#32,0x00139393#32,0x00730333#32,0x00f00fb7#32] ++ headsCode

shrincs_block tableCursor := symRun {} (tablesCode.take 2) 0x1000#64 2
shrincs_block headSpan := symRun {} ((tablesCode.drop 2).take 5) 0x1000#64 5
shrincs_block markSpan := symRun {} ((tablesCode.drop 10).take 5) 0x1000#64 5
shrincs_block linkSpan := symRun {} ((tablesCode.drop 18).take 9) 0x1000#64 9

theorem table_cursor (hc : CodeAt im pc tablesCode) (hp : s.pc = pc)
    (h : Here s i) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ RegsPreserved [.x19] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x19 = W (stateAddr (2*i)) := by
  have link : CodeAt im pc (tablesCode.take 2) := by simpa using CodeAt.sub hc 0 2 (by decide)
  refine ⟨_,symRun_reloc tableCursor rfl link s hp trivial,bv_reloc_pc0 pc 8,
    SymState.regsPreserved rfl s _,fun _ => rfl,?_⟩
  change (s.getReg .x8 <<< 7) + s.getReg .x18 = _
  rw [h.id,h.base,BitVec.add_comm]
  unfold W stateAddr
  rw [← bv_ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]; omega

theorem table_stop (v : Word) (pad : Nat) (hv : v = W n) :
    (v <<< 3)+W (pad+8) = W (pad+8*(n+1)) := by
  rw [hv]
  apply BitVec.eq_of_toNat_eq
  simp only [W,BitVec.toNat_shiftLeft,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  omega

theorem head_span (hc : CodeAt im pc tablesCode) (hp : s.pc = pc+8)
    (hi : i < 412) (row : s.getReg .x19 = W (stateAddr (2*i)))
    (cnt : countAt s (stateAddr (2*i)) = n) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+28 ∧ RegsPreserved [.x6,.x7] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x6 = W headPad ∧
      t.getReg .x7 = W (headPad+8*(n+1)) := by
  have run := symRun_reloc headSpan rfl (CodeAt.sub hc 2 5 (by decide)) s hp (by
    simp only [Result.obligs,headSpan.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_off pc 8 4116 28 rfl,SymState.regsPreserved rfl s _,fun _ => rfl,rfl,?_⟩
  simp only [SymState.toState_getReg,headSpan.res,RegFile.get,E.eval,evA,evL _ 3 (by decide)]
  refine table_stop ((extractWord32 (s.getMem (s.getReg .x19+24#64)) 0).zeroExtend 64) headPad (n := n) ?_
  rw [row,W,bv_ofNat_add (stateAddr (2*i)) 24,← cnt,countAt]
  apply BitVec.eq_of_toNat_eq
  simp

theorem mark_span (hc : CodeAt im pc tablesCode) (hp : s.pc = pc+40)
    (hi : i < 412) (row : s.getReg .x19 = W (stateAddr (2*i)))
    (cnt : countAt s (stateAddr (2*i+1)) = n) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+60 ∧ RegsPreserved [.x6,.x7] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x6 = W markPad ∧
      t.getReg .x7 = W (markPad+8*(n+1)) := by
  have run := symRun_reloc markSpan rfl (CodeAt.sub hc 10 5 (by decide)) s hp (by
    simp only [Result.obligs,markSpan.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_off pc 40 4116 60 rfl,SymState.regsPreserved rfl s _,fun _ => rfl,rfl,?_⟩
  simp only [SymState.toState_getReg,markSpan.res,RegFile.get,E.eval,evA,evL _ 3 (by decide)]
  refine table_stop ((extractWord32 (s.getMem (s.getReg .x19+88#64)) 0).zeroExtend 64) markPad (n := n) ?_
  rw [row,W,bv_ofNat_add (stateAddr (2*i)) 88,← cnt,countAt,
    show stateAddr (2*i)+88 = stateAddr (2*i+1)+24 by unfold stateAddr; omega]
  apply BitVec.eq_of_toNat_eq
  simp

def tableRegs := [Reg.x19,.x31] ++ headRegs

theorem link_span (hc : CodeAt im pc tablesCode) (hp : s.pc = pc+72)
    (hi : i < 412) (row : s.getReg .x9 = W (stateAddr i))
    (cnt : countAt s (stateAddr i) = n)
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = pc+108 ∧ RegsPreserved tableRegs s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x5 = W n ∧
      t.getReg .x6 = W (eb+24*n) ∧ t.getReg .x30 = W (links+8*n) ∧
      t.getReg .x31 = W headPad := by
  have run := symRun_reloc linkSpan rfl (CodeAt.sub hc 18 9 (by decide)) s hp (by
    simp only [Result.obligs,linkSpan.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  have size : (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x9+24#64)) = W n := by
    rw [row,W,bv_ofNat_add (stateAddr i) 24,← cnt,countAt]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord]
  have addr : (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x9+8#64)) = W eb := by
    rw [row,W,bv_ofNat_add (stateAddr i) 8,← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [W,UnOp.eval,LoadKind.fromWord]
  have sh (a : Nat) : W a <<< 3 = W (8*a) := by
    apply BitVec.eq_of_toNat_eq; simp [W,Nat.shiftLeft_eq]; omega
  have twice (a : Nat) : W a <<< 1 = W (2*a) := by
    apply BitVec.eq_of_toNat_eq; simp [W,Nat.shiftLeft_eq]; omega
  refine ⟨_,run,bv_reloc_off pc 72 4132 108 rfl,SymState.regsPreserved rfl s _,
    fun _ => rfl,size,?_,?_,rfl⟩
  all_goals
    simp only [SymState.toState_getReg,linkSpan.res,RegFile.get,E.eval,evA,evL _ 3 (by decide),
      evL _ 1 (by decide),size,addr]
  · rw [sh,twice,W,bv_ofNat_add,bv_ofNat_add]
    congr 1; omega
  · rw [sh,BitVec.add_comm]
    exact bv_ofNat_add links (8*n)

def tableWrites (nx ny : Nat) :=
  [(headPad,headPad+8*(nx+1)),(markPad,markPad+8*(ny+1))]

theorem clear_tables (hc : CodeAt im pc tablesCode) (hp : s.pc = pc)
    (hi : i < 412) (h : Here s i) (cl : countAt s (stateAddr (2*i)) = nl)
    (cr : countAt s (stateAddr (2*i+1)) = nr) (ll : nl ≤ 20520) (lr : nr ≤ 20520) :
    ∃ t, Steps im s (18+3*(nl+nr)) (18+3*(nl+nr)) t ∧ t.pc = pc+72 ∧
      RegsPreserved tableRegs s t ∧ MemEqOutside (tableWrites nl nr) s t ∧
      Wds t headPad (nl+1) (fun _ => 0) ∧ Wds t markPad (nr+1) (fun _ => 0) := by
  have ha : headPad = 0xf00000 := rfl
  have ma : markPad = 0xf3e000 := rfl
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨u,prep,pu,gu,mu,ptr⟩ := table_cursor hc hp h
  obtain ⟨v,left,pv,gv,mv,va,vb⟩ := head_span hc pu hi ptr
    (n := nl) (by unfold countAt; rw [mu]; exact cl)
  have ch : CodeAt im (pc+28) clearCode := CodeAt.sub hc 7 3 (by decide)
  obtain ⟨w,lh,pw,_,gw,zero,mw⟩ := clear_run ch (nl+1) (by omega) headPad _ (by decide)
    (by omega) rfl v pv va vb
  rw [BitVec.add_assoc] at pw
  have size : countAt w (stateAddr (2*i+1)) = nr := by
    unfold countAt
    rw [mw,mv,mu]; exact cr
    simp only [List.mem_singleton,forall_eq]
    rw [tn (by unfold stateAddr; omega)]
    unfold stateAddr; omega
  obtain ⟨z,right,pz,gz,mz,za,zb⟩ := mark_span hc pw hi
    ((gw _ (by decide)).trans ((gv _ (by decide)).trans ptr)) size
  have cm : CodeAt im (pc+60) clearCode := CodeAt.sub hc 15 3 (by decide)
  obtain ⟨t,rh,pt,_,gt,marks,mt⟩ := clear_run cm (nr+1) (by omega) markPad _ (by decide)
    (by omega) rfl z pz za zb
  rw [BitVec.add_assoc] at pt
  have g : RegsPreserved tableRegs s w :=
    (gu.trans gv (by decide) (by decide) : RegsPreserved tableRegs s v).trans gw
      (fun _ h => h) (by decide)
  have g' : RegsPreserved tableRegs w t := gz.trans gt (by decide) (by decide)
  rw [show 18+3*(nl+nr) = 2+5+3*(nl+1)+5+3*(nr+1) by omega]
  refine ⟨t,(((prep.trans left).trans lh).trans right).trans rh,pt,
    g.trans g' (fun _ h => h) (fun _ h => h),?_,?_,marks⟩
  · intro p out
    rw [mt,mz,mw,mv,mu]
    all_goals simp only [tableWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out ⊢
    all_goals tauto
  · intro j hj
    rw [mt,mz]; exact zero j hj
    simp only [List.mem_singleton,forall_eq]
    rw [tn (by omega)]; omega

theorem Heads.read (h : Heads s F nl 0) (hx : x < nl) :
    s.getMem (W (headPad+8+8*x)) = W (hd1 (withL F x)) ∧
    BatchMarkLinks s links (hd1 (withL F x)) (withL F x) := by
  have a := h x hx
  rw [wl_zero,show headPad+8*(x+1) = headPad+8+8*x by omega] at a
  have eq : (s.getMem (W (headPad+8+8*x))).toNat = hd1 (withL F x) := by
    cases e : withL F x <;> rw [e] at a
    · exact a
    · exact a.1
  rw [eq] at a
  exact ⟨by rw [← eq]; simp [W],a⟩

theorem tables_run (hc : CodeAt im pc tablesCode) (hp : s.pc = pc)
    (hi : i < 412) (h : Here s i) (cl : countAt s (stateAddr (2*i)) = nl)
    (cr : countAt s (stateAddr (2*i+1)) = nr) (ll : nl ≤ 20520) (lr : nr ≤ 20520)
    (slab : Slab s i eb cap false F) (bound : F.length ≤ 10260)
    (room : eb+24*F.length ≤ headPad)
    (valid : ∀ k < F.length, (F.getD k default).li < nl) :
    let cost := 28+3*(nl+nr)+12*F.length
    ∃ t, Steps im s cost cost t ∧ t.pc = pc+156 ∧ RegsPreserved tableRegs s t ∧
      MemEqOutside [(headPad,markPad+8*(nr+1))] s t ∧
      Heads t F nl 0 ∧ Wds t markPad (nr+1) (fun _ => 0) := by
  have ha : headPad = 0xf00000 := rfl
  have la : links = 0xf29000 := rfl
  have ma : markPad = 0xf3e000 := rfl
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨u,prep,pu,gu,mu,zl,zr⟩ := clear_tables hc hp hi h cl cr ll lr
  have eq : Eqr s u 0 headPad := Eqr.of_out mu (by omega) (by simp [tableWrites]; omega)
  obtain ⟨v,setup,pv,gv,mv,v5,v6,v30,v31⟩ := link_span hc pu hi
    ((gu _ (by decide)).trans h.row) (n := F.length) (eb := eb)
    (by unfold countAt; rw [eq _ (by omega) (by unfold stateAddr; omega)]; exact slab.count)
    (by rw [W,eq _ (by omega) (by unfold stateAddr; omega)]; exact slab.ptr)
  have link : CodeAt im (pc+108) headsCode := CodeAt.sub hc 27 12 (by decide)
  have data := slab.data.move (t := v) (by
    rw [List.length_mapIdx]; exact fun p _ h => (mv _).trans (eq p (by omega) (by omega)))
  have init : Heads v F nl F.length := by
    intro x hx
    rw [wl_end,mv,W,zl (x+1) (by omega)]
    rfl
  obtain ⟨t,run,pt,gt,mt,done⟩ :=
    heads_loop link slab.align room bound ll valid _ le_rfl pv v5 v6 v30 v31 data init
  rw [BitVec.add_assoc] at pt
  have gs : RegsPreserved tableRegs s v := gu.trans gv (fun _ h => h) (fun _ h => h)
  dsimp only
  rw [show 28+3*(nl+nr)+12*F.length = 18+3*(nl+nr)+9+(12*F.length+1) by omega]
  refine ⟨t,(prep.trans setup).trans run,pt,gs.trans gt (fun _ h => h) (by decide),?_,done,?_⟩
  · intro p out
    rw [mt,mv,mu]
    all_goals
      simp only [headWrites,tableWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at out ⊢
      omega
  · intro j hj
    rw [mt,mv]; exact zr j hj
    simp only [headWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true]
    rw [tn (by omega)]; omega

theorem Queued.after_tables (h : Queued s i m tl tr a b) (g : RegsPreserved tableRegs s t)
    (mem : MemEqOutside [(headPad,markPad+8*(nr+1))] s t) : Queued t i m tl tr a b := by
  have hi := h.bounds.high
  have stop := h.bounds.stop
  have last := h.bounds.last
  have sep := h.bounds.sep
  have root := Setup.top_bounds.1
  have low := h.bounds.above
  have same : Eqr s t 0 headPad := Eqr.of_out mem (by decide) (by simp)
  have ha : headPad = 0xf00000 := rfl
  refine ⟨h.bounds,⟨(g _ (by decide)).trans h.here.id,(g _ (by decide)).trans h.here.row,
    (g _ (by decide)).trans h.here.base⟩,
    row_move hi h.row (fun p _ h => same p (by omega) (by omega)),
    h.left.move (fun p _ h => same p (by omega) (by omega)),h.right.congr ?_,h.valid,
    (g _ (by decide)).trans h.slab,(g _ (by decide)).trans h.base,(g _ (by decide)).trans h.head,?_⟩
  · rw [List.length_mapIdx]; exact fun p _ h => same p (by omega) (by omega)
  intro x hx
  have read (z : Nat) (hz : z ≤ 2) :
      t.getHalfword (W (Packed.slot (d3.bucket i) x 1+z)) =
        s.getHalfword (W (Packed.slot (d3.bucket i) x 1+z)) := by
    rw [MachineState.getHalfword,MachineState.getHalfword,mem]
    simp only [List.mem_singleton,forall_eq,W,Packed.slot]
    rw [alignToDword_toNat,bv_ofNat_toNat_of_lt (by omega)]
    omega
  refine ⟨(congrArg BitVec.toNat (read 0 (by decide))).trans (h.buckets x hx).1,
    (congrArg BitVec.toNat (read 2 (by decide))).trans (h.buckets x hx).2.1,
    Chain.congr ?_ (h.buckets x hx).2.2⟩
  intro j hj
  exact fld_congr (n := b.1.es.length) (fun p _ h => same p (by omega) (by omega))
    (h.valid j (List.mem_filter.mp hj).1)

def tableBill (a b : Top.Child) (F : List PEnt) := 28+3*(a.1.es.length+b.1.es.length)+12*F.length

def tableArea (b : Top.Child) := [(headPad,markPad+8*(b.1.es.length+1))]

structure Indexed (s : MachineState) (i m cap start : Nat) (F : List PEnt)
    (a b : Top.Child) : Prop extends ForMarks s i m cap start F a b where
  heads : Heads s F a.1.es.length 0
  marks : Wds s markPad (b.1.es.length+1) (fun _ => 0)
  distinct : (F.map ixs).Nodup
  valid : ∀ j < F.length, (F.getD j default).ri < b.1.es.length

theorem ForMarks.tables (hc : CodeAt im pc tablesCode) (hp : s.pc = pc)
    (h : ForMarks s i m cap n F a b)
    (cl : countAt s (stateAddr (2*i)) = a.1.es.length)
    (cr : countAt s (stateAddr (2*i+1)) = b.1.es.length)
    (bound : cap ≤ 10260) (ll : a.1.es.length ≤ 20520) (lr : b.1.es.length ≤ 20520)
    (pairs : MoreI cap a.1.es.length b.1.es.length F st []) :
    ∃ t, Steps im s (tableBill a b F) (tableBill a b F) t ∧ t.pc = pc+156 ∧
      RegsPreserved tableRegs s t ∧ MemEqOutside (tableArea b) s t ∧
      Indexed t i m cap n F a b := by
  obtain ⟨tl,tr,q⟩ := h.queued
  have hi := q.bounds.high
  have sep := q.bounds.sep
  have last := q.bounds.last
  have root := Setup.top_bounds.1
  have room := h.room
  have ha : headPad = 0xf00000 := rfl
  have len := pairs.len
  have ok (j : Nat) (hj : j < F.length) :
      (F.getD j default).li < a.1.es.length ∧ (F.getD j default).ri < b.1.es.length :=
    (pairs.rng _ (List.mem_append_left _ (List.mem_map_of_mem (f := ixs) (getD_mem hj)))).2
  obtain ⟨t,run,pt,gt,mem,heads,marks⟩ :=
    tables_run hc hp hi q.here cl cr ll lr h.slab (by omega) (by omega) (fun j hj => (ok j hj).1)
  have eq : Eqr s t 0 headPad := Eqr.of_out mem (by decide) (by simp)
  refine ⟨t,run,pt,gt,mem,⟨⟨tl,tr,q.after_tables gt mem⟩,h.slab.below (by decide) (by omega) eq,
    h.fresh.move (fun p _ h => eq p (by omega) (by omega)),h.room,
    (eq 0x1008 (by decide) (by decide)).trans h.tree⟩,heads,marks,?_,fun j hj => (ok j hj).2⟩
  simpa using pairs.nodup

def indexedCode (leave root : BitVec 32) := childQueueCode leave root ++ tablesCode

theorem indexed_link (hc : CodeAt im pc (indexedCode leave w)) :
    CodeAt im pc (childQueueCode leave w) ∧ CodeAt im (pc+1456) tablesCode :=
  Survive.Fold91.split_code hc

theorem Filled.index_tagged (hc : CodeAt im pc (indexedCode leave w)) (sa : CodeAt im (sortSiteS (pc+800+32)) CODE_sort) (hp : s.pc = pc+704)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (smallL : a.2.1 ≤ a.1.es.length) (smallR : b.2.1 ≤ b.1.es.length)
    (room : Room (.join m cap l r)) (wf : Wf r b.1)
    (left : Waiting s (2*i) (d3.capacity (2*i)) tl a.1.es a.2.2)
    (right : Waiting s (2*i+1) (d3.capacity (2*i+1)) tr b.1.es b.2.2) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧
      c ≤ arrangeBill i m+53*b.2.2.length+7+tableBill a b F ∧ t.pc = pc+1612 ∧
      RegsPreserved (pairRegs ++ tableRegs) s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length ++ tableArea b) s t ∧
      Indexed t i m cap es.length F a b ∧ Queued t i m tl tr a b := by
  obtain ⟨bound,lc,rc⟩ := room
  have hi : i < 412 := rows.2.1
  obtain ⟨child,table⟩ := indexed_link hc
  obtain ⟨u,n,c,first,le,price,pu,gu,mu,marks,q⟩ :=
    h.queue_tagged child sa hp il rows fit lc rc wf left right
  have eq := q.bounds.preserved mu
  have lo := q.bounds.first
  have cntL : countAt u (stateAddr (2*i)) = a.1.es.length := by
    unfold countAt; rw [eq _ (by omega) (by unfold stateAddr; omega)]; exact left.count
  have cntR : countAt u (stateAddr (2*i+1)) = b.1.es.length := by
    unfold countAt; rw [eq _ (by omega) (by unfold stateAddr; omega)]; exact right.count
  have cl : d3.capacity (2*i) ≤ 10260 := rows.2.2.2.2.2.2.2.1.cap.trans_le lc.cap
  have cr : d3.capacity (2*i+1) ≤ 10260 := rows.2.2.2.2.2.2.2.2.cap.trans_le rc.cap
  obtain ⟨step,post⟩ := h.post
  obtain ⟨t,run,pt,gt,mt,done⟩ := marks.tables table pu cntL cntR bound
    (by have := left.room; omega) (by have := right.room; omega) (post.pairs.mono smallL smallR)
  rw [BitVec.add_assoc] at pt
  exact ⟨t,_,_,first.trans run,by omega,by omega,pt,
    gu.trans gt (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h),
    fun p out => (mt p (fun _ h => out _ (List.mem_append_right _ h))).trans
      (mu p (fun _ h => out _ (List.mem_append_left _ h))),done,q.after_tables gt mt⟩

theorem Filled.index (hc : CodeAt im pc (indexedCode leave w)) (sa : CodeAt im (sortSiteS (pc+800+32)) CODE_sort) (hp : s.pc = pc+704)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (smallL : a.2.1 ≤ a.1.es.length) (smallR : b.2.1 ≤ b.1.es.length)
    (room : Room (.join m cap l r)) (wf : Wf r b.1) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧
      c ≤ arrangeBill i m+53*b.2.2.length+7+tableBill a b F ∧ t.pc = pc+1612 ∧
      RegsPreserved (pairRegs ++ tableRegs) s t ∧
      MemEqOutside (arrangeWrites i m a.1.es.length b.1.es.length ++ tableArea b) s t ∧
      Indexed t i m cap es.length F a b := by
  obtain ⟨_,left⟩ := h.left
  obtain ⟨_,right⟩ := h.right
  obtain ⟨t,n,c,run,le,price,pt,gt,mem,done,_⟩ :=
    h.index_tagged hc sa hp il rows fit smallL smallR room wf left right
  exact ⟨t,n,c,run,le,price,pt,gt,mem,done⟩

end Heads
end Arrange

section RowsLoop
open Retry.Left (storedPairs stored_get stored_distinct stored_row stored_mark)
variable {a b : Top.Child} {tl tr : Bool} {w leave : BitVec 32} {F : List PEnt}
variable {y : Nat} {U J : List Nat} {remaining : Nat}

def rowArgs : List (BitVec 32) := [
  0x0084e583#32,0x00f29837#32,0x00f00337#32,0x00361293#32,
  0x005302b3#32,0x0002b283#32,0x00f3ecb7#32]

def rowMarks (on : Bool) :=
  rowArgs ++ [(if on then 0xfff00d93#32 else 0x00000d93#32)] ++ batchRowMarkCode

shrincs_block rowArgsB := symRun {} rowArgs 0x1000#64 7
shrincs_block rowOnB := symRun {} [0xfff00d93#32] 0x1000#64 1
shrincs_block rowOffB := symRun {} [0x00000d93#32] 0x1000#64 1

theorem row_args (hc : CodeAt im pc rowArgs) (hp : s.pc = pc)
    (hi : i < 412) (hy : y < 20520) (row : s.getReg .x9 = W (stateAddr i))
    (idx : s.getReg .x12 = W (y+1))
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = pc+28 ∧
      RegsPreserved [.x5,.x6,.x11,.x16,.x25] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      t.getReg .x11 = W eb ∧ t.getReg .x16 = W links ∧ t.getReg .x25 = W markPad ∧
      t.getReg .x5 = s.getMem (W (headPad+8+8*y)) := by
  have addr : (s.getReg .x12 <<< 3) + 0xf00000#64 = W (headPad+8+8*y) := by
    rw [idx,BitVec.add_comm]
    have shift : W (y+1) <<< 3 = W (8*(y+1)) := by
      apply BitVec.eq_of_toNat_eq; simp [W,Nat.shiftLeft_eq]; omega
    rw [shift,show 0xf00000#64 = W headPad from rfl,W,bv_ofNat_add]
    congr 1; omega
  have run := symRun_reloc rowArgsB rfl hc s hp (by
    simp only [Result.obligs,rowArgsB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      evL _ 3 (by decide),addr,row,W,headPad,stateAddr,accessValid,rangeValid,MEMORY_BYTES,
      Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_pc0 pc 28,SymState.regsPreserved rfl s _,fun _ => rfl,?_,rfl,rfl,?_⟩
  · change (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x9+8#64)) = _
    rw [row,W,bv_ofNat_add (stateAddr i) 8,← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [W,UnOp.eval,LoadKind.fromWord]
  · simp only [SymState.toState_getReg,rowArgsB.res,RegFile.get,E.eval,evA,evL _ 3 (by decide)]
    rw [addr]

theorem row_mode (on : Bool)
    (hc : CodeAt im pc [(if on then 0xfff00d93#32 else 0x00000d93#32)]) (hp : s.pc = pc) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+4 ∧ RegsPreserved [.x27] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x27 = (if on then -1#64 else 0#64) := by
  cases on
  · exact ⟨_,symRun_reloc rowOffB rfl hc s hp trivial,bv_reloc_pc0 pc 4,
      SymState.regsPreserved rfl s _,fun _ => rfl,rfl⟩
  · exact ⟨_,symRun_reloc rowOnB rfl hc s hp trivial,bv_reloc_pc0 pc 4,
      SymState.regsPreserved rfl s _,fun _ => rfl,rfl⟩

def markArea (n : Nat) := [(markPad,markPad+8*(n+1))]
def markRegs := [Reg.x5,.x6,.x7,.x11,.x16,.x25,.x27,.x28]

theorem row_marks (on : Bool) (hc : CodeAt im pc (rowMarks on)) (hp : s.pc = pc)
    (hi : i < 412) (hy : y < 20520) (row : s.getReg .x9 = W (stateAddr i))
    (idx : s.getReg .x12 = W (y+1))
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb)
    (space : BatchMarkSpace eb links markPad F.length (n+1))
    (right : ∀ j < F.length, (F.getD j default).ri < n) (distinct : (F.map ixs).Nodup)
    (head : s.getMem (W (headPad+8+8*y)) = W (hd1 (withL F y)))
    (chain : BatchMarkLinks s links (hd1 (withL F y)) (withL F y))
    (data : Lws s eb (storedPairs F))
    (old : Wds s markPad (n+1) (if on then fun _ => 0 else mark (storedPairs F) (y+1))) :
    let c := 9+18*(withL F y).length
    ∃ t, Steps im s c c t ∧ t.pc = pc+104 ∧ RegsPreserved markRegs s t ∧
      MemEqOutside (markArea n) s t ∧ t.getReg .x25 = W markPad ∧
      Wds t markPad (n+1) (if on then mark (storedPairs F) (y+1) else fun _ => 0) := by
  have link : CodeAt im pc rowArgs := by
    rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 7 (by change _ ≤ 26; decide)
  obtain ⟨u,pre,pu,gu,mu,ue,ul,ub,uh⟩ := row_args link hp hi hy row idx ptr
  obtain ⟨v,set,pv,gv,mv,mask⟩ := row_mode on (CodeAt.sub hc 7 1 (by change _ ≤ 26; decide)) pu
  have eq (p : Word) : v.getMem p = s.getMem p := (mv p).trans (mu p)
  have st : BatchMarkAt v eb links markPad (storedPairs F) (withL (storedPairs F) (y+1)) on := by
    rw [stored_row]
    refine ⟨(gv _ (by decide)).trans (uh.trans head),(gv _ (by decide)).trans ue,
      (gv _ (by decide)).trans ul,(gv _ (by decide)).trans ub,mask,?_,links_keep chain (fun _ _ => eq _)⟩
    intro j hj
    unfold lw
    rw [eq]
    exact data j hj
  have len : (storedPairs F).length = F.length := List.length_map _
  have ok : ∀ j < (storedPairs F).length, ((storedPairs F).getD j default).ri < n+1 := by
    rw [len]
    intro j hj
    rw [stored_get hj]
    exact Nat.succ_lt_succ (right j hj)
  have link' : CodeAt im (pc+32) batchRowMarkCode := CodeAt.sub hc 8 18 (by change _ ≤ 26; decide)
  obtain ⟨t,run,pt,gt,_,words,mem⟩ := batch_row_marks link' (by rw [len]; exact space)
    ok (stored_distinct distinct) v (pv.trans (BitVec.add_assoc ..)) st
    (fun j hj => (eq _).trans (old j hj))
  rw [stored_row] at run
  have cost : 7+1+(18*(withL F y).length+1) = 9+18*(withL F y).length := by omega
  have all := (pre.trans set).trans run
  rw [cost] at all
  exact ⟨t,all,pt.trans (BitVec.add_assoc ..),(gu.trans gv (fun _ h => List.mem_append_left _ h)
    (fun _ h => List.mem_append_right _ h)).trans gt (by decide) (by decide),
    fun p h => (mem p h).trans (eq p),(gt _ (by decide)).trans st.base,words⟩

def rowsCode := batchLeftGateCode ++ [0x0080006f#32,0x2740006f#32] ++
  rowMarks true ++ [0x008c8c93#32] ++ batchLeftPrepareCode ++ batchLookupUseCode ++
  rowMarks false ++ batchLeftReloadCode ++ batchLeftAdvanceCode ++ [0xe75ff06f#32] ++
  batchUseMarkCode ++ batchFreshCode

shrincs_block skipExit := symRun {} [0x0080006f#32] 0x1000#64 1
shrincs_block leaveRows := symRun {} [0x2740006f#32] 0x1000#64 1
shrincs_block markInc := symRun {} [0x008c8c93#32] 0x1000#64 1

theorem row_enter (hc : CodeAt im pc rowsCode) (hp : s.pc = pc+8) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+16 ∧ RegsPreserved [] s t ∧
      ∀ p, t.getMem p = s.getMem p :=
  ⟨_,symRun_reloc skipExit rfl (CodeAt.sub hc 2 1 (by decide)) s hp trivial,
    bv_reloc_off pc 8 4104 16 rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩

theorem row_exit (hc : CodeAt im pc rowsCode) (hp : s.pc = pc+12) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+640 ∧ RegsPreserved [] s t ∧
      ∀ p, t.getMem p = s.getMem p :=
  ⟨_,symRun_reloc leaveRows rfl (CodeAt.sub hc 3 1 (by decide)) s hp trivial,
    bv_reloc_off pc 12 4724 640 rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩

theorem row_prepare (hc : CodeAt im pc rowsCode) (hp : s.pc = pc+120)
    (addr : s.getReg .x25 = W markPad) (align : eb%8 = 0)
    (bound : eb+24*L.es.length ≤ MEMORY_BYTES) (valid : y < L.es.length)
    (base : s.getReg .x10 = W eb) (idx : s.getReg .x12 = W (y+1))
    (ents : EntsAt s eb (L.es.mapIdx (record tl))) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = pc+156 ∧ t.getReg .x4 = W (eb+24*y) ∧
      t.getReg .x13 = nodeLo0 (L.at' y) ∧ t.getReg .x14 = nodeLo1 (L.at' y) ∧
      t.getReg .x25 = W (markPad+8) ∧ RegsPreserved [.x4,.x13,.x14,.x15,.x16,.x25] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  have inc := symRun_reloc markInc rfl (CodeAt.sub hc 30 1 (by decide)) s hp trivial
  let v := markInc.res.st.toState s (markInc.res.pc.eval s + ((pc+120)-4096#64))
  have gv : RegsPreserved [.x25] s v := SymState.regsPreserved rfl s _
  have pv : v.pc = pc+124 := bv_reloc_off pc 120 4100 124 rfl
  let stored := PSt.tip (L.es.mapIdx (record tl))
  have len : stored.es.length = L.es.length := by simp [stored,PSt.es]
  have val : stored.at' y = L.at' y := by
    change ((L.es.mapIdx (record tl)).getD y default).v = (L.es.getD y default).v
    simp [List.getD_eq_getElem?_getD,valid,record]
  have call : CodeAt im (pc+124) batchLeftPrepareCode := CodeAt.sub hc 31 8 (by decide)
  obtain ⟨t,run,pt,a,b,c,g,m⟩ := batch_left_prepare_run call v pv stored align
    (by rw [len]; exact bound) (by rw [len]; exact valid) base idx ents
  rw [val] at b c
  refine ⟨t,inc.trans run,pt.trans (BitVec.add_assoc ..),a,b,c,?_,gv.trans g (by decide) (by decide),m⟩
  rw [g _ (by decide)]
  change s.getReg .x25+8#64 = _
  rw [addr]; rfl

theorem row_resume (hc : CodeAt im pc rowsCode) (hp : s.pc = pc+368)
    (align : eb%8 = 0) (bound : eb+24*(y+1) ≤ MEMORY_BYTES)
    (base : s.getReg .x3 = W eb) (idx : s.getReg .x12 = W (y+1))
    (chain : Chain 32 s eb (y::U)) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pc ∧
      t.getReg .x10 = W eb ∧ t.getReg .x12 = W (hd1 U) ∧
      Chain 32 t eb U ∧ RegsPreserved [.x10,.x12,.x15,.x16] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  refine batch_left_resume_run (entry := pc+368) (w := 0xe75ff06f)
    (off := BitVec.ofInt 21 (-396)) (CodeAt.sub hc 92 1 (by decide)) ?_ ?_ rfl ?_
    s hp U align bound base idx chain
  · rw [BitVec.add_assoc]; exact CodeAt.sub hc 93 6 (by decide)
  · rw [BitVec.add_assoc]; exact CodeAt.sub hc 99 1 (by decide)
  · rw [BitVec.add_assoc,BitVec.add_assoc]; exact BitVec.add_zero _

def plan (i k x cap : Nat) (a b : Top.Child) (F : List PEnt) (y : Nat) : FreshPlan :=
  ⟨i,k,x,y,d3.entry (2*i)+24*y,d3.entry (2*i+1),d3.entry i,candidates (d3.entry i),
    cap,markPad+8,a.1,b.1,F⟩

def rowArea (i cap : Nat) (F : List PEnt) (b : Top.Child) :=
  [(0x1000,0x1008),(0x1010,0x1060),(d3.entry i+24*F.length,d3.entry i+48*cap),
    (candidates (d3.entry i),candidates (d3.entry i)+8*cap)] ++ markArea b.1.es.length

structure RowInputs (orig : MachineState) (i m cap k x start : Nat) (F : List PEnt)
    (a b : Top.Child) : Prop extends Indexed orig i m cap start F a b where
  low : 2 ≤ i
  small : cap ≤ 10260
  leftSize : a.1.es.length ≤ 20520
  rightSize : b.1.es.length ≤ 20520
  join : ¬ (k = 0 ∨ k = 1 ∧ htDeep 3 ≤ 2*x)
  hdr : orig.getMem (W (stateAddr i+16)) = packHdr0 0 KIND_H_HT 3 x (k-1) 0 0
  merkle : ∀ j < a.1.es.length, InMerkle (a.1.at' j)

theorem RowInputs.geometry (h : RowInputs orig i m cap k x n F a b) :
    Bounds i m a b ∧ d3.entry i+48*cap ≤ 0x98ec00 ∧
      (candidates (d3.entry i)%8 = 0 ∧ 0xdb0000 ≤ candidates (d3.entry i) ∧
      candidates (d3.entry i)+8*cap ≤ 0xf00000) := by
  obtain ⟨_,_,u⟩ := h.queued
  have := u.bounds.sep
  have := u.bounds.last
  have := h.room
  have := Setup.top_bounds.1
  exact ⟨u.bounds,by omega,candidates_space h.slab.lo (by omega)⟩

theorem RowInputs.safe (h : RowInputs orig i m cap k x n F a b) (hy : y < a.1.es.length) :
    (plan i k x cap a b F y).Valid := by
  obtain ⟨g,bound,_,dst,last⟩ := h.geometry
  have := h.low
  have := h.leftSize
  have := h.rightSize
  have := h.slab.len
  have := h.slab.lo
  have := h.room
  have := g.first
  have := g.sep
  have := g.last
  have := g.left
  have := Setup.top_bounds.1
  refine ⟨g.high,by simp only [plan]; omega,h.join,?_,?_,?_,?_,⟨h.slab.align,h.slab.lo,?_⟩,?_,?_⟩
  all_goals
    simp only [plan,FreshPlan.free,FreshPlan.stop,FreshPlan.destEnd,MEMORY_BYTES,markPad]
  all_goals first | exact ⟨g.right,by omega⟩ | omega

theorem RowInputs.space (h : RowInputs orig i m cap k x n F a b) :
    BatchMarkSpace (d3.entry i) links markPad F.length (b.1.es.length+1) := by
  have := h.geometry.2.1
  have := h.small
  have := h.slab.len
  have := h.rightSize
  refine ⟨h.slab.align,by decide,by decide,?_,?_,?_,?_,?_⟩
  all_goals simp only [MEMORY_BYTES,links,markPad]; omega

structure RowReads (s : MachineState) (i m k x : Nat) (F : List PEnt) (a b : Top.Child) : Prop where
  ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = d3.entry i
  row : Packed.RowAt s (stateAddr i) m (d3.bucket i)
  left : ∃ tl, LeftList s (2*i) tl a
  right : ∀ j < b.1.es.length, Val s (d3.entry (2*i+1)+24*j) (b.1.at' j)
  buckets : BatchBuckets s (d3.bucket i) m (d3.entry (2*i+1)) b.1 b.2.2
  tree : s.getMem 0x1008 = 0
  hdr : s.getMem (W (stateAddr i+16)) = packHdr0 0 KIND_H_HT 3 x (k-1) 0 0
  data : Lws s (d3.entry i) (storedPairs F)
  heads : ∀ y < a.1.es.length, s.getMem (W (headPad+8+8*y)) = W (hd1 (withL F y)) ∧
    BatchMarkLinks s links (hd1 (withL F y)) (withL F y)

theorem stored_value (data : EntsAt s eb (L.es.mapIdx (record tl))) (hy : y < L.es.length) :
    Val s (eb+24*y) (L.at' y) := by
  have val := (data y (by simpa using hy)).1
  simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,hy,record,PSt.at'] using val

theorem stored_fields (data : Marked s eb (F.mapIdx (record false))) :
    Lws s eb (storedPairs F) := by
  have e : F.mapIdx (record false) = storedPairs F := by
    apply List.ext_getElem
    · simp [storedPairs]
    · intros
      simp [storedPairs,record]
  rw [← e]
  exact data.1.lws

theorem RowInputs.regions (h : RowInputs orig i m cap k x n F a b)
    (mem : MemEqOutside (rowArea i cap F b) orig s) :
    Eqr orig s 0x40000 0x60000 ∧ Eqr orig s (d3.entry i) (d3.entry i+24*F.length) ∧
    Eqr orig s (d3.entry (2*i)) 0xdb0000 ∧ Eqr orig s headPad markPad ∧
    s.getMem 0x1008 = 0 := by
  obtain ⟨g,bound,_,dst,last⟩ := h.geometry
  have := h.slab.lo
  have := h.slab.len
  have := h.room
  have := g.first
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply Eqr.of_out mem (by decide)
    simp [rowArea,markArea,markPad]; omega
  · apply Eqr.of_out mem (by unfold MEMORY_BYTES; omega)
    simp [rowArea,markArea,markPad]; omega
  · apply Eqr.of_out mem (by decide)
    simp [rowArea,markArea,markPad]; omega
  · apply Eqr.of_out mem (by decide)
    simp [rowArea,markArea,markPad,headPad]; omega
  · rw [mem,h.tree]
    simp [rowArea,markArea,markPad]; omega

theorem RowInputs.read (h : RowInputs orig i m cap k x n F a b)
    (mem : MemEqOutside (rowArea i cap F b) orig s) : RowReads s i m k x F a b := by
  obtain ⟨tl,tr,d⟩ := h.queued
  obtain ⟨rows,old,lists,tables,tree⟩ := h.regions mem
  have hi := d.bounds.high
  have sep := d.bounds.sep
  have last := d.bounds.last
  have root := Setup.top_bounds.1
  have left := d.left.move (t := s) (fun p l r => lists p l (by omega))
  have right := d.right.congr (t := s) (by
    rw [List.length_mapIdx]; exact fun p l h => lists p (by omega) (by omega))
  refine ⟨?_,row_move hi d.row rows,⟨tl,left⟩,fun j hj => stored_value right hj,?_,tree,?_,
    stored_fields (h.slab.data.move (by rw [List.length_mapIdx]; exact old)),?_⟩
  · rw [rows _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]; exact h.slab.ptr
  · intro j hj
    have low := d.bounds.above
    have stop := d.bounds.stop
    have read (z : Nat) (hz : z ≤ 2) :
        s.getHalfword (W (Packed.slot (d3.bucket i) j 1+z)) =
          orig.getHalfword (W (Packed.slot (d3.bucket i) j 1+z)) := by
      rw [MachineState.getHalfword,MachineState.getHalfword,mem]
      have := h.geometry.2.1
      have := h.geometry.2.2.2.1
      simp only [rowArea,markArea,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true,List.cons_append,List.nil_append,W,Packed.slot,markPad]
      rw [alignToDword_toNat,bv_ofNat_toNat_of_lt (by omega)]
      omega
    refine ⟨(congrArg BitVec.toNat (read 0 (by decide))).trans (d.buckets j hj).1,
      (congrArg BitVec.toNat (read 2 (by decide))).trans (d.buckets j hj).2.1,
      Chain.congr ?_ (d.buckets j hj).2.2⟩
    intro z hz
    exact fld_congr (n := b.1.es.length) (fun p l r => lists p (by omega) (by omega))
      (d.valid z (List.mem_filter.mp hz).1)
  · rw [rows _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]; exact h.hdr
  · intro y hy
    obtain ⟨hd,chain⟩ := h.heads.read hy
    have := h.leftSize
    have := h.small
    have := h.slab.len
    simp only [headPad,markPad] at tables ⊢
    refine ⟨(tables _ (by omega) (by omega)).trans hd,links_keep chain ?_⟩
    intro j hj
    have := (mem_withL.mp hj).1
    exact tables (0xf29000+8*j) (by omega) (by omega)

structure RowLive (orig : MachineState) (pc : Word) (i cap : Nat) (F : List PEnt)
    (b : Top.Child) (s : MachineState) (remaining : Nat) (es : List PEnt) (J : List Nat) : Prop where
  here : Here s i
  stack : s.getReg .x2 = orig.getReg .x2
  left : s.getReg .x3 = W (d3.entry (2*i))
  right : s.getReg .x19 = W (d3.entry (2*i+1))
  side : s.getReg .x17 = 0
  radix : s.getReg .x23 = 135
  branch : s.getReg .x30 &&& ~~~1#64 = pc+432
  target : s.getReg .x31 &&& ~~~1#64 = pc+400
  room : J.length+remaining ≤ cap
  size : es.length ≤ F.length+J.length
  pre : F <+: es
  data : Marked s (d3.entry i) (es.mapIdx (record false))
  count : s.getReg .x20 = W es.length
  next : s.getReg .x21 = W (d3.entry i+24*es.length)
  dst : s.getReg .x22 = W (candidates (d3.entry i)+8*J.length)
  arr : Arr s (candidates (d3.entry i)) J
  mem : MemEqOutside (rowArea i cap F b) orig s

structure RowGate (orig : MachineState) (pc : Word) (i cap : Nat) (F : List PEnt)
    (a b : Top.Child) (s : MachineState) (U : List Nat) (remaining : Nat) (es : List PEnt)
    (J : List Nat) : Prop extends RowLive orig pc i cap F b s remaining es J where
  tail : U <:+ a.2.2
  base : s.getReg .x10 = W (d3.entry (2*i))
  zero : Wds s markPad (b.1.es.length+1) (fun _ => 0)

def rowTemp := [Reg.x4,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x25,.x27,.x28,.x29]

theorem RowLive.move (h : RowLive orig pc i cap F b s remaining es J)
    (d : RowInputs orig i m cap k x n F a b) {rs : List Reg}
    (g : RegsPreserved rs s t) (sub : rs ⊆ rowTemp)
    (mem : MemEqOutside (markArea b.1.es.length) s t) :
    RowLive orig pc i cap F b t remaining es J := by
  have keep : RegsPreserved rowTemp s t := fun r hr => g _ (fun h => hr (sub h))
  have := h.room
  have := h.size
  have := d.slab.len
  have := d.geometry.2.1
  have := d.geometry.2.2.2.2
  have hm : MEMORY_BYTES = 2^24 := rfl
  refine ⟨h.here.keep keep (by decide),(keep _ (by decide)).trans h.stack,
    (keep _ (by decide)).trans h.left,(keep _ (by decide)).trans h.right,
    (keep _ (by decide)).trans h.side,(keep _ (by decide)).trans h.radix,
    by rw [keep _ (by decide),h.branch],by rw [keep _ (by decide),h.target],
    h.room,h.size,h.pre,h.data.move ?_,(keep _ (by decide)).trans h.count,
    (keep _ (by decide)).trans h.next,(keep _ (by decide)).trans h.dst,?_,?_⟩
  · rw [List.length_mapIdx]
    apply Eqr.of_out mem (by omega)
    simp [markArea,markPad]; omega
  · exact h.arr.out mem (by omega) (.inl (by unfold markPad; omega))
  · exact fun p hp => (mem p (fun _ hx => hp _ (List.mem_append_right _ hx))).trans (h.mem p hp)

theorem RowGate.same (d : RowInputs orig i m cap k x n F a b)
    (g : RegsPreserved [] s t) (mem : ∀ p, t.getMem p = s.getMem p)
    (h : RowGate orig pc i cap F a b s U remaining es J) :
    RowGate orig pc i cap F a b t U remaining es J :=
  ⟨h.toRowLive.move d g (by decide) (fun p _ => mem p),h.tail,(g _ (by decide)).trans h.base,
    fun j hj => (mem _).trans (h.zero j hj)⟩

theorem suffix_chain (chain : Chain 32 s eb J) (tail : U <:+ J) : Chain 32 s eb U := by
  obtain ⟨xs,rfl⟩ := tail
  induction xs with
  | nil => exact chain
  | cons _ _ ih => exact ih chain.2

def enabled (s : MachineState) (F : List PEnt) (b : Top.Child) (y : Nat) :=
  Wds s markPad (b.1.es.length+1) (mark (storedPairs F) (y+1))

theorem RowGate.prepare (hc : CodeAt im pc rowsCode) (hp : s.pc = pc+8)
    (d : RowInputs orig i m cap k x n F a b)
    (h : RowGate orig pc i cap F a b s (y::U) remaining es J)
    (idx : s.getReg .x12 = W (y+1)) (quota : s.getReg .x26 = W remaining) :
    let c := 19+18*(withL F y).length
    ∃ t, Steps im s c c t ∧ t.pc = pc+156 ∧ RowLive orig pc i cap F b t remaining es J ∧
      t.getReg .x12 = W (y+1) ∧ t.getReg .x26 = W remaining ∧ t.getReg .x4 = W (d3.entry (2*i)+24*y) ∧
      t.getReg .x13 = nodeLo0 (a.1.at' y) ∧ t.getReg .x14 = nodeLo1 (a.1.at' y) ∧
      t.getReg .x25 = W (markPad+8) ∧ enabled t F b y := by
  obtain ⟨u,go,pu,gu,mu⟩ := row_enter hc hp
  have hu := RowGate.same d gu mu h
  have hidx := (gu _ (by decide : Reg.x12 ∉ ([] : List Reg))).trans idx
  have read := d.read hu.mem
  obtain ⟨tl,left⟩ := read.left
  have valid := left.valid y (hu.tail.subset List.mem_cons_self)
  have size := d.leftSize
  have g := d.geometry.1
  obtain ⟨hd,chain⟩ := read.heads y valid
  have on : CodeAt im (pc+16) (rowMarks true) := CodeAt.sub hc 4 26 (by decide)
  obtain ⟨v,set,pv,gv,mv,addr,words⟩ := row_marks true on pu g.high (by omega)
    hu.here.row hidx read.ptr d.space d.valid d.distinct hd chain read.data hu.zero
  have hv := hu.toRowLive.move d gv (by decide) mv
  obtain ⟨tl',left'⟩ := (d.read hv.mem).left
  have bound : d3.entry (2*i)+24*a.1.es.length ≤ MEMORY_BYTES := by
    have := g.sep
    have := g.last
    have := Setup.top_bounds.1
    unfold MEMORY_BYTES; omega
  have vi := (gv _ (by decide)).trans hidx
  obtain ⟨t,load,pt,base,lo,hi,pad,gt,mt⟩ := row_prepare hc (pv.trans (BitVec.add_assoc ..))
    addr g.left bound valid ((gv _ (by decide)).trans hu.base) vi left'.data
  have all := (go.trans set).trans load
  rw [show 1+(9+18*(withL F y).length)+9 = 19+18*(withL F y).length by omega] at all
  exact ⟨t,all,pt,hv.move d gt (by decide) (fun p _ => mt p),(gt _ (by decide)).trans vi,
    (gt _ (by decide)).trans ((gv _ (by decide)).trans ((gu _ (by decide)).trans quota)),
    base,lo,hi,pad,fun j hj => (mt _).trans (words j hj)⟩

theorem RowLive.resume (hc : CodeAt im pc rowsCode) (hp : s.pc = pc+264)
    (d : RowInputs orig i m cap k x n F a b)
    (h : RowLive orig pc i cap F b s remaining es J) (tail : y::U <:+ a.2.2)
    (idx : s.getReg .x12 = W (y+1)) (quota : s.getReg .x26 = W remaining) (old : enabled s F b y) :
    let c := 17+18*(withL F y).length
    ∃ t, Steps im s c c t ∧ t.pc = pc ∧ BatchLeftAt (RowGate orig pc i cap F a b) t U remaining es J := by
  have read := d.read h.mem
  obtain ⟨tl,left⟩ := read.left
  have valid := left.valid y (tail.subset List.mem_cons_self)
  have size := d.leftSize
  have g := d.geometry.1
  obtain ⟨hd,chain⟩ := read.heads y valid
  have off : CodeAt im (pc+264) (rowMarks false) := CodeAt.sub hc 66 26 (by decide)
  obtain ⟨u,set,pu,gu,mu,_,words⟩ := row_marks false off hp g.high (by omega)
    h.here.row idx read.ptr d.space d.valid d.distinct hd chain read.data old
  have hu := h.move d gu (by decide) mu
  obtain ⟨tl',left'⟩ := (d.read hu.mem).left
  have bound : d3.entry (2*i)+24*(y+1) ≤ MEMORY_BYTES := by
    have := g.sep
    have := g.last
    have := Setup.top_bounds.1
    unfold MEMORY_BYTES; omega
  obtain ⟨t,go,pt,base,head,_,gt,mt⟩ := row_resume hc (pu.trans (BitVec.add_assoc ..)) g.left
    bound hu.left ((gu _ (by decide)).trans idx) (suffix_chain left'.chain tail)
  have all := set.trans go
  rw [show 9+18*(withL F y).length+8 = 17+18*(withL F y).length by omega] at all
  exact ⟨t,all,pt,head,(gt _ (by decide)).trans ((gu _ (by decide)).trans quota),
    hu.move d gt (by decide) (fun p _ => mt p),(List.suffix_cons _ _).trans tail,base,
    fun j hj => (mt _).trans (words j hj)⟩

theorem RowLive.advance (d : RowInputs orig i m cap k x n F a b)
    (h : RowLive orig pc i cap F b s remaining es J) (old : enabled s F b y)
    {es' : List PEnt} {J' Y : List Nat} {remaining' : Nat}
    (room : J'.length+remaining' ≤ cap) (size : es'.length ≤ F.length+J'.length)
    (p : Growing (plan i k x cap a b F y) s t es')
    (cur : BatchUseAt (pc+400) (candidates (d3.entry i)) (d3.entry (2*i+1)) y remaining' J' Y t) :
    RowLive orig pc i cap F b t remaining' es' J' ∧ enabled t F b y := by
  have g := p.regs
  have := d.slab.len
  have := d.geometry.2.1
  have := d.geometry.2.2.2.2
  have := d.rightSize
  have len : es'.length ≤ F.length+cap := p.len
  refine ⟨⟨h.here.keep g (by decide),(g _ (by decide)).trans h.stack,(g _ (by decide)).trans h.left,
    cur.slab,(g _ (by decide)).trans h.side,(g _ (by decide)).trans h.radix,
    by rw [g _ (by decide),h.branch],cur.target,room,size,p.prefixList,p.data,p.count,p.next,
    cur.cursor,cur.array,?_⟩,?_⟩
  · intro j out
    refine (p.mem j ?_).trans (h.mem j out)
    simp only [rowArea,markArea,List.cons_append,List.nil_append,useArea,plan,
      FreshPlan.destEnd,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at out ⊢
    omega
  · intro j hj
    refine (p.mem _ ?_).trans (old j hj)
    unfold markPad
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [useArea,plan,FreshPlan.destEnd,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,and_true]
    omega

theorem RowLive.scan_counted (hc : CodeAt im pc rowsCode) (ex : CodeAt im (pc+0xfffffffffffff6f0#64) fExit) (hp : s.pc = pc+156)
    (d : RowInputs orig i m cap k x n F a b) (ends : List (List Node))
    (h : RowLive orig pc i cap F b s remaining es J) (tail : y::U <:+ a.2.2)
    (idx : s.getReg .x12 = W (y+1)) (quota : s.getReg .x26 = W remaining)
    (base : s.getReg .x4 = W (d3.entry (2*i)+24*y))
    (lo : s.getReg .x13 = nodeLo0 (a.1.at' y)) (hi : s.getReg .x14 = nodeLo1 (a.1.at' y))
    (pad : s.getReg .x25 = W (markPad+8)) (old : enabled s F b y) :
    let Y := inResidue m b.1.es b.2.2 ((a.1.at' y).toNat % m)
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F ((Y.take remaining).map fun z => (y,z)) es J)
      (29+78*min remaining Y.length) fun t z _ calls => calls ≤ min remaining Y.length ∧
        t.pc = pc+264 ∧ z.2.length = J.length+min remaining Y.length ∧
        RowLive orig pc i cap F b t (remaining-Y.length) z.1 z.2 ∧
        t.getReg .x12 = W (y+1) ∧ t.getReg .x26 = W (remaining-Y.length) ∧ enabled t F b y := by
  obtain ⟨_,_,u⟩ := d.queued
  have read := d.read h.mem
  obtain ⟨tl,left⟩ := read.left
  have valid := left.valid y (tail.subset List.mem_cons_self)
  let D := plan i k x cap a b F y
  have source : D.Source s (pc+432) := by
    refine ⟨h.here,read.tree,read.hdr,base,h.radix,stored_value left.data valid,
      read.right,pad,h.branch,?_⟩
    intro j hj
    change s.getMem (W (markPad+8+8*j)) = W (mark F y j)
    rw [show markPad+8+8*j = markPad+8*(j+1) by omega,← stored_mark F y j]
    exact old (j+1) (Nat.succ_lt_succ hj)
  have init : Growing D s s es :=
    ⟨h.pre,show es.length ≤ F.length+cap by have := h.room; have := h.size; omega,
      h.count,h.next,h.data,fun _ _ => rfl,fun _ _ => rfl⟩
  have lookup : CodeAt im (pc+156) batchLookupUseCode := CodeAt.sub hc 39 27 (by decide)
  have marks : CodeAt im (pc+400) batchUseMarkCode := CodeAt.sub hc 100 8 (by decide)
  have fresh : CodeAt im (pc+432) batchFreshCode := CodeAt.sub hc 108 52 (by decide)
  have even : (pc+156+68) &&& ~~~1#64 = pc+156+68 := by
    apply bv_and_not_one_of_even
    have := hc.2.1
    rw [BitVec.add_assoc,BitVec.toNat_add]
    change (pc.toNat+224)%2^64%2 = 0; omega
  have g := u.bounds
  have bound : d3.bucket i+8*m ≤ MEMORY_BYTES := by have := g.stop; unfold MEMORY_BYTES; omega
  have run := scan_run_counted lookup marks fresh (by rw [show pc+432+0xfffffffffffff540#64 = pc+0xfffffffffffff6f0#64 by rw [BitVec.add_assoc]; rfl]; exact ex) even (d.safe valid) source ends (by change (markPad+8)%8 = 0; decide)
    d.geometry.2.2.1 g.positive g.le g.align bound b.2.2 u.valid remaining J es hp h.room h.size read.row
    h.side read.buckets (.inl (d.merkle y valid)) lo hi h.dst h.right idx quota h.target h.arr init
  let Y := inResidue m b.1.es b.2.2 ((a.1.at' y).toNat % m)
  dsimp only [plan] at run
  refine run.mono (by omega) ?_
  rintro t z c calls _ ⟨paid,pt,size,grow,len,cur⟩
  change z.2.length = J.length+min remaining Y.length at len
  rw [show remaining-min remaining Y.length = remaining-Y.length by omega] at cur
  obtain ⟨live,keep⟩ := h.advance d old (by have := h.room; omega) size grow cur
  exact ⟨paid,pt.trans (BitVec.add_assoc ..),len,live,cur.left,cur.count,keep⟩

theorem RowLive.scan (hc : CodeAt im pc rowsCode) (ex : CodeAt im (pc+0xfffffffffffff6f0#64) fExit) (hp : s.pc = pc+156)
    (d : RowInputs orig i m cap k x n F a b) (ends : List (List Node))
    (h : RowLive orig pc i cap F b s remaining es J) (tail : y::U <:+ a.2.2)
    (idx : s.getReg .x12 = W (y+1)) (quota : s.getReg .x26 = W remaining)
    (base : s.getReg .x4 = W (d3.entry (2*i)+24*y))
    (lo : s.getReg .x13 = nodeLo0 (a.1.at' y)) (hi : s.getReg .x14 = nodeLo1 (a.1.at' y))
    (pad : s.getReg .x25 = W (markPad+8)) (old : enabled s F b y) :
    let Y := inResidue m b.1.es b.2.2 ((a.1.at' y).toNat % m)
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F ((Y.take remaining).map fun z => (y,z)) es J)
      (29+78*min remaining Y.length) fun t z _ _ =>
        t.pc = pc+264 ∧ z.2.length = J.length+min remaining Y.length ∧
        RowLive orig pc i cap F b t (remaining-Y.length) z.1 z.2 ∧
        t.getReg .x12 = W (y+1) ∧ t.getReg .x26 = W (remaining-Y.length) ∧ enabled t F b y := by
  exact (h.scan_counted hc ex hp d ends tail idx quota base lo hi pad old).mono le_rfl
    (fun _ _ _ _ _ p => p.2)

theorem RowGate.step_counted (hc : CodeAt im pc rowsCode) (ex : CodeAt im (pc+0xfffffffffffff6f0#64) fExit)
    (d : RowInputs orig i m cap k x n F a b) (ends : List (List Node))
    (hp : s.pc = pc+8) (h : BatchLeftAt (RowGate orig pc i cap F a b) s (y::U) remaining es J) :
    let Y := inResidue m b.1.es b.2.2 ((a.1.at' y).toNat % m)
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F ((Y.take remaining).map fun z => (y,z)) es J)
      (65+36*(withL F y).length+78*min remaining Y.length) fun t z _ calls => calls ≤ min remaining Y.length ∧
        t.pc = pc ∧ z.2.length = J.length+min remaining Y.length ∧
        BatchLeftAt (RowGate orig pc i cap F a b) t U (remaining-Y.length) z.1 z.2 := by
  obtain ⟨u,pre,pu,live,idx,quota,base,lo,hi,pad,old⟩ :=
    h.state.prepare hc hp d h.head h.quota
  have run := live.scan_counted hc ex pu d ends h.state.tail idx quota base lo hi pad old
  let Y := inResidue m b.1.es b.2.2 ((a.1.at' y).toNat % m)
  dsimp only
  rw [show 65+36*(withL F y).length+78*min remaining Y.length =
    (19+18*(withL F y).length)+(29+78*min remaining Y.length+(17+18*(withL F y).length)) by omega]
  apply Amt.steps pre le_rfl le_rfl
  rw [← bind_pure (useP _ _ _ _ _ _ _ _ _)]
  refine Amt.bind run (Nat.le_add_right ..) ?_
  rintro v z c calls cost ⟨paid,pv,len,done,vx,vq,words⟩
  obtain ⟨t,post,pt,next⟩ := done.resume hc pv d h.state.tail vx vq words
  change c ≤ 29+78*min remaining Y.length at cost
  rw [show 29+78*min remaining Y.length+(17+18*(withL F y).length)-c =
    (17+18*(withL F y).length)+(29+78*min remaining Y.length-c) by omega]
  exact Amt.steps post le_rfl le_rfl (Amt.pure ⟨paid,pt,len,next⟩)

theorem RowGate.step (hc : CodeAt im pc rowsCode) (ex : CodeAt im (pc+0xfffffffffffff6f0#64) fExit)
    (d : RowInputs orig i m cap k x n F a b) (ends : List (List Node))
    (hp : s.pc = pc+8) (h : BatchLeftAt (RowGate orig pc i cap F a b) s (y::U) remaining es J) :
    let Y := inResidue m b.1.es b.2.2 ((a.1.at' y).toNat % m)
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F ((Y.take remaining).map fun z => (y,z)) es J)
      (65+36*(withL F y).length+78*min remaining Y.length) fun t z _ _ =>
        t.pc = pc ∧ z.2.length = J.length+min remaining Y.length ∧
        BatchLeftAt (RowGate orig pc i cap F a b) t U (remaining-Y.length) z.1 z.2 := by
  exact (RowGate.step_counted hc ex d ends hp h).mono le_rfl (fun _ _ _ _ _ p => p.2)

def rowsBill (a : Top.Child) (cap : Nat) (F : List PEnt) :=
  3+67*a.2.2.length+36*F.length+78*cap

theorem rows_run_counted (hc : CodeAt im pc rowsCode) (ex : CodeAt im (pc+0xfffffffffffff6f0#64) fExit) (hp : s.pc = pc)
    (d : RowInputs orig i m cap k x n F a b) (ends : List (List Node))
    (h : BatchLeftAt (RowGate orig pc i cap F a b) s a.2.2 cap F [])
    (nd : b.2.2.Nodup) :
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F
      ((pairsP m a.1 b.1 a.2.2 b.2.2).take cap) F []) (rowsBill a cap F)
      fun t z _ calls => calls ≤ cap ∧ t.pc = pc+640 ∧ z.2.Nodup ∧ (∀ j ∈ z.2, j < z.1.length) ∧
        ∃ quota, RowLive orig pc i cap F b t quota z.1 z.2 := by
  obtain ⟨_,_,u⟩ := d.queued
  have gate : CodeAt im pc batchLeftGateCode := by
    rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 2 (by decide)
  have run := batchLeftMeter (htCtx 3 0 ends) k x m a.1 b.1 F b.2.2
    (fun y => 65+36*(withL F y).length) 78 (RowGate orig pc i cap F a b)
    (fun _ _ _ _ _ _ => RowGate.same d)
    true (fun _ _ _ _ _ _ _ => RowGate.step_counted hc ex d ends) gate a.2.2
    (fun y hy => by have := u.left.valid y hy; have := d.leftSize; omega)
    cap (by have := d.small; omega) F [] s hp h
  have budget := batch_left_budget (F := F) u.left.distinct 65 36 78 cap
    (pairsP m a.1 b.1 a.2.2 b.2.2).length
  simp only [← Nat.add_assoc] at run
  have inv := batch_use_indices (htCtx 3 0 ends) k x m cap a.1 b.1 a.2.2 b.2.2 F
    d.distinct u.left.distinct nd
  rw [← bind_pure (useP _ _ _ _ _ _ _ _ _)]
  unfold rowsBill
  refine Amt.bind (Wk.Amt.inv run inv) (by omega) ?_
  rintro v z c calls cost ⟨⟨paid,pv,_,tail,_,gate⟩,distinct,valid,_⟩
  obtain ⟨t,exit,pt,gt,mt⟩ := row_exit hc pv
  have done := RowGate.same d gt mt gate.state
  have le : 1 ≤ 3+67*a.2.2.length+36*F.length+78*cap-c := by omega
  rw [show 3+67*a.2.2.length+36*F.length+78*cap-c =
    1+(3+67*a.2.2.length+36*F.length+78*cap-c-1) by omega]
  exact Amt.steps exit le_rfl le_rfl (Amt.pure ⟨paid.trans (min_le_left ..),pt,distinct,valid,_,done.toRowLive⟩)

theorem rows_run (hc : CodeAt im pc rowsCode) (ex : CodeAt im (pc+0xfffffffffffff6f0#64) fExit) (hp : s.pc = pc)
    (d : RowInputs orig i m cap k x n F a b) (ends : List (List Node))
    (h : BatchLeftAt (RowGate orig pc i cap F a b) s a.2.2 cap F [])
    (nd : b.2.2.Nodup) :
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F
      ((pairsP m a.1 b.1 a.2.2 b.2.2).take cap) F []) (rowsBill a cap F)
      fun t z _ _ => t.pc = pc+640 ∧ z.2.Nodup ∧ (∀ j ∈ z.2, j < z.1.length) ∧
        ∃ quota, RowLive orig pc i cap F b t quota z.1 z.2 := by
  exact (rows_run_counted hc ex hp d ends h nd).mono le_rfl (fun _ _ _ _ _ p => p.2)

def rowsSetup : List (BitVec 32) := [
  0x000a8193#32,0x00050993#32,0x000a8513#32,0x000c0613#32,0x00000893#32,
  0x08700b93#32,0x0004ed03#32,0x0184ea03#32,0x0084ea83#32,
  0x004ad313#32,0x00331313#32,0x00a30b37#32,0x006b0b33#32,
  0x001a1313#32,0x01430333#32,0x00331313#32,0x006a8ab3#32,
  0x00400fef#32,0x1b8f8f13#32,0x198f8f93#32]

shrincs_block rowLoad := symRun {} (rowsSetup.take 9) 0x1000#64 9
shrincs_block rowPtrs := symRun {} ((rowsSetup.drop 9).take 8) 0x1000#64 8
shrincs_block rowTargets := symRun {} (rowsSetup.drop 18) 0x1000#64 2

theorem row_load (hc : CodeAt im pc rowsSetup) (hp : s.pc = pc)
    (hi : i < 412) (row : s.getReg .x9 = W (stateAddr i))
    (limit : (extractWord32 (s.getMem (W (stateAddr i))) 0).toNat = cap)
    (count : countAt s (stateAddr i) = n)
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = pc+36 ∧
      RegsPreserved [.x3,.x10,.x12,.x17,.x19,.x20,.x21,.x23,.x26] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x3 = s.getReg .x21 ∧
      t.getReg .x19 = s.getReg .x10 ∧ t.getReg .x10 = s.getReg .x21 ∧
      t.getReg .x12 = s.getReg .x24 ∧ t.getReg .x17 = 0 ∧ t.getReg .x23 = 135 ∧
      t.getReg .x26 = W cap ∧ t.getReg .x20 = W n ∧ t.getReg .x21 = W eb := by
  have link : CodeAt im pc (rowsSetup.take 9) := by simpa using CodeAt.sub hc 0 9 (by decide)
  have run := symRun_reloc rowLoad rfl link s hp (by
    simp only [Result.obligs,rowLoad.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_pc0 pc 36,SymState.regsPreserved rfl s _,fun _ => rfl,
    ?_,?_,?_,?_,rfl,rfl,?_,?_,?_⟩
  all_goals simp only [SymState.toState_getReg,rowLoad.res,RegFile.get,E.eval,BinOp.eval,
    row,W,bv_ofNat_add (stateAddr i) 8,bv_ofNat_add (stateAddr i) 24]
  all_goals
    first | rw [← limit] | rw [← count,countAt] | rw [← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,W]

theorem row_ptrs (hc : CodeAt im pc rowsSetup) (hp : s.pc = pc+36)
    (count : s.getReg .x20 = W n) (ptr : s.getReg .x21 = W eb) (bound : eb < MEMORY_BYTES) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pc+68 ∧ RegsPreserved [.x6,.x21,.x22] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x22 = W (candidates eb) ∧
      t.getReg .x21 = W (eb+24*n) := by
  have run := symRun_reloc rowPtrs rfl (CodeAt.sub hc 9 8 (by decide)) s hp trivial
  refine ⟨_,run,bv_reloc_off pc 36 4128 68 rfl,SymState.regsPreserved rfl s _,fun _ => rfl,?_,?_⟩
  · refine Eq.trans ?_ (candidate_index _ ptr bound)
    simp only [SymState.toState_getReg,rowPtrs.res,RegFile.get,E.eval,BinOp.eval]
    exact BitVec.add_comm _ _
  · have sh (a : Nat) : W a <<< 3 = W (8*a) := by
      apply BitVec.eq_of_toNat_eq; simp [W,Nat.shiftLeft_eq]; omega
    have twice (a : Nat) : W a <<< 1 = W (2*a) := by
      apply BitVec.eq_of_toNat_eq; simp [W,Nat.shiftLeft_eq]; omega
    simp only [SymState.toState_getReg,rowPtrs.res,RegFile.get,E.eval,evA,evL _ 3 (by decide),
      evL _ 1 (by decide),count,ptr,twice]
    rw [show W (2*n) + W n = W (2*n+n) from bv_ofNat_add _ _,sh,W,bv_ofNat_add]
    congr 1; omega

theorem row_targets (hc : CodeAt im pc rowsSetup) (hp : s.pc = pc+68) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+80 ∧ RegsPreserved [.x30,.x31] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x30 &&& ~~~1#64 = pc+80+432 ∧
      t.getReg .x31 &&& ~~~1#64 = pc+80+400 := by
  let v := (s.setReg .x31 (s.pc+4)).setPC (pc+72)
  have hf : fetch im s = some (.base (.JAL .x31 4)) := (CodeAt.fetch_at hc 17 _ rfl s hp).trans rfl
  have step : ordinaryStep s (.base (.JAL .x31 4)) = some v := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,v,hp,BitVec.add_assoc]
    rfl
  have go : Steps im s 1 1 v := Steps.step hf step (Steps.refl _)
  have gv : RegsPreserved [.x31] s v :=
    setReg_regsPreserved (clob := [.x31]) (rd := .x31) (by decide) s (s.pc+4)
  have run := symRun_reloc rowTargets rfl (CodeAt.sub hc 18 2 (by decide)) v rfl trivial
  have g : RegsPreserved [.x30,.x31] v
      (rowTargets.res.st.toState v (rowTargets.res.pc.eval v + ((pc+72)-4096#64))) :=
    SymState.regsPreserved rfl v _
  refine ⟨_,go.trans run,bv_reloc_off pc 72 4104 80 rfl,gv.trans g (by decide) (fun _ x => x),
    fun _ => rfl,?_,?_⟩
  · change (s.pc+4+440#64) &&& ~~~1#64 = _
    rw [hp,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    have := hc.2.1
    apply bv_and_not_one_of_even
    rw [BitVec.toNat_add]; change (pc.toNat+512)%2^64%2=0; omega
  · change (s.pc+4+408#64) &&& ~~~1#64 = _
    rw [hp,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    have := hc.2.1
    apply bv_and_not_one_of_even
    rw [BitVec.toNat_add]; change (pc.toNat+480)%2^64%2=0; omega

theorem RowInputs.setup (hc : CodeAt im pc rowsSetup) (hp : orig.pc = pc)
    (d : RowInputs orig i m cap k x n F a b) :
    ∃ t, Steps im orig 20 20 t ∧ t.pc = pc+80 ∧
      BatchLeftAt (RowGate orig (pc+80) i cap F a b) t a.2.2 cap F [] := by
  obtain ⟨_,_,u⟩ := d.queued
  obtain ⟨w,load,pw,gw,mw,left,right,base,idx,side,rad,quota,count,ptr⟩ :=
    row_load hc hp u.bounds.high u.here.row d.slab.limit d.slab.count d.slab.ptr
  have bound : d3.entry i < MEMORY_BYTES := by
    have := d.geometry.2.1
    unfold MEMORY_BYTES; omega
  obtain ⟨v,ptrs,pv,gv,mv,dst,next⟩ := row_ptrs hc pw count ptr bound
  obtain ⟨t,targets,pt,gt,mt,branch,target⟩ := row_targets hc pv
  have same (j : Word) : t.getMem j = orig.getMem j := (mt j).trans ((mv j).trans (mw j))
  have g : RegsPreserved [.x6,.x21,.x22,.x30,.x31] w t := gv.trans gt (by decide) (by decide)
  refine ⟨t,(load.trans ptrs).trans targets,pt,(g _ (by decide)).trans (idx.trans u.head),
    (g _ (by decide)).trans quota,⟨(u.here.keep gw (by decide)).keep g (by decide),
    (g _ (by decide)).trans (gw _ (by decide)),(g _ (by decide)).trans (left.trans u.base),
    (g _ (by decide)).trans (right.trans u.slab),(g _ (by decide)).trans side,
    (g _ (by decide)).trans rad,branch,target,by simp,by simp,List.prefix_rfl,
    d.slab.data.move (fun _ _ _ => same _),(g _ (by decide)).trans count,
    (gt _ (by decide)).trans next,(gt _ (by decide)).trans dst,?_,fun p _ => same p⟩,
    List.suffix_refl _,(g _ (by decide)).trans (base.trans u.base),
    fun j hj => (same _).trans (d.marks j hj)⟩
  intro j hj
  exact False.elim (Nat.not_lt_zero _ hj)

def rowResult (i : Nat) := [(stateAddr i+24,stateAddr i+40)]

def publishCode : List (BitVec 32) :=
  [0x0184e303#32,0x02031313#32,0x01430333#32,0x0064bc23#32,0x0364b023#32]

def fullCount (s : MachineState) (i : Nat) :=
  (extractWord32 (s.getMem (W (stateAddr i+24))) 1).toNat

shrincs_block publishB := symRun {} publishCode 0x1000#64 5

theorem packed_counts (hn : n < 65536) (hm : m < 65536) :
    (extractWord32 ((W m <<< 32)+W n) 0).toNat = n ∧
    (extractWord32 ((W m <<< 32)+W n) 1).toNat = m := by
  simp [extractWord32,W,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem publish_counts (hc : CodeAt im pc publishCode) (hp : s.pc = pc)
    (hi : i < 412) (row : s.getReg .x9 = W (stateAddr i))
    (prefixLen : countAt s (stateAddr i) = m) (short : m < 65536)
    (count : s.getReg .x20 = W n) (small : n < 65536) (dst : s.getReg .x22 = W j) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+20 ∧ RegsPreserved [.x6] s t ∧
      MemEqOutside (rowResult i) s t ∧ countAt t (stateAddr i) = n ∧
      fullCount t i = m ∧ t.getMem (W (stateAddr i+32)) = W j := by
  have run := symRun_reloc publishB rfl hc s hp (by
    simp only [Result.obligs,publishB.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let t := publishB.res.st.toState s (publishB.res.pc.eval s + (pc-4096#64))
  have sz : (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x9+24#64)) = W m := by
    rw [row,W,bv_ofNat_add (stateAddr i) 24,← prefixLen,countAt]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord]
  have mem (p : Word) : t.getMem p =
      if p = W (stateAddr i+32) then W j else if p = W (stateAddr i+24) then
        (W m <<< 32)+W n else s.getMem p := by
    simp only [t,SymState.toState_getMem,publishB.res,memEval,Addr.eval,E.eval,evA,
      evL _ 32 (by decide),sz,count,dst]
    rw [row,W,bv_ofNat_add (stateAddr i) 32,bv_ofNat_add (stateAddr i) 24]
  have ne : W (stateAddr i+24) ≠ W (stateAddr i+32) := by
    intro eq
    have z := congrArg BitVec.toNat eq
    simp only [W,BitVec.toNat_ofNat,stateAddr] at z; omega
  refine ⟨t,run,bv_reloc_pc0 pc 20,SymState.regsPreserved rfl s _,?_,?_,?_,by rw [mem,if_pos rfl]⟩
  · intro p out
    simp only [rowResult,List.mem_singleton,forall_eq] at out
    rw [mem]
    split_ifs <;> first | rfl | (subst p; unfold W at out; rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)] at out; omega)
  · rw [countAt,mem,if_neg ne,if_pos rfl]
    exact (packed_counts small short).1
  · rw [fullCount,mem,if_neg ne,if_pos rfl]
    exact (packed_counts small short).2

def useCode := rowsSetup ++ rowsCode ++ publishCode

def useWrites (i cap : Nat) (F : List PEnt) (b : Top.Child) :=
  rowArea i cap F b ++ rowResult i

structure RowDone (orig t : MachineState) (i cap start : Nat) (F : List PEnt)
    (b : Top.Child) (es : List PEnt) (J : List Nat) : Prop where
  stack : t.getReg .x2 = orig.getReg .x2
  here : Here t i
  full : fullCount t i = F.length
  pre : F <+: es
  links : clearFrom t (d3.entry i) start F.length
  waiting : Waiting t i cap false es (loneP es J)
  mem : MemEqOutside (useWrites i cap F b) orig t

theorem RowLive.finish {base : Word} (hc : CodeAt im base publishCode) (hp : s.pc = base)
    (d : RowInputs orig i m cap k x n F a b) (h : RowLive orig pc i cap F b s remaining es J)
    (nd : J.Nodup) (valid : ∀ j ∈ J, j < es.length) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = base+20 ∧ RowDone orig t i cap n F b es J := by
  have := d.slab.len
  have := d.small
  have := h.room
  have := h.size
  obtain ⟨g,bound,_,dst,last⟩ := d.geometry
  have hi := g.high
  have lo := d.slab.lo
  have hm : MEMORY_BYTES = 2^24 := rfl
  have before : countAt s (stateAddr i) = F.length := by
    unfold countAt
    rw [(d.regions h.mem).1 _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]
    exact d.slab.count
  obtain ⟨t,run,pt,gt,mem,cnt,full,endJ⟩ :=
    publish_counts hc hp hi h.here.row before (by omega) h.count (by omega) h.dst
  have read := d.read h.mem
  have eq : Eqr s t 0x700000 0xf00000 :=
    Eqr.of_out mem (by decide) (by simp [rowResult,stateAddr]; omega)
  have old := (d.regions h.mem).2.1
  refine ⟨t,run,pt,(gt _ (by decide)).trans h.stack,h.here.keep gt (by decide),full,h.pre,
    d.fresh.move ?_,⟨?_,cnt,h.data.move ?_,?_,by omega,
      J,nd,valid,by omega,rfl,?_,endJ⟩,?_⟩
  · intro j l r
    exact (eq j (by omega) (by omega)).trans (old j l r)
  · rw [mem]; exact read.ptr
    simp only [rowResult,List.mem_singleton,forall_eq,W]
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    omega
  · rw [List.length_mapIdx]
    exact fun j l r => eq j (by omega) (by omega)
  · rw [Setup.top_bounds.1]; omega
  · exact fun j hj => (eq _ (by omega) (by omega)).trans (h.arr j hj)
  · exact fun p out => (mem p (fun _ z => out _ (List.mem_append_right _ z))).trans
      (h.mem p (fun _ z => out _ (List.mem_append_left _ z)))

theorem use_run_counted (hc : CodeAt im pc useCode) (ex : CodeAt im (pc+0xfffffffffffff740#64) fExit) (hp : s.pc = pc)
    (d : RowInputs s i m cap k x n F a b) (ends : List (List Node)) (nd : b.2.2.Nodup) :
    Amt im s (useP (htCtx 3 0 ends) k x a.1 b.1 F
      ((pairsP m a.1 b.1 a.2.2 b.2.2).take cap) F []) (20+(rowsBill a cap F+5))
      fun t z _ calls => calls ≤ cap ∧ t.pc = pc+740 ∧ RowDone s t i cap n F b z.1 z.2 := by
  have setup : CodeAt im pc rowsSetup := by
    rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 20 (by decide)
  have body : CodeAt im (pc+80) rowsCode := CodeAt.sub hc 20 160 (by decide)
  have stores : CodeAt im (pc+720) publishCode := CodeAt.sub hc 180 5 (by decide)
  obtain ⟨u,go,pu,gate⟩ := d.setup setup hp
  apply Amt.steps go le_rfl le_rfl
  rw [← bind_pure (useP _ _ _ _ _ _ _ _ _)]
  refine Amt.bind (rows_run_counted body (by rw [show pc+80+0xfffffffffffff6f0#64 = pc+0xfffffffffffff740#64 by rw [BitVec.add_assoc]; rfl]; exact ex) pu d ends gate nd) (Nat.le_add_right ..) ?_
  rintro v z c calls cost ⟨paid,pv,distinct,valid,quota,h⟩
  obtain ⟨t,save,pt,done⟩ := h.finish stores (pv.trans (BitVec.add_assoc ..)) d distinct valid
  rw [show rowsBill a cap F+5-c = 5+(rowsBill a cap F-c) by omega]
  exact Amt.steps save le_rfl le_rfl (Amt.pure ⟨paid,pt.trans (BitVec.add_assoc ..),done⟩)

/-! ### K6R/K13R: one shared keygen row-mark body and one shared left-entry load/reduce body (idea: RKursatV,
submission 0ba8e4cd, #6 and #13)
The keygen copy of the rows code calls one body (`rowArgs`, the mark loop, `jalr x0,0(x1)`) from two sites; the
shared `RowLive`/`RowGate` keep their offsets through a virtual base 172 bytes below the rows code.  K13R: the
rows and the bucket build call `leftBodyK` (`batchLeftPrepareCode ++ indexCode ++ jalr`) at the schedule's end. -/
variable {pq : Word}

section LeftBodyK
variable {image : Image}

-- (pruned leftBodyK) bucket build and the rows (idea: RKursatV, submission 0ba8e4cd, #13).

def buildGateCodeK : List (BitVec 32) := [0x05458463#32]
def buildAdvanceCodeK : List (BitVec 32) := [0x00258593#32, 0xfbdff06f#32]

shrincs_block buildGateBlockK := symRun {} buildGateCodeK 0x1000#64 1
shrincs_block buildAdvanceBlockK := symRun {} buildAdvanceCodeK 0x1000#64 2

end LeftBodyK

shrincs_block skipExitK := symRun {} [0x0700006f#32] 0x1000#64 1
shrincs_block leaveRowsK := symRun {} [0x1cc0006f#32] 0x1000#64 1

def rowsSetupK : List (BitVec 32) := rowsSetup.take 18 ++ [0x110f8f13#32,0x0f0f8f93#32]

shrincs_block rowTargetsK := symRun {} (rowsSetupK.drop 18) 0x1000#64 2

theorem RowDone.completed (h : RowDone orig t i cap n F b es J) {A : PSt} {B : PSt}
    {old : PSt} {pairs : List (Nat × Nat)}
    (hi : i < 412) (size : d3.capacity i = cap) (len : F.length ≤ cap)
    (pre : old.es <+: F) (start : old.es.length = n) :
    Completed t i old (.join es A B st pairs,F.length,loneP es J) := by
  rw [← size] at h len
  have wait := h.waiting
  exact ⟨pre.trans h.pre,pre.length_le,h.pre.length_le,len,
    by rw [if_pos hi]; exact wait.room,by rw [start]; exact h.links,false,wait⟩

def isLeaf : Tr → Bool
  | .tip _ => true
  | .join .. => false

theorem batch_entries (h : Batch s l i L) :
    EntsAt s (d3.entry i) (L.es.mapIdx (record (isLeaf l))) := by
  cases l <;> cases L
  · exact h.2.2.2.2.data
  · exact h.elim
  · exact h.elim
  · exact h.2.2.2.1.data

theorem batch_relocate (h : Batch s l i L) (il : 2 ≤ i)
    (desc : d3.top.Descriptors t ys)
    (top : EntsAt t (d3.entry i) (L.es.mapIdx (record (isLeaf l))))
    (rest : ∀ j, 2*i ≤ j → j < 824 → Eqr s t (d3.entry j) (d3.bucket 1)) :
    Batch t l i L := by
  induction l generalizing i L with
  | tip =>
    cases L with
    | join => exact h.elim
    | tip es =>
      obtain ⟨hi,cap,lo,end',read⟩ := h
      exact ⟨hi,cap,lo,end',(desc.2 i il hi).2,read.high,top,by simp⟩
  | join m n l r hl hr =>
    cases L with
    | tip => exact h.elim
    | join es A B _ _ =>
      obtain ⟨hi,cap,end',read,left,right⟩ := h
      change i < 412 at hi
      have move {j : Nat} {C : PSt} {tr : Tr} (lo : 2*i ≤ j) (x : Batch s tr j C) :
          EntsAt t (d3.entry j) (C.es.mapIdx (record (isLeaf tr))) := by
        have b : j < 824 ∧ d3.entry j+24*C.es.length ≤ d3.bucket 1 := by
          cases tr <;> cases C
          · exact ⟨x.1,x.2.2.2.1⟩
          · exact x.elim
          · exact x.elim
          · have : j < 412 := x.1
            exact ⟨by omega,x.2.2.1⟩
        apply (batch_entries x).congr
        rw [List.length_mapIdx]
        exact fun p lp up => rest j lo b.1 p lp (up.trans_le b.2)
      exact ⟨hi,cap,end',⟨(desc.2 i il (by change i < 824; omega)).2,read.high,top,by simp⟩,
        hl left (by omega) (move le_rfl left) (fun j hj => rest j (by omega)),
        hr right (by omega) (move (by omega) right) (fun j hj => rest j (by omega))⟩

theorem Waiting.from_batch (h : Waiting t i cap tl L.es J)
    (data : Batch s l i L) (p : Payload s t (d3.entry i) L.es.length) :
    Waiting t i cap (isLeaf l) L.es J := by
  apply h.retag
  intro j hj
  obtain ⟨a,b,c,_⟩ := p j (by simpa using hj)
  simp only [EntAt,Val,a,b,c]
  exact batch_entries data j hj

theorem Waiting.indices (h : Waiting s i cap tl es U) : U.Nodup ∧ U.length ≤ cap := by
  obtain ⟨J,nd,_,le,rfl,_⟩ := h.list
  exact ⟨nd.filter _,(List.length_filter_le _ _).trans le⟩

def joinedCode (leave root : BitVec 32) := indexedCode leave root ++ useCode

theorem joined_link (hc : CodeAt im pc (joinedCode leave w)) :
    CodeAt im pc (indexedCode leave w) ∧ CodeAt im (pc+1612) useCode :=
  Survive.Fold91.split_code hc

def joinWrites (i m cap start : Nat) (a b : Top.Child) :=
  [(0x1000,0x1060),(stateAddr i+24,stateAddr i+40),
   (d3.entry i+24*start,d3.entry i+48*cap),
   (candidates (d3.entry i),candidates (d3.entry i)+8*cap),
   (d3.bucket i,d3.bucket i+8*m),(d3.entry (2*i),d3.entry (2*i)+24*a.1.es.length),
   (d3.entry (2*i+1),d3.entry (2*i+1)+24*b.1.es.length),(0xf00000,0xf68000)]

def indexWrites (i m : Nat) (a b : Top.Child) :=
  arrangeWrites i m a.1.es.length b.1.es.length ++ tableArea b

theorem join_writes (d : RowInputs u i m cap k x n F a b)
    (len : n ≤ F.length)
    (smallL : a.2.1 ≤ a.1.es.length) (smallR : b.2.1 ≤ b.1.es.length)
    (pre : MemEqOutside (moreArea i m cap n a.2.1 b.2.1) orig s)
    (mid : MemEqOutside (indexWrites i m a b) s u)
    (last : MemEqOutside (useWrites i cap F b) u t) :
    MemEqOutside (joinWrites i m cap n a b) orig t := by
  intro p out
  have := d.rightSize
  have := d.slab.len
  rw [last,mid,pre]
  all_goals
    simp only [joinWrites,indexWrites,useWrites,moreArea,linksArea,rowArea,markArea,rowResult,
      tableArea,arrangeWrites,pairWrites,headPad,markPad,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at out ⊢
    omega

theorem RowInputs.frame (d : RowInputs u i m cap k x n F a b)
    (h : MemEqOutside (joinWrites i m cap n a b) orig t) :
    RowFrame d3.top orig t ∧
    ∀ j, 2*i+1 < j → j < 824 → d3.entry (2*i+1)+24*b.1.es.length ≤ d3.entry j →
      Eqr orig t (d3.entry j) (d3.bucket 1) := by
  obtain ⟨g,bound,_,dst,last⟩ := d.geometry
  have hi := g.high
  have := d.slab.lo
  have := d.room
  have := g.first
  have := g.above
  have := Setup.top_bounds.1
  have := g.sep
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j hj off ho side
    change j < 824 at hj
    apply h
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [joinWrites,stateAddr,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  · intro z lo up
    apply h
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [joinWrites,stateAddr,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  · intro j _ _ lower
    apply Eqr.of_out h (by unfold MEMORY_BYTES; omega)
    simp only [joinWrites,stateAddr,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

theorem after_right (il : 2 ≤ i)
    (fit : b.1.es.length ≤ (if 2*i+1 < 412 then 2 else 1)*d3.capacity (2*i+1))
    (lo : 2*i+1 < j) (hi : j < 824) :
    d3.entry (2*i+1)+24*b.1.es.length ≤ d3.entry j := by
  have v : d3.top.Valid := Setup.plan_valid 3 0
  have first : d3.entry (2*i+1)+24*b.1.es.length ≤ d3.entry (2*i+1+1) := by
    rw [slab_next (i := 2*i+1) (by omega) (by omega)]
    split_ifs at fit ⊢ <;> omega
  rcases eq_or_lt_of_le (show 2*i+1+1 ≤ j from lo) with e|lt
  · exact e ▸ first
  exact first.trans ((Nat.le_add_right ..).trans (WalkPlan.slab_before v (by omega) lt hi))

theorem Filled.ready (hc : CodeAt im pc (indexedCode leave w)) (sa : CodeAt im (sortSiteS (pc+800+32)) CODE_sort) (hp : s.pc = pc+704)
    (h : Filled orig s i m cap es F a b) (il : 2 ≤ i)
    (rows : Rows d3.top orig ys (.join m cap l r) i k x)
    (loc : Located 3 (.join m cap l r) i k x)
    (fit : a.1.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i))
    (smallL : a.2.1 ≤ a.1.es.length) (smallR : b.2.1 ≤ b.1.es.length)
    (room : Room (.join m cap l r)) (wl : Wf l a.1) (wr : Wf r b.1)
    (ba : Batch orig l (2*i) a.1) (bb : Batch orig r (2*i+1) b.1) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧
      c ≤ arrangeBill i m+53*b.2.2.length+7+tableBill a b F ∧ t.pc = pc+1612 ∧
      t.getReg .x2 = orig.getReg .x2 ∧ MemEqOutside (indexWrites i m a b) s t ∧
      RowInputs t i m cap k x es.length F a b ∧ Queued t i m (isLeaf l) (isLeaf r) a b := by
  obtain ⟨step,post⟩ := h.post
  obtain ⟨_,left⟩ := h.left
  obtain ⟨_,right⟩ := h.right
  obtain ⟨t,n,c,run,le,price,pt,gt,mem,index,queued⟩ :=
    h.index_tagged hc sa hp il rows fit smallL smallR room wr
      (left.from_batch ba post.keep.ldata) (right.from_batch bb post.keep.rdata)
  obtain ⟨bound,lc,rc⟩ := room
  have hi : i < 412 := rows.2.1
  have cl : d3.capacity (2*i) ≤ 10260 := rows.2.2.2.2.2.2.2.1.cap.trans_le lc.cap
  have cr : d3.capacity (2*i+1) ≤ 10260 := rows.2.2.2.2.2.2.2.2.cap.trans_le rc.cap
  refine ⟨t,n,c,run,le,price,pt,(gt _ (by decide)).trans (post.keep.regs _ (by decide)),mem,
    ⟨index,il,bound,by have := left.room; omega,by have := right.room; omega,loc.join.2.1,
      ?_,fun j hj => node_at wl hj⟩,queued⟩
  have frame := post.keep.inputs il hi
  have hdr : orig.getMem (W (stateAddr i+16)) = W (512+3*4096+x*65536+(k-1)*2^28) :=
    rows.2.2.2.2.2.2.1 (by omega)
  have := loc.1
  have := loc.2.1
  have := queued.bounds.first
  have := queued.bounds.sep
  have := queued.bounds.above
  have := Setup.top_bounds.1
  unfold W at hdr ⊢
  rw [mem,frame.row i (by change i < 824; omega) 16 (by decide) (by decide),hdr]
  · simp [packHdr0,KIND_H_HT,Nat.mod_eq_of_lt (by omega : x < 4096),
      Nat.mod_eq_of_lt (by omega : k-1 < 32)]
  · rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [arrangeWrites,pairWrites,tableArea,stateAddr,headPad,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

theorem RowDone.slabs (h : RowDone u t i cap n F b es J)
    (d : RowInputs u i m cap k x n F a b) :
    Eqr u t (d3.entry (2*i)) (d3.bucket 1) := by
  obtain ⟨g,bound,_,dst,last⟩ := d.geometry
  have := g.first
  have := g.high
  have := d.room
  have := Setup.top_bounds.1
  apply Eqr.of_out h.mem (by unfold MEMORY_BYTES; omega)
  simp only [useWrites,rowArea,markArea,rowResult,stateAddr,markPad,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  omega

theorem RowDone.batch {pairs : List (Nat × Nat)}
    (h : RowDone u t i cap n F b es J)
    (d : RowInputs u i m cap k x n F a b) (data : Queued u i m (isLeaf l) (isLeaf r) a b)
    (size : d3.capacity i = cap) (desc : d3.top.Descriptors orig ys)
    (ba : Batch orig l (2*i) a.1) (bb : Batch orig r (2*i+1) b.1)
    (fit : b.1.es.length ≤ (if 2*i+1 < 412 then 2 else 1)*d3.capacity (2*i+1))
    (mem : MemEqOutside (joinWrites i m cap n a b) orig t) :
    d3.top.Descriptors t ys ∧ Batch t (.join m cap l r) i (.join es a.1 b.1 st pairs) := by
  obtain ⟨frame,rest⟩ := d.frame mem
  have hd := frame.descriptors desc
  have same := h.slabs d
  have il := d.low
  have g := data.bounds
  have high := h.waiting.space
  have sep := g.sep
  have last := g.last
  have below (j : Nat) (lo : 2*i+1 < j) (hi : j < 824) :=
    rest j lo hi (after_right il fit lo hi)
  have left := data.left.data.congr (t := t) (by
    rw [List.length_mapIdx]; exact fun p lo hi => same p lo (by omega))
  have right := data.right.congr (t := t) (by
    rw [List.length_mapIdx]; exact fun p lo hi => same p (by omega) (by omega))
  refine ⟨hd,g.high,size,high,⟨h.waiting.ptr,?_,h.waiting.data.1,by simp⟩,
    batch_relocate ba (by omega) hd left (fun j lo => below j (by omega)),
    batch_relocate bb (by omega) hd right (fun j lo => below j (by omega))⟩
  rw [List.length_mapIdx]
  exact high.trans (by decide)

def joinBill (i m cap start st : Nat) (a b : Top.Child) :=
  77*(cap-start)+167*(a.2.1+b.2.1-st)+16 +
  (arrangeBill i m+53*b.2.2.length+7+28+3*(a.1.es.length+b.1.es.length)+12*cap) +
  (20+(3+67*a.2.2.length+36*cap+78*cap+5))

noncomputable def joinBody (c : Ctx) (m cap k x : Nat) (a b : Top.Child) (es : List PEnt)
    (st : Nat) (pairs : List (Nat × Nat)) := do
  let F ← moreP c m cap k x a.1 b.1 (a.1.es.take a.2.1) (b.1.es.take b.2.1)
    (cap+a.2.1+b.2.1) es st pairs
  let (out,indices) ← useP c k x a.1 b.1 F ((pairsP m a.1 b.1 a.2.2 b.2.2).take cap) F []
  pure (PSt.join out a.1 b.1 st pairs,F.length,loneP out indices)

theorem batchP_join (c : Ctx) (m cap k x : Nat) (l r : Tr) (es : List PEnt)
    (A B : PSt) (st : Nat) (pairs : List (Nat × Nat)) :
    batchP c (.join m cap l r) k x (.join es A B st pairs) =
      (batchP c l (k-1) (2*x) A >>= fun a =>
        batchP c r (k-1) (2*x+1) B >>= fun b =>
          joinBody c m cap k x a b es st pairs) := by
  rw [batchP]
  rfl

def downCode : List (BitVec 32) :=
  [0x00200413,0x00040937,0x19c00313,0x02647863,0x00741313,
   0x01230333,0x01836383,0x05836e03,0x01c383b3,0x00f70e37,
   0x00341313,0x01c30333,0x00733023,0x00141413,0xfcdff06f]

def upCode : List (BitVec 32) :=
  [0x00300313,0x04640c63,0x00147313,0x04030463,0x00145413,0x00040937,
   0x0ce00313,0x00647c63,0x00741313,0x01230333,0x01c36183,0x05c36203,
   0x00c0006f,0x00500193,0x00500213,0x00418ab3,0x00f70e37,0x00341313,
   0x01c30333,0x00033d03,0xe80ff06f,0x00140413,0xe40ff06f,0x00100413,
   0x00040937,0x98dff06f]

def schedule (root : BitVec 32) := downCode ++ joinedCode 0x6140006f root ++ upCode

theorem schedule_length (root : BitVec 32) : (schedule root).length = 629 := rfl

theorem schedule_link (hc : CodeAt im pc (schedule w)) :
    CodeAt im pc downCode ∧ CodeAt im (pc+60) (joinedCode 0x6140006f w) ∧
    CodeAt im (pc+2412) upCode := by
  obtain ⟨first,last⟩ := Survive.Fold91.split_code hc
  obtain ⟨a,b⟩ := Survive.Fold91.split_code first
  exact ⟨a,b,last⟩

theorem signer_jump : MatchJump (0x3964+860) (0x3428+504) 0xf68ff06f :=
  ⟨BitVec.ofInt 21 (-2200),rfl,rfl⟩

end RowsLoop

section Traversal
variable {w : BitVec 32} {a b : Top.Child} {pairs : List (Nat × Nat)}
  {base sp : Word} {v : MachineState}

def checkpoint (i : Nat) := 0xf70000+8*i

shrincs_block downFirst := symRun {} (downCode.take 1) 4096#64 1
shrincs_block downTest := symRun {} ((downCode.drop 1).take 3) 4096#64 3
shrincs_block downPtrs := symRun {} ((downCode.drop 4).take 2) 4096#64 2
shrincs_block downRead := symRun {} ((downCode.drop 6).take 6) 4096#64 6
shrincs_block downSave := symRun {} (downCode.drop 12) 4096#64 3

theorem schedule_start (hc : CodeAt im pc downCode) (hp : s.pc = pc) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+4 ∧ t.getReg .x8 = W 2 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  have link : CodeAt im pc (downCode.take 1) := by simpa using CodeAt.sub hc 0 1 (by decide)
  exact ⟨_,symRun_reloc downFirst rfl link s hp trivial,bv_reloc_pc0 pc 4,rfl,rfl,fun _ => rfl⟩

theorem schedule_test (hc : CodeAt im pc downCode) (hp : s.pc = pc+4)
    (id : s.getReg .x8 = W i) (hi : i < 824) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if i < 412 then pc+16 else pc+60) ∧
      t.getReg .x8 = W i ∧ t.getReg .x18 = 0x40000 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc downTest rfl (CodeAt.sub hc 1 3 (by decide)) s hp trivial,?_,
    id,rfl,rfl,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if !(s.getReg .x8).ult 412#64 then 4152#64 else 4108#64) + (pc+4-4096#64) = _
  have lt : (!(s.getReg .x8).ult 412#64) = true ↔ ¬ i < 412 := by
    simp [id,W,BitVec.ult]; omega
  by_cases h : i < 412
  · rw [if_neg (mt lt.mp (not_not.mpr h)),if_pos h]; exact bv_reloc_off pc 4 4108 16 rfl
  · rw [if_pos (lt.mpr h),if_neg h]; exact bv_reloc_off pc 4 4152 60 rfl

theorem child_ptr (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000) :
    (s.getReg .x8 <<< 7) + s.getReg .x18 = W (stateAddr (2*i)) := by
  rw [id,tbl,BitVec.add_comm]
  unfold W stateAddr
  rw [← bv_ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]; omega

theorem checkpoint_ptr (id : s.getReg .x8 = W i) :
    (s.getReg .x8 <<< 3) + 0xf70000#64 = W (checkpoint i) := by
  rw [id,BitVec.add_comm]
  unfold W checkpoint
  rw [← bv_ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]; omega

theorem read_length (row : s.getReg .x6 = W (stateAddr (2*i))) (e : Nat) :
    (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x6+W (64*e+24))) =
      W (countAt s (stateAddr (2*i+e))) := by
  rw [row,W,bv_ofNat_add]
  rw [show stateAddr (2*i)+(64*e+24) = stateAddr (2*i+e)+24 by unfold stateAddr; omega]
  apply BitVec.eq_of_toNat_eq
  simp [countAt,UnOp.eval,LoadKind.fromWord]

theorem descend_read (hc : CodeAt im pc downCode) (hp : s.pc = pc+16)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000) (hi : i < 412) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pc+48 ∧ t.getReg .x8 = W i ∧
      t.getReg .x6 = W (checkpoint i) ∧
      t.getReg .x7 = W (countAt s (stateAddr (2*i))+countAt s (stateAddr (2*i+1))) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  have first := symRun_reloc downPtrs rfl (CodeAt.sub hc 4 2 (by decide)) s hp trivial
  let v := downPtrs.res.st.toState s (downPtrs.res.pc.eval s + (pc+16-4096#64))
  have pv : v.pc = pc+24 := bv_reloc_off pc 16 4104 24 rfl
  have row : v.getReg .x6 = W (stateAddr (2*i)) := child_ptr id tbl
  have next := symRun_reloc downRead rfl (CodeAt.sub hc 6 6 (by decide)) v pv (by
    simp only [Result.obligs,downRead.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,first.trans next,bv_reloc_off pc 24 4120 48 rfl,id,checkpoint_ptr id,?_,rfl,fun _ => rfl⟩
  exact (congrArg₂ (· + ·) (read_length row 0) (read_length row 1)).trans (bv_ofNat_add ..)

theorem descend_run (hc : CodeAt im pc downCode) (hp : s.pc = pc+4)
    (id : s.getReg .x8 = W i) (hi : i < 412)
    (eq : countAt s (stateAddr (2*i))+countAt s (stateAddr (2*i+1)) = st) :
    ∃ t, Steps im s 14 14 t ∧ t.pc = pc+4 ∧ t.getReg .x8 = W (2*i) ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getMem (W (checkpoint i)) = W st ∧
      ∀ p, p ≠ W (checkpoint i) → t.getMem p = s.getMem p := by
  obtain ⟨v,a,pv,iv,tbl,sv,mv⟩ := schedule_test hc hp id (by omega)
  rw [if_pos hi] at pv
  obtain ⟨u,b,pu,iu,addr,val,su,mu⟩ := descend_read hc pv iv tbl hi
  simp only [countAt,mv] at val
  unfold countAt at eq
  rw [eq] at val
  have link : CodeAt im (pc+48) (downCode.drop 12) := CodeAt.sub hc 12 3 (by decide)
  have last := symRun_reloc downSave rfl link u pu (by
    simp only [Result.obligs,downSave.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr,W,checkpoint,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let t := downSave.res.st.toState u (downSave.res.pc.eval u + (pc+48-4096#64))
  have mem (p : Word) : t.getMem p = if p = W (checkpoint i) then W st else s.getMem p := by
    simp [t,SymState.toState_getMem,downSave.res,memEval,Addr.eval,E.eval,addr,val,mu,mv]
  refine ⟨t,(a.trans b).trans last,bv_reloc_off pc 48 4052 4 rfl,?_,su.trans sv,
    by rw [mem,if_pos rfl],fun p ne => by rw [mem,if_neg ne]⟩
  change u.getReg .x8 <<< 1 = _
  rw [iu]
  apply BitVec.eq_of_toNat_eq
  simp [W,Nat.shiftLeft_eq]; omega

shrincs_block upRootTest := symRun {} (upCode.take 2) 4096#64 2
shrincs_block upParity := symRun {} ((upCode.drop 2).take 2) 4096#64 2
shrincs_block upSibling := symRun {} ((upCode.drop 21).take 2) 4096#64 2
shrincs_block upRoot := symRun {} (upCode.drop 23) 4096#64 3

theorem up_test (hc : CodeAt im pc upCode) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i = 3 then pc+92 else pc+8) ∧
      t.getReg .x8 = W i ∧ t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  have link : CodeAt im pc (upCode.take 2) := by simpa using CodeAt.sub hc 0 2 (by decide)
  refine ⟨_,symRun_reloc upRootTest rfl link s hp trivial,?_,id,rfl,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x8 == 3#64 then 4188#64 else 4104#64) + (pc-4096#64) = _
  have eq : (s.getReg .x8 == 3#64) = true ↔ i = 3 := by
    simp [id,W,← BitVec.toNat_inj]; omega
  simp only [eq]
  split
  · exact bv_reloc_pc0 pc 92
  · exact bv_reloc_pc0 pc 8

theorem up_test_side (hc : CodeAt im pc upCode) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (ne : i ≠ 3) (hi : i < 824) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if i%2 = 0 then pc+84 else pc+16) ∧
      t.getReg .x8 = W i ∧ t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,iv,sv,mv⟩ := up_test hc hp id hi
  rw [if_neg ne] at pv
  refine ⟨_,run.trans (symRun_reloc upParity rfl (CodeAt.sub hc 2 2 (by decide)) v pv trivial),
    ?_,iv,sv,mv⟩
  rw [SymState.toState_pc]
  change (if (v.getReg .x8 &&& 1#64) == 0#64 then 4172#64 else 4104#64) + (pc+8-4096#64) = _
  have eq : ((v.getReg .x8 &&& 1#64) == 0#64) = true ↔ i%2 = 0 := by
    rw [iv]
    simp [W,← BitVec.toNat_inj]
  simp only [eq]
  split
  · exact bv_reloc_off pc 8 4172 84 rfl
  · exact bv_reloc_off pc 8 4104 16 rfl

theorem sibling_run (hc : CodeAt im (pc+2412) upCode) (hp : s.pc = pc+2412)
    (id : s.getReg .x8 = W (2*i)) (hi : i < 412) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = pc+4 ∧ t.getReg .x8 = W (2*i+1) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,iv,sv,mv⟩ := up_test_side hc hp id (by omega) (by omega)
  rw [if_pos (by omega)] at pv
  refine ⟨_,run.trans (symRun_reloc upSibling rfl (CodeAt.sub hc 21 2 (by decide)) v pv trivial),
    ?_,?_,sv,mv⟩
  · rw [SymState.toState_pc,BitVec.add_assoc pc 2412 _]
    exact bv_reloc_off pc 2496 1604 4 rfl
  · change v.getReg .x8 + 1#64 = _
    rw [iv]; exact bv_ofNat_add (2*i) 1

theorem root_run (hc : CodeAt im (pc+2412) upCode) (hp : s.pc = pc+2412)
    (id : s.getReg .x8 = W 3) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+860 ∧ t.getReg .x8 = 1 ∧ t.getReg .x18 = 0x40000 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,_,sv,mv⟩ := up_test hc hp id (by decide)
  rw [if_pos rfl] at pv
  refine ⟨_,run.trans (symRun_reloc upRoot rfl (CodeAt.sub hc 23 3 (by decide)) v pv trivial),
    ?_,rfl,rfl,sv,mv⟩
  rw [SymState.toState_pc,BitVec.add_assoc pc 2412 _]
  exact bv_reloc_off pc 2504 2452 860 rfl

shrincs_block upParent := symRun {} ((upCode.drop 4).take 4) 4096#64 4
shrincs_block upPtrs := symRun {} ((upCode.drop 8).take 2) 4096#64 2
shrincs_block upRead := symRun {} ((upCode.drop 10).take 3) 4096#64 3
shrincs_block upFive := symRun {} ((upCode.drop 13).take 2) 4096#64 2
shrincs_block upSum := symRun {} ((upCode.drop 15).take 4) 4096#64 4
shrincs_block upRestore := symRun {} ((upCode.drop 19).take 2) 4096#64 2

theorem parent_run (hc : CodeAt im pc upCode) (hp : s.pc = pc)
    (id : s.getReg .x8 = W (2*i+1)) (il : 2 ≤ i) (hi : i < 412) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = (if i < 206 then pc+32 else pc+52) ∧
      t.getReg .x8 = W i ∧ t.getReg .x18 = 0x40000 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,iv,sv,mv⟩ := up_test_side hc hp id (by omega) (by omega)
  rw [if_neg (by omega)] at pv
  have shift : v.getReg .x8 >>> 1 = W i := by
    rw [iv]
    apply BitVec.eq_of_toNat_eq
    simp [W,Nat.shiftRight_eq_div_pow]; omega
  refine ⟨_,run.trans (symRun_reloc upParent rfl (CodeAt.sub hc 4 4 (by decide)) v pv trivial),
    ?_,shift,rfl,sv,mv⟩
  rw [SymState.toState_pc]
  change (if !(v.getReg .x8 >>> 1).ult 206#64 then 4132#64 else 4112#64) + (pc+16-4096#64) = _
  have lt : (!(v.getReg .x8 >>> 1).ult 206#64) = true ↔ ¬ i < 206 := by
    simp [shift,W,BitVec.ult]; omega
  by_cases h : i < 206
  · rw [if_neg (mt lt.mp (not_not.mpr h)),if_pos h]; exact bv_reloc_off pc 16 4112 32 rfl
  · rw [if_pos (lt.mpr h),if_neg h]; exact bv_reloc_off pc 16 4132 52 rfl

def prefixCount (s : MachineState) (i : Nat) := if i < 412 then fullCount s i else 5

theorem read_prefix (row : s.getReg .x6 = W (stateAddr (2*i))) (e : Nat) :
    (UnOp.ld LoadKind.wu 4).eval (s.getMem (s.getReg .x6+W (64*e+24))) =
      W (fullCount s (2*i+e)) := by
  rw [row,W,bv_ofNat_add]
  rw [show stateAddr (2*i)+(64*e+24) = stateAddr (2*i+e)+24 by unfold stateAddr; omega]
  apply BitVec.eq_of_toNat_eq
  simp [fullCount,UnOp.eval,LoadKind.fromWord,W]

theorem read_both (hc : CodeAt im pc upCode)
    (hp : s.pc = if i < 206 then pc+32 else pc+52) (id : s.getReg .x8 = W i)
    (tbl : s.getReg .x18 = 0x40000) (hi : i < 412) :
    ∃ t n, Steps im s n n t ∧ n ≤ 5 ∧ t.pc = pc+60 ∧ t.getReg .x8 = W i ∧
      t.getReg .x3 = W (prefixCount s (2*i)) ∧ t.getReg .x4 = W (prefixCount s (2*i+1)) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  by_cases small : i < 206
  · rw [if_pos small] at hp
    have first := symRun_reloc upPtrs rfl (CodeAt.sub hc 8 2 (by decide)) s hp trivial
    let v := upPtrs.res.st.toState s (upPtrs.res.pc.eval s + (pc+32-4096#64))
    have pv : v.pc = pc+40 := bv_reloc_off pc 32 4104 40 rfl
    have row : v.getReg .x6 = W (stateAddr (2*i)) := child_ptr id tbl
    have next := symRun_reloc upRead rfl (CodeAt.sub hc 10 3 (by decide)) v pv (by
      simp only [Result.obligs,upRead.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
        accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
        BitVec.toNat_ofNat]
      omega)
    simp only [prefixCount,if_pos (by omega : 2*i < 412),if_pos (by omega : 2*i+1 < 412)]
    exact ⟨_,_,first.trans next,le_rfl,bv_reloc_off pc 40 4116 60 rfl,id,read_prefix row 0,
      read_prefix row 1,rfl,fun _ => rfl⟩
  · rw [if_neg small] at hp
    simp only [prefixCount,if_neg (by omega : ¬2*i < 412),if_neg (by omega : ¬2*i+1 < 412)]
    exact ⟨_,_,symRun_reloc upFive rfl (CodeAt.sub hc 13 2 (by decide)) s hp trivial,
      by decide,bv_reloc_off pc 52 4104 60 rfl,id,rfl,rfl,rfl,fun _ => rfl⟩

theorem ascend_run (hc : CodeAt im (pc+2412) upCode) (hp : s.pc = pc+2412)
    (id : s.getReg .x8 = W (2*i+1)) (il : 2 ≤ i) (hi : i < 412)
    (saved : s.getMem (W (checkpoint i)) = W st)
    (lft : prefixCount s (2*i) = nl) (rgt : prefixCount s (2*i+1) = nr) :
    ∃ t n, Steps im s n n t ∧ n ≤ 19 ∧ t.pc = pc+60 ∧ t.getReg .x8 = W i ∧
      t.getReg .x26 = W st ∧ t.getReg .x21 = W (nl+nr) ∧
      t.getReg .x3 = W nl ∧ t.getReg .x4 = W nr ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,a,pv,iv,tbl,sv,mv⟩ := parent_run hc hp id il hi
  obtain ⟨u,n,b,le,pu,iu,left,right,su,mu⟩ := read_both hc pv iv tbl hi
  have eq (j : Nat) : prefixCount v j = prefixCount s j := by simp only [prefixCount,fullCount,mv]
  rw [eq,lft] at left
  rw [eq,rgt] at right
  have sum := symRun_reloc upSum rfl (CodeAt.sub hc 15 4 (by decide)) u pu trivial
  let z := upSum.res.st.toState u (upSum.res.pc.eval u + (pc+2412+60-4096#64))
  have pz : z.pc = pc+2412+76 := bv_reloc_off (pc+2412) 60 4112 76 rfl
  have addr : z.getReg .x6 = W (checkpoint i) := checkpoint_ptr iu
  have last := symRun_reloc upRestore rfl (CodeAt.sub hc 19 2 (by decide)) z pz (by
    simp only [Result.obligs,upRestore.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr,W,checkpoint,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,_,((a.trans b).trans sum).trans last,by change 8+n+4+2 ≤ 19; omega,?_,iu,?_,
    (congrArg₂ (· + ·) left right).trans (bv_ofNat_add ..),left,right,su.trans sv,
    fun p => (mu p).trans (mv p)⟩
  · rw [SymState.toState_pc,BitVec.add_assoc pc 2412 _]
    exact bv_reloc_off pc 2488 1668 60 rfl
  · simp only [SymState.toState_getReg,upRestore.res,RegFile.get,E.eval]
    rw [addr]
    exact (mu _).trans ((mv _).trans saved)

shrincs_block tipJump := symRun {} [0x6140006f#32] 4096#64 1

theorem tip_leave (hc : CodeAt im pc (joinedCode 0x6140006f w))
    (hp : s.pc = pc+788) (id : s.getReg .x8 = W i) (il : 412 ≤ i) (hi : i < 824) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+2352 ∧ t.getReg .x8 = W i ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨v,run,pv,gv,mv⟩ := child_route (indexed_link (joined_link hc).1).1 hp id hi
  rw [if_neg (by omega)] at pv
  have link : CodeAt im (pc+796) [0x6140006f#32] := CodeAt.sub hc 199 1 (by change _ ≤ 588; decide)
  exact ⟨_,run.trans (symRun_reloc tipJump rfl link v pv trivial),bv_reloc_off pc 796 5652 2352 rfl,
    (gv _ (by decide)).trans id,gv .x2 (by decide),mv⟩

def slots (i : Nat) := (if i < 412 then 2 else 1)*d3.capacity i

theorem slot_before (il : 2 ≤ i) (lt : i < j) (hi : j < 824) :
    d3.entry i + 24*slots i ≤ d3.entry j := by
  have v : d3.top.Valid := Setup.plan_valid 3 0
  have step : d3.entry i + 24*slots i = d3.entry (i+1) := by
    rw [slab_next il (by omega),slots]; split <;> omega
  rw [step]
  rcases eq_or_lt_of_le (show i+1 ≤ j from lt) with e|h
  · rw [e]
  exact (Nat.le_add_right ..).trans (WalkPlan.slab_before v (by omega) h hi)

theorem bucket_before (il : 2 ≤ i) (lt : i < j) (hi : j < 412) :
    d3.bucket i + 8*d3.modulus i ≤ d3.bucket j := by
  have v : d3.top.Valid := Setup.plan_valid 3 0
  have step (k : Nat) (kl : 2 ≤ k) (kh : k+1 < 412) :
      d3.bucket k + 8*d3.modulus k ≤ d3.bucket (k+1) := by
    have h := (v.2 k (by omega) (by change k < 412; omega)).2.2.2
    rw [if_neg (by change k ≠ 411; omega)] at h
    exact h
  induction j, lt using Nat.le_induction with
  | base => exact step i il hi
  | succ k le ih => exact (ih (by omega)).trans ((Nat.le_add_right ..).trans (step k (by omega) hi))

structure Span (i : Nat) : Prop where
  low : 2 ≤ i
  high : i < 824
  lo : 0x700000 ≤ d3.entry i
  size : d3.capacity i ≤ slots i
  endAt : d3.entry i+24*slots i ≤ 0x98ec00
  dst : 0xdb0000 ≤ candidates (d3.entry i)
  last : candidates (d3.entry i)+8*d3.capacity i ≤ 0xf00000
  bucket : i < 412 → 0x98ec00 ≤ d3.bucket i ∧ d3.bucket i+8*d3.modulus i ≤ 0xdad2a0

theorem span_of (il : 2 ≤ i) (hi : i < 824) : Span i := by
  have v : d3.top.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry i := (v.1 i il hi).2.1
  have size : d3.capacity i ≤ slots i := by unfold slots; split <;> omega
  have room : d3.entry i+24*d3.capacity i ≤ 0x98ec00 :=
    (WalkPlan.entry_room v il hi).trans_eq Setup.top_bounds.1
  have c := candidates_space lo room
  refine ⟨il,hi,lo,size,?_,c.2.1,c.2.2,fun h => ?_⟩
  · by_cases h : i < 412
    · have a := slot_before (j := i+1) il (by omega) (by omega)
      have b : d3.entry (i+1)+24*d3.capacity (i+1) ≤ 0x98ec00 :=
        (WalkPlan.entry_room v (by omega) (by change i+1 < 824; omega)).trans_eq Setup.top_bounds.1
      omega
    · simpa only [slots,if_neg h,one_mul] using room
  · have b := WalkPlan.bucket_room v (i := i) (by omega) h
    exact ⟨Setup.top_bounds.1.symm.trans_le b.1,b.2⟩

def owns (i z : Nat) :=
  (stateAddr i+24 ≤ z ∧ z < stateAddr i+40) ∨
  (d3.entry i ≤ z ∧ z < d3.entry i+24*slots i) ∨
  (i < 412 ∧ d3.bucket i ≤ z ∧ z < d3.bucket i+8*d3.modulus i) ∨
  (candidates (d3.entry i) ≤ z ∧ z < candidates (d3.entry i)+8*d3.capacity i) ∨
  z = checkpoint i

def sharedArea (z : Nat) := (0x1000 ≤ z ∧ z < 0x1060) ∨ (0xf00000 ≤ z ∧ z < 0xf68000)

variable {z : Nat}

theorem Span.limits (a : Span i) (h : owns i z) :
    ((0x40000 ≤ z ∧ z < 0x50000) ∨ (0x700000 ≤ z ∧ z < 0xf00000) ∨
      (0xf70000 ≤ z ∧ z < 0xf72000)) ∧ ¬sharedArea z := by
  have := a.lo
  have := a.high
  have := a.endAt
  have := a.dst
  have := a.last
  unfold sharedArea
  rcases h with h|h|h|h|h
  · unfold stateAddr at h; omega
  · omega
  · have := a.bucket h.1; omega
  · omega
  · unfold checkpoint at h; omega

theorem Span.unique (a : Span i) (b : Span j) (hi : owns i z) (hj : owns j z) : i = j := by
  suffices ∀ i j, Span i → Span j → i < j → owns i z → owns j z → False by
    rcases lt_trichotomy i j with h|h|h
    · exact (this i j a b h hi hj).elim
    · exact h
    · exact (this j i b a h hj hi).elim
  intro i j a b lt x y
  have sep := slot_before a.low lt b.high
  have c := candidates_before sep
  have d : j < 412 → d3.bucket i+8*d3.modulus i ≤ d3.bucket j := bucket_before a.low lt
  have := a.size
  obtain ⟨_,_,_,_,_,_,_,ba⟩ := a
  obtain ⟨_,_,_,_,_,_,_,bb⟩ := b
  rcases x with x|x|x|x|x <;> rcases y with y|y|y|y|y <;>
    (try simp only [stateAddr,checkpoint] at x y) <;>
    try have := ba x.1
  all_goals try have := bb y.1
  all_goals try have := d y.1
  all_goals omega

def Touch (i n z : Nat) := sharedArea z ∨
  ∃ j, Span j ∧ Sub i j ∧ owns j z ∧
    (j = i → z < d3.entry i ∨ d3.entry i+24*n ≤ z)

structure Foot (i n : Nat) (s t : MachineState) : Prop where
  stack : t.getReg .x2 = s.getReg .x2
  mem : ∀ p : Word, ¬Touch i n p.toNat → t.getMem p = s.getMem p

theorem Foot.same (sp : t.getReg .x2 = s.getReg .x2) (mem : ∀ p, t.getMem p = s.getMem p) :
    Foot i n s t := ⟨sp,fun p _ => mem p⟩

theorem Foot.trans (a : Foot i n s t) (b : Foot i n t u) : Foot i n s u :=
  ⟨b.stack.trans a.stack,fun p h => (b.mem p h).trans (a.mem p h)⟩

theorem Foot.up {e : Nat} (h : Foot (2*i+e) n s t) (il : 1 ≤ i) (he : e < 2) :
    Foot i j s t := by
  refine ⟨h.stack,fun p out => h.mem p (fun touch => out ?_)⟩
  rcases touch with a|⟨k,ak,sub,own,_⟩
  · exact Or.inl a
  exact Or.inr ⟨k,ak,sub.upZ he,own,by have := sub.geZ; omega⟩

theorem Touch.limits (h : Touch i n z) :
    (0x1000 ≤ z ∧ z < 0x1060) ∨ (0x40000 ≤ z ∧ z < 0x50000) ∨ (0x700000 ≤ z ∧ z < 0xfa0000) := by
  rcases h with h|⟨j,a,_,own,_⟩
  · unfold sharedArea at h; omega
  · have := (a.limits own).1; omega

theorem Foot.out (h : Foot i n s t) : MemEqOutside writes s t := by
  intro p out
  apply h.mem
  intro e
  have := e.limits
  simp [writes] at out
  omega

theorem Foot.rows (h : Foot i n s t) : RowFrame d3.top s t := by
  constructor
  · intro j hi off ho side
    change j < 824 at hi
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    rintro (a|⟨k,b,_,own,_⟩)
    · unfold sharedArea stateAddr at a; omega
    · have low := b.lo
      have dst := b.dst
      unfold owns stateAddr at own
      rcases own with h|h|h|h|h
      · omega
      · omega
      · have := b.bucket h.1; omega
      · omega
      · unfold checkpoint at h; omega
  · intro z lo hi
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    intro a; have := a.limits; omega

theorem Foot.keep (h : Foot i n s t) (a : Span j) (sub : ¬Sub i j)
    (own : owns j z) : t.getMem (W z) = s.getMem (W z) := by
  have bound := a.limits own
  apply h.mem
  rw [W,bv_ofNat_toNat_of_lt (by omega)]
  rintro (temp|⟨k,b,desc,other,_⟩)
  · exact bound.2 temp
  · exact sub ((b.unique a other own) ▸ desc)

theorem Foot.original (h : Foot i n s t) (a : Span i) (size : n ≤ slots i) :
    Eqr s t (d3.entry i) (d3.entry i+24*n) := by
  intro z lo hi
  have own : owns i z := Or.inr (Or.inl ⟨lo,by omega⟩)
  have bound := a.limits own
  apply h.mem
  rw [bv_ofNat_toNat_of_lt (by omega)]
  rintro (temp|⟨k,b,_,other,rest⟩)
  · exact bound.2 temp
  · have := rest (b.unique a other own); omega

theorem Foot.saved (h : Foot i n s t) (a : Span j) (sub : ¬Sub i j) :
    t.getMem (W (checkpoint j)) = s.getMem (W (checkpoint j)) :=
  h.keep a sub (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

theorem Foot.before (h : Foot i n s t) (a : Span j) (sub : ¬Sub i j) {len : Nat}
    (size : len ≤ slots j) : Eqr s t (d3.entry j) (d3.entry j+24*len) :=
  fun _ lo hi => h.keep a sub (Or.inr (Or.inl ⟨lo,by omega⟩))

theorem Foot.header (h : Foot i n s t) (a : Span j) (sub : ¬Sub i j) :
    Eqr s t (stateAddr j+24) (stateAddr j+40) :=
  fun _ lo hi => h.keep a sub (Or.inl ⟨lo,hi⟩)

theorem Foot.store (a : Span i) (size : n ≤ slots i) (sp : t.getReg .x2 = s.getReg .x2)
    (mem : ∀ p, p ≠ W (checkpoint i) → t.getMem p = s.getMem p) :
    Foot i n s t := by
  refine ⟨sp,fun p out => mem p ?_⟩
  rintro rfl
  have := a.high
  have := a.endAt
  rw [W,bv_ofNat_toNat_of_lt (by unfold checkpoint; omega)] at out
  exact out (Or.inr ⟨i,a,Sub.reflZ _,Or.inr (Or.inr (Or.inr (Or.inr rfl))),
    by unfold checkpoint; omega⟩)

theorem Foot.ofTip (a : Span i) (cap5 : d3.capacity i = 5) (size : n ≤ 5)
    (sp : t.getReg .x2 = s.getReg .x2) (mem : MemEqOutside (tipWrites i n) s t) :
    Foot i n s t := by
  refine ⟨sp,fun p out => mem p ?_⟩
  have := a.lo
  have := a.high
  have := a.dst
  have := a.size
  have := a.endAt
  have local' : ¬(owns i p.toNat ∧ (p.toNat < d3.entry i ∨ d3.entry i+24*n ≤ p.toNat)) :=
    fun h => out (Or.inr ⟨i,a,Sub.reflZ _,h.1,fun _ => h.2⟩)
  have work : ¬sharedArea p.toNat := fun h => out (Or.inl h)
  simp only [tipWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  unfold sharedArea at work
  unfold owns at local'
  unfold stateAddr at *
  omega

theorem Foot.join (a : Span i) (hi : i < 412) (size : n ≤ cap)
    (eq : d3.capacity i = cap) (modulus : d3.modulus i = m) {A B : Top.Child}
    (la : A.1.es.length ≤ slots (2*i)) (rb : B.1.es.length ≤ slots (2*i+1))
    (sp : t.getReg .x2 = s.getReg .x2) (mem : MemEqOutside (joinWrites i m cap n A B) s t) :
    Foot i n s t := by
  refine ⟨sp,fun p out => mem p ?_⟩
  have il := a.low
  have loc : ¬(owns i p.toNat ∧ (p.toNat < d3.entry i ∨ d3.entry i+24*n ≤ p.toNat)) :=
    fun h => out (Or.inr ⟨i,a,Sub.reflZ _,h.1,fun _ => h.2⟩)
  have sub (e : Nat) (he : e < 2) (len : Nat) (le : len ≤ slots (2*i+e)) :
      p.toNat < d3.entry (2*i+e) ∨ d3.entry (2*i+e)+24*len ≤ p.toNat := by
    by_contra! h
    exact out (Or.inr ⟨_,span_of (by omega : 2 ≤ 2*i+e) (by omega),(Sub.reflZ _).upZ he,
      Or.inr (Or.inl ⟨h.1,by omega⟩),by omega⟩)
  have left := sub 0 (by decide) _ la
  rw [Nat.add_zero] at left
  have right := sub 1 (by decide) _ rb
  have work : ¬sharedArea p.toNat := fun h => out (Or.inl h)
  have := a.lo
  have := a.endAt
  have := a.dst
  have := a.bucket hi
  have span : slots i = 2*cap := by rw [slots,if_pos hi,eq]
  simp only [joinWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  unfold sharedArea at work
  unfold owns at loc
  unfold stateAddr at *
  omega

def StableNode (i : Nat) (s t : MachineState) :=
  ∀ z, owns i z → z ≠ checkpoint i → t.getMem (W z) = s.getMem (W z)

theorem StableNode.trans (a : StableNode i s t) (b : StableNode i t u) : StableNode i s u :=
  fun z hz ne => (b z hz ne).trans (a z hz ne)

theorem StableNode.store (a : Span i)
    (mem : ∀ p, p ≠ W (checkpoint i) → t.getMem p = s.getMem p) :
    StableNode i s t := by
  intro z own ne
  have := a.limits own
  have := a.high
  apply mem
  intro e
  apply ne
  have eq := congrArg BitVec.toNat e
  simp only [W,BitVec.toNat_ofNat,checkpoint] at eq ⊢
  omega

theorem Foot.stable (h : Foot i n s t) (a : Span j) (sub : ¬Sub i j) :
    StableNode j s t := fun _ own _ => h.keep a sub own

theorem StableNode.header (h : StableNode i s t) (a : Span i) :
    Eqr s t (stateAddr i+24) (stateAddr i+40) := by
  have := a.high
  exact fun z lo hi => h z (Or.inl ⟨lo,hi⟩) (by unfold stateAddr at hi; unfold checkpoint; omega)

theorem StableNode.entries (h : StableNode i s t) (a : Span i) (size : n ≤ slots i) :
    Eqr s t (d3.entry i) (d3.entry i+24*n) := by
  have := a.endAt
  exact fun z lo hi => h z (Or.inr (Or.inl ⟨lo,by omega⟩)) (by unfold checkpoint; omega)

theorem StableNode.pending (h : StableNode i s t) (a : Span i)
    (cur : Cursor d3 s i st pairs) (valid : ∀ p ∈ pairs, p.1 < L.es.length ∧ p.2 < R.es.length)
    (left : Eqr s t (d3.entry (2*i)) (d3.entry (2*i)+24*L.es.length))
    (right : Eqr s t (d3.entry (2*i+1)) (d3.entry (2*i+1)+24*R.es.length)) :
    Cursor d3 t i st pairs := by
  obtain ⟨sel,xs,hd,ch,eq⟩ := cur
  refine ⟨by rw [h.header a _ (by omega) (by omega),sel],xs,
    by rw [h.header a _ (by omega) (by omega),hd],Chain.congr ?_ ch,eq⟩
  intro j hj
  rw [eq] at valid
  have v := valid _ (List.mem_map_of_mem (f := fun k =>
    if (st+1)%2 = 0 then ((st-1)/2,k) else (k,(st-1)/2)) hj)
  rcases Nat.mod_two_eq_zero_or_one st with e|e
  · rw [e,Nat.add_zero]
    rw [if_neg (by omega)] at v
    exact fld_congr left v.1
  · rw [e]
    rw [if_pos (by omega)] at v
    exact fld_congr right v.2

theorem StableNode.children (h : StableNode i s t) (a : Span i) (hi : i < 412)
    (md : d3.modulus i = m) (q : Packed.Children d3 s i m L R)
    (lc : L.es.length ≤ slots (2*i)) (rc : R.es.length ≤ slots (2*i+1))
    (left : Eqr s t (d3.entry (2*i)) (d3.entry (2*i)+24*L.es.length))
    (right : Eqr s t (d3.entry (2*i+1)) (d3.entry (2*i+1)+24*R.es.length)) :
    Packed.Children d3 t i m L R := by
  subst m
  have il := a.low
  have ba := ((show d3.top.Valid from Setup.plan_valid 3 0).2 i (by omega) hi).1
  have := a.bucket hi
  have := (span_of (by omega : 2 ≤ 2*i) (by omega)).endAt
  have := (span_of (by omega : 2 ≤ 2*i+1) (by omega)).endAt
  have bkt : Eqr s t (d3.bucket i) (d3.bucket i+8*d3.modulus i) :=
    fun z lo up => h z (Or.inr (Or.inr (Or.inl ⟨hi,lo,up⟩))) (by unfold checkpoint; omega)
  have bound : MEMORY_BYTES = 2^24 := rfl
  refine ⟨q.1.stage ba (by omega) (by decide) (by omega) ?_,
          q.2.stage ba (by omega) (by decide) (by omega) ?_⟩
  · rintro z (⟨lo,up⟩|⟨lo,up⟩)
    · exact left z lo up
    · exact bkt z lo up
  · rintro z (⟨lo,up⟩|⟨lo,up⟩)
    · exact right z lo up
    · exact bkt z lo up

def Intact (i : Nat) (s t : MachineState) := ∀ j, Span j → Sub i j → StableNode j s t

theorem Intact.up {e : Nat} (h : Intact i s t) (he : e < 2) : Intact (2*i+e) s t :=
  fun j a sub => h j a (sub.upZ he)

theorem Intact.trans (a : Intact i s t) (b : Intact i t u) : Intact i s u :=
  fun j bnd sub => (a j bnd sub).trans (b j bnd sub)

theorem intact_same (mem : ∀ p, t.getMem p = s.getMem p) : Intact i s t :=
  fun _ _ _ _ _ _ => mem _

theorem Foot.other (h : Foot i n s t) (sep : ∀ j, Sub i j → Sub k j → False) :
    Intact k s t := fun j a sub => h.stable a fun e => sep j e sub

theorem lazy_size (rows : Rows d3.top s ys l i k x) (ev : Even l L) :
    L.es.length ≤ slots i := by
  have h : L.es.length ≤ l.cap := by
    cases l <;> cases L
    · exact ev
    · exact ev.elim
    · exact ev.elim
    · exact ev.1
  have : d3.capacity i = l.cap := rows.cap
  unfold slots; split <;> omega

theorem restored_count (h : Restored d3.top s l i L) : countAt s (stateAddr i) = L.es.length := by
  cases l <;> cases L
  · exact h.1
  · exact h.elim
  · exact h.elim
  · exact h.1

theorem Intact.restore (h : Intact i s t) (il : 2 ≤ i)
    (rows : Rows d3.top s ys l i k x) (data : Restored d3.top s l i L)
    (ev : Even l L) (wf : Wf l L) : Restored d3.top t l i L := by
  induction l generalizing i L k x with
  | tip cap =>
    cases L with
    | join => exact data.elim
    | tip es =>
      have a := span_of il rows.2.1
      have g := h i a (Sub.reflZ i)
      refine ⟨?_,data.2.move ?_⟩
      · unfold countAt; rw [g.header a _ (by omega) (by omega)]; exact data.1
      · rw [List.length_mapIdx]; exact g.entries a (lazy_size rows ev)
  | join m n l r hl hr =>
    cases L with
    | tip => exact data.elim
    | join es A B st ps =>
      have hi : i < 412 := rows.2.1
      have a := span_of il (by omega)
      have g := h i a (Sub.reflZ i)
      obtain ⟨_,_,_,md,_,_,_,rl,rr⟩ := (show Rows d3.top s ys (.join m n l r) i k x from rows)
      have u : Intact (2*i) s t := h.up (e := 0) (by decide)
      have v : Intact (2*i+1) s t := h.up (by decide)
      have lc := lazy_size rl ev.2.2.2.1
      have rc := lazy_size rr ev.2.2.2.2
      have le := (u _ (span_of (by omega) (by omega)) (Sub.reflZ _)).entries (span_of (by omega) (by omega)) lc
      have re := (v _ (span_of (by omega) (by omega)) (Sub.reflZ _)).entries (span_of (by omega) (by omega)) rc
      obtain ⟨cnt,marked,cur,q,left,right⟩ := data
      refine ⟨?_,marked.move ?_,g.pending a cur (L := A) (R := B) wf.2.1 le re,
        g.children a hi md q lc rc le re,hl u (by omega) rl left ev.2.2.2.1 wf.2.2.1,
        hr v (by omega) rr right ev.2.2.2.2 wf.2.2.2⟩
      · unfold countAt; rw [g.header a _ (by omega) (by omega)]; exact cnt
      · rw [List.length_mapIdx]; exact g.entries a (lazy_size rows ev)

theorem Intact.completed (h : Intact i s t) (span : Span i)
    (desc : d3.top.Descriptors t ys) (c : Completed s i L a) :
    Completed t i L a := by
  have g := h _ span (Sub.reflZ i)
  have old := g.header span
  have size : a.1.es.length ≤ slots i := c.fit
  have same := g.entries span size
  refine ⟨c.pre,c.lower,c.upper,c.small,c.fit,
    c.links.move (g.entries span (c.upper.trans size)),?_⟩
  obtain ⟨tip,v⟩ := c.waiting
  obtain ⟨J,nd,ok,le,eq,src,last⟩ := v.list
  refine ⟨tip,(desc.2 i span.low span.high).2,?_,v.data.move (by rwa [List.length_mapIdx]),
    v.space,v.room,J,nd,ok,le,eq,?_,?_⟩
  · unfold countAt; rw [old _ (by omega) (by omega)]; exact v.count
  · intro j hj
    have := span.last
    exact (g _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))))
      (by unfold checkpoint; omega)).trans (src j hj)
  · unfold W; rw [old _ (by omega) (by omega)]; exact last

def Sized : Nat → PSt → Prop
  | i, .tip es => es.length ≤ slots i
  | i, .join es A B _ _ => es.length ≤ slots i ∧ Sized (2*i) A ∧ Sized (2*i+1) B

theorem node_move {tip : Bool} (h : Intact i s t) (desc : d3.top.Descriptors t ys)
    (a : Span i) (le : es.length ≤ slots i)
    (read : ListAt d3.top false s i (es.mapIdx (record tip))) :
    ListAt d3.top false t i (es.mapIdx (record tip)) :=
  ⟨(desc.2 i a.low a.high).2,read.high,read.data.congr
    (by rw [List.length_mapIdx]; exact (h i a (Sub.reflZ i)).entries a le),by simp⟩

theorem Intact.batch (h : Intact i s t) (il : 2 ≤ i)
    (desc : d3.top.Descriptors t ys) (sz : Sized i L) (data : Batch s l i L) : Batch t l i L := by
  induction l generalizing i L with
  | tip cap =>
    cases L with
    | join => exact data.elim
    | tip es =>
      obtain ⟨hi,eq,lo,room,read⟩ := data
      exact ⟨hi,eq,lo,room,node_move h desc (span_of il hi) sz read⟩
  | join m cap l r hl hr =>
    cases L with
    | tip => exact data.elim
    | join es A B st ps =>
      obtain ⟨hi,eq,room,read,left,right⟩ := data
      change i < 412 at hi
      exact ⟨hi,eq,room,node_move h desc (span_of il (by omega)) sz.1 read,
        hl (h.up (e := 0) (by decide)) (by omega) sz.2.1 left,
        hr (h.up (by decide)) (by omega) sz.2.2 right⟩

def reserve (l : Tr) := 2*SFit.sortCost (2*l.cap)+300*l.cap

def traverseBill (l : Tr) (L : PSt) :=
  960*l.hardAt+(SFit.sortTree true l-SFit.sortTree false l)+1000*nodes l-192*tot L-reserve l

theorem sort_delta (l : Tr) :
    SFit.sortTree false l + 2*SFit.sortCost (2*l.cap) ≤ SFit.sortTree true l := by
  induction l <;> simp only [SFit.sortTree,SFit.sortNode,Tr.cap,if_true,Bool.false_eq_true,if_false] <;> omega

theorem traverse_exact (ev : Even l L) :
    traverseBill l L + reserve l + 192*tot L + SFit.sortTree false l =
      960*l.hardAt+SFit.sortTree true l+1000*nodes l := by
  have := Top.tot_hard ev
  have := sort_delta l
  have : l.cap ≤ l.hardAt := by cases l <;> simp only [Tr.hardAt,Tr.cap] <;> omega
  unfold traverseBill reserve
  omega

theorem inner_modulus (il : 2 ≤ i) (hi : i < 412) : d3.modulus i ≤ 256 := by
  have pos : 1 ≤ i.log2 := Nat.le_log2 (by omega) |>.mpr il
  have small : i.log2 < 9 := (Nat.log2_lt (by omega)).mpr (by omega)
  have bound : mMod 3 (i.log2+1) ≤ 256 := by
    generalize i.log2 = d at *
    interval_cases d <;> decide
  change TopE.modulus 3 i.log2 i ≤ 256
  unfold TopE.modulus
  rw [if_neg (by decide : ¬4 ≤ 3)]
  split_ifs <;> first | exact bound | decide

theorem Completed.length (c : Completed s i L a) : a.2.2.length ≤ d3.capacity i := by
  obtain ⟨_,v⟩ := c.waiting
  obtain ⟨J,_,_,le,eq,_⟩ := v.list
  rw [eq,loneP]
  exact (List.length_filter_le ..).trans le

theorem join_price (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m)
    (lc : d3.capacity (2*i) = l.cap) (rc : d3.capacity (2*i+1) = r.cap)
    (ca : Completed s (2*i) L a) (cb : Completed s (2*i+1) R b)
    (ev : Even (.join m cap l r) (.join es L R st pairs)) :
    14 + (traverseBill l L + (6 + (traverseBill r R +
      (19+joinBill i m cap es.length st a b)))) ≤
        traverseBill (.join m cap l r) (.join es L R st pairs) := by
  have maxm := inner_modulus il hi
  have la := ca.length
  have lb := cb.length
  have sa := ca.small
  have sb := cb.small
  have al := ca.fit
  have bl := cb.fit
  have le : es.length ≤ cap := ev.1
  have ha := traverse_exact ev.2.2.2.1
  have hb := traverse_exact ev.2.2.2.2
  have h := traverse_exact ev
  simp only [reserve,Tr.cap,SFit.sortTree,SFit.sortNode,Nat.add_zero,if_true,Bool.false_eq_true,
    if_false,Tr.hardAt,tot,nodes] at h
  unfold reserve at ha hb
  simp only [joinBill,arrangeBill,sortBill,lc,rc]
  split_ifs at al bl <;> omega

theorem root_price (shape : htShape 3 = .join m n l r) (el : Even l L) (er : Even r R)
    (left : d3.capacity 2 = l.cap) (right : d3.capacity 3 = r.cap) :
    1+traverseBill l L ≤ allowance l L-1 ∧
    6+(traverseBill r R+(5+(arrangeBill 1 m+3))) ≤ allowance r R := by
  have loc : Located 3 (.join m n l r) 1 9 0 := shape ▸ located_top
  have := node_bound loc.join.2.2.1
  have := node_bound loc.join.2.2.2
  have size : m = 524288 := (Tr.join.inj
    (show Tr.join (mMod 3 1) (mTop 3)
      (ShrincsGolfCandidate.S2769.shape 3 312 8 1 0)
      (ShrincsGolfCandidate.S2769.shape 3 312 8 1 1) = .join m n l r from shape)).1.symm
  have eq : d3.capacity 2 = d3.capacity 3 := rfl
  have cap : d3.capacity 3 = 7260 := rfl
  have hl := traverse_exact el
  have hr := traverse_exact er
  unfold reserve at hl hr
  unfold allowance arrangeBill sortBill
  rw [← left] at hl
  rw [← right] at hr
  change 1 + _ ≤ _ ∧ 6 + (_ + (5 + (SFit.sortCost (2*d3.capacity 2)+15*d3.capacity 2+9+
    (SFit.sortCost (2*d3.capacity 3)+15*d3.capacity 3+9)+17+3*m+3))) ≤ _
  rw [eq]
  omega

structure ReadyChild (s : MachineState) (i : Nat) (l : Tr) (L : PSt) (a : Top.Child) : Prop where
  full : prefixCount s i = a.2.1
  done : Completed s i L a
  sized : Sized i a.1
  batch : Batch s l i a.1

theorem ReadyChild.move (h : ReadyChild s i l L a) (span : Span i)
    (desc : d3.top.Descriptors t ys) (keep : Intact i s t) : ReadyChild t i l L a := by
  refine ⟨?_,keep.completed span desc h.done,h.sized,keep.batch span.low desc h.sized h.batch⟩
  have g := (keep i span (Sub.reflZ i)).header span
  unfold prefixCount fullCount
  rw [W,g _ (by omega) (by omega)]
  exact h.full

structure Visited (pc : Word) (s t : MachineState) (i : Nat) (l : Tr) (L : PSt)
    (a : Top.Child) : Prop where
  exit : t.pc = pc+2412
  id : t.getReg .x8 = W i
  foot : Foot i L.es.length s t
  ready : ReadyChild t i l L a
  wf : Wf l a.1

def Visit (im : Image) (pc : Word) (l : Tr) :=
  ∀ {s : MachineState} {ys : List (List Node)} {L : PSt} {i k x : Nat},
    s.pc = pc+4 → s.getReg .x8 = W i → 2 ≤ i → Located 3 l i k x →
    d3.top.Descriptors s ys → Rows d3.top s ys l i k x → Room l →
    Even l L → Wf l L → Pd l L → Restored d3.top s l i L →
    Amt im s (batchP (htCtx 3 0 ys) l k x L) (traverseBill l L) fun t a _ calls =>
      Visited pc s t i l L a ∧ calls + tot L ≤ l.hardAt

theorem tip_price (ev : es.length ≤ 5) : 3+(34+62*(5-es.length)+3) ≤
    traverseBill (.tip 5) (.tip es) := by
  have eq := traverse_exact (l := .tip 5) (L := .tip es) ev
  simp only [reserve,Tr.cap,Tr.hardAt,SFit.sortTree,SFit.sortNode,if_true,
    Bool.false_eq_true,if_false,tot,nodes] at eq
  omega

theorem tip_visit (hc : CodeAt im pc (schedule w)) (cap : Nat) : Visit im pc (.tip cap) := by
  intro s ys L i k x hp id il loc hd rows _ ev wf _ data
  cases L with
  | join => exact ev.elim
  | tip es =>
    have five : cap = 5 := loc.tip.1
    subst cap
    have low : 412 ≤ i := rows.1
    have hi : i < 824 := rows.2.1
    have size : es.length ≤ 5 := ev
    obtain ⟨down,code,_⟩ := schedule_link hc
    obtain ⟨v,start,pv,iv,_,sv,mv⟩ := schedule_test down hp id hi
    rw [if_neg (by omega)] at pv
    have f : Foot i es.length s v := Foot.same sv mv
    have desc := f.rows.descriptors hd
    have child := (child_queue_link (indexed_link (joined_link code).1).1).1
    have run := tip_child child pv loc iv desc (f.rows.rows rows) ev
      ((intact_same mv).restore il rows data ev wf)
    let c := htCtx 3 0 ys
    have result : PathInv (fun z : Top.Child => z.2.1 = 5 ∧ ∃ F, z.1 = .tip F)
        (batchP c (.tip 5) k x (.tip es)) := by
      rw [batchP]
      refine PathInv.bind (tips_wf c (fun _ _ _ => rfl) k x _ es wf.2) fun E h => ?_
      exact ⟨show E.length = 5 by have := h.1; omega,E,rfl⟩
    have sim := Wk.Amt.inv (Wk.Amt.inv run result) (batch_wf c (fun _ _ _ => rfl) _ k x _ wf)
    apply Amt.mono (K := 3+(34+62*(5-es.length)+3)) _ (tip_price size) (fun _ _ _ _ _ h => h)
    apply Amt.steps start le_rfl le_rfl
    rw [← bind_pure (batchP _ _ _ _ _)]
    refine Amt.bind sim (Nat.le_add_right ..) ?_
    rintro u a cost calls bound ⟨⟨⟨number,pu,sp,idx,du,ca,ba,mem⟩,len,F,eq⟩,good,_⟩
    obtain ⟨t,leave,pt,it,stack,mt⟩ := tip_leave code pu idx low hi
    have g : Foot i es.length u t := Foot.same stack mt
    have span := span_of il hi
    have ready : ReadyChild u i (.tip 5) (.tip es) a := by
      refine ⟨by rw [prefixCount,if_neg (by omega),len],ca,?_,ba⟩
      have fit : a.1.es.length ≤ slots i := ca.fit
      rw [eq] at fit ⊢
      exact fit
    have body := Foot.ofTip span rows.2.2.1 size sp mem
    have le : 3 ≤ 34+62*(5-es.length)+3-cost := by omega
    refine (Amt.steps (k1 := 3) (K := 0) leave le_rfl le_rfl (Amt.pure ?_)).mono
      le (fun _ _ _ _ _ r => r)
    exact ⟨⟨pt.trans (BitVec.add_assoc ..),it,(f.trans body).trans g,
      ready.move span (g.rows.descriptors du) (intact_same mt),good⟩,number.le⟩

theorem descend_intact (a : Span i)
    (mem : ∀ p, p ≠ W (checkpoint i) → t.getMem p = s.getMem p) :
    Intact i s t := by
  intro j b _
  by_cases eq : i = j
  · subst j; exact StableNode.store a mem
  intro z own _
  have := b.limits own
  have := a.high
  apply mem
  intro e
  have en := congrArg BitVec.toNat e
  rw [W,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by unfold checkpoint; omega)] at en
  exact eq (a.unique b (Or.inr (Or.inr (Or.inr (Or.inr en)))) own)

theorem join_room (ev : Even (.join m cap l r) (.join es L R st pairs)) :
    14 + (traverseBill l L + (6 + (traverseBill r R + 19))) ≤
      traverseBill (.join m cap l r) (.join es L R st pairs) := by
  have le : es.length ≤ cap := ev.1
  have ha := traverse_exact ev.2.2.2.1
  have hb := traverse_exact ev.2.2.2.2
  have h := traverse_exact ev
  simp only [reserve,Tr.cap,SFit.sortTree,SFit.sortNode,Nat.add_zero,if_true,Bool.false_eq_true,
    if_false,Tr.hardAt,tot,nodes] at h
  omega

theorem eqr_chain {x y : Nat} (a : Eqr s t x y) (b : Eqr t u x y) : Eqr s u x y :=
  fun p lo hi => (b p lo hi).trans (a p lo hi)

structure ParentInput (s : MachineState) (i m cap st : Nat) (L R : PSt)
    (es : List PEnt) (pairs : List (Nat × Nat)) : Prop where
  slab : Slab s i (d3.entry i) cap false es
  cursor : Cursor d3 s i st pairs
  children : Packed.Children d3 s i m L R

theorem parent_input (il : 2 ≤ i)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (ev : Even (.join m cap l r) (.join es L R st pairs))
    (wf : Wf (.join m cap l r) (.join es L R st pairs))
    (rest : Restored d3.top s (.join m cap l r) i (.join es L R st pairs))
    (desc : d3.top.Descriptors t ys) (keep : StableNode i s t)
    (left : Eqr s t (d3.entry (2*i)) (d3.entry (2*i)+24*L.es.length))
    (right : Eqr s t (d3.entry (2*i+1)) (d3.entry (2*i+1)+24*R.es.length)) :
    ParentInput t i m cap st L R es pairs := by
  have hi : i < 412 := rows.2.1
  have a := span_of il (by omega)
  have size := lazy_size rows ev
  obtain ⟨_,_,capEq,md,_,_,_,rl,rr⟩ := rows
  obtain ⟨cnt,data,cur,q,_⟩ := rest
  refine ⟨restore_slab desc il a.high capEq ev.1 ?_ (data.move ?_),
    keep.pending a cur (L := L) (R := R) wf.2.1 left right,
    keep.children a hi md q (lazy_size rl ev.2.2.2.1) (lazy_size rr ev.2.2.2.2) left right⟩
  · unfold countAt; rw [keep.header a _ (by omega) (by omega)]; exact cnt
  · rw [List.length_mapIdx]; exact keep.entries a size

theorem child_frames (il : 2 ≤ i) (hi : i < 412)
    (size : L.es.length ≤ slots (2*i)) (size' : R.es.length ≤ slots (2*i+1))
    (left : Foot (2*i) L.es.length s t) (right : Foot (2*i+1) R.es.length t u) :
    StableNode i s u ∧ u.getMem (W (checkpoint i)) = s.getMem (W (checkpoint i)) ∧
    Eqr s u (d3.entry (2*i)) (d3.entry (2*i)+24*L.es.length) ∧
    Eqr s u (d3.entry (2*i+1)) (d3.entry (2*i+1)+24*R.es.length) := by
  have a := span_of il (by omega)
  have b := span_of (by omega : 2 ≤ 2*i) (by omega)
  have c := span_of (by omega : 2 ≤ 2*i+1) (by omega)
  have l : ¬Sub (2*i) i := fun h => by have := h.geZ; omega
  have r : ¬Sub (2*i+1) i := fun h => by have := h.geZ; omega
  have lr : ¬Sub (2*i) (2*i+1) := fun h => Sub.neZ (by omega) h (Sub.reflZ _)
  have rl : ¬Sub (2*i+1) (2*i) := fun h => Sub.neZ (by omega) (Sub.reflZ _) h
  exact ⟨(left.stable a l).trans (right.stable a r),
    (right.saved a r).trans (left.saved a l),
    eqr_chain (left.original b size) (right.before b rl size),
    eqr_chain (left.before c lr size') (right.original c size')⟩

theorem ReadyChild.afterRight (h : ReadyChild s (2*i) l L a)
    (il : 1 ≤ i) (hi : i < 412) (desc : d3.top.Descriptors t ys)
    (right : Foot (2*i+1) n s t) : ReadyChild t (2*i) l L a :=
  h.move (span_of (by omega) (by omega)) desc (right.other (fun _ q p => Sub.neZ il p q))


end Traversal
end Sr.TopE.Select.Fallback
end ShrincsGolfCandidate.S2769.Machine
