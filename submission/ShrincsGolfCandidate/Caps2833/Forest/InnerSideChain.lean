import ShrincsGolfCandidate.Caps2833.Forest.InnerRowChildFacts
import ShrincsGolfCandidate.Caps2833.Forest.PrefixSupport
import ShrincsGolfCandidate.Caps2833.Forest.Fees
import ShrincsGolfCandidate.Caps2833.Forest.TreeChildRequest
import ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Child0
import ShrincsGolfCandidate.Caps2833.Forest.TreeTableData
import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.Caps2833.PacketSetupKeygenCode
import ShrincsGolfCandidate.Caps2833.Forest.SignerTopData
import ShrincsGolfCandidate.Caps2833.Forest.GuardGroups

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical OracleComp OracleSpec InnerBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
abbrev sideM (d : Decoded) (m : Wire.Material) (r : Fin 12) (j : Nat) :=
  let k:=level r j
  chainM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) (Address.flat d.position) (sideTag d r j) 28
     (cap d r k-d.digits r k) (openWord d m (siblingSlot r j)) (d.digits r k)
private abbrev clob : List Reg := [.x5,.x7,.x10,.x11,.x12,.x19,.x24]
private theorem kept {s t : MachineState} {d m r j a} (lv : Live d m r j s) (node : NodeAt s a)
    (ix : s.getReg .x31=word (idx d r j)) (regs : RegsPreserved clob s t) (fm : levelFrame s t) :
    Live d m r j t ∧ NodeAt t a ∧ t.getReg .x31=word (idx d r j) :=
  ⟨lv.keep (fun z hz=>regs z ((show ∀z∈liveRegs,z∉clob from by decide +kernel) z hz)) fm,
    ⟨(regs _ (by decide)).trans node.1,(regs _ (by decide)).trans node.2.1,(regs _ (by decide)).trans node.2.2⟩,(regs _ (by decide)).trans ix⟩
theorem side_chain (raw : BitVec 256) (d : Decoded) (hit : decode raw=some d) (m : Wire.Material) (r : Fin 12)
    (j a : Nat) (room : j<rowDepth r) (s : MachineState) (env : Live d m r j s) (pc : s.pc=0x2ee8#64)
    (node : NodeAt s a) (ix : s.getReg .x31=word (idx d r j)) (regC : s.getReg .x7=word (cap d r (level r j))) :
    let n:=d.digits r (level r j)
    SimRun verifyImage s (sideM d m r j) (16+31*n) (fun t b c=> Live d m r j t ∧ t.pc=0x2fa4#64 ∧ NodeAt t a ∧ OtherAt t b ∧
      t.getReg .x31=word (idx d r j) ∧ levelFrame s t ∧ c.cycles≤19+172*n ∧ c.calls=n ∧ c.blocks=n) := by
  intro n
  let k:=level r j
  let count:=cap d r k
  let bNode:=openWord d m (siblingSlot r j)
  obtain ⟨u,A,up,un,uother,ru,mu⟩:=side_load raw d hit m r j room s env pc
  obtain ⟨_,bound,digit,_,_,_⟩:=fields hit r j room
  have bound' : count≤16 := bound
  have digit' : n≤count := digit
  let v:=b2f04 u
  obtain ⟨B,vp,vs,rv,mv⟩:=side_test u count n digit' bound' up ((ru _ (by decide)).trans regC) un
  have R : RegsPreserved clob s v := ru.trans rv (by decide) (by decide)
  have M (q) : v.getMem q=s.getMem q := (mv q).trans (mu q)
  have F : levelFrame s v := fun q _=>M q
  obtain ⟨lv,vnode,vix⟩:=kept env node ix R F
  have vOther : OtherAt v bNode := ⟨(rv _ (by decide)).trans uother.1,(rv _ (by decide)).trans uother.2.1,(rv _ (by decide)).trans uother.2.2⟩
  have vn : v.getReg .x24=word n := (rv _ (by decide)).trans un
  by_cases z : n=0
  · rw [if_pos z] at vp
    change SimRun verifyImage s (chainM _ _ _ _ _ bNode n) _ _
    rw [z]
    apply (SimRun.of_steps_val bNode (A.trans B)).conseq (by omega)
    rintro t b c ⟨rfl,rfl,rfl⟩ _
    exact ⟨lv,vp,vnode,vOther,vix,F,by decide,rfl,rfl⟩
  · rw [if_neg z] at vp
    let x:=b2f0c v
    have si : idx d r j<16 := (Nat.shiftRight_le _ _).trans_lt (leaf_range hit r)
    obtain ⟨C,xp,xtag,rx,mx⟩:=side_tag v d m r j (count-n) lv vp vs vix (by omega) si
    have F1 : levelFrame s x := fun q _=>(mx q).trans (M q)
    obtain ⟨xlive,xn,xi⟩:=kept env node ix (R.trans rx (by decide) (by decide)) F1
    have xOther : SiblingLoop.represented x bNode :=
      ⟨(rx _ (by decide)).trans vOther.1,(rx _ (by decide)).trans vOther.2.1,(rx _ (by decide)).trans vOther.2.2⟩
    have xf : SiblingLoop.Fixed x (Address.flat d.position) := ⟨xlive.fixed.stack,xlive.fixed.cursor,xlive.data.decoded.position,
      xlive.fixed.modulus,xlive.fixed.across,xlive.fixed.sliceMask,xlive.fixed.step⟩
    have ch:=SiblingLoop.chain (Address.flat d.position) (sideTag d r j) n (count-n) bNode x (by omega) xf
      (by rw [SiblingLoop.guardPC,if_neg z];exact xp) ((rx _ (by decide)).trans vn) xtag xOther
    apply (SimRun.steps_then ((A.trans B).trans C) ch).conseq (Nat.le_refl _)
    rintro t b c ⟨fee,⟨tp,_,other,frame,rt,rfl⟩,_,rfl⟩ _
    have f2:=chain_frame frame
    obtain ⟨tl,tn,ti⟩:=kept xlive xn xi (rt.mono (by decide)) f2
    exact ⟨tl,tp,tn,other,ti,F1.trans f2,le_rfl,by simp [ExecCost.add,SiblingLoop.guardFee],by simp [ExecCost.add,SiblingLoop.guardFee]⟩
#print axioms side_chain
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical OracleComp OracleSpec
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
abbrev levelWork (d : Decoded) (r : Fin 12) (j : Nat) := cap d r (level r j)+d.digits r (level r j)
def levelM (d : Decoded) (m : Wire.Material) (r : Fin 12) (cur j : Nat) : OracleComp HashSpec Nat := do
  let a ← onM d r j cur
  let b ← sideM d m r j
  pairM d r j a b
private theorem side_and_pair (pair : PairTail) (raw : BitVec 256) (d : Decoded) (hit : decode raw=some d)
    (m : Wire.Material) (r : Fin 12) (j a : Nat) (room : j<rowDepth r) (s : MachineState) (env : Live d m r j s)
    (pc : s.pc=0x2ee8#64) (node : NodeAt s a) (ix : s.getReg .x31=word (idx d r j)) (regC : s.getReg .x7=word (cap d r (level r j))) :
    let n:=d.digits r (level r j)
    SimRun verifyImage s (sideM d m r j >>= pairM d r j a) (106+31*n) (fun u x c=>
      NextAt d m r j x u ∧ levelFrame s u ∧ c.cycles≤249+172*n ∧ c.calls=1+n ∧ c.blocks=1+n) := by
  intro n
  have P:=side_chain raw d hit m r j a room s env pc node ix regC
  refine (P.bind (ideal₂:=fun b=>pairM d r j a b) (P₂:=fun t _ _ u x c=>
    NextAt d m r j x u ∧ levelFrame t u ∧ c.cycles≤100+ORACLE_QUERY_RISCV_CYCLES ∧ c.calls=1 ∧ c.blocks=1)
    (m₂:=90) ?_).conseq (by omega) ?_
  · rintro t b c ⟨env,pc,node,other,ix,_,_,_,_⟩ _
    exact pair raw d hit m r j a b room t env pc ix node other
  · rintro u x c ⟨t,b,c1,c2,⟨_,_,_,_,_,f,cost,calls,blocks⟩,_,⟨post,g,cost2,calls2,blocks2⟩,_,rfl⟩ _
    change c2.cycles≤230 at cost2
    exact ⟨post,f.trans g,by change c1.cycles+c2.cycles≤_;omega,
      by change c1.calls+c2.calls=_;omega,by change c1.blocks+c2.blocks=_;omega⟩

theorem level_run (pair : PairTail) (raw : BitVec 256) (d : Decoded) (hit : decode raw=some d)
    (m : Wire.Material) (r : Fin 12) (j cur : Nat) (room : j<rowDepth r) (s : MachineState) (env : LevelAt d m r j cur s) :
    SimRun verifyImage s (levelM d m r cur j) (115+31*levelWork d r j) (fun u x c=>
      NextAt d m r j x u ∧ levelFrame s u ∧ c.cycles≤258+172*levelWork d r j ∧
        c.calls=1+levelWork d r j ∧ c.blocks=1+levelWork d r j ∧ 172*cap d r (level r j)≤c.cycles) := by
  have P:=on_chain raw d hit m r j cur room s env
  unfold levelM
  refine (P.bind (ideal₂:=fun a=>sideM d m r j >>= pairM d r j a) (P₂:=fun t _ _ u x c=>
    NextAt d m r j x u ∧ levelFrame t u ∧ c.cycles≤249+172*d.digits r (level r j) ∧ c.calls=1+d.digits r (level r j) ∧ c.blocks=1+d.digits r (level r j))
    (m₂:=106+31*d.digits r (level r j)) ?_).conseq (by unfold levelWork;omega) ?_
  · rintro t a c ⟨env,pc,node,ix,regC,_,_,_,_⟩ _
    exact side_and_pair pair raw d hit m r j a room t env pc node ix regC
  · rintro u x c ⟨t,a,c1,c2,⟨_,_,_,_,_,f,cost,calls,blocks⟩,_,⟨post,g,cost2,calls2,blocks2⟩,_,rfl⟩ _
    refine ⟨post,f.trans g,?_,?_,?_,?_⟩ <;> dsimp only [ExecCost.add,levelWork] <;> omega
#print axioms level_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical OracleComp OracleSpec
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
abbrev workSum (d : Decoded) (r : Fin 12) (j n : Nat) := ((List.range' j n).map (levelWork d r)).sum
abbrev floorSum (route : Bool) (r : Fin 12) (j n : Nat) :=
  ((List.range' j n).map (fun i=>(rowCaps route r)[level r i]?.getD 0)).sum
abbrev During (d : Decoded) (m : Wire.Material) (r : Fin 12) (j cur : Nat) (s : MachineState) :=
  if j=rowDepth r then RowExit d m r cur s else LevelAt d m r j cur s

theorem suffix_levels (pair : PairTail) (raw : BitVec 256) (d : Decoded) (hit : decode raw=some d)
    (m : Wire.Material) (r : Fin 12) (n : Nat) : ∀j,j+n=rowDepth r → ∀cur s,During d m r j cur s →
    SimRun verifyImage s ((List.range' j n).foldlM (levelM d m r) cur) (115*n+31*workSum d r j n)
      (fun t x c=>RowExit d m r x t ∧ levelFrame s t ∧ c.cycles≤258*n+172*workSum d r j n ∧
        c.calls=n+workSum d r j n ∧ c.blocks=n+workSum d r j n ∧ 172*floorSum d.route r j n≤c.cycles) := by
  induction n with
  | zero =>
    intro j size cur s env
    have e : j=rowDepth r := by omega
    rw [During,if_pos e] at env
    change SimRun verifyImage s (pure cur) 0 _
    apply (SimRun.of_steps_val cur (Steps.refl (image:=verifyImage) s)).conseq (Nat.le_refl _)
    rintro u x c ⟨rfl,rfl,rfl⟩ _
    exact ⟨env,MemEqOutside.refl _ _,Nat.le_refl _,rfl,rfl,Nat.le_refl _⟩
  | succ n ih =>
    intro j size cur s env
    have room : j<rowDepth r := by omega
    rw [During,if_neg (Nat.ne_of_lt room)] at env
    have P:=level_run pair raw d hit m r j cur room s env
    have W : workSum d r j (n+1)=levelWork d r j+workSum d r (j+1) n := by
      simp only [workSum,List.range'_succ,List.map_cons,List.sum_cons]
    have F : floorSum d.route r j (n+1)=cap d r (level r j)+floorSum d.route r (j+1) n := by
      simp only [floorSum,List.range'_succ,List.map_cons,List.sum_cons,cap]
    rw [List.range'_succ,List.foldlM_cons]
    refine (P.bind (ideal₂:=fun x=>(List.range' (j+1) n).foldlM (levelM d m r) x)
      (P₂:=fun a _ _ t x c=>RowExit d m r x t ∧ levelFrame a t ∧ c.cycles≤258*n+172*workSum d r (j+1) n ∧
        c.calls=n+workSum d r (j+1) n ∧ c.blocks=n+workSum d r (j+1) n ∧ 172*floorSum d.route r (j+1) n≤c.cycles)
      (m₂:=115*n+31*workSum d r (j+1) n) ?_).conseq (by rw [W];omega) ?_
    · rintro a x c ⟨ready,_,_,_,_,_⟩ _
      exact ih (j+1) (by omega) x a ready
    · rintro u x c ⟨a,y,c1,c2,⟨_,f,cost,calls,blocks,lo⟩,_,⟨ready,g,cost2,calls2,blocks2,lo2⟩,_,rfl⟩ _
      refine ⟨ready,f.trans g,?_,?_,?_,?_⟩ <;> dsimp only [ExecCost.add] <;> simp only [W,F] <;> omega
#print axioms suffix_levels
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical OracleComp OracleSpec
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 8192

theorem row_split (d : Decoded) (m : Wire.Material) (r : Fin 12) (cur : Nat) :
    rowM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) d (openWord d m) cur r =
      (headM (M:=OracleComp HashSpec) (fun q=>HashSpec.query q) d m r cur >>= fun seed =>
       (List.range' 0 (rowDepth r)).foldlM (levelM d m r) seed) := by
  simp only [rowM,headM,List.range_eq_range']
  split <;> simp only [bind_assoc,pure_bind] <;> rfl

theorem row_work_price (raw : BitVec 256) (d : Decoded) (hit : decode raw=some d) (r : Fin 12) :
    1+guards d r+rowDepth r+workSum d r 0 (rowDepth r)=publishedRowFee d.route r := by
  have H (js : List Nat) : (js.map (verifyLevelFee d.route r (d.digits r))).sum=js.length+(js.map (levelWork d r)).sum := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
      change (levelWork d r j+1)+(js.length+(js.map (levelWork d r)).sum)=_
      omega
  rw [←verify_row_price d.route r (d.digits r) (decoded_digits raw d hit r).2]
  simp only [verifyRowFee,H,List.length_range',List.range_eq_range',workSum,guards]
  omega

abbrev rowSteps (route : Bool) (r : Fin 12) := 166+115*rowDepth r+31*publishedRowFee route r
abbrev rowCycles (route : Bool) (r : Fin 12) := 296+258*rowDepth r+172*publishedRowFee route r

theorem row_run (raw : BitVec 256) (d : Decoded) (hit : decode raw=some d)
    (m : Wire.Material) (r : Fin 12) (cur : Nat) (s : MachineState) (start : RowAt d m r cur s) :
    SimRun verifyImage s (rowM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) d (openWord d m) cur r)
      (160+115*rowDepth r+31*publishedRowFee d.route r)
      (fun t x c=>RowExit d m r x t ∧ workFrame s t ∧ c.cycles≤290+258*rowDepth r+172*publishedRowFee d.route r ∧
        c.calls=publishedRowFee d.route r ∧ c.blocks=publishedRowFee d.route r ∧ c.steps≤c.cycles) := by
  have P:=RowChild.row_head raw d hit m r cur s start
  have price:=row_work_price raw d hit r
  rw [row_split]
  refine (P.bind (ideal₂:=fun seed=>(List.range' 0 (rowDepth r)).foldlM (levelM d m r) seed)
    (P₂:=fun a _ _ t x c=>RowExit d m r x t ∧ levelFrame a t ∧ c.cycles≤258*rowDepth r+172*workSum d r 0 (rowDepth r) ∧
       c.calls=rowDepth r+workSum d r 0 (rowDepth r) ∧ c.blocks=rowDepth r+workSum d r 0 (rowDepth r) ∧ 172*floorSum d.route r 0 (rowDepth r)≤c.cycles)
    (m₂:=115*rowDepth r+31*workSum d r 0 (rowDepth r)) ?_).conseq (by omega) ?_
  · rintro a x c ⟨env,_,_,_,_⟩ _
    apply suffix_levels PairTailProof.pair_tail raw d hit m r _ 0 (Nat.zero_add _) x a
    rw [During,if_neg (Nat.ne_of_lt (depth_max r).1)]
    exact env
  · rintro u x c ⟨a,y,c1,c2,⟨_,f,cost,calls,blocks⟩,_,⟨ready,g,cost2,calls2,blocks2,lo⟩,hst,rfl⟩ total
    change c1.cycles≤290+172*guards d r at cost
    have ample : ∀route : Bool, ∀row : Fin 12, 160+115*rowDepth row+31*publishedRowFee route row≤172*floorSum route row 0 (rowDepth row) := by decide +kernel
    have low := ample d.route r
    change c1.steps+c2.steps ≤ _ at total
    refine ⟨ready,f.trans (promote_frame g),?_,?_,?_,?_⟩ <;> dsimp only [ExecCost.add] <;> omega
#print axioms row_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev w (x : Nat) : Word := .ofNat 64 x
abbrev lowR (g : Bool) : Reg := if g then .x28 else .x11
abbrev midR (g : Bool) : Reg := if g then .x29 else .x12
abbrev hiR (g : Bool) : Reg := if g then .x7 else .x10
abbrev tick (g : Bool) : Reg := if g then .x30 else .x15
abbrev limitR (g : Bool) : Reg := if g then .x8 else .x17
abbrev tagR (g : Bool) : Reg := if g then .x31 else .x16
abbrev stepR (g : Bool) : Reg := if g then .x18 else .x19
abbrev slotR (g : Bool) : Reg := if g then .x17 else .x14
abbrev digitR (g : Bool) : Reg := if g then .x6 else .x13
abbrev divR (g : Bool) : Reg := if g then .x9 else .x26
abbrev shift (g : Bool) := if g then 24 else 28
abbrev clobs (g : Bool) : List Reg := if g then TreeGuardProject.clobs else TreeChildProject.clobs
abbrev atHash (g : Bool) : Word := if g then 0x3bc8#64 else 0x3940#64
abbrev atLoop (g : Bool) : Word := if g then 0x3c44#64 else 0x39bc#64
abbrev atEnd (g : Bool) : Word := if g then 0x3c5c#64 else 0x39d8#64
abbrev atRet (g : Bool) : Word := if g then 0x3c88#64 else 0x3898#64
abbrev valAt (g : Bool) (s : MachineState) (x : Nat) := atRegs s x (lowR g) (midR g) (hiR g)
abbrev addrOf (slot : Option (Fin 49)) : Word := slot.elim 0#64 (fun i=>Inner.openAddr i.val)
abbrev countW (tap j : Nat) := w tap-w j
structure Fixed (g : Bool) (n : Fin 5) (pos cap tap : Nat) (slot : Option (Fin 49)) (s : MachineState) : Prop where
  stack : s.getReg .x2=base n
  ptr : s.getReg .x22=0x1b00d8#64
  loc : s.getMem 0x1b00d8#64=w pos
  divisor : s.getReg (divR g)=36079#64
  mul : s.getReg .x23=22193#64
  mask : s.getReg .x21=0x1ffffffffffff#64
  step : s.getReg (stepR g)=w (2^(shift g))
  stop : s.getReg (limitR g)=countW tap cap
  dest : s.getReg (slotR g)=addrOf slot
  digit : s.getReg (digitR g)=w (cap-tap)

structure Cursor (g : Bool) (n : Fin 5) (pos tag cap tap : Nat) (slot : Option (Fin 49)) (j node : Nat) (s : MachineState) : Prop
    extends Fixed g n pos cap tap slot s where
  count : s.getReg (tick g)=countW tap j
  tagged : s.getReg (tagR g)=w (tag+j*2^(shift g))
  value : valAt g s node

theorem raw_one (g : Bool) (n : Fin 5) (s : MachineState) (pos tag node : Nat) (pc : s.pc=atHash g)
    (sp : s.getReg .x2=base n) (ptr : s.getReg .x22=0x1b00d8#64)
    (loc : s.getMem 0x1b00d8#64=w pos) (tg : s.getReg (tagR g)=w tag)
    (input : valAt g s node) (divisor : s.getReg (divR g)=36079#64)
    (mul : s.getReg .x23=22193#64) (mask : s.getReg .x21=0x1ffffffffffff#64) :
    SimRun signImage s (qQuery (nodeQuery pos tag node 0 false)) 31 (fun t ans c=>valAt g t (project false ans) ∧
      t.pc=(if s.getReg (tick g)+0xffffffffffffffff#64=s.getReg (limitR g) then atEnd g else atLoop g) ∧
      t.getReg (tick g)=s.getReg (tick g)+0xffffffffffffffff#64 ∧ t.getReg (tagR g)=s.getReg (tagR g)+s.getReg (stepR g) ∧
      RegsPreserved (clobs g) s t ∧ MemEqOutside (scratch n g) s t ∧ c=⟨31,172,1,1⟩) := by
  cases g
  · exact TreeChildHash.one n s pos tag node pc sp ptr loc tg input divisor mul mask
  · exact TreeGuardHash.one n s pos tag node pc sp ptr loc tg input divisor mul mask

theorem count_next (tap j : Nat) : countW tap j+0xffffffffffffffff#64=countW tap (j+1) := by
  unfold countW w
  rw [BitVec.ofNat_add]
  simp [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_comm]

theorem count_eq (tap j k : Nat) (hj : j≤16) (hk : k≤16) : countW tap j=countW tap k ↔ j=k := by
  constructor
  · intro h
    have H:=congrArg (fun v : Word=>w tap-v) h
    simp [countW] at H
    have T:=congrArg BitVec.toNat H
    change j%2^64=k%2^64 at T
    rwa [Nat.mod_eq_of_lt (by omega : j<2^64),Nat.mod_eq_of_lt (by omega : k<2^64)] at T
  · rintro rfl;rfl
#print axioms raw_one
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeChain
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 320000
abbrev Clip := Option (Fin 49×Nat)
def put (clip : Clip) (old : Word→Word) (q : Word) : Word :=
  match clip with
  | none=>old q
  | some (i,x)=>
    let a:=Inner.openAddr i.val
    if q=a+16#64 then nodeHigh x false else if q=a+8#64 then nodeMiddle x false else if q=a then nodeLo x else old q
abbrev mkClip (i : Option (Fin 49)) (x : Nat) : Clip := i.map (fun k=>(k,x))
def Masked (g : Bool) (n : Fin 5) (s t : MachineState) (c : Clip) : Prop :=
  ∀q,(∀rng∈scratch n g,q.toNat<rng.1 ∨ rng.2≤q.toNat) → t.getMem q=put c s.getMem q
abbrev atChoice (g last : Bool) := if last then atEnd g else atLoop g
abbrev afterChoice (g last : Bool) := if last then atRet g else atHash g
theorem offset_nonzero : ∀j : Fin 49, Inner.openAddr j.val≠0#64 :=by decide +kernel
theorem zero_count (tap j : Nat) (a : tap≤16) (b : j≤16) : countW tap j=0#64 ↔ tap=j := by
  rw [←show countW tap tap=0#64 by simp [countW],count_eq _ _ _ b a]
  exact eq_comm
theorem zero_digit (cap tap : Nat) (c : cap≤16) (le : tap≤cap) : w (cap-tap)=0#64 ↔ cap=tap := by
  constructor
  · intro h
    have H:=congrArg BitVec.toNat h
    change (cap-tap)%2^64=0 at H
    rw [Nat.mod_eq_of_lt (by omega)] at H
    omega
  · intro h;simp [h,w]
theorem masked_same {n : Fin 5} {g : Bool} {s t : MachineState} (mem : ∀q,t.getMem q=s.getMem q) : Masked g n s t none :=
  fun q _=>mem q
theorem masked_concat {n : Fin 5} {g : Bool} {s u t : MachineState} {c : Clip}
    (a : Masked g n s u none) (b : Masked g n u t c) : Masked g n s t c := by
  intro q hq
  rw [b q hq]
  cases c with
  | none => exact a q hq
  | some p =>
    obtain ⟨i,x⟩:=p
    simp only [put]
    split <;> first | rfl | split <;> first | rfl | split <;> first | rfl | exact a q hq
theorem masked_right {n : Fin 5} {g : Bool} {s u t : MachineState} {c : Clip}
    (a : Masked g n s u c) (b : Masked g n u t none) : Masked g n s t c :=
  fun q hq=>(b q hq).trans (a q hq)

theorem keep_fixed {n : Fin 5} {g : Bool} {s t : MachineState} {pos cap tap : Nat} {slot : Option (Fin 49)}
    (z : Fixed g n pos cap tap slot s) (regs : RegsPreserved (clobs g) s t)
    (loc : t.getMem 0x1b00d8#64=s.getMem 0x1b00d8#64) : Fixed g n pos cap tap slot t := by
  refine ⟨(regs _ ?_).trans z.stack,(regs _ ?_).trans z.ptr,loc.trans z.loc,(regs _ ?_).trans z.divisor,
    (regs _ ?_).trans z.mul,(regs _ ?_).trans z.mask,(regs _ ?_).trans z.step,(regs _ ?_).trans z.stop,
    (regs _ ?_).trans z.dest,(regs _ ?_).trans z.digit⟩ <;> cases g <;> decide

theorem hash_advance (g : Bool) (n : Fin 5) (s : MachineState) (pos tag cap tap j node : Nat)
    (slot : Option (Fin 49)) (env : Cursor g n pos tag cap tap slot j node s) (pc : s.pc=atHash g)
    (small : cap≤16) (room : j<cap) (fits : tap≤cap) :
    SimRun signImage s (qQuery (nodeQuery pos (tag+j*2^(shift g)) node 0 false)) 31
      (fun t ans c=>Cursor g n pos tag cap tap slot (j+1) (project false ans) t ∧
        t.pc=(if j+1=cap then atEnd g else atLoop g) ∧ RegsPreserved (clobs g) s t ∧ Masked g n s t none ∧ c=⟨31,172,1,1⟩) := by
  have P:=raw_one g n s pos _ node pc env.stack env.ptr env.loc env.tagged env.value env.divisor env.mul env.mask
  apply P.conseq le_rfl
  rintro t ans fee ⟨out,next,cn,tagged,regs,mem,price⟩ _
  have far:∀(u : Fin 5)(b : Bool),∀rng∈scratch u b,(0x1b00d8#64).toNat<rng.1 ∨ rng.2≤(0x1b00d8#64).toNat:=by decide +kernel
  have fixed:=keep_fixed env.toFixed regs (mem _ (far n g))
  rw [env.count,count_next] at cn
  rw [env.count,count_next,env.stop] at next
  rw [if_congr (count_eq tap _ _ (by omega) small) rfl rfl] at next
  rw [env.tagged,env.step,←BitVec.ofNat_add] at tagged
  have H : tag+j*2^(shift g)+2^(shift g)=tag+(j+1)*2^(shift g):=by simp only [Nat.add_mul,Nat.one_mul,Nat.add_assoc]
  rw [H] at tagged
  exact ⟨⟨fixed,cn,tagged,out⟩,next,regs,mem,price⟩
#print axioms hash_advance
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeChain
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeClipChildEnd
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 TreeChain TreeBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
private theorem record (s : MachineState) (p : s.pc=0x39e0#64) (i : Fin 49) (node : Nat)
    (toSlot : s.getReg .x14=Inner.openAddr i.val) (v : valAt false s node) :
    Steps signImage s 4 4 (b39e0 s) ∧ (b39e0 s).pc=0x3898#64 ∧
    (∀q,(b39e0 s).getMem q=put (some (i,node)) s.getMem q) := by
  obtain ⟨lx,ly,lz⟩:=v
  change s.getReg .x11=nodeLo node at lx
  change s.getReg .x12=nodeMiddle node false at ly
  change s.getReg .x10=nodeHigh node false at lz
  refine ⟨b39e0_steps s p ?_,rfl,?_⟩
  · simp [Result.obligs,b39e0Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,toSlot] <;> clear toSlot <;> revert i <;> decide +kernel
  · intro q
    simp [put,b39e0,Result.toState,SymState.toState_getMem,b39e0Sym.res,memEval,Addr.eval,E.eval,
      BinOp.eval,toSlot,lx,ly,lz]

theorem test (s : MachineState) (pc : s.pc=0x39d8#64) (slot : Option (Fin 49)) (node : Nat)
    (toSlot : s.getReg .x14=addrOf slot) (v : valAt false s node) :
    let flag:=s.getReg .x13
    ∃t k,Steps signImage s k k t ∧ k≤6 ∧ t.pc=0x3898#64 ∧ (∀z,t.getReg z=s.getReg z) ∧
      ∀q,t.getMem q=put (if flag=0#64 then mkClip slot node else none) s.getMem q := by
  intro flag
  let u:=b39d8 s
  let t:=b39dc u
  have P:=b39d8_steps s pc (by trivial)
  have ro (r : Reg) : u.getReg r=s.getReg r:=by cases r <;>rfl
  have rt (r : Reg) : t.getReg r=s.getReg r:=by cases r <;>rfl
  have first : u.pc=(if flag != 0#64 then 0x3898#64 else 0x39dc#64) := by rfl
  have second : t.pc=(if s.getReg .x14==0#64 then 0x3898#64 else 0x39e0#64) := by rfl
  cases slot with
  | none =>
    change s.getReg .x14=0#64 at toSlot
    by_cases zero : flag=0#64
    · have up : u.pc=0x39dc#64:=by simpa [zero,toSlot,bne_iff_ne] using first
      refine ⟨t,2,P.trans (b39dc_steps u up (by trivial)),by decide,?_,rt,?_⟩
      · simpa [zero,toSlot,bne_iff_ne] using second
      · intro q;simp [zero,put,mkClip] <;> rfl
    · refine ⟨u,1,P,by decide,?_,ro,?_⟩
      · simpa [zero,toSlot,bne_iff_ne] using first
      · intro q;simp [zero,put,mkClip] <;> rfl
  | some i =>
    have ptrNZ : s.getReg .x14≠0#64:=toSlot.trans_ne (offset_nonzero i)
    by_cases zero : flag=0#64
    · have up : u.pc=0x39dc#64:=by simpa [zero,ptrNZ,bne_iff_ne] using first
      have tp : t.pc=0x39e0#64:=by simpa [zero,ptrNZ,bne_iff_ne] using second
      obtain ⟨R,rp,rm⟩:=record t tp i node ((rt _).trans toSlot) v
      refine ⟨b39e0 t,6,(P.trans (b39dc_steps u up (by trivial))).trans R,by decide,rp,by intro z;cases z <;>rfl,?_⟩
      intro q
      rw [if_pos zero]
      exact rm q
    · refine ⟨u,1,P,by decide,?_,ro,?_⟩
      · simpa [zero,ptrNZ,bne_iff_ne] using first
      · intro q;simp [zero,put,mkClip] <;> rfl
#print axioms test
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeClipChildEnd
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeClipChildLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 TreeChain TreeBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
private theorem record (s : MachineState) (p : s.pc=0x39c4#64) (i : Fin 49) (node : Nat)
    (toSlot : s.getReg .x14=Inner.openAddr i.val) (v : valAt false s node) :
    Steps signImage s 4 4 (b39c4 s) ∧ (b39c4 s).pc=0x3940#64 ∧
    (∀q,(b39c4 s).getMem q=put (some (i,node)) s.getMem q) := by
  obtain ⟨lx,ly,lz⟩:=v
  change s.getReg .x11=nodeLo node at lx
  change s.getReg .x12=nodeMiddle node false at ly
  change s.getReg .x10=nodeHigh node false at lz
  refine ⟨b39c4_steps s p ?_,rfl,?_⟩
  · simp [Result.obligs,b39c4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,toSlot] <;> clear toSlot <;> revert i <;> decide +kernel
  · intro q
    simp [put,b39c4,Result.toState,SymState.toState_getMem,b39c4Sym.res,memEval,Addr.eval,E.eval,
      BinOp.eval,toSlot,lx,ly,lz]

theorem test (s : MachineState) (pc : s.pc=0x39bc#64) (slot : Option (Fin 49)) (node : Nat)
    (toSlot : s.getReg .x14=addrOf slot) (v : valAt false s node) :
    let flag:=s.getReg .x15
    ∃t k,Steps signImage s k k t ∧ k≤6 ∧ t.pc=0x3940#64 ∧ (∀z,t.getReg z=s.getReg z) ∧
      ∀q,t.getMem q=put (if flag=0#64 then mkClip slot node else none) s.getMem q := by
  intro flag
  let u:=b39bc s
  let t:=b39c0 u
  have P:=b39bc_steps s pc (by trivial)
  have ro (r : Reg) : u.getReg r=s.getReg r:=by cases r <;>rfl
  have rt (r : Reg) : t.getReg r=s.getReg r:=by cases r <;>rfl
  have first : u.pc=(if s.getReg .x14==0#64 then 0x3940#64 else 0x39c0#64) := by rfl
  have second : t.pc=(if flag != 0#64 then 0x3940#64 else 0x39c4#64) := by rfl
  cases slot with
  | none =>
    change s.getReg .x14=0#64 at toSlot
    by_cases zero : flag=0#64
    · refine ⟨u,1,P,by decide,?_,ro,?_⟩
      · simpa [zero,toSlot,bne_iff_ne] using first
      · intro q;simp [zero,put,mkClip] <;> rfl
    · refine ⟨u,1,P,by decide,?_,ro,?_⟩
      · simpa [zero,toSlot,bne_iff_ne] using first
      · intro q;simp [zero,put,mkClip] <;> rfl
  | some i =>
    have ptrNZ : s.getReg .x14≠0#64:=toSlot.trans_ne (offset_nonzero i)
    by_cases zero : flag=0#64
    · have up : u.pc=0x39c0#64:=by simpa [zero,ptrNZ,bne_iff_ne] using first
      have tp : t.pc=0x39c4#64:=by simpa [zero,ptrNZ,bne_iff_ne] using second
      obtain ⟨R,rp,rm⟩:=record t tp i node ((rt _).trans toSlot) v
      refine ⟨b39c4 t,6,(P.trans (b39c0_steps u up (by trivial))).trans R,by decide,rp,by intro z;cases z <;>rfl,?_⟩
      intro q
      rw [if_pos zero]
      exact rm q
    · have up : u.pc=0x39c0#64:=by simpa [zero,ptrNZ,bne_iff_ne] using first
      refine ⟨t,2,P.trans (b39c0_steps u up (by trivial)),by decide,?_,rt,?_⟩
      · simpa [zero,ptrNZ,bne_iff_ne] using second
      · intro q;simp [zero,put,mkClip] <;> rfl
#print axioms test
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeClipChildLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeClipGuardEnd
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 TreeChain TreeBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
private theorem record (s : MachineState) (p : s.pc=0x3c64#64) (i : Fin 49) (node : Nat)
    (toSlot : s.getReg .x17=Inner.openAddr i.val) (v : valAt true s node) :
    Steps signImage s 4 4 (b3c64 s) ∧ (b3c64 s).pc=0x3c88#64 ∧
    (∀q,(b3c64 s).getMem q=put (some (i,node)) s.getMem q) := by
  obtain ⟨lx,ly,lz⟩:=v
  change s.getReg .x28=nodeLo node at lx
  change s.getReg .x29=nodeMiddle node false at ly
  change s.getReg .x7=nodeHigh node false at lz
  refine ⟨b3c64_steps s p ?_,rfl,?_⟩
  · simp [Result.obligs,b3c64Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,toSlot] <;> clear toSlot <;> revert i <;> decide +kernel
  · intro q
    simp [put,b3c64,Result.toState,SymState.toState_getMem,b3c64Sym.res,memEval,Addr.eval,E.eval,
      BinOp.eval,toSlot,lx,ly,lz]

theorem test (s : MachineState) (pc : s.pc=0x3c5c#64) (slot : Option (Fin 49)) (node : Nat)
    (toSlot : s.getReg .x17=addrOf slot) (v : valAt true s node) :
    let flag:=s.getReg .x6
    ∃t k,Steps signImage s k k t ∧ k≤6 ∧ t.pc=0x3c88#64 ∧ (∀z,t.getReg z=s.getReg z) ∧
      ∀q,t.getMem q=put (if flag=0#64 then mkClip slot node else none) s.getMem q := by
  intro flag
  let u:=b3c5c s
  let t:=b3c60 u
  have P:=b3c5c_steps s pc (by trivial)
  have ro (r : Reg) : u.getReg r=s.getReg r:=by cases r <;>rfl
  have rt (r : Reg) : t.getReg r=s.getReg r:=by cases r <;>rfl
  have first : u.pc=(if s.getReg .x17==0#64 then 0x3c88#64 else 0x3c60#64) := by rfl
  have second : t.pc=(if flag != 0#64 then 0x3c88#64 else 0x3c64#64) := by rfl
  cases slot with
  | none =>
    change s.getReg .x17=0#64 at toSlot
    by_cases zero : flag=0#64
    · refine ⟨u,1,P,by decide,?_,ro,?_⟩
      · simpa [zero,toSlot,bne_iff_ne] using first
      · intro q;simp [zero,put,mkClip] <;> rfl
    · refine ⟨u,1,P,by decide,?_,ro,?_⟩
      · simpa [zero,toSlot,bne_iff_ne] using first
      · intro q;simp [zero,put,mkClip] <;> rfl
  | some i =>
    have ptrNZ : s.getReg .x17≠0#64:=toSlot.trans_ne (offset_nonzero i)
    by_cases zero : flag=0#64
    · have up : u.pc=0x3c60#64:=by simpa [zero,ptrNZ,bne_iff_ne] using first
      have tp : t.pc=0x3c64#64:=by simpa [zero,ptrNZ,bne_iff_ne] using second
      obtain ⟨R,rp,rm⟩:=record t tp i node ((rt _).trans toSlot) v
      refine ⟨b3c64 t,6,(P.trans (b3c60_steps u up (by trivial))).trans R,by decide,rp,by intro z;cases z <;>rfl,?_⟩
      intro q
      rw [if_pos zero]
      exact rm q
    · have up : u.pc=0x3c60#64:=by simpa [zero,ptrNZ,bne_iff_ne] using first
      refine ⟨t,2,P.trans (b3c60_steps u up (by trivial)),by decide,?_,rt,?_⟩
      · simpa [zero,ptrNZ,bne_iff_ne] using second
      · intro q;simp [zero,put,mkClip] <;> rfl
#print axioms test
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeClipGuardEnd
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeClipGuardLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 TreeChain TreeBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
private theorem record (s : MachineState) (p : s.pc=0x3c4c#64) (i : Fin 49) (node : Nat)
    (toSlot : s.getReg .x17=Inner.openAddr i.val) (v : valAt true s node) :
    Steps signImage s 4 4 (b3c4c s) ∧ (b3c4c s).pc=0x3bc8#64 ∧
    (∀q,(b3c4c s).getMem q=put (some (i,node)) s.getMem q) := by
  obtain ⟨lx,ly,lz⟩:=v
  change s.getReg .x28=nodeLo node at lx
  change s.getReg .x29=nodeMiddle node false at ly
  change s.getReg .x7=nodeHigh node false at lz
  refine ⟨b3c4c_steps s p ?_,rfl,?_⟩
  · simp [Result.obligs,b3c4cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,toSlot] <;> clear toSlot <;> revert i <;> decide +kernel
  · intro q
    simp [put,b3c4c,Result.toState,SymState.toState_getMem,b3c4cSym.res,memEval,Addr.eval,E.eval,
      BinOp.eval,toSlot,lx,ly,lz]

theorem test (s : MachineState) (pc : s.pc=0x3c44#64) (slot : Option (Fin 49)) (node : Nat)
    (toSlot : s.getReg .x17=addrOf slot) (v : valAt true s node) :
    let flag:=s.getReg .x30
    ∃t k,Steps signImage s k k t ∧ k≤6 ∧ t.pc=0x3bc8#64 ∧ (∀z,t.getReg z=s.getReg z) ∧
      ∀q,t.getMem q=put (if flag=0#64 then mkClip slot node else none) s.getMem q := by
  intro flag
  let u:=b3c44 s
  let t:=b3c48 u
  have P:=b3c44_steps s pc (by trivial)
  have ro (r : Reg) : u.getReg r=s.getReg r:=by cases r <;>rfl
  have rt (r : Reg) : t.getReg r=s.getReg r:=by cases r <;>rfl
  have first : u.pc=(if s.getReg .x17==0#64 then 0x3bc8#64 else 0x3c48#64) := by rfl
  have second : t.pc=(if flag != 0#64 then 0x3bc8#64 else 0x3c4c#64) := by rfl
  cases slot with
  | none =>
    change s.getReg .x17=0#64 at toSlot
    by_cases zero : flag=0#64
    · refine ⟨u,1,P,by decide,?_,ro,?_⟩
      · simpa [zero,toSlot,bne_iff_ne] using first
      · intro q;simp [zero,put,mkClip] <;> rfl
    · refine ⟨u,1,P,by decide,?_,ro,?_⟩
      · simpa [zero,toSlot,bne_iff_ne] using first
      · intro q;simp [zero,put,mkClip] <;> rfl
  | some i =>
    have ptrNZ : s.getReg .x17≠0#64:=toSlot.trans_ne (offset_nonzero i)
    by_cases zero : flag=0#64
    · have up : u.pc=0x3c48#64:=by simpa [zero,ptrNZ,bne_iff_ne] using first
      have tp : t.pc=0x3c4c#64:=by simpa [zero,ptrNZ,bne_iff_ne] using second
      obtain ⟨R,rp,rm⟩:=record t tp i node ((rt _).trans toSlot) v
      refine ⟨b3c4c t,6,(P.trans (b3c48_steps u up (by trivial))).trans R,by decide,rp,by intro z;cases z <;>rfl,?_⟩
      intro q
      rw [if_pos zero]
      exact rm q
    · have up : u.pc=0x3c48#64:=by simpa [zero,ptrNZ,bne_iff_ne] using first
      refine ⟨t,2,P.trans (b3c48_steps u up (by trivial)),by decide,?_,rt,?_⟩
      · simpa [zero,ptrNZ,bne_iff_ne] using second
      · intro q;simp [zero,put,mkClip] <;> rfl
#print axioms test
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeClipGuardLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev flagR (g last : Bool) : Reg := if last then digitR g else tick g
theorem test_raw (g last : Bool) (s : MachineState) (pc : s.pc=atChoice g last) (slot : Option (Fin 49)) (node : Nat)
    (toSlot : s.getReg (slotR g)=addrOf slot) (v : valAt g s node) :
    ∃t k,Steps signImage s k k t ∧ k≤6 ∧ t.pc=afterChoice g last ∧ (∀z,t.getReg z=s.getReg z) ∧
      ∀q,t.getMem q=put (if s.getReg (flagR g last)=0#64 then mkClip slot node else none) s.getMem q := by
  cases g <;> cases last
  · exact TreeClipChildLoop.test s pc slot node toSlot v
  · exact TreeClipChildEnd.test s pc slot node toSlot v
  · exact TreeClipGuardLoop.test s pc slot node toSlot v
  · exact TreeClipGuardEnd.test s pc slot node toSlot v
private theorem preserve_loc (s : MachineState) (c : Clip) : put c s.getMem 0x1b00d8#64=s.getMem 0x1b00d8#64 := by
  cases c with
  | none => rfl
  | some p =>
    obtain ⟨i,x⟩:=p
    have H : ∀j : Fin 49, 0x1b00d8#64≠Inner.openAddr j.val+16#64 ∧ 0x1b00d8#64≠Inner.openAddr j.val+8#64 ∧ 0x1b00d8#64≠Inner.openAddr j.val := by decide +kernel
    simp only [put,if_neg (H i).1,if_neg (H i).2.1,if_neg (H i).2.2]
theorem choose (g last : Bool) (n : Fin 5) (s : MachineState) (pos tag cap tap j node : Nat)
    (slot : Option (Fin 49)) (env : Cursor g n pos tag cap tap slot j node s) (pc : s.pc=atChoice g last)
    (atLast : last=true → j=cap) (fits : tap≤cap) (small : cap≤16) (room : j≤cap) :
    ∃t k,Steps signImage s k k t ∧ k≤6 ∧ t.pc=afterChoice g last ∧ Cursor g n pos tag cap tap slot j node t ∧
      (∀z,t.getReg z=s.getReg z) ∧ Masked g n s t (if j=tap then mkClip slot node else none) := by
  obtain ⟨t,k,E,price,ep,regs,mem⟩:=test_raw g last s pc slot node env.dest env.value
  have flag : s.getReg (flagR g last)=0#64 ↔ j=tap := by
    cases last
    · change s.getReg (tick g)=0#64 ↔ _
      rw [env.count,zero_count _ _ (by omega) (by omega)]
      exact eq_comm
    · change s.getReg (digitR g)=0#64 ↔ _
      rw [env.digit,zero_digit cap tap small fits,atLast rfl]
  simp only [if_congr flag rfl rfl] at mem
  have whereId:=(mem 0x1b00d8#64).trans (preserve_loc s _)
  have fixed:=keep_fixed env.toFixed (fun z _=>regs z) whereId
  have z:=env.value
  exact ⟨t,k,E,price,ep,⟨fixed,(regs _).trans env.count,(regs _).trans env.tagged,
    (regs _).trans z.1,(regs _).trans z.2.1,(regs _).trans z.2.2⟩,regs,fun q _=>mem q⟩
#print axioms choose
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeChain
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeInputs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
abbrev w (x : Nat) : Word := .ofNat 64 x
abbrev previous (r : Fin 12) (j : Nat) := w (0x680000+6144*((r.val+1)%2)+24*j)
abbrev guardAddr (j : Nat) := w (0x610000+24*j)
abbrev childId (o j : Nat) := (o%16)*16+j
abbrev guardId (r : Fin 12) (o j : Nat) := o*2^(rowDepth r)+j
abbrev get (a : Array Nat) (i : Nat) := a[i]?.getD 0
def guardAt (s : MachineState) (p : Word) (x : Nat) : Prop :=
  s.getMem p=PacketContract.field x 0 ∧ s.getMem (p+8)=PacketContract.field x 1 ∧ s.getMem (p+16)=PacketContract.field x 2
structure Input (s : MachineState) (d : Decoded) (r : Fin 12) (next guards : Array Nat) : Prop where
  data : TreeTable.Material s d
  prev : ∀o<nOwners d r,∀j<2^(rowDepth r),r.val≠11 →
    Inner.NodeMem s (previous r (childId o j)) (get next (childId o j))
  guard : ∀o<nOwners d r,∀j<2^(rowDepth r),guarded r=true →
    guardAt s (guardAddr (guardId r o j)) (get guards (guardId r o j))
  guardBound : ∀o<nOwners d r,∀j<2^(rowDepth r),guarded r=true → get guards (guardId r o j)<2^113*36079
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeInputs
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleSpec OracleComp
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
abbrev w (n:Nat):Word:=.ofNat 64 n
abbrev groupCount (r:Fin 12):Nat:=if r.val=5 then 8 else 4
abbrev guardRanges : List (Nat×Nat):=[(0x160000,0x162040),(0x610000,0x628000),(0xdff980,0xdffea0)]
def KeyAt (s:MachineState) (sk:SecretKey):Prop:=s.getMem 0#64=sk.extractLsb' 0 64 ∧ s.getMem 8#64=sk.extractLsb' 64 64
structure GuardOutput (r:Fin 12) (s t:MachineState) (tape:Array Nat) (c:ExecCost):Prop where
 pc:t.pc=0x3390#64
 stack:t.getReg .x2=0xdffea0#64
 kept:∀q k,TreeFrame.slot q=some k → t.getReg q=s.getReg q
 frame:MemEqOutside guardRanges s t
 count:tape.size=512*groupCount r
 value:∀i,i<512*groupCount r→TreeInputs.guardAt t (TreeInputs.guardAddr i) (TreeInputs.get tape i)
 bound:∀i,i<512*groupCount r→TreeInputs.get tape i<2^113*36079
 calls:c.calls=258*groupCount r
 blocks:c.blocks=258*groupCount r
 cycles:c.cycles≤42000000
 order:c.steps≤c.cycles
def GuardCall : Prop := ∀(d:Decoded)(r:Fin 12),guarded r=true → ∀(sk:SecretKey)(s:MachineState),
 s.pc=0x103c#64 → s.getReg .x1=0x3390#64 → s.getReg .x2=0xdffea0#64 →
 s.getReg .x10=46#64 → s.getReg .x11=w r.val → s.getReg .x12=w (F5Caps2833.Address.flat d.position) →
 s.getReg .x13=w (groupCount r) → s.getReg .x14=0x610000#64 → KeyAt s sk → WotsRank.Machine.Loaded true s →
 SimRun signImage s (guardTape (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) sk d r) 30000000
   (fun t tape c=>GuardOutput r s t tape c)
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer OracleComp OracleSpec WotsRank.Machine F5Caps2833.Address
open F5_2871.Machine.Base F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

theorem final_regs (entry s:MachineState) (pr:saved entry s) (link:entry.getReg .x1=0x3390#64):
    let t:=retBlockState s
    t.pc=0x3390#64 ∧ t.getReg .x2=0xdffea0#64 ∧ ∀q k,TreeFrame.slot q=some k→t.getReg q=entry.getReg q:=by
  have at0:=pr.1 0
  change s.getMem 0xdffe98#64=entry.getReg .x1 at at0
  have at1:=at0.trans link
  have restored : ∀i:Fin 11,(retBlockState s).getReg (savedReg i)=entry.getReg (savedReg i):=by
    intro i;apply Eq.trans _ (pr.1 i);fin_cases i <;>rfl
  refine ⟨?_,rfl,?_⟩
  · change (s.getMem 0xdffe98#64 &&& 0xfffffffffffffffe#64)=0x3390#64;rw [at1];rfl
  · intro q k slot;cases q <;>try contradiction
    all_goals first|exact restored 0|exact restored 1|exact restored 2|exact restored 3|exact restored 4|exact restored 5|exact restored 6|exact restored 7|exact restored 8|exact restored 9|exact restored 10|exact pr.2.1|exact pr.2.2

theorem guard_call : SignerRows.GuardCall:=by
  intro d r on sk s pc link sp tag row pos many out key rom
  obtain ⟨u,first,up,ctrl,save,fr⟩:=boot s r (flat d.position) pc sp tag row pos many out
  have preserved (a:Word) (lo:a.toNat<0xdffe48 ∨ 0xdffea0≤a.toNat):u.getMem a=s.getMem a:=
    fr a (fun z hz=>by rcases List.mem_singleton.mp hz with rfl;exact lo)
  have lim:∀i:Fin 12,0<groups i ∧ groups i≤8:=by decide
  have env:Ready s sk d r 0 u #[]:=⟨by rw [if_neg (by have z:=lim r;omega)];exact up,ctrl,save,
    ⟨rfl,by intro i hi;omega,by intro i hi;omega⟩,⟨(preserved 0 (by decide)).trans key.1,(preserved 8 (by decide)).trans key.2⟩,
    SignerGate.preserve_rom rom (fun a h=>preserved a (by omega))⟩
  have mid:=group_loop s sk d r (groups r) 0 (by omega) u #[] env
  have all':=mid.then_steps (f:=retBlockState) (k:=13) (cyc:=13) (fun t vals c h _=>
    retBlock_run t (by simpa only [Nat.zero_add,if_true] using h.post.pc) h.post.control.ptr)
  rw [program sk d r on]
  apply (SimRun.steps_then first all').conseq (by have z:=lim r;change 31+(3505000*groups r+13)≤30000000;omega)
  rintro t vals c ⟨c2,⟨v,c1,h,_,rfl,rfl⟩,_,rfl⟩ _
  have bank:=h.post.bank;rw [Nat.zero_add] at bank
  obtain ⟨atPc,stk,held⟩:= final_regs s v h.post.savedRegs link
  have outside:MemEqOutside wide s u:=by
    intro a af;apply preserved;have b:=af (0xdff980,0xdffea0) (by decide);dsimp at b;omega
  have fused:=outside.trans h.frame
  have bound:=lim r
  refine ⟨atPc,stk,held,fused,bank.size,?_,bank.bound,?_,?_,?_,?_⟩
  · intro i hi
    have mem:=bank.cells i hi
    have eq (k:Fin 3):cell i k.val=TreeInputs.guardAddr i+w (8*k.val):=by unfold cell TreeInputs.guardAddr w TreeInputs.w;rw [←BitVec.ofNat_add]
    unfold TreeInputs.guardAt
    have m0:=mem 0;have m1:=mem 1;have m2:=mem 2
    rw [eq] at m1 m2
    have e0:cell i (0:Fin 3).val=TreeInputs.guardAddr i:=by simp [cell,TreeInputs.guardAddr,w,TreeInputs.w]
    rw [e0] at m0
    exact ⟨m0,m1,m2⟩
  · simpa [ExecCost.add] using h.calls
  · simpa [ExecCost.add] using h.blocks
  · have c:=h.cycles;dsimp [ExecCost.add];omega
  · have c:=h.order;dsimp [ExecCost.add];omega
#print axioms guard_call
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
end
