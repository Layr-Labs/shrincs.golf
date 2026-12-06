import ShrincsGolfCandidate.Caps2833.Forest.DecodedState
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterFrame
import ShrincsGolfCandidate.Caps2833.Forest.PrefixSupport
import ShrincsGolfCandidate.Caps2833.Forest.RomParams
import ShrincsGolfCandidate.Caps2833.Forest.InnerBlocks.Body00
import ShrincsGolfCandidate.Caps2833.Forest.InnerSideChain
import ShrincsGolfCandidate.Caps2833.Forest.Packing
import ShrincsGolfCandidate.Caps2833.Forest.VerifyABI
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterSlots

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Verify.Parameters
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

theorem gate_data (s : MachineState) (ro : Verify.Initial.ReadOnly s) : gateTableAt s := by
  constructor
  · have word:=get64 (s:=s) ro 429560 (by decide) (by decide)
    apply BitVec.eq_of_toNat_eq
    exact word.trans (show rom 429560 64=0x093f040103010101 from by decide +kernel)
  · have word:=get64 (s:=s) ro 429568 (by decide) (by decide)
    apply BitVec.eq_of_toNat_eq
    exact word.trans (show rom 429568 64=0x0f090909090a05cc from by decide +kernel)
#print axioms gate_data
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical Forest
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
def shapeOff (r : Bool) (i : Fin 12) := 0xffd726-16337216+12*r.toNat+i.val
def capOff (r : Bool) (i : Fin 12) (k : Fin 5) := 0xffd708-16337216+5*shape r i+k.val
private theorem table_values : ∀(r : Bool)(j : Fin 12)(k : Fin 5),
    RomParams.raw false (shapeOff r j) 8=shape r j ∧
    RomParams.raw false (capOff r j k) 8=(rowCaps r j)[k.val]?.getD 0 ∧
    RomParams.locationAt false (shapeOff r j)=word (0xffd726+12*r.toNat+j.val) ∧
    RomParams.locationAt false (capOff r j k)=capAddr r j+word k.val ∧
    shapeOff r j<440000 ∧ capOff r j k<440000 := by decide +kernel

theorem data_table {s : MachineState} (ro : Verify.Initial.ReadOnly s) (r : Bool) (j : Fin 12) (k : Fin 5) :
    s.getByte (word (0xffd726+12*r.toNat+j.val))=.ofNat 8 (shape r j) ∧
    s.getByte (capAddr r j+word k.val)=.ofNat 8 ((rowCaps r j)[k.val]?.getD 0) := by
  obtain ⟨v0,v1,ad0,ad1,h0,h1⟩:=table_values r j k
  have H:=RomParams.byte (Verify.Parameters.loaded ro) _ h0
  have G:=RomParams.byte (Verify.Parameters.loaded ro) _ h1
  rw [ad0,v0] at H
  rw [ad1,v1] at G
  exact ⟨by rw [←H,BitVec.ofNat_toNat,BitVec.setWidth_eq],by rw [←G,BitVec.ofNat_toNat,BitVec.setWidth_eq]⟩

theorem opening (d : Decoded) (m : Wire.Material) (s : MachineState) (out : Wire.RV.outputAt s d.route m) (j : Fin 49) :
    NodeMem s (openAddr j.val) (openWord d m j.val) := by
  let i : Fin 172 := ⟨j.val,by have H:=j.isLt;omega⟩
  have hj : j.val<50 := by have H:=j.isLt;omega
  have good : j.val<52+d.route.toNat := by omega
  have x : openWord d m j.val=m.nodes i := by
    unfold openWord openAt;rw [dif_pos good]
    change Wire.atN m.nodes (fi j.val)=_
    rw [fi,if_pos hj];exact Wire.atN_fin m.nodes i
  have addr : Wire.RV.slot d.route i.val=0x190000+24*j.val := if_pos hj
  have shift : Wire.RV.shift d.route i.val=14 := if_pos hj
  obtain ⟨v0,v1,v2⟩:=out.1 i
  change Wire.RV.atWord s (Wire.RV.slot d.route i.val) (m.nodes i) at v0
  unfold Wire.RV.atWord at v0 v1 v2
  rw [addr] at v0 v1 v2
  rw [shift] at v1 v2
  have a8 : BitVec.ofNat 64 (0x190000+24*j.val+8)=openAddr j.val+8 := BitVec.ofNat_add .. 
  have a16 : BitVec.ofNat 64 (0x190000+24*j.val+16)=openAddr j.val+16 := BitVec.ofNat_add .. 
  rw [a8] at v1;rw [a16] at v2
  rw [x]
  refine ⟨v0,v1.trans (congrArg word ?_),v2.trans (congrArg word ?_)⟩
  · change m.nodes i/2^64%2^48+(m.nodes i/2^112%2^14)*2^48=m.nodes i/2^64%2^62
    omega
  · change m.nodes i/2^112/2^14=m.nodes i/2^126
    rw [Nat.div_div_eq_div_mul,show 2^112*2^14=2^126 by decide]

theorem DataAt.of_sources {d : Decoded} {m : Wire.Material} {s : MachineState} (env : DecodedState s d)
    (out : Wire.RV.outputAt s d.route m) (rom : Verify.Initial.ReadOnly s) : DataAt d m s :=
  ⟨env,fun j=>(data_table rom d.route j 0).1,fun j k=>(data_table rom d.route j k).2,opening d m s out⟩
#print axioms DataAt.of_sources
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical InnerBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
structure RowsDone (d : Decoded) (m : Wire.Material) (cur : Nat) (s : MachineState) : Prop where
  fixed : Header s
  data : DataAt d m s
  pc : s.pc=0x2fc8#64
  node : NodeAt s cur

theorem advance_row (d : Decoded) (m : Wire.Material) (r : Fin 12) (cur : Nat) (s : MachineState)
    (env : RowExit d m r cur s) :
    ∃t,Steps verifyImage s 6 6 t ∧ (∀q,t.getMem q=s.getMem q) ∧
       (if r.val=0 then RowsDone d m cur t else RowAt d m ⟨r.val-1,by have :=r.isLt;omega⟩ cur t) := by
  let t:=b2b84 s
  have E := b2b84_steps s env.pc (stackValid_sound s _ env.fixed.stack _ (by decide +kernel))
  have reg : RegsPreserved [.x10,.x22,.x28,.x18] s t:=SymState.regsPreserved (by decide) s _
  have mem : ∀q,t.getMem q=s.getMem q:=fun _=>rfl
  have fixed:=env.fixed.keep (by intro a ha;apply reg;revert ha;cases a <;>decide) (fun q _=>mem q)
  have data:=env.data.keep (fun q _=>mem q)
  have node : NodeAt t cur:=⟨(reg _ (by decide)).trans env.node.1,(reg _ (by decide)).trans env.node.2.1,(reg _ (by decide)).trans env.node.2.2⟩
  have finite : ∀i : Fin 12,(word i.val==0#64)=decide (i.val=0) ∧ (i.val≠0 →
       word i.val+0xffffffffffffffff#64=word (i.val-1) ∧
       word (4+256*i.val)+0xffffffffffffff00#64=word (4+256*(i.val-1)) ∧
       word (12+256*i.val)+0xffffffffffffff00#64=word (12+256*(i.val-1))) := by decide +kernel
  have pc : t.pc=(if r.val=0 then 0x2fc8#64 else 0x2b9c#64):=by
    change (if (s.getReg .x1==0#64) then 0x2fc8#64 else 0x2b9c#64)=_
    rw [env.row,(finite r).1];simp
  refine ⟨t,E,mem,?_⟩
  split
  next z => exact ⟨fixed,data,by simpa [z] using pc,node⟩
  next nz =>
    obtain ⟨i,g,pre⟩:=(finite r).2 nz
    refine ⟨fixed,data,by simpa [nz] using pc,?_,rfl,?_,?_,node⟩
    · change s.getReg .x1+0xffffffffffffffff#64=_;rw [env.row,i]
    · change s.getMem (s.getReg .x2+32#64)+0xffffffffffffff00#64=_
      rw [env.fixed.stack];have saved : s.getMem (forestSp+32#64)=word (4+256*r.val):=env.saved
      rw [saved,g]
    · change s.getReg .x28+0xffffffffffffff00#64=_;rw [env.prefixBase,pre]

private theorem boot_data {d : Decoded} {m : Wire.Material} {s t : MachineState} (data : DataAt d m s)
    (mem : MemEqOutside [(0xdffe90,0xdffeb0)] s t) : DataAt d m t := by
  let far (a : Word) : Prop := a.toNat<0xdffe90 ∨ 0xdffeb0≤a.toNat
  have keep (a : Word) (ha : far a):t.getMem a=s.getMem a:=mem a (fun rng hr=>by rcases List.mem_singleton.mp hr with rfl;exact ha)
  have byte (a : Word) (ha : far (alignToDword a)):t.getByte a=s.getByte a:=by unfold MachineState.getByte;rw [keep _ ha]
  have u32 (a : Word) (ha : far (alignToDword a)):t.getWord32 a=s.getWord32 a:=by unfold MachineState.getWord32;rw [keep _ ha]
  have tab : ∀r : Bool, ∀j : Fin 12,∀k : Fin 5,
       far (alignToDword (word (0xffd726+12*r.toNat+j.val))) ∧ far (alignToDword (capAddr r j+word k.val)) ∧
       far (alignToDword (0x1b000c#64+word (4*j.val))) ∧ far (alignToDword (0x1b003c#64+word (4*j.val))) ∧
       far (alignToDword (0x1b006c#64+word (4*j.val))) ∧ far (alignToDword (0x1b009c#64+word (5*j.val+k.val))) := by
    unfold far;decide +kernel
  have op : ∀i : Fin 49,far (openAddr i.val) ∧ far (openAddr i.val+8) ∧ far (openAddr i.val+16):=by unfold far;decide +kernel
  let e:=data.decoded
  refine ⟨⟨(u32 _ (by decide)).trans e.height,(u32 _ (by decide)).trans e.owner,(u32 _ (by decide)).trans e.route,?_,?_,?_,?_,(keep _ (by decide)).trans e.position⟩,
    fun j=>(byte _ (tab _ j 0).1).trans (data.shapes j),fun j k=>(byte _ (tab _ j k).2.1).trans (data.caps j k),?_⟩
  · intro j;exact (u32 _ (tab d.route j 0).2.2.1).trans (e.owners j)
  · intro j;exact (u32 _ (tab d.route j 0).2.2.2.1).trans (e.leaves j)
  · intro j;exact (u32 _ (tab d.route j 0).2.2.2.2.1).trans (e.offsets j)
  · intro j k;exact (byte _ (tab d.route j k).2.2.2.2.2).trans (e.digits j k)
  · intro i;obtain ⟨x,y,z⟩:=data.openings i
    exact ⟨(keep _ (op i).1).trans x,(keep _ (op i).2.1).trans y,(keep _ (op i).2.2).trans z⟩

theorem boot_rows (d : Decoded) (m : Wire.Material) (s : MachineState) (p : s.pc=0x2b1c#64) (sp : s.getReg .x2=forestSp)
    (ptr : s.getReg .x9=0x1b00d8#64) (cl : s.getReg .x8=0x1080#64) (fs : s.getReg .x18=0x1b0000#64)
    (state : DecodedState s d) (material : Wire.RV.outputAt s d.route m) (rom : Verify.Initial.ReadOnly s) :
    ∃t,Steps verifyImage s 26 26 t ∧ RowAt d m 11 0 t ∧ MemEqOutside [(0xdffe90,0xdffeb0)] s t := by
  obtain ⟨run,pc,f,row,seed,pre,x,y,z,frame⟩:=init_rows s p sp ptr cl fs
  have keep : (bootState s).getReg .x18=s.getReg .x18:=rfl
  exact ⟨_,run,⟨f,boot_data (DataAt.of_sources state material rom) frame,pc,row,keep.trans fs,seed,pre,x,y,z⟩,frame⟩
#print axioms advance_row
#print axioms boot_rows
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical OracleComp OracleSpec
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

def rowsList : (n : Nat) → n≤12 → List (Fin 12)
  | 0,_ => []
  | n+1,h => ⟨n,by omega⟩ :: rowsList n (by omega)
def rowsState (d : Decoded) (m : Wire.Material) (n : Nat) (bound : n≤12) (cur : Nat) (s : MachineState) : Prop :=
  if n=0 then RowsDone d m cur s else RowAt d m ⟨n-1,by omega⟩ cur s
abbrev feeSum (route : Bool) (rs : List (Fin 12)) := (rs.map (fun r=>publishedRowFee route r)).sum
abbrev stepSum (route : Bool) (rs : List (Fin 12)) := (rs.map (rowSteps route)).sum
abbrev cycleSum (route : Bool) (rs : List (Fin 12)) := (rs.map (rowCycles route)).sum

theorem row_then_advance (raw : BitVec 256) (d : Decoded) (hit : decode raw=some d)
    (m : Wire.Material) (r : Fin 12) (cur : Nat) (s : MachineState) (env : RowAt d m r cur s) :
    SimRun verifyImage s (rowM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) d (openWord d m) cur r)
      (rowSteps d.route r) (fun t x c=>rowsState d m r.val (Nat.le_of_lt r.isLt) x t ∧ workFrame s t ∧
        c.cycles≤rowCycles d.route r ∧ c.calls=publishedRowFee d.route r ∧ c.blocks=publishedRowFee d.route r ∧ c.steps≤c.cycles) := by
  have P:=row_run raw d hit m r cur s env
  apply (SimRun.then_steps_var (M:=6) (Q:=fun t x c=>rowsState d m r.val _ x t ∧ workFrame s t ∧
    c.cycles≤rowCycles d.route r ∧ c.calls=publishedRowFee d.route r ∧ c.blocks=publishedRowFee d.route r ∧ c.steps≤c.cycles) P ?_).conseq (by unfold rowSteps;omega)
      (fun _ _ _ a _ => a)
  rintro t x c ⟨e,fr,price,calls,blocks,lo⟩ _
  obtain ⟨u,T,mem,ready⟩:=advance_row d m r x t e
  refine ⟨6,6,u,Nat.le_refl _,T,ready,fr.trans (fun q _=>mem q),?_,?_,?_,?_⟩ <;> dsimp only [ExecCost.add,rowCycles] <;> omega

theorem fold_rows (raw : BitVec 256) (d : Decoded) (hit : decode raw=some d) (m : Wire.Material)
    (n : Nat) : ∀bound : n≤12, ∀cur s, rowsState d m n bound cur s →
    let rs:=rowsList n bound
    SimRun verifyImage s (rs.foldlM (rowM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) d (openWord d m)) cur)
      (stepSum d.route rs) (fun t x c=>RowsDone d m x t ∧ workFrame s t ∧ c.cycles≤cycleSum d.route rs ∧
        c.calls=feeSum d.route rs ∧ c.blocks=feeSum d.route rs ∧ c.steps≤c.cycles) := by
  induction n with
  | zero =>
    intro h cur s env rs
    change SimRun verifyImage s (pure cur) 0 _
    apply (SimRun.of_steps_val cur (Steps.refl (image:=verifyImage) s)).conseq (Nat.le_refl _)
    rintro u x c ⟨rfl,rfl,rfl⟩ _
    exact ⟨env,MemEqOutside.refl _ _,Nat.le_refl _,rfl,rfl,Nat.le_refl _⟩
  | succ n ih =>
    intro h cur s env rs
    let r : Fin 12 := ⟨n,by omega⟩
    let tail:=rowsList n (by omega)
    have E : RowAt d m r cur s:=env
    have H:=row_then_advance raw d hit m r cur s E
    change SimRun verifyImage s ((r::tail).foldlM _ cur) _ _
    rw [List.foldlM_cons]
    refine (H.bind (ideal₂:=fun x=>tail.foldlM (rowM (m:=OracleComp HashSpec) (fun q=>HashSpec.query q) d (openWord d m)) x)
      (P₂:=fun a _ _ t x c=>RowsDone d m x t ∧ workFrame a t ∧ c.cycles≤cycleSum d.route tail ∧
        c.calls=feeSum d.route tail ∧ c.blocks=feeSum d.route tail ∧ c.steps≤c.cycles)
      (m₂:=stepSum d.route tail) ?_).conseq (Nat.le_refl _) ?_
    · rintro a x c ⟨ready,_,_,_,_,_⟩ _
      exact ih (by omega) x a ready
    · rintro u x c ⟨a,y,c1,c2,⟨_,f,p1,a1,b1,l1⟩,_,⟨done,g,p2,a2,b2,l2⟩,_,rfl⟩ _
      change RowsDone d m x u ∧ workFrame s u ∧ c1.cycles+c2.cycles≤rowCycles d.route r+cycleSum d.route tail ∧
        c1.calls+c2.calls=publishedRowFee d.route r+feeSum d.route tail ∧ c1.blocks+c2.blocks=publishedRowFee d.route r+feeSum d.route tail ∧
        c1.steps+c2.steps≤c1.cycles+c2.cycles
      exact ⟨done,f.trans g,by omega,by omega,by omega,by omega⟩
#print axioms fold_rows
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical OracleComp OracleSpec
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
abbrev rowRanges : List (Nat×Nat) := [(0xdffe90,0xdfff98)]
abbrev rowProgram (d : Decoded) (m : Wire.Material) : OracleComp HashSpec Nat :=
  (List.finRange 12).reverse.foldlM (rowM (fun q=>HashSpec.query q) d (openWord d m)) 0

private theorem combine_frame {s u t : MachineState} (boot : MemEqOutside [(0xdffe90,0xdffeb0)] s u)
    (rows : workFrame u t) : MemEqOutside rowRanges s t := by
  intro a ha
  have far:=ha (0xdffe90,0xdfff98) (by simp)
  have f1 : ∀r∈[(0xdffe90,0xdffeb0)],a.toNat<r.1 ∨ r.2≤a.toNat := by
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    rcases far with h|h
    · exact Or.inl h
    · exact Or.inr ((by decide : 0xdffeb0≤0xdfff98).trans h)
  have f2 : ∀r∈workRanges,a.toNat<r.1 ∨ r.2≤a.toNat := by
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    rcases far with h|h
    · exact Or.inl (h.trans_le (by decide))
    · exact Or.inr h
  exact (rows a f2).trans (boot a f1)

theorem run (raw : BitVec 256) (d : Decoded) (hit : decode raw=some d) (m : Wire.Material)
    (s : MachineState) (p : s.pc=0x2b1c#64) (sp : s.getReg .x2=forestSp)
    (ptr : s.getReg .x9=0x1b00d8#64) (cl : s.getReg .x8=0x1080#64) (fs : s.getReg .x18=0x1b0000#64)
    (state : DecodedState s d) (material : Wire.RV.outputAt s d.route m) (rom : Verify.Initial.ReadOnly s) :
    SimRun verifyImage s (rowProgram d m) 23574 (fun t x c=>RowsDone d m x t ∧ MemEqOutside rowRanges s t ∧
      c.cycles≤105316 ∧ c.calls=(if d.route then 521 else 520) ∧ c.blocks=(if d.route then 521 else 520) ∧ c.steps≤c.cycles) := by
  obtain ⟨a,A,env,fa⟩:=boot_rows d m s p sp ptr cl fs state material rom
  let rs := rowsList 12 (by decide)
  have rs_eq : rs=(List.finRange 12).reverse := by decide +kernel
  have sizes : ∀route : Bool, 26+stepSum route rs≤23574 ∧ 26+cycleSum route rs≤105316 ∧
    feeSum route rs=(if route then 521 else 520) := by decide +kernel
  obtain ⟨cost1,cost2,fees⟩:=sizes d.route
  have F:=fold_rows raw d hit m 12 (by decide) 0 a env
  unfold rowProgram
  rw [←rs_eq]
  apply (SimRun.steps_then A F).conseq cost1
  rintro t x c ⟨b,⟨ready,frame,price,calls,blocks,lo⟩,_,rfl⟩ _
  refine ⟨ready,combine_frame fa frame,?_,?_,?_,?_⟩
  · change 26+b.cycles≤105316
    change b.cycles≤cycleSum d.route rs at price
    omega
  · change 0+b.calls=_
    exact (Nat.zero_add _).trans (calls.trans fees)
  · change 0+b.blocks=_
    exact (Nat.zero_add _).trans (blocks.trans fees)
  · change 26+b.steps≤26+b.cycles
    omega
#print axioms run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Inner
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 250000

theorem hmsg_dispatch (s : MachineState) (pc : s.pc=0x2a3c#64) (sp : s.getReg .x2=forestSp)
    (salt : Nat) (msg : Message) (hs : SaltAt s salt) (hm : MsgAt s msg)
    (ro : Verify.Initial.ReadOnly s) (saved : s.getMem 0xdffff8#64=0x100c#64) :
    SimRun verifyImage s (qQuery (hmsgQuery salt msg)) 52 (fun t ans c =>
      MemEqOutside [(0xdfff18,0xdfff98)] s t ∧
      (if (decode ans).isNone then
        t.pc=0x100c#64 ∧ t.getReg .x1=0x100c#64 ∧ t.getReg .x2=0xe00000#64 ∧ t.getReg .x10=1#64 ∧
        c=⟨52,51+ORACLE_QUERY_RISCV_CYCLES,1,1⟩
      else t.pc=0x2ad0#64 ∧ t.getReg .x2=forestSp ∧
        (t.getMem 0xdfff18#64=ans.extractLsb' (64*0) 64 ∧ t.getMem 0xdfff20#64=ans.extractLsb' (64*1) 64 ∧
         t.getMem 0xdfff28#64=ans.extractLsb' (64*2) 64 ∧ t.getMem 0xdfff30#64=ans.extractLsb' (64*3) 64) ∧ c=⟨37,36+ORACLE_QUERY_RISCV_CYCLES,1,1⟩)) := by
  apply (hmsg_gate s pc sp salt msg hs hm (gate_data s ro)).then_steps_var (M:=15)
  rintro t ans c ⟨rpc,flag,mem,regs,rfl⟩ _
  have bound : MemEqOutside [(0xdfff18,0xdfff98)] s t :=
    fun a outside=>(mem a).trans (hmsg_frame s sp ans a outside)
  have tsp : t.getReg .x2=forestSp := by
    rw [regs .x2 (by decide),writeHash_getReg]
    exact sp
  by_cases reject : (decode ans).isNone=true
  · rw [if_pos reject] at rpc
    have link : t.getMem 0xdffff8#64=0x100c#64 :=
      (bound _ (by decide)).trans saved
    obtain ⟨steps,ret,ra,stack,rv,mem'⟩:=forest_return_steps t rpc tsp link
    refine ⟨15,15,_,le_rfl,steps,fun a outside=>(mem' a).trans (bound a outside),?_⟩
    rw [if_pos reject]
    exact ⟨ret,ra,stack,rv.trans flag,rfl⟩
  · rw [if_neg reject] at rpc
    refine ⟨0,0,t,by decide,Steps.refl _,bound,?_⟩
    rw [if_neg reject]
    have raw:=writeHash_getMem_words (hmsgReady s) ans
    rw [(hmsg_regs s sp).2.2.2.2] at raw
    obtain ⟨a,b,d,e⟩:=raw
    exact ⟨rpc,tsp,⟨(mem _).trans a,(mem _).trans b,(mem _).trans d,(mem _).trans e⟩,rfl⟩
#print axioms hmsg_dispatch
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

def currentDigest (s : MachineState) (x : BitVec 256) : Prop :=
  s.getMem 0xdfff18#64=x.extractLsb' (64*0) 64 ∧ s.getMem 0xdfff20#64=x.extractLsb' (64*1) 64 ∧
  s.getMem 0xdfff28#64=x.extractLsb' (64*2) 64 ∧ s.getMem 0xdfff30#64=x.extractLsb' (64*3) 64

def acceptEntry (s : MachineState) (ans : BitVec 256) (raw : Wire.Raw) (msg : Message) : Prop :=
  s.pc=0x2ad0#64 ∧ s.getReg .x2=forestSp ∧ s.getMem 0xdffff8#64=0x100c#64 ∧
  currentDigest s ans ∧ MsgAt s msg ∧ Wire.RV.wireAt s raw ∧ Verify.Initial.ReadOnly s

theorem dispatch_from_entry (saltCall : Wire.RV.ReadSaltSpec) (s : MachineState) (raw : Wire.Raw) (msg : Message)
    (pc : s.pc=0x29f0#64) (ra : s.getReg .x1=0x100c#64) (sp : s.getReg .x2=0xe00000#64)
    (ro : Wire.RV.constantsAt verifyImage s) (wire : Wire.RV.wireAt s raw) (msgIn : MsgAt s msg) :
    SimRun verifyImage s (qQuery (hmsgQuery (Wire.readSalt (Wire.readPlane raw)) msg)) 1101
      (fun t ans fee=>MemEqOutside prefixRanges s t ∧
        if (decode ans).isNone then
          verifyForestPostExact s raw (1100+ORACLE_QUERY_RISCV_CYCLES) t none fee
        else acceptEntry t ans raw msg ∧ fee.steps≤1086 ∧ fee.cycles≤1085+ORACLE_QUERY_RISCV_CYCLES ∧
          fee.blocks=1 ∧ fee.calls=1) := by
  obtain ⟨mid,k,c,work,kc,lim,p,stk,link,salt,hm,hw,roMid,fr⟩:=forest_prefix saltCall s raw msg pc ra sp ro wire msgIn
  have gate:=hmsg_dispatch mid p stk _ msg salt hm roMid link
  apply (SimRun.steps_then work gate).conseq (by omega)
  rintro t ans fee ⟨sub,⟨fr',branch⟩,_,rfl⟩ _
  have small : MemEqOutside prefixRanges mid t := fr'.mono (by intro a out;simp [prefixRanges] at out ⊢;omega)
  have both:=fr.trans small
  refine ⟨both,?_⟩
  by_cases reject : (decode ans).isNone=true
  · rw [if_pos reject] at branch ⊢
    obtain ⟨done,ret,st,flag,rfl⟩:=branch
    refine ⟨⟨done,ret,st,both _ (by decide),both _ (by decide),(ro_iff t).mpr (ro_preserved small roMid),
      ?_,?_,rfl,?_,rfl⟩,fun _ e=>nomatch e⟩
    · change k+52≤c+(51+ORACLE_QUERY_RISCV_CYCLES)
      have := (by decide : 1≤ORACLE_QUERY_RISCV_CYCLES)
      omega
    · change c+(51+ORACLE_QUERY_RISCV_CYCLES)≤1100+ORACLE_QUERY_RISCV_CYCLES
      omega
    · rw [flag];decide
  · rw [if_neg reject] at branch ⊢
    obtain ⟨pc',stack',dig,rfl⟩:=branch
    refine ⟨⟨pc',stack',(fr' _ (by decide)).trans link,dig,msg_preserved small hm,wire_preserved small hw,
      ro_preserved small roMid⟩,?_,?_,rfl,rfl⟩
    · change k+37≤1086;omega
    · change c+(36+ORACLE_QUERY_RISCV_CYCLES)≤1085+ORACLE_QUERY_RISCV_CYCLES;omega
#print axioms dispatch_from_entry
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.VerifiedSuffix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical OracleComp OracleSpec
open F5_2871.Machine.Rv F5_2871.Machine.Base Verify
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev writes : List (Nat×Nat) := [(0xdffe90,0xdfff98),(0x1080,0x10a0)]
structure Result (s t : MachineState) (d : Decoded) (m : Wire.Material) (ans : BitVec 256) : Prop where
  pc : t.pc=0x100c#64
  link : t.getReg .x1=0x100c#64
  stack : t.getReg .x2=0xe00000#64
  ok : t.getReg .x10=0#64
  claim : ∀j : Fin 4,t.getMem (.ofNat 64 (0x1080+8*j.val))=ans.extractLsb' (64*j.val) 64
  frame : MemEqOutside writes s t
  material : Wire.RV.outputAt t d.route m
  constants : Wire.RV.constantsAt verifyImage t
private theorem preserve_material {s t : MachineState} {d : Decoded} {m : Wire.Material}
    (f : MemEqOutside Inner.rowRanges s t) (h : Wire.RV.outputAt s d.route m) : Wire.RV.outputAt t d.route m :=
  MaterialFrame.material (by intro a ha;apply f;simp [Inner.rowRanges];omega) _ _ h
private theorem compose_frame {s u t : MachineState} (f : MemEqOutside Inner.rowRanges s u)
    (g : MemEqOutside Outer.lastRanges u t) : MemEqOutside writes s t := by
  intro a ha
  have far0:=ha (0xdffe90,0xdfff98) (by simp [writes])
  have far1:=ha (0x1080,0x10a0) (by simp [writes])
  exact (g a (by simp [Outer.lastRanges] <;> omega)).trans (f a (by simpa [Inner.rowRanges] using far0))

theorem run (ans : BitVec 256) (d : Decoded) (hit : decode ans=some d) (m : Wire.Material)
    (s : MachineState) (p : s.pc=0x2b1c#64) (sp : s.getReg .x2=forestSp)
    (ptr : s.getReg .x9=0x1b00d8#64) (cl : s.getReg .x8=0x1080#64) (fs : s.getReg .x18=0x1b0000#64)
    (state : DecodedState s d) (material : Wire.RV.outputAt s d.route m) (valid : Wire.Valid d.route m)
    (rom : Initial.ReadOnly s) (ra : s.getMem 0xdffff8#64=0x100c#64) :
    SimRun verifyImage s (verifyM d (forestNodes d.route m)) 23946 (fun t root c=>
      Result s t d m root ∧ c.cycles≤106268 ∧ c.calls=(if d.route then 525 else 523) ∧
        c.blocks=(if d.route then 525 else 523) ∧ c.steps≤c.cycles) := by
  have P:=Inner.run ans d hit m s p sp ptr cl fs state material rom
  let next (cur : Nat):=ForestOuter.program d m 0 cur (ForestOuter.height d.route)
  change SimRun verifyImage s (Inner.rowProgram d m >>= next) _ _
  refine (P.bind (ideal₂:=next) (P₂:=fun a _ _ t x c=>ForestOuter.Returned a t x ∧ c.cycles≤952 ∧
    c.steps≤c.cycles ∧ c.calls=ForestOuter.height d.route ∧ c.blocks=ForestOuter.height d.route) (m₂:=372) ?_).conseq (by decide) ?_
  · rintro a x c ⟨env,f,_,_,_,_⟩ _
    have bound : ∀r : Bool, 2^(3+r.toNat)≤16:=by decide
    exact ForestOuter.run_counted a d m x env.pc env.fixed.stack env.fixed.cursor env.fixed.across
      env.data.decoded.height env.data.decoded.owner ((decoded_limits ans d hit).1.trans_le (bound _))
      env.data.decoded.position env.fixed.claim ((f _ (by decide)).trans ra) (preserve_material f material) valid
      env.node.1 env.node.2.1 env.node.2.2
  · rintro t x c ⟨a,y,c1,c2,⟨_,f,p1,a1,b1,l1⟩,_,⟨done,p2,l2,a2,b2⟩,_,rfl⟩ _
    have ro : Initial.ReadOnly a:=rom.preserve (by intro q h;apply f;simp [Inner.rowRanges];omega)
    have mat:=done.material _ _ (preserve_material f material)
    have sum : ∀r : Bool,(if r then 521 else 520)+ForestOuter.height r=(if r then 525 else 523):=by decide
    refine ⟨⟨done.pc,done.link,done.stack,done.ok,done.raw,compose_frame f done.memory,mat,done.rom (ForestStart.read_only ro)⟩,?_,?_,?_,?_⟩
    · change c1.cycles+c2.cycles≤_;omega
    · change c1.calls+c2.calls=_;rw [a1,a2,sum]
    · change c1.blocks+c2.blocks=_;rw [b1,b2,sum]
    · change c1.steps+c2.steps≤_;change _≤c1.cycles+c2.cycles;omega
#print axioms run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.VerifiedSuffix
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.VerifiedSuffix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833 Logical OracleComp OracleSpec
open F5_2871.Machine.Rv F5_2871.Machine.Base Verify
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Result.post {entry s t : MachineState} {d : Decoded} {m : Wire.Material} {claim : BitVec 256}
    (post : Result s t d m claim) (raw : Wire.Raw) (decoded : Wire.decode d.route raw=some m)
    (route : d.route=decide (124≤d.position.1.val)) (pk0 : s.getMem 0x20=entry.getMem 0x20)
    (pk1 : s.getMem 0x28=entry.getMem 0x28) (pos : s.getMem 0x1100=.ofNat 64 (Address.flat d.position))
    (cost : ExecCost) (limit : Nat) (fuel : cost.steps≤cost.cycles) (cap : cost.cycles≤limit)
    (counts : cost.calls=cost.blocks) (bill : cost.blocks=(if d.route then 526 else 524)) :
    verifyForestPostExact entry raw limit t (some ⟨d,m,claim⟩) cost := by
  refine ⟨⟨post.pc,post.link,post.stack,(post.frame _ (by decide)).trans pk0,
    (post.frame _ (by decide)).trans pk1,post.constants,fuel,cap,counts,post.ok,
    (post.frame _ (by decide)).trans pos,post.claim,post.material,bill⟩,?_⟩
  rintro x eq
  cases eq
  exact ⟨route,decoded⟩

theorem accepted (entry s : MachineState) (raw : Wire.Raw) (ans : BitVec 256) (d : Decoded) (hit : decode ans=some d)
    (m : Wire.Material) (decoded : Wire.decode d.route raw=some m)
    (p : s.pc=0x2b1c#64) (sp : s.getReg .x2=forestSp) (ptr : s.getReg .x9=0x1b00d8#64)
    (cl : s.getReg .x8=0x1080#64) (fs : s.getReg .x18=0x1b0000#64) (state : DecodedState s d)
    (material : Wire.RV.outputAt s d.route m) (rom : Initial.ReadOnly s) (ra : s.getMem 0xdffff8#64=0x100c#64)
    (pk0 : s.getMem 0x20=entry.getMem 0x20) (pk1 : s.getMem 0x28=entry.getMem 0x28)
    (pos : s.getMem 0x1100=.ofNat 64 (Address.flat d.position)) (pre : ExecCost)
    (preSteps : pre.steps≤pre.cycles) (preCalls : pre.calls=1) (preBlocks : pre.blocks=1) :
    SimRun verifyImage s (verifyM d (forestNodes d.route m)) 23946 (fun t root c=>
      verifyForestPostExact entry raw (pre.cycles+106268) t (some ⟨d,m,root⟩) (pre.add c) ∧ c.cycles≤106268) := by
  apply (run ans d hit m s p sp ptr cl fs state material (Wire.valid_decode decoded) rom ra).conseq le_rfl
  rintro t x c ⟨endState,price,calls,blocks,lo⟩ _
  refine ⟨endState.post raw decoded (decoded_route ans d hit) pk0 pk1 pos _ _ ?_ ?_ ?_ ?_,price⟩
  · change pre.steps+c.steps≤pre.cycles+c.cycles;omega
  · exact Nat.add_le_add_left price _
  · change pre.calls+c.calls=pre.blocks+c.blocks;rw [preCalls,preBlocks,calls,blocks]
  · change pre.blocks+c.blocks=_;rw [preBlocks,blocks];cases d.route <;>rfl
#print axioms accepted
end ShrincsGolfCandidate.Caps2833.Forest.Physical.VerifiedSuffix
end
