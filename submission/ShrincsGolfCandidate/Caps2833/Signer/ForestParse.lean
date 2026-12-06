import ShrincsGolfCandidate.Caps2833.Signer.Code
import ShrincsGolfCandidate.Caps2833.Signer.ForestIntake
import ShrincsGolfCandidate.Caps2833.Forest.DecodePointers
import ShrincsGolfCandidate.Caps2833.Forest.SignerRowsBranch
import ShrincsGolfCandidate.Caps2833.Forest.SignerTopStore
import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafLength

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.ForestRun
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest Forest.Physical Forest.Physical.SignerGate
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests WotsRank.Machine
open CopyDecoded
set_option autoImplicit false
set_option maxHeartbeats 650000

def protectedWord (a:Word) := a.toNat<80 ∨ 0xf00000≤a.toNat ∨
    (0x10a0≤a.toNat ∧ a.toNat<0x10b8) ∨ (0xdfff98≤a.toNat ∧ a.toNat<0xe00000)

theorem read_after_decode {s t:MachineState}{n c:Nat} (path:Steps signImage s n c t)
    (bytes:∀a,far a→t.getByte a=s.getByte a)(a:Word)(zone:protectedWord a):t.getMem a=s.getMem a:=by
  by_cases dead:ForestMemory.invisible a
  · exact ForestMemory.frame path a dead
  · unfold ForestMemory.invisible at dead
    have mem:MEMORY_BYTES=16777216:=rfl
    apply RowScalar.word_by_lanes a (by omega) (by omega)
    intro k;apply bytes
    unfold far protectedWord at *
    have := k.isLt
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

structure Lasting (base s:MachineState)(salt:Nat) : Prop where
 frame:Frame base s
 spills:CallerSaved base s
 saltWords:SaltAt s salt

theorem Lasting.move {base s t:MachineState}{salt:Nat}(ls:Lasting base s salt)
    (mem:∀a,protectedWord a→t.getMem a=s.getMem a):Lasting base t salt:=by
  refine ⟨?_,?_,?_⟩
  · intro a bound
    exact (mem a (by rw [sign_dataBase] at bound;unfold protectedWord;omega)).trans (ls.frame a bound)
  · intro i
    unfold savedRegAt
    have h:protectedWord (BitVec.ofNat 64 (0xe00000-8*(i.val+1))):=by
      have:=i.isLt;simp only [protectedWord,BitVec.toNat_ofNat];omega
    exact (mem _ h).trans (ls.spills i)
  · exact ⟨(mem _ (by unfold protectedWord;decide)).trans ls.saltWords.1,(mem _ (by unfold protectedWord;decide)).trans ls.saltWords.2.1,
      (mem _ (by unfold protectedWord;decide)).trans ls.saltWords.2.2⟩

structure Parsed (s:MachineState)(d:Decoded) :Prop where
 pc:s.pc=0x3308#64
 header:SignerTop.Header s
 data:DecodedState s d
 pos:s.getMem 0x1100=BitVec.ofNat 64 (F5Caps2833.Address.flat d.position)

theorem parse {base s:MachineState}{salt trials:Nat}{d:Decoded}(seen:Hit s salt trials d)(ls:Lasting base s salt)
    (rom:rodata base):∃ t n c,Steps signImage s n c t ∧ n≤c ∧ c≤7014 ∧ Parsed t d ∧ Lasting base t salt:=by
  obtain ⟨raw,hit,rawI⟩:=seen.accepted
  have ro:=Parameters.loaded (frame_rodata base s rom ls.frame)
  obtain ⟨t,n,c,path,bill,lim,pc,_,stack,regs,fs,pos,fr⟩:=digest_body true raw d hit s seen.pc seen.stack ro rawI
  have r19:t.getReg .x19=0x10a0#64:=(regs 4).trans seen.saltPtr
  have r20:t.getReg .x20=0x1b00d8#64:=(regs 5).trans rfl
  exact ⟨t,n,c,path,bill,lim,⟨pc,⟨stack,r19,r20⟩,fs,pos⟩,ls.move (read_after_decode path fr)⟩
#print axioms parse
end ShrincsGolfCandidate.Caps2833.Signer.ForestRun
end

section

noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.ForestRun
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest Forest.Physical Forest.Physical.SignerGate
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests WotsRank.Machine
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 650000

abbrev persists(a:Word):=protectedWord a ∨ a=0x1100#64
def payload (sk:SecretKey)(d:Decoded):OracleComp HashSpec (BitVec 256×Saved):=do
  let v←SignerRows.rowsProgram sk d
  topBuild SignerTop.askM d 0 v.1 v.2 (3+d.route.toNat)

structure Built (s t:MachineState)(d:Decoded)(v:BitVec 256×Saved)(c:ExecCost):Prop where
 fields:SignerTop.Finished d t v
 bounds:SignerTop.OpenBounds (52+d.route.toNat) v.2
 frame:∀a,persists a→t.getMem a=s.getMem a
 calls:c.calls=SignerRows.totalCalls d.route+(2^(3+d.route.toNat)-1)
 blocks:c.blocks=c.calls
 order:c.steps≤c.cycles
 cost:c.cycles≤1600005000

private theorem rowKeep {s t:MachineState}(fr:MemEqOutside SignerRows.rowRanges s t)(a:Word)(he:persists a):t.getMem a=s.getMem a:=by
  apply fr
  rcases he with zone|rfl
  · intro z hz
    simp only [SignerRows.rowRanges,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;>simp only [Prod.fst,Prod.snd] <;>unfold protectedWord at zone <;>omega
  · decide
private theorem topKeep {s t:MachineState}(fr:SignerTop.Wide s t)(a:Word)(he:persists a):t.getMem a=s.getMem a:=by
  apply fr
  rcases he with zone|rfl
  · intro z hz
    simp only [SignerTop.frameRanges,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;>simp only [Prod.fst,Prod.snd] <;>unfold protectedWord at zone <;>omega
  · decide

theorem build (rows:SignerRows.RowsCall){s:MachineState}{sk:SecretKey}{d:Decoded}{x:BitVec 256}
    (hit:decode x=some d)(ps:Parsed s d)(rom:rodata s)(key:SignerRows.KeyAt s sk):
 SimRun signImage s (payload sk d) 700002300 (Built s · d · ·):=by
  have first:=rows sk x d hit s ps.pc ps.header ps.data rom key
  let post:=fun (u:MachineState)(v:Array Nat×Saved)(a:ExecCost)(t:MachineState)(z:BitVec 256×Saved)(c:ExecCost)=>
    Built s t d z (a.add c)
  have both:=first.bind (ideal₂:=fun v=>topBuild SignerTop.askM d 0 v.1 v.2 (3+d.route.toNat))
     (m₂:=2300) (P₂:=post) (by
       intro u v a h _
       have prior:SignerTop.OpenBounds 49 v.2:=by
         intro i hi
         simpa only [limitAt,if_pos (show i<50 by omega)] using h.savedBound i hi
       have top:=SignerTop.run_legal d v.1 v.2 u h.pc h.header h.decoded (decoded_limits x d hit).1 h.rows h.saved h.rowsBound prior
       have caps:(11+SignerTop.gas (3+d.route.toNat)≤2300) ∧ (11+SignerTop.feeCap (3+d.route.toNat)≤5000):=by cases d.route <;>decide
       apply top.conseq caps.1
       rintro t z c ⟨selected,fr,bill,openBound⟩ _
       refine ⟨selected,openBound,fun a p=>(topKeep fr a p).trans (rowKeep h.frame a p),?_,?_,?_,?_⟩
       · change a.calls+c.calls=_;rw [h.calls,bill.calls]
       · change a.blocks+c.blocks=a.calls+c.calls;rw [h.calls,h.blocks,bill.blocks,bill.calls]
       · change a.steps+c.steps≤a.cycles+c.cycles;exact Nat.add_le_add h.order bill.order
       · change a.cycles+c.cycles≤1600005000;have ha:=h.cycles;have hb:=bill.bound.trans caps.2;omega)
  apply both.conseq le_rfl
  rintro t v b ⟨_,_,a,c,_,_,ready,_,rfl⟩ _;exact ready
#print axioms build
end ShrincsGolfCandidate.Caps2833.Signer.ForestRun
end
end

section
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.ForestRun
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest Forest.Physical Forest.Physical.SignerGate
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests WotsRank.Machine
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 650000

def signature (d:Decoded)(salt n:Nat)(z:BitVec 256×Saved):Signed :=
  ⟨d,salt,z.1,(fun i=>SignerTop.savedValue z.2 i.val),n⟩

def afterSearch(sk:SecretKey):Option (Nat×Nat×Decoded)→OracleComp HashSpec (Option Signed)
 | none=>pure none
 | some (salt,n,d)=>do
     let z←payload sk d
     return some (signature d salt n z)

theorem signed_program (sk:SecretKey)(msg:Message):
    signM sk msg=searchProgram sk msg >>= afterSearch sk:=by
  unfold signM signWith searchProgram;rw [bind_assoc]
  congr 1
  funext seed
  congr 1
  funext result
  cases result with
  | none=>rfl
  | some z=>obtain ⟨salt,n,d⟩:=z;simp only [afterSearch,payload,bind_assoc];rfl

abbrev Time:=7400000000
abbrev Fuel:=2200000000

theorem finish {base s t:MachineState}{salt trials:Nat}{d:Decoded}{z:BitVec 256×Saved}
    {lead c:ExecCost}(pc:base.getReg .x1=0x100c#64)(raw:BitVec 256)(hit:decode raw=some d)
    (saltBound:salt<36079*2^113)(before:Lasting base s salt)(fs:Parsed s d)
    (paid:lead.calls=1+trials)(comp:lead.blocks=lead.calls)
    (order:lead.steps≤lead.cycles)(bound:lead.cycles≤5740007014)
    (ready:Built s t d z c):
  ∃u,Steps signImage t 15 15 u ∧
    forestPost base Time u (some (signature d salt trials z)) ((lead.add c).add ⟨15,15,0,0⟩) ∧
    Reachable.ForestLegal (signature d salt trials z):=by
  have lasts:=before.move (fun a h=>ready.frame a (Or.inl h))
  obtain ⟨path,ret,_,stack,flag,mem,_⟩:=leave t base ready.fields.pc ready.fields.stack pc lasts.spills
  let u:=leaveState t
  have durable:=lasts.move (fun a _=>mem a)
  have legal:Reachable.ForestLegal (signature d salt trials z):=by
    refine ⟨saltBound,?_,decoded_route raw d hit⟩
    intro i
    have B:=ready.bounds i.val i.isLt
    change SignerTop.savedValue z.2 i.val < _ 
    by_cases q:i.val<50 <;>simpa [limitAt,q,cLimit,mLimit] using B
  have material:ForestMaterial u (signature d salt trials z):=by
    refine ⟨(mem _).trans ((ready.frame _ (Or.inr rfl)).trans fs.pos),?_,?_,?_⟩
    · intro i;exact (mem _).trans (ready.fields.claim i)
    · intro i;fin_cases i
      · change u.getMem 0x10a0#64=BitVec.ofNat 64 (salt/1);rw [Nat.div_one];exact durable.saltWords.1
      · exact durable.saltWords.2.1
      · exact durable.saltWords.2.2
    · intro i;obtain ⟨a,b,c⟩:=ready.fields.saved i.val i.isLt
      exact ⟨(mem _).trans a,(mem _).trans b,(mem _).trans c⟩
  refine ⟨u,path,⟨ret,stack,durable.frame,?_,?_,?_,flag.trans ready.fields.ok,material,?_⟩,legal⟩
  · change lead.steps+c.steps+15≤lead.cycles+c.cycles+15;have:=ready.order;omega
  · change lead.cycles+c.cycles+15≤7400000000;have:=ready.cost;omega
  · change lead.calls+c.calls+0=lead.blocks+c.blocks+0;rw [comp,ready.blocks]
  · change lead.blocks+c.blocks+0=Logical.Count.forestFixed d.route+trials
    rw [comp,paid,ready.blocks,ready.calls,←fixed_prices]
    unfold fixedFee SignerRows.totalCalls SignerRows.actualRows;omega
#print axioms finish
end ShrincsGolfCandidate.Caps2833.Signer.ForestRun
end
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.ForestRun
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest Forest.Physical Forest.Physical.SignerGate
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests WotsRank.Machine
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 850000

abbrev output (base t:MachineState)(o:Option Signed)(c:ExecCost) := forestPost base Time t o c ∧ Reachable.legal o

private theorem after (rows:SignerRows.RowsCall){entry s:MachineState}{sk:SecretKey}{o:Option (Nat×Nat×Decoded)}
    (payment:ExecCost)(key:readBuffer entry 0 32=sk)(read:rodata entry)(link:entry.getReg .x1=0x100c#64)
    (start:SearchResult entry s o payment):
 SimRun signImage s (afterSearch sk o) 710000000 (fun t m c=>output entry t m (payment.add c)):=by
  obtain ⟨fr,saved,cheap,time,count,out⟩:=start
  cases o with
  | none=>
    obtain ⟨pc,sp,flag,n⟩:=out
    obtain ⟨path,ret,_,stack,same,ram,_⟩:=leave s entry pc sp link saved
    apply (SimRun.of_steps_val (none:Option Signed) path).conseq (by decide)
    rintro u a c ⟨rfl,rfl,rfl⟩ _
    refine ⟨⟨ret,stack,fun a h=>(ram a).trans (fr a h),?_,?_,?_,?_,?_⟩,trivial⟩
    · change payment.steps+15≤payment.cycles+15;omega
    · change payment.cycles+15≤7400000000;omega
    · change payment.calls+0=payment.blocks+0;rw [count]
    · rw [same,flag];decide
    · change payment.blocks+0=1+2^25;exact n
  | some z=>
    obtain ⟨salt,n,d⟩:=z
    obtain ⟨h,blocks⟩:=out
    obtain ⟨raw,hit,_⟩:=h.accepted
    obtain ⟨u,n₁,c₁,step,billed,cap,ps,keep⟩:=parse h ⟨fr,saved,h.saltWords⟩ read
    have keyU:readBuffer u 0 32=sk:=(frame_sk entry u keep.frame).trans key
    have words:=buffer_cell u 0#64 (by decide) (by decide) sk keyU
    have run:=build rows hit ps (frame_rodata entry u read keep.frame) (show SignerRows.KeyAt u sk from ⟨words ⟨0,by decide⟩,words ⟨1,by decide⟩⟩)
    let before:=payment.add ⟨n₁,c₁,0,0⟩
    have front:before.steps≤before.cycles:=Nat.add_le_add cheap billed
    have timer:before.cycles≤5740007014:=by change payment.cycles+c₁≤_;omega
    let choose:=fun z:BitVec 256×Saved=>some (signature d salt n z)
    let Q:=fun (t:MachineState)(z:BitVec 256×Saved)(c:ExecCost)=>output entry t (choose z) (before.add c)
    have final:=run.then_steps_var (M:=15) (Q:=Q) (by
      intro t z c p _
      obtain ⟨v,endRun,term,law⟩:=finish link raw hit h.saltBound keep ps (by change payment.calls+0=1+n;omega)
         (by change payment.blocks+0=payment.calls+0;omega) front timer p
      refine ⟨15,15,v,le_rfl,endRun,?_⟩
      change forestPost _ _ _ _ (before.add (c.add _)) ∧ _
      rw [←ExecCost.add_assoc];exact ⟨term,law⟩)
    have mapped:=final.map choose
    rw [map_eq_bind_pure_comp] at mapped
    apply (SimRun.steps_then step mapped).conseq (by omega)
    rintro t result c ⟨tail,⟨z,complete,rfl⟩,_,rfl⟩ _
    change output entry t (choose z) ((payment.add ⟨n₁,c₁,0,0⟩).add tail) at complete
    simpa only [ExecCost.add_assoc] using complete

theorem call_of_rows (rows:SignerRows.RowsCall):Reachable.ForestCall Fuel Time:=by
  intro s sk msg pc link stack sec text ro
  have first:=start_search s sk msg pc stack sec text ro
  have both:=first.bind (ideal₂:=afterSearch sk) (m₂:=710000000)
       (P₂:=fun _ _ c t o b=>output s t o (c.add b))
       (fun _ _ c h _=>after rows c sec ro link h)
  rw [signed_program]
  apply both.conseq (by decide)
  rintro t o c ⟨u,a,p,q,_,_,ready,_,rfl⟩ _;exact ready
#print axioms call_of_rows
end ShrincsGolfCandidate.Caps2833.Signer.ForestRun
end
