import ShrincsGolfCandidate.Match.Machine.RvsPrepare
import ShrincsGolfCandidate.Match.Machine.RvsOwner
import ShrincsGolfCandidate.Match.Machine.RvsCarry
import ShrincsGolfCandidate.Match.Machine.RvsPack
import ShrincsGolfCandidate.Match.Machine.SignTopStrip
import ShrincsGolfCandidate.Match.Machine.HtSignStep
import ShrincsGolfCandidate.Match.Machine.FtsSign
import ShrincsGolfCandidate.Match.Machine.SparseTree
import ShrincsGolfCandidate.Match.Machine.C18Walk
import ShrincsGolfCandidate.Match.ProgramSearchDefs
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open Starts (Parts)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
def ftsArgs : List (BitVec 32) :=
  [0x01000eb7,0xa70e8e93,0x0001a337,0x03833e03,0x00001337,0x0e033603,
   0x00965593,0x0e833503,0x00c51513,0x00450513,0x00114f37,0xd1ff0f13]
def ftsInit : List (BitVec 32):=[0x899ff0ef#32,0xfe9fe06f#32]
def ftsSetup : List (BitVec 32):=ftsArgs ++ ftsInit
theorem ftsSetup_length : ftsSetup.length=14:=rfl
def twinsCall : List (BitVec 32) :=
  [0xb31fe0ef#32,0x909fe06f#32]
def twinsHole15 : List (BitVec 32) := Mid.Sign.prepEmitMask0
def twinsMoved : List (BitVec 32) :=
  twinsHole15 ++ [0xc18fe06f#32,
  0x001c9513#32,0x01950533#32,0x00351513#32,0x01550533#32,0x000a8593#32,0x00a40637#32,0x00a41293#32,0x00560633#32,
  0x1aa5f263#32,0x0005b283#32,0x0085b303#32,0x01863383#32,0x01858693#32,0x02060713#32,0x02a6f463#32,0x0006b783#32,
  0x00579a63#32,0x0086b783#32,0x00679663#32,0x01873783#32,0xfa7786e3#32,0x01868693#32,0x02070713#32,0xfddff06f#32]
def twinsBonext : List (BitVec 32) :=
  [0x01858593#32,0x02060613#32,0xfb9ff06f#32]
def twinsTest : List (BitVec 32) :=
  [0xe20896e3#32,0xdb5ff06f#32]
def twinsBgindex : List (BitVec 32):=[0x018a3303#32]
def moved1:=Mid.Sign.ownerCode ++ twinsCall ++ BootPack.rbHoleB1 ++ twinsMoved ++ twinsBonext ++
  (RvsPackP.seg0 ++ BootPack.signExitCode) ++ Mid.Sign.ownerHoleB2 ++ (carryCode ++ Mid.Sign.prepHoleCarry) ++ Mid.Sign.ownerEx ++ Mid.Sign.prepBodyD ++
  Mid.Sign.ownerHoleP ++ twinsBgindex ++ [0xfff30313#32,0xb5dfd06f#32] ++ twinsTest
def moved2:=Mid.Sign.prepRawLoop
def movedEarly:=Mid.Sign.ownerMid2 ++ Mid.Sign.ownerR14
def packedBody:=body moved1 moved2
theorem packedBody_length : packedBody.length=633:=body_length rfl rfl
structure HolesAt (im : Image) : Prop where
  ownMain : CodeAt im 0x4a34 Mid.Sign.ownerCode
  rbB1 : CodeAt im 0x4aec BootPack.rbHoleB1
  bodyD : CodeAt im 0x4cc4 Mid.Sign.prepBodyD
  ownB2 : CodeAt im 0x4c00 Mid.Sign.ownerHoleB2
  ownP : CodeAt im 0x4cfc Mid.Sign.ownerHoleP
  holeA : CodeAt im 0x4d24 [0xfff30313#32,0xb5dfd06f#32]
  ownMid2 : CodeAt im 0x42a8 Mid.Sign.ownerMid2
  rawLoop : CodeAt im 0x50b8 Mid.Sign.prepRawLoop
  r14 : CodeAt im 0x42bc Mid.Sign.ownerR14
  htwinsCall : CodeAt im 0x4ae4 twinsCall
  htwinsMoved : CodeAt im 0x4b1c twinsMoved
  htwinsBonext : CodeAt im 0x4bbc twinsBonext
  htwinsTest : CodeAt im 0x4d2c twinsTest
  htwinsBgindex : CodeAt im 0x4d20 twinsBgindex
  packH3 : CodeAt im 0x4bc8 RvsPackP.seg0
  signExit : CodeAt im 0x4bf4 BootPack.signExitCode
  prepCarry : CodeAt im 0x4c60 Mid.Sign.prepHoleCarry
theorem packed_linked {p : Parts} (h : Layout p) (early : CodeAt p.image 0x42a8 movedEarly) (hc : CodeAt p.image 0x470c packedBody) :
    At p /\ CodeAt p.image 0x4c28 carryCode /\
    CodeAt p.image 0x4c8c Mid.Sign.ownerEx /\ HolesAt p.image:=by
  obtain ⟨atRow,m1,m2⟩:=linked h rfl rfl hc
  refine ⟨atRow,CodeAt.sub m1 125 14 (by decide),
    CodeAt.sub m1 150 14 (by decide),⟨
      CodeAt.sub m1 0 44 (by decide),
      CodeAt.sub m1 46 12 (by decide),
      CodeAt.sub m1 164 14 (by decide),
      CodeAt.sub m1 115 10 (by decide),
      CodeAt.sub m1 178 9 (by decide),
      CodeAt.sub m1 188 2 (by decide),
      CodeAt.sub early 0 5 (by decide),
      CodeAt.sub m2 0 14 (by decide),
      CodeAt.sub early 5 4 (by decide),
      CodeAt.sub m1 44 2 (by decide),
      CodeAt.sub m1 58 40 (by decide),
      CodeAt.sub m1 98 3 (by decide),
      CodeAt.sub m1 190 2 (by decide),
      CodeAt.sub m1 187 1 (by decide),
      by
        have r:=CodeAt.sub m1 101 11 (by decide)
        rwa [show (moved1.drop 101).take 11=RvsPackP.seg0 by decide] at r,
      by
        have r:=CodeAt.sub m1 112 3 (by decide)
        rwa [show (moved1.drop 112).take 3=BootPack.signExitCode by decide] at r,
      CodeAt.sub m1 139 11 (by decide)⟩⟩
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Signer
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.MemPreds
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open OracleComp Riscv Scheme Survive.Starts
open Survive.Release (At Ready)
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open ShrincsGolfCandidate.S2795.Wire (wirePrfMsg)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
def signRest (sk : SecretKey) (msg : Message) (z : TreeOut × Sparse.Cache) :
    OracleComp HashSpec (Option Sig):=do
  match z.1.top with
  | none => pure none
  | some pair =>
    let a ← hQuery (wirePrfMsg (skPrfOf sk) msg)
    Bud.pairedLoop searchP (Bud.againU fullUP) (skSeedOf sk) msg ⟨pair,z.2⟩ (saltSeed a) M_FTS 0 0 {}
def cycleBound : Nat:=63752272109
def signResult (spent : Nat) (e : Execution) (o : Option Sig) (blocks _calls : Nat) : Prop :=
  (if e.exit=.success then some (readBuffer e.state 80 S_BYTES) else none)=o /\
  e.compressions=blocks /\ spent+e.cycles ≤ cycleBound
def signHalt (im : Image) (spent : Nat) (e : Execution) (o : Option Sig) (blocks calls : Nat) : Prop :=
  signResult spent e o blocks calls /\ Loop.Done im e.state o /\
  e.exit=(if o.isSome then .success else .failure)
def Simulation (imgs : Program -> Image) : Prop :=
  ∀ sk msg,ExecSim (signHalt (imgs .sign) 0)
    (execute (imgs .sign) CYCLE_LIMIT (initialState (Top.sub69 layout69 imgs) .sign (sk,msg)))
    (Bud.pairedIdeal searchP (Bud.againU fullUP) sk msg)
def AfterRelease (p : Parts) (pc : BitVec 64) : Prop :=
  ∀ (sk : SecretKey) (msg : Message) (t : RiscvZkvm.Rv64.MachineState)
      (z : TreeOut × Sparse.Cache) (stepsUsed : Nat),
    stepsUsed ≤ Survive.Release.budget ->
    Out (Sparse.treeM searchP (skSeedOf sk)) z ->
    ∀ q,z.1.top=some q -> t.pc=pc+72 -> Ready p t sk msg ⟨q,z.2⟩ ->
    ExecSim (signHalt p.image (SFit.layer 3+13707055)) (execute p.image (CYCLE_LIMIT - stepsUsed) t)
      (signRest sk msg z)
def island:=Begin.reduce45 ++ Loop.Row.movedEarly
theorem island_length : island.length=22:=rfl
def body (tail : List (BitVec 32)) :=
  Release.code ++ (Begin.code ++ (Strip.code ++ ((island ++ Loop.code) ++ tail)))
theorem linked {p : Parts} (h : p.Fits) (children tail : List (BitVec 32))
    (rest : p.rest=children ++ body tail) (d : BitVec 21)
    (dec : decodeInstruction p.stop=some (.base (.JAL .x0 d)))
    (target : 0x3424+signExtend21 d=Release.entry children) :
    let base:=Release.entry children
    At p.image base /\ CodeAt p.image 0x38dc children /\
    CodeAt p.image (base+72) Begin.code /\ CodeAt p.image (base+292) Strip.code /\
    CodeAt p.image (base+492) (island ++ Loop.code) /\ CodeAt p.image (base+652) tail /\
    p.image.byteSize=12568+4*(children.length+tail.length):=by
  obtain ⟨rel,child,init,b,size⟩ :=
    Begin.linked h children (Strip.code ++ ((island ++ Loop.code) ++ tail)) rest d dec target
  obtain ⟨strip,loop⟩:=Fold91.split_code b
  change CodeAt p.image (Release.entry children+292+200) ((island ++ Loop.code) ++ tail) at loop
  rw [BitVec.add_assoc] at loop
  obtain ⟨ctl,last⟩:=Fold91.split_code loop
  refine ⟨rel,child,init,strip,ctl,?_,?_⟩
  · change CodeAt p.image (Release.entry children+492+160) tail at last
    rw [BitVec.add_assoc] at last
    exact last
  · rw [size,List.length_append,List.length_append,show Strip.code.length=50 from rfl,
      show (island ++ Loop.code).length=40 from rfl]
    omega
def steps:=88+(1270+Loop.budget M_FTS 0)
def cycles:=229+1294+Loop.budget M_FTS 0
theorem cycle_account :
    SFit.layer 3+13707055+(cycles+1)=cycleBound /\
    cycleBound+4967204627=CYCLE_LIMIT:=by
  constructor <;> decide
theorem room : Release.budget+(steps+1) ≤ CYCLE_LIMIT /\
    SFit.layer 3+13707055+(cycles+1) < CYCLE_LIMIT:=by
  constructor <;> decide +kernel
theorem Simulation.cycles_le {imgs : Program -> Image} (run : Simulation imgs)
    (hash : Hash) (input : Input Red.Sizes69 .sign) :
    (evalWithAnswerFn hash ((Top.sub69 layout69 imgs).run .sign input)).cycles ≤ cycleBound:=by
  obtain ⟨sk,msg⟩:=input
  refine le_of_eq_of_le (eval_run_cycles (Top.sub69 layout69 imgs) .sign (sk,msg) hash) ?_
  have cost:=((run sk msg).eval hash).1.2.2
  rwa [Nat.zero_add] at cost
def PairedSignerOk (imgs : Program -> Image) : Prop :=
  ∀ (h : Hash) (input : Input Red.Sizes69 .sign),
    let r:=evalWithAnswerFn h ((Top.sub69 layout69 imgs).run .sign input)
    let ideal:=Bud.pairedIdeal searchP (Bud.againU fullUP) input.1 input.2
    r.output=evalWithAnswerFn h ideal /\
    r.compressions=ShrincsGolfCandidate.S2795.Scheme.compBlocks h ideal /\
    ShrincsGolfCandidate.S2795.Transfer.calls h ((Top.sub69 layout69 imgs).run .sign input) =
      ShrincsGolfCandidate.S2795.Transfer.calls h ideal /\
    r.cycles < CYCLE_LIMIT
theorem Simulation.ok {imgs : Program -> Image} (run : Simulation imgs) :
    Survive.Signer.PairedSignerOk imgs:=by
  rintro hash ⟨sk,msg⟩
  let sub:=Top.sub69 layout69 imgs
  have sim:=run sk msg
  obtain ⟨out,blocks,_⟩:=(sim.eval hash).1
  exact ⟨(eval_run_output sub .sign (sk,msg) hash).trans out,
    (eval_run_compressions sub .sign (sk,msg) hash).trans blocks,
    (hashCalls_run sub .sign (sk,msg) hash).trans (sim.hashCalls_eq hash),
    lt_of_le_of_lt (run.cycles_le hash (sk,msg)) (by decide)⟩
section
variable {p : Parts} {base : Word} (h : p.Fits)
    (init : CodeAt p.image (base+72) Begin.code)
    (hc : CodeAt p.image (base+492) (island ++ Loop.code))
    (setup : CodeAt p.image (base+292) Strip.code)
    (miss : Loop.Miss p (base+536)) (attempt : Loop.Attempt p (base+536))
variable (fixed : base=0x4114)
include h init hc setup miss attempt fixed
theorem finish_run (sk : SecretKey) (msg : Message) (s : MachineState)
    (z : TreeOut × Sparse.Cache) (q) (ok : z.1.top=some q) (range : Loop.CacheRange z.2)
    (pos : s.pc=base+72) (ready : Ready p s sk msg ⟨q,z.2⟩) :
    SimRun p.image s (signRest sk msg z) steps (Loop.Post p.image cycles):=by
  obtain ⟨isle,ctl⟩:=Fold91.split_code hc
  have shared : CodeAt p.image 0x4274 Begin.reduce45:=by
    rw [fixed] at isle
    exact (Fold91.split_code isle).1
  have adv : CodeAt p.image (base+536+44) Loop.code:=by
    rw [fixed] at ctl ⊢
    exact ctl
  rw [signRest,ok]
  have hC4 : CodeAt p.image 0x4224 Begin.copy4Plus := by
    have s' := setup; rw [fixed] at s'
    have r := CodeAt.sub s' 30 13 (by decide)
    rwa [show (Strip.code.drop 30).take 13 = Begin.copy4Plus by decide] at r
  refine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.SimRun.bind_flat
    (m₂:=1270+Loop.budget M_FTS 0) (Begin.salt0_run shared hC4 (by rw [fixed];rfl) h init pos ready) ?_
  rintro t x c ⟨last,first,rfl⟩ _
  obtain ⟨u,st,head⟩:=Strip.run h (by rw [fixed];rfl) setup (last.trans (BitVec.add_assoc base 72 220)) first
  rw [BitVec.add_assoc] at head
  have tail:=Loop.loop_run shared (by rw [fixed];rfl) adv miss attempt (top:=⟨q,z.2⟩) range (Nat.zero_add _) (by decide) head
  refine (SimRun.steps_then st tail).conseq le_rfl ?_
  rintro _ _ _ ⟨c',⟨done,cap⟩,_,rfl⟩ _
  exact ⟨done,by simp only [ExecCost.add,cycles];omega⟩
theorem after_release : AfterRelease p base:=by
  intro sk msg t z n hn out q ok pos ready
  have fuel:=room.1
  refine (finish_run h init hc setup miss attempt fixed sk msg t z q ok (Loop.Range.cache_range out) pos ready).halt (by omega) ?_
  rintro u o c ⟨⟨halt,service,status,out⟩,cap⟩ _
  refine ⟨halt,service,⟨?_,rfl,(Nat.add_le_add_left (Nat.add_le_add_right cap 1) _).trans_eq
    cycle_account.1⟩,⟨halt,service,status,out⟩,?_⟩
  · cases o <;> simp [status]
    exact out _ rfl
  · cases o <;> simp [status]
theorem simulate (embeddedAt : CodeAt p.image 0x4dd8 DpBoot.embedded) (rbExtAt : BootPack.RbCodeAt p.image) (exitAt : CodeAt p.image 0x4bf4 BootPack.signExitCode) (hCopy : CodeAt p.image 0x4748 (Release.moveCode ++ [0x00008067#32])) {imgs : Program -> Image} (image : imgs .sign=p.image)
    (release : At p.image base) (runs : Sr.TopE.Select.Runs p.image 0x3428 0x3964 0xfa0000) :
    Simulation imgs:=by
  intro sk msg
  let sub:=Top.sub69 layout69 imgs
  have pick : Sr.TopE.Select.Children p.image 0x3428 0xfa0000:=Sr.TopE.Select.signer_children (p.link h).children runs
  have hFail : CodeAt p.image 0x42e4 Release.fail := by
    have hc' := hc; rw [fixed] at hc'
    have r := CodeAt.sub hc' 28 3 (by decide)
    rwa [show ((island ++ Loop.code).drop 28).take 3 = Release.fail by decide] at r
  have tree:=Release.start_run h embeddedAt rbExtAt exitAt release fixed hFail hCopy (sub:=sub) rfl image pick sk msg
  have sim : ExecSim (signHalt p.image 0)
      (execute p.image CYCLE_LIMIT (initialState sub .sign (sk,msg)))
      (Bud.pairedIdeal searchP (Bud.againU fullUP) sk msg):=by
    have fuel:=room.1
    refine tree CYCLE_LIMIT (by omega) (signRest sk msg) (signHalt p.image 0) ?_
    rintro t z c ⟨⟨post,_,bound⟩,out⟩ used
    unfold Release.ResultAt at post
    cases top : z.1.top with
    | none =>
      rw [top] at post
      obtain ⟨halt,service,fail⟩:=post
      have left : 1 ≤ CYCLE_LIMIT - c.steps:=by omega
      rw [← Nat.sub_add_cancel left,execute_halt _ halt service,signRest,top]
      refine ExecSim.pure ⟨⟨?_,rfl,?_⟩,⟨halt,service,fail,by simp⟩,?_⟩
      · simp [Execution.charge,fail]
      · rw [Nat.zero_add]
        exact (Nat.add_le_add_right bound 1).trans (by decide)
      · simp [Execution.charge,fail]
    | some q =>
      rw [top] at post
      have finish:=after_release h init hc setup miss attempt fixed
      refine (finish sk msg t z c.steps used out q top post.1 post.2).conseq ?_
      rintro e o b n ⟨⟨output,blocks,cost⟩,done⟩
      exact ⟨⟨output,congrArg (c.blocks+·) blocks,
        by rw [Nat.zero_add];exact (Nat.add_le_add_right bound _).trans cost⟩,done⟩
  rw [← image] at sim
  exact sim
theorem sign_ok (embeddedAt : CodeAt p.image 0x4dd8 DpBoot.embedded) (rbExtAt : BootPack.RbCodeAt p.image) (exitAt : CodeAt p.image 0x4bf4 BootPack.signExitCode) (hCopy : CodeAt p.image 0x4748 (Release.moveCode ++ [0x00008067#32])) {imgs : Program -> Image} (image : imgs .sign=p.image)
    (release : At p.image base) (runs : Sr.TopE.Select.Runs p.image 0x3428 0x3964 0xfa0000) :
    PairedSignerOk imgs:=by
  exact (simulate h init hc setup miss attempt fixed embeddedAt rbExtAt exitAt hCopy image release runs).ok
end
theorem linked_attempt {p : Parts} (h : p.Fits) (children mid rest : List (BitVec 32))
    (len : mid.length=767) (bodyEq : p.rest=children ++ body (Loop.tail mid rest))
    (d : BitVec 21) (dec : decodeInstruction p.stop=some (.base (.JAL .x0 d)))
    (target : 0x3424+signExtend21 d=Release.entry children) (placed : Release.entry children=0x4114) :
    let base:=Release.entry children
    At p.image base /\ CodeAt p.image 0x38dc children /\
    CodeAt p.image (base+72) Begin.code /\ CodeAt p.image (base+292) Strip.code /\
    CodeAt p.image (base+492) (island ++ Loop.code) /\ Loop.At p.image (base+536) /\
    CodeAt p.image (base+1360) mid /\ CodeAt p.image (base+4428) rest /\
    p.image.byteSize=16344+4*(children.length+rest.length):=by
  obtain ⟨entry,child,init,strip,loop,tail,size⟩ :=
    linked h children (Loop.tail mid rest) bodyEq d dec target
  have pos : Release.entry children+536+116=Release.entry children+652 :=
    BitVec.add_assoc _ 536 116
  rw [← pos] at tail
  obtain ⟨atLoop,m,r⟩:=Loop.linked len tail
    (by have r:=CodeAt.sub ((p.link h).lower.search.body) 6 15 (by decide);exact r)
    (by rw [placed];rfl)
  rw [BitVec.add_assoc] at m r
  refine ⟨entry,child,init,strip,loop,atLoop,m,r,?_⟩
  rw [size]
  simp only [Loop.tail,List.length_append,len,show Loop.Gate.code.length=72 from rfl,
    show Loop.Fields.start.length=72 from rfl,show Loop.Short.code.length=32 from rfl,
    show Loop.Fields.finish.length=15 from rfl]
  omega
section
variable {p : Parts} (h : p.Fits) (children mid rest : List (BitVec 32))
    (len : mid.length=767) (bodyEq : p.rest=children ++ body (Loop.tail mid rest))
    (d : BitVec 21) (dec : decodeInstruction p.stop=some (.base (.JAL .x0 d)))
    (target : 0x3424+signExtend21 d=Release.entry children)
    {imgs : Program -> Image} (image : imgs .sign=p.image)
    (runs : Sr.TopE.Select.Runs p.image 0x3428 0x3964 0xfa0000)
    (fresh : Loop.Fresh p (Release.entry children+536))
    (placed : Release.entry children=0x4114)
include h len bodyEq dec target image runs fresh placed
theorem simulate_of_fresh (hRej : CodeAt p.image (Release.entry children+536+1056) Loop.Short.reject)
    (hEnd : CodeAt p.image (Release.entry children+536+1068) Loop.Short.endFail)
    (hFail : CodeAt p.image (Release.entry children+536+68) Release.fail)
    (embeddedAt : CodeAt p.image 0x4dd8 DpBoot.embedded) (rbExtAt : BootPack.RbCodeAt p.image) (exitAt : CodeAt p.image 0x4bf4 BootPack.signExitCode) (hCopy : CodeAt p.image 0x4748 (Release.moveCode ++ [0x00008067#32])) : Simulation imgs:=by
  obtain ⟨entry,_,init,strip,loop,atLoop,_⟩:=linked_attempt h children mid rest len bodyEq d dec target placed
  exact simulate h init loop strip (Loop.Gate.miss h atLoop.gate)
    (Loop.attempt_of_fresh h atLoop hRej hEnd hFail (by rw [placed];rfl) fresh) placed embeddedAt rbExtAt exitAt hCopy image entry runs
end
section
variable {p : Parts} (h : p.Fits) (children trees rest : List (BitVec 32))
    (len : trees.length=689)
    (bodyEq : p.rest=children ++ body (Loop.tail (Loop.Resume.code ++ trees) rest))
    (d : BitVec 21) (dec : decodeInstruction p.stop=some (.base (.JAL .x0 d)))
    (target : 0x3424+signExtend21 d=Release.entry children)
    {imgs : Program -> Image} (image : imgs .sign=p.image)
    (runs : Sr.TopE.Select.Runs p.image 0x3428 0x3964 0xfa0000)
    (work : CodeAt p.image (Release.entry children+1672) trees ->
      CodeAt p.image (Release.entry children+4428) rest ->
      Loop.Resume.Trees p (Release.entry children+536) /\ CodeAt p.image 0x4dd8 DpBoot.embedded /\ BootPack.RbCodeAt p.image /\ CodeAt p.image 0x4bf4 BootPack.signExitCode /\ CodeAt p.image 0x4748 (Release.moveCode ++ [0x00008067#32]))
    (placed : Release.entry children=0x4114)
include h len bodyEq dec target image runs work placed
theorem simulate_of_trees : Simulation imgs:=by
  have size : (Loop.Resume.code ++ trees).length=767:=by
    rw [List.length_append,len,show Loop.Resume.code.length=78 from rfl]
  obtain ⟨_,_,_,strip,loop,_,mid,tail,_⟩:=linked_attempt h children _ rest size bodyEq d dec target placed
  have hC4 : CodeAt p.image 0x4224 Begin.copy4Plus := by
    rw [placed] at strip
    have r := CodeAt.sub strip 30 13 (by decide)
    rwa [show (Strip.code.drop 30).take 13 = Begin.copy4Plus by decide] at r
  have hFail : CodeAt p.image (Release.entry children + 536 + 68) Release.fail := by
    rw [placed] at loop ⊢
    have r := CodeAt.sub loop 28 3 (by decide)
    rwa [show ((island ++ Loop.code).drop 28).take 3 = Release.fail by decide] at r
  have hpair : CodeAt p.image 0x4dd8 DpBoot.embedded /\ BootPack.RbCodeAt p.image /\ CodeAt p.image 0x4bf4 BootPack.signExitCode /\ CodeAt p.image 0x4748 (Release.moveCode ++ [0x00008067#32]):=by
    have addr : Release.entry children+536+824=Release.entry children+1360:=BitVec.add_assoc _ 536 824
    rw [← addr] at mid
    obtain ⟨_,start⟩:=Loop.Resume.linked mid
    rw [BitVec.add_assoc] at start
    exact (work start tail).2
  have hResRej : CodeAt p.image (Release.entry children + 536 + 1056) Loop.Short.reject := by
    have r := CodeAt.sub (Fold91.split_code mid).1 58 3 (by decide)
    rw [placed] at r ⊢
    rwa [show (Loop.Resume.code.drop 58).take 3 = Loop.Short.reject by decide] at r
  have hResEnd : CodeAt p.image (Release.entry children + 536 + 1068) Loop.Short.endFail := by
    have r := CodeAt.sub (Fold91.split_code mid).1 61 1 (by decide)
    rw [placed] at r ⊢
    rwa [show (Loop.Resume.code.drop 61).take 1 = Loop.Short.endFail by decide] at r
  exact simulate_of_fresh h children _ rest size bodyEq d dec target image runs
    (Loop.Resume.fresh_at h placed hC4 hFail (fun x y => (work x y).1) mid tail) placed hResRej hResEnd hFail hpair.1 hpair.2.1 hpair.2.2.1 hpair.2.2.2
end
open Sr.TopE.Select.Fallback.C18 (signerTailOf signerTailOf_length signer_runsOf)
def sgSignerTail : List (BitVec 32) :=
  ((signerTailOf (RvsPackP.headerCodeWords ++ (RvsPackP.packCodeImpl ++ (RvsPackP.packH1 ++ BootPack.rbHoleA)))).eraseIdx 224).set 223 0x06061863#32
theorem sgSignerTail_length : sgSignerTail.length=491:=by
  simp only [sgSignerTail,signerTailOf_length,List.length_append,
    RvsPackP.headerCodeWords_len,RvsPackP.packCodeImpl_len,RvsPackP.packH1_len,BootPack.rbHoleA_len]
theorem scheduled {p : Parts} (h : p.Fits) {suffix : List (BitVec 32)}
    (bodyEq : p.rest=sgSignerTail ++ suffix) :
    Sr.TopE.Select.Runs p.image 0x3428 0x3964 0xfa0000:=by
  have rest:=(p.link h).rest
  rw [bodyEq] at rest
  apply signer_runsOf
  · exact (Fold91.split_code rest).1
  · exact Sr.TopE.Select.Fallback.C18.walkS_of (p.link h).lower.walk (CodeAt.sub (p.cash_at h) 180 24 (by decide)) (p.link h).lower.search.stub (p.indexSub_at h) (p.pubSub_at h) (Fold91.split_code (p.sgS_at h)).1
  · exact (p.link h).lower.search.sort
  · exact CodeAt.sub (p.link h).picker 125 26 (by rw [Sr.TopE.Select.codeW_length];omega)
section
variable {p : Parts} (h : p.Fits) (trees rest : List (BitVec 32))
    (len : trees.length=689)
    (bodyEq : p.rest=sgSignerTail ++ body (Loop.tail (Loop.Resume.code ++ trees) rest))
    (stop : p.stop=0x4f10006f) {imgs : Program -> Image} (image : imgs .sign=p.image)
    (work : CodeAt p.image (0x4114+1672) trees -> CodeAt p.image (0x4114+4428) rest ->
      Loop.Resume.Trees p (0x4114+536) /\ CodeAt p.image 0x4dd8 DpBoot.embedded /\ BootPack.RbCodeAt p.image /\ CodeAt p.image 0x4bf4 BootPack.signExitCode /\ CodeAt p.image 0x4748 (Release.moveCode ++ [0x00008067#32]))
include h len bodyEq stop image work
theorem simulate_scheduled : Simulation imgs:=by
  have entry : Release.entry sgSignerTail=0x4114:=by
    rw [Release.entry,Fold91.next,sgSignerTail_length]
    rfl
  exact simulate_of_trees h sgSignerTail trees rest len bodyEq 0xcf0 (by rw [stop];rfl)
    (by rw [entry];rfl) image (scheduled h bodyEq) (by rw [entry];exact work) entry
end
def parts (gap tail : List (BitVec 32)) (fOpen : List (BitVec 32):=[])
    (moved : List (BitVec 32):=[]) : Parts :=
  ⟨[19],(fOpen ++ List.replicate 52 19).take 52,0x6400206f,0x2410206f,0x4f10006f,Loop.Row.exit 0,
    sgSignerTail ++ body (Loop.tail (Loop.Resume.code ++ (Loop.Row.packedBody ++ gap)) tail),Mid.Pack.pool,moved⟩
theorem parts_layout (gap tail : List (BitVec 32)) (fOpen : List (BitVec 32):=[])
    (moved : List (BitVec 32):=[]) :
    Loop.Row.Layout (parts gap tail fOpen moved) :=
  ⟨rfl,rfl,rfl,rfl⟩
variable {gap tail fOpen moved : List (BitVec 32)}
theorem parts_length (len : gap.length=54) :
    (parts gap tail fOpen moved).rest.length=1595+tail.length:=by
  simp only [parts,sgSignerTail_length,body,Loop.tail,
    List.length_append,Loop.Row.packedBody_length,len,
    show Release.code.length=18 from rfl,show Begin.code.length=55 from rfl,
    show Strip.code.length=50 from rfl,island_length,show Loop.code.length=18 from rfl,
    show Loop.Gate.code.length=72 from rfl,show Loop.Fields.start.length=72 from rfl,
    show Loop.Short.code.length=32 from rfl,show Loop.Resume.code.length=78 from rfl]
  omega
theorem parts_r7 : ((parts gap tail fOpen moved).rest.drop 300).take 31 =
    Sr.Packed.sgS ++ [0xfe000893#32,0x9d1fe0ef#32,0x2e00106f#32]:=by
  have e : (parts gap tail fOpen moved).rest =
      sgSignerTail ++ body (Loop.tail (Loop.Resume.code ++ (Loop.Row.packedBody ++ gap)) tail):=rfl
  have hl : 491 ≤ sgSignerTail.length:=by rw [sgSignerTail_length]
  rw [e,List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop];omega)]
  decide +kernel
theorem parts_r4 :
    ((parts gap tail fOpen moved).rest.drop 1311).take 20=ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.SharedInit.whole:=by
  have e : (parts gap tail fOpen moved).rest.drop 908=Loop.Row.packedBody ++ (gap ++ tail):=rfl
  rw [show 1311=908+403 from rfl,← List.drop_drop,e,
    List.drop_append_of_le_length (by rw [Loop.Row.packedBody_length];omega),
    List.take_append_of_le_length (by simp only [List.length_drop,Loop.Row.packedBody_length];omega)]
  decide +kernel
theorem parts_r5 : ((parts gap tail fOpen moved).rest.drop 397).take 22=Sr.TopE.Select.leftBodyP5:=by
  have e : (parts gap tail fOpen moved).rest =
      sgSignerTail ++ body (Loop.tail (Loop.Resume.code ++ (Loop.Row.packedBody ++ gap)) tail):=rfl
  have hl : 491 ≤ sgSignerTail.length:=by rw [sgSignerTail_length]
  rw [e,List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop];omega)]
  decide +kernel
theorem parts_r6 : ((parts gap tail fOpen moved).rest.drop 66).take 29=Sr.TopE.Select.Fallback.C18.ownerHoleC:=by
  have e : (parts gap tail fOpen moved).rest =
      sgSignerTail ++ body (Loop.tail (Loop.Resume.code ++ (Loop.Row.packedBody ++ gap)) tail):=rfl
  have hl : 491 ≤ sgSignerTail.length:=by rw [sgSignerTail_length]
  rw [e,List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop];omega)]
  decide +kernel
theorem parts_rOut : ((parts gap tail fOpen moved).rest.drop 144).take 5=Sr.TopE.Select.buildDispatch:=by
  have e : (parts gap tail fOpen moved).rest =
      sgSignerTail ++ body (Loop.tail (Loop.Resume.code ++ (Loop.Row.packedBody ++ gap)) tail):=rfl
  have hl : 491 ≤ sgSignerTail.length:=by rw [sgSignerTail_length]
  rw [e,List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop];omega)]
  decide +kernel
theorem parts_rCtrlH3 : ((parts gap tail fOpen moved).rest.drop 149).take 14=Mid.Sign.ctrlH3:=by
  have e : (parts gap tail fOpen moved).rest =
      sgSignerTail ++ body (Loop.tail (Loop.Resume.code ++ (Loop.Row.packedBody ++ gap)) tail):=rfl
  have hl : 491 ≤ sgSignerTail.length:=by rw [sgSignerTail_length]
  rw [e,List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop];omega)]
  decide +kernel
theorem parts_fit (len : gap.length=54) (limit : tail.length ≤ 400) (hm : Parts.MovedFits moved) :
    (parts gap tail fOpen moved).Fits:=by
  refine ⟨by simp only [parts,List.length_cons,List.length_nil,List.length_take,
    List.length_append,List.length_replicate];omega,
    by change Mid.Pack.pool.length ≤ 60640;rw [Mid.Pack.pool_len];decide,
    by change Mid.Pack.pool.length % 16=0;rw [Mid.Pack.pool_len],
    ?_,by rw [parts_length len];omega,
    by change Mid.Pack.pool.length=36016;exact Mid.Pack.pool_len,
    rfl,hm,parts_r4,parts_r5,parts_r6,parts_r7,parts_rOut,rfl⟩
  rw [parts_length len]
  change 140012+4*(1595+tail.length)+Mid.Pack.pool.length < MAX_PROGRAM_BYTES
  rw [Mid.Pack.pool_len];unfold MAX_PROGRAM_BYTES;omega
theorem parts_size (len : gap.length=54) (limit : tail.length ≤ 400) (hm : Parts.MovedFits moved) :
    (parts gap tail fOpen moved).image.byteSize=18160+4*tail.length:=by
  rw [Parts.byteSize _ (parts_fit len limit hm),parts_length len]
  omega
theorem header_at (fit : (parts gap tail fOpen moved).Fits) :
    CodeAt (parts gap tail fOpen moved).image 0x3f68 RvsPackP.headerCodeWords:=by
  have rest:=((parts gap tail fOpen moved).link fit).rest
  change CodeAt _ 0x38dc (sgSignerTail ++ _) at rest
  have h:=CodeAt.sub (Fold91.split_code rest).1 419 23
    (by rw [sgSignerTail_length];decide)
  have heq : (sgSignerTail.drop 419).take 23=RvsPackP.headerCodeWords:=by decide +kernel
  rw [heq] at h
  exact h
theorem packCode_at (fit : (parts gap tail fOpen moved).Fits) :
    CodeAt (parts gap tail fOpen moved).image 0x3fc4 packCode:=by
  have rest:=((parts gap tail fOpen moved).link fit).rest
  change CodeAt _ 0x38dc (sgSignerTail ++ _) at rest
  have h:=CodeAt.sub (Fold91.split_code rest).1 442 10
    (by rw [sgSignerTail_length];decide)
  have heq : (sgSignerTail.drop 442).take 10=packCode:=by decide +kernel
  rw [heq] at h
  exact h
theorem packH1_at (fit : (parts gap tail fOpen moved).Fits) :
    CodeAt (parts gap tail fOpen moved).image 0x3fec RvsPackP.packH1:=by
  have rest:=((parts gap tail fOpen moved).link fit).rest
  change CodeAt _ 0x38dc (sgSignerTail ++ _) at rest
  have h:=CodeAt.sub (Fold91.split_code rest).1 452 26
    (by rw [sgSignerTail_length];decide)
  have heq : (sgSignerTail.drop 452).take 26=RvsPackP.packH1:=by decide +kernel
  rw [heq] at h
  exact h
theorem rbHoleA_at (fit : (parts gap tail fOpen moved).Fits) :
    CodeAt (parts gap tail fOpen moved).image 0x4054 BootPack.rbHoleA:=by
  have rest:=((parts gap tail fOpen moved).link fit).rest
  change CodeAt _ 0x38dc (sgSignerTail ++ _) at rest
  have h:=CodeAt.sub (Fold91.split_code rest).1 478 13
    (by rw [sgSignerTail_length]; decide)
  have heq : (sgSignerTail.drop 478).take 13=BootPack.rbHoleA:=by decide +kernel
  rw [heq] at h
  exact h
theorem packH8_at (len : gap.length=54) (limit : tail.length ≤ 400) (hm : Parts.MovedFits moved) :
    CodeAt (parts gap tail fOpen moved).image 0x4414 RvsPackP.packH8:=by
  have fit : (parts gap tail fOpen moved).Fits:=parts_fit len limit hm
  have entry : Release.entry sgSignerTail=0x4114:=by
    rw [Release.entry,Fold91.next,sgSignerTail_length];rfl
  have hlen : (Loop.Resume.code ++ (Loop.Row.packedBody ++ gap)).length=767:=by
    rw [List.length_append,List.length_append,Loop.Row.packedBody_length,len];rfl
  obtain ⟨_,_,_,_,_,loopAt,_,_,_⟩ :=
    linked_attempt fit sgSignerTail _ tail hlen rfl 0xcf0
      (by change decodeInstruction (0x4f10006f : BitVec 32)=_;rfl) (by rw [entry];rfl) entry
  have r:=loopAt.gate.padAt
  rw [entry] at r
  change CodeAt _ 0x4414 Loop.Gate.padGate at r
  rwa [show Loop.Gate.padGate=RvsPackP.packH8 by decide] at r
def batchInstalled (xs : List (BitVec 32)) : List (BitVec 32) :=
  (((((xs.set 20 0xda9ffaef#32).set 26 0xd91ffaef#32).set 27 0x4500106f#32).set
    37 0x33c0106f#32).set 45 0x5280006f#32).set 51 0x5e00006f#32
theorem batchInstalled_length (xs : List (BitVec 32)) :
    (batchInstalled xs).length = xs.length := by
  simp [batchInstalled]
theorem batchInstalled_take (xs : List (BitVec 32)) (n : Nat) :
    (batchInstalled xs).take n = batchInstalled (xs.take n) := by
  simp [batchInstalled, List.take_set]
theorem batchInstalled_class :
    ∀ q ∈ Parts.relinkWords, q.1 < 776 ∨ 828 ≤ q.1 ∨ q = (796, 0xda9ffaef#32) ∨
      q = (802, 0xd91ffaef#32) ∨ q = (803, 0x4500106f#32) ∨
      q = (813, 0x33c0106f#32) ∨ q = (821, 0x5280006f#32) ∨
      q = (827, 0x5e00006f#32) := by
  decide +kernel
theorem batchInstalled_match {xs : List (BitVec 32)} (hxs : xs.length ≤ 52) :
    ∀ q ∈ Parts.relinkWords, 776 ≤ q.1 → q.1 < 776 + (batchInstalled xs).length →
      (batchInstalled xs)[q.1 - 776]? = some q.2 := by
  intro q hq h1 h2
  rw [batchInstalled_length] at h2
  rcases batchInstalled_class q hq with h | h | h | h | h | h | h | h
  · omega
  · omega
  · subst h; simp [batchInstalled, List.length_set, show 20 < xs.length by omega]
  · subst h; simp [batchInstalled, List.length_set, show 26 < xs.length by omega]
  · subst h; simp [batchInstalled, List.length_set, show 27 < xs.length by omega]
  · subst h; simp [batchInstalled, List.length_set, show 37 < xs.length by omega]
  · subst h; simp [batchInstalled, List.length_set, show 45 < xs.length by omega]
  · subst h; simp [batchInstalled, List.length_set, show 51 < xs.length by omega]
theorem batchInstalled_agree (xs : List (BitVec 32)) :
    ∀ k ∈ List.range xs.length,
      (∀ q ∈ Parts.relinkWords, q.1 ≠ 776 + k) → (batchInstalled xs)[k]? = xs[k]? := by
  intro k hk hno
  have h20 : k ≠ 20 := fun e => hno (796, 0xda9ffaef#32) (by decide +kernel) (by omega)
  have h26 : k ≠ 26 := fun e => hno (802, 0xd91ffaef#32) (by decide +kernel) (by omega)
  have h27 : k ≠ 27 := fun e => hno (803, 0x4500106f#32) (by decide +kernel) (by omega)
  have h37 : k ≠ 37 := fun e => hno (813, 0x33c0106f#32) (by decide +kernel) (by omega)
  have h45 : k ≠ 45 := fun e => hno (821, 0x5280006f#32) (by decide +kernel) (by omega)
  have h51 : k ≠ 51 := fun e => hno (827, 0x5e00006f#32) (by decide +kernel) (by omega)
  simp only [batchInstalled,
    List.getElem?_set_ne (show (51 : Nat) ≠ k from fun e => h51 e.symm),
    List.getElem?_set_ne (show (45 : Nat) ≠ k from fun e => h45 e.symm),
    List.getElem?_set_ne (show (37 : Nat) ≠ k from fun e => h37 e.symm),
    List.getElem?_set_ne (show (27 : Nat) ≠ k from fun e => h27 e.symm),
    List.getElem?_set_ne (show (26 : Nat) ≠ k from fun e => h26 e.symm),
    List.getElem?_set_ne (show (20 : Nat) ≠ k from fun e => h20 e.symm)]
theorem parts_batch_at (fit : (parts gap tail fOpen moved).Fits) (hf : fOpen.length ≤ 52) :
    CodeAt (parts gap tail fOpen moved).image 0x1c20 (batchInstalled fOpen):=by
  have hb : (parts gap tail fOpen moved).body.length < 2 ^ 32:=by
    have cap:=((parts gap tail fOpen moved).runtime_valid fit).1
    rw [(parts gap tail fOpen moved).image_eq,Link.convert_byteSize] at cap
    unfold MAX_PROGRAM_BYTES at cap
    omega
  have hm:=Link.fallback_length (parts gap tail fOpen moved).scan (parts gap tail fOpen moved).batch fit.space
  have hc : CodeAt (parts gap tail fOpen moved).runtime
      (Link.fallbackRoot Sr.UO.offerPre (parts gap tail fOpen moved).scan+268#64)
      (parts gap tail fOpen moved).batch:=by
    rw [(parts gap tail fOpen moved).image_eq]
    refine (Link.fallback_code Sr.UO.offerPre _ _
      (parts gap tail fOpen moved).scan (parts gap tail fOpen moved).batch fit.space ?_).2.2.2.2.1
    rw [← Link.wots_length Sr.UO.offerPre _ _ hm]
    exact hb
  change CodeAt _ 0x1c20 _ at hc
  have sub:=CodeAt.sub hc 0 fOpen.length (by
    change 0+fOpen.length ≤ ((fOpen ++ List.replicate 52 19).take 52).length
    simp only [List.length_take,List.length_append,List.length_replicate];omega)
  have e : (((fOpen ++ List.replicate 52 19).take 52).drop 0).take fOpen.length=fOpen:=by
    rw [List.drop_zero,List.take_take,Nat.min_eq_left hf,List.take_left' rfl]
  change CodeAt _ 0x1c20 ((((fOpen ++ List.replicate 52 19).take 52).drop 0).take fOpen.length) at sub
  rw [e] at sub
  exact (parts gap tail fOpen moved).lift_at_relink sub (by
    change Parts.holeClear 7200 _=true
    simp only [Parts.holeClear,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    omega) (batchInstalled_length fOpen) (batchInstalled_match hf)
    (batchInstalled_agree fOpen)
section
variable (len : gap.length=54) (limit : tail.length ≤ 400) (hrb : 0 ≤ tail.length /\ tail.take 0=BootPack.rbExtCode) (hRbB : CodeAt (parts gap tail fOpen moved).image 0x1cb8 BootPack.rbHoleB) (hm : Parts.MovedFits moved)
    {imgs : Program -> Image} (image : imgs .sign=(parts gap tail fOpen moved).image)
    (work : let p:=parts gap tail fOpen moved
      Loop.Row.At p ->
      CodeAt p.image 0x4da8 Loop.Row.scanRankCode ->
      CodeAt p.image 0x4dd8 DpBoot.embedded ->
      CodeAt p.image 0x3774 Loop.Row.ftsSetup -> CodeAt p.image 0x4c28 carryCode ->
      CodeAt p.image 0x4c8c Mid.Sign.ownerEx -> Loop.Row.HolesAt p.image ->
      CodeAt p.image 0x50f0 gap -> CodeAt p.image 0x5258 tail -> Loop.Resume.Trees p 0x432c)
include len limit hrb hRbB hm image work
theorem simulate_parts : Simulation imgs:=by
  have fit : (parts gap tail fOpen moved).Fits:=parts_fit len limit hm
  refine simulate_scheduled fit (Loop.Row.packedBody ++ gap) tail ?_ rfl rfl image ?_
  · rw [List.length_append,Loop.Row.packedBody_length,len]
  intro rows post
  obtain ⟨hc,last⟩:=Fold91.split_code rows
  rw [Fold91.next,Loop.Row.packedBody_length] at last
  obtain ⟨placed,cCode,exCode,holes⟩:=Loop.Row.packed_linked (parts_layout gap tail fOpen moved)
    (CodeAt.sub ((parts gap tail fOpen moved).link fit).rest 628 9 (by have:=fit.words;omega)) hc
  obtain ⟨scan,embedded⟩:=Loop.Row.scan_and_embedded_at (by rfl) (by rfl) hc
  have rbExt : BootPack.RbCodeAt (parts gap tail fOpen moved).image:=by
    have r : CodeAt (parts gap tail fOpen moved).image 0x4184 BootPack.rbCode := by
      have r0 := CodeAt.sub ((parts gap tail fOpen moved).link fit).rest 554 10 (by have := fit.words; omega)
      have hpre : (sgSignerTail ++ Release.code ++ Begin.packet ++ Begin.ask ++ Begin.samplerCore ++ Begin.prepHoleB).length = 554 := by
        simp only [List.length_append, sgSignerTail_length, show Release.code.length = 18 from rfl,
          show Begin.packet.length = 10 from rfl, show Begin.ask.length = 1 from rfl,
          show Begin.samplerCore.length = 24 from rfl, show Begin.prepHoleB.length = 10 from rfl]
      have hrest : (parts gap tail fOpen moved).rest =
          (sgSignerTail ++ Release.code ++ Begin.packet ++ Begin.ask ++ Begin.samplerCore ++ Begin.prepHoleB) ++
          (BootPack.rbCode ++ (Strip.code ++ ((island ++ Loop.code) ++ Loop.tail (Loop.Resume.code ++ (Loop.Row.packedBody ++ gap)) tail))) := by
        simp only [parts, body, Begin.code, Begin.samplerCode12, List.append_assoc]
      have hslice : ((parts gap tail fOpen moved).rest.drop 554).take 10 = BootPack.rbCode := by
        rw [hrest, List.drop_left' hpre, List.take_left' BootPack.rbCode_len]
      rwa [hslice] at r0
    have hcC:=CodeAt.sub ((parts gap tail fOpen moved).link fit).lower.search.retry.chains 80 12 (by decide)
    rw [show (Sr.UO.Retry.chainsWords.drop 80).take 12=BootPack.rbHoleC by decide] at hcC
    have hcA1 : CodeAt (parts gap tail fOpen moved).image 0x276c BootPack.rbHoleA1:=by
      have r1:=CodeAt.sub ((parts gap tail fOpen moved).ownerA1_at fit) 0 3 (by decide)
      rwa [show (ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.ownerHoleA1.drop 0).take 3=BootPack.rbHoleA1 by decide] at r1
    have hcA2 : CodeAt (parts gap tail fOpen moved).image 0x29ac BootPack.rbHoleA2:=by
      have r2:=CodeAt.sub ((parts gap tail fOpen moved).ownerA2_at fit) 42 4 (by decide)
      rwa [show (ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.ownerHoleA2.drop 42).take 4=BootPack.rbHoleA2 by decide] at r2
    have hcF : CodeAt (parts gap tail fOpen moved).image 0x32e0 BootPack.rbHoleF:=by
      have rF : CodeAt (parts gap tail fOpen moved).image 0x32e0 ((Sr.C18.sgWalk.drop 90).take 3) := Sr.C18.code_at_eq (CodeAt.sub ((parts gap tail fOpen moved).link fit).lower.walk 90 3 (by decide)) (by decide)
      rwa [show (Sr.C18.sgWalk.drop 90).take 3=BootPack.rbHoleF by decide] at rF
    exact ⟨r,rbHoleA_at fit,hRbB,hcC,holes.rbB1,hcA1,hcA2,hcF⟩
  have hCopy : CodeAt (parts gap tail fOpen moved).image 0x4748 (Release.moveCode ++ [0x00008067#32]) := by
    have r := placed.linked.copy
    rwa [show Loop.Store.copyCode = Release.moveCode ++ [0x00008067#32] by decide] at r
  exact ⟨work placed scan embedded (CodeAt.sub ((parts gap tail fOpen moved).link fit).extraCode 0 14 (by decide)) cCode exCode holes last post,embedded,rbExt,holes.signExit,hCopy⟩
end
section
variable (len : gap.length=54) (limit : tail.length ≤ 400) (hrb : 0 ≤ tail.length /\ tail.take 0=BootPack.rbExtCode) (hRbB : CodeAt (parts gap tail fOpen moved).image 0x1cb8 BootPack.rbHoleB) (hm : Parts.MovedFits moved)
    {imgs : Program -> Image} (image : imgs .sign=(parts gap tail fOpen moved).image)
    (work : let p:=parts gap tail fOpen moved
      CodeAt p.image 0x4da8 Loop.Row.scanRankCode ->
      CodeAt p.image 0x4dd8 DpBoot.embedded ->
      CodeAt p.image 0x3774 Loop.Row.ftsSetup -> CodeAt p.image 0x4c28 carryCode ->
      CodeAt p.image 0x4c8c Mid.Sign.ownerEx -> Loop.Row.HolesAt p.image ->
      CodeAt p.image 0x50f0 gap -> CodeAt p.image 0x5258 tail -> Loop.Row.Suffix p)
include len limit hrb hRbB hm image work
theorem simulate_of_suffix : Simulation imgs:=by
  refine simulate_parts len limit hrb hRbB hm image ?_
  intro p hc scan embedded fSet cCode exCode holes front back
  have fit : (parts gap tail fOpen moved).Fits:=parts_fit len limit hm
  exact @Loop.Row.trees (parts gap tail fOpen moved)
    (Sr.UO.Retry.jumps_of_linked ((parts gap tail fOpen moved).link fit).lower.search.retry)
    fit (parts_layout gap tail fOpen moved) hc
    (Loop.Row.finish_of_suffix fit (work scan embedded fSet cCode exCode holes front back))
end
end ShrincsGolfCandidate.S2769.Machine.Survive.Signer
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (skSeedOf)
open ShrincsGolfCandidate.S2795.Machine.RodInit (seed_lo seed_hi)
open Ntt.Pass (w)
open Starts (Parts)
open OracleComp OracleSpec StrideRun
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
structure Retained (p : Parts) (gd : PairedVerify.Item) (sk : SecretKey) (msg : Message) (top : Scheme.Top)
    (x : BitVec 256) (fuel i j : Nat) (c : PrefixCache)
    (w2 w1 w0 : Selected) (a2 a1 a0 : Active) (t : MachineState) : Prop where
  saved : Resume.Saved p t sk msg top x fuel i j gd.pos
  pending : Resume.Pending t j c
  digest : Mid.DigMem t gd
  two : Held 2 gd w2 a2 t (t.getMem (Carry.slot 2))
  one : Held 1 gd w1 a1 t (t.getMem (Carry.slot 1))
  zero : Held 0 gd w0 a0 t (t.getMem (Carry.slot 0))
  carry : t.getMem 0x1a038=w (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2
variable {p : Parts} {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
  {fuel i j : Nat} {gd : PairedVerify.Item} {c : PrefixCache} {w2 w1 w0 : Selected} {a2 a1 a0 : Active}
  {s t : MachineState} {o : Mid.Sign.OwnerOut}
def Stable (s t : MachineState):=∀ q : Word,
  q.toNat < 80 \/ (0x10000 ≤ q.toNat /\ q.toNat < 0x40000) \/
    (0x100000 ≤ q.toNat /\ q.toNat < 0x700000) \/
    (0xb80000 ≤ q.toNat /\ q.toNat < 0xeda000) \/ 0xfa0000 ≤ q.toNat ->
      t.getMem q=s.getMem q
theorem Retained.keep (fit : p.Fits)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s)
    (keep : Stable s t) (dig : Mid.DigMem t gd) :
    Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t:=by
  have held {r : Fin 3} {win : Selected} {active : Active}
      (h : Held r gd win active s (s.getMem (Carry.slot r.castSucc))) :
      Held r gd win active t (t.getMem (Carry.slot r.castSucc)):=by
    rw [keep _ (by fin_cases r <;> decide)]
    apply h.keep
    · have:=FreshRows.slab_room r
      intro q lo hi
      apply keep;omega
    · intro k hk q hq
      obtain ⟨ll,lr,lim,_⟩:=Store.bounds r hk
      apply keep;omega
  refine ⟨input.saved.keep fit (fun q hq => keep q (by omega)),
    ⟨input.pending.prefixAt.keep ?_,input.pending.one,input.pending.zero⟩,
    dig,held input.two,held input.one,held input.zero,
    (keep _ (by decide)).trans input.carry⟩
  · intro a ha
    apply keep
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
theorem retain (fit : p.Fits) (input : Input p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s)
    (ready : Mid.Sign.Ready s t gd o) :
    Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t:=by
  refine Retained.keep fit ⟨input.saved,input.pending,input.digest,input.two,input.one,input.zero,input.carry⟩
    ?_ (Mid.Sign.dig_frame ready.frame ?_ input.digest)
  · intro q hq
    apply ready.frame
    simp [Mid.Sign.rdR,slotA]
    omega
  · intro n lo mid hi
    simp [Mid.Sign.rdR,slotA]
    omega
theorem loaded_prefix {a : Nat} {xs ys : List Byte} (h : DataAt (xs ++ ys) a t)
    (len : xs.length % 8=0) : DataAt xs a t:=by
  intro i hi
  have v:=h i (by rw [List.length_append];omega)
  rw [Machine.drop_take_left (by omega)] at v
  exact v
theorem loaded_suffix {a n b : Nat} {xs ys : List Byte} (h : DataAt xs a t)
    (atBase : a+n=b) (aligned : n%8=0) (part : xs.drop n=ys) : DataAt ys b t:=by
  subst ys b
  intro i hi
  rw [List.length_drop] at hi
  have v:=h (n/8+i) (by omega)
  rw [show 8*(n/8+i)=n+8*i by omega,← Nat.add_assoc,← List.drop_drop] at v
  exact v
theorem f_loaded (fit : p.Fits) (data : DataAt p.runtime.data (dataBase p.runtime) t)
    {u : Nat} (hu : u=4 \/ u=5 \/ u=6) : DataAt (fTable u) (fAddr u) t:=by
  let extra:=p.extra ++ Sr.UO.Retry.Lower.books
  obtain ⟨le,al⟩:=p.data_fit fit
  obtain ⟨_,_,_,pos,eq⟩:=Link.linked (Link.conversions p.body) extra le al
  have all : DataAt fTables RO_SEARCH_F t:=by
    refine loaded_prefix (ys:=signDataSections.flatMap Prod.snd) ?_ (by rw [fTables_length])
    exact loaded_suffix (n:=74624+extra.length) data ((Nat.add_assoc _ _ _).symm.trans pos)
      (by change extra.length%16=0 at al;omega) eq
  have len (k : Nat) : (fTable k).length%8=0:=by rw [fTable_length];omega
  have l4:=fTable_length 4
  have l5:=fTable_length 5
  unfold fTables at all
  have mid : DataAt (fTable 5 ++ fTable 6) (fAddr 5) t :=
    loaded_suffix all (n:=(fTable 4).length) (by rw [l4];rfl) (len _) List.drop_left
  rcases hu with rfl | rfl | rfl
  · exact loaded_prefix all (len _)
  · exact loaded_prefix mid (len _)
  · exact loaded_suffix mid (n:=(fTable 5).length) (by rw [l5];rfl) (len _) List.drop_left
theorem search_inputs (fit : p.Fits)
    (old : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : Mid.Sign.Ready s t gd o) :
    DataAt (fTable gd.pos.uLog) (fAddr gd.pos.uLog) t /\
    Sr.UO.Guard.Describes gd.pos.uLog 0 (ftsShape gd.pos.uLog) /\
    (∀ d < 3,(PairedVerify.digits PairedVerify.books gd 0).getD d 0 ≤ CodeW.cap 0 d /\
      t.getMem (0x1240+w (8*d))=w ((PairedVerify.digits PairedVerify.books gd 0).getD d 0)) /\
    (∀ i < fTips gd.pos.uLog,NodeAt t (w (0xc0000+64*i)) (o.1.getD i 0).1 /\
      NodeAt t (w (0xc0020+64*i)) (o.1.getD i 0).2):=by
  have u:=FtsSignP.uLog_mem gd.pos
  refine ⟨f_loaded fit old.saved.inp.1 u,Sr.UO.Guard.describes_fts (by omega),?_,?_⟩
  · intro d hd
    have caps:=Mid.Sign.RvsOwn.owner_caps gd 0 (gd.owner 0) (by decide)
    have len : d < (Mid.ownerDigits gd 0 (gd.owner 0)).length:=by
      rw [caps.1]
      exact lt_of_lt_of_le hd (show 3 ≤ 4 by decide)
    exact ⟨caps.2.2 d len,out.digits d len⟩
  · intro i hi
    have h:=out.tops i (by rw [out.length];exact hi)
    rw [show 0xc0000+64*i+32=0xc0020+64*i by omega] at h
    exact h
def after (sk : SecretKey) (top : Scheme.Top) (x : BitVec 256) (i : Nat)
    (gd : PairedVerify.Item) (c : PrefixCache) (w2 w1 w0 : Selected) (a2 a1 a0 : Active)
    (o : Mid.Sign.OwnerOut) : OracleComp HashSpec Outcome:=do
  let cr:=(auth0Strip 0 (sibling gd.pos 0 w0.pair)).2
  let k:=gd.pos.uLog+3
  let ctx:=ftsCtx gd.pos.nat o.1 (PairedVerify.digits PairedVerify.books gd 0)
  let r ← fullUP (upCtx ctx k 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
    (PairedVerify.choose0 cr) (ftsShape gd.pos.uLog) k
  let some (f,d0) ← askFts gd (r.map fun v =>
      (openFts (PairedVerify.old gd) v.1 o.2.1 o.2.2,(HT0.checked cr v.2).getD []))
    | return .inl (c.mark gd.pos 0)
  let o3 ← signTopM (skSeedOf sk) top gd.pos w2.word
  let os:=[PairedVerify.NewRow.openLayer gd.pos 0 w0 a0 d0,PairedVerify.NewRow.openLayer gd.pos 1 w1 a1 w0.word,
    PairedVerify.NewRow.openLayer gd.pos 2 w2 a2 w1.word,o3]
  return .inr (encodeSig (mkSig (saltAt (saltSeed x) i) gd.pos f fun k => os.getD k o3))
theorem last_eq : last sk top x i gd c w2 w1 w0 a2 a1 a0 =
    PairedVerify.signRounds (skSeedOf sk) gd ROUNDS [] >>= after sk top x i gd c w2 w1 w0 a2 a1 a0:=by
  rw [last,fts_again]
  simp only [pairedOffer,bind_assoc]
  refine bind_congr fun ⟨tops,g,eds⟩ => ?_
  simp only [after,pure_bind]
  rfl
structure SearchReady (gd : PairedVerify.Item) (o : Mid.Sign.OwnerOut) (t : MachineState) : Prop where
  pc : t.pc=0x3810
  stack : t.getReg .x2=0xfa0000
  desc : Sr.UO.Guard.Grid.Descriptors gd.pos.uLog t
  tree : Sr.Packed.TreeAt (Sr.UO.Guard.Grid.plan gd.pos.uLog) t (ftsShape gd.pos.uLog) 1
    (PSt.init (ftsShape gd.pos.uLog))
  digits : ∀ d < 3,(PairedVerify.digits PairedVerify.books gd 0).getD d 0 ≤ CodeW.cap 0 d /\
    t.getMem (0x1240+w (8*d))=w ((PairedVerify.digits PairedVerify.books gd 0).getD d 0)
  tops : TopsAt t 0xc0000 o.1
  length : o.1.length=fTips gd.pos.uLog
  guard : NodeAt t (w (slotA 0)) o.2.1
  size : o.2.2.length=43
  edges : ∀ i < 43,NodeAt t (w (slotA (4+i))) (o.2.2.getD i 0)
  rows : ∀ d < gd.pos.uLog+4,∀ z < 2^d,Sr.UO.Guard.Grid.Row t gd.pos.uLog d z
  clear : ∀ k < 49152,t.getMem (w (0x9e0000+8*k))=0
theorem guard_merge (fit : p.Fits) :
    CodeAt p.image 0x2420 ShrincsGolfCandidate.S2795.Machine.Img.CODE_hash_merge_m:=by
  have bound : 1816+p.tail.length < 2^32:=by
    have:=fit.limit
    unfold MAX_PROGRAM_BYTES at this
    rw [p.length];omega
  obtain ⟨_,_,blocks,_,_⟩:=Sr.UO.Retry.Lower.linked p.scan p.batch Starts.bootJump
    p.fail p.win p.tail p.extra fit.space bound
  exact (p.lift_guard blocks).merge
theorem guard_blocks (fit : p.Fits) (node : CodeAt p.image 0x389c ShrincsGolfCandidate.S2795.Machine.Img.CODE_hout_node_c1) :
    Sr.UO.Guard.Blocks p.image:=by
  have bound : 1816+p.tail.length < 2^32:=by
    have:=fit.limit
    unfold MAX_PROGRAM_BYTES at this
    rw [p.length];omega
  obtain ⟨_,_,blocks,_,_⟩:=Sr.UO.Retry.Lower.linked p.scan p.batch Starts.bootJump
    p.fail p.win p.tail p.extra fit.space bound
  exact (p.lift_guard blocks).blocks node
structure WalkReady (gd : PairedVerify.Item) (o : Mid.Sign.OwnerOut) (t : MachineState) : Prop where
  pc : t.pc=0x2d1c
  here : Sr.Packed.Here t 1
  desc : Sr.UO.Guard.Grid.Descriptors gd.pos.uLog t
  tree : Sr.Packed.TreeAt (Sr.UO.Guard.Grid.plan gd.pos.uLog) t (ftsShape gd.pos.uLog) 1
    (PSt.init (ftsShape gd.pos.uLog))
  args : ∀ d < 3,Sr.UO.Guard.Grid.Walk.Input t gd.pos.nat d (PairedVerify.digits PairedVerify.books gd 0)
  tops : TopsAt t 0xc0000 o.1
  length : o.1.length=fTips gd.pos.uLog
  guard : NodeAt t (w (slotA 0)) o.2.1
  size : o.2.2.length=43
  edges : ∀ i < 43,NodeAt t (w (slotA (4+i))) (o.2.2.getD i 0)
theorem WalkReady.env (ready : WalkReady gd o t) :
    Sr.UO.Guard.Grid.Walk.Env t gd.pos.uLog gd.pos.nat o.1 (PairedVerify.digits PairedVerify.books gd 0):=by
  have lg:=FtsSignP.uLog_mem gd.pos
  exact ⟨by omega,by omega,ready.desc,ready.args,ready.tops,ready.length⟩
open Sr.UO.Guard.Grid in
theorem walk_entry_frame (fit : p.Fits) (hc : Sr.UO.Guard.Grid.Walk.At p.image)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : SearchReady gd o t) :
    ∃ v,Steps p.image t 10 10 v /\ MemEqOutside [(0xf90078,0xf90080)] t v /\
      Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 v /\ WalkReady gd o v:=by
  obtain ⟨v,run,pc,fixed,here,frame⟩:=Walk.enter_run hc out.pc
  have u:=FtsSignP.uLog_mem gd.pos
  have hu : 4 ≤ gd.pos.uLog:=by omega
  have hv : gd.pos.uLog ≤ 6:=by omega
  have keep (q : Word) (hq : q.toNat < 0xf90078) : v.getMem q=t.getMem q :=
    frame q (by simp;omega)
  have built : Built v v gd.pos.uLog:=by
    refine ⟨?_,?_,rfl,fun _ _ => rfl⟩
    · intro d hd z hz
      have lim:=(Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans (width hu hv).1
      rw [pow_succ] at lim
      refine (out.rows d hd z hz).keep ?_ (by omega)
      intro q _ hi
      apply keep
      unfold Sr.Packed.stateAddr at hi
      omega
    · intro k hk
      exact (keep _ (by rw [bv_ofNat_toNat_of_lt (by omega)];omega)).trans (out.clear k hk)
  have node {n : Nat} {y : ShrincsGolfCandidate.S2795.Node} (bound : n+16 < 0xf90078) :
      NodeAt t (w n) y -> NodeAt v (w n) y :=
    FtsSignP.node_frame frame (by omega) (by simp;omega)
  have dg:=Mid.Sign.dig_frame frame (by intro n h1 h2 h3;simp;omega) input.digest
  refine ⟨v,run,frame,input.keep fit ?_ dg,pc,here,built.descriptors hu hv,built.tree hu hv,?_,?_,
    out.length,node (by decide) out.guard,out.size,
    fun k hk => node (by unfold slotA;omega) (out.edges k hk)⟩
  · intro q hq
    apply frame
    simp;omega
  · intro d hd
    refine ⟨fixed,dg.pos,(keep _ ?_).trans (out.digits d hd).2,(out.digits d hd).1,?_⟩
    · interval_cases d <;> decide
    · have h0 : gd.pos.lf0.val < 512:=gd.pos.lf0.isLt
      have h1 : gd.pos.lf1.val < 992:=gd.pos.lf1.isLt
      have h2 : gd.pos.lf2.val < 512:=gd.pos.lf2.isLt
      have h3 : gd.pos.lf3.val < 412:=gd.pos.lf3.isLt
      unfold HTPos.nat
      omega
  · intro k hk
    have lim : o.1.length ≤ 512:=by
      rw [out.length,fTips]
      rcases u with h|h|h <;> rw [h] <;> decide
    exact ⟨node (by omega) (out.tops k hk).1,node (by omega) (out.tops k hk).2⟩
open Sr.UO.Guard.Grid in
theorem walk_entry (fit : p.Fits) (hc : Sr.UO.Guard.Grid.Walk.At p.image)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : SearchReady gd o t) :
    ∃ v,Steps p.image t 10 10 v /\
      Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 v /\ WalkReady gd o v:=by
  obtain ⟨v,run,_,st,ready⟩:=walk_entry_frame fit hc input out
  exact ⟨v,run,st,ready⟩
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000
def pad (n : Nat) (xs : List (BitVec 32)):=xs ++ List.replicate (n - xs.length) 19
theorem pad_length {n : Nat} {xs : List (BitVec 32)} (h : xs.length ≤ n) :
    (pad n xs).length=n:=by
  rw [pad,List.length_append,List.length_replicate]
  omega
def fGap (row : List (BitVec 32)) :=
  Mid.Sign.controller ++ pad 34 row
variable {row tail : List (BitVec 32)}
theorem fGap_length (hr : row.length ≤ 34) :
    (fGap row).length=54:=by
  simp only [fGap,List.length_append,Mid.Sign.controller_length,
    pad_length hr]
theorem fGap_linked {im : Image} (hr : row.length ≤ 34)
    (hc : CodeAt im 0x50f0 (fGap row)) :
    CodeAt im 0x50f0 Mid.Sign.controller /\ CodeAt im 0x5140 row:=by
  obtain ⟨ctrl,prep⟩:=Fold91.split_code hc
  exact ⟨ctrl,(Fold91.split_code prep).1⟩
end ShrincsGolfCandidate.S2769.Machine.Survive.Signer
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795 (nodeLo0 nodeLo1 Node)
open Ntt.Pass (w)
open HtS (lfN)
open Fold91 (split_code)
set_option maxRecDepth 8000
def putRem : List (BitVec 32):=[0x00a43023,0x00b43423]
shrincs_block putRemBlock:=symRun {} putRem 0x1000#64 2
def remSlot (l : Nat):=ADDR_CARRY+w (16*(l+1))
theorem putRem_run {im : Image} {pc : Word} {s : MachineState} {l : Nat}
    (hc : CodeAt im pc putRem) (hp : s.pc=pc) (hl : l < 4)
    (ptr : s.getReg .x8=remSlot l) :
    ∃ t,Steps im s 2 2 t /\ t.pc=pc+8 /\
      t.getMem (remSlot l)=s.getReg .x10 /\ t.getMem (remSlot l+8#64)=s.getReg .x11 /\
      (∀ a,a ≠ remSlot l -> a ≠ remSlot l+8#64 -> t.getMem a=s.getMem a) /\
      ∀ r,t.getReg r=s.getReg r:=by
  have ok : accessValid (s.getReg .x8) 8=true /\ accessValid (s.getReg .x8+8) 8=true:=by
    rw [ptr]
    interval_cases l <;> decide
  refine ⟨_,symRun_reloc putRemBlock rfl hc s hp (by
    simp only [Result.obligs,putRemBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BitVec.add_zero]
    exact ok.symm),bv_reloc_pc0 pc 8,?_,?_,?_,?_⟩
  · have ne : remSlot l ≠ remSlot l+8#64:=by interval_cases l <;> decide
    simp [SymState.toState_getMem,putRemBlock.res,memEval,Addr.eval,E.eval,ptr,ne]
  · simp [SymState.toState_getMem,putRemBlock.res,memEval,Addr.eval,E.eval,ptr]
  · intro a ha hb
    simp [SymState.toState_getMem,putRemBlock.res,memEval,Addr.eval,E.eval,ptr,ha,hb]
  · intro r
    cases r <;> rfl
theorem rem_run {im : Image} {pc : Word} {s : MachineState} {l : Nat} {o : LayerOut}
    (hc : CodeAt im 0x4c28 carryCode) (hs : CodeAt im pc putRem) (hl : l < 4)
    (hp : s.pc=0x4c28) (ra : s.getReg .x1 &&& ~~~1#64=pc)
    (ptr : s.getReg .x8=remSlot l) (node : NodeRegs s .x10 .x11 .x12 (o.path.getD 0 0))
    (d : s.getReg .x13=w (htCarryT l)) :
    ∃ t k c,k ≤ 514 /\ c ≤ 514 /\ Steps im s k c t /\ t.pc=pc+8 /\
      W2At t (ADDR_CARRY+w (16*(l+1))) (auth0Strip l (o.path.getD 0 0)).1 /\
      t.getReg .x12=w (auth0Strip l (o.path.getD 0 0)).2 /\ RegsPreserved callerClob s t /\
      ∀ a,a ≠ remSlot l -> a ≠ remSlot l+8#64 -> t.getMem a=s.getMem a:=by
  obtain ⟨v,k,c,bk,bc,call,ret,lo,hi,bit⟩ :=
    carry_run hc s _ l hl hp node.1 node.2.1 node.2.2 d
  obtain ⟨t,save,pt,x,y,mem,regs⟩:=putRem_run hs (ret.1.trans ra) hl
    ((ret.2.1 .x8 (by decide)).trans ptr)
  exact ⟨t,k+2,c+2,by omega,by omega,call.trans save,pt,⟨x.trans lo,y.trans hi⟩,
    (regs _).trans bit,fun r h => (regs _).trans (ret.2.1 r h),
    fun a ha hb => (mem a ha hb).trans (ret.2.2 a (by simp))⟩
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Carry
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (skSeedOf)
open ShrincsGolfCandidate.S2795.Machine.RodInit (seed_lo seed_hi)
open Ntt.Pass (w)
open Starts (Parts)
open OracleComp OracleSpec StrideRun
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
variable {p : Parts} {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
  {fuel i j : Nat} {gd : PairedVerify.Item} {c : PrefixCache} {w2 w1 w0 : Selected} {a2 a1 a0 : Active}
  {s t : MachineState} {o : Mid.Sign.OwnerOut}
open Sr.UO.Guard.Grid in
theorem WalkReady.first {im : Image} {m n : Nat} {l r : Tr}
    (ready : WalkReady gd o t) (hc : Route.At im) (hw : Walk.At im) (blocks : Sr.UO.Guard.Blocks im)
    (eq : ftsShape gd.pos.uLog=.join m n l r) :
    let u:=gd.pos.uLog
    let ctx:=Route.context u gd.pos.nat o.1 (PairedVerify.digits PairedVerify.books gd 0) (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)
    let h:=Route.initial l r
    SimRun im t (fillP m (nextP ctx l (u+2) 0) (nextP ctx r (u+2) 1) (l.cap+r.cap) h)
      (Route.fillCost u l r h) fun v y k =>
        k.cycles+SFit.sortBelow false (ftsShape u)+1999728 ≤ Sr.Wk.listBudget u /\
        k.blocks ≤ (ftsShape u).lazyHard ftsWeight (u+3) /\
        ∃ fee ≤ Route.fillCost u l r h,Route.RootResult u m n l r t h v y fee k.blocks:=by
  intro u ctx h
  refine (Route.first_run (tree:=htTree 0 gd.pos.nat) (lf:=gd.pos.leafAt 0)
    hc hw blocks ready.env ready.pc ready.here ready.tree eq).conseq le_rfl ?_
  rintro v y k ⟨fee,le,_,bill,post⟩ _
  have cap:=post.blocks
  rw [← eq] at cap
  have room:=Route.room_first ready.env.lo ready.env.hi eq
  unfold ORACLE_QUERY_RISCV_CYCLES at bill
  exact ⟨by dsimp only [u];omega,by dsimp only [u];omega,fee,le,post⟩
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000
open Sr.UO.Guard.Grid
end ShrincsGolfCandidate.S2769.Machine.Survive.Signer
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)
set_option maxRecDepth 8000
structure Reader (im : Image) : Prop where
  code : PartnersAt im
  jumps : Sr.UO.Retry.Jumps im
  hit : ∀ s : MachineState,s.pc=hitPC -> s.getReg .x3=0x2f64 ->
    Steps im s 1 1 (s.setPC 0x2f64)
  lost : ∀ s : MachineState,s.pc=failPC -> s.getReg .x3=0x2f64 ->
    Steps im s 1 1 (s.setPC 0x2f58)
  more : ∀ s : MachineState,s.pc=u1P 44 -> s.getReg .x3=0x2f64 ->
    Steps im s 1 1 (s.setPC 0x2d1c)
def parentF (gd : PairedVerify.Item) (cr : Nat) : Up :=
  ⟨0,htTree 0 gd.pos.nat,gd.pos.leafAt 0,cr,RO_META⟩
def query (gd : PairedVerify.Item) (o : Mid.Sign.OwnerOut) (cr : Nat) :=
  let u:=gd.pos.uLog
  fullUP (Route.context u gd.pos.nat o.1 (PairedVerify.digits PairedVerify.books gd 0) (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
    (PairedVerify.choose0 cr) (ftsShape u) (u+3)
abbrev Answer:=Option ((VT × VT) × BitVec 256)
def chosen (a b : PSt) (x y : Nat) (ans : BitVec 256) : Answer :=
  if a.twins || b.twins then none else some ((a.pick x,b.pick y),ans)
structure Candidate (u : Nat) (s : MachineState) (a b : PSt) (x y : Nat) : Prop where
  pc : s.pc=0x3848
  sp : s.getReg .x2=0xf90000
  desc : Descriptors u s
  rows : ∃ m n l r,ftsShape u=.join m n l r /\
    Route.StateAt u s l 2 a /\ Route.StateAt u s r 3 b /\
    Even l a /\ Even r b /\ Indexed a /\ Indexed b
  left : x < a.es.length
  right : y < b.es.length
  xl : s.getReg .x24=w (x+1)
  xr : s.getReg .x25=w (y+1)
def searchWrites : List (Nat × Nat) :=
  [(0x1000,0x1060),(0x1260,0x1310),(0x4900,0x49b8),(0x40000,0x50000),
   (0x700000,0xb40000),(0xf80000,0xfa0000)]
def SearchSpec (im : Image) : Prop :=
  Reader im -> Walk.At im -> Route.At im -> Guard.Blocks im ->
  ∀ {gd o s cr},WalkReady gd o s -> cr < htCarryT 0 -> OfferFix (parentF gd cr) s ->
    ub s 112=w (mTop 4) -> ub s 120=w SKIP_K ->
    SimRun im s (query gd o cr) 300000000 fun t z c =>
      c.cycles+SFit.sortBelow false (ftsShape gd.pos.uLog) ≤ 300000000 /\
      MemEqOutside searchWrites s t /\
      ((t.pc=0x2f9c /\ z=none) \/ ∃ a b x y ans,
        Candidate gd.pos.uLog t a b x y /\ z=chosen a b x y ans /\
        WDigs t ((HT0.checked cr ans).getD []) (htL 0))
def twinWrites : List (Nat × Nat) :=
  [(0x50000,0x78000),(0x700000,0xb40000),(0xeda000,0xfa0000)]
def TwinsSpec (im : Image) : Prop :=
  CodeAt im 0x348c CODE_sort ->
  ∀ {u s a b x y},4 ≤ u -> u ≤ 6 -> Candidate u s a b x y ->
    ∃ t k c,k ≤ c /\ c ≤ SFit.sortBelow false (ftsShape u)+20000000 /\
      Steps im s k c t /\ MemEqOutside twinWrites s t /\
      if a.twins || b.twins then t.pc=0x2f9c else
        t.pc=0x2ef4 /\ VTAt t 0x60000 (a.pick x) 2 /\ VTAt t 0x60000 (b.pick y) 3 /\
        MidAt t (a.pick x) (u+2) 2 /\ MidAt t (b.pick y) (u+2) 3
def ReadSpec (im : Image) : Prop :=
  ∀ {s : MachineState} {gd : PairedVerify.Item} {q : VT × VT} {g es ds},
    s.pc=0x2ef4 -> Mid.DigMem s gd -> PairFAt s 0x60000 gd.pos.uLog q ->
    SimRun im s (askFts gd (some (openFts (PairedVerify.old gd) q g es,ds))) 996 fun t y c =>
      c.cycles ≤ 996 /\ t.pc=0x1c20 /\ y=some (openFts (PairedVerify.old gd) q g es,ds) /\
      MemEqOutside [(0x1000,0x1060),(0x4900,0x49b8)] s t
def fWrites : List (Nat × Nat) :=
  [(slotA 1,slotA 4),(mnodeA 0,mnodeA 6),(0x1a40,0x1a48)]
def FOpenSpec (im : Image) : Prop :=
  ∀ {s : MachineState} {gd : PairedVerify.Item} {q : VT × VT} {g es},
    s.pc=0x1c20 -> Mid.DigMem s gd -> PairFAt s 0x60000 gd.pos.uLog q ->
    NodeAt s (w (slotA 0)) g -> (∀ i < 43,NodeAt s (w (slotA (4+i))) (es.getD i 0)) ->
    ∃ t k c,k ≤ 100000 /\ c ≤ 100000 /\ Steps im s k c t /\ t.pc=0x30dc /\
      MemEqOutside fWrites s t /\ FtsInMem t (PairedVerify.old gd) (openFts (PairedVerify.old gd) q g es)
def topLayer (p : HTPos) (top : Scheme.Top) (ds : List Nat) : LayerOut :=
  let lf:=p.leafAt 3
  let path:=authPath 3 lf top.pair
  ⟨0,path.2,(List.range (htL 3)).map fun c =>
    Sparse.read (top.cache.getD lf []) c (htWidth 3 c - 1 - ds.getD c 0),path.1,(0,0)⟩
def layers (p : HTPos) (top : Scheme.Top) (w2 w1 w0 : Selected)
    (a2 a1 a0 : Active) (ds : List Nat) (l : Nat) : LayerOut :=
  let o3:=topLayer p top w2.word
  [PairedVerify.NewRow.openLayer p 0 w0 a0 ds,PairedVerify.NewRow.openLayer p 1 w1 a1 w0.word,PairedVerify.NewRow.openLayer p 2 w2 a2 w1.word,o3].getD l o3
structure PathMem (s : MachineState) (p : HTPos) (l : Nat) (o : LayerOut) : Prop where
  ctr : s.getMem (ADDR_CTRS+w (8*l))=w o.ctr
  nonce : NonceAt s l o.nonce
  rem : W2At s (ADDR_CARRY+w (16*(l+1))) (auth0Strip l (o.path.getD 0 0)).1
  path : ∀ j < pathLen l (p.leafAt l) - 1,
    NodeAt s (w (mnodeA (laySlot p l+j))) (o.path.getD (j+1) 0)
def pathWrites (p : HTPos) : List (Nat × Nat) :=
  [(0x1070,0x1090),(0x10a0,0x10e0),(0x1a20,0x1a40),(mnodeA p.uLog,mnodeA 37),
    (0x40000,0x50000),(0xf80000,0xfa0000)]
def PathsSpec (im : Image) : Prop :=
  CodeAt im 0x4c28 carryCode ->
  ∀ {p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s} (ds : List Nat),
    Retained p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s -> s.pc=0x30dc ->
    ∃ t k c,k ≤ 1000000 /\ c ≤ 1000000 /\ Steps im s k c t /\ t.pc=0x20bc /\
      MemEqOutside (pathWrites gd.pos) s t /\
      ∀ l < 4,PathMem t gd.pos l (layers gd.pos top w2 w1 w0 a2 a1 a0 ds l)
def chainWrites:=[(slotA 47,slotA 133),(0x40000,0x50000),(0xf80000,0xfa0000)]
def ChainsSpec (im : Image) : Prop :=
  ∀ {p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s ds},
    Retained p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s -> s.pc=0x20bc ->
    WDigs s ds (htL 0) -> ZeroWord ds ->
    ∃ t k c,k ≤ 1000000 /\ c ≤ 1000000 /\ Steps im s k c t /\ t.pc=0x3f68 /\
      MemEqOutside chainWrites s t /\
      ∀ l < 4,∀ b < htL l,NodeAt t (w (slotA (1+htChainOff l+b)))
        ((layers gd.pos top w2 w1 w0 a2 a1 a0 ds l).chains.getD b 0)
def OwnerOK (o : Mid.Sign.OwnerOut) :=
  InStep1 o.2.1 /\ ∀ z ∈ o.2.2,InChain z
def OwnerRange : Prop :=
  ∀ seed gd,PathInv OwnerOK (PairedVerify.signRounds seed gd ROUNDS [])
structure Limits (gd : PairedVerify.Item) (f : FtsOut) (os : Nat -> LayerOut) : Prop where
  guard : InStep1 f.guard
  edges : f.edges.length=46 /\ ∀ x ∈ f.edges,InChain x
  path : f.path.length=gd.pos.uLog /\ ∀ x ∈ f.path,InMerkle x
  nonce : f.nonce < mNonce 4
  lengths : ∀ l < 4,(os l).path.length=pathLen l (gd.pos.leafAt l)
  values : ∀ l < 4,∀ x ∈ (os l).path,InMerkle x
  chains : ∀ l < 4,Range.Opened l (os l)
  ctr : ∀ l < 4,(os l).ctr=0
  nonces : ∀ l < 4,(os l).nonce < mNonce l
def OpeningBounds : Prop :=
  ∀ {gd : PairedVerify.Item} {o : Mid.Sign.OwnerOut} {q : VT × VT} {top : Scheme.Top}
    {w2 w1 w0 : Selected} {a2 a1 a0 : Active} (ds : List Nat),
    OwnerOK o -> o.2.2.length=43 -> Guard.FitsPair (gd.pos.uLog+2) (ftsShape gd.pos.uLog) q ->
    CacheRange top.cache -> FitPair (htShape 3) top.pair ->
    FitPair (htShape 2) w2.pair -> FitPair (htShape 1) w1.pair -> FitPair (htShape 0) w0.pair ->
    Range.Valid a2 -> Range.Valid a1 -> Range.Valid a0 ->
    Limits gd (openFts (PairedVerify.old gd) q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds)
def FieldsSpec : Prop :=
  ∀ {gd f os r} {s : MachineState},Limits gd f os -> r.toNat < SALT_P ->
    FtsInMem s (PairedVerify.old gd) f -> (∀ l < 4,LayerInMem s gd.pos l (os l)) ->
    s.getMem ADDR_R97=r.extractLsb' 0 64 ->
    s.getMem (ADDR_R97+8)=(r.extractLsb' 64 SALT_HI).setWidth 64 ->
    W2At s ADDR_CARRY (authTopStrip ((os 3).path.getLastD 0)).1 ->
    Encodable (mkSig r gd.pos f os) /\ (∀ x ∈ sentNodes f os,InMerkle x) /\
    PackMem s (mkSig r gd.pos f os) (sentNodes f os)
def HeaderSpec (im : Image) : Prop :=
  FieldsSpec -> LeafSpec im 0x4c58 ->
  ∀ {s : MachineState} {gd f os x fuel i j},s.pc=0x3f68 -> Survive.RodataAt s -> RouteTabAt s ->
    Resume.Spill s x fuel i j gd.pos -> Mid.DigMem s gd -> Limits gd f os ->
    FtsInMem s (PairedVerify.old gd) f -> (∀ l < 4,LayerInMem s gd.pos l (os l)) ->
    ∃ t k c,k ≤ 1000000 /\ c ≤ 1000000 /\ Steps im s k c t /\
      Loop.Done im t (some (encodeSig (mkSig (saltAt (saltSeed x) i) gd.pos f os)))
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
variable {p : Parts} {s t : MachineState} {gd : PairedVerify.Item} {o : Mid.Sign.OwnerOut} {cr : Nat}
theorem reader (fit : p.Fits) : Reader p.image:=by
  have h:=(p.link fit).lower.search.retry
  refine ⟨h.offers,Sr.UO.Retry.jumps_of_linked h,?_,?_,?_⟩
  · intro s pc ret
    have run:=Sr.UO.Retry.win_exit h pc
    rw [ret] at run
    exact run
  · intro s pc ret
    have run:=Sr.UO.Retry.miss_exit h pc
    rw [ret] at run
    exact run
  · intro s pc ret
    exact Sr.UO.Retry.return3 h.again 0xdb8 rfl pc (by rw [ret];rfl)
theorem sort_site (fit : p.Fits) : CodeAt p.image 0x348c CODE_sort :=
  (p.link fit).lower.search.sort
theorem paired_fts (pos u tr lf cr : Nat) (tops : List (Node × Node)) (ds : List Nat) :
    PathInv (fun o => ∀ p a,o=some (p,a) -> Guard.FitsPair (u+2) (ftsShape u) p)
      (fullUP (upCtx (ftsCtx pos tops ds) (u+3) 0 tr lf) (PairedVerify.choose0 cr)
        (ftsShape u) (u+3)) :=
  Guard.full_fit (Guard.up (Guard.finishes pos tops ds) _ _ _ _) _ _
def postSearch (gd : PairedVerify.Item) (cr : Nat) (s t : MachineState) (y : Answer) (c : ExecCost) :=
  c.cycles ≤ 320000000 /\ MemEqOutside (searchWrites ++ twinWrites) s t /\
  match y with
  | none => t.pc=0x2f9c
  | some (q,a) => t.pc=0x2ef4 /\ PairFAt t 0x60000 gd.pos.uLog q /\
      WDigs t ((HT0.checked cr a).getD []) (htL 0) /\ ZeroWord ((HT0.checked cr a).getD [])
theorem twin_digits {ds : List Nat} (f : MemEqOutside twinWrites s t)
    (h : WDigs s ds (htL 0)) : WDigs t ds (htL 0):=by
  intro i hi
  change i < 21 at hi
  refine (f _ ?_).trans (h i hi)
  unfold ADDR_WOTS_DIGS
  rw [bv_ofNat_add]
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp [twinWrites]
  omega
theorem msUF (fit : p.Fits) (node : CodeAt p.image 0x389c ShrincsGolfCandidate.S2795.Machine.Img.CODE_hout_node_c1)
    (walk : Walk.At p.image) (route : Route.At p.image)
    (search : SearchSpec p.image) (twins : TwinsSpec p.image)
    (ready : WalkReady gd o s) (hcr : cr < htCarryT 0) (fix : OfferFix (parentF gd cr) s)
    (top : ub s 112=w (mTop 4)) (skip : ub s 120=w SKIP_K) :
    SimRun p.image s (query gd o cr) 365000000 (postSearch gd cr s):=by
  have trial:=search (reader fit) walk route (guard_blocks fit node) ready hcr fix top skip
  refine SimRun.then_steps_var (M:=65000000) (trial.inv (Out.all _)) ?_
  rintro t y cost ⟨⟨bill,frame,h⟩,out⟩ _
  rcases h with ⟨pc,rfl⟩ | ⟨a,b,x,y,ans,cand,rfl,digits⟩
  · exact ⟨0,0,t,by decide,Steps.refl _,by simp [ExecCost.add];omega,
      fun z hz => frame z (fun r hr => hz r (List.mem_append_left _ hr)),pc⟩
  obtain ⟨u,n,c,bn,bc,st,frame',h⟩:=twins (sort_site fit) ready.env.lo ready.env.hi cand
  obtain ⟨_,_,_,_,eq,_⟩:=cand.rows
  have sortBudget (v : Nat) (hv : 4 ≤ v) (hw : v ≤ 6) :
      SFit.sortBelow false (ftsShape v) ≤ 45000000:=by
    rcases (show v=4 \/ v=5 \/ v=6 by omega) with rfl|rfl|rfl <;> decide +kernel
  have limit:=sortBudget gd.pos.uLog ready.env.lo ready.env.hi
  refine ⟨n,c,u,by omega,st,by simp only [ExecCost.add];omega,?_,?_⟩
  · intro z hz
    exact (frame' z (fun r hr => hz r (List.mem_append_right _ hr))).trans
      (frame z (fun r hr => hz r (List.mem_append_left _ hr)))
  · unfold chosen at *
    split at h
    · rename_i hbad
      rw [if_pos hbad]
      exact h
    · rename_i hok
      rw [if_neg hok] at out ⊢
      have pair:=out _ (paired_fts gd.pos.nat gd.pos.uLog (htTree 0 gd.pos.nat)
        (gd.pos.leafAt 0) cr o.1 (PairedVerify.digits PairedVerify.books gd 0)) _ _ rfl
      have acc:=out _ (Store.full_acc _ _ _ _) _ _ rfl
      refine ⟨h.1,⟨?_,h.2.1,h.2.2.1,h.2.2.2⟩,twin_digits frame' digits,
        zero_ok acc⟩
      rw [eq]
      rw [eq] at pair
      exact pair
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
variable {p : Parts} {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
  {fuel i j : Nat} {gd : PairedVerify.Item} {c : PrefixCache} {w2 w1 w0 : Selected} {a2 a1 a0 : Active}
  {s t : MachineState} {o : Mid.Sign.OwnerOut}
def againWrites : List (Nat × Nat):=[(0x1000,0x1060),(0x4900,0x49b8)]
theorem move_tree (frame : MemEqOutside againWrites s t) {k : Nat} {tr : Tr} {v : VT}
    (fit : FFit k tr v) (i : Nat) (size : (i+1)*2^k ≤ 1024)
    (tree : VTAt s 0x60000 v i) (mid : MidAt s v k i) :
    VTAt t 0x60000 v i /\ MidAt t v k i:=by
  have sm : i < 1024:=by
    have:=Nat.le_mul_of_pos_right (i+1) (show 0 < 2^k from pow_pos (by decide) _)
    omega
  have node {z} (h : NodeAt s (0x60000+w (32*i)) z) :
      NodeAt t (0x60000+w (32*i)) z:=by
    change NodeAt _ (BitVec.ofNat 64 0x60000+BitVec.ofNat 64 (32*i)) _ at h ⊢
    rw [bv_ofNat_add] at h ⊢
    exact FtsSignP.node_frame frame (by omega) (by simp [againWrites];omega) h
  have cp {z} : NodeAt s (w (0x70000+32*i)) z -> NodeAt t (w (0x70000+32*i)) z :=
    FtsSignP.node_frame frame (by omega) (by simp [againWrites];omega)
  cases v with
  | low a b m =>
    rw [VTAt] at tree ⊢
    exact ⟨⟨node tree.1,(frame _ (by
      change ∀ r ∈ againWrites,(BitVec.ofNat 64 0x60000+BitVec.ofNat 64 (32*i+24)).toNat < r.1 \/
        r.2 ≤ (BitVec.ofNat 64 0x60000+BitVec.ofNat 64 (32*i+24)).toNat
      rw [bv_ofNat_add,bv_ofNat_toNat_of_lt (by omega)]
      simp [againWrites];omega)).trans tree.2⟩,cp mid⟩
  | up a l r m =>
    cases k with
    | zero => cases tr <;> simp [FFit] at fit
    | succ k =>
      cases tr with
      | tip => simp [FFit] at fit
      | join _ _ tl tr =>
        rw [FFit] at fit
        rw [VTAt] at tree ⊢
        rw [MidAt] at mid ⊢
        rw [pow_succ,← Nat.mul_assoc] at size
        have left:=move_tree frame fit.2.1 (2*i) (by rw [Nat.mul_right_comm] at size;exact (Nat.mul_le_mul_right _ (by omega : 2*i+1 ≤ (i+1)*2)).trans size) tree.2.1 mid.2.1
        have right:=move_tree frame fit.2.2 (2*i+1) (by rw [Nat.mul_right_comm] at size;exact (Nat.mul_le_mul_right _ (by omega : 2*i+1+1 ≤ (i+1)*2)).trans size) tree.2.2 mid.2.2
        exact ⟨⟨node tree.1,left.1,right.1⟩,fun h => cp (mid.1 h),left.2,right.2⟩
termination_by v
theorem move_pair {q : VT × VT} (frame : MemEqOutside againWrites s t)
    (pair : PairFAt s 0x60000 gd.pos.uLog q) : PairFAt t 0x60000 gd.pos.uLog q:=by
  have lg:=FtsSignP.uLog_mem gd.pos
  have lim : 2^(gd.pos.uLog+2) ≤ 256 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show gd.pos.uLog+2 ≤ 8 by omega)
  suffices h : VTAt t 0x60000 q.1 2 /\ VTAt t 0x60000 q.2 3 /\ MidAt t q.1 (gd.pos.uLog+2) 2 /\ MidAt t q.2 (gd.pos.uLog+2) 3 from ⟨pair.fit,h.1,h.2.1,h.2.2⟩
  have fit:=pair.fit
  cases eq : ftsShape gd.pos.uLog with
  | tip => rw [eq] at fit;exact False.elim fit
  | join m n l r =>
    rw [eq] at fit
    have a:=move_tree frame fit.1 2 (by omega) pair.left pair.mids.1
    have b:=move_tree frame fit.2 3 (by omega) pair.right pair.mids.2
    exact ⟨a.1,b.1,a.2,b.2⟩
theorem layers_keep {os : Nat -> LayerOut} (frame : MemEqOutside chainWrites s t)
    (path : ∀ l < 4,PathMem s gd.pos l (os l))
    (chain : ∀ l < 4,∀ b < htL l,NodeAt t (w (slotA (1+htChainOff l+b)))
        ((os l).chains.getD b 0)) :
    ∀ l < 4,LayerInMem t gd.pos l (os l):=by
  intro l hl
  obtain ⟨ctr,nonce,rem,auth⟩:=path l hl
  refine ⟨(frame _ ?_).trans ctr,(frame _ ?_).trans nonce,
    ⟨(frame _ ?_).trans rem.1,(frame _ ?_).trans rem.2⟩,chain l hl,?_⟩
  all_goals try interval_cases l <;> decide
  intro k hk
  have lg:=FtsSignP.uLog_mem gd.pos
  have bound : laySlot gd.pos l+k < 64:=by
    interval_cases l <;> simp [laySlot,layLen,pathLen,htHeight] at hk ⊢ <;> omega
  apply FtsSignP.node_frame frame _ _ (auth k hk)
  · unfold mnodeA;omega
  · simp [chainWrites,slotA,mnodeA];omega
theorem fts_keep {f : FtsOut} (frame : MemEqOutside (pathWrites gd.pos ++ chainWrites) s t)
    (mem : FtsInMem s (PairedVerify.old gd) f) : FtsInMem t (PairedVerify.old gd) f:=by
  have lg:=FtsSignP.uLog_mem gd.pos
  have move {n z} (lo : 0x2000 ≤ n) (hi : n+16 < slotA 47 \/
      mnodeA 0 ≤ n /\ n+16 < mnodeA gd.pos.uLog) :
      NodeAt s (w n) z -> NodeAt t (w n) z:=by
    unfold mnodeA slotA at *
    exact FtsSignP.node_frame frame (by omega) (by simp [pathWrites,chainWrites,mnodeA,slotA];omega)
  refine ⟨move (by decide) (by left;decide) mem.guard,?_,?_,(frame _ ?_).trans mem.nonce⟩
  · intro k hk
    exact move (by unfold slotA;omega) (by left;unfold slotA;omega) (mem.edges k hk)
  · intro k hk
    change k < gd.pos.uLog at hk
    exact move (by unfold mnodeA;omega) (by right;unfold mnodeA;omega) (mem.path k hk)
  · simp [pathWrites,chainWrites,mnodeA,slotA,ADDR_SMALL_DIGS]
    omega
theorem across {r r' : List (Nat × Nat)} {u : MachineState}
    (a : MemEqOutside r s t) (b : MemEqOutside r' t u) : MemEqOutside (r ++ r') s u :=
  fun z hz => (b z (fun _ hr => hz _ (List.mem_append_right _ hr))).trans
    (a z (fun _ hr => hz _ (List.mem_append_left _ hr)))
def retryCode : List (BitVec 32):=[0x00fa0137,0x6880106f]
shrincs_block retryBlock:=symRun {} retryCode 0x2f9c#64 2
theorem retry_run (fit : p.Fits) (hc : CodeAt p.image 0x2f9c retryCode)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s) (pc : s.pc=0x2f9c) :
    ∃ t,Steps p.image s 2 2 t /\ t.pc=Resume.exitPC 0x42a0 0 /\ t.getReg .x2=0xfa0000 /\
      Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t :=
  ⟨_,symRun_sound retryBlock hc s pc trivial,rfl,rfl,
    input.keep fit (fun _ _ => rfl) (Winner.digest_keep input.digest (fun _ _ _ => rfl))⟩
theorem opening (limits : OpeningBounds)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s)
    (range : CacheRange top.cache) (ok : OwnerOK o) (len : o.2.2.length=43)
    {q : VT × VT} (pair : PairFAt t 0x60000 gd.pos.uLog q) (ds : List Nat) :
    Limits gd (openFts (PairedVerify.old gd) q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds):=by
  obtain ⟨_,_,_,h2⟩:=input.two.record
  obtain ⟨_,_,_,h1⟩:=input.one.record
  obtain ⟨_,_,_,h0⟩:=input.zero.record
  refine limits ds ok len ?_ range input.saved.heap.fit h2.pair.fit h1.pair.fit h0.pair.fit
    input.two.valid input.one.valid input.zero.valid
  have fit:=pair.fit
  unfold Guard.FitsPair
  cases eq : ftsShape gd.pos.uLog <;> rw [eq] at fit <;> exact fit
structure Closing (im : Image) : Prop where
  read : ReadSpec im
  fts : FOpenSpec im
  paths : PathsSpec im
  chains : ChainsSpec im
  header : HeaderSpec im
  carry : CodeAt im 0x4c28 carryCode
  pack : LeafSpec im 0x4c58
  bounds : OpeningBounds
  fields : FieldsSpec
theorem digits_keep {rs : List (Nat × Nat)} {ds : List Nat} (frame : MemEqOutside rs s t)
    (free : ∀ a,0x1260 ≤ a -> a < 0x1310 -> ∀ r ∈ rs,a < r.1 \/ r.2 ≤ a)
    (dig : WDigs s ds (htL 0)) : WDigs t ds (htL 0):=by
  intro l hl
  change l < 21 at hl
  refine (frame _ ?_).trans (dig l hl)
  unfold ADDR_WOTS_DIGS
  rw [bv_ofNat_add,bv_ofNat_toNat_of_lt (by omega)]
  exact free _ (by omega) (by omega)
theorem close_run (fit : p.Fits) (hc : Closing p.image) {q : VT × VT} {ds : List Nat}
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s)
    (pc : s.pc=0x1c20) (pair : PairFAt s 0x60000 gd.pos.uLog q)
    (guard : NodeAt s (w (slotA 0)) o.2.1)
    (edges : ∀ i < 43,NodeAt s (w (slotA (4+i))) (o.2.2.getD i 0))
    (lim : Limits gd (openFts (PairedVerify.old gd) q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds))
    (wd : WDigs s ds (htL 0)) (ok : ZeroWord ds) :
    ∃ t k b,k ≤ 3100000 /\ b ≤ 3100000 /\ Steps p.image s k b t /\
      Loop.Done p.image t (some (encodeSig (mkSig (saltAt (saltSeed x) i) gd.pos
        (openFts (PairedVerify.old gd) q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds)))):=by
  obtain ⟨v,n₀,b₀,hn₀,hb₀,s₀,pc₀,f₀,mem⟩ :=
    hc.fts pc input.digest pair guard edges
  have iv:=input.keep fit (t:=v) (by
    intro z hz;apply f₀;simp [fWrites,slotA,mnodeA];omega)
    (Mid.Sign.dig_frame f₀ (by intro a ha hb hd;simp [fWrites,slotA,mnodeA];omega) input.digest)
  obtain ⟨u,n₁,b₁,hn₁,hb₁,s₁,pc₁,f₁,path⟩:=hc.paths hc.carry ds iv pc₀
  have lg:=FtsSignP.uLog_mem gd.pos
  have iu:=iv.keep fit (t:=u) (by
    intro z hz;apply f₁;simp [pathWrites,mnodeA];omega)
    (Mid.Sign.dig_frame f₁ (by intro a ha hb hd;simp [pathWrites,mnodeA];omega) iv.digest)
  have dig:=digits_keep (across f₀ f₁)
    (by intro a ha hb;simp [fWrites,pathWrites,mnodeA,slotA];omega) wd
  obtain ⟨z,n₂,b₂,hn₂,hb₂,s₂,pc₂,f₂,chain⟩:=hc.chains iu pc₁ dig ok
  have iz:=iu.keep fit (t:=z) (by
    intro r hr;apply f₂;simp [chainWrites,slotA];omega)
    (Mid.Sign.dig_frame f₂ (by intro a ha hb hd;simp [chainWrites,slotA];omega) iu.digest)
  obtain ⟨t,n₃,b₃,hn₃,hb₃,s₃,done⟩:=hc.header hc.fields hc.pack pc₂
    (p.data_at fit iz.saved.inp.1).2.1 iz.saved.inp.2.2.2 iz.saved.spill iz.digest lim
    (fts_keep (across f₁ f₂) mem) (layers_keep f₂ path chain)
  exact ⟨t,_,_,by omega,by omega,((s₀.trans s₁).trans s₂).trans s₃,done⟩
def carry0 (gd : PairedVerify.Item) (w0 : Selected) :=
  (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2
theorem after_run (fit : p.Fits) (node : CodeAt p.image 0x389c ShrincsGolfCandidate.S2795.Machine.Img.CODE_hout_node_c1)
    (walk : Walk.At p.image) (route : Route.At p.image)
    (search : SearchSpec p.image) (twins : TwinsSpec p.image)
    (retry : CodeAt p.image 0x2f9c retryCode) (hc : Closing p.image)
    (range : CacheRange top.cache) (ok : OwnerOK o)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s) (ready : WalkReady gd o s)
    (fix : OfferFix (parentF gd (carry0 gd w0)) s)
    (count : ub s 112=w (mTop 4)) (skip : ub s 120=w SKIP_K) :
    SimRun p.image s (after sk top x i gd c w2 w1 w0 a2 a1 a0 o) 368101000
      (post p gd sk msg top x fuel i j 323101000):=by
  have bound : carry0 gd w0 < htCarryT 0:=Nat.mod_lt _ (by decide)
  have run:=msUF fit node walk route search twins ready bound fix count skip
  rw [after]
  refine Mid.Sign.passBind run (m₂:=3101000) ?_ le_rfl
  rintro t y cost ⟨bill,frame,h⟩
  have it:=input.keep fit (t:=t) (by
    intro z hz;apply frame;simp [searchWrites,twinWrites];omega)
    (Mid.Sign.dig_frame frame (by intro a ha hb hd;simp [searchWrites,twinWrites];omega) input.digest)
  cases y with
  | none =>
    obtain ⟨v,st,pc,_,iv⟩:=retry_run fit retry it h
    simp only [Option.map_none,askFts,pure_bind]
    refine (SimRun.of_steps_val _ st).conseq (by decide) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simp only [ExecCost.add];omega,0,by decide,c,rfl,pc,iv.saved,iv.pending⟩
  | some val =>
    obtain ⟨q,a⟩:=val
    let ds:=(HT0.checked (carry0 gd w0) a).getD []
    change t.pc=0x2ef4 /\ PairFAt t 0x60000 gd.pos.uLog q /\ WDigs t ds (htL 0) /\ ZeroWord ds at h
    obtain ⟨pc,pair,wd,valid⟩:=h
    have lim:=opening hc.bounds input range ok ready.size pair ds
    have read:=hc.read (g:=o.2.1) (es:=o.2.2) (ds:=ds) pc it.digest pair
    refine Mid.Sign.passBind read (m₂:=3100000) ?_ (by decide)
    rintro u z b ⟨price,site,rfl,mem⟩
    change MemEqOutside againWrites t u at mem
    have iu:=it.keep fit (t:=u) (by intro z hz;apply mem;simp [againWrites];omega)
      (Mid.Sign.dig_frame mem (by intro a ha hb hd;simp [againWrites];omega) it.digest)
    have node {n a} (lo : 0x2000 ≤ n) (hi : n+16 < 0x3000) :
        NodeAt s (w n) a -> NodeAt u (w n) a :=
      FtsSignP.node_frame (across frame mem) (by omega)
        (by simp [searchWrites,twinWrites,againWrites];omega)
    obtain ⟨v,k,r,steps,cycles,st,done⟩:=close_run fit hc iu site (move_pair mem pair)
      (node (by decide) (by decide) ready.guard)
      (fun l hl => node (by unfold slotA;omega) (by unfold slotA;omega) (ready.edges l hl))
      lim (digits_keep mem (by intro n hn hm;simp [againWrites];omega) wd) valid
    simp only [signTopM,Sparse.openM,pure_bind]
    refine (SimRun.of_steps_val _ st).conseq steps ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simp only [ExecCost.add];omega,done⟩
def args : List (BitVec 32):=Loop.Row.ftsArgs
def init : List (BitVec 32):=Loop.Row.ftsInit
def setup:=Loop.Row.ftsSetup
def back : List (BitVec 32):=[0x7e90006f]
shrincs_block argsBlock:=symRun {} args 0x3774#64 12
shrincs_block initBlock:=symRun {} (init.take 1) 0x37a4#64 1
shrincs_block gridBlock:=symRun {} (init.drop 1) 0x37a8#64 1
shrincs_block backBlock:=symRun {} back 0x2860#64 1
structure Packet (s : MachineState) (gd : PairedVerify.Item) (win : Selected) : Prop where
  fix : OfferFix (parentF gd (carry0 gd win)) s
  count : ub s 112=w (mTop 4)
  skip : ub s 120=w SKIP_K
theorem setup_run (fit : p.Fits) (hc : CodeAt p.image 0x3774 setup)
    (pc : s.pc=0x3774) (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s) :
    ∃ t,Steps p.image s 28 28 t /\ t.pc=0x2790 /\ t.getReg .x2=s.getReg .x2 /\
      MemEqOutside [(UB,UB+128)] s t /\ Packet t gd w0:=by
  obtain ⟨front,tail⟩:=Fold91.split_code hc
  have ro:=(p.data_at fit input.saved.inp.1).2.1
  have pos : s.getMem 0x10e0=w gd.pos.nat:=input.digest.pos
  have leaf : s.getMem 0x10e8=w (gd.pos.leafAt 0):=input.digest.leaf 0 (by decide)
  have bound : gd.pos.leafAt 0 < 512:=gd.pos.lf0.isLt
  have hdr : (s.getMem 0x10e8 <<< 12)+w 4=w (4+gd.pos.leafAt 0*2^12):=by
    rw [leaf,w,w,w,bv_shl_ofNat_eq _ _ (by decide) (by omega),bv_ofNat_add,Nat.add_comm]
  have tree : s.getMem 0x10e0 >>> 9=w (htTree 0 gd.pos.nat):=by
    rw [pos,w,bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)];rfl
  have first:=symRun_sound argsBlock front s pc (by simp only [Result.obligs,argsBlock.res,Oblig.all])
  let v:=argsBlock.res.toState s
  have start:=symRun_sound initBlock (CodeAt.sub tail 0 1 (by decide)) v rfl trivial
  let a:=initBlock.res.toState v
  obtain ⟨u,run,pu,gu,mu,hd,tr,z6,z7,cr,metaWord,ct,skips⟩ :=
    Sr.UO.Retry.Lower.shared_run (p.sharedInit_at fit) (s:=a) rfl
  have site : u.pc=0x37a8:=by
    have pv : v.pc=0x37a4:=rfl
    rw [pu];simp only [a,Result.toState,SymState.toState_getReg,initBlock.res,RegFile.get,E.eval,BinOp.eval,pv] <;> decide
  have hop:=symRun_sound gridBlock (CodeAt.sub tail 1 1 (by decide)) u site trivial
  let t:=gridBlock.res.toState u
  have m : MemEqOutside [(UB,UB+128)] s t:=fun z h => mu z h
  obtain ⟨_,tab,_,clip⟩:=p.table_at fit input.saved.inp.1
  have keep (a : Word) (ha : WDp.Dual.metaBase ≤ a.toNat) :
      t.getMem a=s.getMem a:=m a (by simp [UB,WDp.Dual.metaBase] at ha ⊢;omega)
  refine ⟨t,((first.trans start).trans run).trans hop,rfl,gu .x2 (by decide),m,
    ⟨hd.trans hdr,tr.trans tree,z6,z7,cr.trans input.carry,metaWord,rfl,?_,?_,
      (keep _ (by decide)).trans clip.1,(keep _ (by decide)).trans clip.2⟩,ct,skips⟩
  · apply Link.ro_frame ro m
    simp [UB,RO_FOLD_ODD]
  · intro j hj
    have cap:=hj
    rw [WDp.Dual.lengths.2.1] at cap
    rw [keep _ (by rw [bv_ofNat_toNat_of_lt (by unfold WDp.Dual.metaBase;omega)];omega)]
    exact tab j hj
theorem Packet.keep (pack : Packet s gd w0) (mem : ∀ k,k ≤ 120 -> ub t k=ub s k)
    (ro : Survive.RodataAt t) (tab : DataAt WDp.Dual.tables WDp.Dual.metaBase t)
    (clip : Mid.Clip.Loaded t) : Packet t gd w0 :=
  ⟨⟨(mem 0 (by decide)).trans pack.fix.hd,(mem 8 (by decide)).trans pack.fix.tree,
    (mem 48 (by decide)).trans pack.fix.z6,(mem 56 (by decide)).trans pack.fix.z7,
    (mem 96 (by decide)).trans pack.fix.cr,(mem 104 (by decide)).trans pack.fix.m,
    pack.fix.addr,ro,tab,clip⟩,(mem 112 (by decide)).trans pack.count,(mem 120 le_rfl).trans pack.skip⟩
theorem enter_run (fit : p.Fits) (prep : CodeAt p.image 0x3774 setup)
    (grid : CodeAt p.image 0x2790 Sr.UO.Guard.Grid.code) (turnP : CodeAt p.image 0x2864 Sr.UO.Guard.Grid.turnPatch) (jump : CodeAt p.image 0x2860 back)
    (walk : Walk.At p.image)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : Mid.Sign.Ready s t gd o) :
    ∃ z n,n ≤ 161041 /\ Steps p.image t n n z /\
      Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 z /\ WalkReady gd o z /\ Packet z gd w0:=by
  have lg:=FtsSignP.uLog_mem gd.pos
  have hu : 4 ≤ gd.pos.uLog:=by omega
  have hv : gd.pos.uLog ≤ 6:=by omega
  obtain ⟨_,_,dg,_⟩:=search_inputs fit input out
  obtain ⟨a,init,site,sp,mem,packet⟩:=setup_run fit prep out.pos input
  have ia:=input.keep fit (t:=a) (by intro q hq;apply mem;simp [UB];omega)
    (Mid.Sign.dig_frame mem (by intro n h1 h2 h3;simp [UB];omega) input.digest)
  obtain ⟨u,run,pc,b⟩:=Sr.UO.Guard.Grid.run turnP rfl grid site hu hv ia.digest.uLog
    (f_loaded fit ia.saved.inp.1 lg)
  have last:=symRun_sound backBlock jump u pc trivial
  let v:=backBlock.res.toState u
  have frame : MemEqOutside ([(UB,UB+128)] ++ writes) t v:=across mem b.frame
  have built : Built v v gd.pos.uLog:=by
    refine ⟨?_,b.clear,rfl,fun _ _ => rfl⟩
    intro d hd z hz
    have lim:=(Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans (width hu hv).1
    rw [pow_succ] at lim
    exact (b.rows d hd z hz).keep (fun _ _ _ => rfl) (by omega)
  have node {n : Nat} {y : Node}
      (bound : n+16 < 0x4900 \/ 0x50000 ≤ n /\ n+16 < 0x9e0000) :
      NodeAt t (w n) y -> NodeAt v (w n) y :=
    FtsSignP.node_frame frame (by omega) (by simp [writes,UB];omega)
  have iv:=input.keep fit (t:=v) (by intro q hq;apply frame;simp [writes,UB];omega)
    (Mid.Sign.dig_frame frame (by intro n h1 h2 h3;simp [writes,UB];omega) input.digest)
  have ready : SearchReady gd o v:=by
    refine ⟨rfl,b.sp.trans (sp.trans out.stack),built.descriptors hu hv,built.tree hu hv,?_,?_,
      out.length,node (by decide) out.guard,out.size,fun k hk =>
        node (by unfold slotA;omega) (out.edges k hk),built.rows,built.clear⟩
    · intro d hd
      refine ⟨(dg d hd).1,(frame _ ?_).trans (dg d hd).2⟩
      interval_cases d <;> simp [writes,w,UB]
    · intro k hk
      have le:=(Guard.guard_room hu (by omega)).2.2.2.2.2.2.1
      change 0xc0000+64*(8*gd.pos.U) ≤ 0xc8000 at le
      have:=out.length
      exact ⟨node (by omega) (out.tops k hk).1,node (by omega) (out.tops k hk).2⟩
  obtain ⟨z,go,frame',iz,hz⟩:=walk_entry_frame fit walk iv ready
  have price:=charge_le hu hv
  obtain ⟨_,tab,_,clip⟩:=p.table_at fit iz.saved.inp.1
  refine ⟨z,28+Sr.UO.Guard.Grid.charge gd.pos.uLog+1+10,by omega,((init.trans run).trans last).trans go,
    iz,hz,packet.keep ?_ (p.data_at fit iz.saved.inp.1).2.1 tab clip⟩
  intro k hk
  have fresh : MemEqOutside writes a v:=b.frame
  apply across fresh frame'
  rw [bv_ofNat_toNat_of_lt (by unfold UB;omega)]
  simp [writes,UB];omega
structure Sites (im : Image) : Prop where
  prep : CodeAt im 0x3774 setup
  grid : CodeAt im 0x2790 Sr.UO.Guard.Grid.code
  turnP : CodeAt im 0x2864 Sr.UO.Guard.Grid.turnPatch
  jump : CodeAt im 0x2860 back
  walk : Walk.At im
  route : Route.At im
  search : SearchSpec im
  twins : TwinsSpec im
  retry : CodeAt im 0x2f9c retryCode
  close : Closing im
  owner : OwnerRange
  node : CodeAt im 0x389c ShrincsGolfCandidate.S2795.Machine.Img.CODE_hout_node_c1
open ShrincsGolfCandidate.S2795 (skSeedOf)
open ShrincsGolfCandidate.S2795.Machine.RodInit (seed_lo seed_hi)
theorem run_sites (fit : p.Fits) (sites : Sites p.image)
    (range : CacheRange top.cache) (ok : OwnerOK o)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : Mid.Sign.Ready s t gd o) :
    SimRun p.image t (after sk top x i gd c w2 w1 w0 a2 a1 a0 o) 368262041
      (post p gd sk msg top x fuel i j 323262041):=by
  obtain ⟨z,n,hn,st,iz,ready,packet⟩ :=
    enter_run fit sites.prep sites.grid sites.turnP sites.jump sites.walk input out
  have done:=after_run fit sites.node sites.walk sites.route sites.search sites.twins sites.retry sites.close
    range ok iz ready packet.fix packet.count packet.skip
  have enough : n+368101000 ≤ 368262041:=(Nat.add_le_add_right hn 368101000).trans (by decide)
  refine (SimRun.steps_then st done).conseq enough ?_
  rintro u y b ⟨bill,⟨le,result⟩,_,rfl⟩ _
  exact ⟨(Nat.add_le_add hn le).trans (by decide),result⟩
attribute [local irreducible] ShrincsGolfCandidate.S2795.Scheme.seqM PairedVerify.signRounds ftsMergeRowM last
theorem suffix_run (fit : p.Fits) (hc : Mid.Sign.At p.image)
    (hO : Mid.Sign.OwnerRun p.image) (hP : Mid.Sign.RowRun p.image)
    (sites : Sites p.image) : Suffix p:=by
  intro sk msg top x fuel i j gd c w2 w1 w0 a2 a1 a0 s range total cap input
  have inp:=input.saved.inp
  have sd : SkSeedInMem s (skSeedOf sk) :=
    ⟨(inp.2.1 2 (by decide)).trans (seed_lo sk),(inp.2.1 3 (by decide)).trans (seed_hi sk)⟩
  have call:=Mid.Sign.rounds_run hc hO hP input.pc ⟨(p.data_at fit inp.1).2.1,(p.table_at fit inp.1).1⟩ input.digest sd
  rw [last_eq]
  refine Mid.Sign.passBind (call.inv (sites.owner (skSeedOf sk) gd)) (m₂:=368262041) ?_ (by decide)
  rintro t o k ⟨⟨out,_,cy⟩,ok⟩
  refine (run_sites fit sites range ok (retain fit input out) out).conseq le_rfl ?_
  rintro u y b ⟨hy,h⟩ _
  exact ⟨(Nat.add_le_add cy hy).trans (by decide),h⟩
def twinsEnd : List (BitVec 32):=[0x006a3c23#32,0x08080863#32,0xbf1ff06f#32]
def twinsTr : List (BitVec 32):=[0x2cc0106f#32]
def twinsHoleA : List (BitVec 32):=[0xfff30313#32,0xb5dfd06f#32]
def twinsHoleB : List (BitVec 32):=[0x00131e13#32,0x006e0e33#32,0x003e1e13#32,0x015e0e33#32,0x010e6783#32,
  0x0107d813#32,0xd94ff06f#32]
def twinsHoleC : List (BitVec 32):=[0x03079793#32,0x0307d793#32,0x000a0513#32,0x7a00006f#32]
structure Blocks where
  search : List (BitVec 32)
  twins : List (BitVec 32)
  reread : List (BitVec 32)
  fOpen : List (BitVec 32)
  paths : List (BitVec 32)
  chains : List (BitVec 32)
  header : List (BitVec 32)
  hs : search.length ≤ 17
  ht : twins.length ≤ 20
  shared : Starts.Parts.MovedFits (twinsEnd ++ (Walk.stayCode ++
    (Survive.Signer.pad 20 twins ++ (twinsTr ++ CODE_hout_node_c1))))
  hr : reread.length ≤ 25
  hf : fOpen.length ≤ 28
  hp : paths.length ≤ 16
  hc : chains.length ≤ 80
  hh : header.length ≤ 62
  hcash : Survive.Link.cashWords =
    Walk.moveCode ++ ((Route.code.take 118 ++ Survive.Signer.pad 25 reread) ++
      (Survive.Signer.pad 17 search ++ Survive.Signer.pad 2 retryCode))
namespace Blocks
open Survive.Signer (pad pad_length)
variable (b : Blocks)
def moved:=twinsEnd ++ (Walk.stayCode ++ (pad 20 b.twins ++ (twinsTr ++ CODE_hout_node_c1)))
theorem moved_length : b.moved.length=50:=by
  simp only [moved,List.length_append,Walk.stay_length,pad_length b.ht,
    show twinsEnd.length=3 from rfl,show twinsTr.length=1 from rfl,
    show CODE_hout_node_c1.length=12 from rfl]
theorem moved_fits : Starts.Parts.MovedFits b.moved:=b.shared
def body:=b.twins
def route:=Route.code.take 118 ++ pad 25 b.reread
def gap (_ : Blocks):=Signer.fGap Mid.Sign.prepareCode
def tail (_ : Blocks) : List (BitVec 32):=BootPack.rbExtCode
def parts:=Signer.parts b.gap b.tail (((pad 28 b.fOpen ++ Mid.Sign.ctrlRankHead) ++ BootPack.rbHoleB) ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead) b.moved
theorem batch_at_all (fit : b.parts.Fits) :
    CodeAt b.parts.image 0x1c20 (Signer.batchInstalled b.fOpen) /\ CodeAt b.parts.image 0x1c90 Mid.Sign.ctrlRankHead /\ CodeAt b.parts.image 0x1cb8 BootPack.rbHoleB /\ CodeAt b.parts.image 0x1cd8 ShrincsGolfCandidate.S2769.Machine.hlpPathHead:=by
  have foAll:=Signer.parts_batch_at (gap:=b.gap) (tail:=b.tail)
    (fOpen:=((pad 28 b.fOpen ++ Mid.Sign.ctrlRankHead) ++ BootPack.rbHoleB) ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead) (moved:=b.moved) fit
    (by rw [List.length_append,List.length_append,List.length_append,pad_length b.hf,BootPack.rbHoleB_len,ShrincsGolfCandidate.S2769.Machine.hlpPathHead_length]; decide)
  have hlen : (Signer.batchInstalled (((pad 28 b.fOpen ++ Mid.Sign.ctrlRankHead) ++ BootPack.rbHoleB) ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead)).length = 52 := by
    rw [Signer.batchInstalled_length,List.length_append,List.length_append,List.length_append,pad_length b.hf,BootPack.rbHoleB_len,ShrincsGolfCandidate.S2769.Machine.hlpPathHead_length]; decide
  have hdrop28 : (((pad 28 b.fOpen ++ Mid.Sign.ctrlRankHead) ++ BootPack.rbHoleB) ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead).drop 28 =
      Mid.Sign.ctrlRankHead ++ BootPack.rbHoleB ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead := by
    have e : ((pad 28 b.fOpen ++ Mid.Sign.ctrlRankHead) ++ BootPack.rbHoleB) ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead =
        pad 28 b.fOpen ++ (Mid.Sign.ctrlRankHead ++ BootPack.rbHoleB ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead) := by
      simp [List.append_assoc]
    rw [e,List.drop_append_of_le_length (by simp [pad_length b.hf])]
    have hnil : (pad 28 b.fOpen).drop 28 = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp [List.length_drop,pad_length b.hf]
    simp [hnil]
  have foSlice : ((Signer.batchInstalled (((pad 28 b.fOpen ++ Mid.Sign.ctrlRankHead) ++ BootPack.rbHoleB) ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead)).drop 0).take b.fOpen.length =
      Signer.batchInstalled b.fOpen := by
    rw [List.drop_zero,Signer.batchInstalled_take]
    congr 1
    have e : ((pad 28 b.fOpen ++ Mid.Sign.ctrlRankHead) ++ BootPack.rbHoleB) ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead =
        pad 28 b.fOpen ++ (Mid.Sign.ctrlRankHead ++ BootPack.rbHoleB ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead) := by
      simp [List.append_assoc]
    rw [e,List.take_append_of_le_length (by rw [pad_length b.hf]; exact b.hf)]
    simp [pad]
  have ctrlSlice : ((Signer.batchInstalled (((pad 28 b.fOpen ++ Mid.Sign.ctrlRankHead) ++ BootPack.rbHoleB) ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead)).drop 28).take 10 =
      Mid.Sign.ctrlRankHead := by
    simp only [Signer.batchInstalled,List.drop_set,show ¬ (51 < 28) by decide,
      show ¬ (45 < 28) by decide,show ¬ (37 < 28) by decide,
      show (27 < 28) by decide,show (26 < 28) by decide,show (20 < 28) by decide,
      if_true,if_false,hdrop28]
    decide
  have rbSlice : ((Signer.batchInstalled (((pad 28 b.fOpen ++ Mid.Sign.ctrlRankHead) ++ BootPack.rbHoleB) ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead)).drop 38).take 8 =
      BootPack.rbHoleB := by
    have hd : (((pad 28 b.fOpen ++ Mid.Sign.ctrlRankHead) ++ BootPack.rbHoleB) ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead).drop 38 =
        BootPack.rbHoleB ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead := by
      have h38 : (((pad 28 b.fOpen ++ Mid.Sign.ctrlRankHead) ++ BootPack.rbHoleB) ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead).drop 38 =
          ((((pad 28 b.fOpen ++ Mid.Sign.ctrlRankHead) ++ BootPack.rbHoleB) ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead).drop 28).drop 10 := by
        rw [show (38 : Nat) = 28 + 10 from rfl,← List.drop_drop]
      rw [h38,hdrop28]; decide
    simp only [Signer.batchInstalled,List.drop_set,show ¬ (51 < 38) by decide,
      show ¬ (45 < 38) by decide,show (37 < 38) by decide,
      show (27 < 38) by decide,show (26 < 38) by decide,show (20 < 38) by decide,
      if_true,if_false,hd]
    decide
  have hlpSlice : ((Signer.batchInstalled (((pad 28 b.fOpen ++ Mid.Sign.ctrlRankHead) ++ BootPack.rbHoleB) ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead)).drop 46).take 6 =
      ShrincsGolfCandidate.S2769.Machine.hlpPathHead := by
    have hd : (((pad 28 b.fOpen ++ Mid.Sign.ctrlRankHead) ++ BootPack.rbHoleB) ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead).drop 46 =
        ShrincsGolfCandidate.S2769.Machine.hlpPathHead := by
      have h46 : (((pad 28 b.fOpen ++ Mid.Sign.ctrlRankHead) ++ BootPack.rbHoleB) ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead).drop 46 =
          ((((pad 28 b.fOpen ++ Mid.Sign.ctrlRankHead) ++ BootPack.rbHoleB) ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead).drop 28).drop 18 := by
        rw [show (46 : Nat) = 28 + 18 from rfl,← List.drop_drop]
      rw [h46,hdrop28]; decide
    simp only [Signer.batchInstalled,List.drop_set,show ¬ (51 < 46) by decide,
      show (45 < 46) by decide,show (37 < 46) by decide,
      show (27 < 46) by decide,show (26 < 46) by decide,show (20 < 46) by decide,
      if_true,if_false,hd]
    decide
  refine ⟨?_,?_,?_,?_⟩
  · have h:=CodeAt.sub foAll 0 b.fOpen.length (by rw [hlen]; have := b.hf; omega)
    rwa [foSlice] at h
  · have h:=CodeAt.sub foAll 28 10 (by rw [hlen]; decide)
    rwa [ctrlSlice] at h
  · have h:=CodeAt.sub foAll 38 8 (by rw [hlen]; decide)
    rwa [rbSlice] at h
  · have h:=CodeAt.sub foAll 46 6 (by rw [hlen]; decide)
    rwa [hlpSlice] at h
theorem batch_at (fit : b.parts.Fits) :
    CodeAt b.parts.image 0x1c20 (Signer.batchInstalled b.fOpen) /\ CodeAt b.parts.image 0x1cd8 ShrincsGolfCandidate.S2769.Machine.hlpPathHead:=
  ⟨(b.batch_at_all fit).1,(b.batch_at_all fit).2.2.2⟩
theorem route_length : b.route.length=143:=by
  rw [route,List.length_append,pad_length b.hr]
  rfl
theorem wb_eq : ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.signWb =
    (Sr.UO.Guard.Grid.code ++ back) ++ ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.signWb.drop 53:=by decide
theorem length : b.gap.length=54:=by
  apply Signer.fGap_length Mid.Sign.prepare_fits
theorem tail_length : b.tail.length=0:=by
  rw [tail,BootPack.rbExtCode_len]
theorem limit : b.tail.length ≤ 400:=by
  rw [b.tail_length];decide
theorem size : b.parts.image.byteSize=18160:=by
  rw [parts,Signer.parts_size b.length b.limit b.moved_fits,b.tail_length]
structure Proofs : Prop where
  search : ∀ {im : Image},CodeAt im 0x2f58 b.search -> CodeAt im 0x2300 Sr.UO.Retry.hitCode -> SearchSpec im
  twins : ∀ {im : Image},CodeAt im 0x3848 b.twins -> Sr.TopE.Select.Link im 0x3428 ->
    CodeAt im 0x2634 ((Sr.UO.Retry.Twins.code.drop 29).take 20) -> CodeAt im 0x3804 twinsEnd ->
    CodeAt im 0x391c twinsTr ->
    CodeAt im 0x4d24 twinsHoleA -> Loop.Row.HolesAt im ->
    CodeAt im 0x28c8 twinsHoleB -> CodeAt im 0x1e88 twinsHoleC ->
    CodeAt im 0x362c Sr.TopE.Select.twinsUnpack -> TwinsSpec im
  reread : ∀ {im : Image},CodeAt im 0x2ef4 b.reread -> ReadSpec im
  fOpen : ∀ {im : Image},CodeAt im 0x1c20 (Signer.batchInstalled b.fOpen) -> CodeAt im 0x1a18 ShrincsGolfCandidate.S2769.Machine.hlpPathLoop -> FOpenSpec im
  paths : ∀ {im : Image},CodeAt im 0x30dc Sr.UO.Retry.Lower.pathHeadWords -> CodeAt im 0x2aec ShrincsGolfCandidate.S2769.Machine.hlpPathBody -> CodeAt im 0x1a18 ShrincsGolfCandidate.S2769.Machine.hlpPathLoop ->
    CodeAt im 0x22cc Sr.UO.Retry.pathMidWords -> CodeAt im 0x1cd8 ShrincsGolfCandidate.S2769.Machine.hlpPathHead -> CodeAt im 0x4958 Loop.Carry.setup35 -> PathsSpec im
  chains : ∀ {im : Image},CodeAt im 0x20bc Sr.UO.Retry.chainsWords -> ChainsSpec im
  header : ∀ {im : Image},CodeAt im 0x3f68 RvsPackP.headerCodeWords -> CodeAt im 0x1970 CODE_divmod_128_64 -> HeaderSpec im
  bounds : OpeningBounds
  fields : FieldsSpec
  range : OwnerRange
open Fold91 (split_code)
structure TailAt (im : Image) : Prop where
  carry : CodeAt im 0x4c28 carryCode
  reread : CodeAt im 0x2ef4 b.reread
  fOpen : CodeAt im 0x1c20 (Signer.batchInstalled b.fOpen)
theorem tail_at {im : Image} (_h : CodeAt im 0x5258 b.tail) (carry : CodeAt im 0x4c28 carryCode)
    (read : CodeAt im 0x2ef4 b.reread) (fo : CodeAt im 0x1c20 (Signer.batchInstalled b.fOpen)) : b.TailAt im:=by
  exact ⟨carry,read,fo⟩
theorem close_sites (proof : b.Proofs) {im : Image} (h : CodeAt im 0x5258 b.tail)
    (carry : CodeAt im 0x4c28 carryCode) (read : CodeAt im 0x2ef4 b.reread)
    (fo : CodeAt im 0x1c20 (Signer.batchInstalled b.fOpen))
    (hole : CodeAt im 0x2d80 ShrincsGolfCandidate.S2769.Machine.hlpMuladd)
    (varHole : CodeAt im 0x1e5c ShrincsGolfCandidate.S2769.Machine.hlpEmitVar)
    (loopHole : CodeAt im 0x1a18 ShrincsGolfCandidate.S2769.Machine.hlpPathLoop)
    (hdrHole : CodeAt im 0x3f68 RvsPackP.headerCodeWords)
    (divHole : CodeAt im 0x1970 CODE_divmod_128_64)
    (hpack : CodeAt im 0x3fc4 packCode)
    (chainsHole : CodeAt im 0x20bc Sr.UO.Retry.chainsWords)
    (midHole : CodeAt im 0x22cc Sr.UO.Retry.pathMidWords)
    (headHole : CodeAt im 0x1cd8 ShrincsGolfCandidate.S2769.Machine.hlpPathHead)
    (bodyHole : CodeAt im 0x2aec ShrincsGolfCandidate.S2769.Machine.hlpPathBody)
    (headTop : CodeAt im 0x30dc Sr.UO.Retry.Lower.pathHeadWords)
    (setupHole : CodeAt im 0x4958 Loop.Carry.setup35)
    (packHoles : PackHolesAt im) : Closing im:=by
  have l:=b.tail_at h carry read fo
  exact ⟨proof.reread l.reread,proof.fOpen l.fOpen loopHole,proof.paths headTop bodyHole loopHole midHole headHole setupHole,proof.chains chainsHole,
    proof.header hdrHole divHole,l.carry,pack_run hpack packHoles hole varHole divHole,proof.bounds,proof.fields⟩
structure GapAt (im : Image) : Prop where
  controller : Mid.Sign.At im
  prepare : CodeAt im 0x5140 Mid.Sign.prepareCode
  walk : Walk.At im
  route : Route.At im
  search : CodeAt im 0x2f58 b.search
  retry : CodeAt im 0x2f9c retryCode
  grid : CodeAt im 0x2790 Sr.UO.Guard.Grid.code
  turnP : CodeAt im 0x2864 Sr.UO.Guard.Grid.turnPatch
  jump : CodeAt im 0x2860 back
  twins : CodeAt im 0x3848 b.twins
  reread : CodeAt im 0x2ef4 b.reread
  twEnd : CodeAt im 0x3804 twinsEnd
  twTr : CodeAt im 0x391c twinsTr
  node : CodeAt im 0x389c CODE_hout_node_c1
  packH7 : CodeAt im 0x28a0 RvsPackP.seg4_zero_blk
  holeB : CodeAt im 0x28c8 twinsHoleB
  chain : CodeAt im 0x2e40 CODE_run_chain
  nl4 : CodeAt im 0x2d08 Mid.Sign.ownerNl4
theorem route_head {im : Image} (walk : CodeAt im 0x3178 Sr.C18.sgWalk)
    (mv : CodeAt im 0x2aec Walk.moveCode) (hc : CodeAt im 0x2d1c (Route.code.take 118))
    (hS : CodeAt im 0x3d8c Sr.Packed.sgS) : Route.At im :=
  ⟨⟨CodeAt.sub hc 0 2 (by decide),CodeAt.sub hc 2 5 (by decide),CodeAt.sub hc 7 3 (by decide),
    (let h : Sr.C18.Pair.Linked im:=⟨CodeAt.sub hc 40 24 (by decide),CodeAt.sub walk 40 24 (by decide)⟩
     Sr.C18.Pair.run h (Sr.C18.Pair.loEntry h)),
    CodeAt.sub hc 64 2 (by decide)⟩,
   CodeAt.sub hc 10 2 (by decide),CodeAt.sub hc 12 1 (by decide),CodeAt.sub hc 13 12 (by decide),
   CodeAt.sub hc 66 2 (by decide),CodeAt.sub hc 68 3 (by decide),CodeAt.sub hc 71 1 (by decide),
   CodeAt.sub hc 72 1 (by decide),CodeAt.sub hc 73 1 (by decide),
   CodeAt.sub mv 88 18 (by decide),CodeAt.sub mv 106 7 (by decide),CodeAt.sub mv 113 8 (by decide),
   fun s hp => Sr.C18.sg_hash (Sr.C18.code_at_eq (CodeAt.sub walk 80 2 (by decide)) (by decide)) hS s hp,
   CodeAt.sub mv 121 3 (by decide),
   (by
     have h : ((Route.code.take 118).drop 25).take 15=ShrincsGolfCandidate.S2769.Machine.hlpMuladd:=rfl
     have hc':=CodeAt.sub hc 25 15 (by decide)
     rw [h] at hc'
     convert hc' using 2
     decide)⟩
theorem gap_at {im : Image} (front : CodeAt im 0x50f0 b.gap) (mv : CodeAt im 0x3804 b.moved)
    (cash : CodeAt im 0x2aec Survive.Link.cashWords)
    (wb : CodeAt im 0x2790 ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.signWb)
    (disp : CodeAt im 0x2628 Sr.Packed.dispCode2)
    (put : Sr.Packed.PutG im 0x3350 0x3388 7) (hop : CodeAt im 0x33ac Sr.Packed.hopCode2)
    (tr : CodeAt im 0x2694 Sr.C18.sgTr) (walk : CodeAt im 0x3178 Sr.C18.sgWalk) (hS : CodeAt im 0x3d8c Sr.Packed.sgS)
    (hCtrl3 : CodeAt im 0x3b30 Mid.Sign.ctrlH3)
    (hCtrlRank : CodeAt im 0x1c90 Mid.Sign.ctrlRankHead)
    (hCtrlLoop : CodeAt im 0x2ff0 Mid.Sign.ctrlLoopOwn)
    (hCtrlCall : CodeAt im 0x1958 Mid.Sign.ctrlCallRet) :
    b.GapAt im:=by
  obtain ⟨hc,prep⟩:=Signer.fGap_linked Mid.Sign.prepare_fits front
  obtain ⟨endAt,mv1⟩:=split_code mv
  obtain ⟨stay,mv2⟩:=split_code mv1
  rw [Fold91.next,Walk.stay_length] at mv2
  obtain ⟨twPad,mv3⟩:=split_code mv2
  rw [Fold91.next,pad_length b.ht] at mv3
  obtain ⟨trAt,nodeAt⟩:=split_code mv3
  have twins : CodeAt im 0x3848 b.twins:=(split_code twPad).1
  rw [b.hcash] at cash
  obtain ⟨move,cash⟩:=split_code cash
  rw [Fold91.next,Walk.move_length] at cash
  obtain ⟨route,cash⟩:=split_code cash
  rw [Fold91.next,show (Route.code.take 118 ++ pad 25 b.reread).length=143 from b.route_length] at cash
  obtain ⟨search,retry⟩:=split_code cash
  rw [Fold91.next,pad_length b.hs] at retry
  have turnP : CodeAt im 0x2864 Sr.UO.Guard.Grid.turnPatch:=by
    have r:=CodeAt.sub wb 53 15 (by decide)
    rw [show (ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.signWb.drop 53).take 15 =
      Sr.UO.Guard.Grid.turnPatch by decide] at r
    exact r
  have packH7 : CodeAt im 0x28a0 RvsPackP.seg4_zero_blk:=by
    have r:=CodeAt.sub wb 68 10 (by decide)
    rw [show (ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.signWb.drop 68).take 10 =
      RvsPackP.seg4_zero_blk by decide] at r
    exact r
  have holeB : CodeAt im 0x28c8 twinsHoleB:=by
    have r:=CodeAt.sub wb 78 7 (by decide)
    rw [show (ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.signWb.drop 78).take 7=twinsHoleB by
      decide] at r
    exact r
  rw [wb_eq] at wb
  obtain ⟨table,_⟩:=split_code wb
  obtain ⟨grid,jump⟩:=split_code table
  obtain ⟨head,hole⟩:=split_code route
  change CodeAt im 0x2ef4 (pad 25 b.reread) at hole
  have chAt : CodeAt im 0x2e40 CODE_run_chain:=by
    have r:=CodeAt.sub head 74 45 (by decide)
    rw [show ((Route.code.take 118).drop 74).take 45=CODE_run_chain by decide] at r
    exact r
  have nl4At : CodeAt im 0x2d08 Mid.Sign.ownerNl4:=by
    have r:=CodeAt.sub move 135 5 (by decide)
    rw [show (Walk.moveCode.drop 135).take 5=Mid.Sign.ownerNl4 by decide] at r
    exact r
  have hCtrl2 : CodeAt im 0x2dd8 Mid.Sign.ctrlH2 := by
    have r := CodeAt.sub head 47 16 (by decide)
    rwa [show ((Route.code.take 118).drop 47).take 16 = Mid.Sign.ctrlH2 by decide] at r
  exact ⟨⟨hc, hCtrl3, hCtrl2, hCtrlRank, hCtrlLoop, hCtrlCall⟩,prep,Walk.linked stay move disp put hop tr,route_head walk move head hS,
    (split_code search).1,(split_code retry).1,grid,turnP,jump,twins,(split_code hole).1,
    endAt,trAt,nodeAt,packH7,holeB,chAt,nl4At⟩
open Signer (sgSignerTail sgSignerTail_length) in
theorem linked_control : Resume.At b.parts.image 0x432c /\
    b.GapAt b.parts.image /\ b.TailAt b.parts.image:=by
  have fit : b.parts.Fits:=Signer.parts_fit b.length b.limit b.moved_fits
  have len : (Resume.code ++ (Row.packedBody ++ b.gap)).length=767:=by
    rw [List.length_append,List.length_append,Row.packedBody_length,b.length]
    rfl
  have entry : Release.entry sgSignerTail=0x4114:=by
    rw [Release.entry,Fold91.next,sgSignerTail_length]
    rfl
  obtain ⟨_,_,_,_,_,_,mid,rest,_⟩ :=
    Signer.linked_attempt fit sgSignerTail _ b.tail len rfl 0xcf0
      (by change decodeInstruction (0x4f10006f : BitVec 32)=_;rfl) (by rw [entry];rfl) entry
  rw [entry] at mid rest
  obtain ⟨resume,rows⟩:=split_code mid
  obtain ⟨rbody,gap⟩:=split_code rows
  rw [Fold91.next,Row.packedBody_length] at gap
  obtain ⟨_,cCode,_,_⟩:=Loop.Row.packed_linked (Signer.parts_layout b.gap b.tail
    (((pad 28 b.fOpen ++ Mid.Sign.ctrlRankHead) ++ BootPack.rbHoleB) ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead) b.moved)
    (CodeAt.sub (b.parts.link fit).rest 628 9 (by have:=fit.words;omega)) rbody
  have hCtrl3 : CodeAt b.parts.image 0x3b30 Mid.Sign.ctrlH3 := by
    have r := CodeAt.sub (b.parts.link fit).rest 149 14 (by have := fit.words; omega)
    rwa [show (b.parts.rest.drop 149).take 14 = Mid.Sign.ctrlH3 from Signer.parts_rCtrlH3] at r
  have hCtrlRank : CodeAt b.parts.image 0x1c90 Mid.Sign.ctrlRankHead := (b.batch_at_all fit).2.1
  have hCtrlLoop : CodeAt b.parts.image 0x2ff0 Mid.Sign.ctrlLoopOwn := by
    have r := (b.parts.link fit).lower.gridHole13
    rwa [show Sr.Packed.Setup.gridHole13 = Mid.Sign.ctrlLoopOwn by decide] at r
  have hCtrlCall : CodeAt b.parts.image 0x1958 Mid.Sign.ctrlCallRet := by
    have r := b.parts.uOneHole_at fit
    rwa [show Sr.UO.uOneHole = Mid.Sign.ctrlCallRet by decide] at r
  have g:=b.gap_at gap (b.parts.link fit).moved (b.parts.cash_at fit) (b.parts.wb_at fit) (b.parts.disp_at fit) (b.parts.put_at fit) (b.parts.hop_at fit) (b.parts.tr_at fit) (b.parts.link fit).lower.walk (split_code (b.parts.sgS_at fit)).1 hCtrl3 hCtrlRank hCtrlLoop hCtrlCall
  have fo:=(b.batch_at fit).1
  exact ⟨Resume.placed resume,g,b.tail_at rest cCode g.reread fo⟩
theorem linked : b.GapAt b.parts.image /\ b.TailAt b.parts.image :=
  b.linked_control.2
theorem suffix (proof : b.Proofs)
    (scanRank : CodeAt b.parts.image 0x4da8 Loop.Row.scanRankCode)
    (embedded : CodeAt b.parts.image 0x4dd8 DpBoot.embedded)
    (ftsSetup : CodeAt b.parts.image 0x3774 Loop.Row.ftsSetup)
    (carry : CodeAt b.parts.image 0x4c28 carryCode)
    (ex : CodeAt b.parts.image 0x4c8c Mid.Sign.ownerEx)
    (holes : Loop.Row.HolesAt b.parts.image)
    (front : CodeAt b.parts.image 0x50f0 b.gap) (tail : CodeAt b.parts.image 0x5258 b.tail) :
    Suffix b.parts:=by
  have fit : b.parts.Fits:=Signer.parts_fit b.length b.limit b.moved_fits
  have hCtrl3 : CodeAt b.parts.image 0x3b30 Mid.Sign.ctrlH3 := by
    have r := CodeAt.sub (b.parts.link fit).rest 149 14 (by have := fit.words; omega)
    rwa [show (b.parts.rest.drop 149).take 14 = Mid.Sign.ctrlH3 from Signer.parts_rCtrlH3] at r
  have hCtrlRank : CodeAt b.parts.image 0x1c90 Mid.Sign.ctrlRankHead := (b.batch_at_all fit).2.1
  have hCtrlLoop : CodeAt b.parts.image 0x2ff0 Mid.Sign.ctrlLoopOwn := by
    have r := (b.parts.link fit).lower.gridHole13
    rwa [show Sr.Packed.Setup.gridHole13 = Mid.Sign.ctrlLoopOwn by decide] at r
  have hCtrlCall : CodeAt b.parts.image 0x1958 Mid.Sign.ctrlCallRet := by
    have r := b.parts.uOneHole_at fit
    rwa [show Sr.UO.uOneHole = Mid.Sign.ctrlCallRet by decide] at r
  have l:=b.gap_at front (b.parts.link fit).moved (b.parts.cash_at fit) (b.parts.wb_at fit) (b.parts.disp_at fit) (b.parts.put_at fit) (b.parts.hop_at fit) (b.parts.tr_at fit) (b.parts.link fit).lower.walk (split_code (b.parts.sgS_at fit)).1 hCtrl3 hCtrlRank hCtrlLoop hCtrlCall
  have fo:=(b.batch_at fit).1
  have hm:=Loop.Row.guard_merge fit
  have ownA1 : CodeAt b.parts.image 0x276c Mid.Sign.ownerHoleA1:=by
    have r:=b.parts.ownerA1_at fit
    rwa [show ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.ownerHoleA1=Mid.Sign.ownerHoleA1 by decide] at r
  have ownA2 : CodeAt b.parts.image 0x2904 Mid.Sign.ownerHoleA2:=by
    have r:=b.parts.ownerA2_at fit
    rwa [show ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.ownerHoleA2=Mid.Sign.ownerHoleA2 by decide] at r
  have ownW : CodeAt b.parts.image 0x3340 Mid.Sign.ownerHoleW:=by
    have r:=b.parts.ownerW_at fit
    rwa [show Sr.C18.ownerHoleW=Mid.Sign.ownerHoleW by decide] at r
  have ownC : CodeAt b.parts.image 0x39e4 Mid.Sign.ownerHoleC:=by
    have r:=b.parts.ownerC_at fit
    rwa [show Sr.TopE.Select.Fallback.C18.ownerHoleC=Mid.Sign.ownerHoleC by decide] at r
  have ownS1 : CodeAt b.parts.image 0x3448 Mid.Sign.ownerHoleS1:=by
    have r:=b.parts.ownerS1_at fit
    rwa [show Sr.TopE.Select.ownerHoleS1=Mid.Sign.ownerHoleS1 by decide] at r
  have ownS2 : CodeAt b.parts.image 0x36bc Mid.Sign.ownerHoleS2:=by
    have r:=b.parts.ownerS2_at fit
    rwa [show Sr.TopE.Select.ownerHoleS2=Mid.Sign.ownerHoleS2 by decide] at r
  have prepTail : CodeAt b.parts.image 0x2cdc Mid.Sign.prepTail:=by
    have r:=CodeAt.sub (b.parts.cash_at fit) 124 11 (by decide)
    rwa [show (Survive.Link.cashWords.drop 124).take 11=Mid.Sign.prepTail by decide] at r
  have hPrepHoles : CodeAt b.parts.image 0x415c Mid.Sign.prepInitB /\
      CodeAt b.parts.image 0x4258 Mid.Sign.prepInitS /\
      CodeAt b.parts.image 0x46cc Mid.Sign.prepML3Tail /\
      CodeAt b.parts.image 0x459c Mid.Sign.prepSeedA /\
      CodeAt b.parts.image 0x43e4 Mid.Sign.prepSeedB /\
      CodeAt b.parts.image 0x45c4 Mid.Sign.prepSeedPad /\
      CodeAt b.parts.image 0x40a0 Mid.Sign.prepHoleCache /\
      CodeAt b.parts.image 0x4958 Loop.Carry.setup35 := by
    have len902 : (Resume.code ++ (Row.packedBody ++ b.gap)).length = 767 := by
      rw [List.length_append, List.length_append, Row.packedBody_length, b.length]; rfl
    have entry : Release.entry Signer.sgSignerTail = 0x4114 := by
      rw [Release.entry, Fold91.next, Signer.sgSignerTail_length]; rfl
    obtain ⟨relAt,_,init,strip,_,atLoop,mid,_,_⟩ :=
      Signer.linked_attempt fit Signer.sgSignerTail _ b.tail len902 rfl 0xcf0
        (by change decodeInstruction (0x4f10006f : BitVec 32) = _; rfl) (by rw [entry]; rfl) entry
    rw [entry] at relAt init strip atLoop mid
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have r := CodeAt.sub init 35 10 (by decide)
      rwa [show (Begin.code.drop 35).take 10 = Mid.Sign.prepInitB by decide] at r
    · have r := CodeAt.sub strip 43 7 (by decide)
      rwa [show (Strip.code.drop 43).take 7 = Mid.Sign.prepInitS by decide] at r
    · have r := CodeAt.sub (split_code mid).1 62 16 (by decide)
      rwa [show (Resume.code.drop 62).take 16 = Mid.Sign.prepML3Tail by decide] at r
    · have r := CodeAt.sub atLoop.checks.prepAt 0 10 (by decide)
      rwa [show (Short.prepHoleSh.drop 0).take 10 = Mid.Sign.prepSeedA by decide] at r
    · have r := CodeAt.sub atLoop.gate.prepAt 0 12 (by decide)
      rwa [show (Gate.prepHoleG.drop 0).take 12 = Mid.Sign.prepSeedB by decide] at r
    · have r := CodeAt.sub atLoop.checks.prepAt 10 4 (by decide)
      rwa [show (Short.prepHoleSh.drop 10).take 4 = Mid.Sign.prepSeedPad by decide] at r
    · have r := CodeAt.sub relAt.body 6 6 (by decide)
      rwa [show (Release.code.drop 6).take 6 = Mid.Sign.prepHoleCache by decide] at r
    · obtain ⟨_, rows⟩ := split_code mid
      obtain ⟨rbody, _⟩ := split_code rows
      obtain ⟨placed, _, _, _⟩ := Loop.Row.packed_linked (Signer.parts_layout b.gap b.tail
        (((pad 28 b.fOpen ++ Mid.Sign.ctrlRankHead) ++ BootPack.rbHoleB) ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead) b.moved)
        (CodeAt.sub (b.parts.link fit).rest 628 9 (by have := fit.words; omega)) rbody
      have r := CodeAt.sub placed.carry 22 35 (by decide)
      rwa [show (Loop.Carry.sub.drop 22).take 35 = Loop.Carry.setup35 by decide] at r
  have hHP : CodeAt b.parts.image 0x2b34 Mid.Sign.prepHolePath := by
    have r := CodeAt.sub (b.parts.cash_at fit) 18 24 (by decide)
    rwa [show (Survive.Link.cashWords.drop 18).take 24 = Mid.Sign.prepHolePath by decide] at r
  exact @suffix_run b.parts fit l.controller
    (Mid.Sign.owner_run holes.ownMain holes.ownMid2 ownW ownC ownS1 ownS2 holes.ownP holes.r14 ownA1 ownA2 holes.ownB2 hm l.node ex l.chain l.nl4)
    (Mid.Sign.prepare_run l.prepare (CodeAt.sub (b.parts.link fit).extraCode 14 10 (by decide)) hm l.node holes.bodyD (CodeAt.sub (b.parts.link fit).extraCode 24 12 (by decide)) holes.rawLoop (CodeAt.sub (b.parts.wb_at fit) 32 11 (by decide))
      (CodeAt.sub (b.parts.cash_at fit) 288 12 (by decide)) prepTail
      (Sr.C18.code_at_eq (CodeAt.sub (b.parts.link fit).lower.walk 68 12 (by decide)) (by decide))
      (split_code (b.parts.sgS_at fit)).2
      ((b.parts.link fit).lower.search.retry.offers.1.unrank.divmod_128_64)
      hPrepHoles.1 hPrepHoles.2.1 hPrepHoles.2.2.1 hPrepHoles.2.2.2.1 hPrepHoles.2.2.2.2.1 hPrepHoles.2.2.2.2.2.1
      holes.prepCarry (by have r := CodeAt.sub embedded 1 11 (by decide); rwa [show (DpBoot.embedded.drop 1).take 11 = Mid.Sign.prepHoleS2 by decide] at r)
      hHP hPrepHoles.2.2.2.2.2.2.1
      (by have r := CodeAt.sub holes.htwinsMoved 0 15 (by decide); rwa [show (twinsMoved.drop 0).take 15 = Mid.Sign.prepEmitMask0 by decide, BitVec.add_zero] at r)
      (by have r := CodeAt.sub (Signer.packH1_at fit) 21 5 (by decide); rwa [show (RvsPackP.packH1.drop 21).take 5 = Mid.Sign.prepMask1 by decide] at r)
      (by have r := CodeAt.sub (b.parts.link fit).lower.ranksTail 9 3 (by decide); rwa [show (Sr.UO.Retry.Lower.ranksTailWords.drop 9).take 3 = Mid.Sign.prepMask2 by decide] at r)
      (by have r := CodeAt.sub l.grid 43 2 (by decide); rwa [show (Sr.UO.Guard.Grid.code.drop 43).take 2 = Mid.Sign.prepMask3 by decide] at r)) ⟨ftsSetup,l.grid,l.turnP,l.jump,l.walk,l.route,proof.search l.search (b.parts.link fit).lower.search.retry.hit,
      proof.twins l.twins (b.parts.sel_at fit).link (CodeAt.sub (b.parts.link fit).lower.search.body 29 20 (by decide)) l.twEnd l.twTr holes.holeA holes l.holeB
        (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.unrank_pad_at (p:=b.parts) fit)
        (b.parts.twinsUnpack_at fit),l.retry,b.close_sites proof tail carry l.reread fo l.route.hole
        (b.parts.unrank_tail_at fit)
        (b.parts.codeAt_pathLoop fit)
        (ShrincsGolfCandidate.S2769.Machine.Survive.Signer.header_at fit)
        ((b.parts.link fit).lower.search.retry.offers.1.unrank.divmod_128_64)
        (ShrincsGolfCandidate.S2769.Machine.Survive.Signer.packCode_at fit)
        ((b.parts.link fit).lower.search.retry.chains)
        ((b.parts.link fit).lower.search.retry.mid)
        (b.batch_at fit).2
        l.walk.free
        ((b.parts.link fit).lower.pathHead)
        hPrepHoles.2.2.2.2.2.2.2
        ⟨Signer.packH1_at fit,
         by have r:=b.parts.codeAt_packH2 fit;rwa [show Starts.Parts.packH2=RvsPackP.seg1 by decide] at r,
         holes.packH3,
         by rwa [show Loop.Row.scanRankCode = RvsPackP.seg2_A by decide] at scanRank,
         by have r := CodeAt.sub embedded 0 1 (by decide); rwa [show (DpBoot.embedded.drop 0).take 1 = RvsPackP.seg2_B by decide] at r,
         by have r:=b.parts.codeAt_packH5 fit;rwa [show Starts.Parts.packH5=RvsPackP.seg3_disp by decide] at r,
         by have r:=b.parts.codeAt_packH6 fit;rwa [show Starts.Parts.packH6=RvsPackP.seg3_body by decide] at r,
         l.packH7,
         by have r:=b.parts.codeAt_seg4H fit;rwa [show Starts.Parts.packSeg4H=RvsPackP.seg4_head by decide] at r,
         by have r:=CodeAt.sub (b.parts.link fit).lower.search.body 21 3 (by decide);rwa [show (Sr.UO.Retry.Twins.code.drop 21).take 3=RvsPackP.seg4_end3 by decide] at r,
         Signer.packH8_at b.length b.limit b.moved_fits,
         by have r:=CodeAt.sub embedded 12 13 (by decide);rwa [show (DpBoot.embedded.drop 12).take 13=RvsPackP.seg5_head by decide] at r,
         by have r:=b.parts.codeAt_packH9 fit;rwa [show Starts.Parts.packH9=RvsPackP.seg5_tail by decide] at r,
         by have r:=b.parts.codeAt_radLoop fit;rwa [show Starts.Parts.packRadLoop=RvsPackP.radLoopCode by decide] at r⟩,proof.range,
      l.node⟩
theorem simulation (proof : b.Proofs) {imgs : Program -> Image} (image : imgs .sign=b.parts.image) :
    Signer.Simulation imgs :=
  Signer.simulate_of_suffix b.length b.limit ⟨by rw [b.tail_length],rfl⟩
    (b.batch_at_all (Signer.parts_fit b.length b.limit b.moved_fits)).2.2.1 b.moved_fits image (b.suffix proof)
theorem sign_ok (proof : b.Proofs) {imgs : Program -> Image} (image : imgs .sign=b.parts.image) :
    Signer.PairedSignerOk imgs :=
  (b.simulation proof image).ok
end Blocks
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
