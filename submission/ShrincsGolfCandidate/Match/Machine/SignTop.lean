import ShrincsGolfCandidate.Match.Machine.RvsPrepare
import ShrincsGolfCandidate.Match.Machine.RvsOwner
import ShrincsGolfCandidate.Match.Machine.RvsCarry
import ShrincsGolfCandidate.Match.Machine.RvsPack
import ShrincsGolfCandidate.Match.Machine.SignTopStrip
import ShrincsGolfCandidate.Match.Machine.HtSignStep
import ShrincsGolfCandidate.Match.Machine.FtsSign
import ShrincsGolfCandidate.Match.Machine.SparseTree
import ShrincsGolfCandidate.Match.ProgramSearchDefs
local notation "ED"=>BitVec.ofNat 64
local notation "F7"=>RiscvZkvm.Rv64.MachineState
local notation "GR"=>ShrincsGolfCandidate.S2795.Machine.Base.MemEqOutside
local notation "HJ"=>ShrincsGolfCandidate.M167_2832.Machine.Rv.CodeAt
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
def qGr (sk : SecretKey) (msg : Message) (z : TreeOut × Sparse.Cache) :
    OracleComp HashSpec (Option Sig):=do
  match z.1.top with
  | none => pure none
  | some pair =>
    let a ← hQuery (wirePrfMsg (skPrfOf sk) msg)
    Bud.signLoopS searchP (Bud.againU fullUP) (skSeedOf sk) msg ⟨pair,z.2⟩ (saltSeed a) M_FTS 0 0 {}
def qGp : Nat:=63151598775
def qGJ (spent : Nat) (e : Execution) (o : Option Sig) (blocks _calls : Nat) : Prop :=
 (if e.exit = .success then some (readBuffer e.state 80 2754) else none)=o ∧
 e.compressions=blocks∧spent+e.cycles≤qGp
def qGv (im : Image) (spent : Nat) (e : Execution) (o : Option Sig) (blocks calls : Nat) : Prop :=
 qGJ spent e o blocks calls∧Loop.Done im e.state o ∧
 e.exit=(if o.isSome then .success else .failure)
def Simulation (imgs : Program→Image) : Prop :=
 ∀ sk msg,ExecSim (qGv (imgs .sign) 0)
  (execute (imgs .sign) CYCLE_LIMIT (initialState (Top.sub69 layout69 imgs) .sign (sk,msg)))
  (Bud.signIdealS searchP (Bud.againU fullUP) sk msg)
def qGE (p : Parts) (pc : BitVec 64) : Prop :=
 ∀ (sk : SecretKey) (msg : Message) (t : RiscvZkvm.Rv64.MachineState)
   (z : TreeOut × Sparse.Cache) (stepsUsed : Nat),
  stepsUsed≤Survive.Release.budget →
  Out (Sparse.treeM searchP (skSeedOf sk)) z →
  ∀ q,z.1.top=some q→t.pc=pc+72→Ready p t sk msg ⟨q,z.2⟩ →
  ExecSim (qGv p.image (Sr.UO.Retry.Lower.SFit2.layer 3+13622836)) (execute p.image (CYCLE_LIMIT - stepsUsed) t)
   (qGr sk msg z)
def body (tail : List (BitVec 32)) :=
 Release.code ++ (Begin.code ++ (Strip.code ++ (Loop.code ++ tail)))
theorem linked {p : Parts} (h : p.Fits) (children tail : List (BitVec 32))
   (rest : p.rest=children ++ body tail) (d : BitVec 21)
   (dec : decodeInstruction p.stop=some (.base (.JAL .x0 d)))
   (target : 0x3484+signExtend21 d=Release.entry children) :
   let base:=Release.entry children
   At p.image base∧HJ p.image 0x41d4 children ∧
   HJ p.image (base+72) Begin.code∧HJ p.image (base+340) Strip.code ∧
   HJ p.image (base+544) Loop.code∧HJ p.image (base+660) tail ∧
   p.image.byteSize=15288+4*(children.length+tail.length)+p.extra.length:=by
 obtain ⟨rel,child,init,b,size⟩ :=
   Begin.linked h children (Strip.code ++ (Loop.code ++ tail)) rest d dec target
 obtain ⟨strip,loop⟩:=Fold91.split_code b
 change CodeAt p.image (Release.entry children+340+204) (Loop.code ++ tail) at loop
 rw [BitVec.add_assoc] at loop
 obtain ⟨ctl,last⟩:=Fold91.split_code loop
 refine ⟨rel,child,init,strip,ctl,?_,?_⟩
 · change CodeAt p.image (Release.entry children+544+116) tail at last
   rw [BitVec.add_assoc] at last
   exact last
 · rw [size,List.length_append,List.length_append,show Strip.code.length=51 from rfl,
    show Loop.code.length=29 from rfl]
   omega
def steps:=67+(1281+Loop.budget M_FTS 0)
def cycles:=202+1305+Loop.budget M_FTS 0
theorem cycle_account :
  Sr.UO.Retry.Lower.SFit2.layer 3+13622836+(cycles+1)=qGp ∧
  qGp+5567877961=CYCLE_LIMIT:=by
 constructor <;> decide
theorem room : Release.budget+(steps+1)≤CYCLE_LIMIT ∧
  Sr.UO.Retry.Lower.SFit2.layer 3+13622836+(cycles+1) < CYCLE_LIMIT:=by
 constructor <;> decide +kernel
theorem Simulation.cycles_le {imgs : Program→Image} (run : Simulation imgs)
  (hash : Hash) (input : Input Red.Sizes69 .sign) :
  (evalWithAnswerFn hash ((Top.sub69 layout69 imgs).run .sign input)).cycles≤qGp:=by
 obtain ⟨sk,msg⟩:=input
 refine le_of_eq_of_le (eval_run_cycles (Top.sub69 layout69 imgs) .sign (sk,msg) hash) ?_
 have cost:=((run sk msg).eval hash).1.2.2
 rwa [Nat.zero_add] at cost
theorem Simulation.ok {imgs : Program→Image} (run : Simulation imgs) :
  Top.ProgOkP layout69 imgs .sign:=by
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
 (init : HJ p.image (base+72) Begin.code)
 (hc : HJ p.image (base+544) Loop.code)
 (setup : HJ p.image (base+340) Strip.code)
 (miss : Loop.Miss p (base+544)) (attempt : Loop.Attempt p (base+544))
include h init hc setup miss attempt
theorem finish_run (sk : SecretKey) (msg : Message) (s : F7)
  (z : TreeOut × Sparse.Cache) (q) (ok : z.1.top=some q) (range : Loop.CacheRange z.2)
  (pos : s.pc=base+72) (ready : Ready p s sk msg ⟨q,z.2⟩) :
  SimRun p.image s (qGr sk msg z) steps (Loop.Post p.image cycles):=by
 rw [qGr,ok]
 refine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.SimRun.bind_flat
  (m₂ := 1281+Loop.budget M_FTS 0) (Begin.salt0_run h init pos ready) ?_
 rintro t x c ⟨last,first,rfl⟩ _
 obtain ⟨u,st,head⟩:=Strip.run h setup (last.trans (BitVec.add_assoc base 72 268)) first
 rw [BitVec.add_assoc] at head
 have tail:=Loop.loop_run hc miss attempt (top:=⟨q,z.2⟩) range (Nat.zero_add _) (by decide) head
 refine (SimRun.steps_then st tail).conseq le_rfl ?_
 rintro _ _ _ ⟨c',⟨done,cap⟩,_,rfl⟩ _
 exact ⟨done,by simp only [ExecCost.add,cycles];omega⟩
theorem qGC : qGE p base:=by
 intro sk msg t z n hn out q ok pos ready
 have fuel:=room.1
 refine (finish_run h init hc setup miss attempt sk msg t z q ok (Loop.Range.cache_range out) pos ready).halt (by omega) ?_
 rintro u o c ⟨⟨halt,service,status,out⟩,cap⟩ _
 refine ⟨halt,service,⟨?_,rfl,(Nat.add_le_add_left (Nat.add_le_add_right cap 1) _).trans_eq
   cycle_account.1⟩,⟨halt,service,status,out⟩,?_⟩
 · cases o <;> simp [status]
   exact out _ rfl
 · cases o <;> simp [status]
theorem qGF (embeddedAt : HJ p.image 0x5144 DpBoot.embedded) {imgs : Program→Image} (image : imgs .sign=p.image)
    (release : At p.image base) :
    Simulation imgs:=by
  intro sk msg
  let sub:=Top.sub69 layout69 imgs
  have pick : Sr.TopE.Select.Children p.image 0x3488 0xfa0000:=p.children_at h
  have tree:=Release.start_run h embeddedAt release (sub:=sub) rfl image pick sk msg
  have sim : ExecSim (qGv p.image 0)
      (execute p.image CYCLE_LIMIT (initialState sub .sign (sk,msg)))
      (Bud.signIdealS searchP (Bud.againU fullUP) sk msg):=by
    have fuel:=room.1
    refine tree CYCLE_LIMIT (by omega) (qGr sk msg) (qGv p.image 0) ?_
    rintro t z c ⟨⟨post,_,bound⟩,out⟩ used
    unfold Release.ResultAt at post
    cases top : z.1.top with
    | none =>
      rw [top] at post
      obtain ⟨halt,service,fail⟩:=post
      have left : 1≤CYCLE_LIMIT - c.steps:=by omega
      rw [← Nat.sub_add_cancel left,execute_halt _ halt service,qGr,top]
      refine ExecSim.pure ⟨⟨?_,rfl,?_⟩,⟨halt,service,fail,by simp⟩,?_⟩
      · simp [Execution.charge,fail]
      · rw [Nat.zero_add]
        exact (Nat.add_le_add_right bound 1).trans (by decide)
      · simp [Execution.charge,fail]
    | some q =>
      rw [top] at post
      have finish:=qGC h init hc setup miss attempt
      refine (finish sk msg t z c.steps used out q top post.1 post.2).conseq ?_
      rintro e o b n ⟨⟨output,blocks,cost⟩,done⟩
      exact ⟨⟨output,congrArg (c.blocks + ·) blocks,
        by rw [Nat.zero_add];exact (Nat.add_le_add_right bound _).trans cost⟩,done⟩
  rw [← image] at sim
  exact sim
theorem sign_ok (embeddedAt : HJ p.image 0x5144 DpBoot.embedded) {imgs : Program→Image} (image : imgs .sign=p.image)
  (release : At p.image base) :
  Top.ProgOkP layout69 imgs .sign:=by
 exact (qGF h init hc setup miss attempt embeddedAt image release).ok
end
theorem linked_attempt {p : Parts} (h : p.Fits) (children mid rest : List (BitVec 32))
  (len : mid.length=1473) (bodyEq : p.rest=children ++ body (Loop.tail mid rest))
  (d : BitVec 21) (dec : decodeInstruction p.stop=some (.base (.JAL .x0 d)))
  (target : 0x3484+signExtend21 d=Release.entry children) (placed : Release.entry children=0x43ac) :
  let base:=Release.entry children
  At p.image base∧HJ p.image 0x41d4 children ∧
  HJ p.image (base+72) Begin.code∧HJ p.image (base+340) Strip.code ∧
  HJ p.image (base+544) Loop.code∧Loop.At p.image (base+544) ∧
  HJ p.image (base+1404) mid∧HJ p.image (base+7296) rest ∧
  p.image.byteSize=21924+4*(children.length+rest.length)+p.extra.length:=by
 obtain ⟨entry,child,init,strip,loop,tail,size⟩ :=
  linked h children (Loop.tail mid rest) bodyEq d dec target
 have pos : Release.entry children+544+116=Release.entry children+660 :=
  BitVec.add_assoc _ 544 116
 rw [← pos] at tail
 obtain ⟨atLoop,m,r⟩:=Loop.linked len tail
  (by have r:=CodeAt.sub ((p.link h).lower.search.body) 6 18 (by decide);exact r)
  (by rw [placed];rfl)
 rw [BitVec.add_assoc] at m r
 refine ⟨entry,child,init,strip,loop,atLoop,m,r,?_⟩
 rw [size]
 simp only [Loop.tail,List.length_append,len,show Loop.Gate.code.length=74 from rfl,
  show Loop.Fields.start.length=84 from rfl,show Loop.Short.code.length=28 from rfl]
 omega
section
variable {p : Parts} (h : p.Fits) (children mid rest : List (BitVec 32))
 (len : mid.length=1473) (bodyEq : p.rest=children ++ body (Loop.tail mid rest))
 (d : BitVec 21) (dec : decodeInstruction p.stop=some (.base (.JAL .x0 d)))
 (target : 0x3484+signExtend21 d=Release.entry children)
 {imgs : Program→Image} (image : imgs .sign=p.image)
 (fresh : Loop.Fresh p (Release.entry children+544))
 (placed : Release.entry children=0x43ac)
include h len bodyEq dec target image fresh placed
theorem qGx (embeddedAt : HJ p.image 0x5144 DpBoot.embedded) : Simulation imgs:=by
 obtain ⟨entry,_,init,strip,loop,atLoop,_⟩:=linked_attempt h children mid rest len bodyEq d dec target placed
 exact qGF h init loop strip (Loop.Gate.miss h atLoop.gate)
  (Loop.attempt_of_fresh h atLoop (by rw [placed];rfl) fresh) embeddedAt image entry
end
section
variable {p : Parts} (h : p.Fits) (children trees rest : List (BitVec 32))
 (len : trees.length=1393)
 (bodyEq : p.rest=children ++ body (Loop.tail (Loop.Resume.code ++ trees) rest))
 (d : BitVec 21) (dec : decodeInstruction p.stop=some (.base (.JAL .x0 d)))
 (target : 0x3484+signExtend21 d=Release.entry children)
 {imgs : Program→Image} (image : imgs .sign=p.image)
 (work : HJ p.image (Release.entry children+1724) trees →
  HJ p.image (Release.entry children+7296) rest →
  Loop.Resume.Trees p (Release.entry children+544)∧HJ p.image 0x5144 DpBoot.embedded)
 (placed : Release.entry children=0x43ac)
include h len bodyEq dec target image work placed
theorem qGy : Simulation imgs:=by
 have size : (Loop.Resume.code ++ trees).length=1473:=by
  rw [List.length_append,len,show Loop.Resume.code.length=80 from rfl]
 obtain ⟨_,_,_,_,_,_,mid,tail,_⟩:=linked_attempt h children _ rest size bodyEq d dec target placed
 have addr : Release.entry children+544+860=Release.entry children+1404:=BitVec.add_assoc _ 544 860
 rw [← addr] at mid
 obtain ⟨resAt,start⟩:=Loop.Resume.linked mid
 rw [BitVec.add_assoc] at start
 obtain ⟨treesRun,embeddedAt⟩:=work start tail
 exact qGx h children _ rest size bodyEq d dec target image
  (Loop.Resume.fresh_of_trees h resAt treesRun) placed embeddedAt
end
section
variable {p : Parts} (h : p.Fits) (pref trees rest : List (BitVec 32))
 (hp : pref.length=118) (len : trees.length=1393)
 (bodyEq : p.rest=pref ++ body (Loop.tail (Loop.Resume.code ++ trees) rest))
 (stop : p.stop=0x7290006f) {imgs : Program→Image} (image : imgs .sign=p.image)
 (work : HJ p.image (0x43ac+1724) trees→HJ p.image (0x43ac+7296) rest →
  Loop.Resume.Trees p (0x43ac+544)∧HJ p.image 0x5144 DpBoot.embedded)
include h hp len bodyEq stop image work
theorem qGt : Simulation imgs:=by
 have entry : Release.entry pref=0x43ac:=by
  rw [Release.entry,Fold91.next,hp]
  rfl
 exact qGy h pref trees rest len bodyEq 0xf28 (by rw [stop];rfl)
  (by rw [entry];rfl) image (by rw [entry];exact work) entry
end
def BGapE (g : List (BitVec 32)) : Prop :=
 (g.drop 221).take 30=Lz.bR1∧(g.drop 293).take 16=Lz.bR2
def parts (hole1 hole2 pref gap tail : List (BitVec 32)) (fOpen : List (BitVec 32):=[]) : Parts :=
 ⟨[19],(fOpen ++ List.replicate 52 19).take 52,0x62d0106f,0x24d0106f,0x7290006f,hole1,hole2,Loop.Row.exit,
  pref ++ body (Loop.tail (Loop.Resume.code ++ (Loop.Row.body ++ gap)) tail),[]⟩
theorem qGz (hole1 hole2 pref gap tail : List (BitVec 32)) (fOpen : List (BitVec 32):=[]) :
  Loop.Row.Layout (parts hole1 hole2 pref gap tail fOpen) :=
 ⟨rfl,rfl,rfl,rfl⟩
variable {hole1 hole2 pref gap tail fOpen : List (BitVec 32)}
theorem qGq (hp : pref.length=118) (len : gap.length=781) :
  (parts hole1 hole2 pref gap tail fOpen).rest.length=1942+tail.length:=by
 simp only [parts,body,Loop.tail,
  List.length_append,Loop.Row.body_length,hp,len,
  show Release.code.length=18 from rfl,show Begin.code.length=67 from rfl,
  show Strip.code.length=51 from rfl,show Loop.code.length=29 from rfl,
  show Loop.Gate.code.length=74 from rfl,show Loop.Fields.start.length=84 from rfl,
  show Loop.Short.code.length=28 from rfl,show Loop.Resume.code.length=80 from rfl]
 omega
theorem qGS (hp : pref.length=118) (len : gap.length=781) (h : (gap.drop 221).take 30=Lz.bR1) :
  ((parts hole1 hole2 pref gap tail fOpen).rest.drop 1382).take 30=Lz.bR1:=by
 have e : (parts hole1 hole2 pref gap tail fOpen).rest.drop 1161=gap ++ tail:=by
  simp only [parts,body,Loop.tail,← List.append_assoc]
  rw [List.drop_append_of_le_length (by
   simp only [List.length_append,hp,Loop.Row.body_length,
    show Release.code.length=18 from rfl,show Begin.code.length=67 from rfl,
    show Strip.code.length=51 from rfl,show Loop.code.length=29 from rfl,
    show Loop.Gate.code.length=74 from rfl,show Loop.Fields.start.length=84 from rfl,
    show Loop.Short.code.length=28 from rfl,show Loop.Resume.code.length=80 from rfl];omega)]
  have hl : (pref ++ Release.code ++ Begin.code ++ Strip.code ++ Loop.code ++ Loop.Gate.code ++
    Loop.Fields.start ++ Loop.Short.code ++ Loop.Resume.code ++ Loop.Row.body).length=1161:=by
   simp only [List.length_append,hp,Loop.Row.body_length,
    show Release.code.length=18 from rfl,show Begin.code.length=67 from rfl,
    show Strip.code.length=51 from rfl,show Loop.code.length=29 from rfl,
    show Loop.Gate.code.length=74 from rfl,show Loop.Fields.start.length=84 from rfl,
    show Loop.Short.code.length=28 from rfl,show Loop.Resume.code.length=80 from rfl]
  rw [List.drop_left' hl]
 rw [show 1382=1161+221 from rfl,← List.drop_drop,e,List.drop_append_of_le_length (by omega),
  List.take_append_of_le_length (by simp only [List.length_drop];omega)]
 exact h
theorem qGT (hp : pref.length=118) (len : gap.length=781) (h : (gap.drop 293).take 16=Lz.bR2) :
  ((parts hole1 hole2 pref gap tail fOpen).rest.drop 1454).take 16=Lz.bR2:=by
 have e : (parts hole1 hole2 pref gap tail fOpen).rest.drop 1161=gap ++ tail:=by
  simp only [parts,body,Loop.tail,← List.append_assoc]
  rw [List.drop_append_of_le_length (by
   simp only [List.length_append,hp,Loop.Row.body_length,
    show Release.code.length=18 from rfl,show Begin.code.length=67 from rfl,
    show Strip.code.length=51 from rfl,show Loop.code.length=29 from rfl,
    show Loop.Gate.code.length=74 from rfl,show Loop.Fields.start.length=84 from rfl,
    show Loop.Short.code.length=28 from rfl,show Loop.Resume.code.length=80 from rfl];omega)]
  have hl : (pref ++ Release.code ++ Begin.code ++ Strip.code ++ Loop.code ++ Loop.Gate.code ++
    Loop.Fields.start ++ Loop.Short.code ++ Loop.Resume.code ++ Loop.Row.body).length=1161:=by
   simp only [List.length_append,hp,Loop.Row.body_length,
    show Release.code.length=18 from rfl,show Begin.code.length=67 from rfl,
    show Strip.code.length=51 from rfl,show Loop.code.length=29 from rfl,
    show Loop.Gate.code.length=74 from rfl,show Loop.Fields.start.length=84 from rfl,
    show Loop.Short.code.length=28 from rfl,show Loop.Resume.code.length=80 from rfl]
  rw [List.drop_left' hl]
 rw [show 1454=1161+293 from rfl,← List.drop_drop,e,List.drop_append_of_le_length (by omega),
  List.take_append_of_le_length (by simp only [List.length_drop];omega)]
 exact h
theorem parts_fit (hh1 : hole1.length=190) (hh2 : hole2.length=261)
  (hp : pref.length=118) (len : gap.length=781) (limit : tail.length=0)
  (disp : (hole2.drop 14).take 3=Sr.UO.Retry.Lower.dispCode')
  (bgp : BGapE gap) :
  (parts hole1 hole2 pref gap tail fOpen).Fits:=by
 refine ⟨by simp only [parts,List.length_cons,List.length_nil,List.length_take,
  List.length_append,List.length_replicate];omega,
  hh1,hh2,Nat.zero_le _,rfl,?_,
  by rw [qGq hp len,limit],rfl,disp,qGS hp len bgp.1,qGT hp len bgp.2⟩
 rw [qGq hp len]
 change 142308+4*(1942+tail.length)+0 < MAX_PROGRAM_BYTES
 unfold MAX_PROGRAM_BYTES
 omega
theorem parts_size (hh1 : hole1.length=190) (hh2 : hole2.length=261)
  (hp : pref.length=118) (len : gap.length=781) (limit : tail.length=0)
  (disp : (hole2.drop 14).take 3=Sr.UO.Retry.Lower.dispCode')
  (bgp : BGapE gap) :
  (parts hole1 hole2 pref gap tail fOpen).image.byteSize=22396+4*tail.length:=by
 rw [Parts.byteSize _ (parts_fit hh1 hh2 hp len limit disp bgp),qGq hp len]
 change 14628+4*(1942+tail.length)+0=_
 omega
theorem parts_batch_at (fit : (parts hole1 hole2 pref gap tail fOpen).Fits) (hf : fOpen.length≤52) :
  HJ (parts hole1 hole2 pref gap tail fOpen).image 0x1c48 fOpen:=by
 have hb : (parts hole1 hole2 pref gap tail fOpen).body.length < 2 ^ 32:=by
  have cap:=((parts hole1 hole2 pref gap tail fOpen).runtime_valid fit).1
  rw [(parts hole1 hole2 pref gap tail fOpen).image_eq,Link.convert_byteSize] at cap
  unfold MAX_PROGRAM_BYTES at cap
  omega
 have hm:=Link.fallback_length (parts hole1 hole2 pref gap tail fOpen).scan (parts hole1 hole2 pref gap tail fOpen).batch fit.space
 have hc : HJ (parts hole1 hole2 pref gap tail fOpen).runtime
   (Link.fallbackRoot Sr.UO.offerPre (parts hole1 hole2 pref gap tail fOpen).scan+268#64)
   (parts hole1 hole2 pref gap tail fOpen).batch:=by
  rw [(parts hole1 hole2 pref gap tail fOpen).image_eq]
  refine (Link.fallback_code Sr.UO.offerPre _ _
   (parts hole1 hole2 pref gap tail fOpen).scan (parts hole1 hole2 pref gap tail fOpen).batch fit.space ?_).2.2.2.2.1
  rw [← Link.wots_length Sr.UO.offerPre _ _ hm]
  exact hb
 change CodeAt _ 0x1c48 _ at hc
 have hl : ((parts hole1 hole2 pref gap tail fOpen).batch).length≤52:=by
  change ((fOpen ++ List.replicate 52 19).take 52).length≤52
  exact List.length_take_le _ _
 have hc':=(parts hole1 hole2 pref gap tail fOpen).lift_at hc (by
  change DpBoot.clear 7240 _=true
  simp only [DpBoot.clear,DpBoot.holes,List.all_cons,List.all_nil,Bool.and_true,
   Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  omega)
 have sub:=CodeAt.sub hc' 0 fOpen.length (by
  change 0+fOpen.length≤((fOpen ++ List.replicate 52 19).take 52).length
  simp only [List.length_take,List.length_append,List.length_replicate];omega)
 have e : (((fOpen ++ List.replicate 52 19).take 52).drop 0).take fOpen.length=fOpen:=by
  rw [List.drop_zero,List.take_take,Nat.min_eq_left hf,List.take_left' rfl]
 change CodeAt _ 0x1c48 ((((fOpen ++ List.replicate 52 19).take 52).drop 0).take fOpen.length) at sub
 rw [e] at sub
 exact sub
section
variable (hh1 : hole1.length=190) (hh2 : hole2.length=261)
 (hp : pref.length=118) (len : gap.length=781) (limit : tail.length=0)
 (disp : (hole2.drop 14).take 3=Sr.UO.Retry.Lower.dispCode')
 (bgp : BGapE gap)
 {imgs : Program→Image} (image : imgs .sign=(parts hole1 hole2 pref gap tail fOpen).image)
 (work : let p:=parts hole1 hole2 pref gap tail fOpen
  (∀ k,Loop.Row.At p k)→HJ p.image 0x4170 (Loop.Carry.stub 0) →
  HJ p.image 0x4dec Loop.Carry.commonCode →
  HJ p.image 0x4178 [Starts.toFtsCtrlWord] →
  HJ p.image 0x4f28 Loop.Row.hlpHeader' →
  HJ p.image 0x5114 Loop.Row.scanRankCode →
  HJ p.image 0x53f8 gap→HJ p.image 0x602c tail→Loop.Resume.Trees p 0x45cc)
include hh1 hh2 hp len limit disp bgp image work
theorem qGB : Simulation imgs:=by
 have fit : (parts hole1 hole2 pref gap tail fOpen).Fits:=parts_fit hh1 hh2 hp len limit disp bgp
 refine qGt fit pref (Loop.Row.body ++ gap) tail hp ?_ rfl rfl image ?_
 · rw [List.length_append,Loop.Row.body_length,len]
 intro rows post
 obtain ⟨hc,last⟩:=Fold91.split_code rows
 rw [Fold91.next,Loop.Row.body_length] at last
 obtain ⟨placed,cs0,cc,tf⟩:=Loop.Row.linked fit (qGz hole1 hole2 pref gap tail fOpen) hc
 have hdr:=Loop.Row.hlpHeader_at hc
 obtain ⟨scan,embedded⟩:=Loop.Row.scan_and_embedded_at hc
 exact ⟨work placed cs0 cc tf hdr scan last post,embedded⟩
end
section
variable (hh1 : hole1.length=190) (hh2 : hole2.length=261)
 (hp : pref.length=118) (len : gap.length=781) (limit : tail.length=0)
 (disp : (hole2.drop 14).take 3=Sr.UO.Retry.Lower.dispCode')
 (bgp : BGapE gap)
 {imgs : Program→Image} (image : imgs .sign=(parts hole1 hole2 pref gap tail fOpen).image)
 (work : let p:=parts hole1 hole2 pref gap tail fOpen
  HJ p.image 0x4f28 Loop.Row.hlpHeader' →
  HJ p.image 0x5114 Loop.Row.scanRankCode →
  HJ p.image 0x53f8 gap→HJ p.image 0x602c tail→Loop.Row.Suffix p)
include hh1 hh2 hp len limit disp bgp image work
theorem simulate_of_suffix : Simulation imgs:=by
 refine qGB hh1 hh2 hp len limit disp bgp image ?_
 intro p hc cs0 cc tf hdr scan front back
 have fit : (parts hole1 hole2 pref gap tail fOpen).Fits:=parts_fit hh1 hh2 hp len limit disp bgp
 exact @Loop.Row.trees (parts hole1 hole2 pref gap tail fOpen) fit (qGz hole1 hole2 pref gap tail fOpen) hc cs0 cc tf
  (Loop.Row.finish_of_suffix fit (work hdr scan front back))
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
structure Retained (p : Parts) (gd : GoodDigest) (sk : SecretKey) (msg : Message) (top : Scheme.Top)
  (x : BitVec 256) (fuel i j : Nat) (c : PrefixCache)
  (w2 w1 w0 : Selected) (a2 a1 a0 : Active) (t : F7) : Prop where
 saved : Resume.Saved p t sk msg top x fuel i j gd.pos
 pending : Resume.Pending t j c
 digest : DigMem t gd
 two : Held 2 gd w2 a2 t (t.getMem (Carry.slot 2))
 one : Held 1 gd w1 a1 t (t.getMem (Carry.slot 1))
 zero : Held 0 gd w0 a0 t (t.getMem (Carry.slot 0))
 carry : t.getMem 0x1a038=w (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2
variable {p : Parts} {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
 {fuel i j : Nat} {gd : GoodDigest} {c : PrefixCache} {w2 w1 w0 : Selected} {a2 a1 a0 : Active}
 {s t : F7} {o : FtsSignP.OwnerOut}
def Stable (s t : F7) := ∀ q : Word,
 q.toNat < 80∨(0x10000≤q.toNat∧q.toNat < 0x40000) ∨
  (0x100000≤q.toNat∧q.toNat < 0x700000) ∨
  (0xb80000≤q.toNat∧q.toNat < 0xeda000)∨0xfa0000≤q.toNat →
   t.getMem q=s.getMem q
theorem Retained.keep (fit : p.Fits)
   (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s)
   (keep : Stable s t) (dig : DigMem t gd) :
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
   (ready : FtsSignP.Ready s t gd o) :
   Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t:=by
 refine Retained.keep fit ⟨input.saved,input.pending,input.digest,input.two,input.one,input.zero,input.carry⟩
   ?_ (FtsSignP.dig_frame ready.frame ?_ input.digest)
 · intro q hq
   apply ready.frame
   simp [FtsSignP.rdR,slotA]
   omega
 · intro n lo mid hi
   simp [FtsSignP.rdR,slotA]
   omega
theorem qGn {a : Nat} {xs ys : List Byte} (h : DataAt (xs ++ ys) a t)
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
theorem qGG (fit : p.Fits) (data : DataAt p.runtime.data (dataBase p.runtime) t)
   {u : Nat} (hu : u=4∨u=5∨u=6) : DataAt (fTable u) (fAddr u) t:=by
 let extra:=p.extra ++ Sr.UO.Retry.Lower.books
 obtain ⟨le,al⟩:=p.data_fit fit
 obtain ⟨_,_,_,pos,eq⟩:=Link.linked (Link.conversions p.body) extra le al
 have all : DataAt fTables RO_SEARCH_F t:=by
   refine qGn (ys:=signDataSections.flatMap Prod.snd) ?_ (by rw [fTables_length])
   exact loaded_suffix (n:=74624+extra.length) data ((Nat.add_assoc _ _ _).symm.trans pos)
    (by change extra.length%16=0 at al;omega) eq
 have len (k : Nat) : (fTable k).length%8=0:=by rw [fTable_length];omega
 have l4:=fTable_length 4
 have l5:=fTable_length 5
 unfold fTables at all
 have mid : DataAt (fTable 5 ++ fTable 6) (fAddr 5) t :=
   loaded_suffix all (n:=(fTable 4).length) (by rw [l4];rfl) (len _) List.drop_left
 rcases hu with rfl | rfl | rfl
 · exact qGn all (len _)
 · exact qGn mid (len _)
 · exact loaded_suffix mid (n:=(fTable 5).length) (by rw [l5];rfl) (len _) List.drop_left
theorem qGD (fit : p.Fits)
   (old : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
   (out : FtsSignP.Ready s t gd o) :
   DataAt (fTable gd.pos.uLog) (fAddr gd.pos.uLog) t ∧
   Sr.UO.Guard.Describes gd.pos.uLog 0 (ftsShape gd.pos.uLog) ∧
   (∀ d < 3,(gd.ch.digits 0).getD d 0≤CodeW.cap 0 d ∧
    t.getMem (0x1240+w (8*d))=w ((gd.ch.digits 0).getD d 0)) ∧
   (∀ i < fTips gd.pos.uLog,NodeAt t (w (0xc0000+64*i)) (o.1.getD i 0).1 ∧
    NodeAt t (w (0xc0020+64*i)) (o.1.getD i 0).2):=by
 have u:=FtsSignP.uLog_mem gd.pos
 refine ⟨qGG fit old.saved.inp.1 u,Sr.UO.Guard.describes_fts (by omega),?_,?_⟩
 · intro d hd
   have caps:=owner_caps gd 0 (gd.owner 0) (by decide)
   have len : d < (ownerDigits gd 0 (gd.owner 0)).length:=by
    rw [caps.1]
    exact lt_of_lt_of_le hd (show 3≤4 by decide)
   exact ⟨caps.2.2 d len,out.digits d len⟩
 · intro i hi
   have h:=out.tops i (by rw [out.length];exact hi)
   rw [show 0xc0000+64*i+32=0xc0020+64*i by omega] at h
   exact h
def after (sk : SecretKey) (top : Scheme.Top) (x : BitVec 256) (i : Nat)
  (gd : GoodDigest) (c : PrefixCache) (w2 w1 w0 : Selected) (a2 a1 a0 : Active)
  (o : FtsSignP.OwnerOut) : OracleComp HashSpec Outcome:=do
 let cr:=(auth0Strip 0 (sibling gd.pos 0 w0.pair)).2
 let k:=gd.pos.uLog+3
 let ctx:=ftsCtx gd.pos.nat o.1 (gd.ch.digits 0)
 let r ← fullUP (upCtx ctx k 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
  (accU (skipOK 0) 0 cr) (ftsShape gd.pos.uLog) k
 let some (f,d0) ← askFts gd (r.map fun v =>
   (openFts gd v.1 o.2.1 o.2.2,(decodeHWotsTarget 0 cr v.2).getD []))
  | return .inl (c.mark gd.pos 0)
 let o3 ← signTopM (skSeedOf sk) top gd.pos w2.word
 let os:=[openLayer gd.pos 0 w0 a0 d0,openLayer gd.pos 1 w1 a1 w0.word,
  openLayer gd.pos 2 w2 a2 w1.word,o3]
 return .inr (encodeSig (mkSig (saltAt (saltSeed x) i) gd.pos f fun k => os.getD k o3))
theorem qGW : last sk top x i gd c w2 w1 w0 a2 a1 a0 =
  ftsRoundsM (skSeedOf sk) gd ROUNDS [] >>= after sk top x i gd c w2 w1 w0 a2 a1 a0:=by
 rw [last,fts_again]
 simp only [ftsOfferU,bind_assoc]
 refine bind_congr fun ⟨tops,g,eds⟩ => ?_
 simp only [after,pure_bind]
 rfl
structure SearchReady (gd : GoodDigest) (o : FtsSignP.OwnerOut) (t : F7) : Prop where
 pc : t.pc=0x2bf4
 stack : t.getReg .x2=0xfa0000
 desc : Sr.UO.Guard.Grid.Descriptors gd.pos.uLog t
 tree : Sr.Packed.TreeAt (Sr.UO.Guard.Grid.plan gd.pos.uLog) t (ftsShape gd.pos.uLog) 1
  (PSt.init (ftsShape gd.pos.uLog))
 digits : ∀ d < 3,(gd.ch.digits 0).getD d 0≤CodeW.cap 0 d ∧
  t.getMem (0x1240+w (8*d))=w ((gd.ch.digits 0).getD d 0)
 tops : TopsAt t 0xc0000 o.1
 length : o.1.length=fTips gd.pos.uLog
 guard : NodeAt t (w (slotA 0)) o.2.1
 size : o.2.2.length=43
 edges : ∀ i < 43,NodeAt t (w (slotA (4+i))) (o.2.2.getD i 0)
 rows : ∀ d < gd.pos.uLog+4, ∀ z < 2^d,Sr.UO.Guard.Grid.Row t gd.pos.uLog d z
 clear : ∀ k < 49152,t.getMem (w (0x9e0000+8*k))=0
theorem guard_blocks (fit : p.Fits) :
  Sr.UO.Guard.Blocks p.image:=by
 have bound : 1816+p.tail.length < 2^32:=by
  have:=fit.limit
  unfold MAX_PROGRAM_BYTES at this
  rw [p.length];omega
 obtain ⟨_,_,_,_,blocks,_,_,_,_,_⟩:=Sr.UO.Retry.Lower.linked p.scan p.batch Starts.bootJump
  p.fail p.win p.hole1 p.hole2 p.tail p.extra fit.space fit.h1 fit.h2 bound
 exact p.lift_guard blocks
structure WalkReady (gd : GoodDigest) (o : FtsSignP.OwnerOut) (t : F7) : Prop where
 pc : t.pc=0x26fc
 here : Sr.Packed.Here t 1
 desc : Sr.UO.Guard.Grid.Descriptors gd.pos.uLog t
 tree : Sr.Packed.TreeAt (Sr.UO.Guard.Grid.plan gd.pos.uLog) t (ftsShape gd.pos.uLog) 1
  (PSt.init (ftsShape gd.pos.uLog))
 args : ∀ d < 3,Sr.UO.Guard.Grid.Walk.Input t gd.pos.nat d (gd.ch.digits 0)
 tops : TopsAt t 0xc0000 o.1
 length : o.1.length=fTips gd.pos.uLog
 guard : NodeAt t (w (slotA 0)) o.2.1
 size : o.2.2.length=43
 edges : ∀ i < 43,NodeAt t (w (slotA (4+i))) (o.2.2.getD i 0)
theorem WalkReady.env (ready : WalkReady gd o t) :
  Sr.UO.Guard.Grid.Walk.Env t gd.pos.uLog gd.pos.nat o.1 (gd.ch.digits 0):=by
 have lg:=FtsSignP.uLog_mem gd.pos
 exact ⟨by omega,by omega,ready.desc,ready.args,ready.tops,ready.length⟩
open Sr.UO.Guard.Grid in
theorem qGo (fit : p.Fits) (hc : Sr.UO.Guard.Grid.Walk.At p.image)
   (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
   (out : SearchReady gd o t) :
   ∃ v,Steps p.image t 10 10 v∧GR [(0xf90078,0xf90080)] t v ∧
     Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 v∧WalkReady gd o v:=by
 obtain ⟨v,run,pc,fixed,here,frame⟩:=Walk.enter_run hc out.pc
 have u:=FtsSignP.uLog_mem gd.pos
 have hu : 4≤gd.pos.uLog:=by omega
 have hv : gd.pos.uLog≤6:=by omega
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
     NodeAt t (w n) y→NodeAt v (w n) y :=
   FtsSignP.node_frame frame (by omega) (by simp;omega)
 have dg:=FtsSignP.dig_frame frame (by intro n h1 h2 h3;simp;omega) input.digest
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
   have lim : o.1.length≤512:=by
     rw [out.length,fTips]
     rcases u with h|h|h <;> rw [h] <;> decide
   exact ⟨node (by omega) (out.tops k hk).1,node (by omega) (out.tops k hk).2⟩
open Sr.UO.Guard.Grid in
theorem walk_entry (fit : p.Fits) (hc : Sr.UO.Guard.Grid.Walk.At p.image)
  (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
  (out : SearchReady gd o t) :
  ∃ v,Steps p.image t 10 10 v ∧
   Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 v∧WalkReady gd o v:=by
 obtain ⟨v,run,_,st,ready⟩:=qGo fit hc input out
 exact ⟨v,run,st,ready⟩
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000
def pad (n : Nat) (xs : List (BitVec 32)):=xs ++ List.replicate (n - xs.length) 19
theorem qGl {n : Nat} {xs : List (BitVec 32)} (h : xs.length≤n) :
  (pad n xs).length=n:=by
 rw [pad,List.length_append,List.length_replicate]
 omega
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
theorem qGK {im : Image} {pc : Word} {s : F7} {l : Nat}
    (hc : HJ im pc putRem) (hp : s.pc=pc) (hl : l < 4)
    (ptr : s.getReg .x8=remSlot l) :
    ∃ t,Steps im s 2 2 t∧t.pc=pc+8 ∧
      t.getMem (remSlot l)=s.getReg .x10∧t.getMem (remSlot l+8#64)=s.getReg .x11 ∧
      (∀ a,a≠remSlot l→a≠remSlot l+8#64→t.getMem a=s.getMem a) ∧
      ∀ r,t.getReg r=s.getReg r:=by
  have ok : accessValid (s.getReg .x8) 8=true∧accessValid (s.getReg .x8+8) 8=true:=by
    rw [ptr]
    interval_cases l <;> decide
  refine ⟨_,symRun_reloc putRemBlock rfl hc s hp (by
    simp only [Result.obligs,putRemBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BitVec.add_zero]
    exact ok.symm),bv_reloc_pc0 pc 8,?_,?_,?_,?_⟩
  · have ne : remSlot l≠remSlot l+8#64:=by interval_cases l <;> decide
    simp [SymState.toState_getMem,putRemBlock.res,memEval,Addr.eval,E.eval,ptr,ne]
  · simp [SymState.toState_getMem,putRemBlock.res,memEval,Addr.eval,E.eval,ptr]
  · intro a ha hb
    simp [SymState.toState_getMem,putRemBlock.res,memEval,Addr.eval,E.eval,ptr,ha,hb]
  · intro r
    cases r <;> rfl
theorem rem_run {im : Image} {pc : Word} {s : F7} {l : Nat} {o : LayerOut}
  (hc : HJ im 0x2980 carryCode) (hs : HJ im pc putRem) (hl : l < 4)
  (hp : s.pc=0x2980) (ra : s.getReg .x1 &&& ~~~1#64=pc)
  (ptr : s.getReg .x8=remSlot l) (node : NodeRegs s .x10 .x11 .x12 (o.path.getD 0 0))
  (d : s.getReg .x13=w (htCarryT l)) :
  ∃ t k c,k≤514∧c≤514∧Steps im s k c t∧t.pc=pc+8 ∧
   W2At t (ADDR_CARRY+w (16*(l+1))) (auth0Strip l (o.path.getD 0 0)).1 ∧
   t.getReg .x12=w (auth0Strip l (o.path.getD 0 0)).2∧RegsPreserved callerClob s t ∧
   ∀ a,a≠remSlot l→a≠remSlot l+8#64→t.getMem a=s.getMem a:=by
 obtain ⟨v,k,c,bk,bc,call,ret,lo,hi,bit⟩ :=
  carry_run hc s _ l hl hp node.1 node.2.1 node.2.2 d
 obtain ⟨t,save,pt,x,y,mem,regs⟩:=qGK hs (ret.1.trans ra) hl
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
 {fuel i j : Nat} {gd : GoodDigest} {c : PrefixCache} {w2 w1 w0 : Selected} {a2 a1 a0 : Active}
 {s t : F7} {o : FtsSignP.OwnerOut}
open Sr.UO.Guard.Grid in
theorem WalkReady.first {im : Image} {m n : Nat} {l r : Tr}
  (ready : WalkReady gd o t) (hc : Route.At im) (hw : Walk.At im) (blocks : Sr.UO.Guard.Blocks im)
  (eq : ftsShape gd.pos.uLog = .join m n l r) :
  let u:=gd.pos.uLog
  let ctx:=Route.context u gd.pos.nat o.1 (gd.ch.digits 0) (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)
  let h:=Route.initial l r
  SimRun im t (fillP m (nextP ctx l (u+2) 0) (nextP ctx r (u+2) 1) (l.cap+r.cap) h)
   (Route.fillCost u l r h) fun v y k =>
    k.cycles+SFit.sortBelow false (ftsShape u)+1999728≤Sr.Wk.listBudget u ∧
    k.blocks≤(ftsShape u).lazyHard ftsWeight (u+3) ∧
    ∃ fee≤Route.fillCost u l r h,Route.RootResult u m n l r t h v y fee k.blocks:=by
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
 hit : ∀ s : F7,s.pc=hitPC→s.getReg .x3=0x2948 →
  Steps im s 2 2 (s.setPC 0x2948)
 lost : ∀ s : F7,s.pc=failPC→s.getReg .x3=0x2948 →
  Steps im s 2 2 (s.setPC 0x293c)
 more : ∀ s : F7,s.pc=u1P 44→s.getReg .x3=0x2948 →
  Steps im s 1 1 (s.setPC 0x26fc)
def parentF (gd : GoodDigest) (cr : Nat) : Up :=
 ⟨0,htTree 0 gd.pos.nat,gd.pos.leafAt 0,cr,RO_META⟩
def query (gd : GoodDigest) (o : FtsSignP.OwnerOut) (cr : Nat) :=
 let u:=gd.pos.uLog
 fullUP (Route.context u gd.pos.nat o.1 (gd.ch.digits 0) (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
  (accU (skipOK 0) 0 cr) (ftsShape u) (u+3)
abbrev Answer:=Option ((VT × VT) × BitVec 256)
def chosen (a b : PSt) (x y : Nat) (ans : BitVec 256) : Answer :=
 if a.twins || b.twins then none else some ((a.pick x,b.pick y),ans)
structure Candidate (u : Nat) (s : F7) (a b : PSt) (x y : Nat) : Prop where
 pc : s.pc=0x41d4
 sp : s.getReg .x2=0xf90000
 desc : Descriptors u s
 rows : ∃ m n l r,ftsShape u = .join m n l r ∧
  Route.StateAt u s l 2 a∧Route.StateAt u s r 3 b ∧
  Even l a∧Even r b∧Indexed a∧Indexed b
 left : x < a.es.length
 right : y < b.es.length
 xl : s.getReg .x24=w (x+1)
 xr : s.getReg .x25=w (y+1)
def searchWrites : List (Nat × Nat) :=
 [(0x1000,0x1060),(0x1260,0x1310),(0x4900,0x49b8),(0x40000,0x50000),
  (0x700000,0xb40000),(0xf80000,0xfa0000)]
def SearchSpec (im : Image) : Prop :=
 Reader im→Walk.At im→Route.At im→Guard.Blocks im →
 ∀ {gd o s cr},WalkReady gd o s→cr < htCarryT 0→OfferFix (parentF gd cr) s →
  ub s 112=w (mTop 4)→ub s 120=w SKIP_K →
  SimRun im s (query gd o cr) 300000000 fun t z c =>
   c.cycles+SFit.sortBelow false (ftsShape gd.pos.uLog)≤300000000 ∧
   GR searchWrites s t ∧
   ((t.pc=0x29e4∧z=none) ∨ ∃ a b x y ans,
    Candidate gd.pos.uLog t a b x y∧z=chosen a b x y ans ∧
    WDigs t ((decodeHWotsTarget 0 cr ans).getD []) (htL 0))
def twinWrites : List (Nat × Nat) :=
 [(0x50000,0x78000),(0x700000,0xb40000),(0xeda000,0xfa0000)]
def TwinsSpec (im : Image) : Prop :=
 HJ im 0x3560 CODE_sort →
 ∀ {u s a b x y},4≤u→u≤6→Candidate u s a b x y →
  ∃ t k c,k≤c∧c≤SFit.sortBelow false (ftsShape u)+20000000 ∧
   Steps im s k c t∧GR twinWrites s t ∧
   if a.twins || b.twins then t.pc=0x29e4 else
    t.pc=0x28d8∧VTAt t 0x60000 (a.pick x) 2∧VTAt t 0x60000 (b.pick y) 3 ∧
    MidAt t (a.pick x) (u+2) 2∧MidAt t (b.pick y) (u+2) 3
def ReadSpec (im : Image) : Prop :=
 ∀ {s : F7} {gd : GoodDigest} {q : VT × VT} {g es ds},
  s.pc=0x28d8→DigMem s gd→PairFAt s 0x60000 gd.pos.uLog q →
  SimRun im s (askFts gd (some (openFts gd q g es,ds))) 1000 fun t y c =>
   c.cycles≤1000∧t.pc=0x1c48∧y=some (openFts gd q g es,ds) ∧
   GR [(0x1000,0x1060),(0x4900,0x49b8)] s t
def fWrites : List (Nat × Nat) :=
 [(slotA 1,slotA 4),(mnodeA 0,mnodeA 6),(0x1a40,0x1a48)]
def FOpenSpec (im : Image) : Prop :=
 ∀ {s : F7} {gd : GoodDigest} {q : VT × VT} {g es},
  s.pc=0x1c48→DigMem s gd→PairFAt s 0x60000 gd.pos.uLog q →
  NodeAt s (w (slotA 0)) g→(∀ i < 43,NodeAt s (w (slotA (4+i))) (es.getD i 0)) →
  ∃ t k c,k≤100000∧c≤100000∧Steps im s k c t∧t.pc=0x319c ∧
   GR fWrites s t∧FtsInMem t gd (openFts gd q g es)
def topLayer (p : HTPos) (top : Scheme.Top) (ds : List Nat) : LayerOut :=
 let lf:=p.leafAt 3
 let path:=authPath 3 lf top.pair
 ⟨0,path.2,(List.range (htL 3)).map fun c =>
  Sparse.read (top.cache.getD lf []) c (htWidth 3 c - 1 - ds.getD c 0),path.1,(0,0)⟩
def layers (p : HTPos) (top : Scheme.Top) (w2 w1 w0 : Selected)
  (a2 a1 a0 : Active) (ds : List Nat) (l : Nat) : LayerOut :=
 let o3:=topLayer p top w2.word
 [openLayer p 0 w0 a0 ds,openLayer p 1 w1 a1 w0.word,openLayer p 2 w2 a2 w1.word,o3].getD l o3
structure PathMem (s : F7) (p : HTPos) (l : Nat) (o : LayerOut) : Prop where
 ctr : s.getMem (ADDR_CTRS+w (8*l))=w o.ctr
 nonce : NonceAt s l o.nonce
 rem : W2At s (ADDR_CARRY+w (16*(l+1))) (auth0Strip l (o.path.getD 0 0)).1
 path : ∀ j < pathLen l (p.leafAt l) - 1,
  NodeAt s (w (mnodeA (laySlot p l+j))) (o.path.getD (j+1) 0)
def pathWrites (p : HTPos) : List (Nat × Nat) :=
 [(0x1070,0x1090),(0x10a0,0x10e0),(0x1a20,0x1a40),(mnodeA p.uLog,mnodeA 37),
  (0x40000,0x50000),(0xf80000,0xfa0000)]
def PathsSpec (im : Image) : Prop :=
 HJ im 0x2980 carryCode →
 ∀ {p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s} (ds : List Nat),
  Retained p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s→s.pc=0x319c →
  ∃ t k c,k≤1000000∧c≤1000000∧Steps im s k c t∧t.pc=0x20f8 ∧
   GR (pathWrites gd.pos) s t ∧
   ∀ l < 4,PathMem t gd.pos l (layers gd.pos top w2 w1 w0 a2 a1 a0 ds l)
def chainWrites:=[(slotA 47,slotA 133),(0x40000,0x50000),(0xf80000,0xfa0000)]
def ChainsSpec (im : Image) : Prop :=
 ∀ {p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s ds},
  Retained p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s→s.pc=0x20f8 →
  WDigs s ds (htL 0)→WotsOK 0 ds →
  ∃ t k c,k≤1000000∧c≤1000000∧Steps im s k c t∧t.pc=0x4f28 ∧
   GR chainWrites s t ∧
   ∀ l < 4, ∀ b < htL l,NodeAt t (w (slotA (1+htChainOff l+b)))
    ((layers gd.pos top w2 w1 w0 a2 a1 a0 ds l).chains.getD b 0)
def OwnerOK (o : FtsSignP.OwnerOut) :=
 InStep1 o.2.1 ∧ ∀ z ∈ o.2.2,InChain z
def OwnerRange : Prop :=
 ∀ seed gd,PathInv OwnerOK (ftsRoundsM seed gd ROUNDS [])
structure Limits (gd : GoodDigest) (f : FtsOut) (os : Nat→LayerOut) : Prop where
 guard : InStep1 f.guard
 edges : f.edges.length=46 ∧ ∀ x ∈ f.edges,InChain x
 path : f.path.length=gd.pos.uLog ∧ ∀ x ∈ f.path,InMerkle x
 nonce : f.nonce < mNonce 4
 lengths : ∀ l < 4,(os l).path.length=pathLen l (gd.pos.leafAt l)
 values : ∀ l < 4, ∀ x ∈ (os l).path,InMerkle x
 chains : ∀ l < 4,Range.Opened l (os l)
 ctr : ∀ l < 4,(os l).ctr=0
 nonces : ∀ l < 4,(os l).nonce < mNonce l
def OpeningBounds : Prop :=
 ∀ {gd : GoodDigest} {o : FtsSignP.OwnerOut} {q : VT × VT} {top : Scheme.Top}
  {w2 w1 w0 : Selected} {a2 a1 a0 : Active} (ds : List Nat),
  OwnerOK o→ o.2.2.length=43→Guard.FitsPair (gd.pos.uLog+2) (ftsShape gd.pos.uLog) q →
  CacheRange top.cache→FitPair (htShape 3) top.pair →
  FitPair (htShape 2) w2.pair→FitPair (htShape 1) w1.pair→FitPair (htShape 0) w0.pair →
  Range.Valid a2→Range.Valid a1→Range.Valid a0 →
  Limits gd (openFts gd q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds)
def FieldsSpec : Prop :=
 ∀ {gd f os r} {s : F7},Limits gd f os→ r.toNat < SALT_P →
  FtsInMem s gd f→(∀ l < 4,LayerInMem s gd.pos l (os l)) →
  s.getMem ADDR_R97=r.extractLsb' 0 64 →
  s.getMem (ADDR_R97+8)=(r.extractLsb' 64 SALT_HI).setWidth 64 →
  W2At s ADDR_CARRY (authTopStrip ((os 3).path.getLastD 0)).1 →
  Encodable (mkSig r gd.pos f os)∧(∀ x ∈ sentNodes f os,InMerkle x) ∧
  PackMem s (mkSig r gd.pos f os) (sentNodes f os)
def HeaderSpec (im : Image) : Prop :=
 FieldsSpec→PackSpec im 0x19f8→HJ im 0x19dc ShrincsGolfCandidate.S2769.Machine.hlpTailStub→HJ im 0x5114 Loop.Row.scanRankCode →
 ∀ {s : F7} {gd f os x fuel i j},s.pc=0x4f28→Survive.RodataAt s→RouteTabAt s →
  Resume.Spill s x fuel i j gd.pos→DigMem s gd→Limits gd f os →
  FtsInMem s gd f→(∀ l < 4,LayerInMem s gd.pos l (os l)) →
  ∃ t k c,k≤1000000∧c≤1000000∧Steps im s k c t ∧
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
variable {p : Parts} {s t : F7} {gd : GoodDigest} {o : FtsSignP.OwnerOut} {cr : Nat}
theorem reader (fit : p.Fits) : Reader p.image:=by
 have h:=(p.link fit).lower.search.retry
 refine ⟨h.offers,?_,?_,?_⟩
 · intro s pc ret
   have run:=Sr.UO.Retry.win_exit' h pc
   rw [ret] at run
   exact run
 · intro s pc ret
   have run:=Sr.UO.Retry.miss_exit' h pc
   rw [ret] at run
   exact run
 · intro s pc ret
   exact Sr.UO.Retry.return3 h.again 0xdb4 rfl pc (by rw [ret];rfl)
theorem qGN (fit : p.Fits) : HJ p.image 0x3560 CODE_sort :=
 (p.link fit).lower.search.sort
def qGL (gd : GoodDigest) (cr : Nat) (s t : F7) (y : Answer) (c : ExecCost) :=
  c.cycles≤320000000∧GR (searchWrites ++ twinWrites) s t ∧
  match y with
  | none => t.pc=0x29e4
  | some (q,a) => t.pc=0x28d8∧PairFAt t 0x60000 gd.pos.uLog q ∧
      WDigs t ((decodeHWotsTarget 0 cr a).getD []) (htL 0) ∧
      WotsOK 0 ((decodeHWotsTarget 0 cr a).getD [])
theorem qGH {ds : List Nat} (f : GR twinWrites s t)
  (h : WDigs s ds (htL 0)) : WDigs t ds (htL 0):=by
 intro i hi
 change i < 21 at hi
 refine (f _ ?_).trans (h i hi)
 unfold ADDR_WOTS_DIGS
 rw [bv_ofNat_add]
 rw [bv_ofNat_toNat_of_lt (by omega)]
 simp [twinWrites]
 omega
theorem qGX (fit : p.Fits) (walk : Walk.At p.image) (route : Route.At p.image)
   (search : SearchSpec p.image) (twins : TwinsSpec p.image)
   (ready : WalkReady gd o s) (hcr : cr < htCarryT 0) (fix : OfferFix (parentF gd cr) s)
   (top : ub s 112=w (mTop 4)) (skip : ub s 120=w SKIP_K) :
   SimRun p.image s (query gd o cr) 365000000 (qGL gd cr s):=by
 have blocks:=guard_blocks fit
 have trial:=search (reader fit) walk route blocks ready hcr fix top skip
 refine SimRun.then_steps_var (M:=65000000) (trial.inv (Out.all _)) ?_
 rintro t y cost ⟨⟨bill,frame,h⟩,out⟩ _
 rcases h with ⟨pc,rfl⟩ | ⟨a,b,x,y,ans,cand,rfl,digits⟩
 · exact ⟨0,0,t,by decide,Steps.refl _,by simp [ExecCost.add];omega,
     fun z hz => frame z (fun r hr => hz r (List.mem_append_left _ hr)),pc⟩
 obtain ⟨u,n,c,bn,bc,st,frame',h⟩:=twins (qGN fit) ready.env.lo ready.env.hi cand
 obtain ⟨_,_,_,_,eq,_⟩:=cand.rows
 have room:=Route.room_first ready.env.lo ready.env.hi eq
 have limit : Wk.listBudget gd.pos.uLog≤44415636:=by
   unfold Wk.listBudget
   rw [if_neg (Nat.not_lt.mpr ready.env.lo)]
   split_ifs <;> decide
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
     have pair:=out _ (Guard.full_fts gd.pos.nat gd.pos.uLog (htTree 0 gd.pos.nat)
      (gd.pos.leafAt 0) cr o.1 (gd.ch.digits 0)) _ _ rfl
     have acc:=out _ (Store.full_acc _ _ _ _) _ _ rfl
     refine ⟨h.1,⟨?_,h.2.1,h.2.2.1,h.2.2.2⟩,qGH frame' digits,
      Store.acc_word (by decide : 0 < 4) acc⟩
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
 {fuel i j : Nat} {gd : GoodDigest} {c : PrefixCache} {w2 w1 w0 : Selected} {a2 a1 a0 : Active}
 {s t : F7} {o : FtsSignP.OwnerOut}
def qGm : List (Nat × Nat):=[(0x1000,0x1060),(0x4900,0x49b8)]
theorem qGs (frame : GR qGm s t) {k : Nat} {tr : Tr} {v : VT}
    (fit : FFit k tr v) (i : Nat) (size : (i+1)*2^k≤1024)
    (tree : VTAt s 0x60000 v i) (mid : MidAt s v k i) :
    VTAt t 0x60000 v i∧MidAt t v k i:=by
  have sm : i < 1024:=by
    have:=Nat.le_mul_of_pos_right (i+1) (show 0 < 2^k from pow_pos (by decide) _)
    omega
  have node {z} (h : NodeAt s (0x60000+w (32*i)) z) :
      NodeAt t (0x60000+w (32*i)) z:=by
    change NodeAt _ (BitVec.ofNat 64 0x60000+BitVec.ofNat 64 (32*i)) _ at h ⊢
    rw [bv_ofNat_add] at h ⊢
    exact FtsSignP.node_frame frame (by omega) (by simp [qGm];omega) h
  have cp {z} : NodeAt s (w (0x70000+32*i)) z→NodeAt t (w (0x70000+32*i)) z :=
    FtsSignP.node_frame frame (by omega) (by simp [qGm];omega)
  cases v with
  | low a b m =>
    rw [VTAt] at tree ⊢
    exact ⟨⟨node tree.1,(frame _ (by
      change ∀ r ∈ qGm,(BitVec.ofNat 64 0x60000+BitVec.ofNat 64 (32*i+24)).toNat < r.1 ∨
        r.2≤(ED 0x60000+ED (32*i+24)).toNat
      rw [bv_ofNat_add,bv_ofNat_toNat_of_lt (by omega)]
      simp [qGm];omega)).trans tree.2⟩,cp mid⟩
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
        have left:=qGs frame fit.2.1 (2*i) (by rw [Nat.mul_right_comm] at size;exact (Nat.mul_le_mul_right _ (by omega : 2*i+1≤(i+1)*2)).trans size) tree.2.1 mid.2.1
        have right:=qGs frame fit.2.2 (2*i+1) (by rw [Nat.mul_right_comm] at size;exact (Nat.mul_le_mul_right _ (by omega : 2*i+1+1≤(i+1)*2)).trans size) tree.2.2 mid.2.2
        exact ⟨⟨node tree.1,left.1,right.1⟩,fun h => cp (mid.1 h),left.2,right.2⟩
termination_by v
theorem qGO {q : VT × VT} (frame : GR qGm s t)
    (pair : PairFAt s 0x60000 gd.pos.uLog q) : PairFAt t 0x60000 gd.pos.uLog q:=by
  have lg:=FtsSignP.uLog_mem gd.pos
  have lim : 2^(gd.pos.uLog+2)≤256 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show gd.pos.uLog+2≤8 by omega)
  suffices h : VTAt t 0x60000 q.1 2∧VTAt t 0x60000 q.2 3∧MidAt t q.1 (gd.pos.uLog+2) 2∧MidAt t q.2 (gd.pos.uLog+2) 3 from ⟨pair.fit,h.1,h.2.1,h.2.2⟩
  have fit:=pair.fit
  cases eq : ftsShape gd.pos.uLog with
  | tip => rw [eq] at fit;exact False.elim fit
  | join m n l r =>
    rw [eq] at fit
    have a:=qGs frame fit.1 2 (by omega) pair.left pair.mids.1
    have b:=qGs frame fit.2 3 (by omega) pair.right pair.mids.2
    exact ⟨a.1,b.1,a.2,b.2⟩
theorem qGI {os : Nat→LayerOut} (frame : GR chainWrites s t)
   (path : ∀ l < 4,PathMem s gd.pos l (os l))
   (chain : ∀ l < 4, ∀ b < htL l,NodeAt t (w (slotA (1+htChainOff l+b)))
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
theorem qGU {f : FtsOut} (frame : GR (pathWrites gd.pos ++ chainWrites) s t)
   (mem : FtsInMem s gd f) : FtsInMem t gd f:=by
 have lg:=FtsSignP.uLog_mem gd.pos
 have move {n z} (lo : 0x2000≤n) (hi : n+16 < slotA 47 ∨
    mnodeA 0≤n∧n+16 < mnodeA gd.pos.uLog) :
    NodeAt s (w n) z→NodeAt t (w n) z:=by
   unfold mnodeA slotA at *
   exact FtsSignP.node_frame frame (by omega) (by simp [pathWrites,chainWrites,mnodeA,slotA];omega)
 refine ⟨move (by decide) (by left;decide) mem.guard,?_,?_,(frame _ ?_).trans mem.nonce⟩
 · intro k hk
   exact move (by unfold slotA;omega) (by left;unfold slotA;omega) (mem.edges k hk)
 · intro k hk
   exact move (by unfold mnodeA;omega) (by right;unfold mnodeA;omega) (mem.path k hk)
 · simp [pathWrites,chainWrites,mnodeA,slotA,ADDR_SMALL_DIGS]
   omega
theorem across {r r' : List (Nat × Nat)} {u : F7}
  (a : GR r s t) (b : GR r' t u) : GR (r ++ r') s u :=
 fun z hz => (b z (fun _ hr => hz _ (List.mem_append_right _ hr))).trans
  (a z (fun _ hr => hz _ (List.mem_append_left _ hr)))
def retryCode : List (BitVec 32):=[0x00fa0137,0x7690106f]
shrincs_block retryBlock:=symRun {} retryCode 0x29e4#64 2
theorem retry_run (fit : p.Fits) (hc : HJ p.image 0x29e4 retryCode)
  (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s) (pc : s.pc=0x29e4) :
  ∃ t,Steps p.image s 2 2 t∧t.pc=Resume.exitPC 0x45cc 0∧t.getReg .x2=0xfa0000 ∧
   Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t :=
 ⟨_,symRun_sound retryBlock hc s pc trivial,rfl,rfl,
  input.keep fit (fun _ _ => rfl) (Winner.digest_keep input.digest (fun _ _ _ => rfl))⟩
theorem opening (limits : OpeningBounds)
  (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s)
  (range : CacheRange top.cache) (ok : OwnerOK o) (len : o.2.2.length=43)
  {q : VT × VT} (pair : PairFAt t 0x60000 gd.pos.uLog q) (ds : List Nat) :
  Limits gd (openFts gd q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds):=by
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
 carry : HJ im 0x2980 carryCode
 pack : PackSpec im 0x19f8
 stub : HJ im 0x19dc ShrincsGolfCandidate.S2769.Machine.hlpTailStub
 scanRank : HJ im 0x5114 Loop.Row.scanRankCode
 bounds : OpeningBounds
 fields : FieldsSpec
theorem qGA {rs : List (Nat × Nat)} {ds : List Nat} (frame : GR rs s t)
  (free : ∀ a,0x1260≤a→a < 0x1310 → ∀ r ∈ rs,a < r.1∨r.2≤a)
  (dig : WDigs s ds (htL 0)) : WDigs t ds (htL 0):=by
 intro l hl
 change l < 21 at hl
 refine (frame _ ?_).trans (dig l hl)
 unfold ADDR_WOTS_DIGS
 rw [bv_ofNat_add,bv_ofNat_toNat_of_lt (by omega)]
 exact free _ (by omega) (by omega)
theorem qGP (fit : p.Fits) (hc : Closing p.image) {q : VT × VT} {ds : List Nat}
  (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s)
  (pc : s.pc=0x1c48) (pair : PairFAt s 0x60000 gd.pos.uLog q)
  (guard : NodeAt s (w (slotA 0)) o.2.1)
  (edges : ∀ i < 43,NodeAt s (w (slotA (4+i))) (o.2.2.getD i 0))
  (lim : Limits gd (openFts gd q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds))
  (wd : WDigs s ds (htL 0)) (ok : WotsOK 0 ds) :
  ∃ t k b,k≤3100000∧b≤3100000∧Steps p.image s k b t ∧
   Loop.Done p.image t (some (encodeSig (mkSig (saltAt (saltSeed x) i) gd.pos
    (openFts gd q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds)))):=by
 obtain ⟨v,n₀,b₀,hn₀,hb₀,s₀,pc₀,f₀,mem⟩ :=
  hc.fts pc input.digest pair guard edges
 have iv:=input.keep fit (t:=v) (by
  intro z hz;apply f₀;simp [fWrites,slotA,mnodeA];omega)
  (FtsSignP.dig_frame f₀ (by intro a ha hb hd;simp [fWrites,slotA,mnodeA];omega) input.digest)
 obtain ⟨u,n₁,b₁,hn₁,hb₁,s₁,pc₁,f₁,path⟩:=hc.paths hc.carry ds iv pc₀
 have lg:=FtsSignP.uLog_mem gd.pos
 have iu:=iv.keep fit (t:=u) (by
  intro z hz;apply f₁;simp [pathWrites,mnodeA];omega)
  (FtsSignP.dig_frame f₁ (by intro a ha hb hd;simp [pathWrites,mnodeA];omega) iv.digest)
 have dig:=qGA (across f₀ f₁)
  (by intro a ha hb;simp [fWrites,pathWrites,mnodeA,slotA];omega) wd
 obtain ⟨z,n₂,b₂,hn₂,hb₂,s₂,pc₂,f₂,chain⟩:=hc.chains iu pc₁ dig ok
 have iz:=iu.keep fit (t:=z) (by
  intro r hr;apply f₂;simp [chainWrites,slotA];omega)
  (FtsSignP.dig_frame f₂ (by intro a ha hb hd;simp [chainWrites,slotA];omega) iu.digest)
 obtain ⟨t,n₃,b₃,hn₃,hb₃,s₃,done⟩:=hc.header hc.fields hc.pack hc.stub hc.scanRank pc₂
  (p.data_at fit iz.saved.inp.1).2.1 iz.saved.inp.2.2.2 iz.saved.spill iz.digest lim
  (qGU (across f₁ f₂) mem) (qGI f₂ path chain)
 exact ⟨t,_,_,by omega,by omega,((s₀.trans s₁).trans s₂).trans s₃,done⟩
def carry0 (gd : GoodDigest) (w0 : Selected) :=
 (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2
theorem qGQ (fit : p.Fits) (walk : Walk.At p.image) (route : Route.At p.image)
    (search : SearchSpec p.image) (twins : TwinsSpec p.image)
    (retry : HJ p.image 0x29e4 retryCode) (hc : Closing p.image)
    (range : CacheRange top.cache) (ok : OwnerOK o)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s) (ready : WalkReady gd o s)
    (fix : OfferFix (parentF gd (carry0 gd w0)) s)
    (count : ub s 112=w (mTop 4)) (skip : ub s 120=w SKIP_K) :
    SimRun p.image s (after sk top x i gd c w2 w1 w0 a2 a1 a0 o) 368101000
      (post p gd sk msg top x fuel i j 323101000):=by
  have bound : carry0 gd w0 < htCarryT 0:=Nat.mod_lt _ (by decide)
  have run:=qGX fit walk route search twins ready bound fix count skip
  rw [after]
  refine FtsSignP.passBind run (m₂ := 3101000) ?_ le_rfl
  rintro t y cost ⟨bill,frame,h⟩
  have it:=input.keep fit (t:=t) (by
    intro z hz;apply frame;simp [searchWrites,twinWrites];omega)
    (FtsSignP.dig_frame frame (by intro a ha hb hd;simp [searchWrites,twinWrites];omega) input.digest)
  cases y with
  | none =>
    obtain ⟨v,st,pc,_,iv⟩:=retry_run fit retry it h
    simp only [Option.map_none,askFts,pure_bind]
    refine (SimRun.of_steps_val _ st).conseq (by decide) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simp only [ExecCost.add];omega,0,by decide,c,rfl,pc,iv.saved,iv.pending⟩
  | some val =>
    obtain ⟨q,a⟩:=val
    let ds:=(decodeHWotsTarget 0 (carry0 gd w0) a).getD []
    change t.pc=0x28d8∧PairFAt t 0x60000 gd.pos.uLog q∧WDigs t ds (htL 0)∧WotsOK 0 ds at h
    obtain ⟨pc,pair,wd,valid⟩:=h
    have lim:=opening hc.bounds input range ok ready.size pair ds
    have read:=hc.read (g:=o.2.1) (es:=o.2.2) (ds:=ds) pc it.digest pair
    refine FtsSignP.passBind read (m₂ := 3100000) ?_ le_rfl
    rintro u z b ⟨price,site,rfl,mem⟩
    change MemEqOutside qGm t u at mem
    have iu:=it.keep fit (t:=u) (by intro z hz;apply mem;simp [qGm];omega)
      (FtsSignP.dig_frame mem (by intro a ha hb hd;simp [qGm];omega) it.digest)
    have node {n a} (lo : 0x2000≤n) (hi : n+16 < 0x3000) :
        NodeAt s (w n) a→NodeAt u (w n) a :=
      FtsSignP.node_frame (across frame mem) (by omega)
        (by simp [searchWrites,twinWrites,qGm];omega)
    obtain ⟨v,k,r,steps,cycles,st,done⟩:=qGP fit hc iu site (qGO mem pair)
      (node (by decide) (by decide) ready.guard)
      (fun l hl => node (by unfold slotA;omega) (by unfold slotA;omega) (ready.edges l hl))
      lim (qGA mem (by intro n hn hm;simp [qGm];omega) wd) valid
    simp only [signTopM,Sparse.openM,pure_bind]
    refine (SimRun.of_steps_val _ st).conseq steps ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simp only [ExecCost.add];omega,done⟩
def args : List (BitVec 32) :=
 [0x01000eb7,0xa70e8e93,0x0001a337,0x03833e03,0x00001337,0x0e033603,
  0x00965593,0x0e833503,0x00c51513,0x00450513,0x00114f37,0xd1ff0f13]
def init : List (BitVec 32) :=
 [0x00005db7,0x900d8d93,0x00d00f93,0x00adb023,0x00bdb423,0x020db823,
  0x020dbc23,0x07cdb023,0x07ddb423,0x07edb823,0x07fdbc23,0x3b10106f]
def setup:=args ++ init
def back : List (BitVec 32):=[0xbcdfc06f]
shrincs_block argsBlock:=symRun {} args 0x434c#64 12
shrincs_block initBlock:=symRun {noAlias:=true} init 0x437c#64 12
shrincs_block backBlock:=symRun {} back 0x6028#64 1
structure Packet (s : F7) (gd : GoodDigest) (win : Selected) : Prop where
 fix : OfferFix (parentF gd (carry0 gd win)) s
 count : ub s 112=w (mTop 4)
 skip : ub s 120=w SKIP_K
theorem setup_run (fit : p.Fits) (hc : HJ p.image 0x434c setup)
  (pc : s.pc=0x434c) (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s) :
  ∃ t,Steps p.image s 24 24 t∧t.pc=0x5f58∧t.getReg .x2=s.getReg .x2 ∧
    GR [(UB,UB+128)] s t∧Packet t gd w0:=by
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
 have run:=symRun_sound initBlock tail v rfl (by simp only [Result.obligs,initBlock.res,Oblig.all])
 let u:=initBlock.res.toState v
 have m : GR [(UB,UB+128)] s u:=by
  intro z h
  have low : z.toNat < UB∨UB+128≤z.toNat:=h _ (List.mem_cons_self ..)
  rw [show u=initBlock.res.toState v by rfl,Result.toState,SymState.toState_getMem,memEval_eq_of_ne]
  · rfl
  intro kv he
  simp only [initBlock.res,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro eq <;> subst z <;>
    simp only [Addr.eval] at low <;> revert low <;> decide
 refine ⟨u,first.trans run,rfl,rfl,m,⟨hdr,tree,rfl,rfl,input.carry,rfl,rfl,?_⟩,rfl,rfl⟩
 apply Link.ro_frame ro m
 simp [UB,RO_FOLD_ODD]
theorem Packet.keep (pack : Packet s gd w0) (mem : ∀ k,k≤120→ub t k=ub s k)
  (ro : Survive.RodataAt t) : Packet t gd w0 :=
 ⟨⟨(mem 0 (by decide)).trans pack.fix.hd,(mem 8 (by decide)).trans pack.fix.tree,
  (mem 48 (by decide)).trans pack.fix.z6,(mem 56 (by decide)).trans pack.fix.z7,
  (mem 96 (by decide)).trans pack.fix.cr,(mem 104 (by decide)).trans pack.fix.m,
  pack.fix.addr,ro⟩,(mem 112 (by decide)).trans pack.count,(mem 120 le_rfl).trans pack.skip⟩
theorem enter_run (fit : p.Fits) (prep : HJ p.image 0x434c setup)
  (grid : HJ p.image 0x5f58 Sr.UO.Guard.Grid.code) (jump : HJ p.image 0x6028 back)
  (walk : Walk.At p.image)
  (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
  (out : FtsSignP.Ready s t gd o) :
  ∃ z n,n≤161007∧Steps p.image t n n z ∧
    Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 z∧WalkReady gd o z∧Packet z gd w0:=by
 have lg:=FtsSignP.uLog_mem gd.pos
 have hu : 4≤gd.pos.uLog:=by omega
 have hv : gd.pos.uLog≤6:=by omega
 obtain ⟨_,_,dg,_⟩:=qGD fit input out
 obtain ⟨a,init,site,sp,mem,packet⟩:=setup_run fit prep out.pos input
 have ia:=input.keep fit (t:=a) (by intro q hq;apply mem;simp [UB];omega)
  (FtsSignP.dig_frame mem (by intro n h1 h2 h3;simp [UB];omega) input.digest)
 obtain ⟨u,run,pc,b⟩:=Sr.UO.Guard.Grid.run grid site hu hv ia.digest.uLog
  (qGG fit ia.saved.inp.1 lg)
 have last:=symRun_sound backBlock jump u pc trivial
 let v:=backBlock.res.toState u
 have frame : GR ([(UB,UB+128)] ++ writes) t v:=across mem b.frame
 have built : Built v v gd.pos.uLog:=by
  refine ⟨?_,b.clear,rfl,fun _ _ => rfl⟩
  intro d hd z hz
  have lim:=(Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans (width hu hv).1
  rw [pow_succ] at lim
  exact (b.rows d hd z hz).keep (fun _ _ _ => rfl) (by omega)
 have node {n : Nat} {y : Node}
    (bound : n+16 < 0x4900∨0x50000≤n∧n+16 < 0x9e0000) :
    NodeAt t (w n) y→NodeAt v (w n) y :=
  FtsSignP.node_frame frame (by omega) (by simp [writes,UB];omega)
 have iv:=input.keep fit (t:=v) (by intro q hq;apply frame;simp [writes,UB];omega)
  (FtsSignP.dig_frame frame (by intro n h1 h2 h3;simp [writes,UB];omega) input.digest)
 have ready : SearchReady gd o v:=by
  refine ⟨rfl,b.sp.trans (sp.trans out.stack),built.descriptors hu hv,built.tree hu hv,?_,?_,
    out.length,node (by decide) out.guard,out.size,fun k hk =>
     node (by unfold slotA;omega) (out.edges k hk),built.rows,built.clear⟩
  · intro d hd
    refine ⟨(dg d hd).1,(frame _ ?_).trans (dg d hd).2⟩
    interval_cases d <;> simp [writes,w,UB]
  · intro k hk
    have le:=(Guard.guard_room hu (by omega)).2.2.2.2.2.2.1
    change 0xc0000+64*(8*gd.pos.U)≤0xc8000 at le
    have:=out.length
    exact ⟨node (by omega) (out.tops k hk).1,node (by omega) (out.tops k hk).2⟩
 obtain ⟨z,go,frame',iz,hz⟩:=qGo fit walk iv ready
 have price:=charge_le hu hv
 refine ⟨z,24+Sr.UO.Guard.Grid.charge gd.pos.uLog+1+10,by omega,((init.trans run).trans last).trans go,
  iz,hz,packet.keep ?_ (p.data_at fit iz.saved.inp.1).2.1⟩
 intro k hk
 have fresh : GR writes a v:=b.frame
 apply across fresh frame'
 rw [bv_ofNat_toNat_of_lt (by unfold UB;omega)]
 simp [writes,UB];omega
structure Sites (im : Image) : Prop where
 prep : HJ im 0x434c setup
 grid : HJ im 0x5f58 Sr.UO.Guard.Grid.code
 jump : HJ im 0x6028 back
 walk : Walk.At im
 route : Route.At im
 search : SearchSpec im
 twins : TwinsSpec im
 retry : HJ im 0x29e4 retryCode
 close : Closing im
 owner : OwnerRange
open ShrincsGolfCandidate.S2795 (skSeedOf)
open ShrincsGolfCandidate.S2795.Machine.RodInit (seed_lo seed_hi)
theorem qGR (fit : p.Fits) (sites : Sites p.image)
  (range : CacheRange top.cache) (ok : OwnerOK o)
  (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
  (out : FtsSignP.Ready s t gd o) :
  SimRun p.image t (after sk top x i gd c w2 w1 w0 a2 a1 a0 o) 457838615
   (post p gd sk msg top x fuel i j 346000000):=by
 obtain ⟨z,n,hn,st,iz,ready,packet⟩ :=
  enter_run fit sites.prep sites.grid sites.jump sites.walk input out
 have done:=qGQ fit sites.walk sites.route sites.search sites.twins sites.retry sites.close
  range ok iz ready packet.fix packet.count packet.skip
 have enough : n+368101000≤457838615:=(Nat.add_le_add_right hn 368101000).trans (by decide)
 refine (SimRun.steps_then st done).conseq enough ?_
 rintro u y b ⟨bill,⟨le,result⟩,_,rfl⟩ _
 exact ⟨(Nat.add_le_add hn le).trans (by decide),result⟩
attribute [local irreducible] ShrincsGolfCandidate.S2795.Scheme.seqM ftsRoundsM ftsMergeRowM last
theorem suffix_run (fit : p.Fits) (hc : FtsSignP.At p.image)
  (hO : FtsSignP.OwnerRun p.image) (hP : FtsSignP.RowRun p.image)
  (sites : Sites p.image) : Suffix p:=by
 intro sk msg top x fuel i j gd c w2 w1 w0 a2 a1 a0 s range total cap input
 have inp:=input.saved.inp
 have sd : SkSeedInMem s (skSeedOf sk) :=
  ⟨(inp.2.1 2 (by decide)).trans (seed_lo sk),(inp.2.1 3 (by decide)).trans (seed_hi sk)⟩
 have call:=FtsSignP.rounds_run hc hO hP input.pc (p.data_at fit inp.1).2.1 input.digest sd
 rw [qGW]
 refine FtsSignP.passBind (call.inv (sites.owner (skSeedOf sk) gd)) (m₂ := 457838615) ?_ (by decide)
 rintro t o k ⟨⟨out,_,cy⟩,ok⟩
 refine (qGR fit sites range ok (retain fit input out) out).conseq le_rfl ?_
 rintro u y b ⟨hy,h⟩ _
 exact ⟨(Nat.add_le_add cy hy).trans (by decide),h⟩
structure Blocks where
 search : List (BitVec 32)
 twins : List (BitVec 32)
 reread : List (BitVec 32)
 fOpen : List (BitVec 32)
 paths : List (BitVec 32)
 chains : List (BitVec 32)
 header : List (BitVec 32)
 hs : search.length≤17
 ht : twins.length≤94
 hr : reread.length≤25
 hf : fOpen.length≤46
 hp : paths.length≤16
 hc : chains.length≤92
 hh : header.length≤62
namespace Blocks
open Survive.Signer (pad qGl)
variable (b : Blocks)
def hole1 : List (BitVec 32) :=
 Route.code.take 119 ++ (pad 25 b.reread ++ (pad 17 b.search ++ (carryCode ++ (pad 2 retryCode ++ [0x13#32,0x13#32]))))
def hole2 (_ : Blocks) : List (BitVec 32) :=
 Walk.code ++ (FtsSignP.controller ++ List.replicate 18 0x13#32)
def pref : List (BitVec 32) :=
 pad 94 b.twins ++ setup
def gap (_ : Blocks) : List (BitVec 32) :=
 pad 424 FtsSignP.prepareCode ++ (pad 304 FtsSignP.ownerCode ++ pad 53 (Sr.UO.Guard.Grid.code ++ back))
def tail (_ : Blocks) : List (BitVec 32):=[]
def parts:=Signer.parts b.hole1 b.hole2 b.pref b.gap b.tail (pad 46 b.fOpen ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead)
theorem batch_at (fit : b.parts.Fits) :
  HJ b.parts.image 0x1c48 b.fOpen∧HJ b.parts.image 0x1d00 ShrincsGolfCandidate.S2769.Machine.hlpPathHead:=by
 have foAll:=Signer.parts_batch_at (hole1:=b.hole1) (hole2:=b.hole2) (pref:=b.pref) (gap:=b.gap) (tail:=b.tail)
  (fOpen:=pad 46 b.fOpen ++ ShrincsGolfCandidate.S2769.Machine.hlpPathHead) fit
  (by rw [List.length_append,qGl b.hf,ShrincsGolfCandidate.S2769.Machine.hlpPathHead_length])
 obtain ⟨a,c⟩:=Fold91.split_code foAll
 rw [Fold91.next,qGl b.hf] at c
 exact ⟨(Fold91.split_code a).1,c⟩
theorem qGV : (Sr.UO.Guard.Grid.code ++ back).length≤53:=by
 rw [List.length_append,Sr.UO.Guard.Grid.length];decide
theorem hole1_length : b.hole1.length=190:=by
 simp only [hole1,List.length_append,qGl b.hr,qGl b.hs,
  qGl (by decide : retryCode.length≤2),List.length_cons,List.length_nil]
 have hR : (Route.code.take 119).length=119:=by
  rw [List.length_take,Route.length];decide
 have hC : carryCode.length=25:=by decide
 omega
theorem hole2_length (b : Blocks) : b.hole2.length=261:=by
 simp only [hole2,List.length_append,Walk.length,FtsSignP.controller_length,List.length_replicate]
theorem hole2_disp (b : Blocks) : (b.hole2.drop 14).take 3=Sr.UO.Retry.Lower.dispCode':=rfl
theorem pref_length : b.pref.length=118:=by
 simp only [pref,List.length_append,qGl b.ht]
 rfl
theorem length (b : Blocks) : b.gap.length=781:=by
 simp only [gap,List.length_append,qGl FtsSignP.prepare_fits,
  qGl FtsSignP.owner_fits,qGl qGV]
theorem gap_bgp (b : Blocks) : Signer.BGapE b.gap:=⟨rfl,rfl⟩
theorem tail_length (b : Blocks) : b.tail.length=0:=rfl
theorem limit (b : Blocks) : b.tail.length=0:=b.tail_length
theorem fits : b.parts.Fits :=
 Signer.parts_fit b.hole1_length b.hole2_length b.pref_length b.length b.limit b.hole2_disp b.gap_bgp
theorem size : b.parts.image.byteSize=22396:=by
 rw [parts,Signer.parts_size b.hole1_length b.hole2_length b.pref_length b.length b.limit b.hole2_disp b.gap_bgp,b.tail_length]
structure Proofs : Prop where
 search : ∀ {im : Image},HJ im 0x293c b.search→SearchSpec im
 twins : ∀ {im : Image},HJ im 0x41d4 b.twins →
  HJ im 0x2680 ((Sr.UO.Retry.Twins.code.drop 29).take 20)→TwinsSpec im
 reread : ∀ {im : Image},HJ im 0x28d8 b.reread→ReadSpec im
 fOpen : ∀ {im : Image},HJ im 0x1c48 b.fOpen→FOpenSpec im
 paths : ∀ {im : Image},HJ im 0x319c Sr.UO.Retry.Lower.pathHeadWords→HJ im 0x2c38 Walk.hlpPathBody'→HJ im 0x1ac8 ShrincsGolfCandidate.S2769.Machine.hlpPathLoop →
  HJ im 0x2308 (Sr.UO.Retry.pathMidWords.take 2 ++ (DpBoot.pathMidPatch ++ Sr.UO.Retry.pathMidWords.drop 4))→HJ im 0x1d00 ShrincsGolfCandidate.S2769.Machine.hlpPathHead→PathsSpec im
 chains : ∀ {im : Image},HJ im 0x20f8 (Sr.UO.Retry.chainsWords.take 63 ++ (DpBoot.chainsPatch ++ Sr.UO.Retry.chainsWords.drop 65))→ChainsSpec im
 header : ∀ {im : Image},HJ im 0x4f28 Loop.Row.hlpHeader'→HeaderSpec im
 bounds : OpeningBounds
 fields : FieldsSpec
 range : OwnerRange
open Fold91 (split_code)
structure TailAt (im : Image) : Prop where
 carry : HJ im 0x2980 carryCode
 reread : HJ im 0x28d8 b.reread
 fOpen : HJ im 0x1c48 b.fOpen
theorem tail_at {im : Image} (_h : HJ im 0x602c b.tail) (carry : HJ im 0x2980 carryCode)
  (read : HJ im 0x28d8 b.reread) (fo : HJ im 0x1c48 b.fOpen) : b.TailAt im :=
 ⟨carry,read,fo⟩
theorem close_sites (proof : b.Proofs) {im : Image} (h : HJ im 0x602c b.tail)
  (scanRank : HJ im 0x5114 Loop.Row.scanRankCode)
  (carry : HJ im 0x2980 carryCode) (read : HJ im 0x28d8 b.reread)
  (fo : HJ im 0x1c48 b.fOpen)
  (hole : HJ im 0x2760 ShrincsGolfCandidate.S2769.Machine.hlpMuladd)
  (varHole : HJ im 0x1e94 ShrincsGolfCandidate.S2769.Machine.hlpEmitVar)
  (tailHole : HJ im 0x156c DpBoot.hlpPackTail')
  (seg6Hole : HJ im 0x2550 ShrincsGolfCandidate.S2769.Machine.hlpSeg6)
  (seg5aHole : HJ im 0x2414 ShrincsGolfCandidate.S2769.Machine.hlpSeg5a)
  (seg5bHole : HJ im 0x25d8 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b)
  (seg45Hole : HJ im 0x1afc DpBoot.hlpSeg45')
  (dispAHole : HJ im 0x15ec ShrincsGolfCandidate.S2769.Machine.hlpDispA) (dispBHole : HJ im 0x25f8 ShrincsGolfCandidate.S2769.Machine.hlpDispB)
  (pkHole : HJ im 0x19dc ShrincsGolfCandidate.S2769.Machine.hlpPackStub)
  (hdrHole : HJ im 0x4f28 Loop.Row.hlpHeader')
  (chainsHole : HJ im 0x20f8 (Sr.UO.Retry.chainsWords.take 63 ++ (DpBoot.chainsPatch ++ Sr.UO.Retry.chainsWords.drop 65)))
  (midHole : HJ im 0x2308 (Sr.UO.Retry.pathMidWords.take 2 ++ (DpBoot.pathMidPatch ++ Sr.UO.Retry.pathMidWords.drop 4)))
  (headHole : HJ im 0x1d00 ShrincsGolfCandidate.S2769.Machine.hlpPathHead)
  (bodyHole : HJ im 0x2c38 Walk.hlpPathBody')
  (headTop : HJ im 0x319c Sr.UO.Retry.Lower.pathHeadWords) : Closing im:=by
 have l:=b.tail_at h carry read fo
 obtain ⟨pkHole2,hloop⟩:=split_code (a:=ShrincsGolfCandidate.S2769.Machine.hlpTailStub ++ ShrincsGolfCandidate.S2769.Machine.hlpPackMain) (b:=ShrincsGolfCandidate.S2769.Machine.hlpPathLoop) pkHole
 have hloop' : HJ im 0x1ac8 ShrincsGolfCandidate.S2769.Machine.hlpPathLoop:=hloop
 obtain ⟨hstubC,hpk⟩:=split_code (a:=ShrincsGolfCandidate.S2769.Machine.hlpTailStub) (b:=ShrincsGolfCandidate.S2769.Machine.hlpPackMain) pkHole2
 rw [Fold91.next,ShrincsGolfCandidate.S2769.Machine.hlpTailStub_length] at hpk
 have hpack : CodeAt im 0x19f8 packCode:=by rw [packCode_eq];exact hpk
 have hmul : HJ im (0x19f8#64 - ED (4*4611686018427387046))
   ShrincsGolfCandidate.S2769.Machine.hlpMuladd :=
  (by rwa [show (0x19f8#64 : Word) - ED (4*4611686018427387046)=0x2760#64 from by decide])
 have hvar : HJ im (0x19f8#64 - ED (4*4611686018427387609))
   ShrincsGolfCandidate.S2769.Machine.hlpEmitVar :=
  (by rwa [show (0x19f8#64 : Word) - ED (4*4611686018427387609)=0x1e94#64 from by decide])
 have htail : HJ im (0x19f8#64 - ED (4*291))
   RvsPackP.hlpPackTail' :=
  (by rwa [show (0x19f8#64 : Word) - ED (4*291)=0x156c#64 from by decide])
 have hseg6 : HJ im (0x19f8#64 - ED (4*4611686018427387178))
   ShrincsGolfCandidate.S2769.Machine.hlpSeg6 :=
  (by rwa [show (0x19f8#64 : Word) - ED (4*4611686018427387178)=0x2550#64 from by decide])
 have hseg5a : HJ im (0x19f8#64 - ED (4*4611686018427387257)) ShrincsGolfCandidate.S2769.Machine.hlpSeg5a :=
  (by rwa [show (0x19f8#64 : Word) - ED (4*4611686018427387257)=0x2414#64 from by decide])
 have hseg5b : HJ im (0x19f8#64 - ED (4*4611686018427387144)) ShrincsGolfCandidate.S2769.Machine.hlpSeg5b :=
  (by rwa [show (0x19f8#64 : Word) - ED (4*4611686018427387144)=0x25d8#64 from by decide])
 have hseg45 : HJ im (0x19f8#64 - ED (4*4611686018427387839)) RvsPackP.hlpSeg45' :=
  (by rwa [show (0x19f8#64 : Word) - ED (4*4611686018427387839)=0x1afc#64 from by decide])
 have hdA : HJ im (0x19f8#64 - ED (4*259)) ShrincsGolfCandidate.S2769.Machine.hlpDispA :=
  (by rwa [show (0x19f8#64 : Word) - ED (4*259)=0x15ec#64 from by decide])
 have hdB : HJ im (0x19f8#64 - ED (4*4611686018427387136)) ShrincsGolfCandidate.S2769.Machine.hlpDispB :=
  (by rwa [show (0x19f8#64 : Word) - ED (4*4611686018427387136)=0x25f8#64 from by decide])
 exact ⟨proof.reread l.reread,proof.fOpen l.fOpen,proof.paths headTop bodyHole hloop' midHole headHole,proof.chains chainsHole,
  proof.header hdrHole,l.carry,pack_run hpack hmul hvar htail hseg6 hseg5a hseg5b hseg45 hdA hdB,hstubC,scanRank,proof.bounds,proof.fields⟩
structure GapAt (im : Image) : Prop where
 controller : FtsSignP.At im
 prepare : HJ im 0x53f8 FtsSignP.prepareCode
 owner : HJ im 0x5a98 FtsSignP.ownerCode
 init : HJ im 0x434c setup
 walk : Walk.At im
 route : Route.At im
 search : HJ im 0x293c b.search
 retry : HJ im 0x29e4 retryCode
 grid : HJ im 0x5f58 Sr.UO.Guard.Grid.code
 jump : HJ im 0x6028 back
 twins : HJ im 0x41d4 b.twins
 carry : HJ im 0x2980 carryCode
 reread : HJ im 0x28d8 b.reread
theorem qGM {im : Image} (hc : HJ im 0x26fc (Route.code.take 119)) : Route.At im :=
 ⟨⟨CodeAt.sub hc 0 2 (by decide),CodeAt.sub hc 2 5 (by decide),CodeAt.sub hc 7 3 (by decide),
   CodeAt.sub hc 40 4 (by decide),CodeAt.sub hc 44 3 (by decide),CodeAt.sub hc 47 2 (by decide),
   CodeAt.sub hc 49 14 (by decide),CodeAt.sub hc 63 1 (by decide),CodeAt.sub hc 64 2 (by decide)⟩,
  CodeAt.sub hc 10 2 (by decide),CodeAt.sub hc 12 1 (by decide),CodeAt.sub hc 13 12 (by decide),
  CodeAt.sub hc 66 2 (by decide),CodeAt.sub hc 68 3 (by decide),CodeAt.sub hc 71 1 (by decide),
  CodeAt.sub hc 72 17 (by decide),CodeAt.sub hc 89 8 (by decide),CodeAt.sub hc 97 8 (by decide),
  ⟨CodeAt.sub hc 105 4 (by decide),CodeAt.sub hc 109 1 (by decide),CodeAt.sub hc 110 8 (by decide)⟩,
  CodeAt.sub hc 118 1 (by decide),
  (by
    have h : ((Route.code.take 119).drop 25).take 15=ShrincsGolfCandidate.S2769.Machine.hlpMuladd:=rfl
    have hc':=CodeAt.sub hc 25 15 (by decide)
    rw [h] at hc'
    convert hc' using 2
    decide)⟩
theorem layout_at {im : Image}
  (h1 : HJ im 0x26fc b.hole1) (h2 : HJ im 0x2bf4 b.hole2)
  (hp : HJ im 0x41d4 b.pref) (hg : HJ im 0x53f8 b.gap)
  (put : HJ im 0x33ac Sr.Packed.putCode)
  (hop : HJ im 0x3474 Sr.UO.Retry.Lower.hopCode') : b.GapAt im:=by
 obtain ⟨rHead,h1⟩:=split_code h1
 rw [Fold91.next,show (Route.code.take 119).length=119 by rw [List.length_take,Route.length];decide] at h1
 obtain ⟨rRead,h1⟩:=split_code h1
 rw [Fold91.next,qGl b.hr] at h1
 obtain ⟨rSrch,h1⟩:=split_code h1
 rw [Fold91.next,qGl b.hs] at h1
 obtain ⟨rCarry,h1⟩:=split_code h1
 rw [Fold91.next,show carryCode.length=25 by decide] at h1
 obtain ⟨rRetry,_⟩:=split_code h1
 obtain ⟨wCode,h2⟩:=split_code h2
 rw [Fold91.next,Walk.length] at h2
 obtain ⟨ctrl,_⟩:=split_code h2
 obtain ⟨twinsPad,setupAt⟩:=split_code hp
 rw [Fold91.next,qGl b.ht] at setupAt
 obtain ⟨prepPad,hg⟩:=split_code hg
 rw [Fold91.next,qGl FtsSignP.prepare_fits] at hg
 obtain ⟨ownPad,gridPad⟩:=split_code hg
 rw [Fold91.next,qGl FtsSignP.owner_fits] at gridPad
 obtain ⟨grid,jump⟩:=split_code (split_code gridPad).1
 exact ⟨ctrl,(split_code prepPad).1,(split_code ownPad).1,setupAt,
  Walk.linked wCode put hop,qGM rHead,(split_code rSrch).1,(split_code rRetry).1,
  grid,jump,(split_code twinsPad).1,rCarry,(split_code rRead).1⟩
theorem linked_control : Resume.At b.parts.image 0x45cc ∧
  b.GapAt b.parts.image∧b.TailAt b.parts.image:=by
 have fit : b.parts.Fits:=b.fits
 have len : (Resume.code ++ (Row.body ++ b.gap)).length=1473:=by
  rw [List.length_append,List.length_append,Row.body_length,b.length]
  rfl
 have entry : Release.entry b.pref=0x43ac:=by
  rw [Release.entry,Fold91.next,b.pref_length]
  rfl
 obtain ⟨_,children,_,_,_,_,mid,rest,_⟩ :=
  Signer.linked_attempt fit b.pref _ b.tail len rfl 0xf28
   (by change decodeInstruction (0x7290006f : BitVec 32)=_;rfl) (by rw [entry];rfl) entry
 rw [entry] at mid rest
 obtain ⟨resume,rows⟩:=split_code mid
 obtain ⟨_,gap⟩:=split_code rows
 rw [Fold91.next,Row.body_length] at gap
 have g:=b.layout_at (b.parts.hole1_at fit) (b.parts.hole2_at fit) children gap
  (b.parts.put_at fit) (b.parts.hop_at fit)
 have fo:=(b.batch_at fit).1
 exact ⟨Resume.placed resume,g,b.tail_at rest g.carry g.reread fo⟩
theorem linked : b.GapAt b.parts.image∧b.TailAt b.parts.image :=
 b.linked_control.2
theorem suffix (proof : b.Proofs)
  (hdr : HJ b.parts.image 0x4f28 Loop.Row.hlpHeader')
  (scanRank : HJ b.parts.image 0x5114 Loop.Row.scanRankCode)
  (front : HJ b.parts.image 0x53f8 b.gap) (tail : HJ b.parts.image 0x602c b.tail) :
  Suffix b.parts:=by
 have fit : b.parts.Fits:=b.fits
 have entry : Release.entry b.pref=0x43ac:=by
  rw [Release.entry,Fold91.next,b.pref_length]
  rfl
 obtain ⟨_,children,_,_,_,_,_,_,_⟩ :=
  Signer.linked_attempt fit b.pref (Resume.code ++ (Row.body ++ b.gap)) b.tail
   (by rw [List.length_append,List.length_append,Row.body_length,b.length];rfl) rfl 0xf28
   (by change decodeInstruction (0x7290006f : BitVec 32)=_;rfl) (by rw [entry];rfl) entry
 have l:=b.layout_at (b.parts.hole1_at fit) (b.parts.hole2_at fit) children front
  (b.parts.put_at fit) (b.parts.hop_at fit)
 have fo:=(b.batch_at fit).1
 exact @suffix_run b.parts fit l.controller (FtsSignP.owner_run l.owner)
  (FtsSignP.prepare_run l.prepare (FtsSignP.owner_merge l.owner)) ⟨l.init,l.grid,l.jump,l.walk,l.route,proof.search l.search,
   proof.twins l.twins (CodeAt.sub (b.parts.link fit).lower.search.body 29 20 (by decide)),l.retry,b.close_sites proof tail scanRank l.carry l.reread fo l.route.hole
    (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.unrank_tail_at (p:=b.parts) fit)
    (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.convert_tail_at (p:=b.parts) fit)
    (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.seg6_at (p:=b.parts) fit)
    (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.seg5a_at (p:=b.parts) fit)
    (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.seg5b_at (p:=b.parts) fit)
    (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.seg45_at (p:=b.parts) fit)
    (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.dispA_at (p:=b.parts) fit)
    (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.dispB_at (p:=b.parts) fit)
    (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.packStub_at (p:=b.parts) fit)
    hdr
    (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.chains_at (p:=b.parts) fit)
    (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.pathMid_at (p:=b.parts) fit)
    (b.batch_at fit).2
    (Walk.pathBody_at l.walk)
    ((b.parts.link fit).lower.pathHead),proof.range⟩
theorem simulation (proof : b.Proofs) {imgs : Program→Image} (image : imgs .sign=b.parts.image) :
  Signer.Simulation imgs :=
 Signer.simulate_of_suffix b.hole1_length b.hole2_length b.pref_length b.length b.limit b.hole2_disp b.gap_bgp image (b.suffix proof)
theorem sign_ok (proof : b.Proofs) {imgs : Program→Image} (image : imgs .sign=b.parts.image) :
  Top.ProgOkP layout69 imgs .sign :=
 (b.simulation proof image).ok
end Blocks
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
