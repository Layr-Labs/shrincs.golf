import ShrincsGolfCandidate.Match.Machine.RvsPrepare
import ShrincsGolfCandidate.Match.Machine.RvsOwner
import ShrincsGolfCandidate.Match.Machine.RvsCarry
import ShrincsGolfCandidate.Match.Machine.RvsPack
import ShrincsGolfCandidate.Match.Machine.SignTopStrip
import ShrincsGolfCandidate.Match.Machine.HtSignStep
import ShrincsGolfCandidate.Match.Machine.FtsSign
import ShrincsGolfCandidate.Match.Machine.SparseTree
import ShrincsGolfCandidate.Match.ProgramSearchDefs
set_option debug.skipKernelTC true
/-! # Composition of the signer with the sparse search and retry controller -/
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
/-- The suffix of pairedFuel after the sparse top tree, including the
failure path where the message PRF must not be queried. -/
def signRest (sk : SecretKey) (msg : Message) (z : TreeOut × Sparse.Cache) :
    OracleComp HashSpec (Option Sig) := do
  match z.1.top with
  | none => pure none
  | some pair =>
    let a ← hQuery (wirePrfMsg (skPrfOf sk) msg)
    Bud.pairedLoop searchP (Bud.againU fullUP) (skSeedOf sk) msg ⟨pair, z.2⟩ (saltSeed a) M_FTS 0 0 {}
/-- Includes the terminating ECALL on either exit. -/
def cycleBound : Nat := 63449279933
def signResult (spent : Nat) (e : Execution) (o : Option Sig) (blocks _calls : Nat) : Prop :=
  (if e.exit = .success then some (readBuffer e.state 80 S_BYTES) else none) = o ∧
  e.compressions = blocks ∧ spent + e.cycles ≤ cycleBound
/-- A negative result is an explicit HALT with status one, including on a
top-tree miss. Keep the final fetch and status across execution charges. -/
def signHalt (im : Image) (spent : Nat) (e : Execution) (o : Option Sig) (blocks calls : Nat) : Prop :=
  signResult spent e o blocks calls ∧ Loop.Done im e.state o ∧
  e.exit = (if o.isSome then .success else .failure)
/-- Expose the indexed simulation before projecting away the cycle slack.
Every branch of this relation matches the next ideal query exactly. -/
def Simulation (imgs : Program → Image) : Prop :=
  ∀ sk msg, ExecSim (signHalt (imgs .sign) 0)
    (execute (imgs .sign) CYCLE_LIMIT (initialState (Top.sub69 layout69 imgs) .sign (sk,msg)))
    (Bud.pairedIdeal searchP (Bud.againU fullUP) sk msg)
/-- Only successful top searches reach the message PRF and retry loop. -/
def AfterRelease (p : Parts) (pc : BitVec 64) : Prop :=
  ∀ (sk : SecretKey) (msg : Message) (t : RiscvZkvm.Rv64.MachineState)
      (z : TreeOut × Sparse.Cache) (stepsUsed : Nat),
    stepsUsed ≤ Survive.Release.budget →
    Out (Sparse.treeM searchP (skSeedOf sk)) z →
    ∀ q, z.1.top = some q → t.pc = pc + 72 → Ready p t sk msg ⟨q, z.2⟩ →
    ExecSim (signHalt p.image (SFit.layer 3 + 13741673)) (execute p.image (CYCLE_LIMIT - stepsUsed) t)
      (signRest sk msg z)
def body (tail : List (BitVec 32)) :=
  Release.code ++ (Begin.code ++ (Strip.code ++ (Loop.code ++ tail)))
/-- The caller supplies both the shared child search and the digest continuation.
The latter starts immediately after the trial HASH at base + 660. -/
theorem linked {p : Parts} (h : p.Fits) (children tail : List (BitVec 32))
    (rest : p.rest = children ++ body tail) (d : BitVec 21)
    (dec : decodeInstruction p.stop = some (.base (.JAL .x0 d)))
    (target : 0x3484 + signExtend21 d = Release.entry children) :
    let base := Release.entry children
    At p.image base ∧ CodeAt p.image 0x39cc children ∧
    CodeAt p.image (base+72) Begin.code ∧ CodeAt p.image (base+340) Strip.code ∧
    CodeAt p.image (base+544) Loop.code ∧ CodeAt p.image (base+660) tail ∧
    p.image.byteSize = 14320 + 4*(children.length+tail.length) := by
  obtain ⟨rel,child,init,b,size⟩ :=
    Begin.linked h children (Strip.code ++ (Loop.code ++ tail)) rest d dec target
  obtain ⟨strip,loop⟩ := Fold91.split_code b
  change CodeAt p.image (Release.entry children+340+204) (Loop.code ++ tail) at loop
  rw [BitVec.add_assoc] at loop
  obtain ⟨ctl,last⟩ := Fold91.split_code loop
  refine ⟨rel,child,init,strip,ctl,?_,?_⟩
  · change CodeAt p.image (Release.entry children+544+116) tail at last
    rw [BitVec.add_assoc] at last
    exact last
  · rw [size,List.length_append,List.length_append,show Strip.code.length = 51 from rfl,
      show Loop.code.length = 29 from rfl]
    omega
def steps := 67+(1281+Loop.budget M_FTS 0)
def cycles := 202+1305+Loop.budget M_FTS 0
/-- The old once-only price includes the former one-instruction entry.
Substitute the full loader and confirm the margin at the offer caps. -/
def packedOnce := SG_ONCE + (DpBoot.setupCycles - 1)
theorem packed_headroom :
    packedOnce = 283727813 ∧
    packedOnce + (REJ_CAP + 1) * SG_TRY + M_FTS * SFit.trial + 5269230957 = CYCLE_LIMIT ∧
    packedOnce + (REJ_CAP + 1) * (SG_TRY + 42 * SG_OFFERS) + M_FTS * SFit.trial < CYCLE_LIMIT ∧
    CYCLE_LIMIT ≤ packedOnce + (REJ_CAP + 1) * (SG_TRY + 43 * SG_OFFERS) + M_FTS * SFit.trial := by
  repeat' constructor <;> decide
theorem cycle_account :
    SFit.layer 3 + 13741673 + (cycles+1) = cycleBound ∧
    cycleBound + 5270196803 = CYCLE_LIMIT := by
  constructor <;> decide
theorem room : Release.budget + (steps+1) ≤ CYCLE_LIMIT ∧
    SFit.layer 3 + 13741673 + (cycles+1) < CYCLE_LIMIT := by
  constructor <;> decide +kernel
theorem Simulation.cycles_le {imgs : Program → Image} (run : Simulation imgs)
    (hash : Hash) (input : Input Red.Sizes69 .sign) :
    (evalWithAnswerFn hash ((Top.sub69 layout69 imgs).run .sign input)).cycles ≤ cycleBound := by
  obtain ⟨sk,msg⟩ := input
  refine le_of_eq_of_le (eval_run_cycles (Top.sub69 layout69 imgs) .sign (sk,msg) hash) ?_
  have cost := ((run sk msg).eval hash).1.2.2
  rwa [Nat.zero_add] at cost
/-- Sign-branch instance of ProgramSearchDefs.ProgOkS for the paired model.
The program trace must match exactly, including discarded answer reads. -/
def PairedSignerOk (imgs : Program → Image) : Prop :=
  ∀ (h : Hash) (input : Input Red.Sizes69 .sign),
    let r := evalWithAnswerFn h ((Top.sub69 layout69 imgs).run .sign input)
    let ideal := Bud.pairedIdeal searchP (Bud.againU fullUP) input.1 input.2
    r.output = evalWithAnswerFn h ideal ∧
    r.compressions = ShrincsGolfCandidate.S2795.Scheme.compBlocks h ideal ∧
    ShrincsGolfCandidate.S2795.Transfer.calls h ((Top.sub69 layout69 imgs).run .sign input) =
      ShrincsGolfCandidate.S2795.Transfer.calls h ideal ∧
    r.cycles < CYCLE_LIMIT
theorem Simulation.ok {imgs : Program → Image} (run : Simulation imgs) :
    Survive.Signer.PairedSignerOk imgs := by
  rintro hash ⟨sk,msg⟩
  let sub := Top.sub69 layout69 imgs
  have sim := run sk msg
  obtain ⟨out,blocks,_⟩ := (sim.eval hash).1
  exact ⟨(eval_run_output sub .sign (sk,msg) hash).trans out,
    (eval_run_compressions sub .sign (sk,msg) hash).trans blocks,
    (hashCalls_run sub .sign (sk,msg) hash).trans (sim.hashCalls_eq hash),
    lt_of_le_of_lt (run.cycles_le hash (sk,msg)) (by decide)⟩
section
variable {p : Parts} {base : Word} (h : p.Fits)
    (init : CodeAt p.image (base+72) Begin.code)
    (hc : CodeAt p.image (base+544) Loop.code)
    (setup : CodeAt p.image (base+340) Strip.code)
    (miss : Loop.Miss p (base+544)) (attempt : Loop.Attempt p (base+544))
include h init hc setup miss attempt
theorem finish_run (sk : SecretKey) (msg : Message) (s : MachineState)
    (z : TreeOut × Sparse.Cache) (q) (ok : z.1.top = some q) (range : Loop.CacheRange z.2)
    (pos : s.pc = base+72) (ready : Ready p s sk msg ⟨q,z.2⟩) :
    SimRun p.image s (signRest sk msg z) steps (Loop.Post p.image cycles) := by
  rw [signRest,ok]
  refine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.SimRun.bind_flat
    (m₂ := 1281+Loop.budget M_FTS 0) (Begin.salt0_run h init pos ready) ?_
  rintro t x c ⟨last,first,rfl⟩ _
  obtain ⟨u,st,head⟩ := Strip.run h setup (last.trans (BitVec.add_assoc base 72 268)) first
  rw [BitVec.add_assoc] at head
  have tail := Loop.loop_run hc miss attempt (top := ⟨q,z.2⟩) range (Nat.zero_add _) (by decide) head
  refine (SimRun.steps_then st tail).conseq le_rfl ?_
  rintro _ _ _ ⟨c',⟨done,cap⟩,_,rfl⟩ _
  exact ⟨done,by simp only [ExecCost.add,cycles]; omega⟩
theorem after_release : AfterRelease p base := by
  intro sk msg t z n hn out q ok pos ready
  have fuel := room.1
  refine (finish_run h init hc setup miss attempt sk msg t z q ok (Loop.Range.cache_range out) pos ready).halt (by omega) ?_
  rintro u o c ⟨⟨halt,service,status,out⟩,cap⟩ _
  refine ⟨halt,service,⟨?_,rfl,(Nat.add_le_add_left (Nat.add_le_add_right cap 1) _).trans_eq
    cycle_account.1⟩,⟨halt,service,status,out⟩,?_⟩
  · cases o <;> simp [status]
    exact out _ rfl
  · cases o <;> simp [status]
theorem simulate (embeddedAt : CodeAt p.image 0x5144 DpBoot.embedded) {imgs : Program → Image} (image : imgs .sign = p.image)
    (release : At p.image base) (runs : Sr.TopE.Select.Runs p.image 0x3488 0x39cc 0xfa0000) :
    Simulation imgs := by
  intro sk msg
  let sub := Top.sub69 layout69 imgs
  have pick : Sr.TopE.Select.Children p.image 0x3488 0xfa0000 := Sr.TopE.Select.signer_children (p.link h).children runs
  have tree := Release.start_run h embeddedAt release (sub := sub) rfl image pick sk msg
  have sim : ExecSim (signHalt p.image 0)
      (execute p.image CYCLE_LIMIT (initialState sub .sign (sk,msg)))
      (Bud.pairedIdeal searchP (Bud.againU fullUP) sk msg) := by
    have fuel := room.1
    refine tree CYCLE_LIMIT (by omega) (signRest sk msg) (signHalt p.image 0) ?_
    rintro t z c ⟨⟨post,_,bound⟩,out⟩ used
    unfold Release.ResultAt at post
    cases top : z.1.top with
    | none =>
      rw [top] at post
      obtain ⟨halt,service,fail⟩ := post
      have left : 1 ≤ CYCLE_LIMIT - c.steps := by omega
      rw [← Nat.sub_add_cancel left,execute_halt _ halt service,signRest,top]
      refine ExecSim.pure ⟨⟨?_,rfl,?_⟩,⟨halt,service,fail,by simp⟩,?_⟩
      · simp [Execution.charge,fail]
      · rw [Nat.zero_add]
        exact (Nat.add_le_add_right bound 1).trans (by decide)
      · simp [Execution.charge,fail]
    | some q =>
      rw [top] at post
      have finish := after_release h init hc setup miss attempt
      refine (finish sk msg t z c.steps used out q top post.1 post.2).conseq ?_
      rintro e o b n ⟨⟨output,blocks,cost⟩,done⟩
      exact ⟨⟨output,congrArg (c.blocks + ·) blocks,
        by rw [Nat.zero_add]; exact (Nat.add_le_add_right bound _).trans cost⟩,done⟩
  rw [← image] at sim
  exact sim
theorem sign_ok (embeddedAt : CodeAt p.image 0x5144 DpBoot.embedded) {imgs : Program → Image} (image : imgs .sign = p.image)
    (release : At p.image base) (runs : Sr.TopE.Select.Runs p.image 0x3488 0x39cc 0xfa0000) :
    Survive.Signer.PairedSignerOk imgs := by
  exact (simulate h init hc setup miss attempt embeddedAt image release runs).ok
end
/-- The signer entry, including both failure lists and all four digest
rejection branches. The middle of the field decoder is available for
the continuation of a cache miss or a cached subtree. -/
theorem linked_attempt {p : Parts} (h : p.Fits) (children mid rest : List (BitVec 32))
    (len : mid.length = 2092) (bodyEq : p.rest = children ++ body (Loop.tail mid rest))
    (d : BitVec 21) (dec : decodeInstruction p.stop = some (.base (.JAL .x0 d)))
    (target : 0x3484 + signExtend21 d = Release.entry children) :
    let base := Release.entry children
    At p.image base ∧ CodeAt p.image 0x39cc children ∧
    CodeAt p.image (base+72) Begin.code ∧ CodeAt p.image (base+340) Strip.code ∧
    CodeAt p.image (base+544) Loop.code ∧ Loop.At p.image (base+544) ∧
    CodeAt p.image (base+1404) mid ∧ CodeAt p.image (base+9884) rest ∧
    p.image.byteSize = 23544 + 4*(children.length+rest.length) := by
  obtain ⟨entry,child,init,strip,loop,tail,size⟩ :=
    linked h children (Loop.tail mid rest) bodyEq d dec target
  have pos : Release.entry children + 544 + 116 = Release.entry children + 660 :=
    BitVec.add_assoc _ 544 116
  rw [← pos] at tail
  obtain ⟨atLoop,m,r⟩ := Loop.linked len tail
  rw [BitVec.add_assoc] at m r
  refine ⟨entry,child,init,strip,loop,atLoop,m,r,?_⟩
  rw [size]
  simp only [Loop.tail,List.length_append,len,show Loop.Gate.code.length = 74 from rfl,
    show Loop.Fields.start.length = 84 from rfl,show Loop.Short.code.length = 28 from rfl,
    show Loop.Fields.finish.length = 28 from rfl]
  omega
section
variable {p : Parts} (h : p.Fits) (children mid rest : List (BitVec 32))
    (len : mid.length = 2092) (bodyEq : p.rest = children ++ body (Loop.tail mid rest))
    (d : BitVec 21) (dec : decodeInstruction p.stop = some (.base (.JAL .x0 d)))
    (target : 0x3484 + signExtend21 d = Release.entry children)
    {imgs : Program → Image} (image : imgs .sign = p.image)
    (runs : Sr.TopE.Select.Runs p.image 0x3488 0x39cc 0xfa0000)
    (fresh : Loop.Fresh p (Release.entry children+544))
include h len bodyEq dec target image runs fresh
theorem simulate_of_fresh (base : Release.entry children+544 = 0x45cc) (embeddedAt : CodeAt p.image 0x5144 DpBoot.embedded) : Simulation imgs := by
  obtain ⟨entry,_,init,strip,loop,atLoop,_⟩ := linked_attempt h children mid rest len bodyEq d dec target
  exact simulate h init loop strip (Loop.Gate.miss h atLoop.gate)
    (Loop.attempt_of_fresh h base atLoop fresh) embeddedAt image entry runs
end
section
variable {p : Parts} (h : p.Fits) (children trees rest : List (BitVec 32))
    (len : trees.length = 2012)
    (bodyEq : p.rest = children ++ body (Loop.tail (Loop.Resume.code ++ trees) rest))
    (d : BitVec 21) (dec : decodeInstruction p.stop = some (.base (.JAL .x0 d)))
    (target : 0x3484 + signExtend21 d = Release.entry children)
    {imgs : Program → Image} (image : imgs .sign = p.image)
    (runs : Sr.TopE.Select.Runs p.image 0x3488 0x39cc 0xfa0000)
    (work : CodeAt p.image (Release.entry children+1724) trees →
      CodeAt p.image (Release.entry children+9884) rest →
      Loop.Resume.Trees p (Release.entry children+544) ∧ CodeAt p.image 0x5144 DpBoot.embedded)
include h len bodyEq dec target image runs work
/-- Install the retry exits in the first 80 words of the decoder gap. -/
theorem simulate_of_trees (base : Release.entry children+544 = 0x45cc) : Simulation imgs := by
  have size : (Loop.Resume.code ++ trees).length = 2092 := by
    rw [List.length_append,len,show Loop.Resume.code.length = 80 from rfl]
  obtain ⟨_,_,_,_,_,_,mid,tail,_⟩ := linked_attempt h children _ rest size bodyEq d dec target
  have embeddedAt : CodeAt p.image 0x5144 DpBoot.embedded := by
    have addr : Release.entry children+544+860 = Release.entry children+1404 := BitVec.add_assoc _ 544 860
    rw [← addr] at mid
    obtain ⟨_,start⟩ := Loop.Resume.linked mid
    rw [BitVec.add_assoc] at start
    exact (work start tail).2
  exact simulate_of_fresh h children _ rest size bodyEq d dec target image runs
    (Loop.Resume.fresh_at h (fun x y => (work x y).1) mid tail) base embeddedAt
end
open Sr.TopE.Select.Fallback (signerTail signer_runs)
/-- The postorder traversal is the first block after startup. Its return
jumps back to the T3 matcher, before the retry space is leased. -/
theorem scheduled {p : Parts} (h : p.Fits) {suffix : List (BitVec 32)}
    (bodyEq : p.rest = signerTail ++ suffix) :
    Sr.TopE.Select.Runs p.image 0x3488 0x39cc 0xfa0000 := by
  have rest := (p.link h).rest
  rw [bodyEq] at rest
  apply signer_runs
  exact (Fold91.split_code rest).1
section
variable {p : Parts} (h : p.Fits) (trees rest : List (BitVec 32))
    (len : trees.length = 2012)
    (bodyEq : p.rest = signerTail ++ body (Loop.tail (Loop.Resume.code ++ trees) rest))
    (stop : p.stop = 0x7290006f) {imgs : Program → Image} (image : imgs .sign = p.image)
    (work : CodeAt p.image (0x43ac+1724) trees → CodeAt p.image (0x43ac+9884) rest →
      Loop.Resume.Trees p (0x43ac+544) ∧ CodeAt p.image 0x5144 DpBoot.embedded)
include h len bodyEq stop image work
theorem simulate_scheduled : Simulation imgs := by
  have entry : Release.entry signerTail = 0x43ac := by
    rw [Release.entry,Fold91.next,signerTail,Sr.TopE.Select.Fallback.schedule_length]
    rfl
  exact simulate_of_trees h signerTail trees rest len bodyEq 0xf28 (by rw [stop]; rfl)
    (by rw [entry]; rfl) image (scheduled h bodyEq) (by rw [entry]; exact work) (by rw [entry]; rfl)
theorem sign_scheduled : Survive.Signer.PairedSignerOk imgs :=
  (simulate_scheduled h trees rest len bodyEq stop image work).ok
end
/-- The suffix after the last carry starts at 0x54bc. The 53 reserved
words in the old offer gap keep the packed search at its linked address. -/
def parts (gap tail : List (BitVec 32)) (fOpen : List (BitVec 32) := []) : Parts :=
  ⟨[19],(fOpen ++ List.replicate 52 19).take 52,0x1080306f,0x5290206f,0x7290006f,Loop.Row.exit,
    signerTail ++ body (Loop.tail (Loop.Resume.code ++ (Loop.Row.body ++ gap)) (tail ++ Mid.SignPack.core)),Mid.Pack.pool⟩
theorem parts_layout (gap tail : List (BitVec 32)) (fOpen : List (BitVec 32) := []) :
    Loop.Row.Layout (parts gap tail fOpen) :=
  ⟨rfl,rfl,rfl,rfl⟩
variable {gap tail fOpen : List (BitVec 32)}
theorem parts_length (len : gap.length = 1351) :
    (parts gap tail fOpen).rest.length = 3161 + tail.length := by
  simp only [parts,signerTail,Sr.TopE.Select.Fallback.schedule_length,body,Loop.tail,
    List.length_append,Loop.Row.body_length,len,Mid.SignPack.core_len,
    show Release.code.length = 18 from rfl,show Begin.code.length = 67 from rfl,
    show Strip.code.length = 51 from rfl,show Loop.code.length = 29 from rfl,
    show Loop.Gate.code.length = 74 from rfl,show Loop.Fields.start.length = 84 from rfl,
    show Loop.Short.code.length = 28 from rfl,show Loop.Resume.code.length = 80 from rfl,
    show Loop.Fields.finish.length = 28 from rfl]
  omega
theorem parts_fit (len : gap.length = 1351) (limit : tail.length = 867)
    (hslot : CodeAt (parts gap tail fOpen).runtime Mid.SignPack.holePC Mid.SignPack.signSlot) :
    (parts gap tail fOpen).Fits := by
  let front := signerTail ++ body (Loop.tail (Loop.Resume.code ++ (Loop.Row.body ++ gap)) tail)
  have size := @parts_length gap tail fOpen len
  have plen : (parts gap tail fOpen).rest = front ++ Mid.SignPack.core := by
    simp only [parts,front,body,Loop.tail,List.append_assoc]
  have frontLen : front.length = 3970 := by
    rw [plen,List.length_append,Mid.SignPack.core_len] at size
    omega
  have extraLen : (parts gap tail fOpen).extra.length = 36016 := Mid.Pack.pool_len
  refine ⟨by simp only [parts,List.length_cons,List.length_nil,List.length_take,
      List.length_append,List.length_replicate]; omega,?_,?_,?_,?_,extraLen,rfl,
      ⟨front,frontLen,plen⟩,hslot⟩
  · rw [extraLen]; decide
  · rw [extraLen]
  · rw [size,limit,extraLen]; decide
  · rw [size,limit]
theorem parts_size (len : gap.length = 1351) (limit : tail.length = 867)
    (hslot : CodeAt (parts gap tail fOpen).runtime Mid.SignPack.holePC Mid.SignPack.signSlot) :
    (parts gap tail fOpen).image.byteSize = 29772 :=
by
  have fit : (parts gap tail fOpen).Fits := parts_fit len limit hslot
  rw [(parts gap tail fOpen).byteSize fit, fit.words]
/-- The 52-word batch hole of the lower image starts at 0x1c48; its prefix is `fOpen`. -/
theorem parts_batch_at (fit : (parts gap tail fOpen).Fits) (hf : fOpen.length ≤ 52) :
    CodeAt (parts gap tail fOpen).image 0x1c48 fOpen := by
  have hb : (parts gap tail fOpen).body.length < 2 ^ 32 := by
    have cap := ((parts gap tail fOpen).runtime_valid fit).1
    rw [(parts gap tail fOpen).image_eq,Link.convert_byteSize] at cap
    unfold MAX_PROGRAM_BYTES at cap
    omega
  have hm := Link.fallback_length (parts gap tail fOpen).scan (parts gap tail fOpen).batch fit.space
  have hc : CodeAt (parts gap tail fOpen).runtime
      (Link.fallbackRoot Sr.UO.offerPre (parts gap tail fOpen).scan + 268#64)
      (parts gap tail fOpen).batch := by
    rw [(parts gap tail fOpen).image_eq]
    refine (Link.fallback_code Sr.UO.offerPre _ _
      (parts gap tail fOpen).scan (parts gap tail fOpen).batch fit.space ?_).2.2.2.2.1
    rw [← Link.wots_length Sr.UO.offerPre _ _ hm]
    exact hb
  change CodeAt _ 0x1c48 _ at hc
  have hc' := (parts gap tail fOpen).lift_at hc (by decide)
  have sub := CodeAt.sub hc' 0 fOpen.length (by
    change 0 + fOpen.length ≤ ((fOpen ++ List.replicate 52 19).take 52).length
    simp only [List.length_take,List.length_append,List.length_replicate]; omega)
  have e : (((fOpen ++ List.replicate 52 19).take 52).drop 0).take fOpen.length = fOpen := by
    rw [List.drop_zero,List.take_take,Nat.min_eq_left hf,List.take_left' rfl]
  change CodeAt _ 0x1c48 ((((fOpen ++ List.replicate 52 19).take 52).drop 0).take fOpen.length) at sub
  rw [e] at sub
  exact sub
section
variable (len : gap.length = 1351) (limit : tail.length = 867)
    (hslot : CodeAt (parts gap tail fOpen).runtime Mid.SignPack.holePC Mid.SignPack.signSlot)
    {imgs : Program → Image} (image : imgs .sign = (parts gap tail fOpen).image)
    (work : let p := parts gap tail fOpen
      (∀ k, Loop.Row.At p k) → CodeAt p.image 0x544c (Loop.Carry.code 0) →
      CodeAt p.image 0x54bc gap → CodeAt p.image 0x6a48 tail → Loop.Resume.Trees p 0x45cc)
include len limit hslot image work
theorem simulate_parts : Simulation imgs := by
  have fit : (parts gap tail fOpen).Fits := parts_fit len limit hslot
  refine simulate_scheduled fit (Loop.Row.body ++ gap) (tail ++ Mid.SignPack.core) ?_ rfl rfl image ?_
  · rw [List.length_append,Loop.Row.body_length,len]
  intro rows post
  obtain ⟨hc,last⟩ := Fold91.split_code rows
  rw [Fold91.next,Loop.Row.body_length] at last
  obtain ⟨placed,carry⟩ := Loop.Row.linked (parts_layout gap tail fOpen) hc
  exact ⟨work placed carry last (Fold91.split_code post).1, Loop.Row.embedded_at hc⟩
theorem parts_ok : Survive.Signer.PairedSignerOk imgs :=
  (simulate_parts len limit hslot image work).ok
end
section
variable (len : gap.length = 1351) (limit : tail.length = 867)
    (hslot : CodeAt (parts gap tail fOpen).runtime Mid.SignPack.holePC Mid.SignPack.signSlot)
    {imgs : Program → Image} (image : imgs .sign = (parts gap tail fOpen).image)
    (work : let p := parts gap tail fOpen
      CodeAt p.image 0x54bc gap → CodeAt p.image 0x6a48 tail → Loop.Row.Suffix p)
include len limit hslot image work
theorem simulate_of_suffix : Simulation imgs := by
  refine simulate_parts len limit hslot image ?_
  intro p hc carry front back
  have fit : (parts gap tail fOpen).Fits := parts_fit len limit hslot
  exact @Loop.Row.trees (parts gap tail fOpen) fit (parts_layout gap tail fOpen) hc carry
    (Loop.Row.finish_of_suffix fit (work front back))
theorem sign_of_suffix : Survive.Signer.PairedSignerOk imgs :=
  (simulate_of_suffix len limit hslot image work).ok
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
/-- After the F rounds the lower-layer records, pointers and retry data
are still available in the machine that starts the eighth search. -/
structure Retained (p : Parts) (gd : PairedVerify.Item) (sk : SecretKey) (msg : Message) (top : Scheme.Top)
    (x : BitVec 256) (fuel i j : Nat) (c : PrefixCache)
    (w2 w1 w0 : Selected) (a2 a1 a0 : Active) (t : MachineState) : Prop where
  saved : Resume.Saved p t sk msg top x fuel i j gd.pos
  pending : Resume.Pending t j c
  digest : Mid.DigMem t gd
  two : Held 2 gd w2 a2 t (t.getMem (Carry.slot 2))
  one : Held 1 gd w1 a1 t (t.getMem (Carry.slot 1))
  zero : Held 0 gd w0 a0 t (t.getMem (Carry.slot 0))
  carry : t.getMem 0x1a038 = w (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2
variable {p : Parts} {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
  {fuel i j : Nat} {gd : PairedVerify.Item} {c : PrefixCache} {w2 w1 w0 : Selected} {a2 a1 a0 : Active}
  {s t : MachineState} {o : Mid.Sign.OwnerOut}
/-- The F search may reuse the T3 workspace between the cache and the
retry heaps. The active traces and the three winner pointers stay live. -/
def Stable (s t : MachineState) := ∀ q : Word,
  q.toNat < 80 ∨ (0x10000 ≤ q.toNat ∧ q.toNat < 0x40000) ∨
    (0x100000 ≤ q.toNat ∧ q.toNat < 0x700000) ∨
    (0xb80000 ≤ q.toNat ∧ q.toNat < 0xeda000) ∨ 0xfa0000 ≤ q.toNat →
      t.getMem q = s.getMem q
theorem Retained.keep (fit : p.Fits)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s)
    (keep : Stable s t) (dig : Mid.DigMem t gd) :
    Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t := by
  have held {r : Fin 3} {win : Selected} {active : Active}
      (h : Held r gd win active s (s.getMem (Carry.slot r.castSucc))) :
      Held r gd win active t (t.getMem (Carry.slot r.castSucc)) := by
    rw [keep _ (by fin_cases r <;> decide)]
    apply h.keep
    · have := FreshRows.slab_room r
      intro q lo hi
      apply keep; omega
    · intro k hk q hq
      obtain ⟨ll,lr,lim,_⟩ := Store.bounds r hk
      apply keep; omega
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
    Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t := by
  refine Retained.keep fit ⟨input.saved,input.pending,input.digest,input.two,input.one,input.zero,input.carry⟩
    ?_ (Mid.Sign.dig_frame ready.frame ?_ input.digest)
  · intro q hq
    apply ready.frame
    simp [Mid.Sign.rdR,slotA]
    omega
  · intro n lo mid hi
    simp [Mid.Sign.rdR,slotA]
    omega
/-- Restrict a loaded byte array to a word-aligned prefix or suffix. -/
theorem loaded_prefix {a : Nat} {xs ys : List Byte} (h : DataAt (xs ++ ys) a t)
    (len : xs.length % 8 = 0) : DataAt xs a t := by
  intro i hi
  have v := h i (by rw [List.length_append]; omega)
  rw [Machine.drop_take_left (by omega)] at v
  exact v
theorem loaded_suffix {a n b : Nat} {xs ys : List Byte} (h : DataAt xs a t)
    (atBase : a+n = b) (aligned : n%8 = 0) (part : xs.drop n = ys) : DataAt ys b t := by
  subst ys b
  intro i hi
  rw [List.length_drop] at hi
  have v := h (n/8+i) (by omega)
  rw [show 8*(n/8+i) = n+8*i by omega,← Nat.add_assoc,← List.drop_drop] at v
  exact v
/-- All three F tables follow the four lower search books in the linked image. -/
theorem f_loaded (fit : p.Fits) (data : DataAt p.runtime.data (dataBase p.runtime) t)
    {u : Nat} (hu : u = 4 ∨ u = 5 ∨ u = 6) : DataAt (fTable u) (fAddr u) t := by
  let extra := p.extra ++ Sr.UO.Retry.Lower.books
  obtain ⟨le,al⟩ := p.data_fit fit
  obtain ⟨_,_,_,pos,eq⟩ := Link.linked (Link.conversions p.body) extra le al
  have all : DataAt fTables RO_SEARCH_F t := by
    refine loaded_prefix (ys := signDataSections.flatMap Prod.snd) ?_ (by rw [fTables_length])
    exact loaded_suffix (n := 74624 + extra.length) data ((Nat.add_assoc _ _ _).symm.trans pos)
      (by change extra.length%16 = 0 at al; omega) eq
  have len (k : Nat) : (fTable k).length%8 = 0 := by rw [fTable_length]; omega
  have l4 := fTable_length 4
  have l5 := fTable_length 5
  unfold fTables at all
  have mid : DataAt (fTable 5 ++ fTable 6) (fAddr 5) t :=
    loaded_suffix all (n := (fTable 4).length) (by rw [l4]; rfl) (len _) List.drop_left
  rcases hu with rfl | rfl | rfl
  · exact loaded_prefix all (len _)
  · exact loaded_prefix mid (len _)
  · exact loaded_suffix mid (n := (fTable 5).length) (by rw [l5]; rfl) (len _) List.drop_left
theorem search_inputs (fit : p.Fits)
    (old : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : Mid.Sign.Ready s t gd o) :
    DataAt (fTable gd.pos.uLog) (fAddr gd.pos.uLog) t ∧
    Sr.UO.Guard.Describes gd.pos.uLog 0 (ftsShape gd.pos.uLog) ∧
    (∀ d < 3, (PairedVerify.digits PairedVerify.books gd 0).getD d 0 ≤ CodeW.cap 0 d ∧
      t.getMem (0x1240 + w (8*d)) = w ((PairedVerify.digits PairedVerify.books gd 0).getD d 0)) ∧
    (∀ i < fTips gd.pos.uLog, NodeAt t (w (0xc0000+64*i)) (o.1.getD i 0).1 ∧
      NodeAt t (w (0xc0020+64*i)) (o.1.getD i 0).2) := by
  have u := FtsSignP.uLog_mem gd.pos
  refine ⟨f_loaded fit old.saved.inp.1 u,Sr.UO.Guard.describes_fts (by omega),?_,?_⟩
  · intro d hd
    have caps := Mid.Sign.RvsOwn.owner_caps gd 0 (gd.owner 0) (by decide)
    have len : d < (Mid.ownerDigits gd 0 (gd.owner 0)).length := by
      rw [caps.1]
      exact lt_of_lt_of_le hd (show 3 ≤ 4 by decide)
    exact ⟨caps.2.2 d len,out.digits d len⟩
  · intro i hi
    have h := out.tops i (by rw [out.length]; exact hi)
    rw [show 0xc0000+64*i+32 = 0xc0020+64*i by omega] at h
    exact h
def after (sk : SecretKey) (top : Scheme.Top) (x : BitVec 256) (i : Nat)
    (gd : PairedVerify.Item) (c : PrefixCache) (w2 w1 w0 : Selected) (a2 a1 a0 : Active)
    (o : Mid.Sign.OwnerOut) : OracleComp HashSpec Outcome := do
  let cr := (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2
  let k := gd.pos.uLog + 3
  let ctx := ftsCtx gd.pos.nat o.1 (PairedVerify.digits PairedVerify.books gd 0)
  let r ← fullUP (upCtx ctx k 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
    (PairedVerify.choose0 cr) (ftsShape gd.pos.uLog) k
  let some (f,d0) ← askFts gd (r.map fun v =>
      (openFts (PairedVerify.old gd) v.1 o.2.1 o.2.2, (HT0.checked cr v.2).getD []))
    | return .inl (c.mark gd.pos 0)
  let o3 ← signTopM (skSeedOf sk) top gd.pos w2.word
  let os := [PairedVerify.NewRow.openLayer gd.pos 0 w0 a0 d0,PairedVerify.NewRow.openLayer gd.pos 1 w1 a1 w0.word,
    PairedVerify.NewRow.openLayer gd.pos 2 w2 a2 w1.word,o3]
  return .inr (encodeSig (mkSig (saltAt (saltSeed x) i) gd.pos f fun k => os.getD k o3))
theorem last_eq : last sk top x i gd c w2 w1 w0 a2 a1 a0 =
    PairedVerify.signRounds (skSeedOf sk) gd ROUNDS [] >>= after sk top x i gd c w2 w1 w0 a2 a1 a0 := by
  rw [last,fts_again]
  simp only [pairedOffer,bind_assoc]
  refine bind_congr fun ⟨tops,g,eds⟩ => ?_
  simp only [after,pure_bind]
  rfl
def AfterRounds (p : Parts) : Prop :=
  ∀ {sk msg top x fuel i j gd c w2 w1 w0 a2 a1 a0 s t o},
    CacheRange top.cache → i+fuel = M_FTS → j ≤ REJ_CAP →
    Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t →
    Mid.Sign.Ready s t gd o →
    SimRun p.image t (after sk top x i gd c w2 w1 w0 a2 a1 a0 o) 457838617
      (post p gd sk msg top x fuel i j 346399206)
/-- The F caller hands the empty queues to the lazy walk. The guard, edge
and digit statements now refer to the machine after the table expansion. -/
structure SearchReady (gd : PairedVerify.Item) (o : Mid.Sign.OwnerOut) (t : MachineState) : Prop where
  pc : t.pc = 0x6244
  stack : t.getReg .x2 = 0xfa0000
  desc : Sr.UO.Guard.Grid.Descriptors gd.pos.uLog t
  tree : Sr.Packed.TreeAt (Sr.UO.Guard.Grid.plan gd.pos.uLog) t (ftsShape gd.pos.uLog) 1
    (PSt.init (ftsShape gd.pos.uLog))
  digits : ∀ d < 3, (PairedVerify.digits PairedVerify.books gd 0).getD d 0 ≤ CodeW.cap 0 d ∧
    t.getMem (0x1240 + w (8*d)) = w ((PairedVerify.digits PairedVerify.books gd 0).getD d 0)
  tops : TopsAt t 0xc0000 o.1
  length : o.1.length = fTips gd.pos.uLog
  guard : NodeAt t (w (slotA 0)) o.2.1
  size : o.2.2.length = 43
  edges : ∀ i < 43, NodeAt t (w (slotA (4+i))) (o.2.2.getD i 0)
  rows : ∀ d < gd.pos.uLog+4, ∀ z < 2^d, Sr.UO.Guard.Grid.Row t gd.pos.uLog d z
  clear : ∀ k < 49152, t.getMem (w (0x9e0000+8*k)) = 0
def AfterGrid (p : Parts) : Prop :=
  ∀ {sk msg top x fuel i j gd c w2 w1 w0 a2 a1 a0 t o},
    CacheRange top.cache → i+fuel = M_FTS → j ≤ REJ_CAP →
    Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t → SearchReady gd o t →
    SimRun p.image t (after sk top x i gd c w2 w1 w0 a2 a1 a0 o) 457677646
      (post p gd sk msg top x fuel i j 346238235)
open Sr.UO.Guard.Grid in
theorem grid_run (fit : p.Fits) (hc : CodeAt p.image 0x6174 Sr.UO.Guard.Grid.code)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : Mid.Sign.Ready s t gd o) :
    ∃ v, Steps p.image t (Sr.UO.Guard.Grid.charge gd.pos.uLog) (Sr.UO.Guard.Grid.charge gd.pos.uLog) v ∧
      Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 v ∧ SearchReady gd o v := by
  have u := FtsSignP.uLog_mem gd.pos
  have hu : 4 ≤ gd.pos.uLog := by omega
  have hv : gd.pos.uLog ≤ 6 := by omega
  obtain ⟨data,_,dg,_⟩ := search_inputs fit input out
  obtain ⟨v,run,pc,b⟩ := Sr.UO.Guard.Grid.run hc out.pos hu hv input.digest.uLog data
  have node {n : Nat} {y : ShrincsGolfCandidate.S2795.Node}
      (bound : n+16 < 0x40040 ∨ 0x50000 ≤ n ∧ n+16 < 0x9e0000) :
      NodeAt t (w n) y → NodeAt v (w n) y :=
    FtsSignP.node_frame b.frame (by omega) (by simp [Sr.UO.Guard.Grid.writes]; omega)
  refine ⟨v,run,input.keep fit ?_ (Mid.Sign.dig_frame b.frame ?_ input.digest),
    pc,b.sp.trans out.stack,b.descriptors hu hv,b.tree hu hv,?_,?_,out.length,
    node (by decide) out.guard,out.size,fun k hk => node (by unfold slotA; omega) (out.edges k hk),b.rows,b.clear⟩
  · intro q hq
    apply b.frame
    simp [Sr.UO.Guard.Grid.writes]; omega
  · intro n lo mid hi
    simp [Sr.UO.Guard.Grid.writes]; omega
  · intro d hd
    refine ⟨(dg d hd).1,(b.frame _ ?_).trans (dg d hd).2⟩
    interval_cases d <;> simp [Sr.UO.Guard.Grid.writes,w]
  · intro k hk
    have le := (Sr.UO.Guard.guard_room hu (by omega)).2.2.2.2.2.2.1
    change 0xc0000 + 64*(8*gd.pos.U) ≤ 0xc8000 at le
    have := out.length
    exact ⟨node (by omega) (out.tops k hk).1,node (by omega) (out.tops k hk).2⟩
theorem guard_blocks (fit : p.Fits) :
    Sr.UO.Guard.Blocks p.image ∧
      CodeAt p.image 0x2414 Sr.UO.Guard.pickCode := by
  have bound : 1815+p.tail.length < 2^32 := by
    have := fit.limit
    unfold MAX_PROGRAM_BYTES at this
    rw [p.length]; omega
  obtain ⟨_,_,blocks,pick,_⟩ := Sr.UO.Retry.Lower.linked p.scan p.batch Starts.bootJump
    p.fail p.win p.tail p.extra fit.space bound
  exact ⟨p.lift_guard blocks,p.lift_at pick (by decide)⟩
/-- State at the parent dispatch. The guard subroutine temporarily owns
the word at sp+120. Both search exits must restore the retry stack. -/
structure WalkReady (gd : PairedVerify.Item) (o : Mid.Sign.OwnerOut) (t : MachineState) : Prop where
  pc : t.pc = 0x64b8
  here : Sr.Packed.Here t 1
  desc : Sr.UO.Guard.Grid.Descriptors gd.pos.uLog t
  tree : Sr.Packed.TreeAt (Sr.UO.Guard.Grid.plan gd.pos.uLog) t (ftsShape gd.pos.uLog) 1
    (PSt.init (ftsShape gd.pos.uLog))
  args : ∀ d < 3, Sr.UO.Guard.Grid.Walk.Input t gd.pos.nat d (PairedVerify.digits PairedVerify.books gd 0)
  tops : TopsAt t 0xc0000 o.1
  length : o.1.length = fTips gd.pos.uLog
  guard : NodeAt t (w (slotA 0)) o.2.1
  size : o.2.2.length = 43
  edges : ∀ i < 43, NodeAt t (w (slotA (4+i))) (o.2.2.getD i 0)
theorem WalkReady.env (ready : WalkReady gd o t) :
    Sr.UO.Guard.Grid.Walk.Env t gd.pos.uLog gd.pos.nat o.1 (PairedVerify.digits PairedVerify.books gd 0) := by
  have lg := FtsSignP.uLog_mem gd.pos
  exact ⟨by omega,by omega,ready.desc,ready.args,ready.tops,ready.length⟩
def AfterEnter (p : Parts) : Prop :=
  ∀ {sk msg top x fuel i j gd c w2 w1 w0 a2 a1 a0 t o},
    CacheRange top.cache → i+fuel = M_FTS → j ≤ REJ_CAP →
    Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t → WalkReady gd o t →
    SimRun p.image t (after sk top x i gd c w2 w1 w0 a2 a1 a0 o) 457677636
      (post p gd sk msg top x fuel i j 346238225)
open Sr.UO.Guard.Grid in
theorem walk_entry_frame (fit : p.Fits) (hc : Sr.UO.Guard.Grid.Walk.At p.image)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : SearchReady gd o t) :
    ∃ v, Steps p.image t 10 10 v ∧ MemEqOutside [(0xf90078,0xf90080)] t v ∧
      Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 v ∧ WalkReady gd o v := by
  obtain ⟨v,run,pc,fixed,here,frame⟩ := Walk.enter_run hc out.pc
  have u := FtsSignP.uLog_mem gd.pos
  have hu : 4 ≤ gd.pos.uLog := by omega
  have hv : gd.pos.uLog ≤ 6 := by omega
  have keep (q : Word) (hq : q.toNat < 0xf90078) : v.getMem q = t.getMem q :=
    frame q (by simp; omega)
  have built : Built v v gd.pos.uLog := by
    refine ⟨?_,?_,rfl,fun _ _ => rfl⟩
    · intro d hd z hz
      have lim := (Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans (width hu hv).1
      rw [pow_succ] at lim
      refine (out.rows d hd z hz).keep ?_ (by omega)
      intro q _ hi
      apply keep
      unfold Sr.Packed.stateAddr at hi
      omega
    · intro k hk
      exact (keep _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (out.clear k hk)
  have node {n : Nat} {y : ShrincsGolfCandidate.S2795.Node} (bound : n+16 < 0xf90078) :
      NodeAt t (w n) y → NodeAt v (w n) y :=
    FtsSignP.node_frame frame (by omega) (by simp; omega)
  have dg := Mid.Sign.dig_frame frame (by intro n h1 h2 h3; simp; omega) input.digest
  refine ⟨v,run,frame,input.keep fit ?_ dg,pc,here,built.descriptors hu hv,built.tree hu hv,?_,?_,
    out.length,node (by decide) out.guard,out.size,
    fun k hk => node (by unfold slotA; omega) (out.edges k hk)⟩
  · intro q hq
    apply frame
    simp; omega
  · intro d hd
    refine ⟨fixed,dg.pos,(keep _ ?_).trans (out.digits d hd).2,(out.digits d hd).1,?_⟩
    · interval_cases d <;> decide
    · have h0 : gd.pos.lf0.val < 512 := gd.pos.lf0.isLt
      have h1 : gd.pos.lf1.val < 992 := gd.pos.lf1.isLt
      have h2 : gd.pos.lf2.val < 512 := gd.pos.lf2.isLt
      have h3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
      unfold HTPos.nat
      omega
  · intro k hk
    have lim : o.1.length ≤ 512 := by
      rw [out.length,fTips]
      rcases u with h|h|h <;> rw [h] <;> decide
    exact ⟨node (by omega) (out.tops k hk).1,node (by omega) (out.tops k hk).2⟩
open Sr.UO.Guard.Grid in
theorem walk_entry (fit : p.Fits) (hc : Sr.UO.Guard.Grid.Walk.At p.image)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : SearchReady gd o t) :
    ∃ v, Steps p.image t 10 10 v ∧
      Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 v ∧ WalkReady gd o v := by
  obtain ⟨v,run,_,st,ready⟩ := walk_entry_frame fit hc input out
  exact ⟨v,run,st,ready⟩
theorem after_of_enter (fit : p.Fits) (hc : Sr.UO.Guard.Grid.Walk.At p.image)
    (cont : AfterEnter p) : AfterGrid p := by
  intro sk msg top x fuel i j gd c w2 w1 w0 a2 a1 a0 t o range total cap input out
  obtain ⟨v,run,st,ready⟩ := walk_entry fit hc input out
  refine (SimRun.steps_then run (cont range total cap st ready)).conseq le_rfl ?_
  rintro w y k ⟨b,⟨bill,result⟩,_,rfl⟩ _
  exact ⟨by simp only [ExecCost.add]; omega,result⟩
theorem after_of_grid (fit : p.Fits) (hc : CodeAt p.image 0x6174 Sr.UO.Guard.Grid.code)
    (cont : AfterGrid p) : AfterRounds p := by
  intro sk msg top x fuel i j gd c w2 w1 w0 a2 a1 a0 s t o range total cap input out
  obtain ⟨v,run,st,ready⟩ := grid_run fit hc input out
  have u := FtsSignP.uLog_mem gd.pos
  have price := Sr.UO.Guard.Grid.charge_le (u := gd.pos.uLog) (by omega) (by omega)
  refine (SimRun.steps_then run (cont range total cap st ready)).conseq (by omega) ?_
  rintro w y k ⟨b,⟨bill,result⟩,_,rfl⟩ _
  exact ⟨by simp only [ExecCost.add]; omega,result⟩
theorem suffix_of_rounds (fit : p.Fits) (hc : Mid.Sign.At p.image)
    (hO : Mid.Sign.OwnerRun p.image) (hP : Mid.Sign.RowRun p.image)
    (cont : AfterRounds p) : Suffix p := by
  intro sk msg top x fuel i j gd c w2 w1 w0 a2 a1 a0 s range total cap input
  have inp := input.saved.inp
  have sd : SkSeedInMem s (skSeedOf sk) :=
    ⟨(inp.2.1 2 (by decide)).trans (seed_lo sk),(inp.2.1 3 (by decide)).trans (seed_hi sk)⟩
  have call := Mid.Sign.rounds_run hc hO hP input.pc ⟨(p.data_at fit inp.1).2.1,(p.table_at fit inp.1).1⟩ input.digest sd
  rw [last_eq]
  refine Mid.Sign.passBind call (m₂ := 457838617) ?_ (by decide)
  rintro t o k ⟨out,_,cy⟩
  refine (cont range total cap (retain fit input out) out).conseq le_rfl ?_
  rintro u y b ⟨hy,h⟩ _
  exact ⟨(Nat.add_le_add cy hy).trans (by decide),h⟩
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000
theorem sign_of_rounds {suffix tail : List (BitVec 32)} (len : suffix.length = 1265)
    (limit : tail.length = 867)
    (hslot : CodeAt (parts (Mid.Sign.controller ++ suffix) tail).runtime Mid.SignPack.holePC Mid.SignPack.signSlot)
    {imgs : Program → Image}
    (image : imgs .sign = (parts (Mid.Sign.controller ++ suffix) tail).image)
    (work : let p := parts (Mid.Sign.controller ++ suffix) tail
      CodeAt p.image 0x5614 suffix → CodeAt p.image 0x6a48 tail →
      Mid.Sign.OwnerRun p.image ∧ Mid.Sign.RowRun p.image ∧ Loop.Row.AfterRounds p) :
    Survive.Signer.PairedSignerOk imgs := by
  have size : (Mid.Sign.controller ++ suffix).length = 1351 := by
    rw [List.length_append,Mid.Sign.controller_length,len]
  refine sign_of_suffix size limit hslot image ?_
  intro p front back
  obtain ⟨hc,rem⟩ := Fold91.split_code front
  obtain ⟨ho,hp,cont⟩ := work rem back
  exact Loop.Row.suffix_of_rounds (parts_fit size limit hslot) hc ho hp cont
/-- Keep the three entry points fixed even when a routine shrinks. -/
def pad (n : Nat) (xs : List (BitVec 32)) := xs ++ List.replicate (n - xs.length) 19
theorem pad_length {n : Nat} {xs : List (BitVec 32)} (h : xs.length ≤ n) :
    (pad n xs).length = n := by
  rw [pad,List.length_append,List.length_replicate]
  omega
def fGap (row owner search : List (BitVec 32)) :=
  Mid.Sign.controller ++ (pad 424 row ++ (pad 304 owner ++ pad 537 search))
variable {row owner search tail : List (BitVec 32)}
theorem fGap_length (hr : row.length ≤ 424) (ho : owner.length ≤ 304)
    (hs : search.length ≤ 537) : (fGap row owner search).length = 1351 := by
  simp only [fGap,List.length_append,Mid.Sign.controller_length,
    pad_length hr,pad_length ho,pad_length hs]
theorem fGap_linked {im : Image} (hr : row.length ≤ 424) (ho : owner.length ≤ 304)
    (hc : CodeAt im 0x54bc (fGap row owner search)) :
    Mid.Sign.At im ∧ CodeAt im 0x5614 row ∧ CodeAt im 0x5cb4 owner ∧ CodeAt im 0x6174 search := by
  obtain ⟨ctrl,rest⟩ := Fold91.split_code hc
  obtain ⟨prep,rest⟩ := Fold91.split_code rest
  obtain ⟨own,final⟩ := Fold91.split_code rest
  rw [Fold91.next,pad_length hr] at own
  rw [Fold91.next,pad_length ho,Fold91.next,pad_length hr] at final
  exact ⟨ctrl,(Fold91.split_code prep).1,(Fold91.split_code own).1,(Fold91.split_code final).1⟩
/-- This conclusion is the two-placement obligation used by the certificate. -/
theorem fGap_runs (hr : row.length ≤ 424) (ho : owner.length ≤ 304)
    (hs : search.length ≤ 537) (limit : tail.length = 867)
    (hslot : CodeAt (parts (fGap row owner search) tail).runtime Mid.SignPack.holePC Mid.SignPack.signSlot)
    (prep : ∀ {im : Image}, CodeAt im 0x5614 row → Mid.Sign.RowRun im)
    (own : ∀ {im : Image}, CodeAt im 0x5cb4 owner → Mid.Sign.OwnerRun im)
    (cont : let p := parts (fGap row owner search) tail
      CodeAt p.image 0x6174 search → CodeAt p.image 0x6a48 tail → Loop.Row.AfterRounds p) :
    let p := parts (fGap row owner search) tail
    CodeAt p.image 0x54bc (fGap row owner search) → CodeAt p.image 0x6a48 tail →
      Loop.Row.Suffix p := by
  intro p front back
  obtain ⟨hc,r,o,st⟩ := fGap_linked hr ho front
  exact Loop.Row.suffix_of_rounds (parts_fit (fGap_length hr ho hs) limit hslot) hc (own o) (prep r)
    (cont st back)
/-- Prepend the 52-word descriptor and clearing routine to the search.
The padding before the decoder keeps its return address fixed. -/
def gridGap (row owner walk : List (BitVec 32)) :=
  fGap row owner (Sr.UO.Guard.Grid.code ++ walk)
variable {walk : List (BitVec 32)}
theorem grid_length (hw : walk.length ≤ 485) :
    (Sr.UO.Guard.Grid.code ++ walk).length ≤ 537 := by
  rw [List.length_append,Sr.UO.Guard.Grid.length]
  omega
theorem grid_runs (hr : row.length ≤ 424) (ho : owner.length ≤ 304)
    (hw : walk.length ≤ 485) (limit : tail.length = 867)
    (hslot : CodeAt (parts (gridGap row owner walk) tail).runtime Mid.SignPack.holePC Mid.SignPack.signSlot)
    (prep : ∀ {im : Image}, CodeAt im 0x5614 row → Mid.Sign.RowRun im)
    (own : ∀ {im : Image}, CodeAt im 0x5cb4 owner → Mid.Sign.OwnerRun im)
    (cont : let p := parts (gridGap row owner walk) tail
      CodeAt p.image 0x6244 walk → CodeAt p.image 0x6a48 tail → Loop.Row.AfterGrid p) :
    let p := parts (gridGap row owner walk) tail
    CodeAt p.image 0x54bc (gridGap row owner walk) → CodeAt p.image 0x6a48 tail →
      Loop.Row.Suffix p := by
  refine fGap_runs hr ho (grid_length hw) limit hslot prep own ?_
  intro p hc back
  obtain ⟨start,rest⟩ := Fold91.split_code hc
  exact Loop.Row.after_of_grid (parts_fit (fGap_length hr ho (grid_length hw)) limit hslot)
    start (cont rest back)
theorem walk_length (hw : walk.length ≤ 328) :
    (Sr.UO.Guard.Grid.Walk.code ++ walk).length ≤ 485 := by
  rw [List.length_append,Sr.UO.Guard.Grid.Walk.length]
  omega
theorem walk_runs (hr : row.length ≤ 424) (ho : owner.length ≤ 304)
    (hw : walk.length ≤ 328) (limit : tail.length = 867)
    (hslot : CodeAt (parts (gridGap row owner (Sr.UO.Guard.Grid.Walk.code ++ walk)) tail).runtime Mid.SignPack.holePC Mid.SignPack.signSlot)
    (prep : ∀ {im : Image}, CodeAt im 0x5614 row → Mid.Sign.RowRun im)
    (own : ∀ {im : Image}, CodeAt im 0x5cb4 owner → Mid.Sign.OwnerRun im)
    (cont : let p := parts (gridGap row owner (Sr.UO.Guard.Grid.Walk.code ++ walk)) tail
      Sr.UO.Guard.Grid.Walk.At p.image → Sr.UO.Guard.Blocks p.image →
      CodeAt p.image 0x2414 Sr.UO.Guard.pickCode →
      CodeAt p.image 0x64b8 walk → CodeAt p.image 0x6a48 tail → Loop.Row.AfterEnter p) :
    let gap := gridGap row owner (Sr.UO.Guard.Grid.Walk.code ++ walk)
    let p := parts gap tail
    CodeAt p.image 0x54bc gap → CodeAt p.image 0x6a48 tail → Loop.Row.Suffix p := by
  refine grid_runs hr ho (walk_length hw) limit hslot prep own ?_
  intro p hc back
  have fit : p.Fits := parts_fit (fGap_length hr ho (grid_length (walk_length hw))) limit hslot
  obtain ⟨start,rest⟩ := Fold91.split_code hc
  have front := Sr.UO.Guard.Grid.Walk.linked start
  obtain ⟨blocks,pick⟩ := Loop.Row.guard_blocks fit
  exact @Loop.Row.after_of_enter p fit front (cont front blocks pick rest back)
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
def putRem : List (BitVec 32) := [0x00a43023,0x00b43423]
shrincs_block putRemBlock := symRun {} putRem 0x1000#64 2
def remSlot (l : Nat) := ADDR_CARRY + w (16*(l+1))
theorem putRem_run {im : Image} {pc : Word} {s : MachineState} {l : Nat}
    (hc : CodeAt im pc putRem) (hp : s.pc = pc) (hl : l < 4)
    (ptr : s.getReg .x8 = remSlot l) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧
      t.getMem (remSlot l) = s.getReg .x10 ∧ t.getMem (remSlot l+8#64) = s.getReg .x11 ∧
      (∀ a, a ≠ remSlot l → a ≠ remSlot l+8#64 → t.getMem a = s.getMem a) ∧
      ∀ r, t.getReg r = s.getReg r := by
  have ok : accessValid (s.getReg .x8) 8 = true ∧ accessValid (s.getReg .x8+8) 8 = true := by
    rw [ptr]
    interval_cases l <;> decide
  refine ⟨_,symRun_reloc putRemBlock rfl hc s hp (by
    simp only [Result.obligs,putRemBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BitVec.add_zero]
    exact ok.symm),bv_reloc_pc0 pc 8,?_,?_,?_,?_⟩
  · have ne : remSlot l ≠ remSlot l+8#64 := by interval_cases l <;> decide
    simp [SymState.toState_getMem,putRemBlock.res,memEval,Addr.eval,E.eval,ptr,ne]
  · simp [SymState.toState_getMem,putRemBlock.res,memEval,Addr.eval,E.eval,ptr]
  · intro a ha hb
    simp [SymState.toState_getMem,putRemBlock.res,memEval,Addr.eval,E.eval,ptr,ha,hb]
  · intro r
    cases r <;> rfl
theorem rem_run {im : Image} {pc : Word} {s : MachineState} {l : Nat} {o : LayerOut}
    (hc : CodeAt im 0x61d4 carryCode) (hs : CodeAt im pc putRem) (hl : l < 4)
    (hp : s.pc = 0x61d4) (ra : s.getReg .x1 &&& ~~~1#64 = pc)
    (ptr : s.getReg .x8 = remSlot l) (node : NodeRegs s .x10 .x11 .x12 (o.path.getD 0 0))
    (d : s.getReg .x13 = w (htCarryT l)) :
    ∃ t k c, k ≤ 514 ∧ c ≤ 514 ∧ Steps im s k c t ∧ t.pc = pc+8 ∧
      W2At t (ADDR_CARRY + w (16*(l+1))) (auth0Strip l (o.path.getD 0 0)).1 ∧
      t.getReg .x12 = w (auth0Strip l (o.path.getD 0 0)).2 ∧ RegsPreserved callerClob s t ∧
      ∀ a, a ≠ remSlot l → a ≠ remSlot l+8#64 → t.getMem a = s.getMem a := by
  obtain ⟨v,k,c,bk,bc,call,ret,lo,hi,bit⟩ :=
    carry_run hc s _ l hl hp node.1 node.2.1 node.2.2 d
  obtain ⟨t,save,pt,x,y,mem,regs⟩ := putRem_run hs (ret.1.trans ra) hl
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
    (eq : ftsShape gd.pos.uLog = .join m n l r) :
    let u := gd.pos.uLog
    let ctx := Route.context u gd.pos.nat o.1 (PairedVerify.digits PairedVerify.books gd 0) (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)
    let h := Route.initial l r
    SimRun im t (fillP m (nextP ctx l (u+2) 0) (nextP ctx r (u+2) 1) (l.cap+r.cap) h)
      (Route.fillCost u l r h) fun v y k =>
        k.cycles + SFit.sortBelow false (ftsShape u) + 1999728 ≤ Sr.Wk.listBudget u ∧
        k.blocks ≤ (ftsShape u).lazyHard ftsWeight (u+3) ∧
        ∃ fee ≤ Route.fillCost u l r h, Route.RootResult u m n l r t h v y fee k.blocks := by
  intro u ctx h
  refine (Route.first_run (tree := htTree 0 gd.pos.nat) (lf := gd.pos.leafAt 0)
    hc hw blocks ready.env ready.pc ready.here ready.tree eq).conseq le_rfl ?_
  rintro v y k ⟨fee,le,_,bill,post⟩ _
  have cap := post.blocks
  rw [← eq] at cap
  have room := Route.room_first ready.env.lo ready.env.hi eq
  unfold ORACLE_QUERY_RISCV_CYCLES at bill
  exact ⟨by dsimp only [u]; omega,by dsimp only [u]; omega,fee,le,post⟩
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000
open Sr.UO.Guard.Grid
/-- Fix the row and owner passes, carry entry, and F walk in the two variable regions.
The tail after the division routine is still available for the opening code. -/
theorem prepared_runs {body extra : List (BitVec 32)}
    (hb : body.length ≤ 184)
    (limit : carryCode.length + extra.length = 867)
    (hslot : CodeAt (parts (gridGap Mid.Sign.prepareCode Mid.Sign.ownerCode (Walk.code ++ (Route.code ++ body)))
      (carryCode ++ extra)).runtime Mid.SignPack.holePC Mid.SignPack.signSlot)
    (cont : let gap := gridGap Mid.Sign.prepareCode Mid.Sign.ownerCode (Walk.code ++ (Route.code ++ body))
      let p := parts gap (carryCode ++ extra)
      Walk.At p.image → Sr.UO.Guard.Blocks p.image → CodeAt p.image 0x2414 Sr.UO.Guard.pickCode →
      Route.At p.image → CodeAt p.image 0x66f8 body → CodeAt p.image 0x6a48 carryCode →
      CodeAt p.image 0x6aac extra → Loop.Row.AfterEnter p) :
    let gap := gridGap Mid.Sign.prepareCode Mid.Sign.ownerCode (Walk.code ++ (Route.code ++ body))
    let p := parts gap (carryCode ++ extra)
    CodeAt p.image 0x54bc gap → CodeAt p.image 0x6a48 (carryCode ++ extra) → Loop.Row.Suffix p := by
  have hw : (Route.code ++ body).length ≤ 328 := by rw [List.length_append,Route.length]; omega
  refine walk_runs Mid.Sign.prepare_fits Mid.Sign.owner_fits hw (by rwa [List.length_append]) hslot
    Mid.Sign.prepare_run Mid.Sign.owner_run ?_
  intro p walk blocks pick front back
  obtain ⟨entry,rest⟩ := Fold91.split_code front
  obtain ⟨carry,extra⟩ := Fold91.split_code back
  exact cont walk blocks pick (Route.linked entry) rest carry extra
end ShrincsGolfCandidate.S2769.Machine.Survive.Signer
/-! Interfaces for the remaining F search and four openings.  The shared
reader returns relative to x3.  A hit still needs a twin check before it
can authorize a second read or any signature writes. -/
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
  hit : ∀ s : MachineState, s.pc = hitPC → s.getReg .x3 = 0x6704 →
    Steps im s 2 2 (s.setPC 0x6704)
  lost : ∀ s : MachineState, s.pc = failPC → s.getReg .x3 = 0x6704 →
    Steps im s 2 2 (s.setPC 0x66f8)
  more : ∀ s : MachineState, s.pc = u1P 44 → s.getReg .x3 = 0x6704 →
    Steps im s 1 1 (s.setPC 0x64b8)
def parentF (gd : PairedVerify.Item) (cr : Nat) : Up :=
  ⟨0, htTree 0 gd.pos.nat, gd.pos.leafAt 0, cr, RO_META⟩
def query (gd : PairedVerify.Item) (o : Mid.Sign.OwnerOut) (cr : Nat) :=
  let u := gd.pos.uLog
  fullUP (Route.context u gd.pos.nat o.1 (PairedVerify.digits PairedVerify.books gd 0) (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
    (PairedVerify.choose0 cr) (ftsShape u) (u+3)
abbrev Answer := Option ((VT × VT) × BitVec 256)
def chosen (a b : PSt) (x y : Nat) (ans : BitVec 256) : Answer :=
  if a.twins || b.twins then none else some ((a.pick x,b.pick y),ans)
structure Candidate (u : Nat) (s : MachineState) (a b : PSt) (x y : Nat) : Prop where
  pc : s.pc = 0x6818
  sp : s.getReg .x2 = 0xf90000
  desc : Descriptors u s
  rows : ∃ m n l r, ftsShape u = .join m n l r ∧
    Route.StateAt u s l 2 a ∧ Route.StateAt u s r 3 b ∧
    Even l a ∧ Even r b ∧ Indexed a ∧ Indexed b
  left : x < a.es.length
  right : y < b.es.length
  xl : s.getReg .x24 = w (x+1)
  xr : s.getReg .x25 = w (y+1)
def searchWrites : List (Nat × Nat) :=
  [(0x1000,0x1060),(0x1260,0x1310),(0x4900,0x49b8),(0x40000,0x50000),
   (0x700000,0xb40000),(0xf80000,0xfa0000)]
def SearchSpec (im : Image) : Prop :=
  Reader im → Walk.At im → Route.At im → Guard.Blocks im →
  ∀ {gd o s cr}, WalkReady gd o s → cr < htCarryT 0 → OfferFix (parentF gd cr) s →
    ub s 112 = w (mTop 4) → ub s 120 = w SKIP_K →
    SimRun im s (query gd o cr) 300000000 fun t z c =>
      c.cycles + SFit.sortBelow false (ftsShape gd.pos.uLog) ≤ 300000000 ∧
      MemEqOutside searchWrites s t ∧
      ((t.pc = 0x673c ∧ z = none) ∨ ∃ a b x y ans,
        Candidate gd.pos.uLog t a b x y ∧ z = chosen a b x y ans ∧
        WDigs t ((HT0.checked cr ans).getD []) (htL 0))
def twinWrites : List (Nat × Nat) :=
  [(0x50000,0x78000),(0x700000,0xb40000),(0xeda000,0xfa0000)]
def TwinsSpec (im : Image) : Prop :=
  CodeAt im 0x19dc CODE_sort → CodeAt im 0x2414 Guard.pickCode →
  ∀ {u s a b x y}, 4 ≤ u → u ≤ 6 → Candidate u s a b x y →
    ∃ t k c, k ≤ c ∧ c ≤ SFit.sortBelow false (ftsShape u) + 20000000 ∧
      Steps im s k c t ∧ MemEqOutside twinWrites s t ∧
      if a.twins || b.twins then t.pc = 0x673c else
        t.pc = 0x6694 ∧ VTAt t 0x60000 (a.pick x) 2 ∧ VTAt t 0x60000 (b.pick y) 3 ∧
        MidAt t (a.pick x) (u+2) 2 ∧ MidAt t (b.pick y) (u+2) 3
def ReadSpec (im : Image) : Prop :=
  ∀ {s : MachineState} {gd : PairedVerify.Item} {q : VT × VT} {g es ds},
    s.pc = 0x6694 → Mid.DigMem s gd → PairFAt s 0x60000 gd.pos.uLog q →
    SimRun im s (askFts gd (some (openFts (PairedVerify.old gd) q g es,ds))) 1000 fun t y c =>
      c.cycles ≤ 1000 ∧ t.pc = 0x1c48 ∧ y = some (openFts (PairedVerify.old gd) q g es,ds) ∧
      MemEqOutside [(0x1000,0x1060),(0x4900,0x49b8)] s t
def fWrites : List (Nat × Nat) :=
  [(slotA 1,slotA 4),(mnodeA 0,mnodeA 6),(0x1a40,0x1a48)]
def FOpenSpec (im : Image) : Prop :=
  ∀ {s : MachineState} {gd : PairedVerify.Item} {q : VT × VT} {g es},
    s.pc = 0x1c48 → Mid.DigMem s gd → PairFAt s 0x60000 gd.pos.uLog q →
    NodeAt s (w (slotA 0)) g → (∀ i < 43, NodeAt s (w (slotA (4+i))) (es.getD i 0)) →
    ∃ t k c, k ≤ 100000 ∧ c ≤ 100000 ∧ Steps im s k c t ∧ t.pc = 0x6a48 ∧
      MemEqOutside fWrites s t ∧ FtsInMem t (PairedVerify.old gd) (openFts (PairedVerify.old gd) q g es)
def topLayer (p : HTPos) (top : Scheme.Top) (ds : List Nat) : LayerOut :=
  let lf := p.leafAt 3
  let path := authPath 3 lf top.pair
  ⟨0,path.2,(List.range (htL 3)).map fun c =>
    Sparse.read (top.cache.getD lf []) c (htWidth 3 c - 1 - ds.getD c 0),path.1,(0,0)⟩
def layers (p : HTPos) (top : Scheme.Top) (w2 w1 w0 : Selected)
    (a2 a1 a0 : Active) (ds : List Nat) (l : Nat) : LayerOut :=
  let o3 := topLayer p top w2.word
  [PairedVerify.NewRow.openLayer p 0 w0 a0 ds,PairedVerify.NewRow.openLayer p 1 w1 a1 w0.word,PairedVerify.NewRow.openLayer p 2 w2 a2 w1.word,o3].getD l o3
structure PathMem (s : MachineState) (p : HTPos) (l : Nat) (o : LayerOut) : Prop where
  ctr : s.getMem (ADDR_CTRS + w (8*l)) = w o.ctr
  nonce : NonceAt s l o.nonce
  rem : W2At s (ADDR_CARRY + w (16*(l+1))) (auth0Strip l (o.path.getD 0 0)).1
  path : ∀ j < pathLen l (p.leafAt l) - 1,
    NodeAt s (w (mnodeA (laySlot p l+j))) (o.path.getD (j+1) 0)
def pathWrites (p : HTPos) : List (Nat × Nat) :=
  [(0x1070,0x1090),(0x10a0,0x10e0),(0x1a20,0x1a40),(mnodeA p.uLog,mnodeA 37),
    (0x40000,0x50000),(0xf80000,0xfa0000)]
def PathsSpec (im : Image) : Prop :=
  CodeAt im 0x61d4 carryCode →
  ∀ {p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s} (ds : List Nat),
    Retained p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s → s.pc = 0x6a48 →
    ∃ t k c, k ≤ 1000000 ∧ c ≤ 1000000 ∧ Steps im s k c t ∧ t.pc = 0x6bac ∧
      MemEqOutside (pathWrites gd.pos) s t ∧
      ∀ l < 4, PathMem t gd.pos l (layers gd.pos top w2 w1 w0 a2 a1 a0 ds l)
def chainWrites := [(slotA 47,slotA 133),(0x40000,0x50000),(0xf80000,0xfa0000)]
def ChainsSpec (im : Image) : Prop :=
  ∀ {p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s ds},
    Retained p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s → s.pc = 0x6bac →
    WDigs s ds (htL 0) → ZeroWord ds →
    ∃ t k c, k ≤ 1000000 ∧ c ≤ 1000000 ∧ Steps im s k c t ∧ t.pc = 0x6d1c ∧
      MemEqOutside chainWrites s t ∧
      ∀ l < 4, ∀ b < htL l, NodeAt t (w (slotA (1+htChainOff l+b)))
        ((layers gd.pos top w2 w1 w0 a2 a1 a0 ds l).chains.getD b 0)
def OwnerOK (o : Mid.Sign.OwnerOut) :=
  InStep1 o.2.1 ∧ ∀ z ∈ o.2.2, InChain z
def OwnerRange : Prop :=
  ∀ seed gd, PathInv OwnerOK (PairedVerify.signRounds seed gd ROUNDS [])
structure Limits (gd : PairedVerify.Item) (f : FtsOut) (os : Nat → LayerOut) : Prop where
  guard : InStep1 f.guard
  edges : f.edges.length = 46 ∧ ∀ x ∈ f.edges, InChain x
  path : f.path.length = gd.pos.uLog ∧ ∀ x ∈ f.path, InMerkle x
  nonce : f.nonce < mNonce 4
  lengths : ∀ l < 4, (os l).path.length = pathLen l (gd.pos.leafAt l)
  values : ∀ l < 4, ∀ x ∈ (os l).path, InMerkle x
  chains : ∀ l < 4, Range.Opened l (os l)
  ctr : ∀ l < 4, (os l).ctr = 0
  nonces : ∀ l < 4, (os l).nonce < mNonce l
def OpeningBounds : Prop :=
  ∀ {gd : PairedVerify.Item} {o : Mid.Sign.OwnerOut} {q : VT × VT} {top : Scheme.Top}
    {w2 w1 w0 : Selected} {a2 a1 a0 : Active} (ds : List Nat),
    OwnerOK o → o.2.2.length = 43 → Guard.FitsPair (gd.pos.uLog+2) (ftsShape gd.pos.uLog) q →
    CacheRange top.cache → FitPair (htShape 3) top.pair →
    FitPair (htShape 2) w2.pair → FitPair (htShape 1) w1.pair → FitPair (htShape 0) w0.pair →
    Range.Valid a2 → Range.Valid a1 → Range.Valid a0 →
    Limits gd (openFts (PairedVerify.old gd) q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds)
def FieldsSpec : Prop :=
  ∀ {gd f os r} {s : MachineState}, Limits gd f os → r.toNat < SALT_P →
    FtsInMem s (PairedVerify.old gd) f → (∀ l < 4, LayerInMem s gd.pos l (os l)) →
    s.getMem ADDR_R97 = r.extractLsb' 0 64 →
    s.getMem (ADDR_R97+8) = (r.extractLsb' 64 SALT_HI).setWidth 64 →
    W2At s ADDR_CARRY (authTopStrip ((os 3).path.getLastD 0)).1 →
    Encodable (mkSig r gd.pos f os) ∧ (∀ x ∈ sentNodes f os, InMerkle x) ∧
    PackMem s (mkSig r gd.pos f os) (sentNodes f os)
def HeaderSpec (im : Image) : Prop :=
  FieldsSpec → LeafSpec im 0x7138 →
  ∀ {s : MachineState} {gd f os x fuel i j}, s.pc = 0x6d1c → Survive.RodataAt s →
    Resume.Spill s x fuel i j gd.pos → Mid.DigMem s gd → Limits gd f os →
    FtsInMem s (PairedVerify.old gd) f → (∀ l < 4, LayerInMem s gd.pos l (os l)) →
    ∃ t k c, k ≤ 1000000 ∧ c ≤ 1000000 ∧ Steps im s k c t ∧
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
theorem reader (fit : p.Fits) : Reader p.image := by
  have h := (p.link fit).lower.search.retry
  refine ⟨h.offers,?_,?_,?_⟩
  · intro s pc ret
    have run := Sr.UO.Retry.win_exit h pc
    rw [ret] at run
    exact run
  · intro s pc ret
    have run := Sr.UO.Retry.miss_exit h pc
    rw [ret] at run
    exact run
  · intro s pc ret
    exact Sr.UO.Retry.return3 h.again 0xdb4 rfl pc (by rw [ret]; rfl)
theorem sort_site (fit : p.Fits) : CodeAt p.image 0x19dc CODE_sort :=
  (p.link fit).lower.search.sort
theorem paired_fts (pos u tr lf cr : Nat) (tops : List (Node × Node)) (ds : List Nat) :
    PathInv (fun o => ∀ p a, o = some (p,a) → Guard.FitsPair (u+2) (ftsShape u) p)
      (fullUP (upCtx (ftsCtx pos tops ds) (u+3) 0 tr lf) (PairedVerify.choose0 cr)
        (ftsShape u) (u+3)) :=
  Guard.full_fit (Guard.up (Guard.finishes pos tops ds) _ _ _ _) _ _
def postSearch (gd : PairedVerify.Item) (cr : Nat) (s t : MachineState) (y : Answer) (c : ExecCost) :=
  c.cycles ≤ 320000000 ∧ MemEqOutside (searchWrites ++ twinWrites) s t ∧
  match y with
  | none => t.pc = 0x673c
  | some (q,a) => t.pc = 0x6694 ∧ PairFAt t 0x60000 gd.pos.uLog q ∧
      WDigs t ((HT0.checked cr a).getD []) (htL 0) ∧
      ZeroWord ((HT0.checked cr a).getD [])
theorem twin_digits {ds : List Nat} (f : MemEqOutside twinWrites s t)
    (h : WDigs s ds (htL 0)) : WDigs t ds (htL 0) := by
  intro i hi
  change i < 21 at hi
  refine (f _ ?_).trans (h i hi)
  unfold ADDR_WOTS_DIGS
  rw [bv_ofNat_add]
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp [twinWrites]
  omega
theorem msUF (fit : p.Fits) (walk : Walk.At p.image) (route : Route.At p.image)
    (search : SearchSpec p.image) (twins : TwinsSpec p.image)
    (ready : WalkReady gd o s) (hcr : cr < htCarryT 0) (fix : OfferFix (parentF gd cr) s)
    (top : ub s 112 = w (mTop 4)) (skip : ub s 120 = w SKIP_K) :
    SimRun p.image s (query gd o cr) 365000000 (postSearch gd cr s) := by
  obtain ⟨blocks,pick⟩ := guard_blocks fit
  have trial := search (reader fit) walk route blocks ready hcr fix top skip
  refine SimRun.then_steps_var (M := 65000000) (trial.inv (Out.all _)) ?_
  rintro t y cost ⟨⟨bill,frame,h⟩,out⟩ _
  rcases h with ⟨pc,rfl⟩ | ⟨a,b,x,y,ans,cand,rfl,digits⟩
  · exact ⟨0,0,t,by decide,Steps.refl _,by simp [ExecCost.add]; omega,
      fun z hz => frame z (fun r hr => hz r (List.mem_append_left _ hr)),pc⟩
  obtain ⟨u,n,c,bn,bc,st,frame',h⟩ := twins (sort_site fit) pick ready.env.lo ready.env.hi cand
  obtain ⟨_,_,_,_,eq,_⟩ := cand.rows
  have sortBudget (v : Nat) (hv : 4 ≤ v) (hw : v ≤ 6) :
      SFit.sortBelow false (ftsShape v) ≤ 45000000 := by
    rcases (show v = 4 ∨ v = 5 ∨ v = 6 by omega) with rfl|rfl|rfl <;> decide +kernel
  have limit := sortBudget gd.pos.uLog ready.env.lo ready.env.hi
  refine ⟨n,c,u,by omega,st,by simp only [ExecCost.add]; omega,?_,?_⟩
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
      have pair := out _ (paired_fts gd.pos.nat gd.pos.uLog (htTree 0 gd.pos.nat)
        (gd.pos.leafAt 0) cr o.1 (PairedVerify.digits PairedVerify.books gd 0)) _ _ rfl
      have acc := out _ (Store.full_acc _ _ _ _) _ _ rfl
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
/-- Transport the two heaps through the final (unchosen-answer) query. -/
def againWrites : List (Nat × Nat) := [(0x1000,0x1060),(0x4900,0x49b8)]
theorem move_tree (frame : MemEqOutside againWrites s t) {k : Nat} {tr : Tr} {v : VT}
    (fit : FFit k tr v) (i : Nat) (size : (i+1)*2^k ≤ 1024)
    (tree : VTAt s 0x60000 v i) (mid : MidAt s v k i) :
    VTAt t 0x60000 v i ∧ MidAt t v k i := by
  have sm : i < 1024 := by
    have := Nat.le_mul_of_pos_right (i+1) (show 0 < 2^k from pow_pos (by decide) _)
    omega
  have node {z} (h : NodeAt s (0x60000 + w (32*i)) z) :
      NodeAt t (0x60000 + w (32*i)) z := by
    change NodeAt _ (BitVec.ofNat 64 0x60000 + BitVec.ofNat 64 (32*i)) _ at h ⊢
    rw [bv_ofNat_add] at h ⊢
    exact FtsSignP.node_frame frame (by omega) (by simp [againWrites]; omega) h
  have cp {z} : NodeAt s (w (0x70000 + 32*i)) z → NodeAt t (w (0x70000 + 32*i)) z :=
    FtsSignP.node_frame frame (by omega) (by simp [againWrites]; omega)
  cases v with
  | low a b m =>
    rw [VTAt] at tree ⊢
    exact ⟨⟨node tree.1,(frame _ (by
      change ∀ r ∈ againWrites, (BitVec.ofNat 64 0x60000 + BitVec.ofNat 64 (32*i+24)).toNat < r.1 ∨
        r.2 ≤ (BitVec.ofNat 64 0x60000 + BitVec.ofNat 64 (32*i+24)).toNat
      rw [bv_ofNat_add,bv_ofNat_toNat_of_lt (by omega)]
      simp [againWrites]; omega)).trans tree.2⟩,cp mid⟩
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
        have left := move_tree frame fit.2.1 (2*i) (by rw [Nat.mul_right_comm] at size; exact (Nat.mul_le_mul_right _ (by omega : 2*i+1 ≤ (i+1)*2)).trans size) tree.2.1 mid.2.1
        have right := move_tree frame fit.2.2 (2*i+1) (by rw [Nat.mul_right_comm] at size; exact (Nat.mul_le_mul_right _ (by omega : 2*i+1+1 ≤ (i+1)*2)).trans size) tree.2.2 mid.2.2
        exact ⟨⟨node tree.1,left.1,right.1⟩,fun h => cp (mid.1 h),left.2,right.2⟩
termination_by v
theorem move_pair {q : VT × VT} (frame : MemEqOutside againWrites s t)
    (pair : PairFAt s 0x60000 gd.pos.uLog q) : PairFAt t 0x60000 gd.pos.uLog q := by
  have lg := FtsSignP.uLog_mem gd.pos
  have lim : 2^(gd.pos.uLog+2) ≤ 256 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show gd.pos.uLog+2 ≤ 8 by omega)
  suffices h : VTAt t 0x60000 q.1 2 ∧ VTAt t 0x60000 q.2 3 ∧ MidAt t q.1 (gd.pos.uLog+2) 2 ∧ MidAt t q.2 (gd.pos.uLog+2) 3 from ⟨pair.fit,h.1,h.2.1,h.2.2⟩
  have fit := pair.fit
  cases eq : ftsShape gd.pos.uLog with
  | tip => rw [eq] at fit; exact False.elim fit
  | join m n l r =>
    rw [eq] at fit
    have a := move_tree frame fit.1 2 (by omega) pair.left pair.mids.1
    have b := move_tree frame fit.2 3 (by omega) pair.right pair.mids.2
    exact ⟨a.1,b.1,a.2,b.2⟩
theorem layers_keep {os : Nat → LayerOut} (frame : MemEqOutside chainWrites s t)
    (path : ∀ l < 4, PathMem s gd.pos l (os l))
    (chain : ∀ l < 4, ∀ b < htL l, NodeAt t (w (slotA (1+htChainOff l+b)))
        ((os l).chains.getD b 0)) :
    ∀ l < 4, LayerInMem t gd.pos l (os l) := by
  intro l hl
  obtain ⟨ctr,nonce,rem,auth⟩ := path l hl
  refine ⟨(frame _ ?_).trans ctr,(frame _ ?_).trans nonce,
    ⟨(frame _ ?_).trans rem.1,(frame _ ?_).trans rem.2⟩,chain l hl,?_⟩
  all_goals try interval_cases l <;> decide
  intro k hk
  have lg := FtsSignP.uLog_mem gd.pos
  have bound : laySlot gd.pos l + k < 64 := by
    interval_cases l <;> simp [laySlot,layLen,pathLen,htHeight] at hk ⊢ <;> omega
  apply FtsSignP.node_frame frame _ _ (auth k hk)
  · unfold mnodeA; omega
  · simp [chainWrites,slotA,mnodeA]; omega
theorem fts_keep {f : FtsOut} (frame : MemEqOutside (pathWrites gd.pos ++ chainWrites) s t)
    (mem : FtsInMem s (PairedVerify.old gd) f) : FtsInMem t (PairedVerify.old gd) f := by
  have lg := FtsSignP.uLog_mem gd.pos
  have move {n z} (lo : 0x2000 ≤ n) (hi : n+16 < slotA 47 ∨
      mnodeA 0 ≤ n ∧ n+16 < mnodeA gd.pos.uLog) :
      NodeAt s (w n) z → NodeAt t (w n) z := by
    unfold mnodeA slotA at *
    exact FtsSignP.node_frame frame (by omega) (by simp [pathWrites,chainWrites,mnodeA,slotA]; omega)
  refine ⟨move (by decide) (by left; decide) mem.guard,?_,?_,(frame _ ?_).trans mem.nonce⟩
  · intro k hk
    exact move (by unfold slotA; omega) (by left; unfold slotA; omega) (mem.edges k hk)
  · intro k hk
    change k < gd.pos.uLog at hk
    exact move (by unfold mnodeA; omega) (by right; unfold mnodeA; omega) (mem.path k hk)
  · simp [pathWrites,chainWrites,mnodeA,slotA,ADDR_SMALL_DIGS]
    omega
theorem across {r r' : List (Nat × Nat)} {u : MachineState}
    (a : MemEqOutside r s t) (b : MemEqOutside r' t u) : MemEqOutside (r ++ r') s u :=
  fun z hz => (b z (fun _ hr => hz _ (List.mem_append_right _ hr))).trans
    (a z (fun _ hr => hz _ (List.mem_append_left _ hr)))
def retryCode : List (BitVec 32) := [0x00fa0137,0xa10fe06f]
shrincs_block retryBlock := symRun {} retryCode 0x673c#64 2
theorem retry_run (fit : p.Fits) (hc : CodeAt p.image 0x673c retryCode)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s) (pc : s.pc = 0x673c) :
    ∃ t, Steps p.image s 2 2 t ∧ t.pc = Resume.exitPC 0x45cc 0 ∧ t.getReg .x2 = 0xfa0000 ∧
      Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t :=
  ⟨_,symRun_sound retryBlock hc s pc trivial,rfl,rfl,
    input.keep fit (fun _ _ => rfl) (Winner.digest_keep input.digest (fun _ _ _ => rfl))⟩
theorem opening (limits : OpeningBounds)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s)
    (range : CacheRange top.cache) (ok : OwnerOK o) (len : o.2.2.length = 43)
    {q : VT × VT} (pair : PairFAt t 0x60000 gd.pos.uLog q) (ds : List Nat) :
    Limits gd (openFts (PairedVerify.old gd) q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds) := by
  obtain ⟨_,_,_,h2⟩ := input.two.record
  obtain ⟨_,_,_,h1⟩ := input.one.record
  obtain ⟨_,_,_,h0⟩ := input.zero.record
  refine limits ds ok len ?_ range input.saved.heap.fit h2.pair.fit h1.pair.fit h0.pair.fit
    input.two.valid input.one.valid input.zero.valid
  have fit := pair.fit
  unfold Guard.FitsPair
  cases eq : ftsShape gd.pos.uLog <;> rw [eq] at fit <;> exact fit
structure Closing (im : Image) : Prop where
  read : ReadSpec im
  fts : FOpenSpec im
  paths : PathsSpec im
  chains : ChainsSpec im
  header : HeaderSpec im
  carry : CodeAt im 0x61d4 carryCode
  pack : LeafSpec im 0x7138
  bounds : OpeningBounds
  fields : FieldsSpec
theorem digits_keep {rs : List (Nat × Nat)} {ds : List Nat} (frame : MemEqOutside rs s t)
    (free : ∀ a, 0x1260 ≤ a → a < 0x1310 → ∀ r ∈ rs, a < r.1 ∨ r.2 ≤ a)
    (dig : WDigs s ds (htL 0)) : WDigs t ds (htL 0) := by
  intro l hl
  change l < 21 at hl
  refine (frame _ ?_).trans (dig l hl)
  unfold ADDR_WOTS_DIGS
  rw [bv_ofNat_add,bv_ofNat_toNat_of_lt (by omega)]
  exact free _ (by omega) (by omega)
theorem close_run (fit : p.Fits) (hc : Closing p.image) {q : VT × VT} {ds : List Nat}
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s)
    (pc : s.pc = 0x1c48) (pair : PairFAt s 0x60000 gd.pos.uLog q)
    (guard : NodeAt s (w (slotA 0)) o.2.1)
    (edges : ∀ i < 43, NodeAt s (w (slotA (4+i))) (o.2.2.getD i 0))
    (lim : Limits gd (openFts (PairedVerify.old gd) q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds))
    (wd : WDigs s ds (htL 0)) (ok : ZeroWord ds) :
    ∃ t k b, k ≤ 3100000 ∧ b ≤ 3100000 ∧ Steps p.image s k b t ∧
      Loop.Done p.image t (some (encodeSig (mkSig (saltAt (saltSeed x) i) gd.pos
        (openFts (PairedVerify.old gd) q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds)))) := by
  obtain ⟨v,n₀,b₀,hn₀,hb₀,s₀,pc₀,f₀,mem⟩ :=
    hc.fts pc input.digest pair guard edges
  have iv := input.keep fit (t := v) (by
    intro z hz; apply f₀; simp [fWrites,slotA,mnodeA]; omega)
    (Mid.Sign.dig_frame f₀ (by intro a ha hb hd; simp [fWrites,slotA,mnodeA]; omega) input.digest)
  obtain ⟨u,n₁,b₁,hn₁,hb₁,s₁,pc₁,f₁,path⟩ := hc.paths hc.carry ds iv pc₀
  have lg := FtsSignP.uLog_mem gd.pos
  have iu := iv.keep fit (t := u) (by
    intro z hz; apply f₁; simp [pathWrites,mnodeA]; omega)
    (Mid.Sign.dig_frame f₁ (by intro a ha hb hd; simp [pathWrites,mnodeA]; omega) iv.digest)
  have dig := digits_keep (across f₀ f₁)
    (by intro a ha hb; simp [fWrites,pathWrites,mnodeA,slotA]; omega) wd
  obtain ⟨z,n₂,b₂,hn₂,hb₂,s₂,pc₂,f₂,chain⟩ := hc.chains iu pc₁ dig ok
  have iz := iu.keep fit (t := z) (by
    intro r hr; apply f₂; simp [chainWrites,slotA]; omega)
    (Mid.Sign.dig_frame f₂ (by intro a ha hb hd; simp [chainWrites,slotA]; omega) iu.digest)
  obtain ⟨t,n₃,b₃,hn₃,hb₃,s₃,done⟩ := hc.header hc.fields hc.pack pc₂
    (p.data_at fit iz.saved.inp.1).2.1 iz.saved.spill iz.digest lim
    (fts_keep (across f₁ f₂) mem) (layers_keep f₂ path chain)
  exact ⟨t,_,_,by omega,by omega,((s₀.trans s₁).trans s₂).trans s₃,done⟩
def carry0 (gd : PairedVerify.Item) (w0 : Selected) :=
  (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2
theorem after_run (fit : p.Fits) (walk : Walk.At p.image) (route : Route.At p.image)
    (search : SearchSpec p.image) (twins : TwinsSpec p.image)
    (retry : CodeAt p.image 0x673c retryCode) (hc : Closing p.image)
    (range : CacheRange top.cache) (ok : OwnerOK o)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s) (ready : WalkReady gd o s)
    (fix : OfferFix (parentF gd (carry0 gd w0)) s)
    (count : ub s 112 = w (mTop 4)) (skip : ub s 120 = w SKIP_K) :
    SimRun p.image s (after sk top x i gd c w2 w1 w0 a2 a1 a0 o) 368101000
      (post p gd sk msg top x fuel i j 323101000) := by
  have bound : carry0 gd w0 < htCarryT 0 := Nat.mod_lt _ (by decide)
  have run := msUF fit walk route search twins ready bound fix count skip
  rw [after]
  refine Mid.Sign.passBind run (m₂ := 3101000) ?_ le_rfl
  rintro t y cost ⟨bill,frame,h⟩
  have it := input.keep fit (t := t) (by
    intro z hz; apply frame; simp [searchWrites,twinWrites]; omega)
    (Mid.Sign.dig_frame frame (by intro a ha hb hd; simp [searchWrites,twinWrites]; omega) input.digest)
  cases y with
  | none =>
    obtain ⟨v,st,pc,_,iv⟩ := retry_run fit retry it h
    simp only [Option.map_none,askFts,pure_bind]
    refine (SimRun.of_steps_val _ st).conseq (by decide) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simp only [ExecCost.add]; omega,0,by decide,c,rfl,pc,iv.saved,iv.pending⟩
  | some val =>
    obtain ⟨q,a⟩ := val
    let ds := (HT0.checked (carry0 gd w0) a).getD []
    change t.pc = 0x6694 ∧ PairFAt t 0x60000 gd.pos.uLog q ∧ WDigs t ds (htL 0) ∧ ZeroWord ds at h
    obtain ⟨pc,pair,wd,valid⟩ := h
    have lim := opening hc.bounds input range ok ready.size pair ds
    have read := hc.read (g := o.2.1) (es := o.2.2) (ds := ds) pc it.digest pair
    refine Mid.Sign.passBind read (m₂ := 3100000) ?_ le_rfl
    rintro u z b ⟨price,site,rfl,mem⟩
    change MemEqOutside againWrites t u at mem
    have iu := it.keep fit (t := u) (by intro z hz; apply mem; simp [againWrites]; omega)
      (Mid.Sign.dig_frame mem (by intro a ha hb hd; simp [againWrites]; omega) it.digest)
    have node {n a} (lo : 0x2000 ≤ n) (hi : n+16 < 0x3000) :
        NodeAt s (w n) a → NodeAt u (w n) a :=
      FtsSignP.node_frame (across frame mem) (by omega)
        (by simp [searchWrites,twinWrites,againWrites]; omega)
    obtain ⟨v,k,r,steps,cycles,st,done⟩ := close_run fit hc iu site (move_pair mem pair)
      (node (by decide) (by decide) ready.guard)
      (fun l hl => node (by unfold slotA; omega) (by unfold slotA; omega) (ready.edges l hl))
      lim (digits_keep mem (by intro n hn hm; simp [againWrites]; omega) wd) valid
    simp only [signTopM,Sparse.openM,pure_bind]
    refine (SimRun.of_steps_val _ st).conseq steps ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simp only [ExecCost.add]; omega,done⟩
/-- The prologue occupies the old descriptor entry. The 52-word descriptor
builder runs at 0x6744 and then jumps back to the original walk entry. -/
def args : List (BitVec 32) :=
  [0x01000eb7,0xa70e8e93,0x0001a337,0x03833e03,0x00001337,0x0e033603,
   0x00965593,0x0e833503,0x00c51513,0x00450513,0x00114f37,0xd1ff0f13]
def init : List (BitVec 32) :=
  [0x00005db7,0x900d8d93,0x00d00f93,0x00adb023,0x00bdb423,0x020db823,
   0x020dbc23,0x07cdb023,0x07ddb423,0x07edb823,0x07fdbc23,0x5740006f]
def setup := args ++ init
def back : List (BitVec 32) := [0xa31ff06f]
shrincs_block argsBlock := symRun {} args 0x6174#64 12
shrincs_block initBlock := symRun { noAlias := true } init 0x61a4#64 12
shrincs_block backBlock := symRun {} back 0x6814#64 1
structure Packet (s : MachineState) (gd : PairedVerify.Item) (win : Selected) : Prop where
  fix : OfferFix (parentF gd (carry0 gd win)) s
  count : ub s 112 = w (mTop 4)
  skip : ub s 120 = w SKIP_K
theorem setup_run (fit : p.Fits) (hc : CodeAt p.image 0x6174 setup)
    (pc : s.pc = 0x6174) (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s) :
    ∃ t, Steps p.image s 24 24 t ∧ t.pc = 0x6744 ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside [(UB,UB+128)] s t ∧ Packet t gd w0 := by
  obtain ⟨front,tail⟩ := Fold91.split_code hc
  have ro := (p.data_at fit input.saved.inp.1).2.1
  have pos : s.getMem 0x10e0 = w gd.pos.nat := input.digest.pos
  have leaf : s.getMem 0x10e8 = w (gd.pos.leafAt 0) := input.digest.leaf 0 (by decide)
  have bound : gd.pos.leafAt 0 < 512 := gd.pos.lf0.isLt
  have hdr : (s.getMem 0x10e8 <<< 12) + w 4 = w (4 + gd.pos.leafAt 0*2^12) := by
    rw [leaf,w,w,w,bv_shl_ofNat_eq _ _ (by decide) (by omega),bv_ofNat_add,Nat.add_comm]
  have tree : s.getMem 0x10e0 >>> 9 = w (htTree 0 gd.pos.nat) := by
    rw [pos,w,bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)]; rfl
  have first := symRun_sound argsBlock front s pc (by simp only [Result.obligs,argsBlock.res,Oblig.all])
  let v := argsBlock.res.toState s
  have run := symRun_sound initBlock tail v rfl (by simp only [Result.obligs,initBlock.res,Oblig.all])
  let u := initBlock.res.toState v
  have m : MemEqOutside [(UB,UB+128)] s u := by
    intro z h
    have low : z.toNat < UB ∨ UB+128 ≤ z.toNat := h _ (List.mem_cons_self ..)
    rw [show u = initBlock.res.toState v by rfl,Result.toState,SymState.toState_getMem,memEval_eq_of_ne]
    · rfl
    intro kv he
    simp only [initBlock.res,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro eq <;> subst z <;>
      simp only [Addr.eval] at low <;> revert low <;> decide
  obtain ⟨_,tab,_,clip⟩ := p.table_at fit input.saved.inp.1
  have keep (a : Word) (ha : WDp.Dual.metaBase ≤ a.toNat) :
      u.getMem a = s.getMem a := m a (by simp [UB,WDp.Dual.metaBase] at ha ⊢; omega)
  refine ⟨u,first.trans run,rfl,rfl,m,⟨hdr,tree,rfl,rfl,input.carry,rfl,rfl,?_,?_,
    (keep _ (by decide)).trans clip.1,(keep _ (by decide)).trans clip.2⟩,rfl,rfl⟩
  · apply Link.ro_frame ro m
    simp [UB,RO_FOLD_ODD]
  · intro j hj
    have cap := hj
    rw [WDp.Dual.lengths.2.1] at cap
    rw [keep _ (by rw [bv_ofNat_toNat_of_lt (by unfold WDp.Dual.metaBase; omega)]; omega)]
    exact tab j hj
theorem Packet.keep (pack : Packet s gd w0) (mem : ∀ k, k ≤ 120 → ub t k = ub s k)
    (ro : Survive.RodataAt t) (tab : DataAt WDp.Dual.tables WDp.Dual.metaBase t)
    (clip : Mid.Clip.Loaded t) : Packet t gd w0 :=
  ⟨⟨(mem 0 (by decide)).trans pack.fix.hd,(mem 8 (by decide)).trans pack.fix.tree,
    (mem 48 (by decide)).trans pack.fix.z6,(mem 56 (by decide)).trans pack.fix.z7,
    (mem 96 (by decide)).trans pack.fix.cr,(mem 104 (by decide)).trans pack.fix.m,
    pack.fix.addr,ro,tab,clip⟩,(mem 112 (by decide)).trans pack.count,(mem 120 le_rfl).trans pack.skip⟩
theorem enter_run (fit : p.Fits) (prep : CodeAt p.image 0x6174 setup)
    (grid : CodeAt p.image 0x6744 Sr.UO.Guard.Grid.code) (jump : CodeAt p.image 0x6814 back)
    (walk : Walk.At p.image)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : Mid.Sign.Ready s t gd o) :
    ∃ z n, n ≤ 161007 ∧ Steps p.image t n n z ∧
      Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 z ∧ WalkReady gd o z ∧ Packet z gd w0 := by
  have lg := FtsSignP.uLog_mem gd.pos
  have hu : 4 ≤ gd.pos.uLog := by omega
  have hv : gd.pos.uLog ≤ 6 := by omega
  obtain ⟨_,_,dg,_⟩ := search_inputs fit input out
  obtain ⟨a,init,site,sp,mem,packet⟩ := setup_run fit prep out.pos input
  have ia := input.keep fit (t := a) (by intro q hq; apply mem; simp [UB]; omega)
    (Mid.Sign.dig_frame mem (by intro n h1 h2 h3; simp [UB]; omega) input.digest)
  obtain ⟨u,run,pc,b⟩ := Sr.UO.Guard.Grid.run grid site hu hv ia.digest.uLog
    (f_loaded fit ia.saved.inp.1 lg)
  have last := symRun_sound backBlock jump u pc trivial
  let v := backBlock.res.toState u
  have frame : MemEqOutside ([(UB,UB+128)] ++ writes) t v := across mem b.frame
  have built : Built v v gd.pos.uLog := by
    refine ⟨?_,b.clear,rfl,fun _ _ => rfl⟩
    intro d hd z hz
    have lim := (Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans (width hu hv).1
    rw [pow_succ] at lim
    exact (b.rows d hd z hz).keep (fun _ _ _ => rfl) (by omega)
  have node {n : Nat} {y : Node}
      (bound : n+16 < 0x4900 ∨ 0x50000 ≤ n ∧ n+16 < 0x9e0000) :
      NodeAt t (w n) y → NodeAt v (w n) y :=
    FtsSignP.node_frame frame (by omega) (by simp [writes,UB]; omega)
  have iv := input.keep fit (t := v) (by intro q hq; apply frame; simp [writes,UB]; omega)
    (Mid.Sign.dig_frame frame (by intro n h1 h2 h3; simp [writes,UB]; omega) input.digest)
  have ready : SearchReady gd o v := by
    refine ⟨rfl,b.sp.trans (sp.trans out.stack),built.descriptors hu hv,built.tree hu hv,?_,?_,
      out.length,node (by decide) out.guard,out.size,fun k hk =>
        node (by unfold slotA; omega) (out.edges k hk),built.rows,built.clear⟩
    · intro d hd
      refine ⟨(dg d hd).1,(frame _ ?_).trans (dg d hd).2⟩
      interval_cases d <;> simp [writes,w,UB]
    · intro k hk
      have le := (Guard.guard_room hu (by omega)).2.2.2.2.2.2.1
      change 0xc0000 + 64*(8*gd.pos.U) ≤ 0xc8000 at le
      have := out.length
      exact ⟨node (by omega) (out.tops k hk).1,node (by omega) (out.tops k hk).2⟩
  obtain ⟨z,go,frame',iz,hz⟩ := walk_entry_frame fit walk iv ready
  have price := charge_le hu hv
  obtain ⟨_,tab,_,clip⟩ := p.table_at fit iz.saved.inp.1
  refine ⟨z,24 + Sr.UO.Guard.Grid.charge gd.pos.uLog + 1 + 10,by omega,((init.trans run).trans last).trans go,
    iz,hz,packet.keep ?_ (p.data_at fit iz.saved.inp.1).2.1 tab clip⟩
  intro k hk
  have fresh : MemEqOutside writes a v := b.frame
  apply across fresh frame'
  rw [bv_ofNat_toNat_of_lt (by unfold UB; omega)]
  simp [writes,UB]; omega
structure Sites (im : Image) : Prop where
  prep : CodeAt im 0x6174 setup
  grid : CodeAt im 0x6744 Sr.UO.Guard.Grid.code
  jump : CodeAt im 0x6814 back
  walk : Walk.At im
  route : Route.At im
  search : SearchSpec im
  twins : TwinsSpec im
  retry : CodeAt im 0x673c retryCode
  close : Closing im
  owner : OwnerRange
open ShrincsGolfCandidate.S2795 (skSeedOf)
open ShrincsGolfCandidate.S2795.Machine.RodInit (seed_lo seed_hi)
theorem run_sites (fit : p.Fits) (sites : Sites p.image)
    (range : CacheRange top.cache) (ok : OwnerOK o)
    (input : Retained p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t)
    (out : Mid.Sign.Ready s t gd o) :
    SimRun p.image t (after sk top x i gd c w2 w1 w0 a2 a1 a0 o) 457838617
      (post p gd sk msg top x fuel i j 346399206) := by
  obtain ⟨z,n,hn,st,iz,ready,packet⟩ :=
    enter_run fit sites.prep sites.grid sites.jump sites.walk input out
  have done := after_run fit sites.walk sites.route sites.search sites.twins sites.retry sites.close
    range ok iz ready packet.fix packet.count packet.skip
  have enough : n + 368101000 ≤ 457838617 := (Nat.add_le_add_right hn 368101000).trans (by decide)
  refine (SimRun.steps_then st done).conseq enough ?_
  rintro u y b ⟨bill,⟨le,result⟩,_,rfl⟩ _
  exact ⟨(Nat.add_le_add hn le).trans (by decide),result⟩
attribute [local irreducible] ShrincsGolfCandidate.S2795.Scheme.seqM PairedVerify.signRounds ftsMergeRowM last
theorem suffix_run (fit : p.Fits) (hc : Mid.Sign.At p.image)
    (hO : Mid.Sign.OwnerRun p.image) (hP : Mid.Sign.RowRun p.image)
    (sites : Sites p.image) : Suffix p := by
  intro sk msg top x fuel i j gd c w2 w1 w0 a2 a1 a0 s range total cap input
  have inp := input.saved.inp
  have sd : SkSeedInMem s (skSeedOf sk) :=
    ⟨(inp.2.1 2 (by decide)).trans (seed_lo sk),(inp.2.1 3 (by decide)).trans (seed_hi sk)⟩
  have call := Mid.Sign.rounds_run hc hO hP input.pc ⟨(p.data_at fit inp.1).2.1,(p.table_at fit inp.1).1⟩ input.digest sd
  rw [last_eq]
  refine Mid.Sign.passBind (call.inv (sites.owner (skSeedOf sk) gd)) (m₂ := 457838617) ?_ (by decide)
  rintro t o k ⟨⟨out,_,cy⟩,ok⟩
  refine (run_sites fit sites range ok (retain fit input out) out).conseq le_rfl ?_
  rintro u y b ⟨hy,h⟩ _
  exact ⟨(Nat.add_le_add cy hy).trans (by decide),h⟩
/-- The caller owns all placement decisions. No helper needs another
helper's code or a specific implementation for a different slot. -/
structure Blocks where
  search : List (BitVec 32)
  twins : List (BitVec 32)
  reread : List (BitVec 32)
  fOpen : List (BitVec 32)
  paths : List (BitVec 32)
  chains : List (BitVec 32)
  header : List (BitVec 32)
  hs : search.length ≤ 17
  ht : twins.length ≤ 112
  hr : reread.length ≤ 25
  hf : fOpen.length ≤ 46
  hp : paths.length ≤ 89
  hc : chains.length ≤ 92
  hh : header.length ≤ 263
  hh_slot : Mid.SignPack.signSlot <+: header.drop 36
namespace Blocks
open Survive.Signer (pad pad_length)
variable (b : Blocks)
def body := pad 17 b.search ++ (pad 2 retryCode ++
    (pad 53 (Sr.UO.Guard.Grid.code ++ back) ++ b.twins))
/-- The first 119 words of `Route.code` hold every linked routine; its last 25 words were
never-executed padding and now hold `reread`. -/
def route := Route.code.take 119 ++ pad 25 b.reread
/-- The 28 padding words after `setup` now hold `carryCode`. -/
def gap := Signer.fGap Mid.Sign.prepareCode Mid.Sign.ownerCode
    (pad 52 (setup ++ carryCode) ++ (Walk.code ++ (b.route ++ b.body)))
def extra := pad 92 b.chains ++ (pad 263 b.header ++ packCode)
def tail := pad 89 b.paths ++ b.extra
def parts := Signer.parts b.gap b.tail b.fOpen
theorem route_length : b.route.length = 144 := by
  rw [route,List.length_append,pad_length b.hr]
  rfl
theorem gridFits : (Sr.UO.Guard.Grid.code ++ back).length ≤ 53 := by
  rw [List.length_append,Sr.UO.Guard.Grid.length]; decide
theorem length : b.gap.length = 1351 := by
  apply Signer.fGap_length Mid.Sign.prepare_fits Mid.Sign.owner_fits
  rw [List.length_append,pad_length (by decide : (setup ++ carryCode).length ≤ 52),List.length_append,
    Walk.length,List.length_append,b.route_length,body,List.length_append,pad_length b.hs,
    List.length_append,pad_length (by decide : retryCode.length ≤ 2),List.length_append,
    pad_length gridFits]
  have := b.ht
  omega
theorem tail_length : b.tail.length = 444 + packCode.length := by
  rw [tail,List.length_append,pad_length b.hp,extra,List.length_append,pad_length b.hc,
    List.length_append,pad_length b.hh]
  omega
theorem limit : b.tail.length = 867 := by
  rw [b.tail_length,packCode,RvsPackP.packCodeImpl_len]
theorem slot : CodeAt b.parts.runtime Mid.SignPack.holePC Mid.SignPack.signSlot := by
  have hsp : b.parts.scan.length + b.parts.batch.length = 53 := by
    simp only [parts, Signer.parts, List.length_cons, List.length_nil, List.length_take,
      List.length_append, List.length_replicate]; omega
  have htailLen : b.parts.tail.length = 4367 := by
    rw [b.parts.length, parts, Signer.parts_length b.length, b.limit]
  have hcode : CodeAt b.parts.runtime 0x3480 b.parts.tail := by
    obtain ⟨_,_,_,_,_,_,_,route⟩ :=
      Sr.UO.Retry.Lower.linked b.parts.scan b.parts.batch Starts.bootJump b.parts.fail b.parts.win b.parts.tail b.parts.extra
        hsp (by rw [htailLen]; decide)
    exact route
  obtain ⟨pfx, hpfxLen, hpfxEq⟩ : ∃ pfx : List (BitVec 32), pfx.length = 3442 ∧
      b.parts.tail = pfx ++ (b.tail ++ Mid.SignPack.core) := by
    refine ⟨Sr.UO.Retry.Lower.route b.parts.stop (Sr.TopE.Select.code 0xf2dff06f ([0x2240006f#32] ++
        Survive.Starts.drivers b.parts.exit (Survive.Starts.boot ++ Sr.TopE.Select.Fallback.signerTail))) ++
      Signer.body (Loop.tail (Loop.Resume.code ++ (Loop.Row.body ++ b.gap)) []), ?_, ?_⟩
    · have hlenPfx : (Sr.UO.Retry.Lower.route b.parts.stop (Sr.TopE.Select.code 0xf2dff06f ([0x2240006f#32] ++
          Survive.Starts.drivers b.parts.exit (Survive.Starts.boot ++ Sr.TopE.Select.Fallback.signerTail)))).length = 971 := by
        have n (l : Fin 4) : (Survive.Starts.block l).length = 32 := by fin_cases l <;> rfl
        simp only [Sr.UO.Retry.Lower.route, Sr.TopE.Select.code_length,
          Survive.Starts.drivers, List.length_append, List.length_cons, List.length_nil, n,
          show Survive.Starts.boot.length = 4 from rfl,
          Sr.TopE.Select.Fallback.signerTail, Sr.TopE.Select.Fallback.schedule_length]
      have hlenBody : (Signer.body (Loop.tail (Loop.Resume.code ++ (Loop.Row.body ++ b.gap)) [])).length = 2471 := by
        simp only [Signer.body, Loop.tail, List.length_append, List.length_nil, Loop.Row.body_length, b.length,
          show Release.code.length = 18 from rfl, show Begin.code.length = 67 from rfl,
          show Strip.code.length = 51 from rfl, show Loop.code.length = 29 from rfl,
          show Loop.Gate.code.length = 74 from rfl, show Loop.Fields.start.length = 84 from rfl,
          show Loop.Short.code.length = 28 from rfl, show Loop.Resume.code.length = 80 from rfl,
          show Loop.Fields.finish.length = 28 from rfl]
      rw [List.length_append, hlenPfx, hlenBody]
    · simp only [Parts.tail, parts, Signer.parts, Sr.UO.Retry.Lower.route, Sr.TopE.Select.code,
        Parts.batchTail, Survive.Starts.drivers, Signer.body, Loop.tail,
        List.append_assoc, List.cons_append, List.nil_append]
  rw [hpfxEq] at hcode
  have tailBoth := (Fold91.split_code hcode).2
  rw [Fold91.next, hpfxLen] at tailBoth
  have tailAt : CodeAt b.parts.runtime 0x6a48 b.tail := (Fold91.split_code tailBoth).1
  obtain ⟨_, main⟩ := Fold91.split_code tailAt
  rw [Fold91.next, Signer.pad_length b.hp] at main
  change CodeAt b.parts.runtime 0x6bac b.extra at main
  obtain ⟨_, main⟩ := Fold91.split_code main
  rw [Fold91.next, Signer.pad_length b.hc] at main
  change CodeAt b.parts.runtime 0x6d1c (Signer.pad 263 b.header ++ packCode) at main
  have hhead : CodeAt b.parts.runtime 0x6d1c b.header :=
    (Fold91.split_code (Fold91.split_code main).1).1
  obtain ⟨rest, hrest⟩ := b.hh_slot
  have hlen : 36 + 227 ≤ b.header.length := by
    have := congrArg List.length hrest
    simp only [List.length_append, Mid.SignPack.signSlot_len, List.length_drop] at this
    omega
  have sub := CodeAt.sub hhead 36 227 hlen
  have heq : (b.header.drop 36).take 227 = Mid.SignPack.signSlot := by
    rw [← hrest, List.take_left' Mid.SignPack.signSlot_len]
  rwa [heq] at sub
theorem size : b.parts.image.byteSize = 29772 :=
  Signer.parts_size b.length b.limit b.slot
structure Proofs : Prop where
  search : ∀ {im : Image}, CodeAt im 0x66f8 b.search → SearchSpec im
  twins : ∀ {im : Image}, CodeAt im 0x6818 b.twins → TwinsSpec im
  reread : ∀ {im : Image}, CodeAt im 0x6694 b.reread → ReadSpec im
  fOpen : ∀ {im : Image}, CodeAt im 0x1c48 b.fOpen → FOpenSpec im
  paths : ∀ {im : Image}, CodeAt im 0x6a48 b.paths → PathsSpec im
  chains : ∀ {im : Image}, CodeAt im 0x6bac b.chains → ChainsSpec im
  header : ∀ {im : Image}, CodeAt im 0x6d1c b.header → HeaderSpec im
  bounds : OpeningBounds
  fields : FieldsSpec
  range : OwnerRange
open Fold91 (split_code)
/-- The linked addresses are independent of all ten behavioral proofs. -/
structure TailAt (im : Image) : Prop where
  carry : CodeAt im 0x61d4 carryCode
  reread : CodeAt im 0x6694 b.reread
  fOpen : CodeAt im 0x1c48 b.fOpen
  paths : CodeAt im 0x6a48 b.paths
  chains : CodeAt im 0x6bac b.chains
  header : CodeAt im 0x6d1c b.header
  pack : CodeAt im 0x7138 packCode
/-- Carry and reread are placed by the gap, fOpen by the batch hole. -/
theorem tail_at {im : Image} (h : CodeAt im 0x6a48 b.tail) (carry : CodeAt im 0x61d4 carryCode)
    (read : CodeAt im 0x6694 b.reread) (fo : CodeAt im 0x1c48 b.fOpen) : b.TailAt im := by
  obtain ⟨path,main⟩ := split_code h
  rw [Fold91.next,pad_length b.hp] at main
  change CodeAt im 0x6bac b.extra at main
  obtain ⟨chain,main⟩ := split_code main
  rw [Fold91.next,pad_length b.hc] at main
  change CodeAt im 0x6d1c _ at main
  obtain ⟨head,pack⟩ := split_code main
  rw [Fold91.next,pad_length b.hh] at pack
  exact ⟨carry,read,fo,(split_code path).1,
    (split_code chain).1,(split_code head).1,pack⟩
theorem close_sites (proof : b.Proofs) {im : Image} (h : CodeAt im 0x6a48 b.tail)
    (carry : CodeAt im 0x61d4 carryCode) (read : CodeAt im 0x6694 b.reread)
    (fo : CodeAt im 0x1c48 b.fOpen)
    (hole : CodeAt im 0x651c ShrincsGolfCandidate.S2769.Machine.hlpMuladd)
    (varHole : CodeAt im 0x1e94 ShrincsGolfCandidate.S2769.Machine.hlpEmitVar) : Closing im := by
  have l := b.tail_at h carry read fo
  have hmul : CodeAt im (0x7138#64 - BitVec.ofNat 64 (4 * 775))
      ShrincsGolfCandidate.S2769.Machine.hlpMuladd :=
    (by rwa [show (0x7138#64 : Word) - BitVec.ofNat 64 (4 * 775) = 0x651c#64 from by decide])
  have hvar : CodeAt im (0x7138#64 - BitVec.ofNat 64 (4 * 5289))
      ShrincsGolfCandidate.S2769.Machine.hlpEmitVar :=
    (by rwa [show (0x7138#64 : Word) - BitVec.ofNat 64 (4 * 5289) = 0x1e94#64 from by decide])
  exact ⟨proof.reread l.reread,proof.fOpen l.fOpen,proof.paths l.paths,proof.chains l.chains,
    proof.header l.header,l.carry,pack_run l.pack hmul hvar,proof.bounds,proof.fields⟩
structure GapAt (im : Image) : Prop where
  controller : Mid.Sign.At im
  prepare : CodeAt im 0x5614 Mid.Sign.prepareCode
  owner : CodeAt im 0x5cb4 Mid.Sign.ownerCode
  init : CodeAt im 0x6174 setup
  walk : Walk.At im
  route : Route.At im
  search : CodeAt im 0x66f8 b.search
  retry : CodeAt im 0x673c retryCode
  grid : CodeAt im 0x6744 Sr.UO.Guard.Grid.code
  jump : CodeAt im 0x6814 back
  twins : CodeAt im 0x6818 b.twins
  carry : CodeAt im 0x61d4 carryCode
  reread : CodeAt im 0x6694 b.reread
/-- `Route.linked` reads only the first 119 words of `Route.code`. -/
theorem route_head {im : Image} (hc : CodeAt im 0x64b8 (Route.code.take 119)) : Route.At im :=
  ⟨⟨CodeAt.sub hc 0 2 (by decide),CodeAt.sub hc 2 5 (by decide),CodeAt.sub hc 7 3 (by decide),
    CodeAt.sub hc 40 4 (by decide),CodeAt.sub hc 44 3 (by decide),CodeAt.sub hc 47 2 (by decide),
    CodeAt.sub hc 49 14 (by decide),CodeAt.sub hc 63 1 (by decide),CodeAt.sub hc 64 2 (by decide)⟩,
   CodeAt.sub hc 10 2 (by decide),CodeAt.sub hc 12 1 (by decide),CodeAt.sub hc 13 12 (by decide),
   CodeAt.sub hc 66 2 (by decide),CodeAt.sub hc 68 3 (by decide),CodeAt.sub hc 71 1 (by decide),
   CodeAt.sub hc 72 17 (by decide),CodeAt.sub hc 89 8 (by decide),CodeAt.sub hc 97 8 (by decide),
   ⟨CodeAt.sub hc 105 4 (by decide),CodeAt.sub hc 109 1 (by decide),CodeAt.sub hc 110 8 (by decide)⟩,
   CodeAt.sub hc 118 1 (by decide),
   (by
     have h : ((Route.code.take 119).drop 25).take 15 = ShrincsGolfCandidate.S2769.Machine.hlpMuladd := rfl
     have hc' := CodeAt.sub hc 25 15 (by decide)
     rw [h] at hc'
     convert hc' using 2
     decide)⟩
theorem gap_at {im : Image} (front : CodeAt im 0x54bc b.gap) : b.GapAt im := by
  obtain ⟨hc,prep,own,code⟩ := Signer.fGap_linked Mid.Sign.prepare_fits Mid.Sign.owner_fits front
  obtain ⟨init,code⟩ := split_code code
  rw [Fold91.next,pad_length (by decide : (setup ++ carryCode).length ≤ 52)] at code
  obtain ⟨walk,code⟩ := split_code code
  rw [Fold91.next,Walk.length] at code
  obtain ⟨route,code⟩ := split_code code
  rw [Fold91.next,b.route_length] at code
  change CodeAt im 0x66f8 b.body at code
  obtain ⟨search,code⟩ := split_code code
  rw [Fold91.next,pad_length b.hs] at code
  obtain ⟨retry,code⟩ := split_code code
  rw [Fold91.next,pad_length (by decide : retryCode.length ≤ 2)] at code
  obtain ⟨table,twins⟩ := split_code code
  rw [Fold91.next,pad_length gridFits] at twins
  obtain ⟨grid,jump⟩ := split_code (split_code table).1
  obtain ⟨setupAt,carryAt⟩ := split_code (split_code init).1
  obtain ⟨head,hole⟩ := split_code route
  change CodeAt im 0x6694 (pad 25 b.reread) at hole
  exact ⟨hc,prep,own,setupAt,Walk.linked walk,route_head head,
    (split_code search).1,(split_code retry).1,grid,jump,twins,carryAt,(split_code hole).1⟩
open Sr.TopE.Select.Fallback (signerTail schedule_length) in
theorem linked_control : Resume.At b.parts.image 0x45cc ∧
    b.GapAt b.parts.image ∧ b.TailAt b.parts.image := by
  have fit : b.parts.Fits := Signer.parts_fit b.length b.limit b.slot
  have len : (Resume.code ++ (Row.body ++ b.gap)).length = 2092 := by
    rw [List.length_append,List.length_append,Row.body_length,b.length]
    rfl
  have entry : Release.entry signerTail = 0x43ac := by
    rw [Release.entry,Fold91.next,signerTail,schedule_length]
    rfl
  obtain ⟨_,_,_,_,_,_,mid,rest,_⟩ :=
    Signer.linked_attempt fit signerTail _ (b.tail ++ Mid.SignPack.core) len rfl 0xf28
      (by change decodeInstruction (0x7290006f : BitVec 32) = _; rfl) (by rw [entry]; rfl)
  rw [entry] at mid rest
  obtain ⟨resume,rows⟩ := split_code mid
  obtain ⟨_,gap⟩ := split_code rows
  rw [Fold91.next,Row.body_length] at gap
  have g := b.gap_at gap
  have fo := Signer.parts_batch_at (gap := b.gap) (tail := b.tail) (fOpen := b.fOpen) fit
    (by have := b.hf; omega)
  exact ⟨Resume.placed resume,g,b.tail_at (split_code rest).1 g.carry g.reread fo⟩
theorem linked : b.GapAt b.parts.image ∧ b.TailAt b.parts.image :=
  b.linked_control.2
/-- Check the linked F query as soon as both search routines are available. -/
theorem query_run {cr : Nat}
    (search : CodeAt b.parts.image 0x66f8 b.search → SearchSpec b.parts.image)
    (twins : CodeAt b.parts.image 0x6818 b.twins → TwinsSpec b.parts.image)
    (ready : WalkReady gd o s) (hcr : cr < htCarryT 0) (fix : OfferFix (parentF gd cr) s)
    (top : ub s 112 = w (mTop 4)) (skip : ub s 120 = w SKIP_K) :
    SimRun b.parts.image s (query gd o cr) 365000000 (postSearch gd cr s) := by
  have l := b.linked.1
  exact msUF (Signer.parts_fit b.length b.limit b.slot) l.walk l.route
    (search l.search) (twins l.twins) ready hcr fix top skip
theorem suffix (proof : b.Proofs)
    (front : CodeAt b.parts.image 0x54bc b.gap) (tail : CodeAt b.parts.image 0x6a48 b.tail) :
    Suffix b.parts := by
  have l := b.gap_at front
  have fit : b.parts.Fits := Signer.parts_fit b.length b.limit b.slot
  have fo := Signer.parts_batch_at (gap := b.gap) (tail := b.tail) (fOpen := b.fOpen) fit
    (by have := b.hf; omega)
  exact @suffix_run b.parts fit l.controller (Mid.Sign.owner_run l.owner)
    (Mid.Sign.prepare_run l.prepare) ⟨l.init,l.grid,l.jump,l.walk,l.route,proof.search l.search,
      proof.twins l.twins,l.retry,b.close_sites proof tail l.carry l.reread fo l.route.hole
        (ShrincsGolfCandidate.S2769.Machine.Survive.Starts.Parts.unrank_tail_at (p := b.parts) fit),proof.range⟩
theorem simulation (proof : b.Proofs) {imgs : Program → Image} (image : imgs .sign = b.parts.image) :
    Signer.Simulation imgs :=
  Signer.simulate_of_suffix b.length b.limit b.slot image (b.suffix proof)
theorem sign_ok (proof : b.Proofs) {imgs : Program → Image} (image : imgs .sign = b.parts.image) :
    Survive.Signer.PairedSignerOk imgs :=
  (b.simulation proof image).ok
end Blocks
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
