import ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestContract
import ShrincsGolfCandidate.Bgs4.Machine.WidthSignHt
import ShrincsGolfCandidate.Bgs4.Machine.WidthSignEnd
import ShrincsGolfCandidate.Bgs4.Machine.WidthGateRun

namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignCompose
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Codebook Scheme Rv Images Base SignProof
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

abbrev Bound {α : Type} (s : MachineState) (p : OracleComp HashSpec α) (steps cycles : Nat)
    (P : MachineState → α → Prop) :=
  SimRun WidthImages.signImage s p steps (fun t a c => P t a ∧ c.cycles≤cycles)

theorem seq {α β : Type} {s : MachineState} {p : OracleComp HashSpec α} {next : α → OracleComp HashSpec β}
    {m k m' k' : Nat} {P : MachineState → α → Prop} {Q : MachineState → β → Prop}
    (head : Bound s p m k P) (tail : ∀ t a,P t a → Bound t (next a) m' k' Q) :
    Bound s (p >>= next) (m+m') (k+k') Q := by
  apply (SimRun.bind (m₂:=m') (P₂:=fun _ _ _ u a c=>Q u a ∧ c.cycles≤k') head
    (fun t a _ h _ => tail t a h.1)).conseq le_rfl
  rintro u b c ⟨_,_,c1,c2,⟨_,hc1⟩,_,⟨post,hc2⟩,_,rfl⟩ _
  exact ⟨post,Nat.add_le_add hc1 hc2⟩

private theorem weaker {α : Type} {s : MachineState} {p : OracleComp HashSpec α} {m k m' k' : Nat}
    {P Q : MachineState → α → Prop} (head : Bound s p m k P) (hm : m≤m') (hk : k≤k')
    (implies : ∀ t a,P t a → Q t a) : Bound s p m' k' Q :=
  head.conseq hm (fun t a _ h _ => ⟨implies t a h.1,h.2.trans hk⟩)

abbrev PrfContract := ∀ sk msg (s : MachineState), s.pc=0x105c#64 → s.getReg .x5=0 →
    hashArgumentsValid s=true → hashInput s=wirePrfMsg (skPrfOf sk) msg →
    WidthHooks.Parts WidthImages.signImage s (wirePrfMsg (skPrfOf sk) msg)

theorem prologue (hook : PrfContract) (sk : SecretKey) (msg : Message) :
    Bound (initialState WidthImages.submission .sign (sk,msg)) (hQuery (wirePrfMsg (skPrfOf sk) msg))
      6800 7200 (fun s a => WidthSignStart.Ready sk msg a s) := by
  obtain ⟨n,c,s,hN,hC,start,hpc,h0,hv,hq,post⟩ := WidthSignStart.initial sk msg
  let q := wirePrfMsg (skPrfOf sk) msg
  have hash := WidthHooks.parts_run (hook sk msg s hpc h0 hv hq)
  have identity : WidthProject.answer q=id := by
    funext x
    have tag : queryTag q≠TAG_CIRCUIT := by rw [queryTag_wirePrfMsg];decide
    simp [WidthProject.answer,WidthProject.cut,tag]
  change SimRun WidthImages.signImage s (WidthProject.answer q <$> Base.qQuery q) 63 _ at hash
  rw [identity,id_map] at hash
  have hashReady : Bound s (hQuery q) 63 400 (fun t a=>t=writeHash s a) := by
    apply hash.conseq le_rfl
    rintro t a z ⟨ht,_,hc,_,_⟩ _
    exact ⟨ht,hc.trans (by change ORACLE_QUERY_RISCV_CYCLES*(wirePrfMsg (skPrfOf sk) msg).blocks+62≤400;rw [blocks_wirePrfMsg];decide)⟩
  have after (u : MachineState) (a : BitVec 256) (eq : u=writeHash s a) :
      Bound u (pure a) 11 11 (fun t v => WidthSignStart.Ready sk msg v t) := by
    subst u
    obtain ⟨v,p,ready⟩ := post a
    apply (SimRun.of_steps_val a p).conseq le_rfl
    rintro t b z ⟨rfl,rfl,rfl⟩ _
    exact ⟨ready,le_rfl⟩
  have whole := seq hashReady after
  rw [bind_pure] at whole
  apply (SimRun.steps_then start whole).conseq (by omega)
  rintro u a z ⟨v,⟨out,cy⟩,_,rfl⟩ _
  exact ⟨out,by simp only [ExecCost.add];omega⟩

def continuation (sk : SecretKey) (r : BitVec 128) : Option (Nat × GoodDigest) → OracleComp HashSpec (Option WidthWire.Short)
  | none => pure none
  | some (ctr,gd) => do
    let (rt,ns) ← WidthProjected.run (bgsSignFtsM (skSeedOf sk) gd)
    let out ← WidthBudget.signLayers WidthPublic.signPlan (skSeedOf sk) D_LAYERS gd.pos.toNat rt ((ns,[]),WidthFlags.forest gd)
    pure (out >>= WidthPublic.signPlan.finish r ctr gd)

def body (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option WidthWire.Short) := do
  let a ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  let r := a.extractLsb' 0 128
  let found ← searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0
  continuation sk r found

theorem program_eq (sk : SecretKey) (msg : Message) : WidthPublic.sign (sk,msg)=body sk msg := by
  unfold WidthPublic.sign WidthBudget.sign body
  apply congrArg (fun (k : BitVec 256 → OracleComp HashSpec (Option WidthWire.Short)) =>
    hQuery (wirePrfMsg (skPrfOf sk) msg) >>= k)
  funext a
  apply congrArg (fun (k : Option (Nat × GoodDigest) → OracleComp HashSpec (Option WidthWire.Short)) =>
    searchLoop (fun c => wireHMsg c (a.extractLsb' 0 128) msg) decodeHMsg M_FTS 0 >>= k)
  funext f
  cases f with
  | none => rfl
  | some z =>
    rcases z with ⟨ctr,gd⟩
    simp only [WidthPublic.signPlan,WidthBudget.rawPlan,bind_assoc,pure_bind,continuation]

variable [WidthLift.Gate WidthHooks.signMirror (SG_PC_ht_build_tree+148#64)]
  [WidthLift.Gate WidthHooks.signMirror (SG_PC_ht_build_tree+496#64)]
  [WidthLift.Gate WidthHooks.signMirror (SG_PC_ht_build_tree+740#64)]
  [WidthLift.Gate WidthHooks.signMirror (SG_PC_run_chain+92#64)]

theorem following (skSeed r : BitVec 128) (ctr : Nat) (gd : GoodDigest) (t : MachineState) (x : Node × List Node)
    (cap : ctr<M_FTS) (endp : WidthSignForestContract.End skSeed r ctr gd t x) :
    Bound t (do
      let out ← WidthBudget.signLayers WidthPublic.signPlan skSeed D_LAYERS gd.pos.toNat x.1 ((x.2,[]),WidthFlags.forest gd)
      pure (out >>= WidthPublic.signPlan.finish r ctr gd))
      (WidthSignHt.stepBound 4+4310) (WidthSignHt.cycleBound 4+4310) WidthSignEnd.Halted := by
  have layers := WidthSignHt.run skSeed r ctr D_LAYERS gd.pos.toNat x.1 x.2 [] (WidthFlags.forest gd) t
    (by decide) le_rfl gd.pos.isLt endp.pc endp.sp endp.layer endp.pos endp.root0 endp.root1 endp.root2
    endp.ht endp.stored endp.counters (WidthFlags.forest_len gd) endp.flags
  have lh : Bound t (WidthBudget.signLayers WidthPublic.signPlan skSeed D_LAYERS gd.pos.toNat x.1 ((x.2,[]),WidthFlags.forest gd))
      (WidthSignHt.stepBound 4) (WidthSignHt.cycleBound 4) (WidthSignHt.Finish skSeed r ctr) :=
    layers.conseq le_rfl (fun _ _ _ h _ => ⟨h.2.2,h.2.1⟩)
  exact seq lh (fun u a h => WidthSignEnd.finish skSeed r ctr gd u a cap h)

def afterSteps := WidthSignForestContract.limit+WidthSignHt.stepBound 4+4310
def afterCycles := WidthSignForestContract.limit+WidthSignHt.cycleBound 4+4310

theorem rest (forest : WidthSignForestContract.Contract) (sk : SecretKey) (msg : Message) (a : BitVec 256)
    (s : MachineState) (ready : WidthSignStart.Ready sk msg a s) :
    Bound s (do
        let found ← searchLoop (fun c => wireHMsg c (a.extractLsb' 0 128) msg) decodeHMsg M_FTS 0
        continuation sk (a.extractLsb' 0 128) found)
      (50*M_FTS+afterSteps) (180*M_FTS+afterCycles) WidthSignEnd.Halted := by
  let r := a.extractLsb' 0 128
  have md := WidthSignMDig.run r msg M_FTS 0 s (by decide) (Nat.zero_add _) ready.pc ready.ctr ready.cap ready.buf ready.tail
  apply (SimRun.bind (m₂:=afterSteps) (P₂:=fun _ _ _ u v c=>WidthSignEnd.Halted u v ∧ c.cycles≤afterCycles) md ?_).conseq le_rfl
  swap
  · intro t found c hf _
    obtain ⟨_,_,post⟩ := hf
    cases found with
    | none => exact weaker (WidthSignEnd.fail t post) (by decide) (by decide) (fun _ _ h=>h)
    | some z =>
      obtain ⟨ctr,gd⟩ := z
      obtain ⟨ans,decode,cap,pc,reg,dig,regs,mem⟩ := post
      have fr := forest sk msg a s ready t gd ans ctr decode cap pc reg dig regs mem
      have run := seq fr (fun u x h => following (skSeedOf sk) r ctr gd u x cap h)
      exact weaker run (by unfold afterSteps;omega) (by unfold afterCycles;omega) (fun _ _ h=>h)
  · rintro t v c ⟨_,_,c1,c2,⟨_,old,_⟩,_,⟨out,new⟩,_,rfl⟩ _
    exact ⟨out,Nat.add_le_add old new⟩

theorem before_halt (hook : PrfContract) (forest : WidthSignForestContract.Contract) (sk : SecretKey) (msg : Message) :
    Bound (initialState WidthImages.submission .sign (sk,msg)) (WidthPublic.sign (sk,msg))
      (6800+(50*M_FTS+afterSteps)) (7200+(180*M_FTS+afterCycles)) WidthSignEnd.Halted := by
  rw [program_eq];exact seq (prologue hook sk msg) (fun t a ready => rest forest sk msg a t ready)

#print axioms before_halt
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignCompose
