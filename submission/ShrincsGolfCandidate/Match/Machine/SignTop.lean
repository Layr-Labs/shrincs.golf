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
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Signer
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.MemPreds
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open OracleComp Riscv Scheme Survive.Starts
open ShrincsGolfCandidate.S2795 (skSeedOf skPrfOf)
open ShrincsGolfCandidate.S2795.Wire (wirePrfMsg)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
def signRest (sk : SecretKey) (msg : Message) (z : TreeOut × Sparse.Cache) :
    OracleComp HashSpec (Option Sig) := do
  match z.1.top with
  | none => pure none
  | some pair =>
    let a ← hQuery (wirePrfMsg (skPrfOf sk) msg)
    Bud.pairedLoop searchP (Bud.againU fullUP) (skSeedOf sk) msg ⟨pair, z.2⟩ (saltSeed a) M_FTS 0 0 {}
def cycleBound : Nat := 68650000000
def signResult (spent : Nat) (e : Execution) (o : Option Sig) (blocks _calls : Nat) : Prop :=
  (if e.exit = .success then some (readBuffer e.state 80 S_BYTES) else none) = o ∧
  e.compressions = blocks ∧ spent + e.cycles ≤ cycleBound
def signHalt (im : Image) (spent : Nat) (e : Execution) (o : Option Sig) (blocks calls : Nat) : Prop :=
  signResult spent e o blocks calls ∧ Loop.Done im e.state o ∧
  e.exit = (if o.isSome then .success else .failure)
def Simulation (imgs : Program → Image) : Prop :=
  ∀ sk msg, ExecSim (signHalt (imgs .sign) 0)
    (execute (imgs .sign) CYCLE_LIMIT (initialState (Top.sub69 layout69 imgs) .sign (sk,msg)))
    (Bud.pairedIdeal searchP (Bud.againU fullUP) sk msg)
theorem Simulation.cycles_le {imgs : Program → Image} (run : Simulation imgs)
    (hash : Hash) (input : Input Red.Sizes69 .sign) :
    (evalWithAnswerFn hash ((Top.sub69 layout69 imgs).run .sign input)).cycles ≤ cycleBound := by
  obtain ⟨sk,msg⟩ := input
  refine le_of_eq_of_le (eval_run_cycles (Top.sub69 layout69 imgs) .sign (sk,msg) hash) ?_
  have cost := ((run sk msg).eval hash).1.2.2
  rwa [Nat.zero_add] at cost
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
  carry : t.getMem 0x1a038 = w (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2
variable {p : Parts} {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
  {fuel i j : Nat} {gd : PairedVerify.Item} {c : PrefixCache} {w2 w1 w0 : Selected} {a2 a1 a0 : Active}
  {s t : MachineState} {o : Mid.Sign.OwnerOut}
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
structure SearchReady (gd : PairedVerify.Item) (o : Mid.Sign.OwnerOut) (t : MachineState) : Prop where
  pc : t.pc = 0x3488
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
theorem guard_blocks (fit : p.Fits) :
    Sr.UO.Guard.Blocks p.image ∧
      CodeAt p.image 0x2414 Sr.UO.Guard.pickCode :=
  p.guard_blocks fit
structure WalkReady (gd : PairedVerify.Item) (o : Mid.Sign.OwnerOut) (t : MachineState) : Prop where
  pc : t.pc = 0x36fc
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
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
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
theorem putRem_run_safe {im : Image} {pc : Word} {s : MachineState} {l : Nat}
    (hc : CodeAt im pc putRem) (hp : s.pc = pc) (hl : l < 4)
    (ptr : s.getReg .x8 = remSlot l) :
    ∃ t, SignVmSafe.SafeSteps im s 2 2 t ∧ t.pc = pc+8 ∧
      t.getMem (remSlot l) = s.getReg .x10 ∧ t.getMem (remSlot l+8#64) = s.getReg .x11 ∧
      (∀ a, a ≠ remSlot l → a ≠ remSlot l+8#64 → t.getMem a = s.getMem a) ∧
      ∀ r, t.getReg r = s.getReg r := by
  have ok : SignVmSafe.safeAccessValid (s.getReg .x8) 8 = true ∧ SignVmSafe.safeAccessValid (s.getReg .x8+8) 8 = true := by
    rw [ptr]
    interval_cases l <;> decide
  refine ⟨_,SignVmSafe.symRun_safe_reloc putRemBlock rfl hc s hp (by
    simp only [SignVmSafe.obligsSafe,putRemBlock.res,SignVmSafe.obligAllSafe,SignVmSafe.obligHoldsSafe,Addr.eval,E.eval,BitVec.add_zero]
    exact ok.symm),bv_reloc_pc0 pc 8,?_,?_,?_,?_⟩
  · have ne : remSlot l ≠ remSlot l+8#64 := by interval_cases l <;> decide
    simp [SymState.toState_getMem,putRemBlock.res,memEval,Addr.eval,E.eval,ptr,ne]
  · simp [SymState.toState_getMem,putRemBlock.res,memEval,Addr.eval,E.eval,ptr]
  · intro a ha hb
    simp [SymState.toState_getMem,putRemBlock.res,memEval,Addr.eval,E.eval,ptr,ha,hb]
  · intro r
    cases r <;> rfl
theorem rem_run_safe {im : Image} {pc : Word} {s : MachineState} {l : Nat} {o : LayerOut}
    (hc : CodeAt im 0x1f88 carryCode) (hs : CodeAt im pc putRem) (hl : l < 4)
    (hp : s.pc = 0x1f88) (ra : s.getReg .x1 &&& ~~~1#64 = pc)
    (ptr : s.getReg .x8 = remSlot l) (node : NodeRegs s .x10 .x11 .x12 (o.path.getD 0 0))
    (d : s.getReg .x13 = w (htCarryT l)) :
    ∃ t k c, k ≤ 514 ∧ c ≤ 514 ∧ SignVmSafe.SafeSteps im s k c t ∧ t.pc = pc+8 ∧
      W2At t (ADDR_CARRY + w (16*(l+1))) (auth0Strip l (o.path.getD 0 0)).1 ∧
      t.getReg .x12 = w (auth0Strip l (o.path.getD 0 0)).2 ∧ RegsPreserved callerClob s t ∧
      ∀ a, a ≠ remSlot l → a ≠ remSlot l+8#64 → t.getMem a = s.getMem a := by
  obtain ⟨v,k,c,bk,bc,call,ret,lo,hi,bit⟩ :=
    carry_run_safe hc s _ l hl hp node.1 node.2.1 node.2.2 d
  obtain ⟨t,save,pt,x,y,mem,regs⟩ := putRem_run_safe hs (ret.1.trans ra) hl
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
  hit : ∀ s : MachineState, s.pc = hitPC → s.getReg .x3 = 0x3948 →
    Steps im s 2 2 (s.setPC 0x3948)
  lost : ∀ s : MachineState, s.pc = failPC → s.getReg .x3 = 0x3948 →
    Steps im s 2 2 (s.setPC 0x393c)
  more : ∀ s : MachineState, s.pc = u1P 44 → s.getReg .x3 = 0x3948 →
    Steps im s 1 1 (s.setPC 0x36fc)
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
  pc : s.pc = 0x1af8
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
      ((t.pc = 0x3760 ∧ z = none) ∨ ∃ a b x y ans,
        Candidate gd.pos.uLog t a b x y ∧ z = chosen a b x y ans ∧
        WDigs t ((HT0.checked cr ans).getD []) (htL 0))
def twinWrites : List (Nat × Nat) :=
  [(0x50000,0x78000),(0x700000,0xb40000),(0xeda000,0xfa0000)]
def TwinsVmSpec {hostIm guestIm : Image} {retPC enterPC : Word}
    (E : SignVmSafe.VmEngine hostIm guestIm retPC enterPC) : Prop :=
  CodeAt hostIm 0x2ed8 CODE_sort → retPC &&& ~~~1#64 = retPC →
  ∀ {u g a b x y}, 4 ≤ u → u ≤ 6 → g.pc = 0x23f4#64 →
    Candidate u (g.setPC 0x1af8) a b x y →
    SignVmSafe.VmRun E g (pure ()) (SFit.sortBelow false (ftsShape u) + 25000000) fun g' _ cost =>
      cost.cycles ≤ SFit.sortBelow false (ftsShape u) + 25000000 ∧
      cost.blocks = 0 ∧ cost.calls = 0 ∧
      MemEqOutside twinWrites g g' ∧
      if a.twins || b.twins then g'.pc = 0x673c#64 else
        g'.pc = 0x6694#64 ∧ VTAt g' 0x60000 (a.pick x) 2 ∧ VTAt g' 0x60000 (b.pick y) 3 ∧
        MidAt g' (a.pick x) (u+2) 2 ∧ MidAt g' (b.pick y) (u+2) 3
def fWrites : List (Nat × Nat) :=
  [(slotA 1,slotA 4),(mnodeA 0,mnodeA 6),(0x1a40,0x1a48)]
def FOpenSpec (im : Image) : Prop :=
  ∀ {s : MachineState} {gd : PairedVerify.Item} {q : VT × VT} {g es},
    s.pc = 0x1b70 → Mid.DigMem s gd → PairFAt s 0x60000 gd.pos.uLog q →
    NodeAt s (w (slotA 0)) g → (∀ i < 43, NodeAt s (w (slotA (4+i))) (es.getD i 0)) →
    ∃ t k c, k ≤ 200 ∧ c ≤ 200 ∧ SignVmSafe.SafeSteps im s k c t ∧ t.pc = 0x1c24 ∧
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
  CodeAt im 0x1f88 carryCode →
  ∀ {p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s} (ds : List Nat),
    Retained p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s → s.pc = 0x1c24 →
    ∃ t k c, k ≤ 10000 ∧ c ≤ 10000 ∧ SignVmSafe.SafeSteps im s k c t ∧ t.pc = 0x1d88 ∧
      MemEqOutside (pathWrites gd.pos) s t ∧
      ∀ l < 4, PathMem t gd.pos l (layers gd.pos top w2 w1 w0 a2 a1 a0 ds l)
def chainWrites := [(slotA 47,slotA 133),(0x40000,0x50000),(0xf80000,0xfa0000)]
def ChainsSpec (im : Image) : Prop :=
  ∀ {p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s ds},
    Retained p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s → s.pc = 0x1d88 →
    WDigs s ds (htL 0) → ZeroWord ds →
    ∃ t k c, k ≤ 10000 ∧ c ≤ 10000 ∧ SignVmSafe.SafeSteps im s k c t ∧ t.pc = 0x1ef8 ∧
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
  FieldsSpec → LeafSpecSafe im 0x1fec →
  ∀ {s : MachineState} {gd f os x fuel i j}, s.pc = 0x1ef8 → Survive.RodataAt s → RouteTabAt s →
    Resume.Spill s x fuel i j gd.pos → Mid.DigMem s gd → Limits gd f os →
    FtsInMem s (PairedVerify.old gd) f → (∀ l < 4, LayerInMem s gd.pos l (os l)) →
    ∃ t k c, k ≤ 82000 ∧ c ≤ 82000 ∧ SignVmSafe.SafeSteps im s k c t ∧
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
theorem sort_site (fit : p.Fits) : CodeAt p.image 0x2ed8 CODE_sort :=
  (p.link fit).lower.search.sort
theorem paired_fts (pos u tr lf cr : Nat) (tops : List (Node × Node)) (ds : List Nat) :
    PathInv (fun o => ∀ p a, o = some (p,a) → Guard.FitsPair (u+2) (ftsShape u) p)
      (fullUP (upCtx (ftsCtx pos tops ds) (u+3) 0 tr lf) (PairedVerify.choose0 cr)
        (ftsShape u) (u+3)) :=
  Guard.full_fit (Guard.up (Guard.finishes pos tops ds) _ _ _ _) _ _
def postSearchVm (gd : PairedVerify.Item) (cr : Nat) (s g : MachineState) (y : Answer) (c : ExecCost) :=
  c.cycles ≤ 325000100 ∧ MemEqOutside (searchWrites ++ twinWrites) s g ∧
  match y with
  | none => g.pc = 0x673c#64
  | some (q,a) => g.pc = 0x6694#64 ∧ PairFAt g 0x60000 gd.pos.uLog q ∧
      WDigs g ((HT0.checked cr a).getD []) (htL 0) ∧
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
theorem msUF_vm (fit : p.Fits) (walk : Walk.At p.image) (route : Route.At p.image)
    (search : SearchSpec p.image)
    {guestIm : Image} {retPC : Word}
    {E : SignVmSafe.VmEngine p.image guestIm retPC SignVm.PC_VM_ENTER_AT}
    (hret : retPC &&& ~~~1#64 = retPC) (twins : TwinsVmSpec E)
    (trampRetry : ∀ {u : MachineState}, u.pc = 0x3760#64 →
      ∃ v, Steps p.image u 3 3 v ∧ v.pc = SignVm.PC_VM_ENTER_AT ∧ v.getReg .x5 = 0x673c#64 ∧
        ∀ a, v.getMem a = u.getMem a)
    (enter : ∀ {u : MachineState} {tgt : Word},
      u.pc = SignVm.PC_VM_ENTER_AT → u.getReg .x5 = tgt → SignVm.VmState u →
      ∃ v k, k ≤ 40 ∧ Steps p.image u k k v ∧
        ∃ g, E.Match v g ∧ g.pc = tgt ∧
          (∀ r : Reg, r ≠ .x0 → r ≠ .x1 → g.getReg r = u.getReg r) ∧
          ∀ a : Word, g.getMem a = u.getMem a)
    (hvm : SignVm.VmState s)
    (ready : WalkReady gd o s) (hcr : cr < htCarryT 0) (fix : OfferFix (parentF gd cr) s)
    (top : ub s 112 = w (mTop 4)) (skip : ub s 120 = w SKIP_K) :
    SimRun p.image s (query gd o cr) 370000100 fun h' y c =>
      ∃ g', E.Match h' g' ∧ postSearchVm gd cr s g' y c := by
  obtain ⟨blocks, _⟩ := guard_blocks fit
  have trial := (search (reader fit) walk route blocks ready hcr fix top skip).inv (Out.all _)
  have hbind : SimRun p.image s (query gd o cr >>= pure) (300000000 + 70000100) fun h' y c =>
      ∃ g', E.Match h' g' ∧ postSearchVm gd cr s g' y c := by
    refine SimRun.bind_flat (m₂ := 70000100) trial ?_
    rintro t z cost ⟨⟨bill, frame, h⟩, out⟩ _
    have hvm_t : SignVm.VmState t := hvm.of_mem_ge fun a ha =>
      frame a (by simp only [searchWrites, List.forall_mem_cons, List.not_mem_nil,
        false_implies, implies_true, and_true]; omega)
    rcases h with ⟨pc, rfl⟩ | ⟨a, b, x, y, ans, cand, rfl, digits⟩
    · obtain ⟨u1, st1, hp1, hx5_1, hm1⟩ := trampRetry pc
      obtain ⟨u2, k2, hk2, st2, g2, hm2, gpc2, _, gmem2⟩ := enter hp1 hx5_1 (hvm_t.of_mem_eq hm1)
      refine (SimRun.of_steps_val (none : Answer) (st1.trans st2)).conseq (by omega) ?_
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨g2, hm2, by simp only [ExecCost.add]; omega,
        fun q hq => ((gmem2 q).trans (hm1 q)).trans
          (frame q (fun r hr => hq r (List.mem_append_left _ hr))), gpc2⟩
    · obtain ⟨u1, st1, hp1, hx5_1, hr1, hm1⟩ := p.trampTwins_run fit cand.pc
      obtain ⟨u2, k2, hk2, st2, g2, hm2, gpc2, gr2, gmem2⟩ := enter hp1 hx5_1 (hvm_t.of_mem_eq hm1)
      have hmem_g2 (q : Word) : g2.getMem q = t.getMem q := (gmem2 q).trans (hm1 q)
      have cand_g2 : Candidate gd.pos.uLog (g2.setPC 0x1af8) a b x y := by
        obtain ⟨m, n₀, l, r, eq, sl, sr, evl, evr, idxl, idxr⟩ := cand.rows
        have shape := Guard.describes_fts ready.env.lo
        rw [eq] at shape
        obtain ⟨kids, same⟩ := Route.high_from (first := 2) (s := t) (t := g2.setPC 0x1af8)
          (by decide) le_rfl ready.env.lo ready.env.hi (fun _ _ _ => hmem_g2 _)
        have lim : 4 ≤ 2 ^ (gd.pos.uLog + 4) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by have := ready.env.lo; omega : 2 ≤ gd.pos.uLog + 4)
        have hlg2 : (2 : Nat).log2 = 1 := by decide
        have hlg3 : (3 : Nat).log2 = 1 := by decide
        refine ⟨rfl,
          (gr2 .x2 (by decide) (by decide)).trans ((hr1 .x2 (by decide) (by decide) (by decide)).trans cand.sp),
          Walk.rows_keep ready.env.lo ready.env.hi cand.desc (fun _ _ _ _ => hmem_g2 _),
          ⟨m, n₀, l, r, eq,
           sl.move ready.env.lo ready.env.hi (by decide) (hlg2.symm ▸ shape.2.2.1) evl idxl
             (kids 2 le_rfl (by omega)) (fun j sub => same j sub.geZ),
           sr.move ready.env.lo ready.env.hi (by decide) (hlg3.symm ▸ shape.2.2.2) evr idxr
             (kids 3 (by decide) (by omega)) (fun j sub => same j (by have := sub.geZ; omega)),
           evl, evr, idxl, idxr⟩,
          cand.left, cand.right,
          (gr2 .x24 (by decide) (by decide)).trans ((hr1 .x24 (by decide) (by decide) (by decide)).trans cand.xl),
          (gr2 .x25 (by decide) (by decide)).trans ((hr1 .x25 (by decide) (by decide) (by decide)).trans cand.xr)⟩
      have htw := twins (sort_site fit) hret ready.env.lo ready.env.hi gpc2 cand_g2 u2 hm2
      have htw_map : SimRun p.image u2 (pure (chosen a b x y ans))
          (SFit.sortBelow false (ftsShape gd.pos.uLog) + 25000000)
          (fun h' y_out c => y_out = chosen a b x y ans ∧ ∃ g', E.Match h' g' ∧
            c.cycles ≤ SFit.sortBelow false (ftsShape gd.pos.uLog) + 25000000 ∧
            c.blocks = 0 ∧ c.calls = 0 ∧ MemEqOutside twinWrites g2 g' ∧
            if a.twins || b.twins then g'.pc = 0x673c#64 else
              g'.pc = 0x6694#64 ∧ VTAt g' 0x60000 (a.pick x) 2 ∧ VTAt g' 0x60000 (b.pick y) 3 ∧
              MidAt g' (a.pick x) (gd.pos.uLog + 2) 2 ∧ MidAt g' (b.pick y) (gd.pos.uLog + 2) 3) := by
        simpa only [map_pure] using (SimRun.map (fun _ => chosen a b x y ans) htw).conseq le_rfl
          (fun _ _ _ ⟨_, h', hy⟩ _ => ⟨hy, h'⟩)
      have sortBudget (v : Nat) (hv : 4 ≤ v) (hw : v ≤ 6) :
          SFit.sortBelow false (ftsShape v) ≤ 45000000 := by
        rcases (show v = 4 ∨ v = 5 ∨ v = 6 by omega) with rfl|rfl|rfl <;> decide +kernel
      have limit := sortBudget gd.pos.uLog ready.env.lo ready.env.hi
      obtain ⟨_, _, _, _, eq, _⟩ := cand.rows
      refine (SimRun.steps_then (st1.trans st2) htw_map).conseq (by omega) ?_
      rintro h' _ c₂ ⟨c_tw, ⟨rfl, g', hm', hcy, _, _, frame', h⟩, _, rfl⟩ _
      refine ⟨g', hm', by simp only [ExecCost.add]; omega, ?_, ?_⟩
      · intro q hq
        exact (frame' q (fun r hr => hq r (List.mem_append_right _ hr))).trans
          ((hmem_g2 q).trans (frame q (fun r hr => hq r (List.mem_append_left _ hr))))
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
          refine ⟨h.1, ⟨?_, h.2.1, h.2.2.1, h.2.2.2⟩,
            twin_digits frame' (fun i hi => (hmem_g2 _).trans (digits i hi)), zero_ok acc⟩
          rw [eq]
          rw [eq] at pair
          exact pair
  rw [bind_pure] at hbind
  exact hbind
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
theorem digits_keep {rs : List (Nat × Nat)} {ds : List Nat} (frame : MemEqOutside rs s t)
    (free : ∀ a, 0x1260 ≤ a → a < 0x1310 → ∀ r ∈ rs, a < r.1 ∨ r.2 ≤ a)
    (dig : WDigs s ds (htL 0)) : WDigs t ds (htL 0) := by
  intro l hl
  change l < 21 at hl
  refine (frame _ ?_).trans (dig l hl)
  unfold ADDR_WOTS_DIGS
  rw [bv_ofNat_add,bv_ofNat_toNat_of_lt (by omega)]
  exact free _ (by omega) (by omega)
def carry0 (gd : PairedVerify.Item) (w0 : Selected) :=
  (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2
def args : List (BitVec 32) :=
  [0x01000eb7,0xa70e8e93,0x0001a337,0x03833e03,0x00001337,0x0e033603,
   0x00965593,0x0e833503,0x00c51513,0x00450513,0x00114f37,0xd1ff0f13]
def init : List (BitVec 32) :=
  [0x00005db7,0x900d8d93,0x00d00f93,0x00adb023,0x00bdb423,0x020db823,
   0x020dbc23,0x07cdb023,0x07ddb423,0x07edb823,0x07fdbc23,0x5740006f]
def setup := args ++ init
shrincs_block argsBlock := symRun {} args 0x6174#64 12
shrincs_block initBlock := symRun { noAlias := true } init 0x61a4#64 12
structure Packet (s : MachineState) (gd : PairedVerify.Item) (win : Selected) : Prop where
  fix : OfferFix (parentF gd (carry0 gd win)) s
  count : ub s 112 = w (mTop 4)
  skip : ub s 120 = w SKIP_K
theorem Packet.keep (pack : Packet s gd w0) (mem : ∀ k, k ≤ 120 → ub t k = ub s k)
    (ro : Survive.RodataAt t) (tab : DataAt WDp.Dual.tables WDp.Dual.metaBase t)
    (clip : Mid.Clip.Loaded t) : Packet t gd w0 :=
  ⟨⟨(mem 0 (by decide)).trans pack.fix.hd,(mem 8 (by decide)).trans pack.fix.tree,
    (mem 48 (by decide)).trans pack.fix.z6,(mem 56 (by decide)).trans pack.fix.z7,
    (mem 96 (by decide)).trans pack.fix.cr,(mem 104 (by decide)).trans pack.fix.m,
    pack.fix.addr,ro,tab,clip⟩,(mem 112 (by decide)).trans pack.count,(mem 120 le_rfl).trans pack.skip⟩
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
