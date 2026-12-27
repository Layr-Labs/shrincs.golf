-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.PairedProg
import ShrincsGolfCandidate.Match.Paired2753
import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.Match.Machine.SignTopInit

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S54 (seedOf)
open Ntt.Pass (w)
open Starts (Parts)
open StrideRun

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def count : List (BitVec 32) := [0xfffa0a13#32,0x000a1863#32]
def addAndCall : List (BitVec 32) :=
  [0x01240433#32,0x01243333#32,0x013484b3#32,0xf9dff3ef#32]
shrincs_block addBlock := symRun {} addAndCall 0x4358#64 4

open ShrincsGolfCandidate.S54 in
theorem advance_call {im : Image} {pc : Word} (shared : CodeAt im 0x4300 Begin.reduce45)
    (fixed : pc = 0x432c) (code : CodeAt im (pc+44) addAndCall)
    (s : MachineState) (hp : s.pc = pc+44) (seed : Seed) (i : Nat) (hs : Holds s seed i) :
    ∃ t, Steps im s 17 17 t ∧ t.pc = pc + 44 + 16 ∧ Holds t seed (i+1) ∧
      RegsPreserved [.x6,.x7,.x8,.x9] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  subst pc
  let u := addBlock.res.toState s
  let t := Begin.reduceBlock.res.toState u
  have su := symRun_sound addBlock code s hp trivial
  have ut := symRun_sound Begin.reduceBlock shared u rfl trivial
  have ret : t.pc = 0x4368#64 := by
    change 0x4368#64 &&& 18446744073709551614#64 = 0x4368#64
    decide
  refine ⟨_, su.trans ut, ret, ⟨?_, hs.2⟩, ?_, fun _ => rfl⟩
  · have he : lineG seed (i+1) = lineG seed i + seed.2.val := by
      simp [lineG, add_mul, add_assoc]
    have h := advance_eq (s.getReg .x8) (s.getReg .x9) (s.getReg .x18) (s.getReg .x19)
      (hs.1.trans_lt (ZMod.val_lt _)) (hs.2.trans_lt (ZMod.val_lt _))
    rw [hs.1, hs.2, ← ZMod.val_add, ← he] at h
    exact h
  · intro q hq
    exact (SymState.regsPreserved (st := Begin.reduceBlock.res.st)
      (clob := [.x6,.x7,.x8,.x9]) rfl u _ q hq).trans
      (SymState.regsPreserved (st := addBlock.res.st) (clob := [.x6,.x7,.x8,.x9]) rfl s _ q hq)

def code := addAndCall ++ (count ++ (Release.fail ++ trialCode))
shrincs_block counter := symRun {} count 0x1000#64 2

def Done (im : Image) (t : MachineState) (o : Option Sig) : Prop :=
  fetch im t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
  t.getReg .x10 = (if o.isSome then 0#64 else 1#64) ∧
  ∀ sig, o = some sig → readBuffer t 80 S_BYTES = sig

variable {im : Image} {p : Parts} {pc : Word} {s t : MachineState}
    {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
    {fuel i j : Nat} {cache : PrefixCache}

theorem count_run (hc : CodeAt im pc count) (hp : s.pc = pc)
    (n : Nat) (hn : n < M_FTS) (x20 : s.getReg .x20 = w (n+1)) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if n = 0 then pc+8 else pc+20) ∧
      t.getReg .x20 = w n ∧ RegsPreserved [.x20] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have dec : s.getReg .x20 + 18446744073709551615#64 = w n := by
    rw [x20,w,w,← bv_ofNat_add]
    rw [BitVec.add_assoc,show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 from rfl,BitVec.add_zero]
  have zero : w n = 0#64 ↔ n = 0 := by
    rw [← BitVec.toNat_inj,w,bv_ofNat_toNat_of_lt (by unfold M_FTS at hn; omega)]
    rfl
  refine ⟨_,symRun_reloc counter rfl hc s hp trivial,?_,dec,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  simp only [SymState.toState_pc,counter.res,E.eval,BinOp.eval,CmpOp.eval,dec,bne_iff_ne,ne_eq,zero,ite_not]
  split
  · exact bv_reloc_pc0 pc 8
  · exact bv_reloc_pc0 pc 20

def target (top : Scheme.Top) (lf : Nat) := (authTopStrip (topSib top lf)).2

structure Live (p : Parts) (s : MachineState) (sk : SecretKey) (msg : Message)
    (top : Scheme.Top) (x : BitVec 256) (fuel i j : Nat) (cache : PrefixCache) : Prop where
  inp : p.Inputs s sk msg
  heap : PairAt s 0x20000 (htShape 3) top.pair
  saves : Fold91.Trace.TopLoop.CacheAt s top.cache
  bans : Retry.PrefixAt s j cache
  carries : ∀ lf < 412, s.getMem (w (0x19000+8*lf)) = w (target top lf)
  suffixAt : Suffix s msg
  salt : Holds s (seedOf x) i
  stack : s.getReg .x2 = 0xfa0000
  remaining : s.getReg .x20 = w fuel
  rejected : s.getReg .x21 = w j
  base : s.getReg .x22 = 0x1000
  upper : s.getReg .x23 = 0x10000
  lower : s.getReg .x24 = 0x10040
  short : s.getReg .x25 = 0x18100
  table : s.getReg .x26 = 0x19000

theorem same_bans (mem : ∀ a, t.getMem a = s.getMem a) (h : Retry.PrefixAt s j cache) :
    Retry.PrefixAt t j cache := by
  have eq (a : Nat) : Retry.cell t a = Retry.cell s a := mem _
  have bad (a : Nat) (xs : List Nat) : Retry.BadList s a xs → Retry.BadList t a xs := by
    induction xs with
    | nil => exact id
    | cons x xs ih =>
      rintro ⟨lt,get,rest⟩
      exact ⟨lt,(eq _).trans get,ih rest⟩
  refine ⟨h.count,?_,?_,⟨h.b1.1,(eq _).trans h.b1.2.1,bad _ _ h.b1.2.2⟩,
    ⟨h.b0.1,(eq _).trans h.b0.2.1,bad _ _ h.b0.2.2⟩,?_⟩
  · intro l hl
    rw [Retry.bit,eq]; exact h.b3 l hl
  · intro l hl
    rw [Retry.bit,eq]; exact h.b2 l hl
  · intro l hl
    obtain ⟨len,num,wins⟩ := h.win l hl
    refine ⟨len,(eq _).trans num,?_⟩
    suffices ∀ xs, Retry.WinList s l xs → Retry.WinList t l xs from this _ wins
    intro xs
    induction xs with
    | nil => exact id
    | cons pair xs ih =>
      obtain ⟨key,win⟩ := pair
      rintro ⟨a,b⟩
      refine ⟨⟨a.bound,(eq _).trans a.key,?_,a.size,fun c hc =>
        ⟨(a.digit c hc).1,(eq _).trans (a.digit c hc).2⟩⟩,ih b⟩
      exact Release.pair (a := Retry.heap l xs.length) (b := Retry.heap l xs.length)
        (s := s) (by omega) (fun _ _ => mem _) a.pair

def Head (p : Parts) (pc : Word) (sk : SecretKey) (msg : Message) (top : Scheme.Top)
    (x : BitVec 256) (fuel i j : Nat) (cache : PrefixCache) (s : MachineState) : Prop :=
  if fuel = 0 then Done p.image s none
  else s.pc = pc+80 ∧ Live p s sk msg top x fuel i j cache

def back (fuel : Nat) := if fuel = 0 then 21 else 19

theorem next_run (shared : CodeAt p.image 0x4300 Begin.reduce45) (fixed : pc = 0x432c)
    (hc : CodeAt p.image (pc+44) code) (hp : s.pc = pc+44) (hf : fuel < M_FTS)
    (a : Live p s sk msg top x (fuel+1) i j cache) :
    ∃ k t, k ≤ back fuel ∧ Steps p.image s k k t ∧ Head p pc sk msg top x fuel (i+1) j cache t := by
  obtain ⟨adv,q⟩ := Fold91.split_code hc
  obtain ⟨counter,q⟩ := Fold91.split_code q
  obtain ⟨fail,_⟩ := Fold91.split_code q
  obtain ⟨u,su,pos,salt,reg,mem⟩ := advance_call shared fixed adv _ hp _ i a.salt
  obtain ⟨v,uv,last,rem,rv,mv⟩ := count_run counter pos fuel hf ((reg _ (by decide)).trans a.remaining)
  unfold Head
  split
  next e =>
    rw [if_pos e] at last
    obtain ⟨t,vt,exit,service,status⟩ := Release.failure fail last
    exact ⟨21,_,by rw [back,if_pos e],(su.trans uv).trans vt,exit,service,status,fun _ h => nomatch h⟩
  next e =>
    rw [if_neg e] at last
    have same (q) := (mv q).trans (mem q)
    have keep : RegsPreserved [.x6,.x7,.x8,.x9,.x20] s v := reg.trans rv (by decide) (by decide)
    refine ⟨19,_,by rw [back,if_neg e],su.trans uv,last.trans (by change pc+44+16+20 = pc+80; rw [BitVec.add_assoc,BitVec.add_assoc]; rfl),
      ⟨⟨fun i hi => (same _).trans (a.inp.1 i hi),fun i hi => (same _).trans (a.inp.2.1 i hi),
        fun i hi => (same _).trans (a.inp.2.2.1 i hi),fun i hi => (same _).trans (a.inp.2.2.2 i hi)⟩,
      Release.pair (s := s) (a := 0x20000) (b := 0x20000) (by decide) (fun _ _ => same _) a.heap,
      a.saves.keep (fun q _ _ => same q),same_bans same a.bans,fun lf hl => (same _).trans (a.carries lf hl),
      ⟨fun i hi => (same _).trans (a.suffixAt.1 i hi),(same _).trans a.suffixAt.2⟩,?_,
      (keep _ (by decide)).trans a.stack,rem,(keep _ (by decide)).trans a.rejected,
      (keep _ (by decide)).trans a.base,(keep _ (by decide)).trans a.upper,
      (keep _ (by decide)).trans a.lower,(keep _ (by decide)).trans a.short,
      (keep _ (by decide)).trans a.table⟩⟩
    unfold Holds
    rw [rv .x8 (by decide),rv .x9 (by decide),rv .x18 (by decide),rv .x19 (by decide)]
    exact salt

structure ReadAt (p : Parts) (pc : Word) (sk : SecretKey) (msg : Message) (top : Scheme.Top)
    (x : BitVec 256) (fuel i j : Nat) (cache : PrefixCache)
    (s t : MachineState) (ans : BitVec 256) : Prop where
  live : Live p s sk msg top x (fuel+1) i j cache
  total : i+(fuel+1) = M_FTS
  cap : j ≤ REJ_CAP
  pos : t.pc = pc+116
  ansAt : Answer t ans
  salt : Holds t (seedOf x) i
  suffixAt : Suffix t msg
  regs : RegsPreserved [.x5,.x6,.x10,.x11,.x12] s t
  mem : MemEqOutside trialWrites s t

def Miss (p : Parts) (pc : Word) : Prop :=
  ∀ {sk msg top x fuel i j cache s t ans},
    ReadAt p pc sk msg top x fuel i j cache s t ans →
    (match PairedVerify.target (target top) ans with
      | none => True
      | some gd => cache.banned gd.pos = true) →
    ∃ k cyc u, k ≤ 95 ∧ cyc ≤ 95 ∧ Steps p.image t k cyc u ∧ u.pc = pc+44 ∧
      Live p u sk msg top x (fuel+1) i j cache

def CacheRange (cache : Sparse.Cache) : Prop :=
  ∀ lf c k, InChain (Sparse.read (cache.getD lf []) c k)

namespace Range
open ShrincsGolfCandidate.S54F
open ShrincsGolfCandidate.S2795.Scheme (seqM)
theorem walk (r : Row) (a : Address) (v : Table) (c n st : Nat) (x : Node) (hx : InChain x) :
    PathInv (fun f => ∀ j, InChain (f j)) (r.walkM a v c n st x) := by
  induction n generalizing st x with
  | zero => rw [Row.walkM]; exact fun _ => hx
  | succ n ih =>
    rw [Row.walkM]
    refine PathInv.bind (Out.all _) fun ans _ => ?_
    have next : InChain (chainNodeOf ans) := by
      have lo := (ans.extractLsb' 0 121).isLt
      have hi := Nat.mod_lt (ans.extractLsb' 128 64).toNat (show HI_A > 0 by decide)
      unfold InChain chainNodeOf CHAIN_RADIX
      rw [BitVec.toNat_ofNat]
      apply (Nat.mod_le _ _).trans_lt
      omega
    refine PathInv.bind (ih _ _ next) fun tail ok j => ?_
    dsimp only
    split
    · exact hx
    · exact ok j
theorem table (r : Row) (a : Address) (l lf : Nat) (co : List Nat) (n : Nat) :
    PathInv (fun v => ∀ c k, InChain (v c k)) (r.runM a r.top (startOf l co lf) n) := by
  induction n with
  | zero => rw [Row.runM]; exact fun _ _ => (show InChain 0 from by decide)
  | succ n ih =>
    have start : InChain (startOf l co lf n) := by
      have bound : polyAt (htPoint l lf n) co < P_F := by
        cases co
        · rw [polyAt]; decide
        · exact Nat.mod_lt _ (by decide)
      unfold InChain startOf
      rw [BitVec.toNat_ofNat]
      exact ((Nat.mod_le _ _).trans_lt bound).trans (by decide)
    rw [Row.runM]
    refine PathInv.bind ih fun v hv => PathInv.bind (walk _ _ _ _ _ _ _ start) fun t ht c k => ?_
    by_cases e : c = n
    · subst c; rw [Function.update_self]; exact ht k
    · rw [Function.update_of_ne e]; exact hv c k
theorem getD {α : Type} {P : α → Prop} {d : α} (hd : P d)
    {xs : List α} (h : ∀ a ∈ xs, P a) (n : Nat) : P (xs.getD n d) := by
  by_cases hn : n < xs.length
  · rw [List.getD_eq_getElem _ _ hn]; exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]; exact hd
def Valid (slots : Active) : Prop := ∀ c k, InChain (Sparse.read slots c k)
theorem active (l tree lf : Nat) (co : List Nat) (save : Bool) :
    PathInv (fun y => Valid y.2) (PairedVerify.NewRow.htLeafM l tree lf co save) := by
  unfold PairedVerify.NewRow.htLeafM
  dsimp only
  refine PathInv.bind (table _ _ _ _ _ _) fun v hv c k => ?_
  unfold Sparse.read
  refine getD (P := InChain) (by decide) ?_ k
  refine getD (P := fun xs : List Node => ∀ a ∈ xs, InChain a) (by simp) ?_ c
  cases save
  · simp
  · simp only [if_true,PairedVerify.NewRow.saved,List.forall_mem_map]
    exact fun i _ j _ => hv i j
theorem each {α : Type} (f : Nat → OracleComp HashSpec α) (P : α → Prop)
    (ok : ∀ i, PathInv P (f i)) (n i : Nat) :
    PathInv (fun ys => ∀ y ∈ ys, P y) (seqM f n i) := by
  induction n generalizing i with
  | zero => rw [seqM]; exact fun _ h => nomatch h
  | succ n ih =>
    rw [seqM]
    refine PathInv.bind (ok i) fun y hy => PathInv.bind (ih (i+1)) fun ys rest z hz => ?_
    rcases List.mem_cons.mp hz with rfl | m
    · exact hy
    · exact rest z m
abbrev Leaf := List Node × Sparse.Slots
structure Safe {α : Type} (P : α → Prop) (oa : OracleComp HashSpec α) : Prop where
  inv : PathInv P oa
theorem activeSafe (l tree lf : Nat) (co : List Nat) (save : Bool) :
    Safe (fun y => Valid y.2) (PairedVerify.NewRow.htLeafM l tree lf co save) :=
  ⟨active l tree lf co save⟩
theorem leaves (coeff : OracleComp HashSpec (List Nat)) (n : Nat)
    (f : List Nat → Nat → OracleComp HashSpec Leaf)
    (ok : ∀ co i, Safe (fun y => Valid y.2) (f co i)) :
    Safe (fun ys => ∀ y ∈ ys, Valid y.2) (coeff >>= fun co => seqM (f co) n 0) := by
  constructor
  refine PathInv.bind (Out.all coeff) fun co _ => ?_
  exact each (f co) (fun y => Valid y.2) (fun i => (ok co i).inv) n 0
theorem collect (lv : OracleComp HashSpec (List Leaf))
    (search : List Leaf → OracleComp HashSpec (Option (VT × VT)))
    (gen : Safe (fun ys => ∀ y ∈ ys, Valid y.2) lv)
    {z : TreeOut × Sparse.Cache}
    (out : Out (lv >>= fun ys => search ys >>= fun q => pure (⟨q⟩,ys.map Prod.snd)) z) :
    CacheRange z.2 := by
  apply out (fun q => CacheRange q.2)
  refine PathInv.bind gen.inv fun ys hs => PathInv.bind (Out.all (search ys)) fun _ _ lf => ?_
  refine getD (P := Valid) (xs := ys.map Prod.snd) (d := []) ?_ ?_ lf
  · intro c k
    simpa [Sparse.read] using (show InChain 0 from by decide)
  · exact List.forall_mem_map.mpr hs
theorem cache_range {seed : BitVec 128} {z : TreeOut × Sparse.Cache}
    (out : Out (Sparse.treeM searchP seed) z) : CacheRange z.2 :=
  collect (Sparse.leavesM seed) (fun ys =>
      searchP (htCtx 3 0 (ys.map Prod.fst)) (htShape 3) (htHeight 3))
    (leaves (coefsM seed 3 0) (htN 3) (fun co lf => Sparse.leafM lf co)
      (fun co lf => activeSafe 3 0 lf co true)) out
theorem flatten {ys : List Leaf} (h : ∀ y ∈ ys, Valid y.2) : Valid (ys.flatMap Prod.snd) := by
  intro c k
  unfold Sparse.read
  refine getD (P := InChain) (by decide) ?_ k
  refine getD (P := fun xs : List Node => ∀ a ∈ xs, InChain a) (by simp) ?_ c
  intro xs m x hx
  obtain ⟨y,hy,mem⟩ := List.mem_flatMap.mp m
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
  have good := h y hy i j
  rwa [Sparse.read,List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at good
theorem lowerLeaves (seed : BitVec 128) (l tree lf : Nat) :
    PathInv (fun y => Valid y.2) (PairedVerify.NewRow.htLeavesM seed l tree (some lf)) := by
  unfold PairedVerify.NewRow.htLeavesM
  refine PathInv.bind (Out.all _) fun co _ => ?_
  refine PathInv.bind (each _ (fun y : Leaf => Valid y.2)
    (fun i => active l tree i co (some lf == some i)) _ _) fun ys ok => ?_
  exact flatten ok
theorem lowerTree (U : WordFn) (seed : BitVec 128) (l tree lf tr parent cr : Nat) :
    PathInv (fun y => Valid y.active) (pairedTreeU U seed l tree lf tr parent cr) := by
  unfold pairedTreeU
  refine PathInv.bind (lowerLeaves seed l tree lf) fun lv ok => ?_
  exact PathInv.bind (Out.all _) fun _ _ => ok
theorem selected (U : WordFn) (seed : BitVec 128) (p : HTPos) (l : Nat) (up : Node)
    (cache : PrefixCache) :
    PathInv (fun y => ∀ w a c, y = some (w,a,c) → Valid a) (pairedTreeS U seed p l up cache) := by
  unfold pairedTreeS
  dsimp only
  split
  · refine PathInv.bind (Out.all _) fun co _ =>
      PathInv.bind (active _ _ _ co true) fun lv ok w a c eq => ?_
    cases eq
    exact ok
  · refine PathInv.bind (lowerTree _ _ _ _ _ _ _ _) fun t ok => ?_
    split
    · exact fun _ _ _ e => nomatch e
    · intro w a c eq
      cases eq
      exact ok
def Opened (l : Nat) (o : LayerOut) : Prop :=
  o.chains.length = htL l ∧ ∀ x ∈ o.chains, InChain x
theorem opened (p : HTPos) (l : Nat) (w : Selected) (a : Active) (ds : List Nat)
    (h : Valid a) : Opened l (PairedVerify.NewRow.openLayer p l w a ds) := by
  simp only [Opened,PairedVerify.NewRow.openLayer,List.length_map,List.length_range,List.forall_mem_map,true_and]
  exact fun i _ => h i _
theorem lower {U : WordFn} {seed : BitVec 128} {p : HTPos} {l : Nat} {up : Node}
    {cache c : PrefixCache} {w : Selected} {a : Active}
    (out : Out (pairedTreeS U seed p l up cache) (some (w,a,c))) (ds : List Nat) :
    Opened l (PairedVerify.NewRow.openLayer p l w a ds) :=
  opened _ _ _ _ _ (out _ (selected U seed p l up cache) w a c rfl)
theorem top_open {seed : BitVec 128} {t : Scheme.Top} {p : HTPos} {ds : List Nat} {o : LayerOut}
    (range : CacheRange t.cache) (out : Out (signTopM seed t p ds) o) : Opened 3 o := by
  apply out (Opened 3)
  rw [signTopM,Sparse.openM,pure_bind]
  change Opened 3 _
  simp only [Opened,List.length_map,List.length_range,List.forall_mem_map,true_and]
  exact fun i _ => range _ i _
end Range

def Attempt (p : Parts) (pc : Word) : Prop :=
  ∀ {sk msg top x fuel i j cache s t ans} {gd : PairedVerify.Item},
    CacheRange top.cache → ReadAt p pc sk msg top x fuel i j cache s t ans →
    PairedVerify.target (target top) ans = some gd → cache.banned gd.pos = false →
    SimRun p.image t (pairedAttempt searchP (againU fullUP) (skSeedOf sk) top
      (saltAt (saltSeed x) i) gd cache) (95+SG_TRY) fun u y c =>
        c.cycles ≤ 95+SG_TRY ∧ match y with
          | .inr sig => Done p.image u (some sig)
          | .inl cache' =>
            if j+1 > REJ_CAP then Done p.image u none
            else u.pc = pc+44 ∧ Live p u sk msg top x (fuel+1) i (j+1) cache'

def budget (fuel j : Nat) :=
  fuel * (SFit.trial + 2) + (REJ_CAP+1-j) * SG_TRY + (if fuel = 0 then 0 else 2)

theorem charges (fuel j : Nat) (hj : j ≤ REJ_CAP) :
    138 + 95 + back fuel + budget fuel j = budget (fuel+1) j ∧
    SG_TRY + budget fuel (j+1) = budget fuel j := by
  unfold budget
  rw [show REJ_CAP+1-j = (REJ_CAP+1-(j+1))+1 by omega,Nat.succ_mul,Nat.succ_mul]
  unfold SFit.trial back
  rw [if_neg (show fuel+1 ≠ 0 by omega)]
  split <;> omega

def Post (im : Image) (k : Nat) (t : MachineState) (o : Option Sig) (c : ExecCost) :=
  Done im t o ∧ c.cycles ≤ k

abbrev loop (sk : SecretKey) (msg : Message) (top : Scheme.Top) (x : BitVec 256) :=
  pairedLoop searchP (againU fullUP) (skSeedOf sk) msg top (saltSeed x)

section
variable (shared : CodeAt p.image 0x4300 Begin.reduce45) (fixed : pc = 0x432c)
    (hc : CodeAt p.image (pc+44) code)
include shared fixed hc

theorem resume (hf : fuel < M_FTS) (pos : s.pc = pc+44)
    (live : Live p s sk msg top x (fuel+1) i j cache)
    (ih : ∀ t, Head p pc sk msg top x fuel (i+1) j cache t →
      SimRun p.image t (loop sk msg top x fuel (i+1) j cache)
        (budget fuel j) (Post p.image (budget fuel j))) :
    SimRun p.image s (loop sk msg top x fuel (i+1) j cache)
      (back fuel+budget fuel j) (Post p.image (back fuel+budget fuel j)) := by
  obtain ⟨k,t,hk,step,head⟩ := next_run shared fixed hc pos hf live
  refine (SimRun.steps_then step (ih t head)).conseq (Nat.add_le_add_right hk _) ?_
  rintro u o c ⟨c',⟨done,cap⟩,_,rfl⟩ _
  exact ⟨done,Nat.add_le_add hk cap⟩

variable (miss : Miss p pc) (attempt : Attempt p pc)
include miss attempt

theorem loop_run (range : CacheRange top.cache) (hf : i+fuel = M_FTS) (hj : j ≤ REJ_CAP)
    (head : Head p pc sk msg top x fuel i j cache s) :
    SimRun p.image s (loop sk msg top x fuel i j cache)
      (budget fuel j) (Post p.image (budget fuel j)) := by
  induction fuel generalizing i j s cache with
  | zero =>
    exact (SimRun.of_steps_val (none : Option Sig) (Steps.refl s)).conseq
      (Nat.zero_le _) (by rintro _ _ _ ⟨rfl,rfl,rfl⟩ _; exact ⟨head,Nat.zero_le _⟩)
  | succ fuel ih =>
    obtain ⟨pos,live⟩ : s.pc = pc+80 ∧ Live p s sk msg top x (fuel+1) i j cache := head
    have facts := charges fuel j hj
    have ft : fuel < M_FTS := by omega
    obtain ⟨_,q⟩ := Fold91.split_code hc
    obtain ⟨_,q⟩ := Fold91.split_code q
    obtain ⟨_,dig⟩ := Fold91.split_code q
    change CodeAt p.image (pc+44+16+8+12) trialCode at dig
    rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc] at dig
    have run := trial_run dig s pos live.base x i live.salt msg live.suffixAt
    unfold loop
    rw [pairedLoop]
    refine SimRun.conseq (m₁ := 9+(95+(back fuel+budget fuel j))) ?_ (by omega) (fun _ _ _ h _ => h)
    refine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.SimRun.bind_flat run ?_
    rintro t ans c ⟨rfl,last,answer,salt,suf,reg,fr⟩ _
    have read : ReadAt p pc sk msg top x fuel i j cache s t ans :=
      ⟨live,hf,hj,last.trans (BitVec.add_assoc pc 80 36),answer,salt,suf,reg,fr⟩
    have skip (bad : match PairedVerify.target (target top) ans with
        | none => True | some gd => cache.banned gd.pos = true) :
        SimRun p.image t (loop sk msg top x fuel (i+1) j cache) (95+(back fuel+budget fuel j))
          (fun v o k => Post p.image (budget (fuel+1) j) v o ((ExecCost.mk 9 138 1 1).add k)) := by
      obtain ⟨n,k,u,ns,ks,step,up,next⟩ := miss read bad
      have tail := resume shared fixed hc ft up next (fun _ => ih (by omega) hj)
      refine (SimRun.steps_then step tail).conseq (by omega) ?_
      rintro _ _ _ ⟨c',⟨done,cap⟩,_,rfl⟩ _
      refine ⟨done,?_⟩
      simp only [ExecCost.add]; omega
    cases hd : PairedVerify.target (fun lf => (authTopStrip (topSib top lf)).2) ans with
    | none => exact skip (by unfold target; rw [hd]; trivial)
    | some gd =>
      dsimp only
      by_cases ban : cache.banned gd.pos = true
      · rw [if_pos ban]
        exact skip (by unfold target; rw [hd]; exact ban)
      rw [if_neg ban]
      have act := attempt range read hd (by simpa using ban)
      refine SimRun.conseq (m₁ := 95+SG_TRY+(back fuel+budget fuel (j+1))) ?_ (by omega)
        (fun _ _ _ h _ => h)
      refine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.SimRun.bind_flat act ?_
      rintro u y c ⟨cap,post⟩ _
      cases y with
      | inr sig =>
        refine (SimRun.of_steps_val (some sig) (Steps.refl u)).conseq (Nat.zero_le _) ?_
        rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
        exact ⟨post,by simp only [ExecCost.add]; omega⟩
      | inl c' =>
        dsimp only at post ⊢
        split
        next exceeded =>
          rw [if_pos exceeded] at post
          refine (SimRun.of_steps_val (none : Option Sig) (Steps.refl u)).conseq (Nat.zero_le _) ?_
          rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
          exact ⟨post,by simp only [ExecCost.add]; omega⟩
        next more =>
          rw [if_neg more] at post
          have tail := resume shared fixed hc ft post.1 post.2 (fun _ => ih (by omega) (by omega))
          refine tail.conseq le_rfl ?_
          rintro _ _ _ ⟨done,limit⟩ _
          exact ⟨done,by simp only [ExecCost.add]; omega⟩

end
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop
