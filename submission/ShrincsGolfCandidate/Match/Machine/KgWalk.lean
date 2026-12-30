import ShrincsGolfCandidate.Match.Machine.KgScan
local macro "om" : tactic => `(tactic| omega)
local macro "dc" : tactic => `(tactic| decide)
local notation "W64" => BitVec.ofNat 64
local notation "BVE" => BitVec.eq_of_toNat_eq
local notation "BVZ" => BitVec.add_zero
local notation "BVO" => BitVec.toNat_ofNat
local notation "BVA" => BitVec.toNat_add
local notation "NML" => Nat.mod_eq_of_lt
local notation "MGR" => RiscvZkvm.Rv64.MachineState.getReg_setPC
local notation "MGM" => RiscvZkvm.Rv64.MachineState.getMem_setPC
local notation "SGR" => ShrincsGolfCandidate.M167_2832.Machine.Rv.SymState.toState_getReg
local notation "SPC" => ShrincsGolfCandidate.M167_2832.Machine.Rv.SymState.toState_pc
local notation "SGM" => ShrincsGolfCandidate.M167_2832.Machine.Rv.SymState.toState_getMem
local notation "BVN" => ShrincsGolfCandidate.S2795.Machine.Base.bv_ofNat_toNat_of_lt
set_option debug.skipKernelTC true
section
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
def AmtS (s:MachineState) {α:Type} (i:OracleComp HashSpec α) (K:Nat)
    (Q:MachineState -> α -> Nat -> Nat -> Prop):Prop :=
 SafeSimRun s54KgImage s i K fun t a c => ∃ k ≤ K,c.steps ≤ k /\ Q t a k c.blocks
variable {α β:Type} {s t:MachineState}
theorem AmtS.mono {i:OracleComp HashSpec α} {K K':Nat} {Q Q':MachineState -> α -> Nat -> Nat -> Prop}
    (h:AmtS s i K Q) (hK:K ≤ K') (hQ:∀ t a k n,k ≤ K -> Q t a k n -> Q' t a k n):AmtS s i K' Q' :=
 SafeSimRun.conseq h hK fun t a _ ⟨k,h0,h1,h3⟩ _ => ⟨k,h0.trans hK,h1,hQ t a k _ h0 h3⟩
theorem AmtS.pure {a:α} {K:Nat} {Q:MachineState -> α -> Nat -> Nat -> Prop} (h:Q s a 0 0) :
    AmtS s (pure a) K Q :=
 (SafeSimRun.of_steps_val a (SafeSteps.refl s)).conseq (Nat.zero_le K) fun t b c ⟨ht,hb,hc⟩ _ => by
  subst ht hb hc;exact ⟨0,Nat.zero_le _,le_rfl,h⟩
theorem AmtS.steps {n cyc k1:Nat} {i:OracleComp HashSpec α} {K:Nat}
    {Q:MachineState -> α -> Nat -> Nat -> Prop} (hs:SafeSteps s54KgImage s n cyc t) (h1:n ≤ k1)
    (h:AmtS t i K fun u a k m => Q u a (k1+k) m):AmtS s i (k1+K) Q :=
 (SafeSimRun.steps_then hs h).conseq (by om) fun u a c ⟨c',⟨k,h3,h4,hq⟩,_,hc⟩ _ => by
  subst hc;exact ⟨k1+k,by om,by simp only [ExecCost.add];om,by simpa [ExecCost.add] using hq⟩
theorem AmtS.bind {i:OracleComp HashSpec α} {j:α -> OracleComp HashSpec β} {K M:Nat}
    {P:MachineState -> α -> Nat -> Nat -> Prop} {Q:MachineState -> β -> Nat -> Nat -> Prop}
    (h:AmtS s i K P) (hK:K ≤ M)
    (h':∀ t a k m,k ≤ K -> P t a k m -> AmtS t (j a) (M - k) fun u b k' m' => Q u b (k+k') (m+m')) :
    AmtS s (i >>= j) M Q:=by
 refine (SafeSimRun0.bind_var (m₂:=fun _ _ c₁ => M - c₁.steps)
  (P₂:=fun _ a c₁ u b c₂ => (∃ k ≤ K,c₁.steps ≤ k /\
   ∃ k' ≤ M - k,c₂.steps ≤ k' /\ Q u b (k+k') (c₁.blocks+c₂.blocks)) /\ Out (j a) b)
  h hK (fun _ _ c₁ _ hst => by om) ?_).conseq le_rfl ?_
 · rintro t a c₁ ⟨⟨k,k0,k1,hp⟩,_⟩ _
   exact (h' t a k c₁.blocks k0 hp).conseq (by om) fun u b c₂ ⟨k',l0,l1,hq⟩ _ =>
    ⟨k,k0,k1,k',l0,l1,hq⟩
 · rintro u b c ⟨_,_,c₁,c₂,⟨_,ho₁⟩,_,⟨⟨k,k0,k1,k',l0,l1,hq⟩,ho₂⟩,_,rfl⟩ _
   exact ⟨⟨k+k',by om,by simp only [ExecCost.add];om,hq⟩,ho₁.bind ho₂⟩
theorem AmtS.inv {i:OracleComp HashSpec α} {K:Nat} {Q:MachineState -> α -> Nat -> Nat -> Prop}
    {P:α -> Prop} (h:AmtS s i K Q) (hP:PathInv P i) :
    AmtS s i K fun t a k m => Q t a k m /\ P a :=
 (SafeSimRun.inv h hP).conseq le_rfl fun _ _ _ ⟨⟨k,h0,h1,h3⟩,p⟩ _ => ⟨k,h0,h1,h3,p⟩
theorem AmtS.of_run {i:OracleComp HashSpec α} {K k1 n:Nat} {P:MachineState -> α -> ExecCost -> Prop}
    {Q:MachineState -> α -> Nat -> Nat -> Prop}
    (h:SafeSimRun s54KgImage s i K P) (hk:K ≤ k1)
    (hQ:∀ t a c,P t a c -> c.steps ≤ K -> c.blocks=n /\ Q t a k1 n):AmtS s i k1 Q :=
 h.conseq hk fun t a c hp hs => by
  obtain ⟨h1,h2⟩:=hQ t a c hp hs
  exact ⟨k1,le_rfl,by om,h1 ▸ h2⟩
abbrev MB:Word:=S54_PC_ms_search
structure SEnv (nds:List (List Node)) (s:MachineState):Prop where
 sp:s.getReg .x2=W64 S54_SP_F
 gp:s.getReg .x3=0x1000#64
 s2:s.getReg .x18=24#64
 s3:s.getReg .x19=0x50000#64
 s4:s.getReg .x20=412#64
 s5:s.getReg .x21=5#64
 s6:s.getReg .x22=0x110000#64
 s7:s.getReg .x23=206#64
 tab:S54MsTabAt s 0xfffd30#64
 stg:TipStaged128 s nds
 z8:s.getMem 0x1008#64=0#64
 z48:s.getMem 0x1030#64=0#64
 z56:s.getMem 0x1038#64=0#64
abbrev envRegs:List Reg:=[.x2,.x3,.x18,.x19,.x20,.x21,.x22,.x23]
theorem SEnv.keep {nds:List (List Node)} (h:SEnv nds s)
    (hr:∀ r ∈ envRegs,t.getReg r=s.getReg r) (hm:∀ a,t.getMem a=s.getMem a):SEnv nds t :=
 ⟨(hr _ (by dc)).trans h.sp,(hr _ (by dc)).trans h.gp,(hr _ (by dc)).trans h.s2,
  (hr _ (by dc)).trans h.s3,(hr _ (by dc)).trans h.s4,(hr _ (by dc)).trans h.s5,
  (hr _ (by dc)).trans h.s6,(hr _ (by dc)).trans h.s7,
  fun i hi => (hm _).trans (h.tab i hi),
  TipStaged128.frame h.stg fun a _ _ _ => hm _,
  (hm _).trans h.z8,(hm _).trans h.z48,(hm _).trans h.z56⟩
theorem SEnv.keepC {nds:List (List Node)} {cl:List Reg} (h:SEnv nds s)
    (hr:RegsPreserved cl s t) (hcl:∀ r ∈ envRegs,r ∉ cl:=by decide)
    (hm:∀ a,t.getMem a=s.getMem a):SEnv nds t :=
 h.keep (fun r hr' => hr r (hcl r hr')) hm
theorem rowW54 {nds:List (List Node)} (h:SEnv nds s) {i k:Nat} (h1:1 ≤ i) (hi:i < 824)
    (hk:k < 8) :
    s.getMem (W64 ((s54T nds).row i+8*k))=s54W i.log2 k:=by
 have hl:i.log2 < 10:=(Nat.log2_lt (by om)).mpr (by om)
 have e:=h.tab (8*i.log2+k) (by om)
 rw [show (0xfffd30#64:Word)+W64 (8*(8*i.log2+k)) =
     W64 ((s54T nds).row i+8*k) by
  rw [show (0xfffd30#64:Word)=W64 0xfffd30 from rfl,bv_ofNat_add]
  unfold Tab.row;congr 1;simp only [s54T,KG_SP69];om] at e
 rw [e];unfold s54W;congr 1
theorem row_ok {nds:List (List Node)} {i k:Nat} (h1:1 ≤ i) (hi:i < 824) (hk:k < 8) :
    safeAccessValid (W64 ((s54T nds).row i+8*k)) 8=true:=by
 have hl:i.log2 < 10:=(Nat.log2_lt (by om)).mpr (by om)
 apply ok_hi
 · unfold Tab.row;simp only [s54T,KG_SP69];om
 · unfold Tab.row;simp only [s54T,KG_SP69,VM_HI];om
 · unfold Tab.row;simp only [s54T,KG_SP69,MEMORY_BYTES];om
shrincs_block m1a:=rawRun {} ((CODE_ms_search.drop 11).take 4) 0x1000#64 9
theorem ask_blk {nds:List (List Node)} (hpc:s.pc=ad MB 11) (hE:SEnv nds s) {i n:Nat}
    (h1:1 ≤ i) (hi:i < 824) (hA:AtN (s54T nds) s i)
    (hn:s.getMem (W64 (Tab.sa i))=W64 n) :
    ∃ t,SafeSteps s54KgImage s 4 4 t /\ t.pc=ad MB (if 412 ≤ i then 30 else 15) /\ SEnv nds t /\
     AtS (s54T nds) t i n /\ RegsPreserved [.x5,.x24,.x25] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 have e5:s.getReg .x22+s.getReg .x8 <<< ((5#64:Word).toNat % 64)=W64 (Tab.sa i):=by
  rw [hE.s6,hA.1]
  change _+W64 i <<< (5:Nat)=_
  rw [bv_shl_ofNat_eq i 5 (by dc) (by om),show (0x110000#64:Word)=W64 0x110000 from rfl,
   bv_ofNat_add];unfold Tab.sa;congr 1;om
 have a:=symRun_safe_reloc m1a rfl (CodeAt.sub codeAt_ms_search 11 4 (by dc)) s hpc (by
  simp only [Result.obligsSafe,m1a.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,e5,
   BVZ]
  exact ok_lo (by unfold Tab.sa;om) (by unfold Tab.sa VM_LO;om))
 have r:=SymState.regsPreserved (st:=m1a.res.st) (clob:=[.x5,.x24,.x25]) rfl s
  (m1a.res.pc.eval s+(MB+W64 (4*11) - 0x1000#64))
 have m:=SymState.memEq_of_nil (st:=m1a.res.st) rfl s
  (m1a.res.pc.eval s+(MB+W64 (4*11) - 0x1000#64))
 refine ⟨_,a,?_,hE.keepC r (hm:=m),⟨⟨(r _ (by dc)).trans hA.1,(r _ (by dc)).trans hA.2⟩,?_,?_⟩,r,m⟩
 · rw [SPC]
   dsimp only [m1a.res,E.eval,CmpOp.eval]
   refine pcT ?_ rfl rfl
   rw [hE.s4,hA.1,cV,tn (by unfold MEMORY_BYTES;om),tn (by unfold MEMORY_BYTES;om)];om
 · simp only [SGR,m1a.res,RegFile.get,E.eval,BinOp.eval,e5]
 · simp only [SGR,m1a.res,RegFile.get,E.eval,BinOp.eval,e5,hn]
abbrev KG_SR_STEPS:Nat:=1000000000
abbrev KG_SR_BL:Nat:=2000000
def S54MsSpec2:Prop :=
 ∀ (seed:BitVec 128) (lv:List (List Node) × Active) (s:MachineState),
  Out (htLeavesM seed 3 0 none) lv ->
  s.pc=S54_PC_ms_search -> s.getReg .x2=0xfffd30#64 -> s.getReg .x3=0x1000#64 ->
  S54MsTabAt s 0xfffd30#64 -> TipStaged128 s lv.1 -> s.getMem 0x1008#64=0#64 ->
  s.getMem 0x1030#64=0#64 -> s.getMem 0x1038#64=0#64 ->
  (∀ a:Word,0x50000 ≤ a.toNat -> a.toNat < 0x70000 -> s.getMem a=0#64) ->
  (∀ a:Word,0x7ce00 ≤ a.toNat -> a.toNat < 0xfffcb8 -> s.getMem a=0#64) ->
  SafeSimRun s54KgImage s (searchP (htCtx 3 0 lv.1) (htShape 3) (htHeight 3)) KG_SR_STEPS
   (fun t top c =>
    t.pc=S54_PC_kg_finish /\ t.getReg .x3=0x1000#64 /\
    t.getReg .x19=0x50000#64 /\ t.getReg .x21=5#64 /\
    t.getMem 0x1008#64=0#64 /\ t.getMem 0x1030#64=0#64 /\ t.getMem 0x1038#64=0#64 /\
    t.getMem 0x50040#64=nodeLo0 ((top.map nodesOf).getD (0,0)).1 /\
    t.getMem 0x50048#64=nodeLo1 ((top.map nodesOf).getD (0,0)).1 /\
    t.getMem 0x50060#64=nodeLo0 ((top.map nodesOf).getD (0,0)).2 /\
    t.getMem 0x50068#64=nodeLo1 ((top.map nodesOf).getD (0,0)).2 /\
    nodeHiBit ((top.map nodesOf).getD (0,0)).1=0 /\
    nodeHiBit ((top.map nodesOf).getD (0,0)).2=0 /\
    c.blocks ≤ KG_SR_BL)
theorem node_zero:nodeLo0 (0:Node)=0#64 /\ nodeLo1 (0:Node)=0#64 /\ nodeHiBit (0:Node)=0:=by
 refine ⟨?_,?_,?_⟩ <;> dc
def S54LazyTop (cL c0:Nat):Prop :=
 ∀ (nds:List (List Node)) (c:Ctx) (β n:Nat) (tl tr:Tr) (k:Nat) (s:MachineState),
  Fits (s54T nds) c (.join β n tl tr) 1 k 0 -> SEnv nds s -> s.pc=ad MB 17 ->
  s.getReg .x8=1#64 -> s.getReg .x9=W64 KG_SP69 -> s.getReg .x24=W64 (Tab.sa 1) ->
  S54LazyAt (s54T nds) s (.join β n tl tr) 1 0 (.join [] (PSt.init tl) (PSt.init tr) 0 []) ->
  AmtS s (fillP β (nextP c tl (k - 1) 0) (nextP c tr (k - 1) 1) (tl.cap+tr.cap) ⟨PSt.init tl,PSt.init tr,0,[]⟩)
   (cL*(tl.hardAt+tr.hardAt)+c0) fun u y κ m =>
    SEnv nds u /\ RegsPreserved allClob s u /\ MemEqOutside (S54Wr (s54T nds)) s u /\ S54Chg (s54T nds) (Sub 1) s u /\
    S54LazyAt (s54T nds) u (.join β n tl tr) 1 0 (.join [] y.2.l y.2.r y.2.s y.2.q) /\
    y.2.l.es.length=(y.2.s+1) / 2 /\ y.2.r.es.length=y.2.s / 2 /\ Even tl y.2.l /\ Even tr y.2.r /\
    m=tot y.2.l+tot y.2.r /\ κ ≤ cL*m+c0 /\
    match y.2.q with
    | [] => u.pc=ad MB 79
    | p :: _ => u.pc=ad MB 36 /\ u.getReg .x9=W64 KG_SP69 /\
        u.getReg .x10=W64 p.1 /\ u.getReg .x11=W64 p.2
def S54ChgL (T:Tab) (S:Nat -> Prop) (s t:MachineState):Prop :=
 ∀ a < MEMORY_BYTES,¬ Scr T a ->
  ¬ (0x70000 ≤ a /\ a < 0x7ce00 /\ a % 128 < 8) ->
  (∀ j,1 ≤ j -> j < 2*T.tip0 -> S j -> ¬ S54Own T j a) ->
  t.getMem (W64 a)=s.getMem (W64 a)
def S54LazyTop' (cL c0:Nat):Prop :=
 ∀ (nds:List (List Node)) (c:Ctx) (β n:Nat) (tl tr:Tr) (k:Nat) (s:MachineState),
  Signer.Plain c -> Fits (s54T nds) c (.join β n tl tr) 1 k 0 -> SEnv nds s -> s.pc=ad MB 17 ->
  s.getReg .x8=1#64 -> s.getReg .x9=W64 KG_SP69 -> s.getReg .x24=W64 (Tab.sa 1) ->
  S54LazyAt (s54T nds) s (.join β n tl tr) 1 0 (.join [] (PSt.init tl) (PSt.init tr) 0 []) ->
  AmtS s (fillP β (nextP c tl (k - 1) 0) (nextP c tr (k - 1) 1) (tl.cap+tr.cap) ⟨PSt.init tl,PSt.init tr,0,[]⟩)
   (cL*(tl.hardAt+tr.hardAt)+c0) fun u y κ m =>
    SEnv nds u /\ RegsPreserved allClob s u /\ MemEqOutside (S54Wr (s54T nds)) s u /\ S54ChgL (s54T nds) (Sub 1) s u /\
    S54LazyAt (s54T nds) u (.join β n tl tr) 1 0 (.join [] y.2.l y.2.r y.2.s y.2.q) /\
    y.2.l.es.length=(y.2.s+1) / 2 /\ y.2.r.es.length=y.2.s / 2 /\ Even tl y.2.l /\ Even tr y.2.r /\
    m=tot y.2.l+tot y.2.r /\ κ ≤ cL*m+c0 /\
    match y.2.q with
    | [] => u.pc=ad MB 79
    | p :: _ => u.pc=ad MB 36 /\ u.getReg .x9=W64 KG_SP69 /\
        u.getReg .x10=W64 p.1 /\ u.getReg .x11=W64 p.2
def S54BudgetOK (cL c0:Nat) (W:Tr -> Nat -> Nat):Prop :=
 ∀ β n tl tr,htShape 3=.join β n tl tr ->
  cL*(tl.hardAt+tr.hardAt)+c0+W tl 2+W tr 3 ≤ 900000000 /\ tl.hardAt+tr.hardAt ≤ 1000000
end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
end
section
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
shrincs_block wD0:=rawRun {} ((CODE_ms_search.drop 81).take 1) 0x1000#64 1
shrincs_block wD1:=rawRun {} ((CODE_ms_search.drop 82).take 3) 0x1000#64 3
shrincs_block wU:=rawRun {} ((CODE_ms_search.drop 249).take 3) 0x1000#64 3
shrincs_block wU2:=rawRun {} ((CODE_ms_search.drop 252).take 5) 0x1000#64 5
structure SMv (nds:List (List Node)) (n p j:Nat) (s t:MachineState):Prop where
 run:SafeSteps s54KgImage s n n t
 pc:t.pc=ad MB p
 at_:AtN (s54T nds) t j
 env:SEnv nds t
 regs:RegsPreserved [.x5,.x8,.x9] s t
 mem:∀ a,t.getMem a=s.getMem a
theorem log2_kid54 {i e:Nat} (hi:1 ≤ i) (he:e < 2):(2*i+e).log2=i.log2+1:=by
 rw [Nat.log2_def,if_pos (by om)];congr 2;om
theorem mv_tip {nds:List (List Node)} {s:MachineState} {i:Nat} (e:SEnv nds s) (hA:AtN (s54T nds) s i)
    (hi:412 ≤ i) (hi2:i < 824) (hpc:s.pc=ad MB 81):∃ t,SMv nds 1 85 i s t:=by
 have a:=symRun_safe_reloc wD0 rfl (CodeAt.sub codeAt_ms_search 81 1 (by dc)) s hpc (by
  simp only [Result.obligsSafe,wD0.res,Oblig.allSafe])
 have r:=SymState.regsPreserved (st:=wD0.res.st) (clob:=[]) rfl s
  (wD0.res.pc.eval s+(MB+W64 (4*81) - 0x1000#64))
 have m:=SymState.memEq_of_nil (st:=wD0.res.st) rfl s
  (wD0.res.pc.eval s+(MB+W64 (4*81) - 0x1000#64))
 refine ⟨_,⟨a,?_,⟨(r _ (by dc)).trans hA.1,(r _ (by dc)).trans hA.2⟩,e.keepC r (hm:=m),fun x _ => r x (by simp),m⟩⟩
 rw [SPC]
 dsimp only [wD0.res,E.eval,CmpOp.eval]
 have:=pcT (b:=MB) (p:=85) (q:=82) (P:=412 ≤ i) (c:=!(s.getReg .x8).ult (s.getReg .x20)) (x:=4112#64) (y:=4100#64) (off:=W64 (4*81))
  (by rw [e.s4,hA.1,cV,tn (by unfold MEMORY_BYTES;om),tn (by unfold MEMORY_BYTES;om)];constructor <;> intro <;> om) rfl rfl
 rw [if_pos (show 412 ≤ i from hi)] at this
 exact this
theorem mv_down {nds:List (List Node)} {s:MachineState} {i:Nat} (e:SEnv nds s) (hA:AtN (s54T nds) s i)
    (h1:1 ≤ i) (hi:i < 412) (hpc:s.pc=ad MB 81):∃ t,SMv nds 4 81 (2*i) s t:=by
 have a:=symRun_safe_reloc wD0 rfl (CodeAt.sub codeAt_ms_search 81 1 (by dc)) s hpc (by
  simp only [Result.obligsSafe,wD0.res,Oblig.allSafe])
 have r:=SymState.regsPreserved (st:=wD0.res.st) (clob:=[]) rfl s
  (wD0.res.pc.eval s+(MB+W64 (4*81) - 0x1000#64))
 have m:=SymState.memEq_of_nil (st:=wD0.res.st) rfl s
  (wD0.res.pc.eval s+(MB+W64 (4*81) - 0x1000#64))
 set t:=wD0.res.st.toState s (wD0.res.pc.eval s+(MB+W64 (4*81) - 0x1000#64))
 have tp:t.pc=ad MB 82:=by
  rw [SPC]
  dsimp only [wD0.res,E.eval,CmpOp.eval]
  have:=pcT (b:=MB) (p:=85) (q:=82) (P:=412 ≤ i) (c:=!(s.getReg .x8).ult (s.getReg .x20)) (x:=4112#64) (y:=4100#64) (off:=W64 (4*81))
   (by rw [e.s4,hA.1,cV,tn (by unfold MEMORY_BYTES;om),tn (by unfold MEMORY_BYTES;om)];constructor <;> intro <;> om) rfl rfl
  rw [if_neg (show ¬ 412 ≤ i by om)] at this
  exact this
 have a2:=symRun_safe_reloc wD1 rfl (CodeAt.sub codeAt_ms_search 82 3 (by dc)) t tp (by
  simp only [Result.obligsSafe,wD1.res,Oblig.allSafe])
 have r2:=SymState.regsPreserved (st:=wD1.res.st) (clob:=[.x8,.x9]) rfl t
  (wD1.res.pc.eval t+(MB+W64 (4*82) - 0x1000#64))
 have m2:=SymState.memEq_of_nil (st:=wD1.res.st) rfl t
  (wD1.res.pc.eval t+(MB+W64 (4*82) - 0x1000#64))
 have rt:∀ x,t.getReg x=s.getReg x:=fun x => r x (by simp)
 have mm:∀ a,(wD1.res.st.toState t (wD1.res.pc.eval t+(MB+W64 (4*82) - 0x1000#64))).getMem a=s.getMem a :=
  fun a => (m2 a).trans (m a)
 have rr:RegsPreserved [.x5,.x8,.x9] s (wD1.res.st.toState t (wD1.res.pc.eval t+(MB+W64 (4*82) - 0x1000#64))) :=
  fun x hx => (r2 x (by revert hx;simp)).trans (rt x)
 refine ⟨_,⟨a.trans a2,?_,⟨?_,?_⟩,e.keepC rr (hm:=mm),rr,mm⟩⟩
 · rw [SPC];dsimp only [wD1.res,E.eval]
   exact bv_reloc_off _ _ _ _ (by dc)
 · simp only [SGR,wD1.res,RegFile.get,E.eval,BinOp.eval,rt,hA.1]
   rw [show ((1#64:Word).toNat % 64)=1 from rfl,bv_shl_ofNat_eq i 1 (by dc) (by om)];congr 1;ring
 · simp only [SGR,wD1.res,RegFile.get,E.eval,BinOp.eval,rt,hA.2]
   rw [show (64#64:Word)=W64 64 from rfl,ad8,Tab.row,Tab.row,show (2*i).log2=i.log2+1 from log2_kid54 (e:=0) h1 (by om)]
   congr 1
theorem and1_even (i:Nat) (hi:2*i < 2 ^ 64):W64 (2*i) &&& 1#64=0#64:=by
 apply BVE
 rw [BitVec.toNat_and,BVN hi,show (1#64:Word).toNat=1 from rfl,Nat.and_one_is_mod];simp
theorem and1_odd (i:Nat) (hi:2*i+1 < 2 ^ 64):¬ W64 (2*i+1) &&& 1#64=0#64:=by
 intro h
 have:=congrArg BitVec.toNat h
 rw [BitVec.toNat_and,BVN hi,show (1#64:Word).toNat=1 from rfl,Nat.and_one_is_mod,
  show (0#64:Word).toNat=0 from rfl] at this
 om
theorem mv_right {nds:List (List Node)} {s:MachineState} {i:Nat} (e:SEnv nds s) (hA:AtN (s54T nds) s (2*i))
    (h1:1 ≤ i) (hi:i < 412) (hpc:s.pc=ad MB 249):∃ t,SMv nds 3 81 (2*i+1) s t:=by
 have a:=symRun_safe_reloc wU rfl (CodeAt.sub codeAt_ms_search 249 3 (by dc)) s hpc (by
  simp only [Result.obligsSafe,wU.res,Oblig.allSafe])
 have r:=SymState.regsPreserved (st:=wU.res.st) (clob:=[.x5,.x8]) rfl s
  (wU.res.pc.eval s+(MB+W64 (4*249) - 0x1000#64))
 have m:=SymState.memEq_of_nil (st:=wU.res.st) rfl s
  (wU.res.pc.eval s+(MB+W64 (4*249) - 0x1000#64))
 refine ⟨_,⟨a,?_,⟨?_,?_⟩,e.keepC r (hm:=m),fun x hx => r x (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢;tauto),m⟩⟩
 · rw [SPC]
   dsimp only [wU.res,E.eval,CmpOp.eval,BinOp.eval]
   show _=ad MB (if True then 81 else 252)
   refine pcT ?_ rfl rfl
   rw [cE,hA.1,and1_even i (by om)];simp
 · simp only [SGR,wU.res,RegFile.get,E.eval,BinOp.eval,hA.1]
   exact ad8 _ 1
 · rw [r _ (by dc),hA.2,Tab.row,Tab.row,log2_kid54 (e:=1) h1 (by om),
    show (2*i).log2=i.log2+1 from log2_kid54 (e:=0) h1 (by om)]
theorem wk_sub_one54 (n:Nat):W64 (n+1)+18446744073709551615#64=W64 n:=by
 rw [show (18446744073709551615#64:Word)=-W64 1 by decide +kernel,← ad8,add_neg_cancel_right]
theorem wk_sub_row54 (n:Nat):W64 (n+64)+18446744073709551552#64=W64 n:=by
 rw [show (18446744073709551552#64:Word)=-W64 64 by decide +kernel,← ad8,add_neg_cancel_right]
theorem mv_up {nds:List (List Node)} {s:MachineState} {i:Nat} (e:SEnv nds s) (hA:AtN (s54T nds) s (2*i+1))
    (h1:1 ≤ i) (hi:i < 412) (hpc:s.pc=ad MB 249):∃ t,SMv nds 8 (if i=1 then 257 else 100) i s t:=by
 have a:=symRun_safe_reloc wU rfl (CodeAt.sub codeAt_ms_search 249 3 (by dc)) s hpc (by
  simp only [Result.obligsSafe,wU.res,Oblig.allSafe])
 have r:=SymState.regsPreserved (st:=wU.res.st) (clob:=[.x5,.x8]) rfl s
  (wU.res.pc.eval s+(MB+W64 (4*249) - 0x1000#64))
 have m:=SymState.memEq_of_nil (st:=wU.res.st) rfl s
  (wU.res.pc.eval s+(MB+W64 (4*249) - 0x1000#64))
 set t:=wU.res.st.toState s (wU.res.pc.eval s+(MB+W64 (4*249) - 0x1000#64))
 have tp:t.pc=ad MB 252:=by
  rw [SPC]
  dsimp only [wU.res,E.eval,CmpOp.eval,BinOp.eval]
  show _=ad MB (if False then 81 else 252)
  refine pcT ?_ rfl rfl
  rw [cE,hA.1];simpa using and1_odd i (by om)
 have t8:t.getReg .x8=W64 (2*i+1+1):=by
  simp only [t,SGR,wU.res,RegFile.get,E.eval,BinOp.eval,hA.1]
  exact ad8 _ 1
 have a2:=symRun_safe_reloc wU2 rfl (CodeAt.sub codeAt_ms_search 252 5 (by dc)) t tp (by
  simp only [Result.obligsSafe,wU2.res,Oblig.allSafe])
 have r2:=SymState.regsPreserved (st:=wU2.res.st) (clob:=[.x5,.x8,.x9]) rfl t
  (wU2.res.pc.eval t+(MB+W64 (4*252) - 0x1000#64))
 have m2:=SymState.memEq_of_nil (st:=wU2.res.st) rfl t
  (wU2.res.pc.eval t+(MB+W64 (4*252) - 0x1000#64))
 have hv:(t.getReg .x8+18446744073709551615#64) >>> 1=W64 i:=by
  rw [t8,wk_sub_one54];apply BVE
  rw [BitVec.toNat_ushiftRight,BVN (by om),BVN (by om),Nat.shiftRight_eq_div_pow];om
 have mm:∀ a,(wU2.res.st.toState t (wU2.res.pc.eval t+(MB+W64 (4*252) - 0x1000#64))).getMem a=s.getMem a :=
  fun a => (m2 a).trans (m a)
 have rr:RegsPreserved [.x5,.x8,.x9] s (wU2.res.st.toState t (wU2.res.pc.eval t+(MB+W64 (4*252) - 0x1000#64))) :=
  fun x hx => (r2 x hx).trans (r x (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢;tauto))
 refine ⟨_,⟨a.trans a2,?_,⟨?_,?_⟩,e.keepC rr (hm:=mm),rr,mm⟩⟩
 · rw [SPC]
   dsimp only [wU2.res,E.eval,CmpOp.eval]
   refine pcF ?_ rfl rfl
   have hv':(t.getReg .x8+18446744073709551615#64) >>> ((1#64:Word).toNat % 64)=W64 i:=hv
   simp only [BinOp.eval,hv',cN]
   constructor
   · intro h h';exact h (by rw [h'])
   · intro h h';apply h
     have:=congrArg BitVec.toNat h'
     rwa [BVN (by om)] at this
 · simp only [SGR,wU2.res,RegFile.get,E.eval,BinOp.eval]
   exact hv
 · simp only [SGR,wU2.res,RegFile.get,E.eval,BinOp.eval]
   rw [r _ (by dc),hA.2,Tab.row,Tab.row,log2_kid54 (e:=1) h1 (by om),
    show (s54T nds).tb+64*(i.log2+1)=(s54T nds).tb+64*i.log2+64 by ring,wk_sub_row54]
def S54ChgN (T:Tab) (S:Nat -> Prop) (s t:MachineState):Prop :=
 ∀ a < MEMORY_BYTES,¬ Scr T a ->
  ¬ (0x118000 ≤ a /\ a < 0x190000 \/ 0x58c000 ≤ a /\ a < 0x5b8000) ->
  ¬ (0x70000 ≤ a /\ a < 0x7ce00 /\ a % 128 < 8) ->
  (∀ j,1 ≤ j -> j < 2*T.tip0 -> S j -> ¬ S54Own T j a) ->
  t.getMem (W64 a)=s.getMem (W64 a)
theorem s54_own_wrk (nds:List (List Node)) {j a:Nat} (hj:j < 824) (h:S54Own (s54T nds) j a) :
    ¬ (0x118000 ≤ a /\ a < 0x190000 \/ 0x58c000 ≤ a /\ a < 0x5b8000) /\ ¬ (0x70000 ≤ a /\ a < 0x7ce00 /\ a % 128 < 8):=by
 rcases h with h | ⟨nd,h1 | h1 | h1⟩
 · simp only [Tab.sa] at h;om
 · have:=s54_eb_ok nds nd;simp only [S54_ENT_HI] at *;om
 · have:=s54_lb_ok nds nd;simp only [S54_TAB_LO,S54_TAB_HI] at *;om
 · have:=s54_ub_ok nds nd;simp only [S54_TAB_LO,S54_TAB_HI] at *;om
theorem chg_own54 {nds:List (List Node)} {S:Nat -> Prop} {s u:MachineState} (h:S54ChgN (s54T nds) S s u) {j:Nat}
    (h1:1 ≤ j) (h2:j < 824) (hS:¬ S j) (a:Nat) (ha:S54Own (s54T nds) j a) :
    u.getMem (W64 a)=s.getMem (W64 a):=by
 obtain ⟨n1,n2⟩:=s54Own_scr nds h2 ha
 obtain ⟨w1,w2⟩:=s54_own_wrk nds h2 ha
 exact h a n2 n1 w1 w2 fun k k1 k2 k3 hk => hS (s54T_sep nds k j a k1 k2 h1 h2 hk ha ▸ k3)
theorem S54ChgN.trans' {T:Tab} {S S' R:Nat -> Prop} {s t u:MachineState} (h:S54ChgN T S s t) (h':S54ChgN T S' t u)
    (h1:∀ j,S j -> R j) (h2:∀ j,S' j -> R j):S54ChgN T R s u:=fun a a1 a2 a3 a4 a5 =>
 (h' a a1 a2 a3 a4 fun j j1 j2 j3 => a5 j j1 j2 (h2 j j3)).trans (h a a1 a2 a3 a4 fun j j1 j2 j3 => a5 j j1 j2 (h1 j j3))
structure S54PostB (nds:List (List Node)) (i:Nat) (S:Nat -> Prop) (s u:MachineState) (rd:Nat) (es:List PEnt)
    (nF:Nat) (us:List Nat):Prop where
 env:SEnv nds u
 regs:RegsPreserved allClob s u
 mem:MemEqOutside (S54Wr (s54T nds)) s u
 chg:S54ChgN (s54T nds) S s u
 pc:u.pc=ad MB 249
 at_:AtN (s54T nds) u i
 mark:MarkZ u
 node:S54NodeD (s54T nds) u i rd es nF us
abbrev cE54:Nat:=300
abbrev cH54:Nat:=200
def zw54 (i:Nat):Nat:=if i % 2=0 then 1 else s54Mod i
def tail54 (m u z:Nat):Nat:=Nat.clog 2 m*(16*m+21)+36*m+60*u+3*z+200
def wTip54 (z:Nat):Nat:=tail54 5 5 z+100
def wJoin54 (n a z:Nat):Nat:=200*a+100*n+tail54 (2*n) n z+300
def S54TipStmt:Prop :=
 ∀ (nds:List (List Node)) (c:Ctx) (i k x:Nat) (es:List PEnt) (s:MachineState),Signer.Plain c ->
  SEnv nds s -> (s54T nds).Nd i -> Fits (s54T nds) c (.tip 5) i k x -> s.pc=ad MB 85 -> AtN (s54T nds) s i -> MarkZ s ->
  S54NodeL (s54T nds) s i es.length es -> es.length ≤ 5 ->
  AmtS s (tipsP c k x (5 - es.length) es) (cE54*(5 - es.length)+wTip54 (zw54 i)) fun u es' _ m =>
   m=5 - es.length /\ es'.length=5 /\
   S54PostB nds i (fun j => j=i) s u es.length es' 5 (loneP es' (List.range es'.length))
def S54JoinStmt:Prop :=
 ∀ (nds:List (List Node)) (c:Ctx) (i k x a:Nat) (l r:PSt) (nl nr:Nat) (ul ur:List Nat) (es:List PEnt) (st:Nat)
  (q:List (Nat × Nat)) (s:MachineState),Signer.Plain c ->
  SEnv nds s -> (s54T nds).Nd i -> i < 412 -> IsAsk (c.ask k x 0) ((s54T nds).hdJ i) (s54T nds).x2 -> s.pc=ad MB 100 ->
  AtN (s54T nds) s i -> MarkZ s ->
  S54NodeL (s54T nds) s i es.length es -> s.getMem (W64 (Tab.sa i+8))=W64 st ->
  WaitAt (s54T nds) s i st q -> MoreI ((s54T nds).cap i) nl nr es st q ->
  S54NodeD (s54T nds) s (2*i) (min ((st+1) / 2) nl) l.es nl ul ->
  S54NodeD (s54T nds) s (2*i+1) (min (st / 2) nr) r.es nr ur ->
  nl ≤ a -> nr ≤ a -> l.es.length ≤ 2*a -> ul.length ≤ a -> st < 2 ^ 64 ->
  AmtS s (nodeP c ((s54T nds).bt (2*i)) ((s54T nds).cap i) k x l r nl nr ul ur es st q)
   (cE54*(2*(s54T nds).cap i - es.length)+cH54*(nl+nr - st)+wJoin54 ((s54T nds).cap i) a (zw54 i))
   fun u y _ m =>
    S54PostB nds i (fun j => j=i \/ j=2*i \/ j=2*i+1) s u es.length y.1 y.2.1 y.2.2 /\
    EntsAt u ((s54T nds).eb (2*i)) l.es /\ EntsAt u ((s54T nds).eb (2*i+1)) r.es /\
    es.length ≤ y.2.1 /\ y.2.1 ≤ (s54T nds).cap i /\ y.2.2.length ≤ (s54T nds).cap i /\
    y.1.length=es.length+m /\ y.1.length ≤ 2*(s54T nds).cap i
def cr54 (st:PSt):Nat:=cE54*tot st+cH54*Wk.hs st
def wW54:Tr -> Nat -> Nat
 | .tip r,i => cE54*r+wTip54 (zw54 i)+1
 | .join _ n l r,i => cE54*(2*n)+cH54*(2*l.cap)+wJoin54 n l.cap (zw54 i)+15+wW54 l (2*i)+wW54 r (2*i+1)
theorem cr_le54 {nds:List (List Node)} {c:Ctx}:∀ {t:Tr} {st:PSt} {i k x:Nat},Fits (s54T nds) c t i k x -> Even t st ->
    st.es.length ≤ t.cap /\ cr54 st+1 ≤ wW54 t i /\ tot st ≤ t.hardAt
 | .tip r,.tip es,i,k,x,_,e => by
  have e:es.length ≤ r:=e
  refine ⟨e,?_,e⟩
  simp only [cr54,tot,Wk.hs,wW54,cE54,cH54];om
 | .join _ n l r,.join es a b' s q,i,k,x,f,e => by
  obtain ⟨e1,e2,e3,e4,e5⟩:=e
  obtain ⟨-,-,-,-,f5,f6,f7⟩:=f
  obtain ⟨a1,a2,a3⟩:=cr_le54 f6 e4
  obtain ⟨b1,b2,b3⟩:=cr_le54 f7 e5
  refine ⟨e1,?_,?_⟩
  · simp only [cr54,tot,Wk.hs,wW54,cE54,cH54] at a2 b2 ⊢;om
  · simp only [tot,Tr.hardAt];om
 | .tip _,.join ..,_,_,_,_,e => e.elim
 | .join ..,.tip _,_,_,_,_,e => e.elim
theorem ents_own54 {nds:List (List Node)} {s u:MachineState} {i:Nat} {es:List PEnt} (hi:(s54T nds).Nd i)
    (hr:es.length ≤ (s54T nds).room i)
    (hm:∀ a,S54Own (s54T nds) i a -> u.getMem (W64 a)=s.getMem (W64 a))
    (h:EntsAt s ((s54T nds).eb i) es):EntsAt u ((s54T nds).eb i) es :=
 Wk.ents_frame (fun _ _ _ _ => hm _ (Or.inr ⟨hi,Or.inl ⟨by om,by omega⟩⟩)) h
theorem EntN.frame54 {nds:List (List Node)} {s u:MachineState}:∀ {i:Nat} {st:PSt},2 ≤ i ->
    (∀ j,Sub i j -> j < 824 -> ∀ a,S54Own (s54T nds) j a -> u.getMem (W64 a)=s.getMem (W64 a)) ->
    Wk.EntN (s54T nds) s i st -> Wk.EntN (s54T nds) u i st
 | i,.tip _,hi,hm,⟨h1,h2,h3⟩ => ⟨h1,ents_own54 ⟨hi,h1⟩ h3 (hm i (Sub.reflZ i) h1) h2,h3⟩
 | i,.join ..,hi,hm,⟨h1,⟨h2,h3⟩,h4,h5⟩ => ⟨h1,⟨ents_own54 ⟨hi,h1⟩ h3 (hm i (Sub.reflZ i) h1) h2,h3⟩,
     EntN.frame54 (by om) (fun j hj => hm j (Sub.upZ (e:=0) (by om) hj)) h4,
     EntN.frame54 (by om) (fun j hj => hm j (Sub.upZ (e:=1) (by om) hj)) h5⟩
theorem EntN.kid54 {nds:List (List Node)} {s u:MachineState} {i:Nat} {st:PSt} (hi:2 ≤ i)
    (h:Wk.EntN (s54T nds) s i st) (he:EntsAt u ((s54T nds).eb i) st.es)
    (hm:∀ j,2*i ≤ j -> j < 824 -> ∀ a,S54Own (s54T nds) j a -> u.getMem (W64 a)=s.getMem (W64 a)) :
    Wk.EntN (s54T nds) u i st:=by
 cases st with
 | tip es => exact ⟨h.1,he,h.2.2⟩
 | join es l r a q =>
  exact ⟨h.1,⟨he,h.2.1.2⟩,EntN.frame54 (by om) (fun j hj => hm j hj.geZ) h.2.2.1,
   EntN.frame54 (by om) (fun j hj => hm j (by have:=Sub.geZ hj;om)) h.2.2.2⟩
structure Post54 (nds:List (List Node)) (t:Tr) (i:Nat) (s:MachineState) (st:PSt) (u:MachineState)
    (y:PSt × Nat × List Nat) (m:Nat):Prop where
 node:S54PostB nds i (Sub i) s u st.es.length y.1.es y.2.1 y.2.2
 ent:Wk.EntN (s54T nds) u i y.1
 le1:st.es.length ≤ y.2.1
 le2:y.2.1 ≤ t.cap
 le3:y.2.2.length ≤ t.cap
 le4:y.1.es.length ≤ 2*t.cap
 hard:m+tot st ≤ t.hardAt
theorem SMv.postB {nds:List (List Node)} {n p j i rd nF:Nat} {S R:Nat -> Prop} {s t u:MachineState} {es:List PEnt}
    {us:List Nat} (h:SMv nds n p j s t) (hp:S54PostB nds i S t u rd es nF us) (hS:∀ j,S j -> R j) :
    S54PostB nds i R s u rd es nF us :=
 ⟨hp.env,(h.regs.mono (by dc)).trans hp.regs (fun _ h => h) (fun _ h => h),fun a ha => (hp.mem a ha).trans (h.mem a),
  fun a a1 a2 a3 a4 a5 => (hp.chg a a1 a2 a3 a4 fun j b1 b2 b3 => a5 j b1 b2 (hS j b3)).trans (h.mem _),hp.pc,hp.at_,
  hp.mark,hp.node⟩
theorem walk54 {nds:List (List Node)} {c:Ctx} (plain:Signer.Plain c) (hT:S54TipStmt) (hJ:S54JoinStmt) :
    ∀ (t:Tr) (i k x:Nat) (st:PSt) (s:MachineState),
    SEnv nds s -> (s54T nds).Nd i -> Fits (s54T nds) c t i k x -> s.pc=ad MB 81 -> AtN (s54T nds) s i -> MarkZ s ->
    S54LazyAt (s54T nds) s t i st.es.length st -> Even t st -> Pd t st ->
    AmtS s (batchP c t k x st) (wW54 t i - cr54 st) fun u y _ m => Post54 nds t i s st u y m
 | .tip r,i,k,x,.tip es,s,hE,hi,hF,hpc,hA,hm,hz,he,_ => by
  obtain rfl:r=5:=hF.2.2.1
  have he':es.length ≤ 5:=he
  obtain ⟨t,mv⟩:=mv_tip hE hA hF.1 hF.2.1 hpc
  have key:=hT nds c i k x es t plain mv.env hi hF mv.pc mv.at_ (Wk.markZ_mem hm mv.mem)
   (S54NodeL.frameZ hi (fun a _ => mv.mem _) hz.1) he'
  have e:wW54 (.tip 5) i - cr54 (.tip es)=1+(cE54*(5 - es.length)+wTip54 (zw54 i)):=by
   simp only [wW54,cr54,tot,Wk.hs,cE54,cH54];om
  rw [e,batchP]
  refine AmtS.steps mv.run le_rfl (key.bind le_rfl fun u es' κ m hκ ⟨q1,q2,q3⟩ => AmtS.pure ?_)
  refine ⟨?_,⟨hF.2.1,q3.node.ents,q3.node.room⟩,?_,?_,?_,?_,?_⟩
  · have:=mv.postB q3 (R:=Sub i) fun j hj => hj ▸ Sub.reflZ i
    rw [← q2] at this
    exact this
  · exact he'.trans_eq q2.symm
  · exact q2.le
  · refine (List.length_filter_le _ _).trans ?_
    rw [List.length_range];exact q2.le
  · change es'.length ≤ 2*5;om
  · change m+0+es.length ≤ 5;om
 | .join β n tl tr,i,k,x,.join es l r a q,s,hE,hi,hF,hpc,hA,hm,hz,he,hd => by
  obtain ⟨e1,e2,e3,e4,e5⟩:=he
  obtain ⟨g1,g2,g3,g4,g5,g6,g7⟩:=hF
  obtain ⟨d1,d2,d3⟩:=hd
  obtain ⟨z1,z2,z3,z4,z5,z6,z7⟩:=hz
  have i2:=hi.1
  obtain ⟨rfl,hask⟩:=g3 (by om)
  have z1:=z1 (by om)
  rw [← e2,min_self] at z6
  rw [← e3,min_self] at z7
  have ll:=g6.ltZ
  have lr:=g7.ltZ
  have g2':i < 412:=g2
  have ll':2*i < 824:=ll
  have lr':2*i+1 < 824:=lr
  have il:(s54T nds).Nd (2*i):=⟨by om,ll⟩
  have ir:(s54T nds).Nd (2*i+1):=⟨by om,lr⟩
  obtain ⟨cl1,cl2,cl3⟩:=cr_le54 g6 e4
  obtain ⟨cr1,cr2,cr3⟩:=cr_le54 g7 e5
  obtain ⟨s1,v1⟩:=mv_down hE hA (by om) g2' hpc
  have w1:=AmtS.inv (walk54 plain hT hJ tl (2*i) (k - 1) (2*x) l s1 v1.env il g6 v1.pc v1.at_ (Wk.markZ_mem hm v1.mem)
   (S54LazyAt.frameZ g6 (by om) (fun _ _ _ a _ => v1.mem _) z6) e4 d2) (Wk.batch_pre tl (k - 1) (2*x) l)
  set M:=wW54 (.join β ((s54T nds).cap i) tl tr) i - cr54 (.join es l r a q) with hM
  have hM':M+(cE54*es.length+cH54*a)+cr54 l+cr54 r=cE54*(2*(s54T nds).cap i)+cH54*(2*tl.cap) +
      wJoin54 ((s54T nds).cap i) tl.cap (zw54 i)+15+wW54 tl (2*i)+wW54 tr (2*i+1):=by
   rw [hM];simp only [wW54,cr54,tot,Wk.hs,cE54,cH54] at cl2 cr2 ⊢;om
  simp only [cE54,cH54] at hM'
  rw [Sr.batchP_join,show M=4+(M - 4) by om]
  refine AmtS.steps v1.run le_rfl (w1.bind (by om) fun u1 L κ1 m1 hκ1 ⟨p1,pre1⟩ => ?_)
  obtain ⟨s2,v2⟩:=mv_right p1.node.env p1.node.at_ (by om) g2' p1.node.pc
  have f1:∀ j,1 ≤ j -> j < 824 -> ¬ Sub (2*i) j -> ∀ a,S54Own (s54T nds) j a ->
      s2.getMem (W64 a)=s.getMem (W64 a):=fun j j1 j2 j3 a ha =>
   (v2.mem _).trans ((chg_own54 p1.node.chg j1 j2 j3 a ha).trans (v1.mem _))
  have w2:=AmtS.inv (walk54 plain hT hJ tr (2*i+1) (k - 1) (2*x+1) r s2 v2.env ir g7 v2.pc v2.at_
   (Wk.markZ_mem p1.node.mark v2.mem)
   (S54LazyAt.frameZ g7 (by om) (fun j hj j2 => f1 j (by have:=Sub.geZ hj;om) j2 fun h => Sub.neZ (by om) h hj) z7)
   e5 d3) (Wk.batch_pre tr (k - 1) (2*x+1) r)
  rw [show M - 4 - κ1=3+(M - 7 - κ1) by om]
  refine AmtS.steps v2.run le_rfl (w2.bind (by om) fun u2 R κ2 m2 hκ2 ⟨p2,pre2⟩ => ?_)
  obtain ⟨s3,v3⟩:=mv_up p2.node.env p2.node.at_ (by om) g2' p2.node.pc
  rw [if_neg (by om)] at v3
  have f2:∀ j,1 ≤ j -> j < 824 -> ¬ Sub (2*i+1) j -> ∀ a,S54Own (s54T nds) j a ->
      s3.getMem (W64 a)=u1.getMem (W64 a):=fun j j1 j2 j3 a ha =>
   (v3.mem _).trans ((chg_own54 p2.node.chg j1 j2 j3 a ha).trans (v2.mem _))
  have f3:∀ a,S54Own (s54T nds) i a -> s3.getMem (W64 a)=s.getMem (W64 a):=fun a ha =>
   (f2 i (by om) (by om) (fun h => by have:=Sub.geZ h;om) a ha).trans
    ((v2.mem _).symm.trans (f1 i (by om) (by om) (fun h => by have:=Sub.geZ h;om) a ha))
  have nl:S54NodeD (s54T nds) s3 (2*i) l.es.length L.1.es L.2.1 L.2.2 :=
   S54NodeD.frame il (f2 _ (by om) ll fun h => by have:=Sub.geZ h;om) p1.node.node
  have nr:S54NodeD (s54T nds) s3 (2*i+1) r.es.length R.1.es R.2.1 R.2.2 :=
   S54NodeD.frame ir (fun a _ => v3.mem _) p2.node.node
  have hm0:0 < (s54T nds).bt (2*i):=(s54_mod_ok nds il).1
  have hm1:0 < (s54T nds).bt (2*i+1):=(s54_mod_ok nds ir).1
  have wt:WaitAt (s54T nds) s3 i a q:=by
   obtain ⟨e,ps,rfl,y1,y2,y3⟩:=z3
   refine ⟨e,ps,rfl,(f3 _ (Or.inl ⟨by om,by omega⟩)).trans y1,(f3 _ (Or.inl ⟨by om,by omega⟩)).trans y2,?_⟩
   rcases Nat.mod_two_eq_zero_or_one a with h0 | h0
   · rw [h0] at y3 ⊢
     exact Wk.chain_to (s54_fld_keep (z6.nodeZ (by om)).bk (nl.bk (by om)) pre1 le_rfl hm0) ps
      (fun j hj => by simpa [h0] using (z5 _ (List.mem_map.mpr ⟨j,hj,rfl⟩)).1) y3
   · rw [h0] at y3 ⊢
     exact Wk.chain_to (s54_fld_keep (z7.nodeZ (by om)).bk (nr.bk (by om)) pre2 le_rfl hm1) ps
      (fun j hj => by simpa [h0] using (z5 _ (List.mem_map.mpr ⟨j,hj,rfl⟩)).2) y3
  have l1:=p1.le1
  have l2:=p1.le2
  have r1:=p2.le1
  have r2:=p2.le2
  have a64:a < 2 ^ 64:=by
   have:=(z6.nodeZ (by om)).room
   have:=(s54_room_le nds il).1
   om
  have w3:=hJ nds c i k x tl.cap L.1 R.1 L.2.1 R.2.1 L.2.2 R.2.2 es a q s3 plain v3.env hi g2' hask v3.pc v3.at_
   (Wk.markZ_mem p2.node.mark v3.mem) (S54NodeL.frameZ hi f3 z1)
   ((f3 _ (Or.inl ⟨by om,by omega⟩)).trans z2) wt (d1.mono l1 r1) (by rw [← e2,min_eq_left l1];exact nl)
   (by rw [← e3,min_eq_left r1];exact nr) l2 (by om) p1.le4 p1.le3 a64
  rw [g4] at w3
  simp only [cE54,cH54] at w3
  rw [show M - 7 - κ1 - κ2=8+(M - 15 - κ1 - κ2) by om]
  refine AmtS.steps v3.run le_rfl (w3.bind (by om) fun u y κ3 m3 hκ3 ⟨q1,q2,q3,q4,q5,q6,q7,q8⟩ => AmtS.pure ?_)
  have far:∀ j,2*(2*i) ≤ j -> j < 824 -> ∀ a,S54Own (s54T nds) j a ->
      u.getMem (W64 a)=s3.getMem (W64 a):=fun j j1 j2 => chg_own54 q1.chg (by om) j2 (by om)
  have kl:Sub i (2*i):=Sub.upZ (e:=0) (by om) (Sub.reflZ _)
  have kr:Sub i (2*i+1):=Sub.upZ (e:=1) (by om) (Sub.reflZ _)
  have c3:=v3.postB q1 (R:=Sub i) (by rintro j (rfl | rfl | rfl);exacts [Sub.reflZ _,kl,kr])
  have c1:=v1.postB p1.node (R:=Sub i) fun j hj => Sub.upZ (e:=0) (by om) hj
  have c2:=v2.postB p2.node (R:=Sub i) fun j hj => Sub.upZ (e:=1) (by om) hj
  refine ⟨⟨c3.env,(c1.regs.trans c2.regs (fun _ h => h) fun _ h => h).trans c3.regs (fun _ h => h) fun _ h => h,
   (c1.mem.trans c2.mem).trans c3.mem,
   S54ChgN.trans' (S54ChgN.trans' c1.chg c2.chg (fun _ h => h) fun _ h => h) c3.chg (fun _ h => h) fun _ h => h,c3.pc,
   c3.at_,c3.mark,c3.node⟩,
   ⟨hi.2,⟨q1.node.ents,q1.node.room⟩,?_,?_⟩,q4,q5,q6,q8,?_⟩
  · exact EntN.kid54 (by om) (EntN.frame54 (u:=s3) (by om) (fun j hj j2 => f2 j (by have:=Sub.geZ hj;om) j2
     fun h => Sub.neZ (by om) hj h) p1.ent) q2 far
  · exact EntN.kid54 (by om) (EntN.frame54 (u:=s3) (by om) (fun j _ _ a _ => v3.mem _) p2.ent) q3
     fun j j1 => far j (by om)
  · have:=p1.hard;have:=p2.hard
    simp only [tot,Tr.hardAt];om
 | .tip _,_,_,_,.join ..,_,_,_,_,_,_,_,_,he,_ => he.elim
 | .join ..,_,_,_,.tip _,_,_,_,_,_,_,_,_,he,_ => he.elim
def S54BatchTop' (W:Tr -> Nat -> Nat) (cL:Nat):Prop :=
 ∀ (nds:List (List Node)) (c:Ctx) (t:Tr) (i k x:Nat) (st:PSt) (s:MachineState),
  Signer.Plain c -> 2 ≤ i -> Fits (s54T nds) c t i k x -> SEnv nds s -> s.pc=ad MB 81 -> AtN (s54T nds) s i -> MarkZ s ->
  S54LazyAt (s54T nds) s t i st.es.length st -> Even t st -> Pd t st ->
  AmtS s (batchP c t k x st) (W t i - cL*tot st) fun u y κ m =>
   SEnv nds u /\ RegsPreserved allClob s u /\ MemEqOutside (S54Wr (s54T nds)) s u /\
   S54ChgN (s54T nds) (Sub i) s u /\ u.pc=ad MB 249 /\ AtN (s54T nds) u i /\ MarkZ u /\
   EntT (s54T nds) u i y.1 /\ S54UseB (s54T nds) u i y.1.es y.2.2 /\ y.2.2.Nodup /\
   (∀ j ∈ y.2.2,j < y.1.es.length) /\ y.2.1 ≤ y.1.es.length /\
   m+tot st ≤ t.hardAt /\ κ+cL*tot st ≤ W t i
abbrev s54cB:Nat:=cE54+cH54
def s54W_B (t:Tr) (i:Nat):Nat:=wW54 t i+cH54*t.cap
theorem s54_batch_top_of (hT:S54TipStmt) (hJ:S54JoinStmt):S54BatchTop' s54W_B s54cB:=by
 intro nds c t i k x st s plain hi2 hF hE hpc hA hm hz he hd
 obtain ⟨a1,a2,-⟩:=cr_le54 hF he
 have key:s54cB*tot st ≤ cr54 st+cH54*t.cap:=by
  have e:=Wk.tot_hs he
  have x1:cH54*st.es.length ≤ cH54*t.cap:=Nat.mul_le_mul_left _ a1
  rw [cr54,e];simp only [s54cB,cE54,cH54] at x1 ⊢;om
 have hi:(s54T nds).Nd i:=⟨hi2,hF.ltZ⟩
 have w:=walk54 plain hT hJ t i k x st s hE hi hF hpc hA hm hz he hd
 refine w.mono (by unfold s54W_B;om) fun u y κ m hκ p => ⟨p.node.env,p.node.regs,p.node.mem,p.node.chg,p.node.pc,
  p.node.at_,p.node.mark,p.ent.t,p.node.node.use,p.node.node.nodup,p.node.node.lt,p.node.node.le,p.hard,?_⟩
 unfold s54W_B;om
def budB:Tr -> Bool
 | .join _ _ tl tr => decide (s54W_B tl 2+s54W_B tr 3 ≤ 600000000 /\ tl.hardAt+tr.hardAt ≤ 1000000)
 | .tip _ => true
theorem budB_ok:budB (htShape 3)=true:=by decide +kernel
theorem s54_budget_B:∀ β n tl tr,htShape 3=.join β n tl tr ->
    s54W_B tl 2+s54W_B tr 3 ≤ 600000000 /\ tl.hardAt+tr.hardAt ≤ 1000000:=by
 intro β n tl tr h
 have:=budB_ok
 rw [h,budB] at this
 exact of_decide_eq_true this
theorem bOut {s t:MachineState} {rs:List (Nat × Nat)} (h:MemEqOutside rs s t) {x:Nat} (hx:x < MEMORY_BYTES)
    (hr:∀ r ∈ rs,x < r.1 \/ r.2 ≤ x):t.getMem (W64 x)=s.getMem (W64 x) :=
 h _ fun r h' => by rw [tn hx.le];exact hr r h'
theorem bor48' {m:Nat} (h:m < 2 ^ 48):2 ^ 48 ||| m=2 ^ 48+m:=by
 have:=Nat.two_pow_add_eq_or_of_lt h 1
 rw [Nat.mul_one] at this;exact this.symm
theorem bor48 {w:Nat} (h:w < 2 ^ 49):w ||| 2 ^ 48=2 ^ 48+w % 2 ^ 48:=by
 have h0:w % 2 ^ 48 < 2 ^ 48:=Nat.mod_lt _ (by dc)
 by_cases c:w < 2 ^ 48
 · rw [NML c,Nat.or_comm,bor48' c]
 · have e:w=2 ^ 48 ||| w % 2 ^ 48:=by rw [bor48' h0];om
   conv_lhs => rw [e]
   rw [Nat.or_comm,← Nat.or_assoc,Nat.or_self,bor48' h0]
theorem bkey_iff {s:MachineState} {eb:Nat} {es:List PEnt} (h:EntsAt s eb es) {x y:Nat} (hx:x < es.length) (hy:y < es.length) :
    keyAt s eb x=keyAt s eb y <-> (es.getD x default).v=(es.getD y default).v:=by
 obtain ⟨⟨a0,a1,a2⟩,_⟩:=h x hx
 obtain ⟨⟨b0,b1,b2⟩,_⟩:=h y hy
 unfold keyAt
 rw [a0,a1,b0,b1]
 constructor
 · intro e
   have l1:=(nodeLo1 (es.getD x default).v).isLt
   have l2:=(nodeLo1 (es.getD y default).v).isLt
   exact node_eq_of_parts (BVE (by om)) (BVE (by om)) (a2.trans b2.symm)
 · intro e;rw [e]
theorem bdup_iff {s:MachineState} {eb:Nat} {es:List PEnt} (h:EntsAt s eb es) {j:Nat} (hj:j < es.length) :
    Dup (keyAt s eb) es.length j <-> Twin es j:=by
 have g:∀ x (hx:x < es.length),(es.map PEnt.v)[x]'(by simpa using hx)=(es.getD x default).v:=fun x hx => by
  rw [List.getElem_map,List.getD_eq_getElem _ _ hx]
 unfold Twin
 rw [show (1 < (es.map PEnt.v).count (es.getD j default).v) <-> 2 ≤ (es.map PEnt.v).count (es.getD j default).v from Iff.rfl,
  ← List.duplicate_iff_two_le_count,List.duplicate_iff_exists_distinct_get]
 constructor
 · rintro ⟨y,hy,hne,hk⟩
   have hk:=(bkey_iff h hy hj).mp hk
   rcases Nat.lt_or_gt_of_ne hne with hl | hl
   · exact ⟨⟨y,by simpa using hy⟩,⟨j,by simpa using hj⟩,hl,by rw [List.get_eq_getElem,g y hy];exact hk.symm,
      by rw [List.get_eq_getElem,g j hj]⟩
   · exact ⟨⟨j,by simpa using hj⟩,⟨y,by simpa using hy⟩,hl,by rw [List.get_eq_getElem,g j hj],
      by rw [List.get_eq_getElem,g y hy];exact hk.symm⟩
 · rintro ⟨⟨x,hx⟩,⟨y,hy⟩,hl,e1,e2⟩
   have hx:x < es.length:=by simpa using hx
   have hy:y < es.length:=by simpa using hy
   have hl:x < y:=hl
   rw [List.get_eq_getElem,g x hx] at e1
   rw [List.get_eq_getElem,g y hy] at e2
   by_cases c:x=j
   · exact ⟨y,hy,by om,(bkey_iff h hy hj).mpr e2.symm⟩
   · exact ⟨x,hx,c,(bkey_iff h hx hj).mpr e1.symm⟩
theorem bcount_pos {es:List PEnt} {j:Nat} (hj:j < es.length):0 < (es.map PEnt.v).count (es.getD j default).v :=
 List.count_pos_iff.mpr (List.mem_map.mpr ⟨es.getD j default,by rw [List.getD_eq_getElem _ _ hj];exact List.getElem_mem hj,rfl⟩)
theorem blone_snoc {es:List PEnt} (d:List Nat) {j:Nat} (hj:j < es.length) [Decidable (Twin es j)] :
    loneP es (d ++ [j])=if Twin es j then loneP es d else loneP es d ++ [j]:=by
 have h0:=bcount_pos hj
 unfold loneP
 rw [List.filter_append]
 by_cases h:Twin es j
 · have h':1 < (es.map PEnt.v).count (es.getD j default).v:=h
   rw [if_pos h,List.filter_singleton,show ((es.map PEnt.v).count (es.getD j default).v == 1)=false from
    beq_false_of_ne (by om),cond_false,List.append_nil]
 · have h':¬ 1 < (es.map PEnt.v).count (es.getD j default).v:=h
   rw [if_neg h,List.filter_singleton,show ((es.map PEnt.v).count (es.getD j default).v == 1)=true from
    beq_iff_eq.mpr (by om),cond_true]
theorem inRes_snoc {m x j:Nat} {es:List PEnt} {L:List Nat} :
    inResidue m es (L ++ [j]) x=if (es.getD j default).v.toNat % m=x then inResidue m es L x ++ [j] else inResidue m es L x:=by
 unfold inResidue
 rw [List.filter_append,List.filter_cons,List.filter_nil]
 by_cases c:(es.getD j default).v.toNat % m=x
 · rw [if_pos c,if_pos (by simpa using c)]
 · rw [if_neg c,if_neg (by simpa using c),List.append_nil]
structure LnkM (f B eb m n j x:Nat) (l:List Nat) (s t:MachineState):Prop where
 bw:t.getMem (W64 (B+8*x))=W64 (hd1 (l ++ [j])+2 ^ 32*(j+1))
 bo:∀ y < m,y ≠ x -> t.getMem (W64 (B+8*y))=s.getMem (W64 (B+8*y))
 v0:∀ k < n,t.getMem (W64 (eb+24*k))=s.getMem (W64 (eb+24*k))
 v1:∀ k < n,t.getMem (W64 (eb+24*k+8))=s.getMem (W64 (eb+24*k+8))
 v2:∀ k < n,Sr.lw t eb k=Sr.lw s eb k+if l.getLast?=some k then 2 ^ f*(j+1) else 0
theorem last0 {f:Nat} {s:MachineState} {eb:Nat}:∀ {l:List Nat} {k:Nat},Chain f s eb l -> l.getLast?=some k ->
    fld f s eb k=0
 | [],_,_,h => by simp at h
 | [a],_,hc,hk => by simp at hk;rw [← hk];exact hc.1
 | a :: a' :: l,_,hc,hk => by rw [List.getLast?_cons_cons] at hk;exact last0 hc.2 hk
theorem LnkM.spec {f B eb m j:Nat} {es:List PEnt} {L:List Nat} {s t:MachineState} (hm:0 < m)
    (h:LnkM f B eb m es.length j ((es.getD j default).v.toNat % m) (inResidue m es L ((es.getD j default).v.toNat % m)) s t)
    (hf:f=32 \/ f=48) (hE:EntsAt s eb es) (h16:es.length < 2 ^ 16) (hj:j < es.length) (hL:∀ k ∈ L,k < es.length) (hn:L.Nodup)
    (hjL:j ∉ L) (h0:fld f s eb j=0) (hB:S54Bkts f s B eb m es L) :
    EntsAt t eb es /\ S54Bkts f t B eb m es (L ++ [j]) /\ (∀ g,g=32 \/ g=48 -> g ≠ f -> SameF g s t eb es.length) /\
     ∀ k < es.length,k ∉ L -> fld f t eb k=fld f s eb k:=by
 generalize hx:(es.getD j default).v.toNat % m=x at *
 have hx2:x < m:=by rw [← hx];exact Nat.mod_lt _ hm
 have inL:∀ {y k},k ∈ inResidue m es L y -> k ∈ L:=fun hk => (List.mem_filter.mp hk).1
 obtain ⟨-,hC⟩:=hB x hx2
 have lt64:∀ k,Sr.lw s eb k < 2 ^ 64:=fun k => (s.getMem _).isLt
 have key:∀ k < es.length,Sr.lw t eb k % 2 ^ 32=Sr.lw s eb k % 2 ^ 32 /\ (∀ g,g=32 \/ g=48 -> g ≠ f -> fld g t eb k=fld g s eb k) /\
     fld f t eb k=if (inResidue m es L x).getLast?=some k then j+1 else fld f s eb k:=by
  intro k hk
  have e:=h.v2 k hk
  by_cases c:(inResidue m es L x).getLast?=some k
  · rw [if_pos c] at e ⊢
    have z:=last0 hC c
    have l64:=lt64 k
    unfold fld at z ⊢
    rw [e]
    rcases hf with rfl | rfl
    · exact ⟨by om,fun g hg hne => (by
        obtain rfl:g=48:=by om
        om),by omega⟩
    · exact ⟨by om,fun g hg hne => (by
        obtain rfl:g=32:=by om
        om),by omega⟩
  · rw [if_neg c,Nat.add_zero] at e
    rw [if_neg c];unfold fld;rw [e];exact ⟨rfl,fun _ _ _ => rfl,rfl⟩
 have notlast:∀ k,k ∉ inResidue m es L x -> (inResidue m es L x).getLast? ≠ some k:=fun k hk e => hk (List.mem_of_getLast? e)
 refine ⟨fun k hk => ?_,fun y hy => ?_,fun g hg hne k hk => (key k hk).2.1 g hg hne,fun k hk hkL => ?_⟩
 · obtain ⟨⟨a1,a2,a3⟩,a4,a5⟩:=hE k hk
   exact ⟨⟨(h.v0 k hk).trans a1,(h.v1 k hk).trans a2,a3⟩,(key k hk).1.trans a4,a5⟩
 · rw [inRes_snoc,hx]
   by_cases c:x=y
   · subst c
     rw [if_pos rfl]
     refine ⟨by rw [h.bw,List.reverse_append];rfl,chain_snoc (hn.filter _) hC ?_ fun k hk => (key k (hL k (inL hk))).2.2⟩
     rw [(key j hj).2.2,if_neg (notlast j (fun e => hjL (inL e)))];exact h0
   · rw [if_neg c]
     refine ⟨(h.bo y hy (Ne.symm c)).trans (hB y hy).1,(hB y hy).2.congr fun k hk => ?_⟩
     rw [(key k (hL k (inL hk))).2.2,if_neg (notlast k (fun e => c ?_))]
     have e1:=(List.mem_filter.mp hk).2
     have e2:=(List.mem_filter.mp e).2
     simp only [beq_iff_eq] at e1 e2
     om
 · rw [(key k hk).2.2,if_neg (notlast k (fun e => hkL (inL e)))]
theorem link_m {s:MachineState} (hpc:s.pc=S54_PC_ms_link) {i j f eb B m k sh:Nat} {es:List PEnt} {L:List Nat}
    (hi:i < 2 ^ 64) (hf:f=32 \/ f=48) (hm1:1 ≤ m) (hm20:m ≤ 2 ^ 20) (hk:k < m) (hsh:sh < 64)
    (r8:s.getReg .x8=W64 i) (r18:s.getReg .x18=24#64) (r10:s.getReg .x10=W64 j)
    (r13:s.getReg .x13=W64 eb) (r14:s.getReg .x14=W64 f)
    (r31:s.getReg .x31=0#64 \/ s.getReg .x31=W64 (m+k*2 ^ 32))
    (h31a:s.getReg .x31=0#64 -> m=1) (h31b:s.getReg .x31 ≠ 0#64 -> k=2 ^ 64 % m)
    (w40:s.getMem (s.getReg .x9+40#64)=W64 sh) (v40:safeAccessValid (s.getReg .x9+40#64) 8=true)
    (hB:W64 i <<< sh+s.getReg .x15=W64 B)
    (e8:eb % 8=0) (eR:eb+24*es.length ≤ VM_LO) (B8:B % 8=0) (BR:B+8*m ≤ VM_LO)
    (sep:eb+24*es.length ≤ B \/ B+8*m ≤ eb) (h16:es.length < 2 ^ 16)
    (hE:EntsAt s eb es) (hj:j < es.length) (hL:∀ k ∈ L,k < es.length) (hn:L.Nodup) (hjL:j ∉ L)
    (h0:fld f s eb j=0) (hBk:S54Bkts f s B eb m es L) :
    ∃ t n c,n ≤ 35 /\ SafeSteps s54KgImage s n c t /\ t.pc=s.getReg .x1 &&& ~~~1#64 /\
     EntsAt t eb es /\ S54Bkts f t B eb m es (L ++ [j]) /\ (∀ g,g=32 \/ g=48 -> g ≠ f -> SameF g s t eb es.length) /\
     (∀ k < es.length,k ∉ L -> fld f t eb k=fld f s eb k) /\
     RegsPreserved [.x5,.x6,.x7,.x10,.x28,.x29,.x30] s t /\
     MemEqOutside [(B,B+8*m),(eb,eb+24*es.length)] s t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 obtain ⟨⟨E0,E1,E2⟩,-⟩:=hE j hj
 have LS:=fun t H => LnkM.spec (t:=t) (by om) H hf hE h16 hj hL hn hjL h0 hBk
 have hx2:(es.getD j default).v.toNat % m < m:=Nat.mod_lt _ (by om)
 obtain ⟨W,hC⟩:=hBk _ hx2
 have ll:∀ k ∈ inResidue m es L ((es.getD j default).v.toNat % m),k < es.length:=fun k hk =>
  hL k (List.mem_filter.mp hk).1
 have d1:=hd1_lt ll
 have d2:=hd1_lt (l:=(inResidue m es L ((es.getD j default).v.toNat % m)).reverse) (n:=es.length)
  (fun k hk => ll k (List.mem_reverse.mp hk))
 have R:=s54_ms_link_safe s hpc i j f eb B m k sh (es.getD j default).v hi (by om) hf hm1 hm20 hk hsh
  r8 r18 r10 r13 r14 r31 h31a h31b w40 v40 hB e8 (by om) B8 BR E0 E1 E2 (by
   dsimp only
   refine ⟨_,_,lt_of_le_of_lt d1 h16,lt_of_le_of_lt d2 h16,W.trans (by rw [Nat.mul_comm]),fun _ => ⟨by om,by omega⟩⟩)
 dsimp only at R
 obtain ⟨t,n,c,hn35,-,run,pc,-,bw,fz,regs,mo⟩:=R
 generalize hx:(es.getD j default).v.toNat % m=x at *
 generalize hl:inResidue m es L x=l at *
 have htl:(s.getMem (W64 (B+8*x))).toNat / 2 ^ 32=hd1 l.reverse:=by
  rw [W,BVN (by om)];om
 rw [htl] at bw fz mo
 refine ⟨t,n,c,hn35,run,pc,?_⟩
 have fin:LnkM f B eb m es.length j x l s t -> _:=fun H =>
  have S:=LS t H
  (⟨S.1,S.2.1,S.2.2.1,S.2.2.2,regs,fun a ha => mo a fun r hr => by
   have a1:=ha _ List.mem_cons_self
   have a2:=ha (eb,eb+24*es.length) (by simp)
   dsimp only at a1 a2
   split_ifs at hr with hz
   · rcases List.mem_cons.mp hr with rfl | hr
     · dsimp only;om
     · rw [List.mem_singleton.mp hr];dsimp only;om
   · rw [List.mem_singleton.mp hr];dsimp only;omega⟩ :
   EntsAt t eb es /\ S54Bkts f t B eb m es (L ++ [j]) /\ (∀ g,g=32 \/ g=48 -> g ≠ f -> SameF g s t eb es.length) /\
   (∀ k < es.length,k ∉ L -> fld f t eb k=fld f s eb k) /\ RegsPreserved [.x5,.x6,.x7,.x10,.x28,.x29,.x30] s t /\
   MemEqOutside [(B,B+8*m),(eb,eb+24*es.length)] s t)
 apply fin
 rcases List.eq_nil_or_concat l with rfl | ⟨l',z,rfl⟩
 ·
  have keep:∀ a,a < MEMORY_BYTES -> (a < B+8*x \/ B+8*x+8 ≤ a) ->
      t.getMem (W64 a)=s.getMem (W64 a):=fun a ha h =>
   bOut mo ha fun r hr => by
    simp only [List.reverse_nil,hd1,lt_irrefl,↓reduceIte,List.mem_singleton] at hr
    rw [hr];exact h
  refine ⟨?_,fun y hy hne => keep _ (by om) (by om),fun k hk => keep _ (by om) (by om),
   fun k hk => keep _ (by om) (by om),fun k hk => ?_⟩
  · rw [bw,if_pos (by rfl)];congr 1;simp only [List.nil_append,hd1];ring
  · simp only [List.getLast?_nil,reduceCtorEq,↓reduceIte,Nat.add_zero]
    unfold Sr.lw;rw [keep _ (by om) (by om)]
 ·
  rw [List.concat_eq_append] at *
  have rz:hd1 (l' ++ [z]).reverse=z+1:=by rw [List.reverse_append];rfl
  rw [rz] at bw fz mo d2
  have hz:z < es.length:=ll z (by simp)
  rw [if_neg (by om)] at bw
  rw [if_pos (by om),Nat.add_sub_cancel] at mo
  have fz:=fz (by om)
  rw [Nat.add_sub_cancel] at fz
  have keep:∀ a,a < MEMORY_BYTES -> (a < B+8*x \/ B+8*x+8 ≤ a) ->
      (a < eb+24*z+16 \/ eb+24*z+24 ≤ a) -> t.getMem (W64 a)=s.getMem (W64 a) :=
   fun a ha h h' => bOut mo ha fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h
    · rw [List.mem_singleton.mp hr];exact h'
  have hh:hd1 (l' ++ [z] ++ [j])=hd1 (l' ++ [z]):=by cases l' <;> rfl
  have z0:fld f s eb z=0:=last0 hC (by simp)
  refine ⟨?_,fun y hy hne => keep _ (by om) (by om) (by om),fun k hk => keep _ (by om) (by om) (by om),
   fun k hk => keep _ (by om) (by om) (by om),fun k hk => ?_⟩
  · rw [bw,W,BVN (by om),hh];congr 1;om
  · rw [List.getLast?_append,List.getLast?_singleton,Option.some_or]
    by_cases c:z=k
    · subst c
      rw [if_pos rfl];unfold Sr.lw
      rw [fz]
      exact or_fld hf (by om) z0
    · rw [if_neg (fun e => c (Option.some.inj e)),Nat.add_zero];unfold Sr.lw
      rw [keep _ (by om) (by om) (by om)]
shrincs_block tA:=rawRun {} ((CODE_ms_search.drop 219).take 4) 0x1000#64 4
shrincs_block tB:=rawRun {} ((CODE_ms_search.drop 223).take 1) 0x1000#64 1
shrincs_block tC:=rawRun {} ((CODE_ms_search.drop 224).take 3) 0x1000#64 3
shrincs_block tD:=rawRun {} ((CODE_ms_search.drop 227).take 6) 0x1000#64 6
shrincs_block tZ:=rawRun {} ((CODE_ms_search.drop 233).take 3) 0x1000#64 3
shrincs_block tE:=rawRun {} ((CODE_ms_search.drop 236).take 4) 0x1000#64 4
shrincs_block tF:=rawRun {} ((CODE_ms_search.drop 240).take 1) 0x1000#64 1
shrincs_block tG:=rawRun {} ((CODE_ms_search.drop 241).take 6) 0x1000#64 6
shrincs_block tH:=rawRun {} ((CODE_ms_search.drop 248).take 1) 0x1000#64 1
abbrev BOK (a:Word):Prop:=safeAccessValid a 8=true
theorem qA (s:MachineState) (hpc:s.pc=ad MB 219) :
    ∃ t,SafeSteps s54KgImage s 4 4 t /\ t.pc=ad MB (if s.getReg .x8 &&& 1#64=0#64 then 227 else 223) /\
     t.getReg .x7=0#64 /\ t.getReg .x31=0#64 /\ RegsPreserved [.x7,.x28,.x31] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,symRun_safe_reloc tA rfl (CodeAt.sub codeAt_ms_search 219 4 (by dc)) s hpc (by trivial),?_,(rfl),(rfl),
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [tA.res,E.eval,BinOp.eval,CmpOp.eval];exact pcT (cE _ _) rfl rfl
theorem qB (s:MachineState) (hpc:s.pc=ad MB 223) :
    ∃ t,SafeSteps s54KgImage s 1 1 t /\ t.pc=ad MB (if ¬ (s.getReg .x8).toNat < (s.getReg .x23).toNat then 227 else 224) /\
     (∀ r,t.getReg r=s.getReg r) /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,symRun_safe_reloc tB rfl (CodeAt.sub codeAt_ms_search 223 1 (by dc)) s hpc (by trivial),?_,
  fun r => SymState.regsPreserved (clob:=[]) rfl s _ r (by simp),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [tB.res,E.eval,BinOp.eval,CmpOp.eval];exact pcT (cV _ _) rfl rfl
theorem qC (s:MachineState) (hpc:s.pc=ad MB 224) (h8:(s.getReg .x9).toNat % 8=0) (h0:BOK (s.getReg .x9+24#64))
    (h4:safeAccessValid (s.getReg .x9+24#64) 4=true) :
    ∃ t,SafeSteps s54KgImage s 3 3 t /\ t.pc=ad MB 227 /\
     t.getReg .x7=W64 ((s.getMem (s.getReg .x9+24#64)).toNat % 2 ^ 32)+18446744073709551615#64 /\
     t.getReg .x31=s.getMem (s.getReg .x9+24#64) /\
     RegsPreserved [.x7,.x31] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,symRun_safe_reloc tC rfl (CodeAt.sub codeAt_ms_search 224 3 (by dc)) s hpc ?_,?_,?_,(rfl),
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
 · simp only [Result.obligsSafe,tC.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BVZ]
   exact ⟨h8,h4,h0⟩
 · rw [SPC];dsimp only [tC.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
 · simp only [SGR,tC.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
   congr 1
   apply BVE
   show ((extractWord32 _ 0).zeroExtend 64).toNat=_
   rw [extractWord32_zeroExtend_toNat,BVN (by om)]
   simp
theorem qD (s:MachineState) (hpc:s.pc=ad MB 227) (h40:BOK (s.getReg .x9+40#64)) (h56:BOK (s.getReg .x9+56#64)) :
    ∃ t,SafeSteps s54KgImage s 6 6 t /\ t.pc=ad MB 233 /\
     t.getReg .x5=s.getReg .x8 <<< ((s.getMem (s.getReg .x9+40#64)).toNat % 64)+s.getMem (s.getReg .x9+56#64) /\
     t.getReg .x6=s.getReg .x8 <<< ((s.getMem (s.getReg .x9+40#64)).toNat % 64)+s.getMem (s.getReg .x9+56#64) +
      s.getReg .x7 <<< 3 /\
     t.getReg .x15=s.getMem (s.getReg .x9+56#64) /\
     RegsPreserved [.x5,.x6,.x15] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,symRun_safe_reloc tD rfl (CodeAt.sub codeAt_ms_search 227 6 (by dc)) s hpc ?_,?_,(rfl),(rfl),(rfl),
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
 · simp only [Result.obligsSafe,tD.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BVZ]
   exact ⟨h56,h40⟩
 · rw [SPC];dsimp only [tD.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
theorem qZ (s:MachineState) (hpc:s.pc=ad MB 233) (h0:BOK (s.getReg .x5)) :
    ∃ t,SafeSteps s54KgImage s 3 3 t /\
     t.pc=ad MB (if ¬ (s.getReg .x6).toNat < (s.getReg .x5+8#64).toNat then 233 else 236) /\
     t.getReg .x5=s.getReg .x5+8#64 /\ RegsPreserved [.x5] s t /\
     ∀ a,t.getMem a=if a=s.getReg .x5 then 0#64 else s.getMem a:=by
 refine ⟨_,symRun_safe_reloc tZ rfl (CodeAt.sub codeAt_ms_search 233 3 (by dc)) s hpc ?_,?_,(rfl),
  SymState.regsPreserved rfl s _,fun a => ?_⟩
 · simp only [Result.obligsSafe,tZ.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BVZ]
   exact h0
 · rw [SPC];dsimp only [tZ.res,E.eval,BinOp.eval,CmpOp.eval];exact pcT (cV _ _) rfl rfl
 · simp only [SGM,tZ.res,memEval,Addr.eval,E.eval,BVZ]
theorem qE (s:MachineState) (hpc:s.pc=ad MB 236) :
    ∃ t,SafeSteps s54KgImage s 4 4 t /\ t.pc=ad MB 240 /\ t.getReg .x11=1245184#64 /\
     t.getReg .x12=s.getReg .x26 <<< 3+1245184#64 /\ t.getReg .x14=48#64 /\
     RegsPreserved [.x11,.x12,.x14] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,symRun_safe_reloc tE rfl (CodeAt.sub codeAt_ms_search 236 4 (by dc)) s hpc (by trivial),?_,(rfl),?_,(rfl),
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
 · rw [SPC];dsimp only [tE.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
 · simp only [SGR,tE.res,RegFile.get,E.eval,BinOp.eval];rfl
theorem qF (s:MachineState) (hpc:s.pc=ad MB 240) :
    ∃ t,SafeSteps s54KgImage s 1 1 t /\
     t.pc=ad MB (if ¬ (s.getReg .x11).toNat < (s.getReg .x12).toNat then 249 else 241) /\
     (∀ r,t.getReg r=s.getReg r) /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,symRun_safe_reloc tF rfl (CodeAt.sub codeAt_ms_search 240 1 (by dc)) s hpc (by trivial),?_,
  fun r => SymState.regsPreserved (clob:=[]) rfl s _ r (by simp),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [tF.res,E.eval,BinOp.eval,CmpOp.eval];exact pcT (cV _ _) rfl rfl
theorem qG (s:MachineState) (hpc:s.pc=ad MB 241) (h11:BOK (s.getReg .x11))
    (hA8:(s.getReg .x13+s.getMem (s.getReg .x11)*s.getReg .x18).toNat % 8=0)
    (hV:safeAccessValid (s.getReg .x13+s.getMem (s.getReg .x11)*s.getReg .x18+22#64) 2=true) :
    ∃ t,SafeSteps s54KgImage s 6 9 t /\
     t.pc=ad MB (if ¬ (s.getMem (s.getReg .x13+s.getMem (s.getReg .x11)*s.getReg .x18+16#64)).toNat / 2 ^ 48 % 2 ^ 16=0
      then 240 else 247) /\
     t.getReg .x10=s.getMem (s.getReg .x11) /\ t.getReg .x11=s.getReg .x11+8#64 /\
     RegsPreserved [.x5,.x10,.x11] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,symRun_safe_reloc tG rfl (CodeAt.sub codeAt_ms_search 241 6 (by dc)) s hpc ?_,?_,(rfl),(rfl),
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
 · simp only [Result.obligsSafe,tG.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BVZ]
   exact ⟨hA8,hV,h11⟩
 · rw [SPC];dsimp only [tG.res,E.eval,BinOp.eval,CmpOp.eval]
   refine pcT ?_ rfl rfl
   rw [cN]
   show (¬ (extractHalfword _ 3).zeroExtend 64=0#64) <-> _
   rw [← BitVec.toNat_inj,extractHalfword_zeroExtend_toNat];rfl
theorem qH (s:MachineState) (hpc:s.pc=ad MB 248) :
    ∃ t,SafeSteps s54KgImage s 1 1 t /\ t.pc=ad MB 240 /\ (∀ r,t.getReg r=s.getReg r) /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,symRun_safe_reloc tH rfl (CodeAt.sub codeAt_ms_search 248 1 (by dc)) s hpc (by trivial),?_,
  fun r => SymState.regsPreserved (clob:=[]) rfl s _ r (by simp),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [tH.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
theorem bcall {k:Nat} (hk:k < 279) {w:BitVec 32} {off:BitVec 21} {tgt:Word}
    (hw:(CODE_ms_search.drop k).take 1=[w]) (hd:decodeInstruction w=some (.base (.JAL .x1 off)))
    (ht:ad MB k+signExtend21 off=tgt) (s:MachineState) (hpc:s.pc=ad MB k) :
    ∃ t,SafeSteps s54KgImage s 1 1 t /\ t.pc=tgt /\ t.getReg .x1 &&& ~~~1#64=ad MB (k+1) /\
     RegsPreserved [.x1] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 obtain ⟨u,h1,p1,_,r1,g1,m1⟩:=s54_call_safe (hw ▸ CodeAt.sub codeAt_ms_search k 1 (by simp [CODE_ms_search];om))
  hd ht s hpc
 exact ⟨u,h1,p1,by rw [r1];unfold ad;rw [BitVec.add_assoc,ad8,Nat.mul_succ],g1,m1⟩
theorem rowB (nds:List (List Node)) {i:Nat} (h1:1 ≤ i) (hi:i < 824) :
    S54_TAB_HI ≤ (s54T nds).row i /\ (s54T nds).row i+64 ≤ MEMORY_BYTES:=by
 have hl:i.log2 < 10:=(Nat.log2_lt (by om)).mpr (by om)
 unfold Tab.row;simp only [s54T,KG_SP69,S54_TAB_HI,MEMORY_BYTES];om
theorem zloop:∀ (n:Nat) (s:MachineState) (a:Nat),s.pc=ad MB 233 -> s.getReg .x5=W64 a ->
    s.getReg .x6=W64 (a+8*n - 8) -> a % 8=0 -> 1 ≤ n -> a+8*n ≤ VM_LO ->
    ∃ t,SafeSteps s54KgImage s (3*n) (3*n) t /\ t.pc=ad MB 236 /\ RegsPreserved [.x5] s t /\
     (∀ k < n,t.getMem (W64 (a+8*k))=0#64) /\ MemEqOutside [(a,a+8*n)] s t
 | 0,_,_,_,_,_,_,h,_ => absurd h (by dc)
 | n+1,s,a,hpc,h5,h6,h8,_,hV => by
  have hV':VM_LO=0xf80000:=rfl
  obtain ⟨t,run,pc,x5,regs,mem⟩:=qZ s hpc (by rw [h5];exact ok_lo h8 (by om))
  rw [h5,h6,ad8,BVN (by om),BVN (by om)] at pc
  rw [h5,ad8] at x5
  have keep:∀ x,x < MEMORY_BYTES -> x ≠ a -> t.getMem (W64 x)=s.getMem (W64 x):=fun x hx hne => by
   rw [mem,h5,if_neg (ne' (by om) (by unfold MEMORY_BYTES;om) hne)]
  have z0:t.getMem (W64 a)=0#64:=by rw [mem,h5,if_pos rfl]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [if_neg (by om)] at pc
    refine ⟨t,run,pc,regs,fun k hk => (by
      obtain rfl:k=0:=by om
      simpa using z0),fun x hx => (mem x).trans ?_⟩
    rw [if_neg]
    rintro rfl
    rw [h5] at hx
    have:=hx _ List.mem_cons_self
    rw [tn (by unfold MEMORY_BYTES;om)] at this;dsimp only at this;om
  · rw [if_pos (by om)] at pc
    obtain ⟨u,run2,pc2,regs2,z2,o2⟩:=zloop n t (a+8) pc x5
     (by rw [regs .x6 (by dc),h6];congr 1;om) (by om) hn (by om)
    refine ⟨u,by rw [show 3*(n+1)=3+3*n by ring];exact run.trans run2,pc2,
     regs.trans regs2 (fun _ h => h) (fun _ h => h),fun k hk => ?_,fun x hx => ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [Nat.mul_zero,Nat.add_zero,o2 _ (fun r hr => by
         rw [List.mem_singleton.mp hr,tn (by unfold MEMORY_BYTES;om)];dsimp only;om),z0]
      · have:=z2 (k - 1) (by om)
        rwa [show a+8+8*(k - 1)=a+8*k by om] at this
    · have a1:=hx _ List.mem_cons_self
      dsimp only at a1
      rw [o2 x (fun r hr => by rw [List.mem_singleton.mp hr];dsimp only;om),mem,if_neg]
      rintro rfl;rw [h5,tn (by unfold MEMORY_BYTES;om)] at a1;om
structure UC54 (nds:List (List Node)) (i eb ub M:Nat) (es:List PEnt) (out:List Nat) (s:MachineState):Prop where
 env:SEnv nds s
 nd:(s54T nds).Nd i
 at_:AtN (s54T nds) s i
 e8:eb % 8=0
 eb0:0x190000 ≤ eb
 ebR:eb+24*es.length ≤ S54_ENT_HI
 u8:ub % 8=0
 ub0:S54_TAB_LO ≤ ub
 ubR:ub+8*M ≤ S54_TAB_HI
 m1:1 ≤ M
 m20:M ≤ 2 ^ 20
 len:es.length < 2 ^ 16
 arr:Arr s aES out
 olen:out.length ≤ 11264
 lt:∀ j ∈ out,j < es.length
 nodup:out.Nodup
 x12:s.getReg .x12=W64 (aES+8*out.length)
 x13:s.getReg .x13=W64 eb
 x14:s.getReg .x14=W64 48
 hB:W64 i <<< s54Sh i+s.getReg .x15=W64 ub
 k31:∃ k < M,(s.getReg .x31=0#64 \/ s.getReg .x31=W64 (M+k*2 ^ 32)) /\
  (s.getReg .x31=0#64 -> M=1) /\ (s.getReg .x31 ≠ 0#64 -> k=2 ^ 64 % M)
structure UI54 (eb ub M:Nat) (es:List PEnt) (s0 s:MachineState) (d:List Nat):Prop where
 pc:s.pc=ad MB 240
 x11:s.getReg .x11=W64 (aES+8*d.length)
 regs:RegsPreserved [.x1,.x5,.x6,.x7,.x10,.x11,.x28,.x29,.x30] s0 s
 ents:EntsAt s eb es
 us:∀ j < es.length,j ∉ d -> (fld 48 s eb j=0 <-> ¬ Twin es j)
 bk:S54Bkts 48 s ub eb M es (loneP es d)
 f32:SameF 32 s0 s eb es.length
 fr:MemEqOutside [(ub,ub+8*M),(eb,eb+24*es.length)] s0 s
theorem w24 (j:Nat):W64 j*24#64=W64 (24*j):=by
 apply BVE
 simp only [BitVec.toNat_mul,BVO]
 rw [Nat.mod_mul_mod,Nat.mul_comm]
theorem use_step54 {nds:List (List Node)} {i eb ub M:Nat} {es:List PEnt} {out:List Nat} {s0 s:MachineState}
    {d r:List Nat} {j:Nat} (C:UC54 nds i eb ub M es out s0) (h:UI54 eb ub M es s0 s d) (ho:out=d ++ j :: r) :
    ∃ t n c,n ≤ 60 /\ SafeSteps s54KgImage s n c t /\ UI54 eb ub M es s0 t (d ++ [j]):=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hES:aES=0x130000:=rfl
 have hE:S54_ENT_HI=0x58c000:=rfl
 have hTL:S54_TAB_LO=0x5b8000:=rfl
 have hTH:S54_TAB_HI=0xddf000:=rfl
 have c1:=C.e8;have c2:=C.eb0;have c3:=C.ebR;have c4:=C.u8;have c5:=C.ub0;have c6:=C.ubR
 have c7:=C.len
 have hlen:d.length < out.length:=by rw [ho];simp
 have hl9:=C.olen
 have hj:j < es.length:=C.lt j (by rw [ho];simp)
 have:Decidable (Twin es j):=Classical.propDecidable _
 have hnd:j ∉ d:=fun hd => by
  have:=C.nodup
  rw [ho,List.nodup_append] at this
  exact this.2.2 j hd j List.mem_cons_self rfl
 have far:∀ x,x < MEMORY_BYTES -> x < 0x190000 -> s.getMem (W64 x)=s0.getMem (W64 x):=fun x hx h' =>
  bOut h.fr hx (by simp only [List.forall_mem_cons];exact ⟨by om,by om,fun _ h => absurd h List.not_mem_nil⟩)
 have k:∀ r ∉ [Reg.x1,.x5,.x6,.x7,.x10,.x11,.x28,.x29,.x30],s.getReg r=s0.getReg r:=h.regs
 have w10:s.getMem (s.getReg .x11)=W64 j:=by
  rw [h.x11,far _ (by om) (by om),C.arr d.length hlen]
  congr 1
  simp only [ho];rw [List.getElem_append_right le_rfl];simp
 have ew:s.getReg .x13+s.getMem (s.getReg .x11)*s.getReg .x18=W64 (eb+24*j):=by
  rw [w10,k _ (by dc),k _ (by dc),C.x13,C.env.s2,w24,ad8]
 obtain ⟨s1,t1,p1,k1,m1⟩:=qF s h.pc
 rw [h.x11,k .x12 (by dc),C.x12,tn (by om),tn (by om),if_neg (by om)] at p1
 obtain ⟨s2,t2,p2,a10,a11,g2,m2⟩:=qG s1 p1 (by rw [k1,h.x11];exact ok_lo (by om) (by om))
  (by rw [k1,k1,k1,m1,ew,tn (by om)];om)
  (by rw [k1,k1,k1,m1,ew,ad8];exact ok_sub_lo (by om) (by om))
 simp only [k1,m1,ew,ad8] at p2 a10 a11
 rw [w10] at a10
 rw [h.x11,ad8] at a11
 have M2:∀ a,s2.getMem a=s.getMem a:=fun a => (m2 a).trans (m1 a)
 have K2:RegsPreserved [.x5,.x10,.x11] s s2:=fun r hr => (g2 r hr).trans (k1 r)
 have X11:s2.getReg .x11=W64 (aES+8*(d ++ [j]).length):=by
  rw [a11];congr 1;simp;ring
 have ef:∀ f x,fld f s2 eb x=fld f s eb x:=fun f x => by unfold fld Sr.lw;rw [M2]
 have regs2:RegsPreserved [.x1,.x5,.x6,.x7,.x10,.x11,.x28,.x29,.x30] s0 s2 :=
  h.regs.trans K2 (fun _ h => h) (by dc)
 have tw:=h.us j hj hnd
 unfold fld Sr.lw at tw
 by_cases c:Twin es j
 ·
  rw [if_pos (fun e => tw.mp e c)] at p2
  refine ⟨s2,7,_,by om,t1.trans t2,p2,X11,regs2,EntsAt.congr (fun a _ _ => M2 _) h.ents,
   fun x hx hn => ?_,?_,fun x hx => (ef 32 x).trans (h.f32 x hx),fun a ha => (M2 a).trans (h.fr a ha)⟩
  · rw [ef];exact h.us x hx fun h' => hn (List.mem_append_left _ h')
  · rw [blone_snoc d hj,if_pos c]
    exact fun x hx => ⟨(M2 _).trans (h.bk x hx).1,Chain.congr (fun k _ => ef 48 k) (h.bk x hx).2⟩
 ·
  rw [if_neg (not_not.mpr (tw.mpr c))] at p2
  obtain ⟨s3,t3,p3,ra3,g3,m3⟩:=bcall (k:=247) (w:=0x348000ef#32) (off:=840#21) (tgt:=S54_PC_ms_link)
   (by dc) (by dc) rfl (by dc) s2 p2
  have M3:∀ a,s3.getMem a=s.getMem a:=fun a => (m3 a).trans (M2 a)
  have k3:∀ r ∉ [Reg.x1,.x5,.x6,.x7,.x10,.x11,.x28,.x29,.x30],s3.getReg r=s0.getReg r :=
   (regs2.trans g3 (fun _ h => h) (by dc):RegsPreserved [.x1,.x5,.x6,.x7,.x10,.x11,.x28,.x29,.x30] s0 s3)
  have ld:∀ x ∈ loneP es d,x ∈ d:=fun x hx => List.mem_of_mem_filter hx
  obtain ⟨kk,hkk,q31,q31a,q31b⟩:=C.k31
  rw [← k3 .x31 (by dc)] at q31 q31a q31b
  have ub_ok:=s54_ub_ok nds C.nd
  have r5:=rowW54 C.env (k:=5) (by have:=C.nd.1;om) C.nd.2 (by om)
  have v5:=row_ok (nds:=nds) (k:=5) (by have:=C.nd.1;om) C.nd.2 (by om)
  have rb:=rowB nds (i:=i) (by have:=C.nd.1;om) C.nd.2
  rw [← bOut h.fr (by om) (by simp only [List.forall_mem_cons];exact ⟨by om,by om,fun _ h => absurd h List.not_mem_nil⟩),
   ← M3] at r5
  rw [← ad8,← C.at_.2,← k3 .x9 (by dc)] at r5 v5
  obtain ⟨s4,n4,c4,hn4,t4,p4,en4,bk4,f4,f4',g4,o4⟩:=link_m (s:=s3) (i:=i) (j:=j) (f:=48) (eb:=eb)
   (B:=ub) (m:=M) (k:=kk) (sh:=s54Sh i) (es:=es) (L:=loneP es d) p3 (by have:i < 824:=C.nd.2;om) (Or.inr rfl)
   C.m1 C.m20 hkk (by have:=(s54_nodeRow C.nd).1.sh_hi;exact this)
   ((k3 _ (by dc)).trans C.at_.1) ((k3 _ (by dc)).trans C.env.s2) ((g3 _ (by dc)).trans a10)
   ((k3 _ (by dc)).trans C.x13) ((k3 _ (by dc)).trans C.x14) q31 q31a q31b
   (by rw [r5];unfold s54Sh s54N;rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]) v5 (by rw [k3 _ (by dc)];exact C.hB) C.e8 (by om) C.u8 (by om) (Or.inl (by om)) C.len
   (EntsAt.congr (fun a _ _ => M3 _) h.ents) hj (fun x hx => C.lt x (by rw [ho];exact List.mem_append_left _ (ld x hx)))
   ((C.nodup.sublist (by rw [ho];exact List.sublist_append_left _ _)).filter _) (fun hx => hnd (ld j hx))
   (by unfold fld Sr.lw;rw [M3];exact tw.mpr c)
   (fun x hx => ⟨(M3 _).trans (h.bk x hx).1,Chain.congr (fun k _ => by unfold fld Sr.lw;rw [M3]) (h.bk x hx).2⟩)
  rw [ra3] at p4
  obtain ⟨s5,t5,p5,k5,m5⟩:=qH s4 p4
  have ef5:∀ f x,fld f s5 eb x=fld f s4 eb x:=fun f x => by unfold fld Sr.lw;rw [m5]
  have ef3:∀ f x,fld f s3 eb x=fld f s eb x:=fun f x => by unfold fld Sr.lw;rw [M3]
  refine ⟨s5,1+6+1+n4+1,_,by om,(((t1.trans t2).trans t3).trans t4).trans t5,p5,?_,fun r hr => ?_,
   EntsAt.congr (fun a _ _ => m5 _) en4,fun x hx hn => ?_,?_,fun x hx => ?_,fun a ha => ?_⟩
  · rw [k5,g4 _ (by dc),g3 _ (by dc)];exact X11
  · rw [k5,g4 r (fun h => hr ((by decide:∀ x ∈ [Reg.x5,.x6,.x7,.x10,.x28,.x29,.x30],
     x ∈ [Reg.x1,.x5,.x6,.x7,.x10,.x11,.x28,.x29,.x30]) r h)),k3 r hr]
  · rw [ef5,f4' x hx (fun h' => hn (List.mem_append_left _ (ld x h'))),ef3]
    exact h.us x hx fun h' => hn (List.mem_append_left _ h')
  · rw [blone_snoc d hj,if_neg c]
    exact fun x hx => ⟨(m5 _).trans (bk4 x hx).1,Chain.congr (fun k _ => ef5 48 k) (bk4 x hx).2⟩
  · rw [ef5,f4 32 (Or.inl rfl) (by dc) x hx,ef3];exact h.f32 x hx
  · rw [m5,o4 a ha,M3];exact h.fr a ha
theorem use_loop54 {nds:List (List Node)} {i eb ub M:Nat} {es:List PEnt} {out:List Nat} {s0:MachineState}
    (C:UC54 nds i eb ub M es out s0) :
    ∀ (r d:List Nat) (s:MachineState),UI54 eb ub M es s0 s d -> out=d ++ r ->
     ∃ t n c,n ≤ 60*r.length /\ SafeSteps s54KgImage s n c t /\ UI54 eb ub M es s0 t out
 | [],d,s,h,ho => by
  obtain rfl:out=d:=by simpa using ho
  exact ⟨s,0,0,le_rfl,SafeSteps.refl s,h⟩
 | j :: r,d,s,h,ho => by
  obtain ⟨t,n,c,hn,r1,h1⟩:=use_step54 C h ho
  obtain ⟨u,n',c',hn',r2,h2⟩:=use_loop54 C r (d ++ [j]) t h1 (by rw [ho];simp)
  exact ⟨u,n+n',c+c',by rw [List.length_cons];om,r1.trans r2,h2⟩
theorem and1_iff (i:Nat) (hi:i < 2 ^ 64):W64 i &&& 1#64=0#64 <-> i % 2=0:=by
 rw [← BitVec.toNat_inj,BitVec.toNat_and,BVN hi,show (1#64:Word).toNat=1 from rfl,
  Nat.and_one_is_mod];simp
theorem pow64_mod:∀ d < 8,2 ^ 64 % mMod 3 d=if mMod 3 d=36 then 16 else 0:=by dc
theorem w_ne6 (nds:List (List Node)) {d j:Nat} (hj:j ≠ 6):(s54T nds).w d j=s54W d j:=by
 show (if d=9 /\ j=6 then _ else s54W d j)=_
 rw [if_neg (by om)]
theorem zw54_pos (i:Nat) (nds:List (List Node)) (hi:(s54T nds).Nd i) :
    1 ≤ zw54 i /\ zw54 i ≤ s54Alloc i /\ zw54 i ≤ 2 ^ 20:=by
 obtain ⟨a,b,-,c,-⟩:=s54_mod_ok nds hi
 unfold zw54;split_ifs
 · refine ⟨le_rfl,?_,by decide⟩;unfold s54Alloc;exact Nat.one_le_two_pow
 · exact ⟨a,b,c⟩
theorem mask54 {nds:List (List Node)} {s:MachineState} {i:Nat} (e:SEnv nds s) (hi:(s54T nds).Nd i)
    (hA:AtN (s54T nds) s i) (hpc:s.pc=ad MB 219) :
    ∃ t n c,n ≤ 8 /\ SafeSteps s54KgImage s n c t /\ t.pc=ad MB 227 /\ t.getReg .x7=W64 (zw54 i - 1) /\
     (∃ k < zw54 i,(t.getReg .x31=0#64 \/ t.getReg .x31=W64 (zw54 i+k*2 ^ 32)) /\
      (t.getReg .x31=0#64 -> zw54 i=1) /\ (t.getReg .x31 ≠ 0#64 -> k=2 ^ 64 % zw54 i)) /\
     RegsPreserved [.x7,.x28,.x31] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 have i2:2 ≤ i /\ i < 824:=hi
 obtain ⟨s1,t1,p1,a7,a31,g1,m1⟩:=qA s hpc
 rw [hA.1] at p1
 have done:∀ (t:MachineState) n c,n ≤ 8 -> SafeSteps s54KgImage s n c t -> t.pc=ad MB 227 -> zw54 i=1 ->
     t.getReg .x7=0#64 -> t.getReg .x31=0#64 -> RegsPreserved [.x7,.x28,.x31] s t -> (∀ a,t.getMem a=s.getMem a) -> _ :=
  fun t n c hn r p hz x7 x31 g m => (⟨t,n,c,hn,r,p,by rw [x7,hz],⟨0,by om,Or.inl x31,fun _ => hz,
   fun h => absurd x31 h⟩,g,m⟩:∃ t n c,n ≤ 8 /\ SafeSteps s54KgImage s n c t /\ t.pc=ad MB 227 /\
    t.getReg .x7=W64 (zw54 i - 1) /\
    (∃ k < zw54 i,(t.getReg .x31=0#64 \/ t.getReg .x31=W64 (zw54 i+k*2 ^ 32)) /\
     (t.getReg .x31=0#64 -> zw54 i=1) /\ (t.getReg .x31 ≠ 0#64 -> k=2 ^ 64 % zw54 i)) /\
    RegsPreserved [.x7,.x28,.x31] s t /\ ∀ a,t.getMem a=s.getMem a)
 by_cases ce:i % 2=0
 · rw [if_pos ((and1_iff i (by om)).mpr ce)] at p1
   exact done s1 4 4 (by om) t1 p1 (by unfold zw54;rw [if_pos ce]) a7 a31 g1 m1
 · rw [if_neg (fun h => ce ((and1_iff i (by om)).mp h))] at p1
   obtain ⟨s2,t2,p2,k2,m2⟩:=qB s1 p1
   rw [g1 _ (by dc),g1 _ (by dc),hA.1,e.s7,BVN (by om)] at p2
   rw [show (206#64:Word).toNat=206 from rfl] at p2
   have g12:RegsPreserved [.x7,.x28,.x31] s s2:=fun r hr => (k2 r).trans (g1 r hr)
   have m12:∀ a,s2.getMem a=s.getMem a:=fun a => (m2 a).trans (m1 a)
   by_cases cb:206 ≤ i
   · rw [if_pos (by om)] at p2
     exact done s2 5 5 (by om) (t1.trans t2) p2 (by unfold zw54 s54Mod;rw [if_neg ce,if_neg (by om)])
      ((k2 _).trans a7) ((k2 _).trans a31) g12 m12
   · rw [if_neg (by om)] at p2
     have x9:s2.getReg .x9=W64 ((s54T nds).row i):=(g12 _ (by dc)).trans hA.2
     have r3:=rowW54 e (k:=3) (by om) i2.2 (by om)
     have v3:=row_ok (nds:=nds) (k:=3) (by om) i2.2 (by om)
     have rb:=rowB nds (i:=i) (by om) i2.2
     rw [← ad8,← x9] at r3 v3
     rw [← m12] at r3
     have hal:(s2.getReg .x9).toNat % 8=0:=by
      rw [x9,tn (by om)];unfold Tab.row;simp only [s54T,KG_SP69];om
     obtain ⟨s3,t3,p3,a7',a31',g3,m3⟩:=qC s2 p2 hal v3 (by
      rw [x9,ad8]
      have hr:(W64 ((s54T nds).row i+24)).toNat=(s54T nds).row i+24:=tn (by om)
      have hrow:(s54T nds).row i=16776496+64*i.log2:=rfl
      refine safeAccessValid_of_nat _ _ (by rw [hr];om) (by rw [hr,hrow];om) ?_
      unfold SafeWord;rw [hr];right;unfold VM_HI;simp only [S54_TAB_HI] at rb;om)
     obtain ⟨hm1,-,-,hm20,hw3⟩:=s54_mod_ok nds hi
     have w3:=hw3 (by om)
     rw [w_ne6 nds (by dc)] at w3
     have hz:zw54 i=s54Mod i:=by unfold zw54;rw [if_neg ce]
     have hlog:i.log2 < 8:=(Nat.log2_lt (by om)).mpr (by om)
     have hp:=pow64_mod i.log2 hlog
     have hmm:s54Mod i=mMod 3 i.log2:=by unfold s54Mod;rw [if_pos (by om)]
     rw [← hmm] at hp
     rw [r3,w3] at a7' a31'
     refine ⟨s3,4+1+3,_,le_rfl,(t1.trans t2).trans t3,p3,?_,⟨if s54Mod i=36 then 16 else 0,?_,Or.inr ?_,
      fun h => ?_,fun _ => ?_⟩,g12.trans g3 (fun _ h => h) (by dc),fun a => (m3 a).trans (m12 a)⟩
     · rw [a7',hz,BVN (by split_ifs <;> om)]
       rw [show (s54Mod i+if s54Mod i=36 then 16*2 ^ 32 else 0) % 2 ^ 32=s54Mod i by split_ifs <;> om]
       rw [show s54Mod i=(s54Mod i - 1)+1 by om,wk_sub_one54];congr 1
     · rw [hz];split_ifs with h <;> om
     · rw [a31',hz];congr 1;split_ifs <;> om
     · rw [a31'] at h
       have:=congrArg BitVec.toNat h
       rw [BVN (by split_ifs <;> om)] at this
       simp at this;om
     · rw [hz,hp]
theorem SEnv.frameB {nds:List (List Node)} {s t:MachineState} (h:SEnv nds s)
    (hr:∀ r ∈ envRegs,t.getReg r=s.getReg r)
    (hm:∀ a,a < MEMORY_BYTES -> (0x1000 ≤ a /\ a < 0x1040 \/ 0x70000 ≤ a /\ a < 511488 /\ a % 128 ≠ 0 \/ 0xfffd30 ≤ a) ->
     t.getMem (W64 a)=s.getMem (W64 a)):SEnv nds t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 refine ⟨(hr _ (by dc)).trans h.sp,(hr _ (by dc)).trans h.gp,(hr _ (by dc)).trans h.s2,
  (hr _ (by dc)).trans h.s3,(hr _ (by dc)).trans h.s4,(hr _ (by dc)).trans h.s5,
  (hr _ (by dc)).trans h.s6,(hr _ (by dc)).trans h.s7,fun i hi => ?_,
  TipStaged128.frame h.stg fun a a1 a2 a3 => hm a (by om) (Or.inr (Or.inl ⟨a1,a2,a3⟩)),
  (hm 0x1008 (by om) (Or.inl ⟨by om,by omega⟩)).trans h.z8,
  (hm 0x1030 (by om) (Or.inl ⟨by om,by omega⟩)).trans h.z48,
  (hm 0x1038 (by om) (Or.inl ⟨by om,by omega⟩)).trans h.z56⟩
 have:=h.tab i hi
 rw [show (0xfffd30#64:Word)=W64 0xfffd30 from rfl,ad8] at this ⊢
 rw [hm _ (by om) (Or.inr (Or.inr (by om)))];exact this
theorem shl3 (n:Nat) (h:n < 2 ^ 60):W64 n <<< 3=W64 (8*n):=by
 apply BVE
 rw [BitVec.toNat_shiftLeft,BVN (by om),BVN (by om),Nat.shiftLeft_eq]
 om
set_option maxHeartbeats 1600000 in
theorem tail_spec54 {nds:List (List Node)} {i rd nF:Nat} {es:List PEnt} {out:List Nat} {s:MachineState}
    (hE:SEnv nds s) (hi:(s54T nds).Nd i) (hpc:s.pc=ad MB 217) (hA:AtN (s54T nds) s i) (hmk:MarkZ s)
    (r25:s.getReg .x25=W64 es.length) (r26:s.getReg .x26=W64 out.length)
    (hN:S54NodeL (s54T nds) s i rd es) (hnF:s.getMem (W64 (Tab.sa i+8))=W64 nF)
    (h1:rd ≤ nF) (h2:nF ≤ es.length) (harr:Arr s aES out) (h92:out.length ≤ 11264)
    (hlt:∀ j ∈ out,j < es.length) (hnd:out.Nodup) :
    ∃ t n c,n ≤ tail54 es.length out.length (zw54 i) /\ SafeSteps s54KgImage s n c t /\
     S54PostB nds i (·=i) s t rd es nF (loneP es out):=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hVH:VM_HI=0xfc0000:=rfl
 have hES:aES=0x130000:=rfl
 have hEH:S54_ENT_HI=0x58c000:=rfl
 have hTL:S54_TAB_LO=0x5b8000:=rfl
 have hTH:S54_TAB_HI=0xddf000:=rfl
 have hSP:S54_SP_F=0xfffca0:=rfl
 have hSA:MS_SA=0x146000:=rfl
 have hSB:MS_SB=0x58c000:=rfl
 have i2:2 ≤ i /\ i < 824:=hi
 obtain ⟨eF,e8,e0,eB⟩:=s54_eb_ok nds hi
 obtain ⟨uF,u8,u0,uB⟩:=s54_ub_ok nds hi
 obtain ⟨rm1,-,-,-⟩:=s54_room_le nds hi
 obtain ⟨z1,zA,z20⟩:=zw54_pos i nds hi
 have hr:=hN.room
 have rb:=rowB nds (i:=i) (by om) i2.2
 have hrow:(s54T nds).row i=16776496+64*i.log2:=rfl
 have hl:i.log2 < 10:=(Nat.log2_lt (by om)).mpr (by om)
 have hsa:Tab.sa i=0x110000+32*i:=rfl
 rw [w_ne6 nds (by dc),w_ne6 nds (by dc)] at eF
 rw [w_ne6 nds (by dc)] at uF
 obtain ⟨s1,t1,p1,ra1,g1,m1⟩:=bcall (k:=217) (w:=0x478000ef#32) (off:=1144#21) (tgt:=S54_PC_ms_twins)
  (by dc) (by dc) rfl (by dc) s hpc
 have x9:s1.getReg .x9=W64 ((s54T nds).row i):=(g1 _ (by dc)).trans hA.2
 have x8:s1.getReg .x8=W64 i:=(g1 _ (by dc)).trans hA.1
 have x2:s1.getReg .x2+120#64=W64 (S54_SP_F+120):=by rw [g1 _ (by dc),hE.sp,← ad8]
 have w0:s.getMem (W64 ((s54T nds).row i))=s54W i.log2 0:=rowW54 hE (k:=0) (by om) i2.2 (by om)
 have w1:s.getMem (W64 ((s54T nds).row i+8))=s54W i.log2 1:=rowW54 hE (k:=1) (by om) i2.2 (by om)
 have ebx:s1.getMem (s1.getReg .x9+8#64)*s1.getReg .x8+s1.getMem (s1.getReg .x9) =
     W64 ((s54T nds).eb i):=by
  rw [x9,x8,m1,m1,ad8,w0,w1,eF]
 have okr:∀ k < 8,safeAccessValid (W64 ((s54T nds).row i+8*k)) 8=true:=fun k hk =>
  row_ok (by om) i2.2 hk
 obtain ⟨s2,kT,cT,hkT,-,t2,p2,-,w2,g2,o2⟩:=s54_ms_twins_safe s1 p1 ((s54T nds).eb i) es.length (by om)
  (by rw [x2];exact ok_hi (by om) (by om) (by om)) (by rw [x2,tn (by om)];om)
  (by rw [x9];exact okr 0 (by om)) (by rw [x9,ad8];exact okr 1 (by om))
  (by rw [x9,x2];exact ne' (by om) (by om) (by om))
  (by rw [x9,x2,ad8];exact ne' (by om) (by om) (by om)) ebx ((g1 _ (by dc)).trans r25)
  (Tw.Geo.mk (by dc) (by dc) e8 (by om) (by om) (by om) (Or.inl (by om)) (Or.inl (by om))
   (Or.inr (by om)))
 rw [ra1] at p2
 rw [x2,tn (by om)] at o2
 simp only [m1] at w2
 have G2:RegsPreserved (.x1 :: leafClob) s s2:=fun r hr => (g2 r (fun h => hr (List.mem_cons_of_mem _ h))).trans
  (g1 r (fun h => hr (by rw [List.mem_singleton.mp h];exact List.mem_cons_self)))
 have lws:∀ j < es.length,Sr.lw s2 ((s54T nds).eb i) j % 2 ^ 48=Sr.lw s ((s54T nds).eb i) j % 2 ^ 48 /\
     (fld 48 s2 ((s54T nds).eb i) j=0 <-> ¬ Twin es j):=fun j hj => by
  have h3:=(w2 j hj).2.2
  have hu:=hN.us j hj
  have hlt:=(s.getMem (W64 ((s54T nds).eb i+24*j+16))).isLt
  have hd:Dup (keyAt s1 ((s54T nds).eb i)) es.length j <-> Twin es j:=bdup_iff (EntsAt.congr (fun a _ _ => m1 _) hN.ents) hj
  unfold fld Sr.lw at hu ⊢
  rw [h3]
  by_cases c:Twin es j
  · rw [if_pos (hd.mpr c),BitVec.toNat_or,show Tw.tbit.toNat=2 ^ 48 from rfl,bor48 (by rcases hu with h | h <;> om)]
    refine ⟨by om,⟨fun h => by om,fun h => absurd c h⟩⟩
  · rw [if_neg (fun h => c (hd.mp h))]
    refine ⟨rfl,fun _ => c,fun _ => ?_⟩
    rcases hu with h | h
    · exact h
    · exact absurd h.2 c
 have ents2:EntsAt s2 ((s54T nds).eb i) es:=fun j hj => by
  obtain ⟨⟨a0,a1,a2⟩,a3,a4⟩:=hN.ents j hj
  exact ⟨⟨(w2 j hj).1.trans a0,(w2 j hj).2.1.trans a1,a2⟩,by have:=(lws j hj).1;unfold Sr.lw at this a3 ⊢;om,a4⟩
 have O2:∀ a,a < MEMORY_BYTES -> (a < S54_SP_F+120 \/ S54_SP_F+128 ≤ a) -> (a < 0x146000 \/ 0x146000+8*es.length ≤ a) ->
     (a < 0x58c000 \/ 0x58c000+8*es.length ≤ a) -> (a < (s54T nds).eb i \/ (s54T nds).eb i+24*es.length ≤ a) ->
     s2.getMem (W64 a)=s.getMem (W64 a):=fun a ha b1 b2 b3 b4 => by
  rw [bOut o2 ha (by simp only [List.forall_mem_cons,hSA,hSB];exact ⟨b1,b2,b3,b4,fun _ h => absurd h List.not_mem_nil⟩),m1]
 obtain ⟨s3,t3,p3,ra3,g3,m3⟩:=bcall (k:=218) (w:=0x28c000ef#32) (off:=652#21) (tgt:=S54_PC_ms_base)
  (by dc) (by dc) rfl (by dc) s2 p2
 have x9':s3.getReg .x9=W64 ((s54T nds).row i):=(g3 _ (by dc)).trans ((G2 _ (by dc)).trans hA.2)
 have rowS3:∀ k < 8,s3.getMem (W64 ((s54T nds).row i+8*k))=s.getMem (W64 ((s54T nds).row i+8*k)) :=
  fun k hk => (m3 _).trans (O2 _ (by om) (by om) (by om) (by om) (by om))
 obtain ⟨s4,t4,p4,x13,g4,m4⟩:=s54_ms_base_safe s3 p3 (by rw [x9'];exact okr 0 (by om))
  (by rw [x9',ad8];exact okr 1 (by om))
 rw [ra3] at p4
 rw [x9',ad8,show (s54T nds).row i+8=(s54T nds).row i+8*1 from rfl,rowS3 1 (by om),
  show W64 ((s54T nds).row i)=W64 ((s54T nds).row i+8*0) from rfl,rowS3 0 (by om),
  (g3 _ (by dc)).trans ((G2 _ (by dc)).trans hA.1)] at x13
 have x13':s4.getReg .x13=W64 ((s54T nds).eb i):=by rw [x13,← eF,← w0,← w1];rfl
 have G4:RegsPreserved (.x1 :: leafClob) s s4:=(G2.trans g3 (fun _ h => h) (by dc)).trans g4 (fun _ h => h) (by dc)
 have M4:∀ a,s4.getMem a=s2.getMem a:=fun a => (m4 a).trans (m3 a)
 have E4:SEnv nds s4:=hE.frameB (fun r hr => G4 r (by revert r;dc)) fun a ha h => by
  rw [M4,O2 a ha (by om) (by om) (by om) (by om)]
 have A4:AtN (s54T nds) s4 i:=⟨(G4 _ (by dc)).trans hA.1,(G4 _ (by dc)).trans hA.2⟩
 obtain ⟨s5,n5,c5,hn5,t5,p5,x7,⟨kk,hkk,q31⟩,g5,m5⟩:=mask54 E4 hi A4 p4
 have rowS5:∀ k < 8,s5.getMem (W64 ((s54T nds).row i+8*k))=s.getMem (W64 ((s54T nds).row i+8*k)) :=
  fun k hk => by rw [m5,m4];exact rowS3 k hk
 have x9'':s5.getReg .x9=W64 ((s54T nds).row i):=(g5 _ (by dc)).trans A4.2
 obtain ⟨s6,t6,p6,y5,y6,y15,g6,m6⟩:=qD s5 p5 (by rw [x9'',ad8];exact okr 5 (by om))
  (by rw [x9'',ad8];exact okr 7 (by om))
 have r5:=rowW54 hE (k:=5) (by om) i2.2 (by om)
 have r7:=rowW54 hE (k:=7) (by om) i2.2 (by om)
 rw [← rowS5 5 (by om)] at r5
 rw [← rowS5 7 (by om)] at r7
 have sh5:(s54W i.log2 5).toNat % 64=s54Sh i:=NML (s54_nodeRow hi).1.sh_hi
 have eub:s5.getReg .x8 <<< ((s5.getMem (s5.getReg .x9+40#64)).toNat % 64)+s5.getMem (s5.getReg .x9+56#64) =
     W64 ((s54T nds).ub i):=by
  rw [x9'',ad8,ad8,show (40:Nat)=8*5 from rfl,show (56:Nat)=8*7 from rfl,r5,r7,sh5,
   (g5 _ (by dc)).trans A4.1,← uF]
 rw [eub] at y5 y6
 rw [x7,shl3 _ (by om),ad8] at y6
 rw [x9'',ad8,show (56:Nat)=8*7 from rfl,r7] at y15
 obtain ⟨s7,t7,p7,g7,z7,o7⟩:=zloop (zw54 i) s6 ((s54T nds).ub i) p6 y5
  (by rw [y6];congr 1;om) u8 z1 (by om)
 obtain ⟨s8,t8,p8,y11,y12,y14,g8,m8⟩:=qE s7 p7
 have G8:RegsPreserved (.x1 :: leafClob) s s8 :=
  (((G4.trans g5 (fun _ h => h) (by dc)).trans g6 (fun _ h => h) (by dc)).trans g7 (fun _ h => h) (by dc)).trans
   g8 (fun _ h => h) (by dc)
 have O8:∀ a,a < MEMORY_BYTES -> (a < (s54T nds).ub i \/ (s54T nds).ub i+8*zw54 i ≤ a) ->
     s8.getMem (W64 a)=s2.getMem (W64 a):=fun a ha h => by
  rw [m8,bOut o7 ha (by simp only [List.forall_mem_cons];exact ⟨h,fun _ h => absurd h List.not_mem_nil⟩),m6,m5,M4]
 have E8:SEnv nds s8:=E4.frameB (fun r hr => by rw [G8 r (by revert r;dc),G4 r (by revert r;dc)])
  fun a ha h => by rw [O8 a ha (by om),M4]
 have C:UC54 nds i ((s54T nds).eb i) ((s54T nds).ub i) (zw54 i) es out s8:=by
  refine ⟨E8,hi,⟨(G8 _ (by dc)).trans hA.1,(G8 _ (by dc)).trans hA.2⟩,e8,e0,by om,u8,u0,by om,
   z1,z20,by om,fun j hj => ?_,h92,hlt,hnd,?_,?_,y14,?_,⟨kk,hkk,?_⟩⟩
  · rw [O8 _ (by om) (by om),O2 _ (by om) (by om) (by om) (by om) (by om)];exact harr j hj
  · rw [y12,g7 _ (by dc),g6 _ (by dc),g5 _ (by dc),G4 _ (by dc),r26,shl3 _ (by om),BitVec.add_comm,ad8]
  · rw [g8 _ (by dc),g7 _ (by dc),g6 _ (by dc),g5 _ (by dc)];exact x13'
  · rw [g8 _ (by dc),g7 _ (by dc),y15,← uF]
  · rw [g8 _ (by dc),g7 _ (by dc),g6 _ (by dc)];exact q31
 have I0:UI54 ((s54T nds).eb i) ((s54T nds).ub i) (zw54 i) es s8 s8 []:=by
  refine ⟨p8,by rw [y11];rfl,fun _ _ => rfl,fun j hj => ?_,fun j hj _ => ?_,fun x hx => ⟨?_,trivial⟩,
   fun _ _ => rfl,fun _ _ => rfl⟩
  · obtain ⟨⟨a0,a1,a2⟩,a3,a4⟩:=ents2 j hj
    refine ⟨⟨(O8 _ (by om) (by om)).trans a0,(O8 _ (by om) (by om)).trans a1,a2⟩,?_,a4⟩
    unfold Sr.lw;rw [O8 _ (by om) (by om)];exact a3
  · unfold fld Sr.lw;rw [O8 _ (by om) (by om)];exact (lws j hj).2
  · rw [m8,z7 x hx];simp [loneP,inResidue,hd1]
 obtain ⟨s9,n9,c9,hn9,t9,I9⟩:=use_loop54 C out [] s8 I0 rfl
 obtain ⟨t,t10,p10,k10,m10⟩:=qF s9 I9.pc
 rw [I9.x11,I9.regs .x12 (by dc),C.x12,if_pos (lt_irrefl _)] at p10
 have GT:RegsPreserved (.x1 :: leafClob) s t:=fun r hr => by
  rw [k10,I9.regs r (fun h => hr ((by decide:∀ x ∈ [Reg.x1,.x5,.x6,.x7,.x10,.x11,.x28,.x29,.x30],
   x ∈ Reg.x1 :: leafClob) r h)),G8 r hr]
 have keepW:∀ a:Word,(a.toNat < S54_SP_F+120 \/ S54_SP_F+128 ≤ a.toNat) ->
     (a.toNat < 0x146000 \/ 0x146000+8*es.length ≤ a.toNat) -> (a.toNat < 0x58c000 \/ 0x58c000+8*es.length ≤ a.toNat) ->
     (a.toNat < (s54T nds).eb i \/ (s54T nds).eb i+24*es.length ≤ a.toNat) ->
     (a.toNat < (s54T nds).ub i \/ (s54T nds).ub i+8*zw54 i ≤ a.toNat) -> t.getMem a=s.getMem a:=fun a b1 b2 b3 b4 b5 => by
  rw [m10,I9.fr a (by simp only [List.forall_mem_cons];exact ⟨b5,b4,fun _ h => absurd h List.not_mem_nil⟩),m8,
   o7 a (by simp only [List.forall_mem_cons];exact ⟨b5,fun _ h => absurd h List.not_mem_nil⟩),m6,m5,M4,
   o2 a (by simp only [List.forall_mem_cons,hSA,hSB];exact ⟨b1,b2,b3,b4,fun _ h => absurd h List.not_mem_nil⟩),m1]
 have keepT:∀ a,a < MEMORY_BYTES -> (a < S54_SP_F+120 \/ S54_SP_F+128 ≤ a) ->
     (a < 0x146000 \/ 0x146000+8*es.length ≤ a) -> (a < 0x58c000 \/ 0x58c000+8*es.length ≤ a) ->
     (a < (s54T nds).eb i \/ (s54T nds).eb i+24*es.length ≤ a) ->
     (a < (s54T nds).ub i \/ (s54T nds).ub i+8*zw54 i ≤ a) ->
     t.getMem (W64 a)=s.getMem (W64 a):=fun a ha b1 b2 b3 b4 b5 =>
  keepW _ (by rw [tn ha.le];exact b1) (by rw [tn ha.le];exact b2) (by rw [tn ha.le];exact b3) (by rw [tn ha.le];exact b4)
   (by rw [tn ha.le];exact b5)
 have f32T:∀ j < es.length,fld 32 t ((s54T nds).eb i) j=fld 32 s ((s54T nds).eb i) j:=fun j hj => by
  have e1:fld 32 t ((s54T nds).eb i) j=fld 32 s9 ((s54T nds).eb i) j:=by unfold fld Sr.lw;rw [m10]
  have e2:fld 32 s8 ((s54T nds).eb i) j=fld 32 s2 ((s54T nds).eb i) j:=by
   unfold fld Sr.lw;rw [O8 _ (by om) (by om)]
  have:=(lws j hj).1
  rw [e1,I9.f32 j hj,e2];unfold fld Sr.lw at this ⊢;om
 have hmk':MarkZ t:=fun j hj => by
  have hmkv:aMK=0x124000:=rfl
  rw [keepT _ (by om) (by om) (by om) (by om) (by om) (by om)];exact hmk j hj
 refine ⟨t,1+kT+1+5+n5+6+3*zw54 i+4+n9+1,_,?_,
  ((((((((t1.trans t2).trans t3).trans t4).trans t5).trans t6).trans t7).trans t8).trans t9).trans t10,?_⟩
 · unfold tail54;om
 refine ⟨hE.frameB (fun r hr => GT r (by revert r;dc)) fun a ha h => keepT a ha (by om) (by om) (by om)
     (by om) (by om),fun r hr => GT r fun h => hr ((by decide:∀ x ∈ Reg.x1 :: leafClob,x ∈ allClob) r h),
  fun a ha => ?_,fun a ha h3 h4 h5 h6 => ?_,p10,⟨(GT _ (by dc)).trans hA.1,(GT _ (by dc)).trans hA.2⟩,hmk',?_⟩
 ·
  have a0:=ha (0x1000,0x1060) (by simp)
  have a1:=ha (0x110000,S54_TAB_HI) (by simp)
  have a2:=ha ((s54T nds).F+112,(s54T nds).F+144) (by simp)
  have hF:(s54T nds).F=S54_SP_F:=rfl
  rw [hF] at a2
  dsimp only at a0 a1 a2
  exact keepW a (by om) (by om) (by om) (by om) (by om)
 ·
  have o:=h6 i (by om) (by rw [s54T_tip0];om) rfl
  have o1:¬ ((s54T nds).eb i ≤ a /\ a < (s54T nds).eb i+24*(s54T nds).room i):=fun x => o (Or.inr ⟨hi,Or.inl x⟩)
  have o2:¬ ((s54T nds).ub i ≤ a /\ a < (s54T nds).ub i+8*s54Alloc i):=fun x => o (Or.inr ⟨hi,Or.inr (Or.inr x)⟩)
  have hF:(s54T nds).F=S54_SP_F:=rfl
  unfold Scr at h3;rw [hF] at h3
  exact keepT _ ha (by om) (by om) (by om) (by om) (by om)
 · have saT:∀ x < 16,t.getMem (W64 (Tab.sa i+x))=s.getMem (W64 (Tab.sa i+x)) :=
    fun x hx => keepT _ (by om) (by om) (by om) (by om) (by om) (by om)
   refine ⟨(saT 0 (by om)).trans hN.cnt,(saT 8 (by om)).trans hnF,hr,h1,h2,
    EntsAt.congr (fun a _ _ => m10 _) I9.ents,fun j hj => hlt j (List.mem_of_mem_filter hj),hnd.filter _,?_,
    fun _ j hj hj' => (f32T j hj).trans (hN.nx j hj hj'),fun h4 x hx => ⟨?_,?_⟩⟩
   · have bkT:S54Bkts 48 t ((s54T nds).ub i) ((s54T nds).eb i) (zw54 i) es (loneP es out):=fun x hx =>
      ⟨(m10 _).trans (I9.bk x hx).1,Chain.congr (fun k _ => by unfold fld Sr.lw;rw [m10]) (I9.bk x hx).2⟩
     unfold S54UseB
     by_cases ce:i % 2=0
     · rw [if_pos ce]
       have hz:zw54 i=1:=by unfold zw54;rw [if_pos ce]
       rw [hz] at bkT
       have:=bkT 0 (by dc)
       rwa [inResidue_one,Nat.mul_zero,Nat.add_zero] at this
     · rw [if_neg ce]
       have hz:zw54 i=(s54T nds).bt i:=by unfold zw54;rw [if_neg ce];rfl
       rw [hz] at bkT;exact bkT
   · have hlu:=(s54_lu_ok nds hi).1 h4
     have:=(s54_lb_ok nds hi).2.2
     have hb:=(s54_mod_ok nds hi).2.1
     have hbt:(s54T nds).bt i=s54Mod i:=rfl
     rw [hbt] at hx
     rw [keepT _ (by om) (by om) (by om) (by om) (by om) (by om)]
     exact (hN.bk x (by rw [hbt];exact hx)).1
   · exact Chain.congr (fun k hk => f32T k (lt_of_lt_of_le (List.mem_range.mp (List.mem_of_mem_filter hk)) (h1.trans h2)))
      (hN.bk x hx).2
shrincs_block nP:=rawRun {} ((CODE_ms_search.drop 85).take 3) 0x1000#64 3
shrincs_block nL:=rawRun {} ((CODE_ms_search.drop 88).take 1) 0x1000#64 1
shrincs_block nJ:=rawRun {} ((CODE_ms_search.drop 91).take 1) 0x1000#64 1
shrincs_block nS:=rawRun {} ((CODE_ms_search.drop 92).take 3) 0x1000#64 3
shrincs_block nW:=rawRun {} ((CODE_ms_search.drop 95).take 4) 0x1000#64 4
shrincs_block nX:=rawRun {} ((CODE_ms_search.drop 99).take 1) 0x1000#64 1
theorem pN (s:MachineState) (hpc:s.pc=ad MB 85) (hv:BOK (s.getReg .x22+s.getReg .x8 <<< 5)) :
    ∃ t,SafeSteps s54KgImage s 3 3 t /\ t.pc=ad MB 88 /\ t.getReg .x24=s.getReg .x22+s.getReg .x8 <<< 5 /\
     t.getReg .x25=s.getMem (s.getReg .x22+s.getReg .x8 <<< 5) /\ RegsPreserved [.x5,.x24,.x25] s t /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,symRun_safe_reloc nP rfl (CodeAt.sub codeAt_ms_search 85 3 (by dc)) s hpc ?_,?_,(rfl),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
 · simp only [Result.obligsSafe,nP.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BVZ];exact hv
 · rw [SPC];dsimp only [nP.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
 · simp only [SGR,nP.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,BVZ];rfl
theorem lN (s:MachineState) (hpc:s.pc=ad MB 88) :
    ∃ t,SafeSteps s54KgImage s 1 1 t /\ t.pc=ad MB (if ¬ (s.getReg .x25).toNat < (s.getReg .x21).toNat then 92 else 89) /\
     (∀ r,t.getReg r=s.getReg r) /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,symRun_safe_reloc nL rfl (CodeAt.sub codeAt_ms_search 88 1 (by dc)) s hpc (by trivial),?_,
  fun r => SymState.regsPreserved (clob:=[]) rfl s _ r (by simp),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [nL.res,E.eval,BinOp.eval,CmpOp.eval];exact pcT (cV _ _) rfl rfl
theorem jN (s:MachineState) (hpc:s.pc=ad MB 91) :
    ∃ t,SafeSteps s54KgImage s 1 1 t /\ t.pc=ad MB 88 /\ (∀ r,t.getReg r=s.getReg r) /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,symRun_safe_reloc nJ rfl (CodeAt.sub codeAt_ms_search 91 1 (by dc)) s hpc (by trivial),?_,
  fun r => SymState.regsPreserved (clob:=[]) rfl s _ r (by simp),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [nJ.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
theorem xN (s:MachineState) (hpc:s.pc=ad MB 99) :
    ∃ t,SafeSteps s54KgImage s 1 1 t /\ t.pc=ad MB 217 /\ (∀ r,t.getReg r=s.getReg r) /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,symRun_safe_reloc nX rfl (CodeAt.sub codeAt_ms_search 99 1 (by dc)) s hpc (by trivial),?_,
  fun r => SymState.regsPreserved (clob:=[]) rfl s _ r (by simp),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [nX.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
theorem sN (s:MachineState) (hpc:s.pc=ad MB 92) (hv:BOK (s.getReg .x24+8#64)) :
    ∃ t,SafeSteps s54KgImage s 3 3 t /\ t.pc=ad MB 95 /\ t.getReg .x5=1245184#64 /\ t.getReg .x26=0#64 /\
     RegsPreserved [.x5,.x26] s t /\ ∀ a,t.getMem a=if a=s.getReg .x24+8#64 then s.getReg .x25 else s.getMem a:=by
 refine ⟨_,symRun_safe_reloc nS rfl (CodeAt.sub codeAt_ms_search 92 3 (by dc)) s hpc ?_,?_,(rfl),(rfl),
  SymState.regsPreserved rfl s _,fun a => ?_⟩
 · simp only [Result.obligsSafe,nS.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BVZ];exact hv
 · rw [SPC];dsimp only [nS.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
 · simp only [SGM,nS.res,memEval,Addr.eval,E.eval,BVZ]
   by_cases h:a=s.getReg .x24+8#64 <;> simp [h]
theorem wN (s:MachineState) (hpc:s.pc=ad MB 95) (hv:BOK (s.getReg .x5)) :
    ∃ t,SafeSteps s54KgImage s 4 4 t /\
     t.pc=ad MB (if (s.getReg .x26+1#64).toNat < (s.getReg .x25).toNat then 95 else 99) /\
     t.getReg .x5=s.getReg .x5+8#64 /\ t.getReg .x26=s.getReg .x26+1#64 /\ RegsPreserved [.x5,.x26] s t /\
     ∀ a,t.getMem a=if a=s.getReg .x5 then s.getReg .x26 else s.getMem a:=by
 refine ⟨_,symRun_safe_reloc nW rfl (CodeAt.sub codeAt_ms_search 95 4 (by dc)) s hpc ?_,?_,(rfl),(rfl),
  SymState.regsPreserved rfl s _,fun a => ?_⟩
 · simp only [Result.obligsSafe,nW.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BVZ];exact hv
 · rw [SPC];dsimp only [nW.res,E.eval,BinOp.eval,CmpOp.eval];exact pcT (cU _ _) rfl rfl
 · simp only [SGM,nW.res,memEval,Addr.eval,E.eval,BVZ]
theorem fillN:∀ (m k n:Nat) (s:MachineState),m+k=n -> k < n -> n ≤ 11264 -> s.pc=ad MB 95 ->
    s.getReg .x5=W64 (aES+8*k) -> s.getReg .x26=W64 k -> s.getReg .x25=W64 n ->
    ∃ t,SafeSteps s54KgImage s (4*m) (4*m) t /\ t.pc=ad MB 99 /\ t.getReg .x26=W64 n /\
     RegsPreserved [.x5,.x26] s t /\ (∀ j,k ≤ j -> j < n -> t.getMem (W64 (aES+8*j))=W64 j) /\
     MemEqOutside [(aES+8*k,aES+8*n)] s t
 | 0,_,_,_,h,h',_,_,_,_,_ => absurd h' (by om)
 | m+1,k,n,s,hm,hk,hn,hpc,h5,h26,h25 => by
  have hES:aES=0x130000:=rfl
  have hM:MEMORY_BYTES=2 ^ 24:=rfl
  obtain ⟨t,run,pc,x5,x26,regs,mem⟩:=wN s hpc (by rw [h5];exact ok_lo (by om) (by unfold VM_LO;om))
  rw [h26,h25,ad8,BVN (by om),BVN (by om)] at pc
  rw [h5,ad8] at x5
  rw [h26,ad8] at x26
  have keep:∀ x,x < MEMORY_BYTES -> x ≠ aES+8*k -> t.getMem (W64 x)=s.getMem (W64 x) :=
   fun x hx hne => by rw [mem,h5,if_neg (ne' (by om) (by om) hne)]
  have z0:t.getMem (W64 (aES+8*k))=W64 k:=by rw [mem,h5,if_pos rfl,h26]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [if_neg (by om)] at pc
    refine ⟨t,run,pc,by rw [x26];congr 1;om,regs,fun j hj hj' => ?_,fun x hx => (mem x).trans ?_⟩
    · obtain rfl:j=k:=by om
      exact z0
    rw [if_neg]
    rintro rfl
    have:=hx _ List.mem_cons_self
    rw [h5,tn (by om)] at this;dsimp only at this;om
  · rw [if_pos (by om)] at pc
    obtain ⟨u,run2,pc2,x26',regs2,z2,o2⟩:=fillN m (k+1) n t (by om) (by om) hn pc
     (by rw [x5];congr 1) x26 ((regs .x25 (by dc)).trans h25)
    refine ⟨u,by have:=run.trans run2;rwa [show 4+4*m=4*(m+1) by ring] at this,pc2,x26',
     regs.trans regs2 (fun _ h => h) (fun _ h => h),fun j hj hj' => ?_,fun x hx => ?_⟩
    · rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · rw [o2 _ (fun r hr => by rw [List.mem_singleton.mp hr,tn (by om)];dsimp only;om),z0]
      · exact z2 j hj hj'
    · have a1:=hx _ List.mem_cons_self
      dsimp only at a1
      rw [o2 x (fun r hr => by rw [List.mem_singleton.mp hr];dsimp only;om),mem,if_neg]
      rintro rfl;rw [h5,tn (by om)] at a1;om
def tipW54 (i:Nat):Nat:=((s54T []).w i.log2 6+W64 i <<< 16+18446744073709551360#64).toNat
set_option maxRecDepth 100000 in
theorem tipW54_ok:∀ i < 824,412 ≤ i -> tipW54 i % 65536=256+3*4096 /\
    tipW54 i / 65536+(tipW54 i / 65536 - (i - 412))=TopE.physical 3 i /\ tipW54 i / 65536 < 2048:=by
 decide +kernel
theorem tip_q54 {nds:List (List Node)} {c:Ctx} {i k x:Nat} (hF:Fits (s54T nds) c (.tip 5) i k x)
    {n:Nat} (hn:n < 5) (a b:Node) :
    c.ask k x n a b=Scheme.Fold.wireFoldLeaf 3 0 (TopE.physical 3 i) n (nds.getD (TopE.physical 3 i) []):=by
 obtain ⟨f1,f2,-,-,f5⟩:=hF
 obtain ⟨-,l,tree,x',lf,hl,-,hx,h2,hw,hlf,-,-,hq⟩:=f5 n hn
 have e:=tipW54_ok i (by change i < 2*412 at f2;om) f1
 have ht:tipW54 i=256+l*4096+x'*65536:=by
  unfold tipW54;change ((s54T nds).w i.log2 6+_+_).toNat=_
  rw [hw,BVN (by om)]
 rw [ht] at e
 obtain rfl:l=3:=by om
 have hx':(256+3*4096+x'*65536) / 65536=x':=by om
 rw [hx'] at e
 have hlf':lf=TopE.physical 3 i:=by rw [hlf,← e.2.1];rfl
 subst hlf'
 rw [hq a b]
 unfold Scheme.Fold.wireFoldLeaf wireCircuit
 have h0:W64 tree=W64 0:=h2.symm
 simp only [h0]
 rfl
theorem inRes_app54 {m rd x:Nat} {es:List PEnt} {e:PEnt} (h:rd ≤ es.length) :
    inResidue m (es ++ [e]) (List.range rd) x=inResidue m es (List.range rd) x :=
 List.filter_congr fun k hk => by rw [List.getD_append _ _ _ _ (lt_of_lt_of_le (List.mem_range.mp hk) h)]
theorem twin_app54 {es:List PEnt} {e:PEnt} {j:Nat} (hj:j < es.length) (h:Twin es j):Twin (es ++ [e]) j:=by
 unfold Twin at *
 rw [List.getD_append _ _ _ _ hj,List.map_append,List.count_append];om
theorem app54 {nds:List (List Node)} {s:MachineState} {i rd:Nat} {es:List PEnt} {e:PEnt}
    (hpc:s.pc=S54_PC_ms_append) (hE:SEnv nds s) (hi:(s54T nds).Nd i) (hA:AtS (s54T nds) s i es.length)
    (hN:S54NodeL (s54T nds) s i rd es) (hlt:es.length < (s54T nds).room i)
    (r10:s.getReg .x10=nodeLo0 e.v) (r11:s.getReg .x11=nodeLo1 e.v) (hv:nodeHiBit e.v=0)
    (r12:s.getReg .x12=0#64) (l0:e.li=0) (l1:e.ri=0) :
    ∃ t,SafeSteps s54KgImage s 12 18 t /\ t.pc=s.getReg .x1 &&& ~~~1#64 /\ AtS (s54T nds) t i (es.length+1) /\
     S54NodeL (s54T nds) t i rd (es ++ [e]) /\ RegsPreserved [.x5,.x6,.x13,.x25] s t /\
     MemEqOutside [((s54T nds).eb i+24*es.length,(s54T nds).eb i+24*(es.length+1)),(Tab.sa i,Tab.sa i+8)] s t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hEH:S54_ENT_HI=0x58c000:=rfl
 have hTL:S54_TAB_LO=0x5b8000:=rfl
 have hTH:S54_TAB_HI=0xddf000:=rfl
 obtain ⟨⟨r8,r9⟩,r24,r25⟩:=hA
 obtain ⟨eb1,e8,e0,eB⟩:=s54_eb_ok nds hi
 obtain ⟨-,l8,lL,lH⟩:=s54_lb_ok nds hi
 have mle:=(s54_mod_ok nds hi).2.1
 have i2:2 ≤ i /\ i < 824:=hi
 have hs:Tab.sa i=0x110000+32*i:=rfl
 have w0:=rowW54 hE (i:=i) (k:=0) (by om) i2.2 (by om)
 have w1:=rowW54 hE (i:=i) (k:=1) (by om) i2.2 (by om)
 have v0:=row_ok (nds:=nds) (i:=i) (k:=0) (by om) i2.2 (by om)
 have v1:=row_ok (nds:=nds) (i:=i) (k:=1) (by om) i2.2 (by om)
 rw [Nat.mul_zero,Nat.add_zero,← r9] at v0 w0
 rw [Nat.mul_one,← ad8,← r9] at v1 w1
 generalize hn:es.length=n at *
 obtain ⟨u,run,pc,-,x25,mv0,mv1,mw,m0,g,hO⟩:=s54_ms_append_safe s hpc ((s54T nds).eb i) (Tab.sa i) n hE.s2
  (by rw [w0,w1,r8,← w_ne6 nds (d:=i.log2) (j:=1) (by om),← w_ne6 nds (d:=i.log2) (j:=0) (by om)];exact eb1) r24 r25 e8 (by om) (by om) (by om) (by om) v0 v1
 have q1:Eqr s u ((s54T nds).eb i) ((s54T nds).eb i+24*n):=Eqr.of_out hO (by om) (by simp;om)
 have q2:Eqr s u ((s54T nds).lb i) ((s54T nds).lb i+8*(s54T nds).bt i) :=
  Eqr.of_out hO (by change _+8*s54Mod i ≤ _;om) (by
   have:(s54T nds).bt i=s54Mod i:=rfl
   simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,this];om)
 have lwn:Sr.lw u ((s54T nds).eb i) n=0:=by unfold Sr.lw;rw [mw,r12];rfl
 have gl:∀ j < n,(es ++ [e]).getD j default=es.getD j default:=fun j hj => List.getD_append _ _ _ _ (by om)
 have gn:(es ++ [e]).getD n default=e:=by rw [List.getD_append_right _ _ _ _ (by om),hn,Nat.sub_self];rfl
 have ll:(es ++ [e]).length=n+1:=by rw [List.length_append,hn];rfl
 refine ⟨u,run,pc,⟨⟨(g _ (by dc)).trans r8,(g _ (by dc)).trans r9⟩,(g _ (by dc)).trans r24,x25⟩,?_,g,hO⟩
 refine ⟨by rw [m0,ll],by rw [ll];om,by have:=hN.le;rw [ll];om,fun j hj => ?_,fun j hj hr => ?_,fun j hj => ?_,?_⟩
 · by_cases c:j < n
   · rw [gl j c];exact EntAt.congr q1 (by om) (hN.ents j (by om))
   · obtain rfl:j=n:=by rw [ll] at hj;om
     rw [gn]
     exact ⟨⟨mv0.trans r10,mv1.trans r11,hv⟩,by rw [lwn,l0,l1];rfl,by om,by omega⟩
 · by_cases c:j < n
   · rw [fld_congr q1 c];exact hN.nx j (by om) hr
   · obtain rfl:j=n:=by rw [ll] at hj;om
     unfold fld;rw [lwn];rfl
 · by_cases c:j < n
   · rw [fld_congr q1 c]
     rcases hN.us j (by om) with k | ⟨k,k'⟩
     · exact Or.inl k
     · exact Or.inr ⟨k,twin_app54 (by om) k'⟩
   · obtain rfl:j=n:=by rw [ll] at hj;om
     left;unfold fld;rw [lwn];rfl
 · intro x hx
   rw [inRes_app54 (by have:=hN.le;rw [hn];om)]
   exact (hN.bk.congr q1 q2 fun k hk => lt_of_lt_of_le (List.mem_range.mp hk) (by have:=hN.le;rw [← hn] at *;om)) x hx
theorem SEnv.stgB {nds:List (List Node)} {s t:MachineState} (h:SEnv nds s)
    (hr:∀ r ∈ envRegs,t.getReg r=s.getReg r)
    (hm:∀ a,a < MEMORY_BYTES -> (0x1000 ≤ a /\ a < 0x1040 \/ 0xfffd30 ≤ a) ->
     t.getMem (W64 a)=s.getMem (W64 a)) (hs:TipStaged128 t nds):SEnv nds t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 refine ⟨(hr _ (by dc)).trans h.sp,(hr _ (by dc)).trans h.gp,(hr _ (by dc)).trans h.s2,
  (hr _ (by dc)).trans h.s3,(hr _ (by dc)).trans h.s4,(hr _ (by dc)).trans h.s5,
  (hr _ (by dc)).trans h.s6,(hr _ (by dc)).trans h.s7,fun i hi => ?_,hs,
  (hm 0x1008 (by om) (Or.inl ⟨by om,by omega⟩)).trans h.z8,
  (hm 0x1030 (by om) (Or.inl ⟨by om,by omega⟩)).trans h.z48,
  (hm 0x1038 (by om) (Or.inl ⟨by om,by omega⟩)).trans h.z56⟩
 have:=h.tab i hi
 rw [show (0xfffd30#64:Word)=W64 0xfffd30 from rfl,ad8] at this ⊢
 rw [hm _ (by om) (Or.inr (by om))];exact this
theorem tipE54 {c:Ctx} (plain:Signer.Plain c) {nds:List (List Node)} {i k x m:Nat} {es:List PEnt}
    (hF:Fits (s54T nds) c (.tip 5) i k x) (h:es.length < 5) :
    tipsP c k x (m+1) es=hQuery (Scheme.Fold.wireFoldLeaf 3 0 (TopE.physical 3 i) es.length
     (nds.getD (TopE.physical 3 i) [])) >>= fun a => tipsP c k x m (es ++ [⟨merkleNodeOf a,0,0,0⟩]):=by
 have p:∀ k i a,c.finish k i a=pure (merkleNodeOf a,0):=plain
 rw [tipsP.eq_2]
 simp only [tipP,bind_assoc,pure_bind,p,tip_q54 hF h]
structure NI54 (nds:List (List Node)) (i rd:Nat) (s u:MachineState) (es:List PEnt):Prop where
 env:SEnv nds u
 at_:AtS (s54T nds) u i es.length
 node:S54NodeL (s54T nds) u i rd es
 mark:MarkZ u
 regs:RegsPreserved allClob s u
 mem:MemEqOutside (S54Wr (s54T nds)) s u
 chg:S54ChgN (s54T nds) (·=i) s u
theorem NI54.trans {nds:List (List Node)} {i rd:Nat} {s t u:MachineState} {es es':List PEnt}
    (h:NI54 nds i rd s t es) (h':NI54 nds i rd t u es'):NI54 nds i rd s u es' :=
 ⟨h'.env,h'.at_,h'.node,h'.mark,h.regs.trans h'.regs (fun _ h => h) (fun _ h => h),
  fun a ha => (h'.mem a ha).trans (h.mem a ha),S54ChgN.trans' h.chg h'.chg (fun _ h => h) (fun _ h => h)⟩
def nP54 (nds:List (List Node)) (i rd:Nat) (s:MachineState) (m:Nat):MachineState -> List PEnt -> Nat -> Nat -> Prop :=
 fun u es' _ n => n=m /\ es'.length=5 /\ u.pc=ad MB 92 /\ NI54 nds i rd s u es'
set_option maxHeartbeats 3200000 in
theorem nonce54 {c:Ctx} (plain:Signer.Plain c) {nds:List (List Node)} {i k x rd m:Nat}
    (hF:Fits (s54T nds) c (.tip 5) i k x) (hi:(s54T nds).Nd i) (es:List PEnt) (s:MachineState)
    (hl:es.length < 5) (hpc:s.pc=ad MB 88) (hE:SEnv nds s) (hA:AtS (s54T nds) s i es.length)
    (hN:S54NodeL (s54T nds) s i rd es) (hmk:MarkZ s)
    (IH:∀ (u:MachineState) (e:PEnt),u.pc=ad MB 88 -> NI54 nds i rd s u (es ++ [e]) ->
     AmtS u (tipsP c k x m (es ++ [e])) (42*m+1) (nP54 nds i rd u m)) :
    AmtS s (tipsP c k x (m+1) es) (42*(m+1)+1) (nP54 nds i rd s (m+1)):=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hEH:S54_ENT_HI=0x58c000:=rfl
 have hTH:S54_TAB_HI=0xddf000:=rfl
 have hSP:S54_SP_F=0xfffca0:=rfl
 have hMK:aMK=0x124000:=rfl
 obtain ⟨f1,f2,-,-,-⟩:=id hF
 change 412 ≤ i at f1
 change i < 2*412 at f2
 have i2:2 ≤ i /\ i < 824:=hi
 obtain ⟨eF,e8,e0,eB⟩:=s54_eb_ok nds hi
 have hs:Tab.sa i=0x110000+32*i:=rfl
 have hroom:(s54T nds).room i=5:=by simp [Tab.room,s54T,show ¬ i < 412 by om]
 set n:=es.length with hn_def
 set lf:=TopE.physical 3 i with hlf
 have lf_lt:lf < 412:=by
  rw [hlf];unfold TopE.physical;change (if i < 512 then 312+(i - 412) else i - 512) < 412;split <;> om
 obtain ⟨s1,t1,p1,g1,m1⟩:=lN s hpc
 rw [hA.2.2,hE.s5,BVN (by om),BVN (by om),if_neg (by om)] at p1
 obtain ⟨s2,t2,p2,ra2,g2,m2⟩:=bcall (k:=89) (w:=0x4fc000ef#32) (off:=1276#21) (tgt:=S54_PC_ms_htip)
  (by dc) (by dc) rfl (by dc) s1 p1
 have k2:∀ r,r ≠ .x1 -> s2.getReg r=s.getReg r:=fun r hr => (g2 r (by simp [hr])).trans (g1 r)
 have M2:∀ a,s2.getMem a=s.getMem a:=fun a => (m2 a).trans (m1 a)
 have H:=s54_ms_htip_safe s2 p2 nds i n f1 (by om) (by om) ((k2 _ (by dc)).trans hE.gp)
  ((k2 _ (by dc)).trans hA.1.1) ((k2 _ (by dc)).trans hA.2.2) (hE.stg.frame fun a _ _ _ => M2 _)
 dsimp only at H
 rw [tipE54 plain hF hl]
 have H':=AmtS.of_run (k1:=26) (n:=1) (Q:=fun t a _ bl => bl=1 /\ t.pc=ad MB 90 /\
     t.getReg .x10=nodeLo0 (merkleNodeOf a) /\ t.getReg .x11=nodeLo1 (merkleNodeOf a) /\ t.getReg .x12=0#64 /\
     TipStaged128 t nds /\ RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12] s2 t /\
     MemEqOutside [(0x70000+128*lf,0x70000+128*lf+8),(0x1040,0x1060)] s2 t) H le_rfl
  (fun t a c ⟨h1,h2,h3,h4,h5,h6,h7,_,_,h10,_⟩ _ => ⟨h10,rfl,by rw [h1,ra2],h2,h3,h4,h5,h6,h7⟩)
 refine (AmtS.steps (k1:=2) (K:=42*m+41) (t1.trans t2) (by om) (AmtS.bind H' (by om) ?_)).mono (by om)
  fun _ _ _ _ _ h => h
 rintro s3 a k3 n3 hk3 ⟨hb3,q3,v10,v11,v12,stg3,g3,o3⟩
 obtain ⟨s4,t4,p4,ra4,g4,m4⟩:=bcall (k:=90) (w:=0x58c000ef#32) (off:=1420#21) (tgt:=S54_PC_ms_append)
  (by dc) (by dc) rfl (by dc) s3 q3
 have k4:∀ r,r ∉ [.x1,.x5,.x6,.x7,.x10,.x11,.x12] -> s4.getReg r=s.getReg r:=fun r hr => by
  rw [g4 r (fun h => hr (by simp_all)),g3 r (fun h => hr (by simp_all)),k2 r (fun h => hr (by simp_all))]
 have O4:∀ a:Word,(a.toNat < 0x70000+128*lf \/ 0x70000+128*lf+8 ≤ a.toNat) ->
     (a.toNat < 0x1040 \/ 0x1060 ≤ a.toNat) -> s4.getMem a=s.getMem a:=fun a h1 h2 => by
  rw [m4,o3 a (by simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq];exact ⟨h1,h2⟩),M2]
 have E4:SEnv nds s4:=SEnv.stgB hE (fun r hr => k4 r (by revert r;dc))
  (fun a ha h => O4 _ (by rw [tn ha.le];om) (by rw [tn ha.le];om))
  (stg3.frame fun a _ _ _ => m4 _)
 have A4:AtS (s54T nds) s4 i n :=
  ⟨⟨(k4 _ (by dc)).trans hA.1.1,(k4 _ (by dc)).trans hA.1.2⟩,(k4 _ (by dc)).trans hA.2.1,
   (k4 _ (by dc)).trans hA.2.2⟩
 have N4:S54NodeL (s54T nds) s4 i rd es:=S54NodeL.frameZ hi (fun a ha => by
  have:=s54Own_range nds i2.2 ha
  exact O4 _ (by rw [tn (by om)];om) (by rw [tn (by om)];om)) hN
 obtain ⟨s5,t5,p5,A5,N5,g5,o5⟩:=app54 (e:=⟨merkleNodeOf a,0,0,0⟩) p4 E4 hi A4 N4 (by om)
  ((g4 _ (by dc)).trans v10) ((g4 _ (by dc)).trans v11) (merkle_hiBit_zero (inMerkle_merkleNodeOf a))
  ((g4 _ (by dc)).trans v12) rfl rfl
 rw [ra4] at p5
 obtain ⟨s6,t6,p6,g6,m6⟩:=jN s5 p5
 have far:∀ a:Word,(a.toNat < 0x70000+128*lf \/ 0x70000+128*lf+8 ≤ a.toNat) ->
     (a.toNat < 0x1040 \/ 0x1060 ≤ a.toNat) ->
     (a.toNat < (s54T nds).eb i+24*n \/ (s54T nds).eb i+24*(n+1) ≤ a.toNat) ->
     (a.toNat < Tab.sa i \/ Tab.sa i+8 ≤ a.toNat) -> s6.getMem a=s.getMem a:=fun a h1 h2 h3 h4 => by
  rw [m6,o5 a (by simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq];exact ⟨h3,h4⟩),
   O4 a h1 h2]
 have key:∀ r ∈ [Reg.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x25],r ∈ allClob:=by dc
 have G6:RegsPreserved allClob s s6:=fun r hr => by
  have kA:∀ r ∈ [Reg.x5,.x6,.x13,.x25],r ∈ allClob:=by dc
  have kB:∀ r ∈ [Reg.x1,.x5,.x6,.x7,.x10,.x11,.x12],r ∈ allClob:=by dc
  rw [g6 r,g5 r (fun h => hr (kA r h)),k4 r (fun h => hr (kB r h))]
 have ll:(es ++ [(⟨merkleNodeOf a,0,0,0⟩:PEnt)]).length=n+1:=by simp [hn_def]
 have E6:SEnv nds s6:=SEnv.frameB E4 (fun r hr => by
     rw [g6 r,g5 r (by revert r;dc)])
  (fun y hy h => by
   rw [m6,o5 _ (by
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq];rw [tn hy.le];om)])
 have NI:NI54 nds i rd s s6 (es ++ [⟨merkleNodeOf a,0,0,0⟩]):=by
  refine ⟨E6,?_,S54NodeL.frameZ hi (fun _ _ => m6 _) N5,fun j hj => ?_,G6,fun y hy => ?_,?_⟩
  · rw [ll]
    exact ⟨⟨(g6 _).trans A5.1.1,(g6 _).trans A5.1.2⟩,(g6 _).trans A5.2.1,(g6 _).trans A5.2.2⟩
  · have:=hmk j hj
    rw [far _ (by rw [tn (by om)];om) (by rw [tn (by om)];om) (by rw [tn (by om)];om)
     (by rw [tn (by om)];om)];exact this
  · have a1:=hy _ List.mem_cons_self
    have a2:=hy (0x70000,0x84c00) (by simp)
    have a3:=hy (0x110000,S54_TAB_HI) (by simp)
    dsimp only at a1 a2 a3
    exact far y (by om) (by om) (by om) (by om)
  · intro y a1 a2 a3 a4 a5
    have o:=a5 i (by om) (by change i < 2*412;om) rfl
    simp only [Scr] at a2
    refine far _ ?_ ?_ ?_ ?_ <;> rw [tn a1.le]
    · om
    · om
    · by_contra hc
      exact o (Or.inr ⟨hi,Or.inl ⟨by om,by rw [hroom];omega⟩⟩)
    · by_contra hc
      exact o (Or.inl ⟨by om,by omega⟩)
 refine (AmtS.steps (k1:=14) (K:=42*m+1)
  (Q:=fun u b _ m' => nP54 nds i rd s (m+1) u b 0 (n3+m'))
  ((t4.trans t5).trans t6) (by om)
  ((IH s6 _ p6 NI).mono le_rfl fun u b _ n' _ ⟨c1,c2,c3,c4⟩ => ⟨by om,c2,c3,NI.trans c4⟩)).mono (by om)
  fun _ _ _ _ _ h => h
theorem nloop54 {c:Ctx} (plain:Signer.Plain c) {nds:List (List Node)} {i k x rd:Nat}
    (hF:Fits (s54T nds) c (.tip 5) i k x) (hi:(s54T nds).Nd i) :
    ∀ (m:Nat) (s:MachineState) (es:List PEnt),es.length+m=5 -> s.pc=ad MB 88 -> SEnv nds s ->
     AtS (s54T nds) s i es.length -> S54NodeL (s54T nds) s i rd es -> MarkZ s ->
     AmtS s (tipsP c k x m es) (42*m+1) (nP54 nds i rd s m)
 | 0,s,es,hm,hpc,hE,hA,hN,hmk => by
  obtain ⟨s1,t1,p1,g1,m1⟩:=lN s hpc
  rw [hA.2.2,hE.s5,BVN (by om),BVN (by om),if_pos (by om)] at p1
  rw [tipsP.eq_1]
  refine AmtS.steps (k1:=1) (K:=0) t1 le_rfl (AmtS.pure ⟨rfl,by om,p1,?_⟩)
  exact ⟨hE.keep (fun r _ => g1 r) m1,⟨⟨(g1 _).trans hA.1.1,(g1 _).trans hA.1.2⟩,(g1 _).trans hA.2.1,(g1 _).trans hA.2.2⟩,
   S54NodeL.frameZ hi (fun _ _ => m1 _) hN,fun j hj => (m1 _).trans (hmk j hj),fun r _ => g1 r,fun a _ => m1 a,
   fun a _ _ _ _ _ => m1 _⟩
 | m+1,s,es,hm,hpc,hE,hA,hN,hmk =>
  nonce54 plain hF hi es s (by om) hpc hE hA hN hmk fun u e pu ni =>
   nloop54 plain hF hi m u (es ++ [e]) (by simp;om) pu ni.env ni.at_ ni.node ni.mark
set_option maxHeartbeats 3200000 in
theorem tip_spec54:S54TipStmt:=by
 intro nds c i k x es s plain hE hi hF hpc hA hmk hN hle
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hTH:S54_TAB_HI=0xddf000:=rfl
 have hES:aES=0x130000:=rfl
 have hMK:aMK=0x124000:=rfl
 have i2:2 ≤ i /\ i < 824:=hi
 have hs:Tab.sa i=0x110000+32*i:=rfl
 have esa:s.getReg .x22+s.getReg .x8 <<< 5=W64 (Tab.sa i):=by
  rw [hE.s6,hA.1,show (0x110000#64:Word)=W64 0x110000 from rfl,
   show W64 i <<< 5=W64 (32*i) by
    apply BVE
    rw [BitVec.toNat_shiftLeft,BVN (by om),BVN (by om),Nat.shiftLeft_eq];om,
   ad8];rfl
 obtain ⟨s1,t1,p1,x24,x25,g1,m1⟩:=pN s hpc (by rw [esa];exact ok_lo (by om) (by om))
 rw [esa] at x24 x25
 rw [hN.cnt] at x25
 have E1:SEnv nds s1:=hE.keepC g1 (hm:=m1)
 have A1:AtS (s54T nds) s1 i es.length:=⟨⟨(g1 _ (by dc)).trans hA.1,(g1 _ (by dc)).trans hA.2⟩,x24,x25⟩
 have H:=nloop54 (rd:=es.length) plain hF hi (5 - es.length) s1 es (by om) p1 E1 A1
  (S54NodeL.frameZ hi (fun _ _ => m1 _) hN) (fun j hj => (m1 _).trans (hmk j hj))
 rw [← bind_pure (tipsP c k x (5 - es.length) es)]
 refine (AmtS.steps (k1:=3) (K:=42*(5 - es.length)+1+(25+tail54 5 5 (zw54 i))) t1 le_rfl
  (AmtS.bind H (by om) ?_)).mono (by simp only [wTip54,cE54];om) fun _ _ _ _ _ h => h
 rintro s2 es' k2 n2 hk2 ⟨hn2,hlen,q2,NI⟩
 have A2:=NI.at_
 rw [hlen] at A2
 obtain ⟨s3,t3,p3,x5,x26,g3,m3⟩:=sN s2 q2 (by rw [A2.2.1,ad8];exact ok_lo (by om) (by om))
 rw [A2.2.1,ad8] at m3
 obtain ⟨s4,t4,p4,z26,g4,w4,o4⟩:=fillN 5 0 5 s3 rfl (by om) (by om) p3 x5 x26
  ((g3 _ (by dc)).trans A2.2.2)
 obtain ⟨s5,t5,p5,g5,m5⟩:=xN s4 p4
 have G5:RegsPreserved [.x5,.x26] s2 s5:=fun r hr => by rw [g5,g4 r hr,g3 r hr]
 have far5:∀ a:Word,(a.toNat < aES \/ aES+40 ≤ a.toNat) -> a ≠ W64 (Tab.sa i+8) ->
     s5.getMem a=s2.getMem a:=fun a h1 h2 => by
  rw [m5,o4 a (by simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq];om),m3,if_neg h2]
 have farN:∀ y,y < MEMORY_BYTES -> (y < aES \/ aES+40 ≤ y) -> y ≠ Tab.sa i+8 ->
     s5.getMem (W64 y)=s2.getMem (W64 y):=fun y hy h1 h2 =>
  far5 _ (by rw [tn hy.le];exact h1) (ne' hy.le (by om) h2)
 have E5:SEnv nds s5:=SEnv.frameB NI.env (fun r hr => G5 r (by revert r;dc))
  (fun y hy h => farN y hy (by om) (by om))
 have N5:S54NodeL (s54T nds) s5 i es.length es':=S54NodeL.frameW hi (fun y hy hn => by
  have:=s54Own_range nds i2.2 hy
  rcases hy with hy | ⟨-,hy | hy | hy⟩
  · exact farN y (by om) (by om) (by om)
  · have:=s54_eb_ok nds hi;simp only [S54_ENT_HI] at this
    exact farN y (by om) (by om) (by om)
  · have:=s54_lb_ok nds hi;simp only [S54_TAB_LO] at this
    exact farN y (by om) (by om) (by om)
  · have:=s54_ub_ok nds hi;simp only [S54_TAB_LO] at this
    exact farN y (by om) (by om) (by om)) NI.node
 have hnF:s5.getMem (W64 (Tab.sa i+8))=W64 5:=by
  rw [m5,o4 _ (by simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq];rw [tn (by om)];om),
   m3,if_pos rfl,A2.2.2]
 obtain ⟨u,nu,cu,hnu,ru,P⟩:=tail_spec54 (out:=List.range 5) E5 hi p5 ⟨(G5 _ (by dc)).trans A2.1.1,(G5 _ (by dc)).trans A2.1.2⟩
  (fun j hj => (farN _ (by om) (by om) (by om)).trans (NI.mark j hj))
  (by rw [G5 _ (by dc),A2.2.2,hlen]) (by rw [g5,z26,List.length_range])
  N5 hnF (by om) (by om)
  (fun j hj => by rw [m5,w4 j (by om) (by simpa using hj),List.getElem_range]) (by simp)
  (fun j hj => by rw [hlen];exact List.mem_range.mp hj) List.nodup_range
 rw [List.length_range,hlen] at hnu
 refine (AmtS.steps (k1:=25+tail54 5 5 (zw54 i)) (K:=0) (((t3.trans t4).trans t5).trans ru) (by om)
  (AmtS.pure ?_)).mono (by om) fun _ _ _ _ _ h => h
 refine ⟨by om,hlen,?_⟩
 rw [hlen]
 have kC:∀ r ∈ [Reg.x5,.x26],r ∈ allClob:=by dc
 have kD:∀ r ∈ [Reg.x5,.x24,.x25],r ∈ allClob:=by dc
 exact ⟨P.env,g1.trans (NI.regs.trans (G5.trans P.regs (fun r h => kC r h) (fun _ h => h)) (fun _ h => h) (fun _ h => h))
     (fun r h => kD r h) (fun _ h => h),
  fun a ha => by
   have a1:=ha (0x110000,S54_TAB_HI) (by simp)
   dsimp only at a1
   rw [P.mem a ha,far5 a (by om) (by rintro rfl;rw [tn (by om)] at a1;om),NI.mem a ha,m1],
  fun a a1 a2 a3 a4 a5 => by
   rw [P.chg a a1 a2 a3 a4 a5,farN a a1 (by om) (by
    rintro rfl;exact a5 i (by om) (by change i < 2*412;om) rfl (Or.inl ⟨by om,by omega⟩)),
    NI.chg a a1 a2 a3 a4 a5,m1],
  P.pc,P.at_,P.mark,P.node⟩
theorem s54_batch_top_of_join (hJ:S54JoinStmt):S54BatchTop' s54W_B s54cB:=s54_batch_top_of tip_spec54 hJ
end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
def LzNz (a:Nat):Prop:=0x70000 ≤ a /\ a < 0x7ce00 /\ a % 128 < 8
def LzSame (nds:List (List Node)) (A:Nat -> Prop) (s t:MachineState):Prop :=
 ∀ a < MEMORY_BYTES,¬ Scr (s54T nds) a -> ¬ LzNz a -> ¬ A a -> t.getMem (W64 a)=s.getMem (W64 a)
def LzKeep (nds:List (List Node)) (s t:MachineState):Prop :=
 RegsPreserved allClob s t /\ MemEqOutside (S54Wr (s54T nds)) s t
structure LzInv (nds:List (List Node)) (i:Nat) (s u:MachineState):Prop where
 env:SEnv nds u
 keep:LzKeep nds s u
 same:LzSame nds (S54SubO (s54T nds) i) s u
theorem LzSame.trans {nds:List (List Node)} {A:Nat -> Prop} {s t u:MachineState} (h:LzSame nds A s t) (h':LzSame nds A t u) :
    LzSame nds A s u:=fun a ha h1 h2 h3 => (h' a ha h1 h2 h3).trans (h a ha h1 h2 h3)
theorem LzSame.mono {nds:List (List Node)} {A B:Nat -> Prop} {s t:MachineState} (h:LzSame nds A s t) (hA:∀ a,A a -> B a) :
    LzSame nds B s t:=fun a ha h1 h2 h3 => h a ha h1 h2 fun h4 => h3 (hA a h4)
theorem LzSame.of_eq {nds:List (List Node)} {A:Nat -> Prop} {s t:MachineState} (h:∀ a,t.getMem a=s.getMem a) :
    LzSame nds A s t:=fun _ _ _ _ _ => h _
theorem lz_own_nz {nds:List (List Node)} {j a:Nat} (hj:j < 824) (ho:S54Own (s54T nds) j a):¬ LzNz a:=by
 have:=s54Own_range nds hj ho;unfold LzNz;om
theorem LzSame.own {nds:List (List Node)} {A:Nat -> Prop} {s t:MachineState} (h:LzSame nds A s t) {j:Nat} (hj:j < 824) {a:Nat}
    (ho:S54Own (s54T nds) j a) (hA:¬ A a):t.getMem (W64 a)=s.getMem (W64 a) :=
 h a (s54Own_scr nds hj ho).2 (s54Own_scr nds hj ho).1 (lz_own_nz hj ho) hA
theorem LzKeep.trans {nds:List (List Node)} {s t u:MachineState} (h:LzKeep nds s t) (h':LzKeep nds t u):LzKeep nds s u :=
 ⟨h.1.trans h'.1 (fun _ h => h) (fun _ h => h),fun a ha => (h'.2 a ha).trans (h.2 a ha)⟩
theorem LzKeep.of_eq {nds:List (List Node)} {s t:MachineState} (h:RegsPreserved allClob s t) (h':∀ a,t.getMem a=s.getMem a) :
    LzKeep nds s t:=⟨h,fun a _ => h' a⟩
theorem LzKeep.refl (nds:List (List Node)) (s:MachineState):LzKeep nds s s:=⟨fun _ _ => rfl,fun _ _ => rfl⟩
theorem LzInv.trans {nds:List (List Node)} {i:Nat} {s t u:MachineState} (h:LzInv nds i s t) (h':LzInv nds i t u):LzInv nds i s u :=
 ⟨h'.env,h.keep.trans h'.keep,h.same.trans h'.same⟩
theorem lz_rowT {nds:List (List Node)} {s:MachineState} (h:SEnv nds s) {i k:Nat} (h1:1 ≤ i) (hi:i < 824) (hk:k < 8) (hk6:k ≠ 6) :
    s.getMem (W64 ((s54T nds).row i+8*k))=(s54T nds).w i.log2 k:=by
 rw [rowW54 h h1 hi hk,w_ne6 nds hk6]
shrincs_block lzC:=rawRun {} ((CODE_ms_search.drop 16).take 1) 0x1000#64 1
shrincs_block lzL:=rawRun {} ((CODE_ms_search.drop 17).take 2) 0x1000#64 2
shrincs_block lzD:=rawRun {} ((CODE_ms_search.drop 19).take 6) 0x1000#64 6
shrincs_block lzP:=rawRun {} ((CODE_ms_search.drop 26).take 2) 0x1000#64 2
shrincs_block lzJ:=rawRun {} ((CODE_ms_search.drop 29).take 1) 0x1000#64 1
shrincs_block lzT:=rawRun {} ((CODE_ms_search.drop 30).take 1) 0x1000#64 1
shrincs_block lzA:=rawRun {} ((CODE_ms_search.drop 33).take 1) 0x1000#64 1
shrincs_block lzK:=rawRun {} ((CODE_ms_search.drop 35).take 1) 0x1000#64 1
structure LzBlk (n p:Nat) (cl:List Reg) (s t:MachineState):Prop where
 run:SafeSteps s54KgImage s n n t
 pc:t.pc=ad MB p
 regs:RegsPreserved cl s t
 mem:∀ a,t.getMem a=s.getMem a
theorem lz_branchC (s:MachineState) (hpc:s.pc=ad MB 16) :
    ∃ t,LzBlk 1 (if ¬ (s.getReg .x25).toNat < (s.getReg .x5).toNat then 79 else 17) [] s t:=by
 refine ⟨_,⟨symRun_safe_reloc lzC rfl (CodeAt.sub codeAt_ms_search 16 1 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩⟩
 rw [SPC];dsimp only [lzC.res,E.eval,BinOp.eval,CmpOp.eval];exact pcT (cV _ _) rfl rfl
theorem lz_look (s:MachineState) (hpc:s.pc=ad MB 17) (hv:safeAccessValid (s.getReg .x24+24#64) 8=true) :
    ∃ t,LzBlk 2 (if s.getMem (s.getReg .x24+24#64)=0#64 then 19 else 25) [.x7] s t:=by
 refine ⟨_,⟨symRun_safe_reloc lzL rfl (CodeAt.sub codeAt_ms_search 17 2 (by dc)) s hpc (by
  simp only [Result.obligsSafe,lzL.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval];exact hv),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩⟩
 rw [SPC];dsimp only [lzL.res,E.eval,BinOp.eval,CmpOp.eval];exact pcF (cN _ _) rfl rfl
theorem lz_down (s:MachineState) (hpc:s.pc=ad MB 19) (hv:safeAccessValid (s.getReg .x24+8#64) 8=true) :
    ∃ t,LzBlk 6 11 [.x5,.x8,.x9] s t /\ t.getReg .x8=s.getReg .x8 <<< 1+(s.getMem (s.getReg .x24+8#64) &&& 1#64) /\
     t.getReg .x9=s.getReg .x9+64#64:=by
 refine ⟨_,⟨symRun_safe_reloc lzD rfl (CodeAt.sub codeAt_ms_search 19 6 (by dc)) s hpc (by
  simp only [Result.obligsSafe,lzD.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval];exact hv),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_,?_⟩
 · rw [SPC];exact bv_reloc_off MB _ 0xfe0#64 _ rfl
 · simp only [SGR,lzD.res,RegFile.get,E.eval,BinOp.eval];rfl
 · simp only [SGR,lzD.res,RegFile.get,E.eval,BinOp.eval]
theorem lz_branchP (s:MachineState) (hpc:s.pc=ad MB 26) :
    ∃ t,LzBlk 2 (if s.getReg .x8=1#64 then 36 else 28) [.x6] s t:=by
 refine ⟨_,⟨symRun_safe_reloc lzP rfl (CodeAt.sub codeAt_ms_search 26 2 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩⟩
 rw [SPC];dsimp only [lzP.res,E.eval,BinOp.eval,CmpOp.eval];exact pcT (cE _ _) rfl rfl
theorem lz_jumpJ (s:MachineState) (hpc:s.pc=ad MB 29):∃ t,LzBlk 1 32 [] s t:=by
 refine ⟨_,⟨symRun_safe_reloc lzJ rfl (CodeAt.sub codeAt_ms_search 29 1 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩⟩
 rw [SPC];dsimp only [lzJ.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
theorem lz_branchT (s:MachineState) (hpc:s.pc=ad MB 30) :
    ∃ t,LzBlk 1 (if ¬ (s.getReg .x25).toNat < (s.getReg .x21).toNat then 79 else 31) [] s t:=by
 refine ⟨_,⟨symRun_safe_reloc lzT rfl (CodeAt.sub codeAt_ms_search 30 1 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩⟩
 rw [SPC];dsimp only [lzT.res,E.eval,BinOp.eval,CmpOp.eval];exact pcT (cV _ _) rfl rfl
theorem lz_dec (s:MachineState) (hpc:s.pc=ad MB 33) :
    ∃ t,LzBlk 1 34 [.x10] s t /\ t.getReg .x10=s.getReg .x25+18446744073709551615#64:=by
 refine ⟨_,⟨symRun_safe_reloc lzA rfl (CodeAt.sub codeAt_ms_search 33 1 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_⟩
 · rw [SPC];dsimp only [lzA.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGR,lzA.res,RegFile.get,E.eval,BinOp.eval]
theorem lz_jumpK (s:MachineState) (hpc:s.pc=ad MB 35):∃ t,LzBlk 1 17 [] s t:=by
 refine ⟨_,⟨symRun_safe_reloc lzK rfl (CodeAt.sub codeAt_ms_search 35 1 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩⟩
 rw [SPC];dsimp only [lzK.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem lz_app {nds:List (List Node)} {s:MachineState} {i rd:Nat} {es:List PEnt} {e:PEnt}
    (hpc:s.pc=S54_PC_ms_append) (hE:SEnv nds s) (hi:(s54T nds).Nd i) (hA:AtS (s54T nds) s i es.length)
    (hN:S54NodeL (s54T nds) s i rd es) (hlt:es.length < (s54T nds).room i)
    (r10:s.getReg .x10=nodeLo0 e.v) (r11:s.getReg .x11=nodeLo1 e.v) (hv:nodeHiBit e.v=0)
    (r12:s.getReg .x12=W64 (e.li+2 ^ 16*e.ri)) (l0:e.li < 2 ^ 16) (l1:e.ri < 2 ^ 16) :
    ∃ t,SafeSteps s54KgImage s 12 18 t /\ t.pc=s.getReg .x1 &&& ~~~1#64 /\ AtS (s54T nds) t i (es.length+1) /\
     S54NodeL (s54T nds) t i rd (es ++ [e]) /\ RegsPreserved [.x5,.x6,.x13,.x25] s t /\
     MemEqOutside [((s54T nds).eb i+24*es.length,(s54T nds).eb i+24*(es.length+1)),(Tab.sa i,Tab.sa i+8)] s t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hEH:S54_ENT_HI=0x58c000:=rfl
 have hTL:S54_TAB_LO=0x5b8000:=rfl
 have hTH:S54_TAB_HI=0xddf000:=rfl
 obtain ⟨⟨r8,r9⟩,r24,r25⟩:=hA
 obtain ⟨eb1,e8,e0,eB⟩:=s54_eb_ok nds hi
 obtain ⟨-,l8,lL,lH⟩:=s54_lb_ok nds hi
 have mle:=(s54_mod_ok nds hi).2.1
 have i2:2 ≤ i /\ i < 824:=hi
 have hs:Tab.sa i=0x110000+32*i:=rfl
 have w0:=rowW54 hE (i:=i) (k:=0) (by om) i2.2 (by om)
 have w1:=rowW54 hE (i:=i) (k:=1) (by om) i2.2 (by om)
 have v0:=row_ok (nds:=nds) (i:=i) (k:=0) (by om) i2.2 (by om)
 have v1:=row_ok (nds:=nds) (i:=i) (k:=1) (by om) i2.2 (by om)
 rw [Nat.mul_zero,Nat.add_zero,← r9] at v0 w0
 rw [Nat.mul_one,← ad8,← r9] at v1 w1
 generalize hn:es.length=n at *
 obtain ⟨u,run,pc,-,x25,mv0,mv1,mw,m0,g,hO⟩:=s54_ms_append_safe s hpc ((s54T nds).eb i) (Tab.sa i) n hE.s2
  (by rw [w0,w1,r8,← w_ne6 nds (d:=i.log2) (j:=1) (by om),← w_ne6 nds (d:=i.log2) (j:=0) (by om)];exact eb1) r24 r25 e8 (by om) (by om) (by om) (by om) v0 v1
 have q1:Eqr s u ((s54T nds).eb i) ((s54T nds).eb i+24*n):=Eqr.of_out hO (by om) (by simp;om)
 have q2:Eqr s u ((s54T nds).lb i) ((s54T nds).lb i+8*(s54T nds).bt i) :=
  Eqr.of_out hO (by change _+8*s54Mod i ≤ _;om) (by
   have:(s54T nds).bt i=s54Mod i:=rfl
   simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,this];om)
 have lwn:Sr.lw u ((s54T nds).eb i) n=e.li+2 ^ 16*e.ri:=by
  unfold Sr.lw;rw [mw,r12,BVN (by om)]
 have gl:∀ j < n,(es ++ [e]).getD j default=es.getD j default:=fun j hj => List.getD_append _ _ _ _ (by om)
 have gn:(es ++ [e]).getD n default=e:=by rw [List.getD_append_right _ _ _ _ (by om),hn,Nat.sub_self];rfl
 have ll:(es ++ [e]).length=n+1:=by rw [List.length_append,hn];rfl
 refine ⟨u,run,pc,⟨⟨(g _ (by dc)).trans r8,(g _ (by dc)).trans r9⟩,(g _ (by dc)).trans r24,x25⟩,?_,g,hO⟩
 refine ⟨by rw [m0,ll],by rw [ll];om,by have:=hN.le;rw [ll];om,fun j hj => ?_,fun j hj hr => ?_,fun j hj => ?_,?_⟩
 · by_cases c:j < n
   · rw [gl j c];exact EntAt.congr q1 (by om) (hN.ents j (by om))
   · obtain rfl:j=n:=by rw [ll] at hj;om
     rw [gn]
     exact ⟨⟨mv0.trans r10,mv1.trans r11,hv⟩,by rw [lwn];om,l0,l1⟩
 · by_cases c:j < n
   · rw [fld_congr q1 c];exact hN.nx j (by om) hr
   · obtain rfl:j=n:=by rw [ll] at hj;om
     unfold fld;rw [lwn];om
 · by_cases c:j < n
   · rw [fld_congr q1 c]
     rcases hN.us j (by om) with k | ⟨k,k'⟩
     · exact Or.inl k
     · exact Or.inr ⟨k,twin_app54 (by om) k'⟩
   · obtain rfl:j=n:=by rw [ll] at hj;om
     left;unfold fld;rw [lwn];om
 · intro x hx
   rw [inRes_app54 (by have:=hN.le;rw [hn];om)]
   exact (hN.bk.congr q1 q2 fun k hk => lt_of_lt_of_le (List.mem_range.mp hk) (by have:=hN.le;rw [← hn] at *;om)) x hx
end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem lz_sep_rng {nds:List (List Node)} {i j:Nat} (hi:1 ≤ i /\ i < 824) (hj:1 ≤ j /\ j < 824) (hne:i ≠ j)
    {x y x' y':Nat} (h1:∀ a,x ≤ a -> a < y -> S54Own (s54T nds) i a) (h2:∀ a,x' ≤ a -> a < y' -> S54Own (s54T nds) j a)
    (hx:x < y) (hx':x' < y'):y ≤ x' \/ y' ≤ x:=by
 by_contra c
 rcases Nat.le_total x x' with k | k
 · exact hne (s54T_sep nds i j x' hi.1 hi.2 hj.1 hj.2 (h1 x' k (by om)) (h2 x' le_rfl hx'))
 · exact hne (s54T_sep nds i j x hi.1 hi.2 hj.1 hj.2 (h1 x le_rfl hx) (h2 x k (by om)))
theorem lz_hd1_le {l:List Nat} {n:Nat} (h:∀ k ∈ l,k < n):hd1 l ≤ n:=by
 cases l with
 | nil => exact Nat.zero_le _
 | cons k l => exact h k List.mem_cons_self
set_option maxHeartbeats 4000000 in
theorem lz_read {nds:List (List Node)} {s:MachineState} (hpc:s.pc=S54_PC_ms_read) (hE:SEnv nds s)
    {p c d st j rd n:Nat} {es es':List PEnt} (h1:1 ≤ p) (h2:p < 412) (hc:c=2*p+st % 2) (hd:d=2*p+(st+1) % 2)
    (hA:AtN (s54T nds) s c) (r10:s.getReg .x10=W64 j)
    (hn:s.getMem (W64 (Tab.sa p))=W64 n) (hst:s.getMem (W64 (Tab.sa p+8))=W64 st)
    (hst64:st+1 < 2 ^ 64)
    (hN:S54NodeL (s54T nds) s c j es) (hj:j < es.length) (hD:S54NodeL (s54T nds) s d rd es') :
    ∃ t k cyc,k ≤ 75 /\ SafeSteps s54KgImage s k cyc t /\ t.pc=s.getReg .x1 &&& ~~~1#64 /\ AtS (s54T nds) t p n /\
     S54NodeL (s54T nds) t c (j+1) es /\ S54NodeL (s54T nds) t d rd es' /\
     t.getMem (W64 (Tab.sa p+8))=W64 (st+1) /\
     WaitAt (s54T nds) t p (st+1) ((inResidue ((s54T nds).bt c) es' (List.range rd) ((es.getD j default).v.toNat % (s54T nds).bt c)).map
      fun k => if (st+1) % 2=1 then (j,k) else (k,j)) /\
     RegsPreserved [.x5,.x6,.x7,.x8,.x9,.x10,.x13,.x14,.x15,.x24,.x25,.x28,.x29,.x30,.x31] s t /\
     (∀ a,a < MEMORY_BYTES -> ¬ (0xfffca0+112 ≤ a /\ a < 0xfffca0+144) -> ¬ (S54Own (s54T nds) c a /\ ¬ (Tab.sa c ≤ a /\ a < Tab.sa c+32)) ->
      ¬ (Tab.sa p+8 ≤ a /\ a < Tab.sa p+32) -> t.getMem (W64 a)=s.getMem (W64 a)) /\
     MemEqOutside (S54Wr (s54T nds)) s t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hVH:VM_HI=0xfc0000:=rfl
 have hEH:S54_ENT_HI=0x58c000:=rfl
 have hTL:S54_TAB_LO=0x5b8000:=rfl
 have hTH:S54_TAB_HI=0xddf000:=rfl
 have hSP:S54_SP_F=0xfffca0:=rfl
 have hs:∀ i,Tab.sa i=0x110000+32*i:=fun _ => rfl
 have hst2:st % 2 < 2:=Nat.mod_lt _ (by om)
 have hcN:(s54T nds).Nd c:=⟨by om,by change c < 2*412;omega⟩
 have hdN:(s54T nds).Nd d:=⟨by om,by change d < 2*412;omega⟩
 have hcd:c ≠ d:=by om
 have hxor:c ^^^ 1=d:=by
  have a1:(c ^^^ 1) / 2=c / 2:=by rw [Nat.xor_div_two];simp
  have a2:(c ^^^ 1) % 2=(c+1) % 2:=Nat.xor_mod_two_eq
  om
 have hlg:d.log2=c.log2:=by rw [hc,hd,log2_kid54 h1 hst2,log2_kid54 h1 (Nat.mod_lt _ (by om))]
 have hlgp:c.log2=p.log2+1:=by rw [hc,log2_kid54 h1 hst2]
 have cp:c / 2=p:=by om
 obtain ⟨rP,lg1,lg10,-,-⟩:=s54_nodeRow (i:=c) ⟨by om,by omega⟩
 obtain ⟨eb1,e8,e0,eB⟩:=s54_eb_ok nds hcN
 obtain ⟨ebD1,eD8,eD0,eDB⟩:=s54_eb_ok nds hdN
 obtain ⟨lb1,l8,lL,lH⟩:=s54_lb_ok nds hcN
 obtain ⟨lbD1,lD8,lDL,lDH⟩:=s54_lb_ok nds hdN
 obtain ⟨m1,mA,mX,m20,mW⟩:=s54_mod_ok nds hcN
 obtain ⟨rc1,rc2,-,rc4⟩:=s54_room_le nds hcN
 obtain ⟨rd1,rd2,-,rd4⟩:=s54_room_le nds hdN
 have btc:(s54T nds).bt c=s54Mod c:=rfl
 have btd:s54Mod d=s54Mod c:=by rw [← hxor];exact mX
 have shd:s54Sh d=s54Sh c:=by unfold s54Sh;rw [hlg]
 set m:=s54Mod c with hm
 obtain ⟨r8,r9⟩:=hA
 have rowc:(s54T nds).row c=(s54T nds).row p+64:=by unfold Tab.row;rw [hlgp];ring
 have rB:=rowB nds (i:=c) (by om) (by om)
 have rowv:(s54T nds).row c=0xfffd30+64*c.log2:=rfl
 have W:∀ k < 8,k ≠ 6 -> s.getMem (s.getReg .x9+W64 (8*k))=(s54T nds).w c.log2 k:=fun k hk h6 => by
  rw [r9,ad8];exact lz_rowT hE (by om) (by om) hk h6
 have W0:s.getMem (s.getReg .x9)=(s54T nds).w c.log2 0:=by
  have:=W 0 (by om) (by om);rwa [show (W64 (8*0):Word)=0#64 from rfl,BVZ] at this
 have Wk:∀ k < 8,k ≠ 6 -> ∀ q:Word,q=W64 (8*k) -> s.getMem (s.getReg .x9+q)=(s54T nds).w c.log2 k :=
  fun k hk h6 q hq => hq ▸ W k hk h6
 set v:=(es.getD j default).v with hv
 obtain ⟨⟨V0,V1,V2⟩,-,-,-⟩:=hN.ents j hj
 have hx:v.toNat % m < m:=Nat.mod_lt _ (by om)
 set x:=v.toNat % m with hxd
 obtain ⟨BW,BC⟩:=hN.bk x hx
 obtain ⟨DW,DC⟩:=hD.bk x (by rw [show (s54T nds).bt d=s54Mod d from rfl,btd];exact hx)
 set l:=inResidue m es (List.range j) x with hl
 set ps:=inResidue m es' (List.range rd) x with hps
 replace BW:s.getMem (W64 ((s54T nds).lb c+8*x))=W64 (hd1 l+2 ^ 32*hd1 l.reverse):=BW
 replace BC:Chain 32 s ((s54T nds).eb c) l:=BC
 rw [show (s54T nds).bt d=m from btd,← hps] at DW DC
 have lL:∀ k ∈ l,k < j:=fun k hk => List.mem_range.mp (List.mem_filter.mp hk).1
 have psL:∀ k ∈ ps,k < rd:=fun k hk => List.mem_range.mp (List.mem_filter.mp hk).1
 have hNl:=hN.le
 have hNr:=hN.room
 have hDr:=hD.room
 have hDl:=hD.le
 have dl1:=lz_hd1_le (n:=j) lL
 have dl2:=lz_hd1_le (l:=l.reverse) (n:=j) (fun k hk => lL k (List.mem_reverse.mp hk))
 have dp1:=lz_hd1_le (n:=rd) psL
 have dp2:=lz_hd1_le (l:=ps.reverse) (n:=rd) (fun k hk => psL k (List.mem_reverse.mp hk))
 have sepE:=lz_sep_rng (nds:=nds) (i:=c) (j:=d) ⟨by om,by omega⟩ ⟨by om,by omega⟩ hcd
  (x:=(s54T nds).eb c) (y:=(s54T nds).eb c+24*(s54T nds).room c) (x':=(s54T nds).eb d) (y':=(s54T nds).eb d+24*(s54T nds).room d)
  (fun a a1 a2 => Or.inr ⟨hcN,Or.inl ⟨a1,a2⟩⟩) (fun a a1 a2 => Or.inr ⟨hdN,Or.inl ⟨a1,a2⟩⟩) (by om) (by om)
 have sepL:=lz_sep_rng (nds:=nds) (i:=c) (j:=d) ⟨by om,by omega⟩ ⟨by om,by omega⟩ hcd
  (x:=(s54T nds).lb c) (y:=(s54T nds).lb c+8*s54Alloc c) (x':=(s54T nds).lb d) (y':=(s54T nds).lb d+8*s54Alloc d)
  (fun a a1 a2 => Or.inr ⟨hcN,Or.inr (Or.inl ⟨a1,a2⟩)⟩) (fun a a1 a2 => Or.inr ⟨hdN,Or.inr (Or.inl ⟨a1,a2⟩)⟩)
  (by have:=Nat.two_pow_pos (s54Sh c - 3);unfold s54Alloc;om) (by have:=Nat.two_pow_pos (s54Sh d - 3);unfold s54Alloc;om)
 have aD:s54Alloc d=s54Alloc c:=by unfold s54Alloc;rw [shd]
 rw [aD] at sepL lDH
 have hmk:c < 206 -> s.getMem (s.getReg .x9+24#64)=W64 (m+(if c < 206 then 2 ^ 64 % m else 0)*2 ^ 32) /\
     (if c < 206 then 2 ^ 64 % m else 0)=2 ^ 64 % m:=by
  intro hlt
  have hm':m=mMod 3 c.log2:=by rw [hm];unfold s54Mod;rw [if_pos hlt]
  have h64:=pow64_mod c.log2 (by have:=(Nat.log2_lt (by om)).mpr (show c < 2 ^ 8 by om);om)
  rw [← hm'] at h64
  refine ⟨?_,by rw [if_pos hlt]⟩
  rw [Wk 3 (by om) (by om) _ rfl,mW hlt,if_pos hlt,h64]
  split_ifs <;> rfl
 have R:=s54_ms_read_safe s hpc c j ((s54T nds).eb c) ((s54T nds).lb c) ((s54T nds).lb d) m
  (if c < 206 then 2 ^ 64 % m else 0) (s54Sh c) st n (hd1 ps) v (by om) (by om) (by om) m1 m20
  (by split_ifs <;> [exact Nat.mod_lt _ (by om);om]) rP.sh_hi hst64
  r8 hE.s2 hE.s6 hE.s7 r10 (by rw [hE.sp,tn (by om)];om) (by rw [hE.sp,tn (by om)];om) (by rw [hE.sp,tn (by om)];om)
  (by rw [r9,tn (by om),rowv];om) (by rw [r9,tn (by om)];om) (by rw [r9,tn (by om),rowv];om)
  (fun idx hidx => by
   rw [r9,hE.sp,ad8,ad8,ad8]
   exact ⟨ne' (by om) (by om) (by om),ne' (by om) (by om) (by om)⟩)
  (by rw [Wk 1 (by om) (by om) _ rfl,W0];exact eb1)
  hmk
  (fun hge => by rw [hm];unfold s54Mod;rw [if_neg (by om)])
  (by rw [Wk 5 (by om) (by om) _ rfl];unfold s54Sh s54N;rw [w_ne6 nds (by om),BitVec.ofNat_toNat,BitVec.setWidth_eq])
  (by rw [Wk 4 (by om) (by om) _ rfl];exact lb1)
  (by rw [Wk 4 (by om) (by om) _ rfl,hxor,← shd,← hlg];exact lbD1)
  e8 (by om) l8 (by have:=mA;om) lD8 (by have:=mA;om)
  ⟨by rw [cp];om,by rw [cp];om,by rw [cp];omega⟩
  (by rcases sepL with h | h <;> [left;right] <;> om)
  V0 V1 V2
  ⟨hd1 l,hd1 l.reverse,by om,by om,by rw [BW,Nat.mul_comm],fun _ => ⟨by om,by om,by omega⟩⟩
  ⟨hd1 ps.reverse,by om,by om,by rw [DW,Nat.mul_comm]⟩
  (by rw [cp];exact hn) (by rw [cp];exact hst)
 dsimp only at R
 obtain ⟨t,kst,cyc,hk75,-,run,pc,t8,t9,t24,t25,mP8,mP16,mP24,bw,fz,regs,mo⟩:=R
 rw [hE.sp,tn (by om)] at mo
 have htl:(s.getMem (W64 ((s54T nds).lb c+8*x))).toNat / 2 ^ 32=hd1 l.reverse:=by
  rw [BW,BVN (by om)];om
 rw [htl] at bw fz mo
 have hF:(s54T nds).F=0xfffca0:=rfl
 have keepA:∀ a,a < MEMORY_BYTES -> ¬ (0xfffca0+112 ≤ a /\ a < 0xfffca0+144) -> (a < Tab.sa p+8 \/ Tab.sa p+32 ≤ a) ->
     (a < (s54T nds).lb c+8*x \/ (s54T nds).lb c+8*x+8 ≤ a) ->
     (0 < hd1 l.reverse -> a < (s54T nds).eb c+24*(hd1 l.reverse - 1)+16 \/ (s54T nds).eb c+24*(hd1 l.reverse - 1)+24 ≤ a) ->
     t.getMem (W64 a)=s.getMem (W64 a):=by
  intro a ha h0 h2 h3 h4
  apply bOut mo ha
  intro r hr
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (rfl | rfl | rfl) | hr
  · dsimp only;om
  · rw [hs,← cp] at h2;om
  · exact h3
  · split_ifs at hr with hz
    · rw [List.mem_singleton.mp hr];exact h4 hz
    · simp at hr
 have keepC:∀ a,a < MEMORY_BYTES -> ¬ (0xfffca0+112 ≤ a /\ a < 0xfffca0+144) -> ¬ (S54Own (s54T nds) c a /\ ¬ (Tab.sa c ≤ a /\ a < Tab.sa c+32)) ->
     ¬ (Tab.sa p+8 ≤ a /\ a < Tab.sa p+32) -> t.getMem (W64 a)=s.getMem (W64 a):=by
  intro a ha h0 h1 h2
  refine keepA a ha h0 (by om) ?_ ?_
  · by_contra k
    exact h1 ⟨Or.inr ⟨hcN,Or.inr (Or.inl ⟨by om,by have:=mA;omega⟩)⟩,by rw [hs];omega⟩
  · intro hz;by_contra k
    exact h1 ⟨Or.inr ⟨hcN,Or.inl ⟨by om,by omega⟩⟩,by rw [hs];omega⟩
 have ownD:∀ a,S54Own (s54T nds) d a -> ¬ (Tab.sa d+8 ≤ a /\ a < Tab.sa d+32) ->
     t.getMem (W64 a)=s.getMem (W64 a):=fun a ho _ => by
  have sc:=s54Own_scr nds (by om) ho
  refine keepC a sc.2 (fun h => sc.1 (Or.inr (by rw [hF];exact h))) (fun ⟨hoc,_⟩ => hcd (s54T_sep nds c d a (by om) (by om) (by om) (by om) hoc ho)) fun k => ?_
  have:=s54T_sep nds p d a (by om) (by om) (by om) (by om) (Or.inl ⟨by om,by omega⟩) ho
  om
 have hjL:j ∉ List.range j:=by simp
 have hLL:∀ k ∈ List.range j,k < es.length:=fun k hk => by have:=List.mem_range.mp hk;om
 have LN:LnkM 32 ((s54T nds).lb c) ((s54T nds).eb c) m es.length j x l s t:=by
  rcases List.eq_nil_or_concat l with hl0 | ⟨l',z,hlz⟩
  · rw [hl0] at bw fz keepA
    have keep:∀ a,(s54T nds).eb c ≤ a -> a < S54_TAB_HI -> (a < (s54T nds).lb c+8*x \/ (s54T nds).lb c+8*x+8 ≤ a) ->
        t.getMem (W64 a)=s.getMem (W64 a):=fun a h1 h2 h3 =>
     keepA a (by om) (by om) (by rw [hs];om) h3 (by simp [hd1])
    refine ⟨?_,fun y hy hne => keep _ (by om) (by om) (by om),fun k hk => keep _ (by om) (by om) (by om),
     fun k hk => keep _ (by om) (by om) (by om),fun k hk => ?_⟩
    · rw [bw,if_pos (by rfl),hl0];congr 1;simp only [List.nil_append,hd1];ring
    · rw [hl0];simp only [List.getLast?_nil,reduceCtorEq,↓reduceIte,Nat.add_zero]
      unfold Sr.lw;rw [keep _ (by om) (by om) (by om)]
  · rw [List.concat_eq_append] at hlz
    have rz:hd1 l.reverse=z+1:=by rw [hlz,List.reverse_append];rfl
    rw [rz] at bw fz keepA
    have hz:z < j:=lL z (by rw [hlz];simp)
    rw [if_neg (by om)] at bw
    have fz:=fz (by om)
    rw [Nat.add_sub_cancel] at fz keepA
    have keep:∀ a,(s54T nds).eb c ≤ a -> a < S54_TAB_HI -> (a < (s54T nds).lb c+8*x \/ (s54T nds).lb c+8*x+8 ≤ a) ->
        (a < (s54T nds).eb c+24*z+16 \/ (s54T nds).eb c+24*z+24 ≤ a) -> t.getMem (W64 a)=s.getMem (W64 a) :=
     fun a h1 h2 h3 h4 => keepA a (by om) (by om) (by rw [hs];om) h3 (fun _ => h4)
    have hh:hd1 (l ++ [j])=hd1 l:=by rw [hlz];cases l' <;> rfl
    have z0:fld 32 s ((s54T nds).eb c) z=0:=last0 BC (by rw [hlz];simp)
    refine ⟨?_,fun y hy hne => keep _ (by om) (by om) (by om) (by om),fun k hk => keep _ (by om) (by om) (by om) (by om),
     fun k hk => keep _ (by om) (by om) (by om) (by om),fun k hk => ?_⟩
    · rw [bw,BW,BVN (by om),hh];congr 1;om
    · rw [hlz,List.getLast?_append,List.getLast?_singleton,Option.some_or]
      by_cases cz:z=k
      · subst cz
        rw [if_pos rfl];unfold Sr.lw
        rw [fz]
        exact or_fld (Or.inl rfl) (by om) z0
      · rw [if_neg (fun e => cz (Option.some.inj e)),Nat.add_zero];unfold Sr.lw
        rw [keep _ (by om) (by om) (by om) (by om)]
 have S:=LnkM.spec (L:=List.range j) (by om) LN (Or.inl rfl) hN.ents (by om) hj hLL List.nodup_range hjL (hN.nx j hj le_rfl) hN.bk
 have cntc:t.getMem (W64 (Tab.sa c))=s.getMem (W64 (Tab.sa c)) :=
  keepA _ (by rw [hs];om) (by rw [hs];om) (by rw [hs,hs];om) (by rw [hs];om) (fun _ => by rw [hs];om)
 have hND:=hD.frameW hdN ownD
 refine ⟨t,kst,cyc,hk75,run,pc,⟨⟨by rw [t8,cp],?_⟩,by rw [t24,hs,cp],t25⟩,?_,hND,?_,?_,regs,keepC,?_⟩
 · rw [t9,r9,rowc,← ad8];exact BitVec.add_sub_cancel _ _
 · refine ⟨cntc.trans hN.cnt,hN.room,by om,S.1,fun k hk hk' => ?_,fun k hk => ?_,?_⟩
   · rw [S.2.2.2 k hk (by simp;om)];exact hN.nx k hk (by om)
   · rw [S.2.2.1 48 (Or.inr rfl) (by dc) k hk];exact hN.us k hk
   · rw [List.range_succ];exact S.2.1
 · rw [hs,← cp];exact mP8
 · refine ⟨j,ps,rfl,by rw [hs,← cp];exact mP16,by rw [hs,← cp];exact mP24,?_⟩
   have hd':2*p+(st+1) % 2=d:=hd.symm
   rw [hd']
   refine DC.congr fun k hk => ?_
   have hk':k < rd:=psL k hk
   unfold fld Sr.lw
   rw [ownD _ (Or.inr ⟨hdN,Or.inl ⟨by om,by have:=hD.le;have:=hD.room;omega⟩⟩) (by rw [hs];om)]
 · intro a ha
   apply mo a
   intro r hr
   have w1:=ha (0x110000,S54_TAB_HI) (by simp)
   have w2:=ha ((s54T nds).F+112,(s54T nds).F+144) (by simp)
   dsimp only at w1 w2;rw [hF] at w2
   simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
   rcases hr with (rfl | rfl | rfl) | hr
   · dsimp only;om
   · dsimp only;om
   · dsimp only;have:=mA;om
   · split_ifs at hr with hz
     · rw [List.mem_singleton.mp hr];dsimp only;om
     · simp at hr
end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem lz_dec_val {n:Nat} (h:n+1 < 2 ^ 64):W64 (n+1)+18446744073709551615#64=W64 n:=by
 rw [← ad8 n 1,BitVec.add_assoc,show (W64 1+18446744073709551615#64)=0#64 from rfl,BVZ]
theorem SEnv.frameT {nds:List (List Node)} {s t:MachineState} (h:SEnv nds s)
    (hr:∀ r ∈ envRegs,t.getReg r=s.getReg r)
    (hm:∀ a,a < MEMORY_BYTES -> (a < 0x110000 \/ S54_TAB_HI ≤ a) -> ¬ (0xfffca0+112 ≤ a /\ a < 0xfffca0+144) ->
     t.getMem (W64 a)=s.getMem (W64 a)):SEnv nds t :=
 h.frameB hr fun a ha h' => hm a ha (by have:S54_TAB_HI=0xddf000:=rfl;om) (by om)
theorem rpA {cl:List Reg} {s t:MachineState} (h:RegsPreserved cl s t) (hc:∀ r ∈ cl,r ∈ allClob:=by decide) :
    RegsPreserved allClob s t:=h.mono hc
theorem lz_wait_same {T:Tab} {u v:MachineState} {i st:Nat} {q:List (Nat × Nat)} (h:∀ a,v.getMem a=u.getMem a)
    (hw:WaitAt T u i st q):WaitAt T v i st q:=by
 obtain ⟨y,ps,w1,w2,w3,w4⟩:=hw
 exact ⟨y,ps,w1,(h _).trans w2,(h _).trans w3,w4.congr fun k _ => by unfold fld Sr.lw;rw [h]⟩
set_option maxHeartbeats 4000000 in
theorem lz_put {nds:List (List Node)} {s:MachineState} (hpc:s.pc=ad MB 32) (hE:SEnv nds s)
    {p c d st rd n:Nat} {es ds:List PEnt} {e:PEnt} (h1:1 ≤ p) (h2:p < 412) (hc:c=2*p+st % 2) (hd:d=2*p+(st+1) % 2)
    (hA:AtS (s54T nds) s c es.length) (r10:s.getReg .x10=nodeLo0 e.v) (r11:s.getReg .x11=nodeLo1 e.v) (hv:nodeHiBit e.v=0)
    (r12:s.getReg .x12=W64 (e.li+2 ^ 16*e.ri)) (l0:e.li < 2 ^ 16) (l1:e.ri < 2 ^ 16)
    (hlt:es.length < (s54T nds).room c)
    (hN:S54NodeL (s54T nds) s c es.length es) (hD:S54NodeL (s54T nds) s d rd ds)
    (hn:s.getMem (W64 (Tab.sa p))=W64 n) (hst:s.getMem (W64 (Tab.sa p+8))=W64 st)
    (hst64:st+1 < 2 ^ 64) :
    ∃ t k cyc,k ≤ 91 /\ SafeSteps s54KgImage s k cyc t /\ t.pc=ad MB 17 /\ SEnv nds t /\ AtS (s54T nds) t p n /\
     S54NodeL (s54T nds) t c (es.length+1) (es ++ [e]) /\ S54NodeL (s54T nds) t d rd ds /\
     t.getMem (W64 (Tab.sa p+8))=W64 (st+1) /\
     WaitAt (s54T nds) t p (st+1) ((inResidue ((s54T nds).bt c) ds (List.range rd) (e.v.toNat % (s54T nds).bt c)).map
      fun k => if (st+1) % 2=1 then (es.length,k) else (k,es.length)) /\
     (∀ a,a < MEMORY_BYTES -> ¬ (0xfffca0+112 ≤ a /\ a < 0xfffca0+144) ->
      ¬ (S54Own (s54T nds) c a /\ ¬ (Tab.sa c+8 ≤ a /\ a < Tab.sa c+32)) ->
      ¬ (Tab.sa p+8 ≤ a /\ a < Tab.sa p+32) -> t.getMem (W64 a)=s.getMem (W64 a)) /\
     RegsPreserved allClob s t /\ MemEqOutside (S54Wr (s54T nds)) s t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hEH:S54_ENT_HI=0x58c000:=rfl
 have hTH:S54_TAB_HI=0xddf000:=rfl
 have hs:∀ i,Tab.sa i=0x110000+32*i:=fun _ => rfl
 have hcN:(s54T nds).Nd c:=⟨by om,by change c < 2*412;omega⟩
 have hdN:(s54T nds).Nd d:=⟨by om,by change d < 2*412;omega⟩
 obtain ⟨eb1,e8,e0,eB⟩:=s54_eb_ok nds hcN
 have hr1:=hN.room
 have hrc:=(s54_room_le nds hcN).1
 obtain ⟨s1,run1,pc1,ra1,rg1,m1⟩:=bcall (k:=32) (w:=0x674000ef#32) (off:=1652#21) (tgt:=S54_PC_ms_append)
  (by dc) (by dc) rfl (by dc) s hpc
 have E1:=hE.keepC rg1 (by dc) m1
 obtain ⟨⟨a8,a9⟩,a24,a25⟩:=hA
 have A1:AtS (s54T nds) s1 c es.length :=
  ⟨⟨(rg1 _ (by dc)).trans a8,(rg1 _ (by dc)).trans a9⟩,(rg1 _ (by dc)).trans a24,(rg1 _ (by dc)).trans a25⟩
 have N1:=hN.frameZ hcN fun a _ => m1 _
 obtain ⟨s2,run2,pc2,A2,N2,rg2,mo2⟩:=lz_app pc1 E1 hcN A1 N1 hlt ((rg1 _ (by dc)).trans r10) ((rg1 _ (by dc)).trans r11) hv
  ((rg1 _ (by dc)).trans r12) l0 l1
 have k2:∀ a,a < MEMORY_BYTES -> (a < (s54T nds).eb c+24*es.length \/ (s54T nds).eb c+24*(es.length+1) ≤ a) ->
     (a < Tab.sa c \/ Tab.sa c+8 ≤ a) -> s2.getMem (W64 a)=s.getMem (W64 a):=fun a ha h h' =>
  (bOut mo2 ha fun r hr => by
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
   rcases hr with rfl | rfl
   · exact h
   · exact h').trans (m1 _)
 have E2:=E1.frameT (fun r hr => rg2 r (by revert hr r;dc)) fun a ha h h' =>
  (bOut mo2 ha fun r hr => by
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
   rcases hr with rfl | rfl
   · dsimp only;om
   · dsimp only;rw [hs];om)
 obtain ⟨s3,⟨run3,pc3,rg3,m3⟩,x3⟩:=lz_dec s2 (by rw [pc2];exact ra1)
 obtain ⟨⟨b8,b9⟩,b24,b25⟩:=A2
 obtain ⟨s4,run4,pc4,ra4,rg4,m4⟩:=bcall (k:=34) (w:=0xf5000ef#32) (off:=2292#21) (tgt:=S54_PC_ms_read)
  (by dc) (by dc) rfl (by dc) s3 pc3
 have m34:∀ a,s4.getMem a=s2.getMem a:=fun a => (m4 a).trans (m3 a)
 have E4:=E2.keepC (cl:=[.x10,.x1]) (rg3.trans rg4 (fun r h => by simp only [List.mem_singleton] at h;subst h;dc) (fun r h => by simp only [List.mem_singleton] at h;subst h;dc)) (by dc) m34
 have N4:=N2.frameZ hcN fun a _ => m34 _
 have D4:=(hD.frameZ hdN fun a ho => by
  have sc:=s54Own_scr nds (by om) ho
  have:¬ S54Own (s54T nds) c a:=fun hoc => by
   have:=s54T_sep nds c d a (by om) (by om) (by om) (by om) hoc ho;om
  exact k2 a sc.2 (by by_contra k;exact this (Or.inr ⟨hcN,Or.inl ⟨by om,by omega⟩⟩))
   (by by_contra k;exact this (Or.inl ⟨by om,by omega⟩))).frameZ hdN fun a _ => m34 _
 have spn:∀ k,k < 32 -> s4.getMem (W64 (Tab.sa p+k))=s.getMem (W64 (Tab.sa p+k)):=fun k hk =>
  (m34 _).trans (k2 _ (by rw [hs];om) (by rw [hs];om) (by rw [hs,hs];om))
 have rd4:∀ r,r ≠ .x10 -> r ≠ .x1 -> s4.getReg r=s2.getReg r:=fun r h h' =>
  (rg4 r (by simp;exact h')).trans (rg3 r (by simp;exact h))
 obtain ⟨s5,k5,c5,hk5,run5,pc5,A5,N5,D5,st5,W5,rg5,fr5,mo5⟩:=lz_read pc4 E4 h1 (by om) hc hd
  (j:=es.length) (rd:=rd) (n:=n) (st:=st)
  ⟨(rd4 _ (by dc) (by dc)).trans b8,(rd4 _ (by dc) (by dc)).trans b9⟩
  (by rw [rg4 _ (by dc),x3,b25];exact lz_dec_val (by om))
  (by have:=spn 0 (by om);rw [Nat.add_zero] at this;rw [this];exact hn) (by rw [spn 8 (by om)];exact hst) hst64
  N4 (by simp) D4
 obtain ⟨s6,⟨run6,pc6,rg6,m6⟩⟩:=lz_jumpK s5 (by rw [pc5];exact ra4)
 have gl:(es ++ [e]).getD es.length default=e:=by rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self];rfl
 rw [gl] at W5
 refine ⟨s6,1+12+1+1+k5+1,1+18+1+1+c5+1,by om,
  ((((run1.trans run2).trans run3).trans run4).trans run5).trans run6,pc6,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · refine (E4.frameT (fun r hr => rg5 r (by revert hr r;dc)) fun a ha h h' => fr5 a ha h' ?_ ?_).keepC rg6 (by dc) m6
   · rintro ⟨ho,-⟩;have:=s54Own_range nds (by om) ho;om
   · rw [hs];om
 · obtain ⟨⟨c8,c9⟩,c24,c25⟩:=A5
   exact ⟨⟨(rg6 _ (by dc)).trans c8,(rg6 _ (by dc)).trans c9⟩,(rg6 _ (by dc)).trans c24,(rg6 _ (by dc)).trans c25⟩
 · exact N5.frameZ hcN fun a _ => m6 _
 · exact D5.frameZ hdN fun a _ => m6 _
 · rw [m6];exact st5
 · exact lz_wait_same m6 W5
 · intro a ha h0 hO hP
   rw [m6,fr5 a ha h0 (fun ⟨o,k⟩ => hO ⟨o,fun k' => k ⟨by om,k'.2⟩⟩) hP,m34]
   refine k2 a ha ?_ ?_
   · by_contra k;exact hO ⟨Or.inr ⟨hcN,Or.inl ⟨by om,by omega⟩⟩,by rw [hs];omega⟩
   · by_contra k;exact hO ⟨Or.inl ⟨by om,by omega⟩,by omega⟩
 · exact ((((rpA rg1).trans (rpA rg2) (fun _ h => h) (fun _ h => h)).trans (rpA rg3) (fun _ h => h) (fun _ h => h)).trans
    (rpA rg4) (fun _ h => h) (fun _ h => h)).trans ((rpA rg5).trans (rpA rg6) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
 · intro a ha
   have w1:=ha (0x110000,S54_TAB_HI) (by simp)
   dsimp only at w1
   rw [m6,mo5 a ha,m34,mo2 a (fun r hr => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · dsimp only;om
    · dsimp only;rw [hs];om),m1]
end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem lz_wc0 {b:Nat} {hb:1 ≤ b} {kind layer w i1 i2 st:Nat} {ns:List Node} (h:W64 w=0#64) :
    wireCircuit b hb kind layer w i1 i2 st ns=wireCircuit b hb kind layer 0 i1 i2 st ns:=by
 unfold wireCircuit;simp only [h]
theorem lz_w6 (nds:List (List Node)) {d:Nat} (hd:d ≠ 9):(s54T nds).w d 6=s54W d 6:=by
 show (if d=9 /\ 6=6 then _ else _)=_
 rw [if_neg];om
theorem SEnv.frameN {nds:List (List Node)} {s t:MachineState} (h:SEnv nds s)
    (hr:∀ r ∈ envRegs,t.getReg r=s.getReg r)
    (hm:∀ a,a < MEMORY_BYTES -> (0x70000 ≤ a /\ a < 511488 /\ a % 128 ≠ 0 \/ 0xfffd30 ≤ a) ->
     t.getMem (W64 a)=s.getMem (W64 a))
    (z8:t.getMem 0x1008#64=0#64) (z48:t.getMem 0x1030#64=0#64) (z56:t.getMem 0x1038#64=0#64):SEnv nds t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 refine ⟨(hr _ (by dc)).trans h.sp,(hr _ (by dc)).trans h.gp,(hr _ (by dc)).trans h.s2,
  (hr _ (by dc)).trans h.s3,(hr _ (by dc)).trans h.s4,(hr _ (by dc)).trans h.s5,
  (hr _ (by dc)).trans h.s6,(hr _ (by dc)).trans h.s7,fun i hi => ?_,
  TipStaged128.frame h.stg fun a a1 a2 a3 => hm a (by om) (Or.inl ⟨a1,a2,a3⟩),z8,z48,z56⟩
 have:=h.tab i hi
 rw [show (0xfffd30#64:Word)=W64 0xfffd30 from rfl,ad8] at this ⊢
 rw [hm _ (by om) (Or.inr (by om))];exact this
theorem lz_pload {nds:List (List Node)} {s:MachineState} (hpc:s.pc=ad MB 25) (hE:SEnv nds s)
    {i st n:Nat} {p:Nat × Nat} {q:List (Nat × Nat)} (h1:1 ≤ i) (h2:i < 412) (hA:AtS (s54T nds) s i n)
    (hst:s.getMem (W64 (Tab.sa i+8))=W64 st) (hst64:st < 2 ^ 64)
    (hW:WaitAt (s54T nds) s i st (p :: q)) (hp1:p.1 < 2 ^ 16) (hp2:p.2 < 2 ^ 16) :
    ∃ t k,k ≤ 13 /\ SafeSteps s54KgImage s k k t /\ t.pc=ad MB (if i=1 then 36 else 28) /\
     t.getReg .x10=W64 p.1 /\ t.getReg .x11=W64 p.2 /\
     RegsPreserved [.x1,.x5,.x6,.x10,.x11] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hs:Tab.sa i=0x110000+32*i:=rfl
 obtain ⟨e,j,ps,hp,hq,w16,w24,-,-⟩:=hW.cons
 obtain ⟨s1,run1,pc1,ra1,rg1,m1⟩:=bcall (k:=25) (w:=0xb1000ef#32) (off:=2224#21) (tgt:=S54_PC_ms_pair)
  (by dc) (by dc) rfl (by dc) s hpc
 have x24:s1.getReg .x24=W64 (Tab.sa i):=(rg1 _ (by dc)).trans hA.2.1
 have ok:∀ k,k < 32 -> k % 8=0 -> safeAccessValid (s1.getReg .x24+W64 k) 8=true:=fun k hk h8 => by
  rw [x24,ad8];exact ok_lo (by rw [hs];om) (by rw [hs];om)
 obtain ⟨s2,k2,hk2,run2,pc2,⟨v10,v11⟩,rg2,m2⟩:=s54_ms_pair_safe s1 pc1 (ok 8 (by om) rfl) (ok 16 (by om) rfl) (ok 24 (by om) rfl)
 rw [ra1] at pc2
 obtain ⟨s3,⟨run3,pc3,rg3,m3⟩⟩:=lz_branchP s2 pc2
 have x8:s2.getReg .x8=W64 i:=(rg2 _ (by dc)).trans ((rg1 _ (by dc)).trans hA.1.1)
 have hif:(if s2.getReg .x8=1#64 then 36 else 28)=(if i=1 then 36 else 28):=by
  rw [x8];by_cases c:i=1
  · subst c;rfl
  · rw [if_neg (ne' (by om) (by om) c),if_neg c]
 rw [hif] at pc3
 have g8:s1.getMem (s1.getReg .x24+8#64)=W64 st:=by rw [x24,ad8,m1];exact hst
 have g16:s1.getMem (s1.getReg .x24+16#64)=W64 e:=by rw [x24,ad8,m1];exact w16
 have g24:s1.getMem (s1.getReg .x24+24#64)=W64 (j+1):=by rw [x24,ad8,m1];exact w24
 rw [g8,g16,g24] at v10 v11
 have hj:j < 2 ^ 16:=by split_ifs at hp <;> (rw [hp] at hp1 hp2;dsimp only at hp1 hp2;om)
 rw [lz_dec_val (by om)] at v10 v11
 refine ⟨s3,1+k2+2,by om,(run1.trans run2).trans run3,pc3,?_,?_,
  (rg1.trans rg2 (by dc) (by dc)).trans rg3 (fun _ h => h) (by dc),fun a => (m3 a).trans ((m2 a).trans (m1 a))⟩
 · rw [rg3 _ (by dc),v10]
   by_cases c:st % 2=1
   · rw [if_pos c] at hp;rw [hp,if_pos (fun h => by have:=(and1_iff st hst64).mp h;om)]
   · rw [if_neg c] at hp;rw [hp,if_neg (fun h => h ((and1_iff st hst64).mpr (by om)))]
 · rw [rg3 _ (by dc),v11]
   by_cases c:st % 2=1
   · rw [if_pos c] at hp;rw [hp,if_pos (fun h => by have:=(and1_iff st hst64).mp h;om)]
   · rw [if_neg c] at hp;rw [hp,if_neg (fun h => h ((and1_iff st hst64).mpr (by om)))]
theorem lz_shl1 (n:Nat) (h:n < 2 ^ 62):W64 n <<< 1=W64 (2*n):=by
 apply BVE
 rw [BitVec.toNat_shiftLeft,BVN (by om),BVN (by om),Nat.shiftLeft_eq]
 om
theorem chain_lt16 {f:Nat} {s:MachineState} {eb:Nat}:∀ {l:List Nat},hd1 l < 2 ^ 16+1 -> Chain f s eb l -> ∀ k ∈ l,k < 2 ^ 16
 | [],_,_,k,hk => absurd hk List.not_mem_nil
 | x :: l,h0,⟨h1,h2⟩,k,hk => by
  rcases List.mem_cons.mp hk with rfl | hk
  · simp only [hd1] at h0;om
  · have:fld f s eb x < 2 ^ 16:=Nat.mod_lt _ (by dc)
    exact chain_lt16 (by om) h2 k hk
theorem lz_nm {l l':List Reg} (hsub:∀ x ∈ l,x ∈ l') {r:Reg} (h:r ∉ l'):r ∉ l:=fun h' => h (hsub r h')
set_option maxHeartbeats 8000000 in
theorem lz_pair {nds:List (List Node)} {c:Ctx} (plain:Signer.Plain c) {s:MachineState} (hpc:s.pc=ad MB 25)
    (hE:SEnv nds s) {i st n k x:Nat} {p:Nat × Nat} {q:List (Nat × Nat)} {l r:PSt} (h1:2 ≤ i) (h2:i < 412)
    (hA:AtS (s54T nds) s i n) (hq:IsAsk (c.ask k x 0) ((s54T nds).hdJ i) (s54T nds).x2)
    (hst:s.getMem (W64 (Tab.sa i+8))=W64 st) (hst64:st < 2 ^ 64)
    (hW:WaitAt (s54T nds) s i st (p :: q))
    (hl:EntsAt s ((s54T nds).eb (2*i)) l.es) (hr:EntsAt s ((s54T nds).eb (2*i+1)) r.es)
    (ll:l.es.length ≤ (s54T nds).room (2*i)) (lr:r.es.length ≤ (s54T nds).room (2*i+1))
    (p1:p.1 < l.es.length) (p2:p.2 < r.es.length) :
    AmtS s (askP c k x l r p) 80 fun t e _ m => m=1 /\ t.pc=ad MB 32 /\ SEnv nds t /\ AtS (s54T nds) t i n /\
     Z.ERegs t e /\ e.li=p.1 /\ e.ri=p.2 /\ WaitAt (s54T nds) t i st q /\
     LzSame nds (fun a => Tab.sa i+24 ≤ a /\ a < Tab.sa i+32) s t /\ LzKeep nds s t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hVH:VM_HI=0xfc0000:=rfl
 have hEH:S54_ENT_HI=0x58c000:=rfl
 have hTH:S54_TAB_HI=0xddf000:=rfl
 have hSP:S54_SP_F=0xfffca0:=rfl
 have hs:Tab.sa i=0x110000+32*i:=rfl
 have hF:(s54T nds).F=0xfffca0:=rfl
 have nl:(s54T nds).Nd (2*i):=⟨by om,by change 2*i < 2*412;omega⟩
 have nr:(s54T nds).Nd (2*i+1):=⟨by om,by change 2*i+1 < 2*412;omega⟩
 obtain ⟨ebl1,el8,el0,elB⟩:=s54_eb_ok nds nl
 obtain ⟨ebr1,er8,er0,erB⟩:=s54_eb_ok nds nr
 have lg:=log2_kid54 (i:=i) (e:=0) (by om) (by om)
 have lg':=log2_kid54 (i:=i) (e:=1) (by om) (by om)
 rw [Nat.add_zero] at lg
 have rml:=(s54_room_le nds nl).1
 have rmr:=(s54_room_le nds nr).1
 have lgi:i.log2 < 9:=by
  have:=(Nat.log2_lt (by om)).mpr (show i < 2 ^ 9 by om);om
 rw [lg,w_ne6 nds (by om),w_ne6 nds (by om)] at ebl1
 rw [lg',w_ne6 nds (by om),w_ne6 nds (by om)] at ebr1
 obtain ⟨s1,k1,hk1,run1,pc1,x10,x11,rg1,m1⟩:=lz_pload hpc hE (by om) h2 hA hst hst64 hW (by om) (by om)
 rw [if_neg (by om)] at pc1
 obtain ⟨s2,run2,pc2,ra2,rg2,m2⟩:=bcall (k:=28) (w:=0xcd000ef#32) (off:=2252#21) (tgt:=S54_PC_ms_next_pair)
  (by dc) (by dc) rfl (by dc) s1 pc1
 have rk:∀ r,r ∉ [Reg.x1,.x5,.x6,.x10,.x11] -> s2.getReg r=s.getReg r:=fun r hr =>
  (rg2 r (fun h => hr (by simp only [List.mem_singleton] at h;subst h;dc))).trans (rg1 r hr)
 have M2:∀ a,s2.getMem a=s.getMem a:=fun a => (m2 a).trans (m1 a)
 obtain ⟨kind,layer,w,i1,i2,stp,hhd,hw1,hqq⟩:=hq
 have w0:W64 w=0#64:=hw1.symm.trans rfl
 have x8:s2.getReg .x8=W64 i:=(rk _ (by dc)).trans hA.1.1
 have x9:s2.getReg .x9=W64 ((s54T nds).row i):=(rk _ (by dc)).trans hA.1.2
 have x24:s2.getReg .x24=W64 (Tab.sa i):=(rk _ (by dc)).trans hA.2.1
 have rowv:(s54T nds).row i=0xfffd30+64*i.log2:=rfl
 have rowk:(s54T nds).row (2*i)=(s54T nds).row i+64:=by
  show 0xfffd30+64*(2*i).log2=_;rw [lg,rowv];ring
 have Wk:∀ j,j < 8 -> s2.getMem (s2.getReg .x9+W64 (64+8*j))=s54W (i.log2+1) j:=fun j hj => by
  rw [x9,ad8,M2,← Nat.add_assoc,← rowk,rowW54 hE (by om) (by om) hj,lg]
 have W0:=Wk 0 (by om)
 have W1:=Wk 1 (by om)
 have W6:s2.getMem (s2.getReg .x9+48#64)=s54W i.log2 6:=by
  rw [x9,show (48#64:Word)=W64 (8*6) from rfl,ad8,M2,rowW54 hE (by om) (by om) (by om)]
 simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at W0 W1
 obtain ⟨⟨L0,L1,LH⟩,-⟩:=hl p.1 p1
 obtain ⟨⟨R0,R1,RH⟩,-⟩:=hr p.2 p2
 have hebL:((s2.getReg .x8 <<< 1)*s2.getMem (s2.getReg .x9+72#64)+s2.getMem (s2.getReg .x9+64#64)) +
     W64 p.1*24#64=W64 ((s54T nds).eb (2*i)+24*p.1):=by
  rw [x8,lz_shl1 i (by om),W0,W1,BitVec.mul_comm,ebl1,← ad8,BitVec.mul_comm,← BitVec.ofNat_mul]
 have hebR:((s2.getReg .x8 <<< 1)*s2.getMem (s2.getReg .x9+72#64)+s2.getMem (s2.getReg .x9+64#64)) +
     W64 p.2*24#64+s2.getMem (s2.getReg .x9+72#64)=W64 ((s54T nds).eb (2*i+1)+24*p.2):=by
  rw [x8,lz_shl1 i (by om),W0,W1,← ad8,← ebr1,← ad8 (2*i) 1,BitVec.mul_add,BitVec.mul_one,
   show W64 (24*p.2)=W64 p.2*24#64 by rw [Nat.mul_comm,BitVec.ofNat_mul]]
  ac_rfl
 have hsp:=hE.sp
 rw [← rk _ (by dc)] at hsp
 have okh:∀ j,j < 10 -> safeAccessValid (s2.getReg .x9+W64 (8*j)) 8=true:=fun j hj => by
  rw [x9,ad8,rowv];exact ok_hi (by om) (by om) (by om)
 have H:=s54_ms_next_pair_safe s2 pc2 kind layer i1 i2 stp (l.at' p.1) (r.at' p.2) p.1 p.2
  ((s54T nds).eb (2*i)+24*p.1) ((s54T nds).eb (2*i+1)+24*p.2)
  ((rk _ (by dc)).trans hE.gp) ((rk _ (by dc)).trans hE.s2) ((M2 _).trans hE.z8) ((M2 _).trans hE.z48) ((M2 _).trans hE.z56)
  LH RH ((rg2 _ (by dc)).trans x10) ((rg2 _ (by dc)).trans x11) (by om) (by om)
  (by rw [hsp,tn (by om)];om) (by rw [hsp,tn (by om)];om) (by rw [hsp,tn (by om)];om)
  (okh 6 (by om)) (okh 8 (by om)) (okh 9 (by om))
  (fun j hj => by
   rw [x9,hsp,ad8,ad8,ad8,ad8,rowv]
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
   exact ⟨ne' (by om) (by om) (by om),ne' (by om) (by om) (by om),ne' (by om) (by om) (by om)⟩)
  hebL hebR (by om) (by om) (by om) (by om)
  (by rw [x24,tn (by om),hs];om) (by rw [x24,tn (by om),hs];om) (by rw [x24,tn (by om),hs];om)
  (by rw [x9,x24,ad8,ad8,rowv,hs];exact ne' (by om) (by om) (by om))
  (by rw [x24,ad8,hs];exact ⟨ne' (by om) (by om) (by om),ne' (by om) (by om) (by om)⟩)
  (by rw [x24,ad8,hs];exact ⟨ne' (by om) (by om) (by om),ne' (by om) (by om) (by om)⟩)
  ((M2 _).trans L0) ((M2 _).trans L1) ((M2 _).trans R0) ((M2 _).trans R1)
  (by rw [x8,W6,← lz_w6 nds (by om)];exact hhd)
 dsimp only at H
 obtain ⟨e0,j0,ps,hp,hqs,w16,w24,fj,cj⟩:=hW.cons
 have g8:s2.getMem (s2.getReg .x24+8#64)=W64 st:=by rw [x24,ad8,M2];exact hst
 have hodd:((s2.getMem (s2.getReg .x24+8#64) &&& 1#64) ≠ 0#64) <-> st % 2=1:=by
  rw [g8];constructor
  · intro h;by_contra h';exact h ((and1_iff st hst64).mpr (by om))
  · intro h h';have:=(and1_iff st hst64).mp h';om
 have hnx:∀ v:Word,v=W64 ((s2.getMem (W64 ((if (s2.getMem (s2.getReg .x24+8#64) &&& 1#64) ≠ 0#64
     then (s54T nds).eb (2*i+1)+24*p.2 else (s54T nds).eb (2*i)+24*p.1)+16))).toNat / 2 ^ 32 % 2 ^ 16) ->
     v=W64 (hd1 ps):=by
  intro v hv
  rw [hv,← fj]
  by_cases cc:st % 2=1
  · rw [if_pos (hodd.mpr cc)];rw [if_pos cc] at hp;rw [hp];rw [cc];unfold fld Sr.lw;rw [M2]
  · rw [if_neg (fun h => cc (hodd.mp h))];rw [if_neg cc] at hp;rw [hp,show st % 2=0 by om]
    unfold fld Sr.lw;rw [M2];rfl
 have pl:∀ k i a,c.finish k i a=pure (merkleNodeOf a,0):=plain
 have hask:askP c k x l r p=hQuery (wireCircuit 1 le_rfl kind layer 0 i1 i2 stp [l.at' p.1,r.at' p.2]) >>=
     fun a => pure (⟨merkleNodeOf a,p.1,p.2,0⟩:PEnt):=by
  simp only [askP,pl,pure_bind,hqq,lz_wc0 w0]
 rw [hask]
 have H':=AmtS.of_run (k1:=60) (n:=1) (Q:=fun t a _ bl => bl=1 /\ t.pc=ad MB 29 /\
     t.getReg .x10=nodeLo0 (merkleNodeOf a) /\ t.getReg .x11=nodeLo1 (merkleNodeOf a) /\
     t.getReg .x12=W64 (p.1+p.2*2 ^ 16) /\
     t.getMem (W64 (Tab.sa i+24))=W64 (hd1 ps) /\
     t.getMem 0x1008#64=0#64 /\ t.getMem 0x1030#64=0#64 /\ t.getMem 0x1038#64=0#64 /\
     RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x15,.x16,.x28,.x29] s2 t /\
     MemEqOutside [(0xfffca0+120,0xfffca0+144),(Tab.sa i+24,Tab.sa i+32),
      (0x1000,0x1008),(0x1010,0x1030),(0x1040,0x1060)] s2 t) H le_rfl
  (fun t a c ⟨h1,h2,h3,h4,h5,z1,z2,z3,h9,h10,_,_,hb,_⟩ _ => by
   rw [hsp,x24,tn (by om),tn (by om)] at h10
   have h5':=hnx _ h5
   rw [x24,ad8] at h5'
   exact ⟨hb,rfl,by rw [h1,ra2],h2,h3,h4,h5',z1,z2,z3,h9,h10⟩)
 refine (AmtS.steps (k1:=14) (K:=66) (run1.trans run2) (by om) (AmtS.bind H' (by om) ?_)).mono (by om)
  fun _ _ _ _ _ h => h
 rintro s3 a k3 n3 hk3 ⟨hb3,pc3,v10,v11,v12,v24,z1,z2,z3,g3,o3⟩
 obtain ⟨s4,⟨run4,pc4,rg4,m4⟩⟩:=lz_jumpJ s3 pc3
 refine (AmtS.steps (k1:=1) (K:=0) run4 le_rfl (AmtS.pure ?_)).mono (by om) fun _ _ _ _ _ h => h
 have O:∀ a:Word,(a.toNat < 0xfffca0+120 \/ 0xfffca0+144 ≤ a.toNat) -> (a.toNat < Tab.sa i+24 \/ Tab.sa i+32 ≤ a.toNat) ->
     (a.toNat < 0x1000 \/ 0x1060 ≤ a.toNat) -> s4.getMem a=s.getMem a:=fun a h1 h2 h3 => by
  rw [m4,o3 a (by simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq];om),M2]
 have On:∀ a,a < MEMORY_BYTES -> (a < 0xfffca0+120 \/ 0xfffca0+144 ≤ a) -> (a < Tab.sa i+24 \/ Tab.sa i+32 ≤ a) ->
     (a < 0x1000 \/ 0x1060 ≤ a) -> s4.getMem (W64 a)=s.getMem (W64 a):=fun a ha h1 h2 h3 =>
  O _ (by rw [tn ha.le];exact h1) (by rw [tn ha.le];exact h2) (by rw [tn ha.le];exact h3)
 have R4:∀ r,r ∉ [Reg.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x15,.x16,.x28,.x29] -> s4.getReg r=s.getReg r :=
  fun r hr => by
   rw [rg4 r (by simp),g3 r (lz_nm (l':=[Reg.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x15,.x16,.x28,.x29]) (by dc) hr),
    rk r (lz_nm (l':=[Reg.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x15,.x16,.x28,.x29]) (by dc) hr)]
 refine ⟨by om,pc4,?_,?_,?_,rfl,rfl,?_,?_,?_,?_⟩
 · exact SEnv.frameN hE (fun r hr => R4 r (by revert hr r;dc))
    (fun a ha h => On a ha (by om) (by rw [hs];om) (by om)) (by rw [m4];exact z1) (by rw [m4];exact z2) (by rw [m4];exact z3)
 · exact ⟨⟨(R4 _ (by dc)).trans hA.1.1,(R4 _ (by dc)).trans hA.1.2⟩,(R4 _ (by dc)).trans hA.2.1,(R4 _ (by dc)).trans hA.2.2⟩
 · refine ⟨(rg4 _ (by dc)).trans v10,(rg4 _ (by dc)).trans v11,merkle_hiBit_zero (inMerkle_merkleNodeOf a),?_,
    by dsimp only;om,by dsimp only;omega⟩
   rw [rg4 _ (by dc),v12,Nat.mul_comm]
 · refine ⟨e0,ps,hqs,(On _ (by rw [hs];om) (by om) (by om) (by om)).trans w16,by rw [m4];exact v24,?_⟩
   refine cj.congr fun k hk => ?_
   have:=chain_lt16 (by have:fld 32 s ((s54T nds).eb (2*i+st % 2)) j0 < 2 ^ 16:=Nat.mod_lt _ (by dc);rw [fj] at this;om) cj k hk
   have e2:(s54T nds).eb (2*i+st % 2) ≥ 0x190000 /\ (s54T nds).eb (2*i+st % 2)+24*2 ^ 16 ≤ S54_TAB_HI:=by
    rcases Nat.mod_two_eq_zero_or_one st with h | h <;> simp only [h,Nat.add_zero] <;> constructor <;> om
   unfold fld Sr.lw
   rw [On _ (by om) (by om) (by rw [hs];om) (by om)]
 · intro a ha h0 hnz hA'
   unfold Scr at h0;rw [hF] at h0
   exact On a ha (by om) (by om) (by om)
 · exact fun r hr => R4 r fun h => hr ((by decide:∀ x ∈ [Reg.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x15,.x16,.x28,.x29],x ∈ allClob) r h)
 · intro a ha
   have a0:=ha (0x1000,0x1060) (by simp)
   have a1:=ha (0x110000,S54_TAB_HI) (by simp)
   have a2:=ha ((s54T nds).F+112,(s54T nds).F+144) (by simp)
   dsimp only at a0 a1 a2;rw [hF] at a2
   exact O a (by om) (by rw [hs];om) (by om)
end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000 in
theorem lz_putS {nds:List (List Node)} {s:MachineState} {p st n:Nat} {e:PEnt} {es ds:List PEnt}
    (hpc:s.pc=ad MB 32) (hE:SEnv nds s) (h1:1 ≤ p) (h2:p < 412)
    (hA:AtS (s54T nds) s (2*p+st % 2) es.length) (hR:Z.ERegs s e)
    (hlt:es.length < (s54T nds).room (2*p+st % 2)) (hl:es.length=st / 2) (hd:ds.length=(st+1) / 2)
    (hN:S54NodeL (s54T nds) s (2*p+st % 2) es.length es) (hD:S54NodeL (s54T nds) s (2*p+(st+1) % 2) ds.length ds)
    (hn:s.getMem (W64 (Tab.sa p))=W64 n) (hst:s.getMem (W64 (Tab.sa p+8))=W64 st)
    (hst64:st+1 < 2 ^ 64) :
    ∃ t m k,m ≤ 91 /\ SafeSteps s54KgImage s m k t /\ t.pc=ad MB 17 /\ SEnv nds t /\ AtS (s54T nds) t p n /\
     S54NodeL (s54T nds) t (2*p+st % 2) (es.length+1) (es ++ [e]) /\
     t.getMem (W64 (Tab.sa p+8))=W64 (st+1) /\
     WaitAt (s54T nds) t p (st+1) (if st % 2=0 then newP ((s54T nds).bt (2*p)) (es ++ [e]) ds st
      else newP ((s54T nds).bt (2*p)) ds (es ++ [e]) st) /\
     LzSame nds (fun a => (S54Own (s54T nds) (2*p+st % 2) a /\ ¬ (Tab.sa (2*p+st % 2)+8 ≤ a /\ a < Tab.sa (2*p+st % 2)+32)) \/
      (Tab.sa p+8 ≤ a /\ a < Tab.sa p+32)) s t /\ LzKeep nds s t:=by
 obtain ⟨r10,r11,hv,r12,l0,l1⟩:=hR
 obtain ⟨t,k,cyc,hk,run,pc,E,A,N,-,st1,W,fr,rg,mo⟩:=lz_put hpc hE h1 h2 rfl rfl hA r10 r11 hv r12 l0 l1 hlt hN hD hn hst hst64
 refine ⟨t,k,cyc,hk,run,pc,E,A,N,st1,?_,fun a ha h0 _ hA' => fr a ha (fun h => h0 (Or.inr h)) (fun h => hA' (Or.inl h)) (fun h => hA' (Or.inr h)),rg,mo⟩
 have hcN:(s54T nds).Nd (2*p+st % 2):=⟨by om,by change _ < 2*412;omega⟩
 have btc:(s54T nds).bt (2*p+st % 2)=(s54T nds).bt (2*p):=by
  rcases Nat.mod_two_eq_zero_or_one st with h | h
  · rw [h];rfl
  · rw [h]
    have hx:(2*p) ^^^ 1=2*p+1:=by
     have a1:(2*p ^^^ 1) / 2=(2*p) / 2:=by rw [Nat.xor_div_two];simp
     have a2:(2*p ^^^ 1) % 2=(2*p+1) % 2:=Nat.xor_mod_two_eq
     om
    have:=(s54_mod_ok nds (i:=2*p) ⟨by om,by change _ < 2*412;omega⟩).2.2.1
    rw [hx] at this;exact this
 rw [btc] at W
 rcases Nat.mod_two_eq_zero_or_one st with h | h
 · rw [if_pos h,newP_eq _ _ _ _ (by rw [if_pos h,List.length_append];simp;om)]
   simp only [if_pos h]
   rw [List.getD_append_right _ _ _ _ (by om),show st / 2 - es.length=0 by om,
    show min (st / 2) ds.length=ds.length by om]
   convert W using 2
   · funext k;rw [if_pos (by om),hl]
   · rfl
 · rw [if_neg (by om),newP_eq _ _ _ _ (by rw [if_neg (by om),List.length_append];simp;om)]
   simp only [if_neg (show ¬ st % 2=0 by om)]
   rw [List.getD_append_right _ _ _ _ (by om),show st / 2 - es.length=0 by om,
    show min (st / 2+1) ds.length=ds.length by om]
   convert W using 2
   · funext k;rw [if_neg (by om),hl]
   · rfl
end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem lz_s54N82:s54N 8 2=13:=by dc
theorem lz_capv (nds:List (List Node)) {i:Nat} (h2:2 ≤ i) (hi:i < 412) :
    (if i < 206 then s54W i.log2 2 else 13#64).toNat=(s54T nds).cap i:=by
 show _=s54Cap i
 unfold s54Cap
 by_cases c:i < 206
 · rw [if_pos c,if_neg (by om)];rfl
 · rw [if_neg c]
   by_cases c':i < 256
   · rw [if_pos ⟨by om,c'⟩];rfl
   · rw [if_neg (by om)]
     have:i.log2=8:=(Nat.log2_eq_iff (by om)).2 ⟨by om,by omega⟩
     rw [this,lz_s54N82];rfl
theorem lz_capB {nds:List (List Node)} {s:MachineState} (hpc:s.pc=ad MB 15) (hE:SEnv nds s) {i n:Nat}
    (h2:2 ≤ i) (hi:i < 412) (hA:AtS (s54T nds) s i n) (hn:n < 2 ^ 64) :
    ∃ t k,k ≤ 6 /\ SafeSteps s54KgImage s k k t /\ t.pc=ad MB (if (s54T nds).cap i ≤ n then 79 else 17) /\
     SEnv nds t /\ AtS (s54T nds) t i n /\ RegsPreserved [.x1,.x5] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hVH:VM_HI=0xfc0000:=rfl
 obtain ⟨s1,run1,pc1,ra1,rg1,m1⟩:=bcall (k:=15) (w:=0x55c000ef#32) (off:=1372#21) (tgt:=S54_PC_ms_fix_cap)
  (by dc) (by dc) rfl (by dc) s hpc
 have rowv:(s54T nds).row i=0xfffd30+64*i.log2:=rfl
 have lgi:i.log2 < 9:=by
  have:=(Nat.log2_lt (by om)).mpr (show i < 2 ^ 9 by om);om
 have x9:s1.getReg .x9=W64 ((s54T nds).row i):=(rg1 _ (by dc)).trans hA.1.2
 obtain ⟨s2,k2,hk2,run2,pc2,x5,rg2,m2⟩:=s54_ms_fix_cap_safe s1 pc1 i (by om) ((rg1 _ (by dc)).trans hA.1.1)
  ((rg1 _ (by dc)).trans hE.s7) (fun _ => by rw [x9,ad8,rowv];exact ok_hi (by om) (by om) (by om))
 rw [ra1] at pc2
 obtain ⟨s3,⟨run3,pc3,rg3,m3⟩⟩:=lz_branchC s2 pc2
 have w2:s1.getMem (s1.getReg .x9+16#64)=s54W i.log2 2:=by
  rw [x9,show (16#64:Word)=W64 (8*2) from rfl,ad8,m1,rowW54 hE (by om) (by om) (by om)]
 rw [w2] at x5
 have e:(if ¬ (s2.getReg .x25).toNat < (s2.getReg .x5).toNat then 79 else 17)=(if (s54T nds).cap i ≤ n then 79 else 17):=by
  rw [x5,lz_capv nds h2 hi,rg2 _ (by dc),rg1 _ (by dc),hA.2.2,BVN hn]
  by_cases c:(s54T nds).cap i ≤ n
  · rw [if_pos (by om),if_pos c]
  · rw [if_neg (by om),if_neg c]
 rw [e] at pc3
 have rg:RegsPreserved [.x1,.x5] s s3:=(rg1.trans rg2 (by dc) (by dc)).trans rg3 (fun _ h => h) (by dc)
 have mm:∀ a,s3.getMem a=s.getMem a:=fun a => (m3 a).trans ((m2 a).trans (m1 a))
 exact ⟨s3,1+k2+1,by om,(run1.trans run2).trans run3,pc3,hE.keepC rg (by dc) mm,
  ⟨⟨(rg _ (by dc)).trans hA.1.1,(rg _ (by dc)).trans hA.1.2⟩,(rg _ (by dc)).trans hA.2.1,(rg _ (by dc)).trans hA.2.2⟩,
  rg,mm⟩
theorem lz_tipB {nds:List (List Node)} {s:MachineState} (hpc:s.pc=ad MB 30) (hE:SEnv nds s) {i n:Nat}
    (hA:AtS (s54T nds) s i n) (hn:n < 2 ^ 64) :
    ∃ t,LzBlk 1 (if 5 ≤ n then 79 else 31) [] s t:=by
 obtain ⟨t,h⟩:=lz_branchT s hpc
 have e:(if ¬ (s.getReg .x25).toNat < (s.getReg .x21).toNat then 79 else 31)=(if 5 ≤ n then 79 else 31):=by
  rw [hA.2.2,hE.s5,BVN hn]
  by_cases c:5 ≤ n
  · rw [if_pos (by simp;om),if_pos c]
  · rw [if_neg (by simp;om),if_neg c]
 exact ⟨t,e ▸ h⟩
theorem lz_lookB {nds:List (List Node)} {s:MachineState} (hpc:s.pc=ad MB 17) {i h:Nat}
    (hi:i < 412) (r24:s.getReg .x24=W64 (Tab.sa i))
    (hh:s.getMem (W64 (Tab.sa i+24))=W64 h) (h64:h < 2 ^ 64) :
    ∃ t,LzBlk 2 (if h=0 then 19 else 25) [.x7] s t:=by
 have hs:Tab.sa i=0x110000+32*i:=rfl
 obtain ⟨t,H⟩:=lz_look s hpc (by rw [r24,ad8];exact ok_lo (by rw [hs];om) (by rw [hs];have:VM_LO=0xf80000:=rfl;om))
 have e:(if s.getMem (s.getReg .x24+24#64)=0#64 then 19 else 25)=(if h=0 then 19 else 25):=by
  rw [r24,ad8,hh]
  by_cases c:h=0
  · subst c;rfl
  · rw [if_neg (fun e => c (by have:=congrArg BitVec.toNat e;rwa [BVN h64] at this)),if_neg c]
 exact ⟨t,e ▸ H⟩
theorem lz_and1 (st:Nat) (h:st < 2 ^ 64):W64 st &&& 1#64=W64 (st % 2):=by
 apply BVE
 rw [BitVec.toNat_and,BVN h,show (1#64:Word).toNat=1 from rfl,Nat.and_one_is_mod,
  BVN (by om)]
theorem lz_downB {nds:List (List Node)} {s:MachineState} (hpc:s.pc=ad MB 19) {i st:Nat}
    (h1:1 ≤ i) (hi:i < 412) (hA:AtN (s54T nds) s i) (r24:s.getReg .x24=W64 (Tab.sa i))
    (hst:s.getMem (W64 (Tab.sa i+8))=W64 st) (h64:st < 2 ^ 64) :
    ∃ t,LzBlk 6 11 [.x5,.x8,.x9] s t /\ AtN (s54T nds) t (2*i+st % 2):=by
 have hs:Tab.sa i=0x110000+32*i:=rfl
 obtain ⟨t,H,x8,x9⟩:=lz_down s hpc (by rw [r24,ad8];exact ok_lo (by rw [hs];om) (by rw [hs];have:VM_LO=0xf80000:=rfl;om))
 refine ⟨t,H,?_,?_⟩
 · rw [x8,hA.1,r24,ad8,hst,lz_shl1 i (by om),lz_and1 st h64,ad8]
 · rw [x9,hA.2,show (64#64:Word)=W64 64 from rfl,ad8]
   congr 1
   show 0xfffd30+64*i.log2+64=0xfffd30+64*(2*i+st % 2).log2
   rw [log2_kid54 h1 (Nat.mod_lt _ (by om))];ring
set_option maxHeartbeats 4000000 in
theorem lz_tipH {nds:List (List Node)} {c:Ctx} (plain:Signer.Plain c) {s:MachineState} (hpc:s.pc=ad MB 31)
    (hE:SEnv nds s) {i n k x:Nat} (hF:Fits (s54T nds) c (.tip 5) i k x) (hA:AtS (s54T nds) s i n) (hn:n < 5) :
    AmtS s (tipP c k x n) 27 fun t e _ m => m=1 /\ t.pc=ad MB 32 /\ SEnv nds t /\ AtS (s54T nds) t i n /\ Z.ERegs t e /\
     e.li=0 /\ e.ri=0 /\ LzSame nds (fun _ => False) s t /\ LzKeep nds s t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 obtain ⟨f1,f2,-,-,-⟩:=id hF
 change 412 ≤ i at f1
 change i < 2*412 at f2
 set lf:=TopE.physical 3 i with hlf
 have lf_lt:lf < 412:=by
  rw [hlf];unfold TopE.physical;change (if i < 512 then 312+(i - 412) else i - 512) < 412;split <;> om
 obtain ⟨s1,run1,pc1,ra1,rg1,m1⟩:=bcall (k:=31) (w:=0x5e4000ef#32) (off:=1508#21) (tgt:=S54_PC_ms_htip)
  (by dc) (by dc) rfl (by dc) s hpc
 have H:=s54_ms_htip_safe s1 pc1 nds i n f1 (by om) (by om) ((rg1 _ (by dc)).trans hE.gp)
  ((rg1 _ (by dc)).trans hA.1.1) ((rg1 _ (by dc)).trans hA.2.2) (hE.stg.frame fun a _ _ _ => m1 _)
 dsimp only at H
 have p:∀ k i a,c.finish k i a=pure (merkleNodeOf a,0):=plain
 have he:tipP c k x n=hQuery (Scheme.Fold.wireFoldLeaf 3 0 lf n (nds.getD lf [])) >>= fun a => pure (⟨merkleNodeOf a,0,0,0⟩:PEnt):=by
  simp only [tipP,bind_assoc,pure_bind,p,tip_q54 hF hn,hlf]
 rw [he]
 have H':=AmtS.of_run (k1:=26) (n:=1) (Q:=fun t a _ bl => bl=1 /\ t.pc=ad MB 32 /\
     t.getReg .x10=nodeLo0 (merkleNodeOf a) /\ t.getReg .x11=nodeLo1 (merkleNodeOf a) /\ t.getReg .x12=0#64 /\
     TipStaged128 t nds /\ RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12] s1 t /\
     MemEqOutside [(0x70000+128*lf,0x70000+128*lf+8),(0x1040,0x1060)] s1 t) H le_rfl
  (fun t a c ⟨h1,h2,h3,h4,h5,h6,h7,_,_,h10,_⟩ _ => ⟨h10,rfl,by rw [h1,ra1],h2,h3,h4,h5,h6,h7⟩)
 refine (AmtS.steps (k1:=1) (K:=26) run1 le_rfl (AmtS.bind H' le_rfl ?_)).mono le_rfl fun _ _ _ _ _ h => h
 rintro t a k3 n3 hk3 ⟨hb3,q3,v10,v11,v12,stg3,g3,o3⟩
 refine (AmtS.pure ?_).mono (Nat.zero_le _) fun _ _ _ _ _ h => h
 have R:∀ r,r ∉ [Reg.x1,.x5,.x6,.x7,.x10,.x11,.x12] -> t.getReg r=s.getReg r:=fun r hr =>
  (g3 r (lz_nm (l':=[Reg.x1,.x5,.x6,.x7,.x10,.x11,.x12]) (by dc) hr)).trans (rg1 r (lz_nm (l':=[Reg.x1,.x5,.x6,.x7,.x10,.x11,.x12]) (by dc) hr))
 have O:∀ a:Word,(a.toNat < 0x70000+128*lf \/ 0x70000+128*lf+8 ≤ a.toNat) -> (a.toNat < 0x1040 \/ 0x1060 ≤ a.toNat) ->
     t.getMem a=s.getMem a:=fun a h1 h2 => by
  rw [o3 a (by simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq];exact ⟨h1,h2⟩),m1]
 refine ⟨by om,q3,?_,?_,⟨v10,v11,merkle_hiBit_zero (inMerkle_merkleNodeOf a),by rw [v12];rfl,Nat.two_pow_pos 16,Nat.two_pow_pos 16⟩,
  rfl,rfl,?_,?_,?_⟩
 · exact SEnv.stgB hE (fun r hr => R r (by revert hr r;dc))
    (fun a ha h => O _ (by rw [tn ha.le];om) (by rw [tn ha.le];om)) stg3
 · exact ⟨⟨(R _ (by dc)).trans hA.1.1,(R _ (by dc)).trans hA.1.2⟩,(R _ (by dc)).trans hA.2.1,(R _ (by dc)).trans hA.2.2⟩
 · intro a ha h0 hnz _
   unfold Scr at h0;unfold LzNz at hnz
   have hF':(s54T nds).F=0xfffca0:=rfl
   rw [hF'] at h0
   exact O _ (by rw [tn ha.le];om) (by rw [tn ha.le];om)
 · exact fun r hr => R r fun h => hr ((by decide:∀ x ∈ [Reg.x1,.x5,.x6,.x7,.x10,.x11,.x12],x ∈ allClob) r h)
 · intro a ha
   have a0:=ha (0x1000,0x1060) (by simp)
   have a1:=ha (0x70000,0x84c00) (by simp)
   dsimp only at a0 a1
   exact O a (by om) (by om)
end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
def lfz:Tr -> Nat
 | .tip _ => 6
 | .join _ _ l r => 20+max (lfz l) (lfz r)
def LzNextPost (nds:List (List Node)) (t:Tr) (i:Nat) (st:PSt) (s u:MachineState) (y:Bool × PSt) (κ m:Nat):Prop :=
 LzInv nds i s u /\ Even t y.2 /\ m+Z.have' st=Z.have' y.2 /\
 if y.1=true then κ+99 ≤ 200*m /\ ∃ st0 e,y.2=Z.push e st0 /\ st0.es.length=st.es.length /\ st.es.length < t.cap /\
  u.pc=ad MB 32 /\ AtS (s54T nds) u i st.es.length /\ Z.ERegs u e /\ Z.EOk e st0 /\ S54LazyAt (s54T nds) u t i st.es.length st0
 else κ ≤ 200*m+lfz t /\ u.pc=ad MB 79 /\ y.2.es.length=st.es.length /\ S54LazyAt (s54T nds) u t i st.es.length y.2
def LzNextOK (nds:List (List Node)) (c:Ctx) (t:Tr) (i k x:Nat):Prop :=
 ∀ (s:MachineState) (st:PSt),s.pc=ad MB 11 -> SEnv nds s -> AtN (s54T nds) s i -> S54LazyAt (s54T nds) s t i st.es.length st ->
  Even t st -> AmtS s (nextP c t k x st) (200*(Z.most t - Z.have' st)+lfz t) (LzNextPost nds t i st s)
def LzAtJ (nds:List (List Node)) (s:MachineState) (i n:Nat):Prop:=∃ n',AtS (s54T nds) s i n' /\ (i ≠ 1 -> n'=n)
structure LzHalf (nds:List (List Node)) (β n:Nat) (tl tr:Tr) (i rd:Nat) (es:List PEnt) (h:HalfP) (s:MachineState):Prop where
 lazy:S54LazyAt (s54T nds) s (.join β n tl tr) i rd (.join es h.l h.r h.s h.q)
 ll:h.l.es.length=(h.s+1) / 2
 lr:h.r.es.length=h.s / 2
 el:Even tl h.l
 er:Even tr h.r
def LzFillPost (nds:List (List Node)) (β n:Nat) (tl tr:Tr) (i rd:Nat) (es:List PEnt) (h:HalfP) (s u:MachineState)
    (y:Bool × HalfP) (κ m:Nat):Prop :=
 LzInv nds i s u /\ LzHalf nds β n tl tr i rd es y.2 u /\ m+Z.have' h.l+Z.have' h.r=Z.have' y.2.l+Z.have' y.2.r /\
 if y.1=true then κ ≤ 200*m+2 /\ u.pc=ad MB 25 /\ y.2.q ≠ [] /\ LzAtJ nds u i es.length
 else κ ≤ 200*m+8+max (lfz tl) (lfz tr) /\ u.pc=ad MB 79 /\ y.2.q=[]
def LzFillOK (nds:List (List Node)) (c:Ctx) (β n:Nat) (tl tr:Tr) (i k x rd:Nat) (es:List PEnt) (fuel:Nat) (h:HalfP):Prop :=
 ∀ s:MachineState,s.pc=ad MB 17 -> SEnv nds s -> LzAtJ nds s i es.length -> LzHalf nds β n tl tr i rd es h s ->
  AmtS s (fillP β (nextP c tl (k - 1) (2*x)) (nextP c tr (k - 1) (2*x+1)) fuel h)
   (200*(Z.most tl+Z.most tr - (Z.have' h.l+Z.have' h.r))+8+max (lfz tl) (lfz tr)) (LzFillPost nds β n tl tr i rd es h s)
end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000 in
theorem lz_fill_step {nds:List (List Node)} {c:Ctx} {β n:Nat} {tl tr:Tr} {i k x rd:Nat} {es:List PEnt}
    (hF:Fits (s54T nds) c (.join β n tl tr) i k x)
    (hL:LzNextOK nds c tl (2*i) (k - 1) (2*x)) (hR:LzNextOK nds c tr (2*i+1) (k - 1) (2*x+1)) (fuel:Nat) (h:HalfP)
    (hIH:∀ h':HalfP,h'.s=h.s+1 -> LzFillOK nds c β n tl tr i k x rd es fuel h') :
    LzFillOK nds c β n tl tr i k x rd es (fuel+1) h:=by
 intro s hpc hE ⟨n',hA,hn'⟩ H
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hs:∀ j,Tab.sa j=0x110000+32*j:=fun _ => rfl
 obtain ⟨z1,z2,⟨e0',ps,w0,w1,w2,w3⟩,z4,z5,z6,z7⟩:=H.lazy
 obtain ⟨i1,i2,_,f4,_,fl,fr⟩:=hF
 change i < 412 at i2
 have hll:=H.ll
 have hlr:=H.lr
 have ml:=Z.Even.mostZ H.el
 have mr:=Z.Even.mostZ H.er
 have zl:S54LazyAt (s54T nds) s tl (2*i) h.l.es.length h.l:=by
  rwa [show min ((h.s+1) / 2) h.l.es.length=h.l.es.length by om] at z6
 have zr:S54LazyAt (s54T nds) s tr (2*i+1) h.r.es.length h.r:=by
  rwa [show min (h.s / 2) h.r.es.length=h.r.es.length by om] at z7
 have nl:(s54T nds).Nd (2*i):=⟨by om,by change _ < 2*412;omega⟩
 have nr:(s54T nds).Nd (2*i+1):=⟨by om,by change _ < 2*412;omega⟩
 have rl:=(zl.nodeZ (by om)).room
 have rr:=(zr.nodeZ (by om)).room
 have cl:=(s54_room_le nds nl).1
 have cr:=(s54_room_le nds nr).1
 set B:=200*(Z.most tl+Z.most tr - (Z.have' h.l+Z.have' h.r)) with hB
 have hh:hd1 ps < 2 ^ 64:=by
  cases ps with
  | nil => dc
  | cons j ps =>
   have:=z5 _ (by rw [w0];exact List.mem_cons_self)
   simp only [hd1]
   split_ifs at this <;> dsimp only at this <;> om
 obtain ⟨t1,⟨a1,p1,K1,M1⟩⟩:=lz_lookB (nds:=nds) hpc i2 hA.2.1 w2 hh
 have E1:=hE.keepC K1 (by dc) M1
 have A1:AtS (s54T nds) t1 i n' :=
  ⟨⟨(K1 _ (by dc)).trans hA.1.1,(K1 _ (by dc)).trans hA.1.2⟩,(K1 _ (by dc)).trans hA.2.1,(K1 _ (by dc)).trans hA.2.2⟩
 have hFF:Fits (s54T nds) c (.join β n tl tr) i k x:=⟨i1,i2,by assumption,f4,by assumption,fl,fr⟩
 cases ps with
 | cons j ps =>
  have hq:h.q ≠ []:=by rw [w0];simp
  rw [fillP,if_pos (by simpa using hq)]
  refine (AmtS.steps (k1:=2) (K:=0) a1 le_rfl (AmtS.pure ?_)).mono (by om) (fun _ _ _ _ _ h => h)
  refine ⟨⟨E1,LzKeep.of_eq (rpA K1) M1,LzSame.of_eq M1⟩,⟨S54LazyAt.frameZ hFF i1 (fun _ _ _ _ _ => M1 _) H.lazy,hll,hlr,H.el,H.er⟩,
   by dsimp only;om,?_⟩
  simp only [if_true]
  exact ⟨by om,by rw [p1,if_neg (by simp [hd1])],hq,n',A1,hn'⟩
 | nil =>
  have hq:h.q=[]:=w0
  have hs64:h.s < 2 ^ 64:=by om
  obtain ⟨t2,⟨a2,p2,K2',M2'⟩,A2⟩:=lz_downB (by rw [p1];rfl) i1 i2 A1.1 A1.2.1 ((M1 _).trans z2) hs64
  have M2:∀ a,t2.getMem a=s.getMem a:=fun a => (M2' a).trans (M1 a)
  have E2:SEnv nds t2:=E1.keepC K2' (by dc) M2'
  have K2:LzKeep nds s t2:=(LzKeep.of_eq (rpA K1) M1).trans (LzKeep.of_eq (rpA K2') M2')
  rw [fillP,if_neg (by simp [hq])]
  rcases Nat.mod_two_eq_zero_or_one h.s with hs0 | hs0
  ·
   have e0:h.s % 2=0:=hs0
   have e1:(h.s+1) % 2=1:=by om
   rw [e0,Nat.add_zero] at A2
   simp only [e0,if_true]
   have F2:S54LazyAt (s54T nds) t2 tl (2*i) h.l.es.length h.l:=S54LazyAt.frameZ fl (by om) (fun j _ _ a _ => M2 _) zl
   have G:=hL t2 h.l p2 E2 A2 F2 H.el
   refine (AmtS.steps (k1:=8) (K:=B+max (lfz tl) (lfz tr)) (a1.trans a2) (by om)
    (AmtS.bind G (by simp only [hB];om) ?_)).mono (by om) (fun _ _ _ _ _ h => h)
   rintro u ⟨ok,l'⟩ κ m hκ ⟨I,v1,v2,v3⟩
   dsimp only at v1 v2 v3 ⊢
   have nS:∀ j,¬ Sub (2*i) j -> 1 ≤ j -> j < 824 -> ∀ a,S54Own (s54T nds) j a -> u.getMem (W64 a)=s.getMem (W64 a) :=
    fun j h1 h2 h3 a ho => (I.same.own h3 ho (S54SubO.not (by om) h2 h3 ho h1)).trans (M2 _)
   have nI:=nS i (fun h => by have:=h.geZ;om) i1 (by om)
   have nO:∀ j,Sub (2*i+1) j -> j < 824 -> ∀ a,S54Own (s54T nds) j a -> u.getMem (W64 a)=s.getMem (W64 a) :=
    fun j hj => nS j (fun h => Sub.neZ i1 h hj) ((by om:1 ≤ 2*i+1).trans hj.geZ)
   have Yu:S54LazyAt (s54T nds) u tr (2*i+1) h.r.es.length h.r:=S54LazyAt.frameZ fr (by om) nO zr
   have Iu:LzInv nds i s u:=⟨I.env,K2.trans I.keep,
    (LzSame.of_eq M2).trans (I.same.mono fun a ⟨j,h1,h2⟩ => ⟨j,Sub.upZ (e:=0) (by om) h1,h2⟩)⟩
   cases ok with
   | false =>
    simp only [Bool.false_eq_true,if_false] at v3 ⊢
    obtain ⟨v3,v4,v5,v6⟩:=v3
    refine AmtS.pure ⟨Iu,⟨⟨fun h1 => (z1 h1).frameZ ⟨by om,by change i < 2*412;omega⟩ nI,(nI _ (Or.inl ⟨by om,by omega⟩)).trans z2,?_,
     fun y hy => ?_,fun y hy => ?_,by rw [show min ((h.s+1) / 2) l'.es.length=h.l.es.length by om];exact v6,
     by rw [show min (h.s / 2) h.r.es.length=h.r.es.length by om];exact Yu⟩,v5.trans H.ll,H.lr,v1,H.er⟩,
     by dsimp only;om,?_⟩
    · rw [hq]
      exact ⟨e0',[],rfl,(nI _ (Or.inl ⟨by om,by omega⟩)).trans w1,(nI _ (Or.inl ⟨by om,by omega⟩)).trans w2,trivial⟩
    · have:=z4 y hy;dsimp only;rw [v5];exact this
    · rw [hq] at hy;exact absurd hy List.not_mem_nil
    · simp only [Bool.false_eq_true,if_false]
      exact ⟨by om,v4,hq⟩
   | true =>
    simp only [if_true] at v3 ⊢
    obtain ⟨v3,st0,e,rfl,v5,v6,v7,v8,v9,v10,v11⟩:=v3
    rw [← v5] at v8 v11 v6
    obtain ⟨n2,hn2,hn2'⟩:∃ n2,u.getMem (W64 (Tab.sa i))=W64 n2 /\ (i ≠ 1 -> n2=es.length):=by
     by_cases h1:i=1
     · exact ⟨(u.getMem (W64 (Tab.sa i))).toNat,by simp,fun h => absurd h1 h⟩
     · exact ⟨es.length,(nI _ (Or.inl ⟨by om,by omega⟩)).trans (z1 h1).cnt,fun _ => rfl⟩
    have e0':2*i+h.s % 2=2*i:=by om
    have e1':2*i+(h.s+1) % 2=2*i+1:=by om
    have cap:=s54_cap_room fl (by om)
    obtain ⟨v,m',k',b1,a3,p3,E3,A3,N3,W3,Q3,S3,K3⟩:=lz_putS (st:=h.s) (n:=n2) (e:=e) (es:=st0.es) (ds:=h.r.es)
     v7 I.env i1 i2 (by rw [e0'];exact v8) v9 (by rw [e0'];om) (by om) (by om)
     (by rw [e0'];exact v11.nodeZ (by om)) (by rw [e1'];exact Yu.nodeZ (by om)) hn2
     ((nI _ (Or.inl ⟨by om,by omega⟩)).trans z2) (by om)
    rw [e0'] at N3 S3
    rw [if_pos e0,f4] at Q3
    have sP:∀ j,j ≠ i -> j ≠ 2*i -> 1 ≤ j -> j < 824 -> ∀ a,S54Own (s54T nds) j a -> v.getMem (W64 a)=u.getMem (W64 a) :=
     fun j h1 h2 h3 h4 a ho => S3.own h4 ho (by
      rintro (⟨h5,_⟩ | h5)
      · exact h2 (s54T_sep nds j (2*i) a h3 h4 (by om) (by om) ho h5)
      · exact h1 (s54T_sep nds j i a h3 h4 i1 (by om) ho (Or.inl ⟨by om,by omega⟩)))
    have Lv:S54LazyAt (s54T nds) v tl (2*i) (st0.es.length+1) (Z.push e st0):=s54_lazy_push fl (by om) v11 v10 v6 N3
     (fun a h1 h2 => S3.own (j:=2*i) (by om) (Or.inl ⟨by om,h2⟩) (by
         rintro (⟨_,h5⟩ | h5)
         · exact h5 ⟨h1,h2⟩
         · rw [hs] at h1 h2 h5;om))
     (fun j h1 h2 h3 => sP j (by have:=h1.geZ;om) h2 ((by om:1 ≤ 2*i).trans h1.geZ) h3)
    have Yv:S54LazyAt (s54T nds) v tr (2*i+1) h.r.es.length h.r:=S54LazyAt.frameZ fr (by om) (fun j h1 h2 => sP j
     (by have:=h1.geZ;om) (fun h3 => by subst h3;exact absurd h1.geZ (by om)) ((by om:1 ≤ 2*i+1).trans h1.geZ) h2) Yu
    have Nv:i ≠ 1 -> S54NodeL (s54T nds) v i rd es:=fun h1 => S54NodeL.frameW ⟨by om,by change i < 2*412;omega⟩
     (fun a ho hs' => (S3.own (by om) ho (by
      rintro (⟨h5,_⟩ | h5)
      · have:=s54T_sep nds i (2*i) a i1 (by om) (by om) (by om) ho h5;om
      · exact hs' h5)).trans (nI a ho)) (z1 h1)
    have lp:(Z.push e st0).es.length=st0.es.length+1:=by rw [Z.push_es,List.length_append];rfl
    have hp:=Z.push_have e st0
    have mst:=Z.Even.mostZ v1
    have Iv:LzInv nds i s v:=⟨E3,Iu.keep.trans K3,Iu.same.trans (S3.mono (by
     rintro a (⟨h5,_⟩ | h5)
     · exact ⟨2*i,Sub.upZ (e:=0) (by om) (Sub.reflZ _),by change _ < 2*412;om,h5⟩
     · exact ⟨i,Sub.reflZ _,by change _ < 2*412;om,Or.inl ⟨by om,by omega⟩⟩))⟩
    have J:=hIH ⟨Z.push e st0,h.r,h.s+1,newP β (Z.push e st0).es h.r.es h.s⟩ rfl v p3 E3 ⟨n2,A3,hn2'⟩
     ⟨⟨Nv,W3,by rw [Z.push_es];exact Q3,fun y hy => by have:=z4 y hy;dsimp only;rw [lp];om,
      fun y hy => (mem_newP hy).2,by rw [show min ((h.s+1+1) / 2) (Z.push e st0).es.length=st0.es.length+1 by om];exact Lv,
      by rw [show min ((h.s+1) / 2) h.r.es.length=h.r.es.length by om];exact Yv⟩,by dsimp only;om,by dsimp only;om,v1,H.er⟩
    refine (AmtS.steps a3 b1 (J.mono le_rfl ?_)).mono (by dsimp only [B] at v3 ⊢;om) (fun _ _ _ _ _ h => h)
    rintro w ⟨ok,h'⟩ κ' m2 _ ⟨j1,j2,j3,j4⟩
    dsimp only at j2 j3 j4
    refine ⟨⟨j1.env,Iv.keep.trans j1.keep,Iv.same.trans j1.same⟩,j2,by dsimp only;om,?_⟩
    cases ok
    · simp only [Bool.false_eq_true,if_false] at j4 ⊢
      exact ⟨by om,j4.2⟩
    · simp only [if_true] at j4 ⊢
      exact ⟨by om,j4.2⟩
  ·
   have e0:h.s % 2=1:=hs0
   have e1:(h.s+1) % 2=0:=by om
   rw [e0] at A2
   simp only [e0,one_ne_zero,if_false]
   have F2:S54LazyAt (s54T nds) t2 tr (2*i+1) h.r.es.length h.r:=S54LazyAt.frameZ fr (by om) (fun j _ _ a _ => M2 _) zr
   have G:=hR t2 h.r p2 E2 A2 F2 H.er
   refine (AmtS.steps (k1:=8) (K:=B+max (lfz tl) (lfz tr)) (a1.trans a2) (by om)
    (AmtS.bind G (by simp only [hB];om) ?_)).mono (by om) (fun _ _ _ _ _ h => h)
   rintro u ⟨ok,l'⟩ κ m hκ ⟨I,v1,v2,v3⟩
   dsimp only at v1 v2 v3 ⊢
   have nS:∀ j,¬ Sub (2*i+1) j -> 1 ≤ j -> j < 824 -> ∀ a,S54Own (s54T nds) j a -> u.getMem (W64 a)=s.getMem (W64 a) :=
    fun j h1 h2 h3 a ho => (I.same.own h3 ho (S54SubO.not (by om) h2 h3 ho h1)).trans (M2 _)
   have nI:=nS i (fun h => by have:=h.geZ;om) i1 (by om)
   have nO:∀ j,Sub (2*i) j -> j < 824 -> ∀ a,S54Own (s54T nds) j a -> u.getMem (W64 a)=s.getMem (W64 a) :=
    fun j hj => nS j (fun h => Sub.neZ i1 hj h) ((by om:1 ≤ 2*i).trans hj.geZ)
   have Yu:S54LazyAt (s54T nds) u tl (2*i) h.l.es.length h.l:=S54LazyAt.frameZ fl (by om) nO zl
   have Iu:LzInv nds i s u:=⟨I.env,K2.trans I.keep,
    (LzSame.of_eq M2).trans (I.same.mono fun a ⟨j,h1,h2⟩ => ⟨j,Sub.upZ (e:=1) (by om) h1,h2⟩)⟩
   cases ok with
   | false =>
    simp only [Bool.false_eq_true,if_false] at v3 ⊢
    obtain ⟨v3,v4,v5,v6⟩:=v3
    refine AmtS.pure ⟨Iu,⟨⟨fun h1 => (z1 h1).frameZ ⟨by om,by change i < 2*412;omega⟩ nI,(nI _ (Or.inl ⟨by om,by omega⟩)).trans z2,?_,
     fun y hy => ?_,fun y hy => ?_,by rw [show min ((h.s+1) / 2) h.l.es.length=h.l.es.length by om];exact Yu,
     by rw [show min (h.s / 2) l'.es.length=h.r.es.length by om];exact v6⟩,H.ll,v5.trans H.lr,H.el,v1⟩,
     by dsimp only;om,?_⟩
    · rw [hq]
      exact ⟨e0',[],rfl,(nI _ (Or.inl ⟨by om,by omega⟩)).trans w1,(nI _ (Or.inl ⟨by om,by omega⟩)).trans w2,trivial⟩
    · have:=z4 y hy;dsimp only;rw [v5];exact this
    · rw [hq] at hy;exact absurd hy List.not_mem_nil
    · simp only [Bool.false_eq_true,if_false]
      exact ⟨by om,v4,hq⟩
   | true =>
    simp only [if_true] at v3 ⊢
    obtain ⟨v3,st0,e,rfl,v5,v6,v7,v8,v9,v10,v11⟩:=v3
    rw [← v5] at v8 v11 v6
    obtain ⟨n2,hn2,hn2'⟩:∃ n2,u.getMem (W64 (Tab.sa i))=W64 n2 /\ (i ≠ 1 -> n2=es.length):=by
     by_cases h1:i=1
     · exact ⟨(u.getMem (W64 (Tab.sa i))).toNat,by simp,fun h => absurd h1 h⟩
     · exact ⟨es.length,(nI _ (Or.inl ⟨by om,by omega⟩)).trans (z1 h1).cnt,fun _ => rfl⟩
    have e0':2*i+h.s % 2=2*i+1:=by om
    have e1':2*i+(h.s+1) % 2=2*i:=by om
    have cap:=s54_cap_room fr (by om)
    obtain ⟨v,m',k',b1,a3,p3,E3,A3,N3,W3,Q3,S3,K3⟩:=lz_putS (st:=h.s) (n:=n2) (e:=e) (es:=st0.es) (ds:=h.l.es)
     v7 I.env i1 i2 (by rw [e0'];exact v8) v9 (by rw [e0'];om) (by om) (by om)
     (by rw [e0'];exact v11.nodeZ (by om)) (by rw [e1'];exact Yu.nodeZ (by om)) hn2
     ((nI _ (Or.inl ⟨by om,by omega⟩)).trans z2) (by om)
    rw [e0'] at N3 S3
    rw [if_neg (by om),f4] at Q3
    have sP:∀ j,j ≠ i -> j ≠ 2*i+1 -> 1 ≤ j -> j < 824 -> ∀ a,S54Own (s54T nds) j a -> v.getMem (W64 a)=u.getMem (W64 a) :=
     fun j h1 h2 h3 h4 a ho => S3.own h4 ho (by
      rintro (⟨h5,_⟩ | h5)
      · exact h2 (s54T_sep nds j (2*i+1) a h3 h4 (by om) (by om) ho h5)
      · exact h1 (s54T_sep nds j i a h3 h4 i1 (by om) ho (Or.inl ⟨by om,by omega⟩)))
    have Lv:S54LazyAt (s54T nds) v tr (2*i+1) (st0.es.length+1) (Z.push e st0):=s54_lazy_push fr (by om) v11 v10 v6 N3
     (fun a h1 h2 => S3.own (j:=2*i+1) (by om) (Or.inl ⟨by om,h2⟩) (by
         rintro (⟨_,h5⟩ | h5)
         · exact h5 ⟨h1,h2⟩
         · rw [hs] at h1 h2 h5;om))
     (fun j h1 h2 h3 => sP j (by have:=h1.geZ;om) h2 ((by om:1 ≤ 2*i+1).trans h1.geZ) h3)
    have Yv:S54LazyAt (s54T nds) v tl (2*i) h.l.es.length h.l:=S54LazyAt.frameZ fl (by om) (fun j h1 h2 => sP j
     (by have:=h1.geZ;om) (fun h3 => by subst h3;exact Sub.neZ i1 h1 (Sub.reflZ _)) ((by om:1 ≤ 2*i).trans h1.geZ) h2) Yu
    have Nv:i ≠ 1 -> S54NodeL (s54T nds) v i rd es:=fun h1 => S54NodeL.frameW ⟨by om,by change i < 2*412;omega⟩
     (fun a ho hs' => (S3.own (by om) ho (by
      rintro (⟨h5,_⟩ | h5)
      · have:=s54T_sep nds i (2*i+1) a i1 (by om) (by om) (by om) ho h5;om
      · exact hs' h5)).trans (nI a ho)) (z1 h1)
    have lp:(Z.push e st0).es.length=st0.es.length+1:=by rw [Z.push_es,List.length_append];rfl
    have hp:=Z.push_have e st0
    have mst:=Z.Even.mostZ v1
    have Iv:LzInv nds i s v:=⟨E3,Iu.keep.trans K3,Iu.same.trans (S3.mono (by
     rintro a (⟨h5,_⟩ | h5)
     · exact ⟨2*i+1,Sub.upZ (e:=1) (by om) (Sub.reflZ _),by change _ < 2*412;om,h5⟩
     · exact ⟨i,Sub.reflZ _,by change _ < 2*412;om,Or.inl ⟨by om,by omega⟩⟩))⟩
    have J:=hIH ⟨h.l,Z.push e st0,h.s+1,newP β h.l.es (Z.push e st0).es h.s⟩ rfl v p3 E3 ⟨n2,A3,hn2'⟩
     ⟨⟨Nv,W3,by rw [Z.push_es];exact Q3,fun y hy => by have:=z4 y hy;dsimp only;rw [lp];om,
      fun y hy => (mem_newP hy).2,by rw [show min ((h.s+1+1) / 2) h.l.es.length=h.l.es.length by om];exact Yv,
      by rw [show min ((h.s+1) / 2) (Z.push e st0).es.length=st0.es.length+1 by om];exact Lv⟩,by dsimp only;om,by dsimp only;om,H.el,v1⟩
    refine (AmtS.steps a3 b1 (J.mono le_rfl ?_)).mono (by dsimp only [B] at v3 ⊢;om) (fun _ _ _ _ _ h => h)
    rintro w ⟨ok,h'⟩ κ' m2 _ ⟨j1,j2,j3,j4⟩
    dsimp only at j2 j3 j4
    refine ⟨⟨j1.env,Iv.keep.trans j1.keep,Iv.same.trans j1.same⟩,j2,by dsimp only;om,?_⟩
    cases ok
    · simp only [Bool.false_eq_true,if_false] at j4 ⊢
      exact ⟨by om,j4.2⟩
    · simp only [if_true] at j4 ⊢
      exact ⟨by om,j4.2⟩
end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem lz_fill_ok {nds:List (List Node)} {c:Ctx} {β n:Nat} {tl tr:Tr} {i k x rd:Nat} {es:List PEnt}
    (hF:Fits (s54T nds) c (.join β n tl tr) i k x)
    (hL:LzNextOK nds c tl (2*i) (k - 1) (2*x)) (hR:LzNextOK nds c tr (2*i+1) (k - 1) (2*x+1)) :
    ∀ (fuel:Nat) (h:HalfP),tl.cap+tr.cap ≤ fuel+h.s -> LzFillOK nds c β n tl tr i k x rd es fuel h
 | 0,h,hs => by
     intro s hpc hE hA H
     have hcap:tl.cap=tr.cap:=hF.2.2.2.2.1
     have h1:=Z.Even.capZ H.el
     have h2:=Z.Even.capZ H.er
     have h3:=H.ll
     have h4:=H.lr
     have e:fillP β (nextP c tl (k - 1) (2*x)) (nextP c tr (k - 1) (2*x+1)) 0 h =
         fillP β (nextP c tl (k - 1) (2*x)) (nextP c tr (k - 1) (2*x+1)) 1 h:=by
      rw [fillP,fillP]
      cases hq:h.q with
      | cons p q => simp
      | nil =>
       rw [if_neg (by simp),if_pos (by om),Z.next_full H.el (by om)]
       simp [← hq]
     rw [e]
     refine lz_fill_step hF hL hR 0 h (fun h' hs' s' _ _ _ H' => ?_) s hpc hE hA H
     have h1:=Z.Even.capZ H'.el
     have h2:=Z.Even.capZ H'.er
     have h3:=H'.ll
     have h4:=H'.lr
     om
 | fuel+1,h,hs => lz_fill_step hF hL hR fuel h fun h' hs' => lz_fill_ok hF hL hR fuel h' (by om)
set_option maxHeartbeats 4000000 in
theorem lz_next_tip {nds:List (List Node)} {c:Ctx} (plain:Signer.Plain c) {r i k x:Nat}
    (hF:Fits (s54T nds) c (.tip r) i k x):LzNextOK nds c (.tip r) i k x:=by
 intro s st hpc hE hA hZ hV
 cases st with
 | join => exact hZ.elim
 | tip es =>
 have hF':=hF
 obtain ⟨f1,f2,hr,f4,f5⟩:=hF
 change 412 ≤ i at f1
 change i < 2*412 at f2
 have hr5:r=5:=hr
 subst hr5
 have hN:=hZ.1
 have hl:es.length ≤ 5:=hV
 obtain ⟨t1,a1,p1,E1,A1,K1,M1⟩:=ask_blk hpc hE (by om) (by om) hA hN.cnt
 rw [if_pos f1] at p1
 obtain ⟨t2,⟨a2,p2,K2,M2⟩⟩:=lz_tipB p1 E1 A1 (by om)
 have M12:∀ a,t2.getMem a=s.getMem a:=fun a => (M2 a).trans (M1 a)
 have K12:RegsPreserved [.x5,.x24,.x25] s t2:=K1.trans K2 (fun _ h => h) (by dc)
 have E2:SEnv nds t2:=E1.keepC K2 (by dc) M2
 have A2:AtS (s54T nds) t2 i es.length :=
  ⟨⟨(K2 _ (by dc)).trans A1.1.1,(K2 _ (by dc)).trans A1.1.2⟩,(K2 _ (by dc)).trans A1.2.1,(K2 _ (by dc)).trans A1.2.2⟩
 have I2:LzInv nds i s t2:=⟨E2,LzKeep.of_eq (rpA K12) M12,LzSame.of_eq M12⟩
 have Z2:S54LazyAt (s54T nds) t2 (.tip 5) i es.length (.tip es):=S54LazyAt.frameZ hF' (by om) (fun _ _ _ _ _ => M12 _) hZ
 rw [nextP]
 by_cases hlt:es.length < 5
 · rw [if_pos hlt]
   rw [if_neg (by om)] at p2
   have H:=lz_tipH plain p2 E2 hF' A2 hlt
   refine (AmtS.steps (k1:=5) (K:=27) (a1.trans a2) (by om) (AmtS.bind H le_rfl ?_)).mono
    (by simp only [Z.most,Z.have'];om) (fun _ _ _ _ _ h => h)
   rintro u e κ m hκ ⟨rfl,h1,h2,h3,h4,h5,h6,h7,h8⟩
   refine AmtS.pure ⟨⟨h2,I2.keep.trans h8,I2.same.trans (h7.mono fun _ h => h.elim)⟩,by show (es ++ [e]).length ≤ 5;simp;om,
    by simp [Z.have'];om,?_⟩
   simp only [if_true]
   refine ⟨by om,.tip es,e,rfl,rfl,hlt,h1,h3,h4,⟨h5,h6⟩,?_⟩
   exact S54LazyAt.frameZ hF' (by om) (fun j _ h2 a ho => h7.own h2 ho id) Z2
 · rw [if_neg hlt]
   rw [if_pos (by om)] at p2
   refine (AmtS.steps (k1:=5) (K:=0) (a1.trans a2) (by om) (AmtS.pure ?_)).mono (by simp only [lfz];om)
    (fun _ _ _ _ _ h => h)
   refine ⟨I2,hV,by simp,?_⟩
   simp only [Bool.false_eq_true,if_false]
   exact ⟨by simp only [lfz];om,p2,trivial,Z2⟩
set_option maxHeartbeats 8000000 in
theorem lz_next_join {nds:List (List Node)} {c:Ctx} (plain:Signer.Plain c) {β n:Nat} {tl tr:Tr} {i k x:Nat}
    (hF:Fits (s54T nds) c (.join β n tl tr) i k x) (hi:2 ≤ i)
    (hL:LzNextOK nds c tl (2*i) (k - 1) (2*x)) (hR:LzNextOK nds c tr (2*i+1) (k - 1) (2*x+1)) :
    LzNextOK nds c (.join β n tl tr) i k x:=by
 intro s st hpc hE hA hZ hV
 cases st with
 | tip => exact hZ.elim
 | join es l r hs q =>
 have hF':=hF
 obtain ⟨_,f2,f3,_,_,fl,fr⟩:=hF
 change i < 412 at f2
 obtain ⟨f3,f3'⟩:=f3 (by om)
 obtain ⟨v1,v2,v3,v4,v5⟩:=hV
 have hN:=hZ.1 (by om)
 have ml:=Z.Even.mostZ v4
 have mr:=Z.Even.mostZ v5
 have hNd:(s54T nds).Nd i:=⟨by om,by change i < 2*412;omega⟩
 have rmi:=(s54_room_le nds hNd).1
 have hNr:=hN.room
 obtain ⟨t1,a1,p1,E1,A1,K1,M1⟩:=ask_blk hpc hE (by om) (by om) hA hN.cnt
 rw [if_neg (by om)] at p1
 obtain ⟨t2,k2,hk2,a2,p2,E2,A2,K2,M2⟩:=lz_capB p1 E1 hi f2 A1 (by om)
 have M12:∀ a,t2.getMem a=s.getMem a:=fun a => (M2 a).trans (M1 a)
 have I2:LzInv nds i s t2:=⟨E2,LzKeep.of_eq (rpA (K1.trans K2 (c:=[.x1,.x5,.x24,.x25]) (by dc) (by dc))) M12,LzSame.of_eq M12⟩
 have Z2:S54LazyAt (s54T nds) t2 (.join β n tl tr) i es.length (.join es l r hs q) :=
  S54LazyAt.frameZ hF' (by om) (fun _ _ _ _ _ => M12 _) hZ
 rw [nextP]
 by_cases hlt:es.length < n
 · rw [if_pos hlt]
   rw [if_neg (by om)] at p2
   have G:=lz_fill_ok hF' hL hR (rd:=es.length) (es:=es) (tl.cap+tr.cap) ⟨l,r,hs,q⟩ (by om) t2 p2 E2
    ⟨_,A2,fun _ => rfl⟩ ⟨Z2,v2,v3,v4,v5⟩
   dsimp only at G
   refine (AmtS.steps (k1:=10) (K:=200*(Z.most (.join β n tl tr) - Z.have' (.join es l r hs q))+8+max (lfz tl) (lfz tr))
    (a1.trans a2) (by om) (AmtS.bind G (by simp only [Z.most,Z.have'];om) ?_)).mono (by simp only [lfz];om)
    (fun _ _ _ _ _ h => h)
   rintro u ⟨ok,h⟩ κ m hκ ⟨I,H,u1,u2⟩
   dsimp only at H u1 u2 ⊢
   have Iu:LzInv nds i s u:=I2.trans I
   cases ok with
   | false =>
    simp only [Bool.false_eq_true,if_false] at u2 ⊢
    refine AmtS.pure ⟨Iu,⟨v1,H.ll,H.lr,H.el,H.er⟩,by simp only [Z.have'];om,?_⟩
    simp only [Bool.false_eq_true,if_false]
    exact ⟨by simp only [lfz] at u2 ⊢;om,u2.2.1,rfl,H.lazy⟩
   | true =>
    simp only [if_true] at u2
    obtain ⟨u2,u3,u4,n',u5,u6⟩:=u2
    obtain rfl:=u6 (by om)
    obtain ⟨hl,hr,hs',hq⟩:=h
    cases hq with
    | nil => exact absurd rfl u4
    | cons p q' =>
    dsimp only at H u1 ⊢
    obtain ⟨z1,z2,z3,z4,z5,z6,z7⟩:=H.lazy
    have n6:=z6.nodeZ (by om)
    have n7:=z7.nodeZ (by om)
    have zp:=z5 p List.mem_cons_self
    have hl6:=H.ll
    have r6:=n6.room
    have rm6:=(s54_room_le nds (i:=2*i) ⟨by om,by change _ < 2*412;omega⟩).1
    have P:=lz_pair plain u3 I.env hi f2 u5 f3' z2 (by om) z3 n6.ents n7.ents n6.room n7.room zp.1 zp.2
    have ml':=Z.Even.mostZ H.el
    have mr':=Z.Even.mostZ H.er
    dsimp only at ml' mr'
    refine AmtS.bind P (by simp only [Z.most,Z.have'] at u2 ⊢;om) ?_
    rintro w e κ' m' hκ' ⟨rfl,w1,w2,w3,w4,w5,w6,w7,w8,w9⟩
    have oth:∀ j,j ≠ i -> 1 ≤ j -> j < 824 -> ∀ a,S54Own (s54T nds) j a -> w.getMem (W64 a)=u.getMem (W64 a) :=
     fun j h1 h2 h3 a ho => w8.own h3 ho fun h4 => h1 (s54T_sep nds j i a h2 h3 (by om) (by om) ho (Or.inl ⟨by om,by omega⟩))
    refine AmtS.pure ⟨⟨w2,Iu.keep.trans w9,Iu.same.trans (w8.mono fun a h => ⟨i,Sub.reflZ _,by change _ < 2*412;om,Or.inl ⟨by om,by omega⟩⟩)⟩,
     ⟨by simp only [List.length_append,List.length_singleton];om,H.ll,H.lr,H.el,H.er⟩,
     by simp only [Z.have',List.length_append,List.length_singleton];om,?_⟩
    simp only [if_true]
    refine ⟨by om,.join es hl hr hs' q',e,rfl,rfl,hlt,w1,w3,w4,⟨by rw [w5];exact zp.1,by rw [w6];exact zp.2⟩,?_⟩
    refine ⟨fun h1 => S54NodeL.frameW hNd (fun a ho h2 => w8.own (by om) ho fun h3 => h2 ⟨by om,h3.2⟩) (z1 h1),
     ?_,w7,z4,fun y hy => z5 y (List.mem_cons_of_mem _ hy),?_,?_⟩
    · exact (w8.own (j:=i) (by om) (Or.inl ⟨by om,by omega⟩) (by om)).trans z2
    · exact S54LazyAt.frameZ fl (by om) (fun j h1 h2 => oth j (by have:=h1.geZ;om) (by have:=h1.geZ;om) h2) z6
    · exact S54LazyAt.frameZ fr (by om) (fun j h1 h2 => oth j (by have:=h1.geZ;om) (by have:=h1.geZ;om) h2) z7
 · rw [if_neg hlt]
   rw [if_pos (by om)] at p2
   refine (AmtS.steps (k1:=10) (K:=0) (a1.trans a2) (by om) (AmtS.pure ?_)).mono (by simp only [lfz];om)
    (fun _ _ _ _ _ h => h)
   refine ⟨I2,⟨v1,v2,v3,v4,v5⟩,by simp,?_⟩
   simp only [Bool.false_eq_true,if_false]
   exact ⟨by simp only [lfz];om,p2,trivial,Z2⟩
theorem lz_next_spec {nds:List (List Node)} {c:Ctx} (plain:Signer.Plain c) :
    ∀ (t:Tr) (i k x:Nat),Fits (s54T nds) c t i k x -> 2 ≤ i -> LzNextOK nds c t i k x
 | .tip _,_,_,_,hF,_ => lz_next_tip plain hF
 | .join _ _ tl tr,i,k,x,hF,hi => lz_next_join plain hF hi (lz_next_spec plain tl _ _ _ hF.2.2.2.2.2.1 (by om))
     (lz_next_spec plain tr _ _ _ hF.2.2.2.2.2.2 (by om))
end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem lz_have_tot:∀ st:PSt,Z.have' st=tot st
 | .tip _ => rfl
 | .join _ l r _ _ => by simp only [Z.have',tot,lz_have_tot l,lz_have_tot r]
theorem lz_have_init:∀ t:Tr,Z.have' (PSt.init t)=0
 | .tip _ => rfl
 | .join _ _ l r => by simp [PSt.init,Z.have',lz_have_init l,lz_have_init r]
theorem lz_init_es (t:Tr):(PSt.init t).es=[]:=by cases t <;> rfl
theorem lz_even_init:∀ t:Tr,Even t (PSt.init t)
 | .tip _ => Nat.zero_le _
 | .join _ _ l r => ⟨Nat.zero_le _,by rw [lz_init_es];rfl,by rw [lz_init_es];rfl,lz_even_init l,lz_even_init r⟩
theorem lz_most_hard:∀ t:Tr,Z.most t ≤ t.hardAt
 | .tip _ => le_rfl
 | .join _ n l r => by have:=lz_most_hard l;have:=lz_most_hard r;simp only [Z.most,Tr.hardAt];om
theorem lz_fz_le {nds:List (List Node)} {c:Ctx}:∀ {t:Tr} {i k x:Nat},Fits (s54T nds) c t i k x -> 1 ≤ i ->
    lfz t+20*i.log2 ≤ 186
 | .tip _,i,_,_,hF,hi => by
     have h1:i < 824:=hF.2.1
     have:i.log2 < 10:=(Nat.log2_lt (by om)).mpr (by om)
     simp only [lfz];om
 | .join _ _ l r,i,_,_,hF,hi => by
     have h1:=lz_fz_le hF.2.2.2.2.2.1 (by om)
     have h2:=lz_fz_le hF.2.2.2.2.2.2 (by om)
     rw [show 2*i=2*i+0 from rfl,log2_kid54 hi (by om)] at h1
     rw [log2_kid54 hi (by om)] at h2
     simp only [lfz];om
theorem lz_chg {nds:List (List Node)} {s u:MachineState} (h:LzSame nds (S54SubO (s54T nds) 1) s u) :
    S54ChgL (s54T nds) (Sub 1) s u:=fun a ha h1 h2 h3 =>
 h a ha h1 h2 fun ⟨j,h4,h5,h6⟩ => h3 j h4.geZ h5 h4 h6
set_option maxHeartbeats 8000000 in
theorem s54_lazy_top:S54LazyTop' 200 200:=by
 intro nds c β n tl tr k s plain hF hE hpc h8 h9 h24 hZ
 have fl:=hF.2.2.2.2.2.1
 have fr:=hF.2.2.2.2.2.2
 have zl:=lz_fz_le fl (by om)
 have zr:=lz_fz_le fr (by om)
 rw [show (2*1:Nat).log2=1 by dc] at zl
 rw [show (2*1+1:Nat).log2=1 by dc] at zr
 have ml:=lz_most_hard tl
 have mr:=lz_most_hard tr
 have hA:AtS (s54T nds) s 1 (s.getReg .x25).toNat:=⟨⟨h8,h9⟩,h24,by simp⟩
 have G:=lz_fill_ok hF (lz_next_spec plain tl _ _ _ fl (by om)) (lz_next_spec plain tr _ _ _ fr (by om)) (rd:=0) (es:=[])
  (tl.cap+tr.cap) ⟨PSt.init tl,PSt.init tr,0,[]⟩ (by om) s hpc hE ⟨_,hA,fun h => absurd rfl h⟩
  ⟨hZ,by simp [lz_init_es],by simp [lz_init_es],lz_even_init tl,lz_even_init tr⟩
 simp only [lz_have_init] at G
 rw [← bind_pure (fillP _ _ _ _ _)]
 refine AmtS.bind G (by om) ?_
 rintro u ⟨ok,h⟩ κ m hκ ⟨I,H,u1,u2⟩
 dsimp only at H u1 u2
 rw [lz_have_init,lz_have_init,lz_have_tot,lz_have_tot] at u1
 have e1:=Z.Even.mostZ H.el
 have e2:=Z.Even.mostZ H.er
 rw [lz_have_tot] at e1 e2
 cases ok with
 | false =>
  simp only [Bool.false_eq_true,if_false] at u2
  refine AmtS.pure ⟨I.env,I.keep.1,I.keep.2,lz_chg I.same,H.lazy,H.ll,H.lr,H.el,H.er,by om,
   by om,?_⟩
  dsimp only;rw [u2.2.2];exact u2.2.1
 | true =>
  simp only [if_true] at u2
  obtain ⟨u2,u3,u4,n',u5,_⟩:=u2
  obtain ⟨hl,hr,hs,hq⟩:=h
  cases hq with
  | nil => exact absurd rfl u4
  | cons p q =>
  dsimp only at H u1 e1 e2
  obtain ⟨z1,z2,z3,z4,z5,z6,z7⟩:=H.lazy
  have zp:=z5 p List.mem_cons_self
  have n6:=z6.nodeZ (by om)
  have n7:=z7.nodeZ (by om)
  have r6:=n6.room
  have r7:=n7.room
  have q6:=(s54_room_le nds (i:=2*1) ⟨by om,by change _ < 2*412;omega⟩).1
  have q7:=(s54_room_le nds (i:=2*1+1) ⟨by om,by change _ < 2*412;omega⟩).1
  have hl6:=H.ll
  obtain ⟨t,k1,hk1,a,p1,x10,x11,K1,M1⟩:=lz_pload u3 I.env le_rfl (by om) u5 z2 (by om) z3 (by om) (by om)
  rw [if_pos rfl] at p1
  refine (AmtS.steps (k1:=13) (K:=0) a hk1 (AmtS.pure ?_)).mono (by om) (fun _ _ _ _ _ h => h)
  have Kt:=I.keep.trans (LzKeep.of_eq (rpA K1) M1)
  exact ⟨I.env.keepC K1 (by dc) M1,Kt.1,Kt.2,lz_chg (I.same.trans (LzSame.of_eq M1)),
   S54LazyAt.frameZ hF le_rfl (fun _ _ _ _ _ => M1 _) H.lazy,H.ll,H.lr,H.el,H.er,by om,
   by om,p1,(K1 _ (by dc)).trans (u5.1.2.trans rfl),x10,x11⟩
theorem s54_lazy_budget:∀ β n tl tr,htShape 3=.join β n tl tr -> 200*(tl.hardAt+tr.hardAt)+200 ≤ 300000000:=by
 intro β n tl tr h
 have:=(s54_budget_B β n tl tr h).2
 om
end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
end
