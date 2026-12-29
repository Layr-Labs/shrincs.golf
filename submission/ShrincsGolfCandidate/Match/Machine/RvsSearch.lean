import ShrincsGolfCandidate.Match.Machine.SignTop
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
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
def searchCode : List (BitVec 32) :=
  [0x0440006f#32,0x0040006f#32,0xf19fe1ef#32,0xb78ff06f#32,0x10833583#32,0x06500f6f#32,0x011f8333#32,0x00033503#32,
  0x00833583#32,0x01033603#32,0x04d00f6f#32,0x000eb503#32,0x008eb583#32,0x010eb603#32,0x03d00f6f#32,0x55d0106f#32,
  0x0d10006f#32]
theorem search_fits : searchCode.length ≤ 17:=by decide
namespace RvsSearch
private theorem exhaust_jump {im : Image} (hc : CodeAt im 0x2fbc searchCode)
    {s : MachineState} (pc : s.pc=0x2fbc) :
    Steps im s 1 1 (s.setPC 0x3000):=by
  have hf : fetch im s=some (.base (.JAL .x0 0x000044#21)) :=
    (CodeAt.fetch_at hc 0 0x0440006f#32 rfl s (by rw [pc];rfl)).trans rfl
  have run:=Steps.of_j hf
  rw [pc] at run
  exact run
private theorem win_jump {im : Image} (hc : CodeAt im 0x2fbc searchCode)
    {s : MachineState} (pc : s.pc=0x2ffc) :
    Steps im s 1 1 (s.setPC 0x38cc):=by
  have hf : fetch im s=some (.base (.JAL .x0 0x0008d0#21)) :=
    (CodeAt.fetch_at hc 16 0x0d10006f#32 rfl s (by rw [pc];rfl)).trans rfl
  have run:=Steps.of_j hf
  rw [pc] at run
  exact run
private theorem offer_enter {im : Image} (hc : CodeAt im 0x2fbc searchCode)
    {s : MachineState} (pc : s.pc=0x2fc0) :
    Steps im s 2 2 ((s.setReg .x3 0x2fc8).setPC rootPC):=by
  have hf1 : fetch im s=some (.base (.JAL .x0 0x000004#21)) :=
    (CodeAt.fetch_at hc 1 0x0040006f#32 rfl s (by rw [pc];rfl)).trans rfl
  have st1 : Steps im s 1 1 (s.setPC 0x2fc4):=by
    have run:=Steps.of_j hf1
    rw [pc] at run
    exact run
  let u:=s.setPC 0x2fc4
  have hpcu : u.pc=0x2fc4:=rfl
  have hf2 : fetch im u=some (.base (.JAL .x3 0x1fef18#21)) :=
    (CodeAt.fetch_at hc 2 0xf19fe1ef#32 rfl u hpcu).trans rfl
  have hs2 : ordinaryStep u (.base (.JAL .x3 0x1fef18#21)) =
      some ((s.setReg .x3 0x2fc8).setPC rootPC):=by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,hpcu]
    rfl
  exact st1.trans (Steps.step hf2 hs2 (Steps.refl _))
private theorem hit_exit {im : Image} (hc : CodeAt im 0x2fbc searchCode) (shared : CodeAt im Retry.pickPC Retry.hitCode) (rd : Reader im)
    {s : MachineState} (pc : s.pc=hitPC) (link : s.getReg .x3=0x2fc8) {B st e y : Nat}
    (base : s.getReg .x25+24#64=BitVec.ofNat 64 B)
    (ptr : s.getReg .x21=BitVec.ofNat 64 (B+24*y)) (hy : y < 65536)
    (ubase : s.getReg .x27=BitVec.ofNat 64 UB)
    (fixed : ub s 128=BitVec.ofNat 64 e) (dest : ub s 136=BitVec.ofNat 64 (ptU st)) :
    ∃ t n,n ≤ 16 /\ Steps im s n (n+3) t /\ t.pc=0x38cc /\
      t.getReg .x24=w ((prU st e y).1+1) /\ t.getReg .x25=w ((prU st e y).2+1) /\
      RegsPreserved Retry.hitClob s t /\ ∀ a,t.getMem a=s.getMem a:=by
  have pre : Steps im s 2 2 (s.setPC 0x2fc8):=rd.hit s pc link
  have call : CodeAt im 0x2fc8 [0xb78ff06f#32]:=CodeAt.sub hc 3 1 (by decide)
  have step:=Retry.jump call 0x1ff378#21 rfl (s:=s.setPC 0x2fc8) rfl
  have enter : Steps im s 3 3 (s.setPC Retry.pickPC):=pre.trans step
  obtain ⟨t,run,last,xl,xr,g,m⟩:=Retry.hit_shared (ret:=0x2ffc) shared enter
    (by rw [link];decide) base ptr hy ubase fixed dest
  exact ⟨_,14,by decide,run.trans (win_jump hc last),rfl,xl,xr,g,m⟩
private theorem frame_writes {s t : MachineState} (h : Route.Frame s t) :
    MemEqOutside searchWrites s t:=by
  intro a ha
  apply h.mem
  simp only [searchWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true] at ha
  rintro (h1 | h2 | ⟨k,hk,h3,h4⟩)
  · omega
  · omega
  · unfold stateAddr at h3 h4;omega
private theorem root_writes {s t : MachineState} (h : MemEqOutside (rootRange 0xf90000) s t) :
    MemEqOutside searchWrites s t:=by
  intro a ha
  apply h
  simp only [searchWrites,rootRange,UB,stateAddr,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true] at ha ⊢
  omega
private theorem frame_ub {s t : MachineState} (h : Route.Frame s t) {k : Nat} (hk : k ≤ 120) :
    ub t k=ub s k:=by
  apply h.mem
  rw [bv_ofNat_toNat_of_lt (by unfold UB;omega)]
  rintro (h1 | h2 | ⟨j,hj,h3,h4⟩) <;> simp only [UB,stateAddr] at*<;> omega
private theorem frame_offerFix {U : Up} {s t : MachineState}
    (h : Route.Frame s t) (fx : OfferFix U s) : OfferFix U t:=by
  obtain ⟨ro,tab,clip⟩:=Retry.Job.readonly_frame fx (frame_writes h) (by
    simp only [searchWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true]
    decide)
  refine ⟨(frame_ub h (by decide)).trans fx.hd,(frame_ub h (by decide)).trans fx.tree,
    (frame_ub h (by decide)).trans fx.z6,(frame_ub h (by decide)).trans fx.z7,
    (frame_ub h (by decide)).trans fx.cr,(frame_ub h (by decide)).trans fx.m,fx.addr,ro,tab,clip⟩
private theorem root_offerFix {U : Up} {s t : MachineState}
    (mem : MemEqOutside (rootRange 0xf90000) s t) (fx : OfferFix U s) : OfferFix U t:=by
  have keep (z : Nat) (hz : z < 16 \/ 48 ≤ z /\ z < 64 \/ 96 ≤ z /\ z < 112) :
      ub t z=ub s z:=by
    apply mem
    rw [bv_ofNat_toNat_of_lt (by unfold UB;omega)]
    simp only [UB,rootRange,stateAddr,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,and_true]
    omega
  obtain ⟨ro,tab,clip⟩:=Retry.Job.readonly_frame fx mem (by
    simp only [UB,rootRange,stateAddr,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,and_true]
    decide)
  refine ⟨(keep _ (by decide)).trans fx.hd,(keep _ (by decide)).trans fx.tree,
    (keep _ (by decide)).trans fx.z6,(keep _ (by decide)).trans fx.z7,
    (keep _ (by decide)).trans fx.cr,(keep _ (by decide)).trans fx.m,fx.addr,ro,tab,clip⟩
private theorem root_desc {u : Nat} {s t : MachineState} (hu : 4 ≤ u) (hv : u ≤ 6)
    (desc : Descriptors u s) (mem : MemEqOutside (rootRange 0xf90000) s t) :
    Descriptors u t:=by
  refine Walk.rows_keep hu hv desc fun k hk n hn => ?_
  apply Route.offer_mem mem
  unfold stateAddr;omega
private theorem root_children {u m n₀ : Nat} {l r : Tr} {s t : MachineState} {h : HalfP}
    (hu : 4 ≤ u) (hv : u ≤ 6) (shape : Guard.Describes u 0 (.join m n₀ l r))
    (live : Route.Live u m n₀ l r 1 [] s h)
    (mem : MemEqOutside (rootRange 0xf90000) s t) :
    Route.StateAt u t l 2 h.l /\ Route.StateAt u t r 3 h.r:=by
  have keep:=Route.offer_mem mem
  obtain ⟨kids,same⟩:=Route.high_from (first:=2) (s:=s) (t:=t) (by decide) le_rfl hu hv
    (fun z zl zh => keep z (by unfold stateAddr;omega))
  have lim : 4 ≤ 2 ^ (u+4):=Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ u+4)
  have sl : Guard.Describes u (2*1).log2 l:=shape.2.2.1
  have sr : Guard.Describes u (2*1+1).log2 r:=shape.2.2.2
  obtain ⟨⟨_,_,_,_,al,ar⟩,ev,ix⟩:=live
  exact ⟨al.move hu hv (by decide) sl ev.2.2.2.1 ix.2.2.1 (kids _ le_rfl (by omega))
      (fun j sub => same j sub.geZ),
    ar.move hu hv (by decide) sr ev.2.2.2.2 ix.2.2.2 (kids _ (by decide) (by omega))
      (fun j sub => same j (by have:=sub.geZ;omega))⟩
private theorem upOK_parentF (gd : PairedVerify.Item) {cr : Nat} (hcr : cr < htCarryT 0) :
    UpOK (parentF gd cr):=by
  refine ⟨show 0 ≤ 0 /\ 0 < 4 by decide,?_,?_,
    show RO_META % 8=0 /\ RO_META+128 ≤ 2 ^ 24 by decide⟩
  · change gd.pos.lf0.val < 4096
    have:=gd.pos.lf0.isLt
    have : htN 0=512:=rfl
    omega
  · change cr < 2 ^ 64
    have : htCarryT 0 < 2 ^ 64:=by decide
    omega
private theorem even_step_le {m n₀ : Nat} {l r : Tr} {h : HalfP}
    (ev : Even (.join m n₀ l r) (.join [] h.l h.r h.s h.q)) :
    h.s ≤ l.cap+r.cap:=by
  obtain ⟨_,ll,lr,el,er⟩:=ev
  have hl:=Z.Even.capZ el
  have hr:=Z.Even.capZ er
  omega
private theorem rem_step {u m n₀ : Nat} {l r : Tr} {h b : HalfP} {fee : Nat}
    (evh : Even (.join m n₀ l r) (.join [] h.l h.r h.s h.q))
    (evb : Even (.join m n₀ l r) (.join [] b.l b.r b.s b.q))
    (hfee : fee+Route.amount Route.price (u+3) h ≤ Route.amount Route.price (u+3) b+35) :
    fee+(Route.remaining (u+2) l b.l+Route.remaining (u+2) r b.r) ≤
      Route.remaining (u+2) l h.l+Route.remaining (u+2) r h.r+35:=by
  have hlh:=Route.paid_le (w:=Route.price) (k:=u+2) evh.2.2.2.1
  have hrh:=Route.paid_le (w:=Route.price) (k:=u+2) evh.2.2.2.2
  have hlb:=Route.paid_le (w:=Route.price) (k:=u+2) evb.2.2.2.1
  have hrb:=Route.paid_le (w:=Route.price) (k:=u+2) evb.2.2.2.2
  simp only [Route.remaining,Route.amount,show u+3 - 1=u+2 by omega] at hfee ⊢
  omega
private def tryBudget (u : Nat) (l r : Tr) (f n j : Nat) (h : HalfP) : Nat :=
  Route.remaining (u+2) l h.l+Route.remaining (u+2) r h.r +
  83*f+58*n+13800*(j+1)+58*max l.cap r.cap+300
private def TryPost (u m n₀ : Nat) (l r : Tr) (cr : Nat) (s : MachineState) (n : Nat) (h : HalfP)
    (t : MachineState) (z : Answer) (_cost blocks : Nat) : Prop :=
  MemEqOutside searchWrites s t /\
  blocks+Route.amount ftsWeight (u+3) h ≤ (Tr.join m n₀ l r).lazyHard ftsWeight (u+3)+n /\
  ((t.pc=0x3000 /\ z=none) \/ ∃ a b x y ans,
    Candidate u t a b x y /\ z=chosen a b x y ans /\
    WDigs t ((HT0.checked cr ans).getD []) (htL 0))
private theorem try_run {im : Image} (hc : CodeAt im 0x2fbc searchCode) (shared : CodeAt im Retry.pickPC Retry.hitCode) (rd : Reader im)
    (hw : Walk.At im) (hr : Route.At im) (hb : Guard.Blocks im)
    {gd : PairedVerify.Item} {o : Mid.Sign.OwnerOut} {cr m n₀ : Nat} {l r : Tr}
    (eq : ftsShape gd.pos.uLog=.join m n₀ l r)
    (shape : Guard.Describes gd.pos.uLog 0 (.join m n₀ l r))
    (hcr : cr < htCarryT 0) :
    ∀ (f : Nat) {s : MachineState} {n j : Nat} {h : HalfP},
      Walk.Env s gd.pos.uLog gd.pos.nat o.1 (PairedVerify.digits PairedVerify.books gd 0) ->
      s.pc=0x2d7c -> Here s 1 ->
      Route.Live gd.pos.uLog m n₀ l r 1 [] s h -> h.q=[] ->
      OfferFix (parentF gd cr) s ->
      ub s 112=w n -> ub s 120=w j ->
      1 ≤ n -> n < 2 ^ 32 -> j < 2 ^ 32 ->
      l.cap+r.cap < f+h.s ->
      let u:=gd.pos.uLog
      let ctx:=Route.context u gd.pos.nat o.1 (PairedVerify.digits PairedVerify.books gd 0)
        (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)
      Amt im s (tryP ctx (PairedVerify.choose0 cr) m l r (u+3) f n j h)
        (tryBudget u l r f n j h)
        (TryPost u m n₀ l r cr s n h):=by
  intro f
  induction f with
  | zero =>
    intro s n j h _ _ _ live _ _ _ _ _ _ _ fuel
    have:=even_step_le live.even
    omega
  | succ f ih =>
    intro s n j h env pc here live empty fix offers skips nz hn hj fuel
    dsimp only
    set u:=gd.pos.uLog
    set ctx:=Route.context u gd.pos.nat o.1 (PairedVerify.digits PairedVerify.books gd 0)
      (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)
    rw [tryP]
    have rrun:=Route.root_run (tree:=htTree 0 gd.pos.nat) (lf:=gd.pos.leafAt 0)
      hr hw hb shape env pc here live empty
    change Amt im s (fillP m (nextP ctx l (u+3 - 1) 0) (nextP ctx r (u+3 - 1) 1)
      (l.cap+r.cap) h) (Route.fillCost u l r h) (Route.RootResult u m n₀ l r s h) at rrun
    refine Amt.bind rrun (by unfold Route.fillCost tryBudget;omega) ?_
    rintro u₁ ⟨ok,b⟩ fee₁ blocks₁ le₁ post₁
    have hblk:=post₁.2.1
    dsimp only at hblk
    have htr:=post₁.1
    have w1 : MemEqOutside searchWrites s u₁:=frame_writes htr.frame
    have env₁:=htr.frame.env env
    have fix₁:=frame_offerFix htr.frame fix
    have off₁ : ub u₁ 112=w n:=(frame_ub htr.frame (by decide)).trans offers
    have sk₁ : ub u₁ 120=w j:=(frame_ub htr.frame (by decide)).trans skips
    cases ok with
    | false =>
      have res:=post₁.2.2
      simp only [Bool.false_eq_true,if_false,restUP] at res ⊢
      obtain ⟨pu,_,live₁⟩:=res
      have blkLe : blocks₁+Route.amount ftsWeight (u+3) h ≤
          (Tr.join m n₀ l r).lazyHard ftsWeight (u+3):=by
        simpa using Route.RootResult.blocks post₁
      refine (Amt.steps (k1:=1) (K:=0) (exhaust_jump hc pu) le_rfl le_rfl (Amt.pure ?_)).mono
        (by unfold Route.fillCost at le₁;unfold tryBudget;omega) (fun _ _ _ _ _ g => g)
      exact ⟨w1,by omega,Or.inl ⟨rfl,rfl⟩⟩
    | true =>
      have res:=post₁.2.2
      simp only [if_true] at res ⊢
      obtain ⟨hfee₁,hadv,wait⟩:=res
      have remStep:=rem_step live.even wait.live.even hfee₁
      dsimp only at remStep
      have step_enter:=offer_enter hc wait.pc
      have upOk:=upOK_parentF gd hcr
      have offRun:=wait.offers rd.code 0x2fc8 env₁ rfl upOk fix₁ off₁ sk₁ nz hn hj
      change Amt im ((u₁.setReg .x3 0x2fc8).setPC rootPC)
        (offP ctx (PairedVerify.choose0 cr) (u+3) b.l b.r b.q n j)
        (43+58*b.q.length+13800*(j+1))
        (RootPost (parentF gd cr) 0xf90000 ((plan u).entry (2+b.s % 2)) n j b
          ((u₁.setReg .x3 0x2fc8).setPC rootPC)) at offRun
      have qshort:=wait.short
      have hrem_bound : fee₁ ≤ Route.remaining (u+2) l h.l+Route.remaining (u+2) r h.r+35 :=
        by omega
      refine (Amt.steps (k1:=2) (K:=tryBudget u l r (f+1) n j h - fee₁ - 2)
        step_enter le_rfl le_rfl ?_).mono
        (by unfold tryBudget;omega) (fun _ _ _ _ _ g => g)
      refine Amt.bind offRun (by unfold tryBudget;omega) ?_
      rintro t₁ y κ m₁ hκ ⟨regs,mem₁,ml,H⟩
      have link : t₁.getReg .x3=0x2fc8:=regs .x3 (by decide)
      have mem_u1 : MemEqOutside (rootRange 0xf90000) u₁ t₁:=mem₁
      have w2 : MemEqOutside searchWrites s t₁:=w1.trans (root_writes mem_u1)
      have blkB : blocks₁+Route.amount ftsWeight (u+3) h ≤
          (Tr.join m n₀ l r).lazyHard ftsWeight (u+3):=by
        simpa using Route.RootResult.blocks post₁
      rcases y with (_ | ⟨p,ans⟩) | ⟨n',j'⟩
      · obtain ⟨pc₁,bill⟩:=H
        have stLost : Steps im t₁ 3 3 (t₁.setPC 0x3000) :=
          (rd.lost t₁ pc₁ link).trans (exhaust_jump hc (s:=t₁.setPC 0x2fbc) rfl)
        refine (Amt.steps (k1:=3) (K:=0) stLost le_rfl le_rfl (Amt.pure ?_)).mono
          (by unfold tryBudget;omega) (fun _ _ _ _ _ g => g)
        exact ⟨w2,by omega,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨pc₁,bill,hp,base,ubase,dest,⟨e,yIdx,eqp,fixed,ptr⟩,ds,dec,_,digs⟩:=H
        have valid:=wait.valid p hp
        have hy : yIdx < 65536:=by
          have sl:=wait.left.short
          have sr:=wait.right.short
          rw [eqp,prU] at valid
          split at valid <;> simp only at valid <;> omega
        obtain ⟨t₂,n₂,hn₂,stHit,pc₂,xl,xr,gr,mr⟩ :=
          hit_exit hc shared rd pc₁ link base ptr hy ubase fixed dest
        have mem_u1' : MemEqOutside (rootRange 0xf90000) u₁ t₂ :=
          fun a ha => (mr a).trans (mem_u1 a ha)
        have w3 : MemEqOutside searchWrites s t₂:=fun a ha => (mr a).trans (w2 a ha)
        have sp₂ : t₂.getReg .x2=0xf90000 :=
          (gr .x2 (by decide)).trans ((regs .x2 (by decide)).trans (env₁.args 0 (by decide)).sp)
        have desc₂ : Descriptors u t₂:=root_desc env₁.lo env₁.hi env₁.desc mem_u1'
        have kids₂:=root_children env₁.lo env₁.hi shape wait.live mem_u1'
        have cand : Candidate u t₂ b.l b.r p.1 p.2 :=
          ⟨pc₂,sp₂,desc₂,⟨m,n₀,l,r,eq,kids₂.1,kids₂.2,
            wait.live.even.2.2.2.1,wait.live.even.2.2.2.2,
            wait.live.refs.2.2.1,wait.live.refs.2.2.2⟩,
            valid.1,valid.2,by rw [eqp];exact xl,by rw [eqp];exact xr⟩
        have digs₂ : WDigs t₂ ((HT0.checked cr ans).getD []) (htL 0):=by
          change HT0.checked cr ans=some ds at dec
          rw [dec,Option.getD_some]
          exact fun i hi => (mr _).trans (digs i hi)
        refine (Amt.steps (k1:=n₂+3) (K:=0) stHit (by omega) le_rfl (Amt.pure ?_)).mono
          (by unfold tryBudget;omega) (fun _ _ _ _ _ g => g)
        exact ⟨w3,by omega,Or.inr ⟨b.l,b.r,p.1,p.2,ans,cand,rfl,digs₂⟩⟩
      · obtain ⟨pc₁,v8,v9,v23,vq,vn,vj,n1,n2,_,j2,bill⟩:=H
        have stMore : Steps im t₁ 1 1 (t₁.setPC 0x2d7c) :=
          rd.more t₁ pc₁ link
        let t₂:=t₁.setPC 0x2d7c
        have regs_ch : RegsPreserved Retry.changed u₁ t₂:=by
          intro r hr
          refine (regs r (fun hr' => hr (by simp [Retry.changed,hr']))).trans ?_
          cases r <;> first | rfl | exact False.elim (hr (by decide))
        have mem_u1₂ : MemEqOutside (rootRange 0xf90000) u₁ t₂:=mem_u1
        have env₂:=Route.restart_env env₁ regs_ch v23 mem_u1₂
        have here₂ : Here t₂ 1 :=
          ⟨v8,v9,(regs .x18 (by decide)).trans wait.here.base⟩
        have live₂:=wait.restart env₁.lo env₁.hi shape mem_u1₂ vq
        have fix₂:=root_offerFix mem_u1₂ fix₁
        have rec':=ih env₂ rfl here₂ live₂ rfl fix₂ vn vj n1 (by omega) (by omega)
          (by change l.cap+r.cap < f+b.s;omega)
        refine (Amt.steps (k1:=1) (K:=tryBudget u l r f n' j' {b with q:=[]})
          stMore le_rfl le_rfl ?_).mono
          (by unfold tryBudget;dsimp only;omega) (fun _ _ _ _ _ g => g)
        refine rec'.mono le_rfl ?_
        rintro out z cost' m₂ _ ⟨frame',blks',exit'⟩
        refine ⟨w2.trans frame',?_,exit'⟩
        change m₂+Route.amount ftsWeight (u+3) b ≤ _ at blks'
        omega
private theorem fts_shape_spec {u : Nat} (hu : 4 ≤ u) (hv : u ≤ 6) :
    ∃ m l r,ftsShape u=.join m (mTop 4) l r /\
      l.cap=9559 /\ r.cap=9559 /\ Wk.listBudget u ≤ 52395196:=by
  interval_cases u
  · exact ⟨mMod 4 1,_,_,rfl,rfl,rfl,by decide⟩
  · exact ⟨mMod 4 1,_,_,rfl,rfl,rfl,by decide⟩
  · exact ⟨mMod 4 1,_,_,rfl,rfl,rfl,by decide⟩
end RvsSearch
theorem search_run {im : Image} (hc : CodeAt im 0x2fbc searchCode) (shared : CodeAt im Retry.pickPC Retry.hitCode) : SearchSpec im:=by
  intro rd hw hr hb gd o s cr ready hcr fix hcnt hskip
  have env:=ready.env
  obtain ⟨m,l,r,eq,lcap,rcap,hbud⟩:=RvsSearch.fts_shape_spec env.lo env.hi
  have shape : Guard.Describes gd.pos.uLog 0 (.join m (mTop 4) l r):=by
    rw [← eq];exact Guard.describes_fts env.lo
  have live₀ : Route.Live gd.pos.uLog m (mTop 4) l r 1 [] s (Route.initial l r):=by
    have tree:=ready.tree
    rw [eq] at tree
    exact ⟨Route.StateAt.initial tree,Z.even_init (.join m (mTop 4) l r),
      indexed_init (.join m (mTop 4) l r)⟩
  have run:=RvsSearch.try_run hc shared rd hw hr hb eq shape hcr (l.cap+r.cap+1)
    env ready.pc ready.here live₀ rfl fix hcnt hskip (by decide) (by decide) (by decide)
    (by simp [Route.initial])
  dsimp only at run
  unfold query fullUP
  dsimp only
  rw [eq]
  have room:=Route.room_first env.lo env.hi eq
  have init_rem : Route.remaining (gd.pos.uLog+2) l (PSt.init l) +
      Route.remaining (gd.pos.uLog+2) r (PSt.init r)+272 =
      Route.fillCost gd.pos.uLog l r (Route.initial l r):=rfl
  have init_amt : Route.amount ftsWeight (gd.pos.uLog+3) (Route.initial l r)=0:=by
    simp [Route.amount,Route.initial,Route.paid_init]
  have hK : RvsSearch.tryBudget gd.pos.uLog l r (l.cap+r.cap+1) (mTop 4) SKIP_K
      (Route.initial l r)+130*((ftsShape gd.pos.uLog).lazyHard ftsWeight (gd.pos.uLog+3) +
        mTop 4)+SFit.sortBelow false (ftsShape gd.pos.uLog) ≤ 300000000:=by
    simp only [RvsSearch.tryBudget,Route.initial]
    rw [lcap,rcap] at *
    have : mTop 4=1129759:=rfl
    have : SKIP_K=13:=rfl
    omega
  refine SimRun.conseq run (by omega) ?_
  rintro t z c ⟨k,hk,_,hcyc,frame,blks,exit⟩ _
  rw [init_amt,Nat.add_zero,← eq] at blks
  rw [← eq]
  unfold ORACLE_QUERY_RISCV_CYCLES at hcyc
  refine ⟨by omega,frame,exit⟩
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
def rereadCode : List (BitVec 32):=[
  0x00001537#32, 0x0e853283#32, 0x00c29293#32, 0x00428293#32, 0x00553023#32,
  0x0e053283#32, 0x0092d293#32, 0x00553423#32, 0x02053823#32, 0x02053c23#32, 0x1140206f#32,
  0x000012b7#32, 0x00550463#32, 0x1890106f#32, 0xcb9fe06f#32,
  0x5002bc03#32, 0x00000a13#32, 0x20000a93#32, 0x00600b93#32, 0x00000d93#32, 0x4110006f#32,
  0x002b3293#32, 0x005a91b3#32, 0x000b0fb7#32, 0xb70fe06f#32
]
theorem reread_fits : rereadCode.length ≤ 25:=by decide
namespace RvsRead
private def pre1Code : List (BitVec 32):=rereadCode.take 11
private def pre2Code : List (BitVec 32):=(Loop.Store.shared.drop 2).take 12
private def post1Code : List (BitVec 32):=(Loop.Store.shared.drop 15).take 1
private def post2Code : List (BitVec 32):=(rereadCode.drop 11).take 2
private def post3Code : List (BitVec 32):=(rereadCode.drop 14).take 1
shrincs_block pre1Block:=symRun {} pre1Code 0x2f58#64 11
shrincs_block pre2Block:=symRun { noAlias := true } pre2Code 0x5094#64 12
shrincs_block post1Block:=symRun {} post1Code 0x50c8#64 1
shrincs_block post2Block:=symRun {} post2Code 0x2f84#64 2
shrincs_block post3Block:=symRun {} post3Code 0x2f90#64 1
private theorem post1MemNil : post1Block.res.st.mem=[]:=rfl
private theorem post2MemNil : post2Block.res.st.mem=[]:=rfl
private theorem post3MemNil : post3Block.res.st.mem=[]:=rfl
private theorem sh12 : (12#64 : Word).toNat % 64=12:=rfl
private theorem sh9 : (9#64 : Word).toNat % 64=9:=rfl
private theorem ffit_merkle {h : Nat} {tr : Tr} {v : VT} (hh : 2 ≤ h) (hf : FFit (h+1) tr v) :
    InMerkle v.val:=by
  cases tr with
  | tip _ => cases v <;> exact False.elim hf
  | join _ _ _ _ =>
    cases v with
    | low _ _ _ => exact False.elim hf
    | up val _ _ _ =>
      simp only [FFit,show ¬ h ≤ 1 by omega,↓reduceIte] at hf
      exact hf.1
private theorem vtAt_node {s : MachineState} {heap : Word} {v : VT} {i : Nat}
    (h : VTAt s heap v i) : NodeAt s (heap+BitVec.ofNat 64 (32*i)) v.val:=by
  cases v with
  | low _ _ _ => exact h.1
  | up _ _ _ _ => exact h.1
private theorem pairF_roots {s : MachineState} {gd : PairedVerify.Item} {q : VT × VT}
    (hpair : PairFAt s 0x60000 gd.pos.uLog q) :
    InMerkle q.1.val /\ InMerkle q.2.val /\
    NodeAt s 0x60040#64 q.1.val /\ NodeAt s 0x60060#64 q.2.val:=by
  have hu:=FtsSignP.uLog_mem gd.pos
  have hfit:=hpair.fit
  have hmk : InMerkle q.1.val /\ InMerkle q.2.val:=by
    cases eq : ftsShape gd.pos.uLog with
    | tip _ => rw [eq] at hfit;exact False.elim hfit
    | join _ _ a b =>
      rw [eq] at hfit
      exact ⟨ffit_merkle (h:=gd.pos.uLog+1) (by omega) hfit.1,
             ffit_merkle (h:=gd.pos.uLog+1) (by omega) hfit.2⟩
  have h1:=vtAt_node hpair.left
  have h2:=vtAt_node hpair.right
  rw [show (0x60000 : Word)+BitVec.ofNat 64 (32*2)=0x60040#64 from by decide] at h1
  rw [show (0x60000 : Word)+BitVec.ofNat 64 (32*3)=0x60060#64 from by decide] at h2
  exact ⟨hmk.1,hmk.2,h1,h2⟩
private theorem pre1_eval (s : MachineState) :
    let u0:=pre1Block.res.toState s
    u0.pc=0x5094#64 /\
    u0.getReg .x10=0x1000#64 /\
    u0.getMem 0x1000#64=(s.getMem 0x10e8#64 <<< 12)+4#64 /\
    u0.getMem 0x1008#64=s.getMem 0x10e0#64 >>> 9 /\
    u0.getMem 0x1030#64=0#64 /\
    u0.getMem 0x1038#64=0#64:=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [Result.toState_pc,pre1Block.res,E.eval]
  · simp only [Result.toState_getReg,pre1Block.res,RegFile.get,E.eval]
  all_goals
    simp only [Result.toState_getMem,pre1Block.res,memEval,Addr.eval,E.eval,BinOp.eval,sh12,sh9]
    repeat (first | rw [if_true] | rw [if_neg (by decide)])
private theorem pre2_eval (u0 : MachineState) (h10 : u0.getReg .x10=0x1000#64) :
    let u:=pre2Block.res.toState u0
    u.pc=0x50c4#64 /\
    u.getReg .x5=0#64 /\
    u.getReg .x10=0x1000#64 /\
    u.getReg .x11=64#64 /\
    u.getReg .x12=0x1040#64 /\
    u.getMem 0x1010#64=u0.getMem 0x60040#64 /\
    u.getMem 0x1018#64=u0.getMem 0x60048#64 /\
    u.getMem 0x1020#64=u0.getMem 0x60060#64 /\
    u.getMem 0x1028#64=u0.getMem 0x60068#64:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [Result.toState_pc,pre2Block.res,E.eval]
  · simp only [Result.toState_getReg,pre2Block.res,RegFile.get,E.eval]
  · simp only [Result.toState_getReg,pre2Block.res,RegFile.get,E.eval,h10]
  · simp only [Result.toState_getReg,pre2Block.res,RegFile.get,E.eval]
  · simp only [Result.toState_getReg,pre2Block.res,RegFile.get,E.eval,h10]; rfl
  all_goals
    simp only [Result.toState_getMem,pre2Block.res,memEval,Addr.eval,E.eval,h10]
    repeat (first | rw [if_pos (by decide)] | rw [if_neg (by decide)])
private theorem add_8_eq :
    (0x60040#64 : Word)+8#64=0x60048#64 /\
    (0x60060#64 : Word)+8#64=0x60068#64 /\
    (0x10e0#64 : Word)+8#64=0x10e8#64 /\
    (0x508c : Word)+BitVec.ofNat 64 (4*14)=0x50c4#64 /\
    (0x508c : Word)+BitVec.ofNat 64 (4*15)=0x50c8#64 /\
    (0x50c4#64 : Word)+4#64=0x50c8#64:=by
  decide
private theorem hbuf_addrs :
    (0x1000#64 : Word)+BitVec.ofNat 64 (8*0)=0x1000#64 /\
    (0x1000#64 : Word)+BitVec.ofNat 64 (8*1)=0x1008#64 /\
    (0x1000#64 : Word)+BitVec.ofNat 64 (8*2)=0x1010#64 /\
    (0x1000#64 : Word)+BitVec.ofNat 64 (8*3)=0x1018#64 /\
    (0x1000#64 : Word)+BitVec.ofNat 64 (8*4)=0x1020#64 /\
    (0x1000#64 : Word)+BitVec.ofNat 64 (8*5)=0x1028#64 /\
    (0x1000#64 : Word)+BitVec.ofNat 64 (8*6)=0x1030#64 /\
    (0x1000#64 : Word)+BitVec.ofNat 64 (8*7)=0x1038#64:=by
  decide
end RvsRead
theorem reread_run {im : Image} (hc : CodeAt im 0x2f58 rereadCode)
    (hs : CodeAt im 0x508c Loop.Store.shared) : ReadSpec im:=by
  open RvsRead ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
    ShrincsGolfCandidate.S2795.Scheme in
  intro s gd q g es ds hpc hdig hpair
  obtain ⟨hmk1,hmk2,hq1,hq2⟩:=pairF_roots hpair
  have hpos : s.getMem 0x10e0#64=w gd.pos.nat:=hdig.pos
  have hlf : s.getMem 0x10e8#64=w (gd.pos.leafAt 0):=by
    have h:=hdig.leaf 0 (by decide)
    rw [show (ADDR_POS : Word)+BitVec.ofNat 64 (8+8*0)=0x10e8#64 from add_8_eq.2.2.1] at h
    exact h
  have hlf_lt : gd.pos.leafAt 0 < 512:=gd.pos.lf0.isLt
  have hq1_1 : s.getMem 0x60048#64=nodeLo1 q.1.val:=by
    have h:=hq1.2.1;rw [add_8_eq.1] at h;exact h
  have hq2_1 : s.getMem 0x60068#64=nodeLo1 q.2.val:=by
    have h:=hq2.2.1;rw [add_8_eq.2.1] at h;exact h
  have hhdr : (s.getMem 0x10e8#64 <<< 12)+4#64 =
      BitVec.ofNat 64 (TAG_H_WOTS+(0 % 16)*2 ^ 8+(gd.pos.leafAt 0 % 4096)*2 ^ 12 +
        (0 % 2 ^ 24)*2 ^ 24+nodeHiBit q.1.val*2 ^ 48+nodeHiBit q.2.val*2 ^ 49):=by
    have hsum : TAG_H_WOTS+(0 % 16)*2 ^ 8+(gd.pos.leafAt 0 % 4096)*2 ^ 12 +
        (0 % 2 ^ 24)*2 ^ 24+nodeHiBit q.1.val*2 ^ 48+nodeHiBit q.2.val*2 ^ 49 =
        4+gd.pos.leafAt 0*2 ^ 12:=by
      rw [merkle_hiBit_zero hmk1,merkle_hiBit_zero hmk2,
        Nat.mod_eq_of_lt (by omega : gd.pos.leafAt 0 < 4096)]
      unfold TAG_H_WOTS;omega
    rw [hsum,hlf,w,bv_shl_ofNat_eq _ _ (by decide) (by omega),
      show (4#64 : Word)=BitVec.ofNat 64 4 from rfl,bv_ofNat_add,Nat.add_comm]
  have htr : s.getMem 0x10e0#64 >>> 9=BitVec.ofNat 64 (htTree 0 gd.pos.nat):=by
    rw [hpos,w,bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)];rfl
  have hsub_pre1 : CodeAt im 0x2f58#64 pre1Code:=by
    simpa [pre1Code] using CodeAt.sub hc 0 11 (by decide)
  have hpre1 : Steps im s 11 11 (pre1Block.res.toState s) :=
    symRun_sound pre1Block hsub_pre1 s hpc (by simp only [Result.obligs,pre1Block.res,Oblig.all])
  set u0:=pre1Block.res.toState s with hu0_def
  obtain ⟨hu0pc,hu0_10,hm0_0,hm0_1,hm0_6,hm0_7⟩:=pre1_eval s
  rw [← hu0_def] at hu0pc hu0_10 hm0_0 hm0_1 hm0_6 hm0_7
  have hm_pre1 : MemEqOutside [(0x1000,0x1040)] s u0:=by
    refine SymState.memEqOutside _ _ fun kv hkv a ha => ?_
    have out:=ha _ (List.mem_cons_self ..)
    simp only [pre1Block.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;>
      rintro rfl <;> simp [Addr.eval] at out
  have hsub_pre2 : CodeAt im 0x5094#64 pre2Code:=by
    simpa [pre2Code] using CodeAt.sub hs 2 12 (by decide)
  have hpre2 : Steps im u0 12 12 (pre2Block.res.toState u0) :=
    symRun_sound pre2Block hsub_pre2 u0 hu0pc (by
      simp only [Result.obligs,pre2Block.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,hu0_10]; decide)
  set u:=pre2Block.res.toState u0 with hu_def
  obtain ⟨hupc,hu5,hu10,hu11,hu12,hm2_2,hm2_3,hm2_4,hm2_5⟩:=pre2_eval u0 hu0_10
  rw [← hu_def] at hupc hu5 hu10 hu11 hu12 hm2_2 hm2_3 hm2_4 hm2_5
  have hm_pre2 : MemEqOutside [(0x1010,0x1030)] u0 u:=by
    refine SymState.memEqOutside _ _ fun kv hkv a ha => ?_
    have out:=ha _ (List.mem_cons_self ..)
    simp only [pre2Block.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval,E.eval,BinOp.eval,hu0_10]; rintro rfl; revert out; decide)
  have hpre : Steps im s 23 23 u := hpre1.trans hpre2
  have hm_pre : MemEqOutside [(0x1000,0x1040)] s u := by
    intro a ha
    have hlo : a.toNat < 0x1000 ∨ 0x1040 ≤ a.toNat := ha _ (List.mem_cons_self ..)
    exact (hm_pre2 a (by intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr; subst hr; omega)).trans
      (hm_pre1 a ha)
  have hm0 : u.getMem 0x1000#64=(s.getMem 0x10e8#64 <<< 12)+4#64 :=
    (hm_pre2 0x1000#64 (by decide)).trans hm0_0
  have hm1 : u.getMem 0x1008#64=s.getMem 0x10e0#64 >>> 9 :=
    (hm_pre2 0x1008#64 (by decide)).trans hm0_1
  have hm2 : u.getMem 0x1010#64=s.getMem 0x60040#64 :=
    hm2_2.trans (hm_pre1 0x60040#64 (by decide))
  have hm3 : u.getMem 0x1018#64=s.getMem 0x60048#64 :=
    hm2_3.trans (hm_pre1 0x60048#64 (by decide))
  have hm4 : u.getMem 0x1020#64=s.getMem 0x60060#64 :=
    hm2_4.trans (hm_pre1 0x60060#64 (by decide))
  have hm5 : u.getMem 0x1028#64=s.getMem 0x60068#64 :=
    hm2_5.trans (hm_pre1 0x60068#64 (by decide))
  have hm6 : u.getMem 0x1030#64=0#64 :=
    (hm_pre2 0x1030#64 (by decide)).trans hm0_6
  have hm7 : u.getMem 0x1038#64=0#64 :=
    (hm_pre2 0x1038#64 (by decide)).trans hm0_7
  have hwords : ∀ j < 8,u.getMem (0x1000#64+BitVec.ofNat 64 (8*j)) =
      (if j=0 then BitVec.ofNat 64 (TAG_H_WOTS+(0 % 16)*2 ^ 8 +
          (gd.pos.leafAt 0 % 4096)*2 ^ 12+(0 % 2 ^ 24)*2 ^ 24 +
          nodeHiBit q.1.val*2 ^ 48+nodeHiBit q.2.val*2 ^ 49)
       else if j=1 then BitVec.ofNat 64 (htTree 0 gd.pos.nat)
       else if j=2 then nodeLo0 q.1.val
       else if j=3 then nodeLo1 q.1.val
       else if j=4 then nodeLo0 q.2.val
       else if j=5 then nodeLo1 q.2.val
       else 0):=by
    intro j hj
    interval_cases j
    · rw [hbuf_addrs.1,hm0,hhdr];rfl
    · rw [hbuf_addrs.2.1,hm1,htr];rfl
    · rw [hbuf_addrs.2.2.1,hm2,hq1.1];rfl
    · rw [hbuf_addrs.2.2.2.1,hm3,hq1_1];rfl
    · rw [hbuf_addrs.2.2.2.2.1,hm4,hq2.1];rfl
    · rw [hbuf_addrs.2.2.2.2.2.1,hm5,hq2_1];rfl
    · rw [hbuf_addrs.2.2.2.2.2.2.1,hm6];rfl
    · rw [hbuf_addrs.2.2.2.2.2.2.2,hm7];rfl
  have hfetch : fetch im u=some (.base .ECALL) :=
    (CodeAt.fetch_at hs 14 0x00000073#32 rfl u (hupc.trans add_8_eq.2.2.2.1.symm)).trans decode_ecall
  have hvalid : hashArgumentsValid u=true :=
    hashArgumentsValid_of u 0x1000#64 0x1040#64 1 hu10 hu11 hu12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u=wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 q.1.val q.2.val:=by
    unfold wireHWots
    exact hashInput_eq_mkQuery u 0x1000#64 1 le_rfl _ hu10 hu11 (by decide) (by decide) hwords
  have hhash:=SimRun.of_hash hfetch hu5 hvalid hq
  have hsub_post1 : CodeAt im 0x50c8#64 post1Code:=by
    have h:=CodeAt.sub hs 15 1 (by decide)
    rw [add_8_eq.2.2.2.2.1] at h
    simpa [post1Code] using h
  have hsub_post2 : CodeAt im 0x2f84#64 post2Code:=by
    simpa [post2Code] using CodeAt.sub hc 11 2 (by decide)
  have hsub_post3 : CodeAt im 0x2f90#64 post3Code:=by
    simpa [post3Code] using CodeAt.sub hc 14 1 (by decide)
  have htop : (openFts (PairedVerify.old gd) q g es).top=(q.1.val,q.2.val):=rfl
  rw [askFts,htop]
  have hbind:=hhash.bind (m₂:=4)
    (P₂:=fun _ _ _ t y c₂ =>
      t.pc=0x1c48#64 /\ y=some (openFts (PairedVerify.old gd) q g es,ds) /\ c₂=⟨4,4,0,0⟩ /\
      MemEqOutside [(0x1040,0x1060)] u t)
    (fun v ans _ hv _ => by
      obtain ⟨rfl,_⟩:=hv
      have hvpc : (writeHash u ans).pc=0x50c8#64:=by
        rw [writeHash_pc,hupc,add_8_eq.2.2.2.2.2]
      have hpost1 : Steps im (writeHash u ans) 1 1 (post1Block.res.toState (writeHash u ans)) :=
        symRun_sound post1Block hsub_post1 (writeHash u ans) hvpc
          (by simp only [Result.obligs,post1Block.res,Oblig.all])
      set p1 := post1Block.res.toState (writeHash u ans)
      have hp1_10 : p1.getReg .x10 = 0x1000#64 := (SymState.regsPreserved (clob := []) rfl (writeHash u ans) _ .x10 (by simp)).trans ((writeHash_getReg u ans .x10).trans hu10)
      have hpost2 : Steps im p1 2 2 (post2Block.res.toState p1) :=
        symRun_sound post2Block hsub_post2 p1 rfl (by simp only [Result.obligs,post2Block.res,Oblig.all])
      set p2 := post2Block.res.toState p1
      have hp2pc : p2.pc = 0x2f90#64 := by
        simp only [p2, Result.toState_pc, post2Block.res, E.eval, CmpOp.eval, hp1_10]; rfl
      have hpost3 : Steps im p2 1 1 (post3Block.res.toState p2) :=
        symRun_sound post3Block hsub_post3 p2 hp2pc (by simp only [Result.obligs,post3Block.res,Oblig.all])
      have hm_post : ∀ a,(post3Block.res.toState p2).getMem a = (writeHash u ans).getMem a := fun a =>
        (SymState.memEq_of_nil post3MemNil p2 _ a).trans
          ((SymState.memEq_of_nil post2MemNil p1 _ a).trans (SymState.memEq_of_nil post1MemNil (writeHash u ans) _ a))
      refine (SimRun.of_steps_val (some (openFts (PairedVerify.old gd) q g es,ds)) ((hpost1.trans hpost2).trans hpost3)).conseq le_rfl ?_
      rintro t y c₂ ⟨rfl,rfl,rfl⟩ _
      refine ⟨rfl,rfl,rfl,fun a ha => ?_⟩
      have out:=ha _ (List.mem_cons_self ..)
      rw [hm_post a]
      apply writeHash_getMem_ne <;> rw [hu12] <;> rintro rfl <;> revert out <;> decide)
  refine (SimRun.steps_then hpre hbind).conseq (by decide) ?_
  rintro t y c ⟨c',⟨v,ans,c₁,c₂,⟨_,rfl⟩,_,⟨htpc,hy,rfl,hm_hi⟩,_,rfl⟩,_,rfl⟩ _
  refine ⟨by simp only [ExecCost.add,wireHWots,mkQuery_blocks,ORACLE_QUERY_RISCV_CYCLES];omega,
    htpc,hy,fun a ha => ?_⟩
  have hlo : a.toNat < 0x1000 \/ 0x1060 ≤ a.toNat:=ha (0x1000,0x1060) (List.mem_cons_self ..)
  have h1 : t.getMem a=u.getMem a:=hm_hi a (by
    intro r hr;simp only [List.mem_cons,List.not_mem_nil,or_false] at hr;subst hr;omega)
  have h2 : u.getMem a=s.getMem a:=hm_pre a (by
    intro r hr;simp only [List.mem_cons,List.not_mem_nil,or_false] at hr;subst hr;omega)
  exact h1.trans h2
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
