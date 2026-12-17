-- Modified 2026-12-16 (Yukon, link Q4 = our P7 ported): packer emit64 helper moved into the dead hole at 0x2440; base Yukon link Q3 on Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link Q2 = our P5 ported): two sign boot routines moved into unreachable holes; base Yukon link Q1 on Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Update intermediate signer byte-size identities. Use the compact read-only data layout. Use the shortened NTT section size. Use the new symmetric table size. Reserve 42 words for the shared digit decoder before the unrank entry.
import ShrincsGolfCandidate.Match.Machine.FtsOwnerSpec
import ShrincsGolfCandidate.Match.Machine.UJoin

/-! # F joint search

The three guard levels start from the HASH output of the eighth, quarter
or half. At each reduction save the node if the remaining step count equals
the digit. Preserve the endpoint bit alongside the saved opening. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Img (ADDR_HBUF ADDR_HOUT)
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

section ChainRun

abbrev W := BitVec.ofNat 64
abbrev gRegs := [Reg.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]
abbrev gBuf := (0x1000,0x1060)
abbrev gArea (p : Nat) := [gBuf,(p,p+32)]

structure Frame (p : Nat) (s t : MachineState) : Prop where
  regs : RegsPreserved gRegs s t
  mem : MemEqOutside (gArea p) s t

structure Param where
  pos : Nat
  ow : Nat
  d : Nat
  idx : Nat
  e : Nat
  p : Nat
  small : e < 128
  al : p % 8 = 0
  lo : 0xa40000 ≤ p
  hi : p+32 ≤ 0xb40000

abbrev hdr (g : Param) (st : Nat) := packHdr0 0 KIND_BGS_GUARD 0 g.idx g.d st 0

structure Args (g : Param) (st n : Nat) (s : MachineState) : Prop where
  h14 : s.getReg .x14 = hdr g st
  h15 : s.getReg .x15 = W g.p
  h16 : s.getReg .x16 = W n
  h17 : s.getReg .x17 = W g.e
  word : s.getMem 0x1008#64 = W (bgsWord1 g.pos 0 g.ow)
  p4 : s.getMem 0x1020#64 = 0#64
  p5 : s.getMem 0x1028#64 = 0#64
  p6 : s.getMem 0x1030#64 = 0#64
  p7 : s.getMem 0x1038#64 = 0#64

structure Live (g : Param) (st n : Nat) (s : MachineState) (x : Node) : Prop extends Args g st n s where
  pc : s.pc = 0x2390#64
  low : s.getReg .x10 = nodeLo0 x
  high : s.getReg .x11 = nodeLo1 x
  bit : s.getReg .x12 = W (nodeHiBit x)
  mid : n = g.e → NodeAt s (W g.p) x

structure Answer (s : MachineState) (a : BitVec 256) : Prop where
  w0 : s.getMem ADDR_HOUT = a.extractLsb' 0 64
  w1 : s.getMem (ADDR_HOUT + 8#64) = a.extractLsb' 64 64
  w2 : s.getMem (ADDR_HOUT + 16#64) = a.extractLsb' 128 64

open ShrincsGolfCandidate.S2795.Machine.Img (CODE_hout_node_c1)

/-- The relative call at word one targets the adjacent chain reducer.
The body from the digit comparison through the return has no other
external jumps. The caller saves its return address at sp+120. -/
def chainCode := [0x08700693#32,0x068000ef#32] ++ (CODE_SG_ms_f.drop 75).take 25
/-- Link Q2 (our P5): the first eleven words of the never-executed copy of `pickCode` at 0x2414 hold
the sign boot scan loop and its `jalr x0,0(x3)` return. Link Q4 (our P7): its last eight words
(0x2440) hold the packer's `emit64` helper and `jal x0` back to the packer's `emit_var`
(`packEmit`; see `Loop.Row.Final.hole_emit`). -/
def bootPickHole : List (BitVec 32) := [
  0x00043803#32, 0x00063883#32, 0x010787b3#32, 0x411787b3#32, 0x00f6b023#32, 0x00840413#32,
  0x00860613#32, 0x00868693#32, 0xfff70713#32, 0xfc071ee3#32, 0x00018067#32] ++
  [0x011512b3#32, 0x005862b3#32, 0x0057b023#32, 0x00878793#32, 0x00155813#32, 0xfff8c293#32,
  0x00585833#32, 0x4910506f#32]

def guards (rest : List (BitVec 32)) :=
  chainCode ++ (CODE_hout_node_c1 ++ (bootPickHole ++ rest))

structure At (im : Image) : Prop where
  loop : CodeAt im Retry.nextPC chainCode
  reduce : CodeAt im 0x23e4 CODE_hout_node_c1

theorem guards_length (rest : List (BitVec 32)) : (guards rest).length = 58+rest.length := by
  simp only [guards,List.length_append,show chainCode.length = 27 from rfl,
    show CODE_hout_node_c1.length = 12 from rfl,show bootPickHole.length = 19 from rfl]
  omega

theorem guards_at {im : Image} {rest : List (BitVec 32)}
    (code : CodeAt im Retry.nextPC (guards rest)) (hb : 58+rest.length < 2^32) :
    At im ∧ CodeAt im 0x2414 bootPickHole ∧ CodeAt im 0x2460 rest := by
  have len := guards_length rest
  refine ⟨⟨CodeAt.sub code 0 27 (by omega),CodeAt.sub code 27 12 (by omega)⟩,
    CodeAt.sub code 39 19 (by omega),?_⟩
  have a := CodeAt.sub code 58 rest.length (by omega)
  rw [show (guards rest).drop 58 = rest from rfl,List.take_length] at a
  exact a

abbrev fcut (i n : Nat) := (chainCode.drop i).take n
shrincs_block reduceC := symRun {} (fcut 0 2) 0x2378#64 2
shrincs_block testC := symRun {} (fcut 2 1) 0x2380#64 1
shrincs_block saveC := symRun {} (fcut 3 3) 0x2384#64 3
shrincs_block doneC := symRun {} (fcut 6 1) 0x2390#64 1
shrincs_block inputC := symRun {} (fcut 7 10) 0x2394#64 10
shrincs_block backC := symRun {} (fcut 18 5) 0x23c0#64 5
shrincs_block exitC := symRun { noAlias := true } (fcut 23 4) 0x23d4#64 4

variable {im : Image} {g : Param} {st n p : Nat} {s t u : MachineState} {x : Node} {a : BitVec 256}

theorem Frame.trans (h : Frame p s t) (k : Frame p t u) : Frame p s u :=
  ⟨h.regs.trans k.regs (fun _ z => z) (fun _ z => z),h.mem.trans k.mem⟩

theorem Frame.ofBuf (r : RegsPreserved gRegs s t) (m : MemEqOutside [gBuf] s t) : Frame p s t :=
  ⟨r,fun x hx => m x fun b hb => hx b (by simp only [List.mem_singleton] at hb; simp [hb,gArea])⟩

theorem Args.keep (a : Args g st n s) (r : RegsPreserved [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13] s t)
    (m : ∀ i : Word, i.toNat < 0xa40000 → t.getMem i = s.getMem i) : Args g st n t :=
  ⟨(r _ (by decide)).trans a.h14,(r _ (by decide)).trans a.h15,(r _ (by decide)).trans a.h16,
   (r _ (by decide)).trans a.h17,(m _ (by decide)).trans a.word,(m _ (by decide)).trans a.p4,
   (m _ (by decide)).trans a.p5,(m _ (by decide)).trans a.p6,(m _ (by decide)).trans a.p7⟩

theorem storeC (hc : At im) (pc : s.pc = 0x2384#64) (ptr : s.getReg .x15 = W g.p)
    (l : s.getReg .x10 = nodeLo0 x) (h : s.getReg .x11 = nodeLo1 x) (b : s.getReg .x12 = W (nodeHiBit x)) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x2390#64 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      MemEqOutside [(g.p,g.p+32)] s t ∧ NodeAt t (W g.p) x := by
  have al := g.al
  have hi := g.hi
  have run := symRun_sound saveC (CodeAt.sub hc.loop 3 3 (by decide)) s pc (by
    simp only [Result.obligs,saveC.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,W,ad8,BitVec.add_zero]
    repeat' apply And.intro
    all_goals exact ok (by omega) (by unfold MEMORY_BYTES; omega))
  let t := saveC.res.toState s
  have mem : ∀ j, t.getMem j =
      if j = W (g.p+16) then W (nodeHiBit x) else if j = W (g.p+8) then nodeLo1 x
      else if j = W g.p then nodeLo0 x else s.getMem j := by
    intro j
    simp only [t,Result.toState_getMem,saveC.res,memEval,Addr.eval,E.eval,ptr,W,ad8,BitVec.add_zero,l,h,b]
  refine ⟨t,run,rfl,by intro i; cases i <;> rfl,?_,?_⟩
  · intro j hj
    have := hj _ (List.mem_singleton_self _)
    rw [mem]
    split_ifs <;> first | rfl | (subst j; rw [tn (by unfold MEMORY_BYTES; omega)] at this; omega)
  · unfold NodeAt
    rw [mem,mem,mem,show W g.p + 8#64 = W (g.p+8) from ad8 _ 8,show W g.p + 16#64 = W (g.p+16) from ad8 _ 16]
    simp only [W,if_true]
    repeat' apply And.intro
    all_goals repeat' rw [if_neg (ne' (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega))]
    all_goals trivial

theorem reduceRun (hc : At im) (pc : s.pc = 0x2378#64) (args : Args g st n s) (hn : n < 128) (out : Answer s a) :
    ∃ t k, k ≤ 21 ∧ Steps im s (k-3) k t ∧ Live g st n t (chainNodeOf a) ∧ Frame g.p s t ∧
      (n ≠ g.e → ∀ i, t.getMem i = s.getMem i) := by
  have pre := symRun_sound reduceC (CodeAt.sub hc.loop 0 2 (by decide)) s pc trivial
  let v := reduceC.res.toState s
  obtain ⟨w,run,pw,l,h,b,r,m⟩ := houtNodeChain_spec hc.reduce v rfl a rfl out.w0 out.w1 out.w2
  have p : w.pc = 0x2380#64 := by rw [pw]; change 0x2380#64 &&& ~~~1#64 = _; decide
  have test := symRun_sound testC (CodeAt.sub hc.loop 2 1 (by decide)) w p trivial
  let u := testC.res.toState w
  have ru : RegsPreserved [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13] s u := by
    intro i hi
    have e := r i (fun z => hi ((by decide : ∀ i ∈ houtNodeC1Clob, i ∈ [Reg.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13]) i z))
    cases i <;> first | exact e | simp at hi
  have mu : ∀ i, u.getMem i = s.getMem i := m
  have au := args.keep ru (fun i _ => mu i)
  have pu : u.pc = if n = g.e then 0x2384#64 else 0x2390#64 := by
    have e : (w.getReg .x16 = w.getReg .x17) ↔ n = g.e := by
      change (u.getReg .x16 = u.getReg .x17) ↔ _
      rw [au.h16,au.h17]
      exact ⟨fun z => by
        have h := congrArg BitVec.toNat z
        rw [tn (by unfold MEMORY_BYTES; omega),tn (by have := g.small; unfold MEMORY_BYTES; omega)] at h
        exact h,fun z => by rw [z]⟩
    simp [u,testC.res,E.eval,CmpOp.eval,e]
  have z := (pre.trans run).trans test
  by_cases eq : n = g.e
  · obtain ⟨t,run',pt,rt,mt,mid⟩ := storeC hc (g := g) (x := chainNodeOf a) (pu.trans (if_pos eq)) au.h15 l h b
    have at' := au.keep (t := t) (fun i _ => rt i) (fun i hi => mt i (by
      intro q hq; rw [List.mem_singleton.mp hq]; exact Or.inl (hi.trans_le g.lo)))
    refine ⟨t,21,le_rfl,z.trans run',⟨at',pt,(rt _).trans l,(rt _).trans h,(rt _).trans b,fun _ => mid⟩,
      ⟨fun i hi => (rt i).trans (ru.mono (by decide : ∀ j ∈ [Reg.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13], j ∈ gRegs) i hi),?_⟩,
      fun ne => absurd eq ne⟩
    intro i hi
    exact (mt i fun q hq => hi q (List.mem_cons_of_mem _ hq)).trans (mu i)
  · exact ⟨u,18,by decide,z,⟨au,pu.trans (if_neg eq),l,h,b,fun e => absurd e eq⟩,
      ⟨ru.mono (by decide),fun i _ => mu i⟩,fun _ => mu⟩


theorem guardQuery (live : Live g st (n+1) s x) (tv : t.getReg .x10 = ADDR_HBUF) (tl : t.getReg .x11 = 64#64)
  (mem : ∀ i, t.getMem i =
      if i = 0x1018#64 then nodeLo1 x else if i = 0x1010#64 then nodeLo0 x
      else if i = 0x1000#64 then (W (nodeHiBit x) <<< 40) ||| hdr g st else s.getMem i) :
    hashInput t = wireBgsGuard g.pos 0 g.ow g.d g.idx st x := by
  · unfold wireBgsGuard wireCircuit
    apply hashInput_eq_mkQuery t ADDR_HBUF 1 le_rfl _ tv tl (by decide) (by decide)
    intro i hi
    refine (mem _).trans ?_
    interval_cases i <;> simp [ADDR_HBUF,nodesPayloadWord,hiMaskOf_singleton]
    · rw [BitVec.or_comm]
      exact packHdr0_or_hiMask _ _ _ _ _ _ (lt_trans (nodeHiBit_lt2 x) (by decide))
    · exact live.word
    · exact live.p4
    · exact live.p5
    · exact live.p6
    · exact live.p7

theorem stepInput (hc : At im) (live : Live g st (n+1) s x) (hn : n+1 < 128) :
    ∃ t, Steps im s 11 11 t ∧ t.pc = 0x23bc#64 ∧ t.getReg .x5 = 0#64 ∧
      hashArgumentsValid t = true ∧ hashInput t = wireBgsGuard g.pos 0 g.ow g.d g.idx st x ∧
      t.getReg .x12 = ADDR_HOUT ∧ Args g st (n+1) t ∧
      RegsPreserved gRegs s t ∧ MemEqOutside [gBuf] s t := by
  have branch := symRun_sound doneC (CodeAt.sub hc.loop 6 1 (by decide)) s live.pc trivial
  let v := doneC.res.toState s
  have nz : s.getReg .x16 ≠ 0#64 := by
    rw [live.h16]
    exact ne' (by unfold MEMORY_BYTES; omega) (by decide) (by omega)
  have pv : v.pc = 0x2394#64 := by simp [v,doneC.res,E.eval,CmpOp.eval,nz]
  have pre := symRun_sound inputC (CodeAt.sub hc.loop 7 10 (by decide)) v pv (by
    simp [Result.obligs,inputC.res,Oblig.all])
  let t := inputC.res.toState v
  have tv : t.getReg .x10 = ADDR_HBUF := rfl
  have tl : t.getReg .x11 = 64#64 := rfl
  have mem : ∀ i, t.getMem i =
      if i = 0x1018#64 then nodeLo1 x else if i = 0x1010#64 then nodeLo0 x
      else if i = 0x1000#64 then (W (nodeHiBit x) <<< 40) ||| hdr g st else s.getMem i := by
    intro i
    simp only [t,v,Result.toState_getMem,Result.toState_getReg,inputC.res,doneC.res,RegFile.get,
      memEval,Addr.eval,E.eval,BinOp.eval,BitVec.reduceToNat,Nat.reduceMod,live.low,live.high,live.bit,live.h14]
  refine ⟨t,branch.trans pre,rfl,rfl,hashArgumentsValid_of t ADDR_HBUF ADDR_HOUT 1 tv tl rfl le_rfl
    (by decide) (by decide) (by decide) (by decide),guardQuery live tv tl mem,rfl,?_,?_,?_⟩
  · exact ⟨live.h14,live.h15,live.h16,live.h17,by rw [mem]; exact live.word,
      by rw [mem]; exact live.p4,by rw [mem]; exact live.p5,by rw [mem]; exact live.p6,by rw [mem]; exact live.p7⟩
  · intro r hr
    cases r <;> first | rfl | simp [gRegs] at hr
  · intro i hi
    have := hi gBuf (by simp)
    rw [mem]
    split_ifs <;> first | rfl | (subst i; exfalso; revert this; decide)


theorem advance (hc : At im) (pc : t.pc = 0x23bc#64) (dest : t.getReg .x12 = ADDR_HOUT)
    (args : Args g st (n+1) t) (h : st+1 < 128) (a : BitVec 256) :
    ∃ v, Steps im (writeHash t a) 5 5 v ∧ v.pc = 0x2378#64 ∧
      Args g (st+1) n v ∧ Answer v a ∧ RegsPreserved gRegs t v ∧ MemEqOutside [gBuf] t v := by
  have p : (writeHash t a).pc = 0x23c0#64 := by rw [writeHash_pc,pc]; rfl
  have run := symRun_sound backC (CodeAt.sub hc.loop 18 5 (by decide)) _ p trivial
  let v := backC.res.toState (writeHash t a)
  have k : ∀ i : Word, i.toNat < 0x1040 ∨ 0x1060 ≤ i.toNat → v.getMem i = t.getMem i := by
    intro i hi
    change (writeHash t a).getMem i = _
    apply writeHash_getMem_ne
    all_goals rw [dest]; intro eq; have := congrArg BitVec.toNat eq; simp [ADDR_HOUT] at this; omega
  have out := writeHash_getMem_words t a
  rw [dest] at out
  refine ⟨v,run,rfl,⟨?_,?_,?_,?_,(k _ (by decide)).trans args.word,(k _ (by decide)).trans args.p4,
    (k _ (by decide)).trans args.p5,(k _ (by decide)).trans args.p6,(k _ (by decide)).trans args.p7⟩,
    ⟨out.1,out.2.1,out.2.2.1⟩,?_,?_⟩
  · simp only [v,Result.toState_getReg,backC.res,RegFile.get,E.eval,BinOp.eval,writeHash_getReg,args.h14]
    exact packHdr0_add_step _ _ _ _ _ h
  · exact (writeHash_getReg t a _).trans args.h15
  · simp only [v,Result.toState_getReg,backC.res,RegFile.get,E.eval,BinOp.eval,writeHash_getReg,args.h16]
    exact dec1 n
  · exact (writeHash_getReg t a _).trans args.h17
  · intro r hr
    exact (SymState.regsPreserved (st := backC.res.st) (clob := gRegs) rfl (writeHash t a) _ r hr).trans (writeHash_getReg t a r)
  · intro i hi
    have := hi gBuf (by simp)
    exact k i (by unfold gBuf at this; dsimp only at this; omega)

theorem oneGuard (hc : At im) (live : Live g st (n+1) s x) (h : st+n+1 < 128) :
    Amt im s (hQuery (wireBgsGuard g.pos 0 g.ow g.d g.idx st x)) 37 fun t a _ m =>
      m = 1 ∧ Live g (st+1) n t (chainNodeOf a) ∧ Frame g.p s t ∧
        (n ≠ g.e → MemEqOutside [gBuf] s t) := by
  obtain ⟨t,z,p,h5,hv,hq,d,args,rt,mt⟩ := stepInput hc live (by omega)
  have hf : fetch im t = some (.base .ECALL) :=
    (CodeAt.fetch_at hc.loop 17 0x00000073#32 rfl t p).trans decode_ecall
  refine Amt.hashS z hf h5 hv hq rfl fun a => ?_
  obtain ⟨v,y,p',args',hv',rv,mv⟩ := advance hc p d args (by omega) a
  obtain ⟨u,k,hk,y',live',fr,mu⟩ := reduceRun hc p' args' (by omega) hv'
  have r := rt.trans rv (fun _ z => z) (fun _ z => z) (c := gRegs)
  have m := mt.trans mv
  exact ⟨u,_,_,37,y.trans y',by omega,by omega,le_rfl,rfl,live',
    (Frame.ofBuf r m).trans fr,fun ne i hi => (mu ne i).trans (m i hi)⟩


/-- A segment ending with n steps left. Once the segment starts at or
below the digit, no further transition writes the saved opening. -/
theorem segment (hc : At im) (len : Nat) (live : Live g st (len+n) s x) (h : st+len+n < 128) :
    Amt im s (ftsChainM g.pos 0 g.ow g.d g.idx st len x) (37*len)
      fun t y _ m => m = len ∧ Live g (st+len) n t y ∧ Frame g.p s t ∧
        (len+n ≤ g.e → MemEqOutside [gBuf] s t) := by
  induction len generalizing st s x with
  | zero =>
    rw [ftsChainM]
    rw [Nat.zero_add] at live
    exact Amt.pure ⟨rfl,live,⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ _ => rfl⟩
  | succ len ih =>
    rw [ftsChainM]
    rw [show len+1+n = len+n+1 by omega] at live
    refine Amt.bind (oneGuard hc live (by omega)) (by omega) ?_
    rintro u a k m hk ⟨rfl,L,F,M⟩
    refine (ih (st := st+1) L (by omega)).mono (by omega) ?_
    rintro t y j b _ ⟨Lb,L',F',M'⟩
    rw [show st+len.succ = st+1+len by omega]
    exact ⟨by omega,L',F.trans F',fun le => (M (by omega)).trans (M' (by omega))⟩

theorem keepMid (m : MemEqOutside [gBuf] s t) (mid : NodeAt s (W g.p) x) :
    NodeAt t (W g.p) x := by
  have keep : ∀ i ≤ 16, t.getMem (W g.p + W i) = s.getMem (W g.p + W i) := by
    intro i hi
    apply m
    intro r hr
    rw [List.mem_singleton.mp hr,ad8,tn (by have := g.hi; unfold MEMORY_BYTES; omega)]
    exact Or.inr (by have := g.lo; unfold gBuf; dsimp; omega)
  have z := keep 0 (by decide)
  rw [show W 0 = 0#64 by rfl,BitVec.add_zero] at z
  exact ⟨z.trans mid.1,(keep 8 (by decide)).trans mid.2.1,(keep 16 (by decide)).trans mid.2.2⟩

theorem both (hc : At im) (live : Live g 0 (cap 0 g.d) s x) (e : g.e ≤ cap 0 g.d) (h : cap 0 g.d < 128) :
    Amt im s (ftsChainSaveM 16 g.pos 0 g.ow g.d g.idx g.e x) (37*cap 0 g.d)
      fun t y _ m => m = cap 0 g.d ∧ Live g (cap 0 g.d) 0 t y.1 ∧ Frame g.p s t ∧ NodeAt t (W g.p) y.2 := by
  unfold ftsChainSaveM
  rw [show CodeW.capAt 16 g.ow 0 g.d = cap 0 g.d from rfl]
  have first := segment hc (n := g.e) (cap 0 g.d - g.e) (st := 0) (s := s) (x := x)
    (by rw [Nat.sub_add_cancel e]; exact live) (by omega)
  refine Amt.bind first (by omega) ?_
  rintro u mid k m hk ⟨rfl,L,F,_⟩
  rw [Nat.zero_add] at L
  refine Amt.bind (segment hc (n := 0) g.e L (by omega)) (by omega) ?_
  rintro t y j b _ ⟨rfl,L',F',M'⟩
  rw [show (cap 0 g.d - g.e) + g.e = cap 0 g.d by omega] at L'
  exact Amt.pure ⟨by omega,L',F.trans F',keepMid (g := g) (M' le_rfl) (L.mid rfl)⟩


structure Returned (g : Param) (ra : Word) (t : MachineState) (x y : Node) : Prop where
  pc : t.pc = ra &&& ~~~1#64
  link : t.getReg .x1 = ra
  low : t.getReg .x10 = nodeLo0 x
  high : t.getReg .x11 = nodeLo1 x
  zero : t.getReg .x12 = 0#64
  bit : t.getMem (W (g.p+24)) = W (nodeHiBit x)
  mid : NodeAt t (W g.p) y

def Stack (F : Nat) := F%8 = 0 ∧ 0xf80000 ≤ F ∧ F+144 ≤ 0xfa0000

variable {F : Nat} {ra : Word}

theorem leave (hc : At im) (ht : Stack F) (live : Live g st 0 s x) {mid : Node} (hm : NodeAt s (W g.p) mid)
    (sp : s.getReg .x2 = W F) (save : s.getMem (W (F+120)) = ra) :
    ∃ t, Steps im s 5 5 t ∧ Returned g ra t x mid ∧ Frame g.p s t := by
  have branch := symRun_sound doneC (CodeAt.sub hc.loop 6 1 (by decide)) s live.pc trivial
  let v := doneC.res.toState s
  have pv : v.pc = 0x23d4#64 := by simp [v,doneC.res,E.eval,CmpOp.eval,live.h16,W]
  obtain ⟨al,lo,hi⟩ := ht
  have pa := g.al
  have ph := g.hi
  have lim : MEMORY_BYTES = 2^24 := rfl
  have v2 : v.getReg .x2 = W F := sp
  have vp : v.getReg .x15 = W g.p := live.h15
  have run := symRun_sound exitC (CodeAt.sub hc.loop 23 4 (by decide)) v pv (by
    simp only [Result.obligs,exitC.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,v2,vp,W,ad8]
    repeat' apply And.intro
    all_goals first | exact ok (by omega) (by unfold MEMORY_BYTES at *; omega)
                    | exact ne' (by unfold MEMORY_BYTES at *; omega) (by unfold MEMORY_BYTES at *; omega) (by omega))
  let t := exitC.res.toState v
  have mem : ∀ i, t.getMem i = if i = W (g.p+24) then W (nodeHiBit x) else s.getMem i := by
    intro i
    have vx : v.getReg .x12 = W (nodeHiBit x) := live.bit
    simp only [t,Result.toState_getMem,exitC.res,memEval,Addr.eval,E.eval,vp,W,ad8,vx]
    rfl
  have link : t.getReg .x1 = ra := by
    simp only [t,Result.toState_getReg,exitC.res,RegFile.get,E.eval,BinOp.eval,v2,W,ad8]
    exact save
  refine ⟨t,branch.trans run,⟨?_,link,live.low,live.high,rfl,by rw [mem,if_pos rfl],?_⟩,?_,?_⟩
  · rw [← link]; rfl
  · unfold NodeAt at hm ⊢
    rw [mem,mem,mem,show W g.p + 8#64 = W (g.p+8) from ad8 _ 8,show W g.p + 16#64 = W (g.p+16) from ad8 _ 16]
    repeat' rw [if_neg (ne' (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega))]
    rw [show W g.p + 8#64 = W (g.p+8) from ad8 _ 8,show W g.p + 16#64 = W (g.p+16) from ad8 _ 16] at hm
    exact hm
  · intro r hr
    cases r <;> first | rfl | simp [gRegs] at hr
  · intro i hi
    have := hi (g.p,g.p+32) (by simp [gArea])
    rw [mem,if_neg]
    intro eq
    rw [eq,tn (by unfold MEMORY_BYTES; omega)] at this
    omega


theorem Frame.save (ht : Stack F) (h : Frame g.p s t) (sav : s.getMem (W (F+120)) = ra) :
    t.getMem (W (F+120)) = ra := by
  obtain ⟨_,lo,hi⟩ := ht
  have ph := g.hi
  have lim : MEMORY_BYTES = 2^24 := rfl
  refine (h.mem _ ?_).trans sav
  intro r hr
  rw [tn (by omega)]
  simp only [gArea,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> right <;> dsimp only [gBuf] <;> omega

theorem guardRun (hc : At im) (ht : Stack F) (pc : s.pc = 0x2378#64) (args : Args g 0 (cap 0 g.d) s)
    (out : Answer s a) (sp : s.getReg .x2 = W F) (save : s.getMem (W (F+120)) = ra)
    (e : g.e ≤ cap 0 g.d) (h : cap 0 g.d < 128) :
    Amt im s (ftsChainSaveM 16 g.pos 0 g.ow g.d g.idx g.e (chainNodeOf a)) (26+37*cap 0 g.d)
      fun t y _ m => m = cap 0 g.d ∧ Returned g ra t y.1 y.2 ∧ Frame g.p s t := by
  obtain ⟨u,k,hk,z,L,F,_⟩ := reduceRun hc pc args h out
  refine (Amt.steps (k1 := 21) (K := 37*cap 0 g.d + 5) z (by omega) hk ?_).mono (by omega) (fun _ _ _ _ _ h => h)
  rw [← bind_pure (ftsChainSaveM ..)]
  refine Amt.bind (both hc L e h) (by omega) ?_
  rintro v y j m hj ⟨rfl,L',F',hm⟩
  have f := F.trans F'
  obtain ⟨t,z',ret,last⟩ := leave hc ht L' hm ((f.regs _ (by decide)).trans sp) (f.save ht save)
  exact (Amt.steps (k1 := 5) (K := 0) z' le_rfl le_rfl (Amt.pure ⟨rfl,ret,f.trans last⟩)).mono
    (by omega) (fun _ _ _ _ _ h => h)


open ShrincsGolfCandidate.S2795.Machine.Img (CODE_hash_merge_m)

/-- Use the same entry for eighth, quarter and half merges. x8 and x25
are the heap and list indices. x19 through x21 hold the guard header,
chain length and digit, untouched by the two-child HASH. -/
def setupCode : List (BitVec 32) := [
  0x00098713#32,0x000a0813#32,0x000a8893#32,0x00a407b7#32,0x00a41293#32,0x005787b3#32,
  0x005c9293#32,0x005787b3#32,0x00001337#32,0x02033023#32,0x02033423#32,0xe9dff06f#32]

def block (rest : List (BitVec 32)) := guards (CODE_hash_merge_m ++ (setupCode ++ rest))

structure Blocks (im : Image) : Prop extends At im where
  merge : CodeAt im 0x2460 CODE_hash_merge_m
  setup : CodeAt im 0x24b0 setupCode

theorem block_length (rest : List (BitVec 32)) : (block rest).length = 90 + rest.length := by
  rw [block,guards_length,List.length_append,List.length_append,
    show CODE_hash_merge_m.length = 20 from rfl,show setupCode.length = 12 from rfl]
  omega

theorem block_at {im : Image} {rest : List (BitVec 32)}
    (code : CodeAt im Retry.nextPC (block rest)) (hb : 90+rest.length < 2^32) :
    Blocks im ∧ CodeAt im 0x2414 bootPickHole ∧ CodeAt im 0x24e0 rest := by
  have h : (CODE_hash_merge_m ++ (setupCode ++ rest)).length = 32 + rest.length := by
    rw [List.length_append,List.length_append,show CODE_hash_merge_m.length = 20 from rfl,
      show setupCode.length = 12 from rfl]; omega
  obtain ⟨loop,pick,more⟩ := guards_at code (by omega)
  refine ⟨⟨loop,CodeAt.sub more 0 20 (by omega),CodeAt.sub more 20 12 (by omega)⟩,pick,?_⟩
  have a := CodeAt.sub more 32 rest.length (by omega)
  rw [show (CODE_hash_merge_m ++ (setupCode ++ rest)).drop 32 = rest from rfl,List.take_length] at a
  exact a

structure Info (g : Param) (i j : Nat) (s : MachineState) : Prop where
  index : s.getReg .x8 = W i
  number : s.getReg .x25 = W j
  header : s.getReg .x19 = hdr g 0
  count : s.getReg .x20 = W (cap 0 g.d)
  digit : s.getReg .x21 = W g.e

structure Raw (g : Param) (s : MachineState) (a : BitVec 256) : Prop extends Answer s a where
  word : s.getMem 0x1008#64 = W (bgsWord1 g.pos 0 g.ow)
  p6 : s.getMem 0x1030#64 = 0#64
  p7 : s.getMem 0x1038#64 = 0#64

shrincs_block setupBlock := symRun {} setupCode 0x24b0#64 12

variable {i j nonce : Nat} {y : Node}

theorem setup_run (hc : Blocks im) (pc : s.pc = 0x24b0#64) (src : Info g i j s)
    (raw : Raw g s a) (hs : g.p = slot i j) :
    ∃ t, Steps im s 12 12 t ∧ t.pc = Retry.nextPC ∧ Args g 0 (cap 0 g.d) t ∧
      Answer t a ∧ Frame g.p s t := by
  have step := symRun_sound setupBlock hc.setup s pc (by simp [Result.obligs,setupBlock.res,Oblig.all])
  let t := setupBlock.res.toState s
  have mem (p : Word) : t.getMem p =
      if p = 0x1028 then 0 else if p = 0x1020 then 0 else s.getMem p := rfl
  have ptr : t.getReg .x15 = W g.p := by
    simp only [t,Result.toState_getReg,setupBlock.res,RegFile.get,E.eval,BinOp.eval,BitVec.reduceToNat,Nat.reduceMod]
    rw [src.index,src.number,← BitVec.twoPow_mul_eq_shiftLeft,← BitVec.twoPow_mul_eq_shiftLeft,
      hs,slot,W,BitVec.ofNat_add,BitVec.ofNat_add 0xa40000 (1024*i),
      BitVec.ofNat_mul 1024 i,BitVec.ofNat_mul 32 j,BitVec.add_comm (BitVec.ofNat 64 0xa40000)]
    rfl
  refine ⟨_,step,rfl,⟨src.header,ptr,src.count,src.digit,by rw [mem]; exact raw.word,
    rfl,rfl,by rw [mem]; exact raw.p6,by rw [mem]; exact raw.p7⟩,
    ⟨by rw [mem]; exact raw.w0,by rw [mem]; exact raw.w1,by rw [mem]; exact raw.w2⟩,
    Frame.ofBuf (SymState.regsPreserved rfl s _) ?_⟩
  intro p hp
  have bd := hp gBuf (by simp)
  rw [mem]
  split_ifs <;> first | rfl | (subst p; exfalso; revert bd; decide)


structure Merge (g : Param) (i j nonce : Nat) (s : MachineState) (x y : Node) : Prop
    extends Info g i j s where
  pc : s.pc = 0x2460
  link : s.getReg .x1 = 0x24b0
  x10 : s.getReg .x10 = packHdr0 0 KIND_BGS_NODE 0 g.idx (g.d+1) nonce 0
  x11 : s.getReg .x11 = W (bgsWord1 g.pos 0 g.ow)
  x12 : s.getReg .x12 = nodeLo0 x
  x13 : s.getReg .x13 = nodeLo1 x
  x14 : s.getReg .x14 = W (nodeHiBit x)
  x15 : s.getReg .x15 = nodeLo0 y
  x16 : s.getReg .x16 = nodeLo1 y
  x17 : s.getReg .x17 = W (nodeHiBit y)

def mergeQ (g : Param) (nonce : Nat) (x y : Node) :=
  wireCircuit 1 le_rfl KIND_BGS_NODE 0 (bgsWord1 g.pos 0 g.ow) g.idx (g.d+1) nonce [x,y]

theorem mergeAsk (hc : Blocks im) (h : Merge g i j nonce s x y) :
    Amt im s (hQuery (mergeQ g nonce x y)) 20 fun t a _ m =>
      m = 1 ∧ Raw g t a ∧ Frame g.p s t ∧ t.pc = 0x24b0 ∧ Info g i j t := by
  refine (hashMergePacket hc.merge s h.pc KIND_BGS_NODE 0 (bgsWord1 g.pos 0 g.ow)
    g.idx (g.d+1) nonce x y h.x10 h.x11 h.x12 h.x13 h.x14 h.x15 h.x16 h.x17).conseq le_rfl ?_
  rintro t a c ⟨pc,w0,w1,w2,_,r,m,_,_,_,_,buf,rfl⟩ _
  exact ⟨20,le_rfl,le_rfl,by decide,rfl,⟨⟨w0,w1,w2⟩,buf 1 (by decide),buf 6 (by decide),buf 7 (by decide)⟩,
    Frame.ofBuf (r.mono (by decide)) m,by rw [pc,h.link]; rfl,
    (r _ (by decide)).trans h.index,(r _ (by decide)).trans h.number,
    (r _ (by decide)).trans h.header,(r _ (by decide)).trans h.count,(r _ (by decide)).trans h.digit⟩

def guardM (g : Param) (nonce : Nat) (x y : Node) := do
  let a ← hQuery (mergeQ g nonce x y)
  ftsChainSaveM 16 g.pos 0 g.ow g.d g.idx g.e (chainNodeOf a)

theorem mergeRun (hc : Blocks im) (ht : Stack F) (h : Merge g i j nonce s x y)
    (sp : s.getReg .x2 = W F) (save : s.getMem (W (F+120)) = ra)
    (hs : g.p = slot i j) (depth : g.d < 3) (digit : g.e ≤ cap 0 g.d) :
    Amt im s (guardM g nonce x y) (58 + 37*cap 0 g.d)
      fun t v _ m => m = 1 + cap 0 g.d ∧ Returned g ra t v.1 v.2 ∧ Frame g.p s t := by
  unfold guardM
  refine Amt.bind (mergeAsk hc h) (by omega) ?_
  rintro t a j' m hj ⟨rfl,raw,f,pc,info⟩
  obtain ⟨u,z,pu,args,out,fu⟩ := setup_run hc pc info raw hs
  have fr := f.trans fu
  have small : cap 0 g.d < 128 := by
    rcases (show g.d = 0 ∨ g.d = 1 ∨ g.d = 2 by omega) with hd|hd|hd <;> rw [hd] <;> decide
  have body := guardRun hc.toAt ht pu args out ((fr.regs _ (by decide)).trans sp)
    (fr.save ht save) digit small
  refine (Amt.steps (k1 := 12) (K := 26+37*cap 0 g.d) z le_rfl le_rfl
    (body.mono le_rfl ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
  rintro u y _ _ _ ⟨rfl,ret,fr'⟩
  exact ⟨rfl,ret,fr.trans fr'⟩

/-- Bridge the three guard depths to the entry type used by the search.
The heap address uses i, while z is the index within the level. -/
def params (pos z d width : Nat) (ds : List Nat) (hi : i < 1024) (hj : j < 32)
    (small : ds.getD d 0 < 128) : Param :=
  ⟨pos,z / width,d,z % width,ds.getD d 0,slot i j,small,
    (slot_room hi hj).1,(slot_room hi hj).2.1,(slot_room hi hj).2.2.1⟩

def MergePost (g : Param) (ra : Word) (s : MachineState) (k l r : Nat)
    (t : MachineState) (e : PEnt) (_ m : Nat) : Prop :=
  m = ftsWeight k ∧ Returned g ra t e.v e.mid ∧ Frame g.p s t ∧ e.li = l ∧ e.ri = r

variable {pos z : Nat} {tops : List (Node × Node)} {ds : List Nat}

theorem eighth_spec (hc : Blocks im) (ht : Stack F) (sp : s.getReg .x2 = W F)
    (save : s.getMem (W (F+120)) = ra) (hi : i < 1024) (hj : j < 32)
    (dg : ds.getD 2 0 ≤ cap 0 2) :
    let g := params pos z 2 8 ds hi hj (dg.trans_lt (by decide))
    Merge g i j j s (tops.getD z 0).1 (tops.getD z 0).2 →
    Amt im s (tipP (ftsCtx pos tops ds) 0 z j) 354 (MergePost g ra s 0 0 0) := by
  intro g h
  have eq : tipP (ftsCtx pos tops ds) 0 z j =
      (guardM g j (tops.getD z 0).1 (tops.getD z 0).2 >>= fun v =>
        pure (PEnt.mk v.1 0 0 v.2)) := by
    rw [guardM,bind_assoc]
    rfl
  rw [eq]
  refine Amt.bind (mergeRun hc ht h sp save rfl (show 2 < 3 by decide) dg) le_rfl ?_
  rintro t y _ _ _ ⟨rfl,p,f⟩
  exact Amt.pure ⟨rfl,p,f,rfl,rfl⟩

variable {left right : PSt} {l r : Nat}

theorem quarter_spec (hc : Blocks im) (ht : Stack F) (sp : s.getReg .x2 = W F)
    (save : s.getMem (W (F+120)) = ra) (hi : i < 1024) (hj : j < 32)
    (dg : ds.getD 1 0 ≤ cap 0 1) :
    let g := params pos z 1 4 ds hi hj (dg.trans_lt (by decide))
    Merge g i j 0 s (left.at' l) (right.at' r) →
    Amt im s (askP (ftsCtx pos tops ds) 1 z left right (l,r)) 280 (MergePost g ra s 1 l r) := by
  intro g h
  have eq : askP (ftsCtx pos tops ds) 1 z left right (l,r) =
      (guardM g 0 (left.at' l) (right.at' r) >>= fun v => pure (PEnt.mk v.1 l r v.2)) := by
    rw [guardM,bind_assoc]
    rfl
  rw [eq]
  refine Amt.bind (mergeRun hc ht h sp save rfl (show 1 < 3 by decide) dg) le_rfl ?_
  rintro t y _ _ _ ⟨rfl,p,f⟩
  exact Amt.pure ⟨rfl,p,f,rfl,rfl⟩

theorem half_spec (hc : Blocks im) (ht : Stack F) (sp : s.getReg .x2 = W F)
    (save : s.getMem (W (F+120)) = ra) (hi : i < 1024) (hj : j < 32)
    (dg : ds.getD 0 0 ≤ cap 0 0) :
    let g := params pos z 0 2 ds hi hj (dg.trans_lt (by decide))
    Merge g i j 0 s (left.at' l) (right.at' r) →
    Amt im s (askP (ftsCtx pos tops ds) 2 z left right (l,r)) 206 (MergePost g ra s 2 l r) := by
  intro g h
  have eq : askP (ftsCtx pos tops ds) 2 z left right (l,r) =
      (guardM g 0 (left.at' l) (right.at' r) >>= fun v => pure (PEnt.mk v.1 l r v.2)) := by
    rw [guardM,bind_assoc]
    rfl
  rw [eq]
  refine Amt.bind (mergeRun hc ht h sp save rfl (show 0 < 3 by decide) dg) le_rfl ?_
  rintro t y _ _ _ ⟨rfl,p,f⟩
  exact Amt.pure ⟨rfl,p,f,rfl,rfl⟩

end ChainRun
end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Left
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Survive.Link Packed

abbrev gate : Word := 0x24e0#64
abbrev prepare : Word := 0x24f0#64
abbrev advance : Word := 0x2524#64

/-- At the gate keep the left slab base in x3 and x10. The two mark
callbacks return via x1. The scan clobbers x10, so reload it after
clearing marks. The candidate cursor stays in x22. -/
def branches : List (BitVec 32) := [0x0080006f#32,0x0540006f#32]
def rowCode : List (BitVec 32) := [
  0x060000ef#32,0x00000893#32,0xa79ff06f#32,0x058000ef#32,0x00018513#32]

/-- Supply x20 = parent count and the two sort arrays, parent slab,
packed destination and candidate base at sp + 0, 8, 16, 24 and 32. -/
def sortCode : List (BitVec 32) := [
  0x000a0c93#32,0x00013503#32,0x00813583#32,0x01013683#32,0x00068a93#32,0x01813a03#32,
  0x02013b83#32,0x00000c13#32,0x00000893#32,0x000020b7#32,0xafc08093#32,0xc70ff06f#32]

def driver (setup clear : BitVec 32) (rest : List (BitVec 32)) :=
  batchLeftGateCode ++ (branches ++ (batchLeftPrepareCode ++ (rowCode ++
    (batchLeftAdvanceCode ++ (0xfa5ff06f#32 :: (sortCode ++ (setup :: clear :: rest)))))))

structure At (im : Image) : Prop where
  gateAt : CodeAt im gate batchLeftGateCode
  before : CodeAt im (gate+8) branches
  prepareAt : CodeAt im prepare batchLeftPrepareCode
  after : CodeAt im (prepare+32) rowCode
  scanExit : CodeAt im (scanPC+112) [0x51c0006f#32]
  advanceAt : CodeAt im advance batchLeftAdvanceCode
  back : CodeAt im (advance+24) [0xfa5ff06f#32]
  sort : CodeAt im 0x2540 sortCode
  sorter : CodeAt im (fallbackSort offerPre) CODE_sort
  usable : CodeAt im (fallbackScan offerPre) batchUsableCode

section
variable (resume batch : List (BitVec 32)) (main fail twin setup clear : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)

def signer := image resume batch main 0x51c0006f fail twin (Guard.block (driver setup clear rest)) extra

theorem length_driver : (driver setup clear rest).length = 38+rest.length := by
  simp only [driver,List.length_append,show batchLeftGateCode.length = 2 from rfl,
    show branches.length = 2 from rfl,show batchLeftPrepareCode.length = 8 from rfl,
    show rowCode.length = 5 from rfl,show batchLeftAdvanceCode.length = 6 from rfl,
    show sortCode.length = 12 from rfl,List.length_cons]
  omega

theorem size (space : resume.length+batch.length = 53) :
    (signer resume batch main fail twin setup clear rest extra).byteSize =
      131912 + 4*rest.length + extra.length := by
  rw [signer,Retry.size _ _ _ _ _ _ _ _ space,Guard.block_length,length_driver]; omega

theorem valid (space : resume.length+batch.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 131912 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (signer resume batch main fail twin setup clear rest extra).Valid ⟨2754⟩ layout69 := by
  apply Retry.valid _ _ _ _ _ _ _ _ space he ha
  rw [Guard.block_length,length_driver]; omega

theorem linked (space : resume.length+batch.length = 53) (hb : 853+rest.length < 2^32) :
    let im := signer resume batch main fail twin setup clear rest extra
    At im ∧ Linked im ∧ Guard.Blocks im ∧ CodeAt im 0x2414 Guard.bootPickHole ∧
    CodeAt im startPC [main] ∧ CodeAt im outPC [fail] ∧ CodeAt im twinPC [twin] ∧
    CodeAt im 0x2570 [setup] ∧ CodeAt im 0x2574 [clear] ∧ CodeAt im 0x2578 rest := by
  have len := length_driver setup clear rest
  have gl := Guard.block_length (driver setup clear rest)
  obtain ⟨retry,entry,scan,stop,win,front⟩ := Retry.linked resume batch main 0x51c0006f fail twin
    (Guard.block (driver setup clear rest)) extra space (by omega)
  obtain ⟨guard,pick,code⟩ := Guard.block_at front (by omega)
  have bl := body_length fail twin (Guard.block (driver setup clear rest))
  obtain ⟨_,_,_,_,_,_,_,_,sort,usable,_⟩ := packed_code resume batch (exits main 0x51c0006f)
    (body fail twin (Guard.block (driver setup clear rest))) extra space (by omega)
  refine ⟨⟨CodeAt.sub code 0 2 (by omega),CodeAt.sub code 2 2 (by omega),
    CodeAt.sub code 4 8 (by omega),CodeAt.sub code 12 5 (by omega),scan,
    CodeAt.sub code 17 6 (by omega),CodeAt.sub code 23 1 (by omega),
    CodeAt.sub code 24 12 (by omega),sort,usable⟩,retry,guard,pick,entry,stop,win,
    CodeAt.sub code 36 1 (by omega),CodeAt.sub code 37 1 (by omega),?_⟩
  have a := CodeAt.sub code 38 rest.length (by omega)
  rw [show (driver setup clear rest).drop 38 = rest from rfl,List.take_length] at a
  exact a
end

open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

variable {im : Image} {s : MachineState}

shrincs_block markCall := symRun {} (rowCode.take 1) 0x2510#64 1
shrincs_block scanEntry := symRun {} ((rowCode.drop 1).take 2) 0x2514#64 2
shrincs_block clearCall := symRun {} ((rowCode.drop 3).take 1) 0x251c#64 1
shrincs_block sorting := symRun {} sortCode 0x2540#64 12

theorem row_start (hc : At im) (pc : s.pc = gate+8) {eb x : Nat} (l : PSt)
    (align : eb%8 = 0) (bound : eb+24*l.es.length ≤ MEMORY_BYTES) (valid : x < l.es.length)
    (base : s.getReg .x10 = Guard.W eb) (idx : s.getReg .x12 = Guard.W (x+1))
    (ents : EntsAt s eb l.es) :
    ∃ t, Steps im s 10 10 t ∧ t.pc = 0x2570 ∧ t.getReg .x1 = 0x2514 ∧
      t.getReg .x4 = Guard.W (eb+24*x) ∧ t.getReg .x13 = nodeLo0 (l.at' x) ∧
      t.getReg .x14 = nodeLo1 (l.at' x) ∧
      RegsPreserved [.x1,.x4,.x13,.x14,.x15,.x16] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have enter : Steps im s 1 1 (s.setPC prepare) :=
    jump (w := 0x0080006f) (CodeAt.sub hc.before 0 1 (by decide)) 8 rfl pc
  obtain ⟨u,run,pu,addr,lo,hi,regs,mem⟩ := batch_left_prepare_run hc.prepareAt (s.setPC prepare)
    rfl l align bound valid base idx ents
  have next := symRun_sound markCall (CodeAt.sub hc.after 0 1 (by decide)) u pu trivial
  have f : RegsPreserved [.x1] u (markCall.res.toState u) := SymState.regsPreserved rfl u _
  exact ⟨_,(enter.trans run).trans next,rfl,rfl,addr,lo,hi,regs.trans f (by decide) (by decide),mem⟩

theorem scan_start (hc : At im) (pc : s.pc = 0x2514) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = scanPC ∧ t.getReg .x17 = 0 ∧
      RegsPreserved [.x17] s t ∧ ∀ p, t.getMem p = s.getMem p :=
  ⟨_,symRun_sound scanEntry (CodeAt.sub hc.after 1 2 (by decide)) s pc trivial,
    rfl,rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩

theorem scan_return (hc : At im) (pc : s.pc = scanPC+112) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = 0x2574 ∧ t.getReg .x1 = 0x2520 ∧
      RegsPreserved [.x1] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have first : Steps im s 1 1 (s.setPC 0x251c) := jump hc.scanExit 0x51c rfl pc
  have last := symRun_sound clearCall (CodeAt.sub hc.after 3 1 (by decide)) (s.setPC 0x251c) rfl trivial
  exact ⟨_,first.trans last,rfl,rfl,SymState.regsPreserved rfl (s.setPC 0x251c) _,fun _ => rfl⟩

theorem row_end (hc : At im) (pc : s.pc = 0x2520) {eb x : Nat} (L : List Nat)
    (align : eb%8 = 0) (bound : eb+24*(x+1) ≤ MEMORY_BYTES)
    (base : s.getReg .x3 = Guard.W eb) (idx : s.getReg .x12 = Guard.W (x+1))
    (chain : Chain 32 s eb (x::L)) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = gate ∧ t.getReg .x10 = Guard.W eb ∧
      t.getReg .x12 = Guard.W (hd1 L) ∧ Chain 32 t eb L ∧
      RegsPreserved [.x10,.x12,.x15,.x16] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  exact batch_left_resume_run (entry := 0x2520) (off := 0x1fffa4)
    (CodeAt.sub hc.after 4 1 (by decide)) hc.advanceAt hc.back rfl rfl s pc L align bound base idx chain

theorem sort_start (hc : At im) (pc : s.pc = gate+12) {F : Nat}
    (ht : Guard.Stack F) (sp : s.getReg .x2 = Guard.W F) :
    ∃ t, Steps im s 13 13 t ∧ t.pc = fallbackSort offerPre ∧
      t.getReg .x1 &&& ~~~1#64 = fallbackScan offerPre ∧
      t.getReg .x25 = s.getReg .x20 ∧ t.getReg .x10 = s.getMem (Guard.W F) ∧
      t.getReg .x11 = s.getMem (Guard.W (F+8)) ∧ t.getReg .x13 = s.getMem (Guard.W (F+16)) ∧
      t.getReg .x21 = s.getMem (Guard.W (F+16)) ∧ t.getReg .x20 = s.getMem (Guard.W (F+24)) ∧
      t.getReg .x23 = s.getMem (Guard.W (F+32)) ∧ t.getReg .x17 = 0 ∧ t.getReg .x24 = 0 ∧
      RegsPreserved [.x1,.x10,.x11,.x13,.x17,.x20,.x21,.x23,.x24,.x25] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  have first : Steps im s 1 1 (s.setPC 0x2540) :=
    jump (w := 0x0540006f) (CodeAt.sub hc.before 1 1 (by decide)) 0x54 rfl pc
  let u := s.setPC 0x2540
  have sp' : u.getReg .x2 = Guard.W F := sp
  obtain ⟨al,lo,hi⟩ := ht
  have last := symRun_sound sorting hc.sort u rfl (by
    simp only [Result.obligs,sorting.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp',Guard.W,ad8,BitVec.add_zero]
    repeat' apply And.intro
    all_goals exact ok (by omega) (by unfold MEMORY_BYTES; omega))
  refine ⟨_,first.trans last,rfl,?_,rfl,?_,?_,?_,?_,?_,?_,rfl,rfl,
    SymState.regsPreserved rfl u _,fun _ => rfl⟩
  · change _ = 0x1afc#64
    simp [Result.toState_getReg,sorting.res,RegFile.get,E.eval]
  all_goals simp only [Result.toState_getReg,sorting.res,RegFile.get,E.eval,BinOp.eval,
    sp',Guard.W,ad8]
  all_goals rfl

/-- Saved uses one-based child fields. The mark loop indexes by the
stored right field, while the scan indexes by the logical right index.
Subtract one dword from x25 only for the duration of a mark callback.
The extra dword immediately before the marks is reserved as padding. -/
def adjust : List (BitVec 32) := [
  0xff8c8c93#32,0xf89ff0ef#32,0x008c8c93#32,0xf1dff06f#32,
  0xff8c8c93#32,0xf81ff0ef#32,0x008c8c93#32,0xf19ff06f#32]

def markCode (rest : List (BitVec 32)) := batchRowMarkCallbacksCode ++ (adjust ++ rest)

structure Marked (im : Image) : Prop extends At im where
  setup : CodeAt im 0x2570 [0x07c0006f#32]
  clear : CodeAt im 0x2574 [0x0880006f#32]
  callbacks : CodeAt im 0x2578 batchRowMarkCallbacksCode
  adapter : CodeAt im 0x25ec adjust

section
variable (resume batch : List (BitVec 32)) (main fail twin : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)

def marked := signer resume batch main fail twin 0x07c0006f 0x0880006f (markCode rest) extra

theorem mark_length : (markCode rest).length = 37+rest.length := by
  rw [markCode,List.length_append,List.length_append,
    show batchRowMarkCallbacksCode.length = 29 from rfl,show adjust.length = 8 from rfl]; omega

theorem marked_size (space : resume.length+batch.length = 53) :
    (marked resume batch main fail twin rest extra).byteSize =
      132060 + 4*rest.length + extra.length := by
  rw [marked,size _ _ _ _ _ _ _ _ _ space,mark_length]; omega

theorem marked_valid (space : resume.length+batch.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 132060 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (marked resume batch main fail twin rest extra).Valid ⟨2754⟩ layout69 := by
  apply valid _ _ _ _ _ _ _ _ _ space he ha
  rw [mark_length]; omega

theorem marked_linked (space : resume.length+batch.length = 53) (hb : 890+rest.length < 2^32) :
    let im := marked resume batch main fail twin rest extra
    Marked im ∧ Linked im ∧ Guard.Blocks im ∧ CodeAt im 0x2414 Guard.bootPickHole ∧
    CodeAt im startPC [main] ∧ CodeAt im outPC [fail] ∧ CodeAt im twinPC [twin] ∧
    CodeAt im 0x260c rest := by
  have len := mark_length rest
  obtain ⟨h,retry,guard,pick,enter,stop,win,on,off,code⟩ :=
    linked resume batch main fail twin 0x07c0006f 0x0880006f (markCode rest) extra space (by omega)
  refine ⟨⟨h,on,off,CodeAt.sub code 0 29 (by omega),CodeAt.sub code 29 8 (by omega)⟩,
    retry,guard,pick,enter,stop,win,?_⟩
  have a := CodeAt.sub code 37 rest.length (by omega)
  rw [show (markCode rest).drop 37 = rest from rfl,List.take_length] at a
  exact a
end

abbrev pair (i : Nat) := (adjust.drop i).take 2
shrincs_block onCall := symRun {} (pair 0) 0x25ec#64 2
shrincs_block onRet := symRun {} (pair 2) 0x25f4#64 2
shrincs_block offCall := symRun {} (pair 4) 0x25fc#64 2
shrincs_block offRet := symRun {} (pair 6) 0x2604#64 2

def retPC (on : Bool) : Word := if on then 0x25f4 else 0x2604

theorem callback_start (hc : Marked im) (on : Bool)
    (pc : s.pc = if on then 0x2570 else 0x2574) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x2578 + (if on then 0 else 8) ∧
      t.getReg .x1 = retPC on ∧ t.getReg .x25 = s.getReg .x25 - 8 ∧
      RegsPreserved [.x1,.x25] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  rw [BitVec.sub_eq_add_neg]
  cases on
  · have j := jump hc.clear 0x88 rfl (s := s) pc
    have z := symRun_sound offCall (CodeAt.sub hc.adapter 4 2 (by decide)) (s.setPC 0x25fc) rfl trivial
    exact ⟨_,j.trans z,rfl,rfl,rfl,SymState.regsPreserved rfl (s.setPC 0x25fc) _,fun _ => rfl⟩
  · have j := jump hc.setup 0x7c rfl (s := s) pc
    have z := symRun_sound onCall (CodeAt.sub hc.adapter 0 2 (by decide)) (s.setPC 0x25ec) rfl trivial
    exact ⟨_,j.trans z,rfl,rfl,rfl,SymState.regsPreserved rfl (s.setPC 0x25ec) _,fun _ => rfl⟩

theorem callback_end (hc : Marked im) (on : Bool) (pc : s.pc = retPC on)
    {table : Word} (base : s.getReg .x25 = table - 8) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if on then 0x2514 else 0x2520) ∧
      t.getReg .x25 = table ∧ RegsPreserved [.x25] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have h : s.getReg .x25 + 8 = table := by rw [base,BitVec.sub_add_cancel]
  cases on
  · exact ⟨_,symRun_sound offRet (CodeAt.sub hc.adapter 6 2 (by decide)) s pc trivial,
      rfl,h,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · exact ⟨_,symRun_sound onRet (CodeAt.sub hc.adapter 2 2 (by decide)) s pc trivial,
      rfl,h,SymState.regsPreserved rfl s _,fun _ => rfl⟩

/-- Preparing a left scan reads just the node, so it works for both
types of packed record and does not need zero-based child indices. -/
theorem row_start_packed (hc : At im) (pc : s.pc = gate+8) {eb x : Nat} {tip : Bool} (l : PSt)
    (align : eb%8 = 0) (bound : eb+24*l.es.length ≤ MEMORY_BYTES) (valid : x < l.es.length)
    (base : s.getReg .x10 = Guard.W eb) (idx : s.getReg .x12 = Guard.W (x+1))
    (ents : Saved s eb tip l.es) :
    ∃ t, Steps im s 10 10 t ∧ t.pc = 0x2570 ∧ t.getReg .x1 = 0x2514 ∧
      t.getReg .x4 = Guard.W (eb+24*x) ∧ t.getReg .x13 = nodeLo0 (l.at' x) ∧
      t.getReg .x14 = nodeLo1 (l.at' x) ∧
      RegsPreserved [.x1,.x4,.x13,.x14,.x15,.x16] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  let a := PSt.tip (l.es.mapIdx (record tip))
  have len : a.es.length = l.es.length := by simp [a,PSt.es]
  have val : a.at' x = l.at' x := by
    change ((l.es.mapIdx (record tip)).getD x default).v = (l.es.getD x default).v
    simp [List.getD_eq_getElem?_getD,valid,record]
  have run := row_start hc pc a align (by rwa [len]) (by rwa [len]) base idx ents.1
  rwa [val] at run

/-! Shift both stored indices, but only the base of the right-hand mark
table. The left head is already selected using the logical index. -/

def storedPairs (F : List PEnt) := F.map (record false 0)

theorem stored_get {F : List PEnt} {j : Nat} (h : j < F.length) :
    (storedPairs F).getD j default = record false 0 (F.getD j default) := by
  simp [storedPairs,List.getD,h]

theorem stored_row (F : List PEnt) (x : Nat) :
    withL (storedPairs F) (x+1) = withL F x := by
  unfold withL
  rw [show (storedPairs F).length = F.length by simp [storedPairs]]
  apply List.filter_congr
  intro j hj
  rw [stored_get (List.mem_range.mp hj)]
  simp [record]

theorem stored_distinct {F : List PEnt} (h : (F.map ixs).Nodup) :
    ((storedPairs F).map ixs).Nodup := by
  have g : Function.Injective (fun p : Nat × Nat => (p.1+1,p.2+1)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    simpa using e
  simpa [storedPairs,List.map_map,Function.comp_def,ixs,record] using h.map g

theorem stored_mark (F : List PEnt) (x y : Nat) :
    mark (storedPairs F) (x+1) (y+1) = mark F x y := by
  simp [mark,storedPairs,Function.comp_def,record]

theorem stored_zero (F : List PEnt) (x : Nat) : mark (storedPairs F) (x+1) 0 = 0 := by
  apply mark_zero
  rw [stored_row]
  intro j hj
  rw [stored_get (mem_withL.mp hj).1]
  simp [record]

theorem stored_words {eb : Nat} {F : List PEnt} (a : Saved s eb false F) :
    Lws s eb (storedPairs F) := by
  have e : F.mapIdx (record false) = storedPairs F := by
    apply List.ext_getElem
    · simp [storedPairs]
    · intros
      simp [storedPairs,record]
  rw [← e]
  exact a.1.lws

private theorem links_same {s t : MachineState} {links : Nat}
    (mem : ∀ a, t.getMem a = s.getMem a) :
    ∀ {xs : List Nat} {head : Nat}, BatchMarkLinks s links head xs →
      BatchMarkLinks t links head xs
  | [], _, h => h
  | _ :: _, _, h => ⟨h.1,by rw [mem]; exact links_same mem h.2⟩

theorem callback_run (hc : Marked im) {sp eb links heads pad rights x : Nat} {F : List PEnt}
    (space : BatchMarkSpace eb links pad F.length (rights+1))
    (right : ∀ j < F.length, (F.getD j default).ri < rights)
    (distinct : (F.map ixs).Nodup) (on : Bool)
    (pc : s.pc = if on then 0x2570 else 0x2574)
    (sa : sp%8 = 0) (sb : sp+56 ≤ MEMORY_BYTES)
    (ha : heads%8 = 0) (hb : heads+8*(x+1) ≤ MEMORY_BYTES)
    (args : BatchMarkArgs s sp eb links heads x (hd1 (withL F x)))
    (base : s.getReg .x25 = BitVec.ofNat 64 (pad+8))
    (stored : Saved s eb false F) (chain : BatchMarkLinks s links (hd1 (withL F x)) (withL F x))
    (zero : s.getMem (BitVec.ofNat 64 pad) = 0)
    (old : Wds s (pad+8) rights (if on then fun _ => 0 else mark F x)) :
    let n := 18*(withL F x).length + (if on then 16 else 15)
    ∃ t, Steps im s n n t ∧ t.pc = (if on then 0x2514 else 0x2520) ∧
      RegsPreserved [.x1,.x5,.x6,.x7,.x11,.x16,.x27,.x28,.x29] s t ∧
      t.getMem (BitVec.ofNat 64 pad) = 0 ∧
      Wds t (pad+8) rights (if on then mark F x else fun _ => 0) ∧
      MemEqOutside [(pad,pad+8*(rights+1))] s t := by
  obtain ⟨u,pre,pu,ra,addr,gu,mu⟩ := callback_start hc on pc
  let G := storedPairs F
  have len : G.length = F.length := List.length_map _
  have row : withL G (x+1) = withL F x := stored_row F x
  have ag : BatchMarkArgs u sp eb links heads x (hd1 (withL G (x+1))) := by
    rw [row]
    exact ⟨(gu _ (by decide)).trans args.stack,(gu _ (by decide)).trans args.left,
      (mu _).trans args.entries,(mu _).trans args.next,(mu _).trans args.table,
      (mu _).trans args.headWord⟩
  have idx : ∀ j < G.length, (G.getD j default).ri < rights+1 := by
    rw [len]
    intro j hj
    rw [stored_get hj]
    exact Nat.succ_lt_succ (right j hj)
  have ws : Lws u eb G := by
    intro j hj
    unfold lw
    rw [mu]
    exact stored_words stored j hj
  have sign : u.getReg .x25 = BitVec.ofNat 64 pad := by
    rw [addr,base,← bv_ofNat_add]
    exact BitVec.add_sub_cancel ..
  have bef : Wds u pad (rights+1) (if on then fun _ => 0 else mark G (x+1)) := by
    intro j hj
    rw [mu]
    cases j with
    | zero => cases on <;> simp [G,stored_zero,zero]
    | succ j =>
      rw [show pad+8*(j+1) = pad+8+8*j by omega,old j (by omega)]
      cases on <;> simp [G,stored_mark]
  obtain ⟨v,run,pv,gv,words,mv⟩ := batch_row_mark_callback_indexed (ret := retPC on)
    hc.callbacks (by rw [len]; exact space) idx (stored_distinct distinct) on u pu sa sb ha hb ag
    sign ws (by rw [row]; exact links_same mu chain) bef (by rw [ra]; cases on <;> rfl)
  obtain ⟨t,post,pt,back,gt,mt⟩ := callback_end hc on pv ((gv _ (by decide)).trans addr)
  have all := (pre.trans run).trans post
  rw [row] at all
  have cost : 3 + (18*(withL F x).length + (if on then 11 else 10)) + 2 =
      18*(withL F x).length + (if on then 16 else 15) := by cases on <;> simp <;> omega
  rw [cost] at all
  have pad0 : t.getMem (BitVec.ofNat 64 pad) = 0 := by
    rw [mt]
    have w := words 0 (by omega)
    cases on <;> simpa [G,stored_zero] using w
  refine ⟨t,all,pt,?_,pad0,?_,?_⟩
  · intro r hr
    by_cases eq : r = .x25
    · exact eq.symm ▸ back
    simp only [List.mem_cons,List.not_mem_nil] at hr
    exact (gt r (by simp [eq])).trans ((gv r (by simp; tauto)).trans (gu r (by simp; tauto)))
  · intro j hj
    rw [mt,show pad+8+8*j = pad+8*(j+1) by omega,words (j+1) (by omega)]
    cases on <;> simp [G,stored_mark]
  · exact fun p hp => (mt p).trans ((mv p hp).trans (mu p))

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Left

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Twins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.Specs
open Survive.Link Packed
open ShrincsGolfCandidate.S2769.Scheme

/-- All descendants fit a single pair of sort buffers. The root
represents offers and is never sorted. -/
def Room : Tr → Prop
  | .tip n => n ≤ 10260
  | .join _ n l r => n ≤ 10260 ∧ Room l ∧ Room r

theorem Room.cap {t : Tr} (h : Room t) : t.cap ≤ 10260 := by
  cases t with
  | tip => exact h
  | join => exact h.1

theorem shape_room {z : Nat} (hz : z < 4) (k d x : Nat) (hd : 0 < d) :
    Room (shape z (htDeep z) k d x) := by
  have nonce : mNonce z ≤ 10260 := by interval_cases z <;> decide
  have small (i : Nat) : mCap z i ≤ 10260 := by
    unfold mCap
    by_cases h : i-1 < (mCaps z).length
    · rw [List.getD_eq_getElem _ _ h]
      have mem := List.getElem_mem h
      generalize (mCaps z)[i-1] = y at mem ⊢
      interval_cases z <;> simp [mCaps] at mem <;> omega
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : (mCaps z).length ≤ i-1)]
  induction k generalizing d x with
  | zero => rw [shape,if_neg (by omega)]; exact nonce
  | succ k ih =>
    rw [shape]
    split
    · exact nonce
    dsimp only [Room]
    rw [if_neg (by omega : d ≠ 0)]
    exact ⟨by split <;> apply small,ih _ _ (by omega),ih _ _ (by omega)⟩

theorem children {J : Job} (v : J.Valid) : Room J.l ∧ Room J.r := by
  have eq := v.eq
  unfold htShape at eq
  have height : 0 < htHeight J.d.layer := (by decide : ∀ l < 4, 0 < htHeight l) _ J.d.layer.isLt
  generalize htHeight J.d.layer.val = k at height eq
  cases k with
  | zero => omega
  | succ k =>
    rw [shape] at eq
    split at eq
    · contradiction
    obtain ⟨_,_,l,r⟩ := Tr.join.inj eq
    rw [← l,← r]
    exact ⟨shape_room J.d.layer.isLt _ _ _ (by decide),shape_room J.d.layer.isLt _ _ _ (by decide)⟩

theorem geometry {d : WalkPlan} {i m : Nat} (h : d.Valid)
    (il : 2 ≤ i) (ih : i < 2*d.width) (cap : m ≤ d.capacity i) (room : m ≤ 10260) :
    Geo 0xeda000 0xef2000 (d.entry i) m := by
  have bounds := d.bounds
  have b := WalkPlan.entry_room h il ih
  have e := (WalkPlan.bucket_room h (i := 1) le_rfl (by omega)).2
  have mem : MEMORY_BYTES = 2^24 := rfl
  exact ⟨by decide,by decide,(h.1 i il ih).1,by omega,by omega,by omega,
    Or.inl (by omega),Or.inr (by omega),Or.inr (by omega)⟩


/-- The shared merge sort fits the SFIT allowance even for a short
last run. At least eight cycles remain for the caller at each list. -/
theorem sort_cost {m c : Nat} (le : m ≤ c) :
    Nat.clog 2 m * (16*m+21) + 36*m + 3 + 8 ≤ SFit.sortCost c := by
  let k := if c ≤ 1 then 0 else (c-1).log2+1
  have pow : c ≤ 2^k := by
    unfold k
    split
    · simpa
    · have h : c-1 < 2^((c-1).log2+1) :=
        (Nat.log2_lt (by omega : c-1 ≠ 0)).mp (Nat.lt_succ_self _)
      omega
  have bound := Nat.mul_le_mul (Nat.clog_le_of_le_pow (le.trans pow))
    (show 16*m+21 ≤ 16*c+21 by omega)
  have short : 12*c ≤ 2*(k*c) + 3*k + 53 := by
    by_cases large : 6 ≤ k
    · have := Nat.mul_le_mul_right c large
      omega
    interval_cases k <;> norm_num at pow ⊢ <;> omega
  change _ ≤ 18*c*k + 24*(c+k) + 64
  rw [Nat.mul_add k,← Nat.mul_assoc k,Nat.mul_comm k 16,Nat.mul_assoc] at bound
  rw [Nat.mul_assoc 18,Nat.mul_comm c k]
  omega

private theorem nodup (es : List PEnt) :
    (es.map PEnt.v).Nodup ↔ ∀ j < es.length, ¬ Twin es j := by
  rw [List.nodup_iff_forall_not_duplicate]
  constructor
  · exact fun h j _ d => h _ (List.duplicate_iff_two_le_count.mpr d)
  · intro h v d
    obtain ⟨j,hj,e⟩ := List.getElem_of_mem d.mem
    have lj : j < es.length := by simpa using hj
    apply h j lj
    unfold Twin
    rw [List.getD_eq_getElem _ _ lj,← List.getElem_map (h := hj),e]
    exact List.duplicate_iff_two_le_count.mp d

/-- One twin check in the linked sort. On the continuing branch all
records, including the zero twin fields, are available for selection. -/
theorem sort_one {im : Image} {pc : Word} (hc : CodeAt im pc CODE_sort)
    {s : MachineState} {a c eb cap : Nat} {tip : Bool} {es : List PEnt}
    (saved : Saved s eb tip es) (room : es.length ≤ cap)
    (g : Geo a c eb es.length) (hp : s.pc = pc)
    (n : s.getReg .x25 = BitVec.ofNat 64 es.length)
    (tmpA : s.getReg .x10 = BitVec.ofNat 64 a) (tmpC : s.getReg .x11 = BitVec.ofNat 64 c)
    (slab : s.getReg .x13 = BitVec.ofNat 64 eb) (flag : s.getReg .x17 = 0) :
    ∃ t k, k+8 ≤ SFit.sortCost cap ∧ Steps im s k k t ∧
      Ret s t leafClob [(a,a+8*es.length),(c,c+8*es.length),(eb,eb+24*es.length)] ∧
      (t.getReg .x17 = 0 ↔ (es.map PEnt.v).Nodup) ∧ (t.getReg .x17 = 0 → Saved t eb tip es) := by
  classical
  let F := es.mapIdx (record tip)
  have len : F.length = es.length := by simp [F]
  have values : F.map PEnt.v = es.map PEnt.v := by
    apply List.ext_getElem
    · simp [len]
    · intros
      simp [F,record]
  obtain ⟨t,k,bill,run,test,ents,marks,ret⟩ := batch_sort_run hc (es := F)
    (by rwa [len]) hp (by rwa [len]) tmpA tmpC slab flag saved.1 (fun j hj _ => saved.2 j hj)
  rw [len] at bill ret
  have cost := sort_cost room
  have unique : t.getReg .x17 = 0 ↔ (F.map PEnt.v).Nodup := by
    rw [test,nodup]
    split
    · rename_i h
      obtain ⟨j,hj,d⟩ := h
      exact iff_of_false (by decide) (fun f => f j hj d)
    · rename_i h
      exact iff_of_true rfl fun j hj d => h ⟨j,hj,d⟩
  rw [← values]
  exact ⟨t,k,by omega,run,ret,unique,fun z => ⟨ents,fun j hj =>
    (marks j hj).mpr ((nodup F).mp (unique.mp z) j hj)⟩⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Twins
