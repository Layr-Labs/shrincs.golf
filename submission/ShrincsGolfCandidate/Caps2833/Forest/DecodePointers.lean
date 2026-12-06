import ShrincsGolfCandidate.Caps2833.Forest.RowAddresses
import ShrincsGolfCandidate.Caps2833.Forest.PairRequest
import ShrincsGolfCandidate.Caps2833.Forest.DecodedState
import ShrincsGolfCandidate.Caps2833.WirePackSimplexSegments
import ShrincsGolfCandidate.Caps2833.Forest.CopySlot
import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.Caps2833.Forest.VerifyDecodeCall

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def pointersVFWords : List (BitVec 32) := [0x00a58793#32, 0x01658593#32, 0x00ffa817#32, 0x4de80893#32, 0x00ffa817#32, 0x4e280293#32, 0x00ffa817#32, 0x4e680313#32, 0x04800813#32, 0x03048e33#32, 0x00ffa817#32, 0x51e80813#32, 0x01c80e33#32, 0x00ffa817#32, 0x5a280f13#32, 0x00ffb817#32, 0xc7a80813#32, 0x01013023#32, 0x00c00813#32, 0x030484b3#32, 0x00ffa817#32, 0x4ba80813#32, 0x009804b3#32, 0x00ffa817#32, 0x4c680913#32, 0x02600a13#32, 0x0be00a93#32, 0x0100006f#32]
theorem pointersVFCode : CodeAt verifyImage 0x325c#64 pointersVFWords :=
  Verify.Code.codeAt 2199 _ (by decide) (by decide +kernel)
shrincs_block pointersVFSym := symRun {noAlias:=true} pointersVFWords 0x325c#64 29
def pointersSGWords : List (BitVec 32) := [0x00a58793#32, 0x01658593#32, 0x00ff9817#32, 0x5f480893#32, 0x00ff9817#32, 0x5f880293#32, 0x00ff9817#32, 0x5fc80313#32, 0x04800813#32, 0x03048e33#32, 0x00ff9817#32, 0x63480813#32, 0x01c80e33#32, 0x00ff9817#32, 0x6b880f13#32, 0x00ffa817#32, 0xd9080813#32, 0x01013023#32, 0x00c00813#32, 0x030484b3#32, 0x00ff9817#32, 0x5d080813#32, 0x009804b3#32, 0x00ff9817#32, 0x5dc80913#32, 0x02600a13#32, 0x0be00a93#32, 0x0100006f#32]
theorem pointersSGCode : CodeAt signImage 0x4140#64 pointersSGWords :=
  Signer.Code.codeAt 3152 _ (by decide) (by decide +kernel)
shrincs_block pointersSGSym := symRun {noAlias:=true} pointersSGWords 0x4140#64 29
abbrev pointersResult (sg:Bool):=if sg then pointersSGSym.res else pointersVFSym.res
abbrev pointersState (sg:Bool) (s:MachineState):=(pointersResult sg).toState s
theorem pointers (sg:Bool) (x:BitVec 256) (d:Decoded) (s:MachineState) (pc:s.pc=atPC sg 0x325c)
    (sp:s.getReg .x2=stackAt sg) (rom:Loaded sg s) (output:s.getReg .x11=tmp sg) (input:s.getReg .x10=0xdfff58#64)
    (route:s.getReg .x9=.ofNat 64 d.route.toNat) (start:s.getReg .x12=0#64) (ones:s.getReg .x14=0xffffffffffffffff#64)
    (high:(s.getReg .x13).toNat=word64 x 1 >>> (47+(3+d.route.toNat)))
    (digest:∀i:Fin 4,(s.getMem (rawAt i.val)).toNat=word64 x i.val) :
    let t:=pointersState sg s
    Steps (image sg) s 28 34 t ∧ t.pc=atPC sg 0x32d8 ∧ t.getReg .x12=0#64 ∧ Invariant sg x d t ∧
    ∀a,a≠stackAt sg → t.getMem a=s.getMem a :=by
  have mem:∀a,a≠stackAt sg → (pointersState sg s).getMem a=s.getMem a:=by
    intro a ne
    cases sg <;>simp [pointersState,pointersResult,Result.toState_getMem,pointersVFSym.res,pointersSGSym.res,memEval,Addr.eval,E.eval,BinOp.eval,sp,ne]
  refine ⟨?_,?_,?_,?_,mem⟩
  · cases sg
    · exact symRun_sound pointersVFSym pointersVFCode s pc (stackValid_sound s _ sp _ (by decide +kernel))
    · exact symRun_sound pointersSGSym pointersSGCode s pc (stackValid_sound s _ sp _ (by decide +kernel))
  · cases sg <;>rfl
  · cases sg <;>exact start
  · constructor
    · intro k hk
      change (pointersState sg s).getByte (locationAt sg k)=_
      have big:=rom_above sg k hk
      have ne:alignToDword (locationAt sg k)≠stackAt sg:=by
        intro eq
        have h:=congrArg BitVec.toNat eq
        rw[alignToDword_toNat] at h
        have small:(stackAt sg).toNat<0xef0000:=by cases sg <;>decide
        omega
      unfold MachineState.getByte
      rw [mem _ ne];exact rom k hk
    · cases sg <;>exact sp
    · cases sg <;>exact input
    · cases sg <;>change s.getReg .x11+10#64=_ <;>rw[output]
    · cases sg <;>change s.getReg .x11+22#64=_ <;>rw[output]
    · intro i
      have ne:∀(b:Bool)(n:Fin 4),rawAt n≠stackAt b:=by decide +kernel
      rw [mem _ (ne sg i)];exact digest i
    · cases sg <;>simp [pointersState,pointersResult,Result.toState_getMem,pointersVFSym.res,pointersSGSym.res,memEval,Addr.eval,E.eval,BinOp.eval,sp,locationAt,offsetOf,baseFor,stackAt]
    · cases sg <;>rfl
    · cases sg <;>rfl
    · cases sg <;>rfl
    · cases sg <;>exact ones
    · cases sg <;>exact high
    · cases sg <;>cases hr:d.route <;>simp [pointersState,pointersResult,Result.toState,SymState.toState_getReg,pointersVFSym.res,pointersSGSym.res,RegFile.get,E.eval,BinOp.eval,route,hr,CdfRom.rowOff,offsetOf,locationAt,baseFor]
    · cases sg <;>rfl
    · cases sg <;>cases hr:d.route <;>simp [pointersState,pointersResult,Result.toState,SymState.toState_getReg,pointersVFSym.res,pointersSGSym.res,RegFile.get,E.eval,BinOp.eval,route,hr,shapeOff,offsetOf,locationAt,baseFor]
    · cases sg <;>rfl
    · cases sg <;>rfl
    · cases sg <;>rfl
#print axioms pointers
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

def rowFree (sg:Bool) (a:Word) := ∀j:Fin 12,outsideRow sg j a
def away (sg:Bool) (a:Word):Prop:=a.toNat<(stackAt sg).toNat ∨ (tmp sg).toNat+88≤a.toNat

theorem word_frame {s t:MachineState} (sg:Bool) (far:∀a,rowFree sg a→t.getByte a=s.getByte a) :
    t.getMem (tmp sg)=s.getMem (tmp sg) ∧ (∀owner,t.getByte (fieldAddress sg owner)=s.getByte (fieldAddress sg owner)) ∧
    ∀i:Fin 13,t.getMem (slot sg i)=s.getMem (slot sg i) :=by
  have small:∀(b:Bool), ((tmp b).toNat%8=0 ∧ (tmp b).toNat+8<2^64 ∧
    (∀n:Fin 8,rowFree b (tmp b+.ofNat 64 n.val))) ∧ (∀k:Bool,rowFree b (fieldAddress b k)) ∧
    ∀i:Fin 13,(slot b i).toNat%8=0 ∧ (slot b i).toNat+8<2^64 ∧ ∀n:Fin 8,rowFree b (slot b i+.ofNat 64 n.val):=by
    unfold rowFree;decide +kernel
  obtain ⟨tp,bt,st⟩:=small sg
  exact ⟨word_by_lanes _ tp.1 tp.2.1 (fun n=>far _ (tp.2.2 n)),fun owner=>far _ (bt owner),fun i=>
    word_by_lanes _ (st i).1 (st i).2.1 (fun n=>far _ ((st i).2.2 n))⟩

theorem away_free (sg:Bool) (a:Word) (out:away sg a) : rowFree sg a :=by
  have bounds:∀(b:Bool)(i:Fin 12),
    (stackAt b).toNat≤(leafAt b i).toNat ∧ (leafAt b i).toNat<(tmp b).toNat+88 ∧
    ∀c:Fin 5,(stackAt b).toNat≤(digitAt b i c).toNat ∧ (digitAt b i c).toNat<(tmp b).toNat+88:=by decide +kernel
  intro j
  obtain ⟨la,lb,dg⟩:=bounds sg j
  constructor
  · intro eq;rw [eq] at out;rcases out with h|h <;>omega
  · intro c eq;rw [eq] at out;obtain ⟨da,db⟩:=dg c;rcases out with h|h <;>omega

theorem aligned_away (sg:Bool) (a:Word) (h:away sg a) : away sg (alignToDword a) :=by
  have al:((tmp sg).toNat+88)%8=0:=by cases sg <;>decide
  unfold away at *
  rw [alignToDword_toNat]
  omega

theorem away_static (sg:Bool) (a:Word) (out:away sg a) :
    a≠tmp sg ∧ a≠tmp sg+8#64 ∧ a≠stackAt sg ∧
    (∀rs∈[((stackAt sg).toNat+8,(entryStack sg).toNat)],a.toNat<rs.1 ∨ rs.2≤a.toNat) :=by
  have c1:∀b:Bool,¬away b (tmp b) ∧ ¬away b (tmp b+8#64) ∧ ¬away b (stackAt b) ∧
    (entryStack b).toNat≤(tmp b).toNat+88:=by unfold away;decide +kernel
  obtain ⟨c1,c2,c3,c4⟩:=c1 sg
  exact ⟨fun eq=>c1 (eq ▸ out),fun eq=>c2 (eq ▸ out),fun eq=>c3 (eq ▸ out),fun z hz=>by
    rw[List.mem_singleton] at hz;subst z;rcases out with h|h <;>dsimp <;>omega⟩

theorem rom_frame {s t:MachineState} {sg:Bool} (rom:Loaded sg s) (out:∀a,away sg a→t.getByte a=s.getByte a) : Loaded sg t :=by
  intro k hk
  change t.getByte (locationAt sg k)=_
  have hi:=rom_above sg k hk
  have sp:(tmp sg).toNat+88≤0xf00000:=by cases sg <;>decide
  rw[out _ (Or.inr (sp.trans hi))];exact rom k hk
#print axioms word_frame
#print axioms away_static
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

theorem setup_accepted (sg:Bool) (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (s:MachineState)
    (pc:s.pc=atPC sg 0x3194) (sp:s.getReg .x2=entryStack sg) (ptr:s.getReg .x10=0xdfff58#64)
    (dest:s.getReg .x11=tmp sg) (rom:Loaded sg s) (raw:∀i:Fin 4,(s.getMem (rawAt i.val)).toNat=word64 x i.val) :
    ∃t,Steps (image sg) s 75 81 t ∧ t.pc=atPC sg 0x32d8 ∧ t.getReg .x12=0#64 ∧ Invariant sg x d t ∧
      FirstFields sg d t ∧ Snapshot sg s t ∧ ∀a,away sg a → t.getByte a=s.getByte a :=by
  obtain ⟨entry,uc,usp,r1,saved,m1⟩:=save_call sg s pc sp
  let u:=saveState sg s
  have rawAway:∀(b:Bool)(i:Fin 4),away b (rawAt i):=by unfold away;decide +kernel
  have mu (a:Word) (h:away sg a):u.getMem a=s.getMem a:=m1 a (away_static sg a h).2.2.2
  have ro:Loaded sg u:=rom_frame rom (fun a h=>by unfold MachineState.getByte;rw[mu _ (aligned_away sg a h)])
  have w (i:Fin 4):(u.getMem (rawAt i)).toNat=word64 x i.val:=by rw[mu _ (rawAway sg i)];exact raw i
  obtain ⟨v,start,vc,r2,rt,idx,ones,high,fields,m2⟩:=scalar_fields sg x d hit u uc
    ((r1 _ (by decide)).trans ptr) ((r1 _ (by decide)).trans dest) ro w
  have mv (a:Word) (h:away sg a):v.getMem a=u.getMem a:=m2 a (away_static sg a h).1 (away_static sg a h).2.1
  have ro':Loaded sg v:=rom_frame ro (fun a h=>by unfold MachineState.getByte;rw[mv _ (aligned_away sg a h)])
  have w' (i:Fin 4):(v.getMem (rawAt i)).toNat=word64 x i.val:=by rw[mv _ (rawAway sg i)];exact w i
  have sp':v.getReg .x2=stackAt sg:=(r2 _ (by decide)).trans usp
  obtain ⟨last,tc,zero,env,m3⟩:=pointers sg x d v vc sp' ro' ((r2 _ (by decide)).trans ((r1 _ (by decide)).trans dest))
    ((r2 _ (by decide)).trans ((r1 _ (by decide)).trans ptr)) rt idx ones high w'
  let t:=pointersState sg v
  have no:∀b:Bool,tmp b≠stackAt b ∧ (∀k:Bool,alignToDword (fieldAddress b k)≠stackAt b) ∧
    ∀i:Fin 13,slot b i≠tmp b ∧ slot b i≠tmp b+8#64 ∧ slot b i≠stackAt b:=by decide +kernel
  have byte (r:Bool):t.getByte (fieldAddress sg r)=v.getByte (fieldAddress sg r):=by
    unfold MachineState.getByte;rw[m3 _ ((no sg).2.1 r)]
  refine ⟨t,(entry.trans start).trans last,tc,zero,env,⟨(m3 _ (no sg).1).trans fields.position,(byte false).trans fields.route,
    (byte true).trans fields.owner⟩,?_,?_⟩
  · intro i
    obtain ⟨i1,i2,i3⟩:=(no sg).2.2 i
    exact (m3 _ i3).trans ((m2 _ i1 i2).trans (saved i))
  · intro a ha
    have okay:=aligned_away sg a ha
    unfold MachineState.getByte
    rw[m3 _ (away_static sg _ okay).2.2.1,mv _ okay,mu _ okay]
#print axioms setup_accepted
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

structure MessageFields (sg:Bool) (d:Decoded) (s:MachineState) : Prop extends FirstFields sg d s where
  rows:∀j:Fin 12,Written sg d s j

theorem decode_msg (sg:Bool) (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (s:MachineState)
    (pc:s.pc=atPC sg 0x3194) (sp:s.getReg .x2=entryStack sg) (ra:s.getReg .x1=returnAt sg)
    (ptr:s.getReg .x10=0xdfff58#64) (dest:s.getReg .x11=tmp sg) (rom:Loaded sg s)
    (raw:∀i:Fin 4,(s.getMem (rawAt i.val)).toNat=word64 x i.val) :
    ∃ (t:MachineState) (st cyc:Nat),Steps (image sg) s st cyc t ∧ st≤cyc ∧ cyc≤6649 ∧
      t.pc=returnAt sg ∧ t.getReg .x2=entryStack sg ∧ t.getReg .x10=0#64 ∧
      (∀i:Fin 13,t.getReg (slotReg i)=s.getReg (slotReg i)) ∧ MessageFields sg d t ∧ Loaded sg t ∧
      ∀a,away sg a → t.getByte a=s.getByte a :=by
  obtain ⟨u,first,uc,num,env,head,saved,outer⟩:=setup_accepted sg x d hit s pc sp ptr dest rom raw
  obtain ⟨v,n,c,walk,cheap,bill,vc,_,_,ready,rows,only⟩:=twelve sg x d hit u uc env num
  obtain ⟨pos,header,preserved⟩:=word_frame sg only
  have stack:Snapshot sg s v:=fun i=>(preserved i).trans (saved i)
  obtain ⟨last,done,rsp,flag,mf,regs⟩:=restore_call sg s v vc ready.stack ra stack
  let t:=restoreState sg v
  have result:MessageFields sg d t:=by
    constructor
    · exact ⟨(mf _).trans (pos.trans head.position),(bytes_same mf _).trans ((header false).trans head.route),
        (bytes_same mf _).trans ((header true).trans head.owner)⟩
    · intro j;exact ⟨(bytes_same mf _).trans (rows j).1,fun k=>(bytes_same mf _).trans ((rows j).2 k)⟩
  exact ⟨t,_,_,(first.trans walk).trans last,by omega,by omega,done,rsp,flag,regs,result,loaded_mem ready.rom mf,
    fun a h=>(bytes_same mf _).trans ((only a (away_free sg a h)).trans (outer a h))⟩
#print axioms decode_msg
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CopyDecoded
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address RowScalar
open ShrincsGolfCandidate.Caps2833.WirePath
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
def pcOf (sg : Bool) (vf : Nat) : Word := .ofNat 64 (vf + if sg then 0xd18 else 0)
def headerWords : List (BitVec 32) := [0x00813683#32, 0x00000513#32, 0x00000593#32, 0x00001637#32, 0x10d63023#32, 0x001b0637#32, 0x01014703#32, 0x0046079b#32, 0x0cd7ba23#32, 0x01114803#32, 0x00e7a223#32, 0x00370713#32, 0x00e62023#32, 0x01062223#32, 0x01210693#32, 0x09e6071b#32, 0x03000793#32]
def header (sg : Bool) : Block := ⟨pcOf sg 0x2930,headerWords⟩
theorem header_code (sg : Bool) : CodeAt (image sg) (header sg).pc (header sg).code := by
  cases sg
  · exact Verify.Code.codeAt 1612 _ (by decide) (by decide +kernel)
  · exact Signer.Code.codeAt 2450 _ (by decide) (by decide +kernel)
def rowWords : List (BitVec 32) := [0x00c508b3#32, 0x0108a623#32, 0x0006c283#32, 0x0258ae23#32, 0x06b8a623#32, 0xffc44883#32, 0xff170f23#32, 0xffd44883#32, 0xff170fa3#32, 0xffe44883#32, 0x01170023#32, 0xfff44883#32, 0x03c81813#32, 0x011700a3#32, 0x00044883#32, 0x03885813#32, 0xfec50313#32, 0x00133313#32, 0x01170123#32, 0x00580833#32, 0x006585b3#32, 0x00458593#32, 0x00450513#32, 0x00168693#32, 0x00540413#32, 0x00570713#32, 0xf8f51ce3#32]
def row (sg : Bool) : Block := ⟨pcOf sg 0x2974,rowWords⟩
theorem row_code (sg : Bool) : CodeAt (image sg) (row sg).pc (row sg).code := by
  cases sg
  · exact Verify.Code.codeAt 1629 _ (by decide) (by decide +kernel)
  · exact Signer.Code.codeAt 2467 _ (by decide) (by decide +kernel)
def retWords : List (BitVec 32) := [0x06813083#32, 0x06013403#32, 0x07010113#32, 0x00008067#32]
def ret (sg : Bool) : Block := ⟨pcOf sg 0x29e0,retWords⟩
theorem ret_code (sg : Bool) : CodeAt (image sg) (ret sg).pc (ret sg).code := by
  cases sg
  · exact Verify.Code.codeAt 1656 _ (by decide) (by decide +kernel)
  · exact Signer.Code.codeAt 2494 _ (by decide) (by decide +kernel)

def code (sg : Bool) := header sg :: List.replicate 12 (row sg)
def seed (sg : Bool) : SymState := {SymState.init with regs:={RegFile.init with
  r2:=.c (entryStack sg), r8:=.c (entryStack sg+0x22)}}

def guardOK (g : E × Word) : Bool := match g.1 with
  | .c pc => pc==g.2
  | _ => false

def path (sg : Bool) : Option Result := do
  let t ← walk {} (pcOf sg 0x29e0) (code sg) (seed sg)
  if t.guards.all guardOK then
    pure ⟨t.st,.c (pcOf sg 0x29e0),.endOfCode,t.steps,t.cycles⟩
  else none

shrincs_block copiedVF := path false
shrincs_block copiedSG := path true
abbrev result (sg : Bool) := if sg then copiedSG.res else copiedVF.res
abbrev state (sg : Bool) (s : MachineState) := (result sg).toState s

theorem seed_eq (sg : Bool) (s : MachineState) (p : s.pc=pcOf sg 0x2930)
    (sp : s.getReg .x2=entryStack sg) (src : s.getReg .x8=entryStack sg+0x22) :
    (seed sg).toState s (pcOf sg 0x2930)=s := by
  apply MachineState.ext' (a:=(seed sg).toState s _) (b:=s) ?_ rfl rfl p.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | exact sp.symm | exact src.symm | rfl

theorem path_sound (sg : Bool) (r : Result) (s : MachineState) (ok : path sg=some r)
    (obs : r.obligs s) : Steps (image sg) ((seed sg).toState s (pcOf sg 0x2930)) r.steps r.cycles (r.toState s) := by
  unfold path at ok
  cases h : walk {} (pcOf sg 0x29e0) (code sg) (seed sg) with
  | none => rw [h] at ok;cases ok
  | some t =>
    rw [h] at ok
    change (if t.guards.all guardOK then some ⟨t.st,.c (pcOf sg 0x29e0),.endOfCode,t.steps,t.cycles⟩ else none)=some r at ok
    split at ok
    next ht =>
      cases ok
      apply (sound {} (image sg) s _ _ _ _ h ?_ ((Oblig.all_iff _ _).mp obs) ?_).1
      · intro b mem
        simp only [code,List.mem_cons,List.mem_replicate] at mem
        rcases mem with rfl|⟨_,rfl⟩
        · exact header_code sg
        · exact row_code sg
      · rintro ⟨e,pc⟩ mem
        have hg:=List.all_eq_true.mp ht _ mem
        cases e <;> simp [guardOK,E.eval] at hg ⊢
        exact hg
    next => contradiction

theorem run (sg : Bool) (s : MachineState) (p : s.pc=pcOf sg 0x2930)
    (sp : s.getReg .x2=entryStack sg) (src : s.getReg .x8=entryStack sg+0x22) :
    Steps (image sg) s 341 341 (state sg s) := by
  have e:path sg = some (result sg):=by cases sg <;> first|exact copiedVF|exact copiedSG
  have h:=path_sound sg _ s e (by cases sg <;> exact True.intro)
  rw [seed_eq sg s p sp src] at h
  cases sg <;>exact h
#print axioms run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CopyDecoded
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CopyDecoded
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address RowScalar
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def readByteE (a : Word) : E := .un (.ld .bu (byteOffset a)) (.ld (.c (alignToDword a)))
def ownE (sg : Bool) : Nat → E
  | 0 => readByteE (fieldAddress sg true)
  | j+1 => mkAdd (.bin .srl (.bin .sll (ownE sg j) (.c 60)) (.c 56))
      (readByteE (leafAt sg ⟨j%12,Nat.mod_lt _ (by decide)⟩))

def write32 (res : Result) (a : Word) (v : E) :=
  testExpr v ((exprAt (alignToDword a) res.st.mem).bind (from32 (byteOffset a/4)))
def write8 (res : Result) (a : Word) (v : E) :=
  testExpr v ((exprAt (alignToDword a) res.st.mem).bind (from8 (byteOffset a)))
def write64 (res : Result) (a : Word) (v : E) := testExpr v (exprAt a res.st.mem)

theorem scalar_slots : ∀sg:Bool,
    write32 (result sg) 0x1b0000 (mkAdd (readByteE (fieldAddress sg false)) (.c 3)) ∧
    write32 (result sg) 0x1b0004 (ownE sg 0) ∧ write32 (result sg) 0x1b0008 (readByteE (fieldAddress sg false)) ∧
    write64 (result sg) 0x1b00d8 (.ld (.c (tmp sg))) ∧ write64 (result sg) 0x1100 (.ld (.c (tmp sg))) :=by decide +kernel

theorem row_slots : ∀(sg:Bool)(j:Fin 12),
    write32 (result sg) (0x1b000c#64+.ofNat 64 (4*j.val)) (ownE sg j.val) ∧
    write32 (result sg) (0x1b003c#64+.ofNat 64 (4*j.val)) (readByteE (leafAt sg j)) ∧
    write32 (result sg) (0x1b006c#64+.ofNat 64 (4*j.val)) (.c (.ofNat 64 (offset j.val))) ∧
    ∀k:Fin 5,write8 (result sg) (0x1b009c#64+.ofNat 64 (5*j.val+k.val)) (readByteE (digitAt sg j k)) :=by decide +kernel

theorem physical_frame (sg:Bool) (s:MachineState) :
    MemEqOutside [(0x1100,0x1108),(0x1b0000,0x1b00e0)] s (state sg s) :=by
  apply SymState.memEqOutside s _
  intro kv h a ha same
  have cert:∀b:Bool,(result b).st.mem.all (fun ⟨k,_⟩ => k.base.isNone &&
    decide (0x1100≤k.off.toNat ∧ k.off.toNat<0x1108 ∨ 0x1b0000≤k.off.toNat ∧ k.off.toNat<0x1b00e0))=true:=by decide +kernel
  obtain ⟨⟨base,off⟩,v⟩:=kv
  have c:=List.all_eq_true.mp (cert sg) _ h
  cases base <;> simp only [Option.isNone, Bool.false_and,Bool.true_and,Bool.false_eq_true,decide_eq_true_eq] at c
  · have eq:a=off:=same
    rw [eq] at ha
    rcases c with q|q
    · have h:=ha (0x1100,0x1108) (by simp);dsimp at h;omega
    · have h:=ha (0x1b0000,0x1b00e0) (by simp);dsimp at h;omega

#print axioms scalar_slots
#print axioms row_slots
#print axioms physical_frame
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CopyDecoded
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CopyDecoded
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address RowScalar
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem byteE_eval (a:Word) (s:MachineState) : (readByteE a).eval s=(s.getByte a).zeroExtend 64 :=rfl

theorem actual_byte (a:Word) (s:MachineState) (n:Nat) (lt:n<256) (val:s.getByte a=.ofNat 8 n) :
    ((readByteE a).eval s).toNat=n :=by
  simp only [byteE_eval,val,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

theorem next_owner (v:Word) : ((v<<<60)>>>56).toNat=16*(v.toNat%16) :=by
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  omega

theorem owner_expr (sg:Bool) (s:MachineState) (d:Decoded) (fields:MessageFields sg d s) (own:d.owner<256)
    (lf:∀j:Fin 12,d.leaves j<16) (n:Nat) : ((ownE sg n).eval s).toNat=ownerAt d n :=by
  induction n with
  | zero=>exact actual_byte _ s _ own fields.owner
  | succ n ih =>
    let j:Fin 12:=⟨n%12,Nat.mod_lt _ (by decide)⟩
    have low:=actual_byte _ s _ (lt_trans (lf j) (by decide : 16<256)) (fields.rows j).1
    change ((mkAdd _ _).eval s).toNat=16*(ownerAt d n%16)+d.leaves j
    rw [mkAdd_eval]
    change (((((ownE sg n).eval s<<<60)>>>56)+((readByteE (leafAt sg j)).eval s))).toNat=_
    rw [BitVec.toNat_add,next_owner,ih,low]
    have :=lf j
    omega

theorem sized32 (v:Word) (n:Nat) (eq:v.toNat=n) : v.truncate 32=.ofNat 32 n :=by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,eq]

theorem fields (sg:Bool) (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (s:MachineState)
    (pre:MessageFields sg d s) :
    DecodedState (state sg s) d ∧ (state sg s).getMem 0x1100=.ofNat 64 (flat d.position) :=by
  obtain ⟨hb,hl,_⟩:=decoded_limits x d hit
  have own:d.owner<256:=by cases e:d.route <;>simp [e] at hb <;>omega
  have leaf:∀j:Fin 12,d.leaves j<16:=by
    intro j;have h:=hl j;unfold rowDepth at h;split at h <;>omega
  have rv:=actual_byte _ s d.route.toNat (by cases d.route <;>decide) pre.route
  obtain ⟨h0,h1,h2,h3,h4⟩:=scalar_slots sg
  have loc (a:Word) (cert:write64 (result sg) a (.ld (.c (tmp sg)))) :
      (state sg s).getMem a=.ofNat 64 (flat d.position):=
    (exprAt_sound s (matches_some cert)).trans pre.position
  refine ⟨⟨(mem32_cert s _ _ _ h0).trans (sized32 _ _ ?_),
    (mem32_cert s _ _ _ h1).trans (sized32 _ _ (owner_expr sg s d pre own leaf 0)),
    (mem32_cert s _ _ _ h2).trans (sized32 _ _ rv),?_,?_,?_,?_,loc _ h3⟩,loc _ h4⟩
  · rw [mkAdd_eval,BitVec.toNat_add,rv]
    have h:d.route.toNat≤1:=by cases d.route <;>decide
    change (d.route.toNat+3)%2^64=3+d.route.toNat
    omega
  · intro j;exact (mem32_cert s _ _ _ (row_slots sg j).1).trans (sized32 _ _ (owner_expr sg s d pre own leaf j))
  · intro j
    exact (mem32_cert s _ _ _ (row_slots sg j).2.1).trans (sized32 _ _ (actual_byte _ s _ (lt_trans (leaf j) (by decide : 16<256)) (pre.rows j).1))
  · intro j
    rw [mem32_cert s _ _ _ (row_slots sg j).2.2.1]
    have eq:∀i:Fin 12,((E.c (.ofNat 64 (offset i.val))).eval s).truncate 32=.ofNat 32 (offset i.val):=by intro i;change ((BitVec.ofNat 64 _).truncate 32)=_;simp
    exact eq j
  · intro j k
    rw [mem8_cert s _ _ _ ((row_slots sg j).2.2.2 k),byteE_eval]
    simpa using (pre.rows j).2 k

#print axioms fields
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CopyDecoded
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CopyDecoded
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address RowScalar
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
def link (sg:Bool):Word:=if sg then 0x3308 else 0x2b04
def callerSp (sg:Bool):Word:=if sg then 0xdffea0 else 0xdffe90
def areas : List (Nat×Nat):=[(0x1100,0x1108),(0x1b0000,0x1b00e0)]
def addrSlot (sg:Bool) (ra:Bool):Word:=entryStack sg+(if ra then 104 else 96)
shrincs_block returnVF := symRun {} retWords 0x29e0 4
shrincs_block returnSG := symRun {} retWords 0x36f8 4
abbrev returned (sg:Bool) (s:MachineState) := (if sg then returnSG.res else returnVF.res).toState s

theorem restore (sg:Bool) (s:MachineState) (p:s.pc=pcOf sg 0x29e0) (sp:s.getReg .x2=entryStack sg)
    (ra:s.getMem (addrSlot sg true)=link sg) :
    let t:=returned sg s
    Steps (image sg) s 4 4 t ∧ t.pc=link sg ∧ t.getReg .x1=link sg ∧ t.getReg .x2=callerSp sg ∧
    t.getReg .x8=s.getMem (addrSlot sg false) ∧ RegsPreserved [.x1,.x2,.x8] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · cases sg
    · exact symRun_sound returnVF (ret_code false) s p (stackValid_sound s _ sp _ (by decide +kernel))
    · exact symRun_sound returnSG (ret_code true) s p (stackValid_sound s _ sp _ (by decide +kernel))
  · cases sg
    · change s.getMem 0xdffe88#64=0x2b04#64 at ra
      simp [returned,Result.toState_pc,returnVF.res,E.eval,BinOp.eval,sp,entryStack,ra,link]
    · change s.getMem 0xdffe98#64=0x3308#64 at ra
      simp [returned,Result.toState_pc,returnSG.res,E.eval,BinOp.eval,sp,entryStack,ra,link]
  · cases sg <;> simpa [returned,Result.toState_getReg,returnVF.res,returnSG.res,RegFile.get,E.eval,BinOp.eval,sp,addrSlot] using ra
  · cases sg <;>simp [returned,Result.toState_getReg,returnVF.res,returnSG.res,RegFile.get,E.eval,BinOp.eval,sp,entryStack,callerSp]
  · cases sg <;>simp [returned,Result.toState_getReg,returnVF.res,returnSG.res,RegFile.get,E.eval,BinOp.eval,sp,addrSlot]
  · cases sg
    · exact SymState.regsPreserved (st:=returnVF.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=returnSG.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl

theorem ram_congr {s t:MachineState} {d:Decoded} (eq:∀a,t.getMem a=s.getMem a) (fs:DecodedState s d) : DecodedState t d :=by
  have wd (a:Word):t.getWord32 a=s.getWord32 a:=by unfold MachineState.getWord32;rw[eq]
  have bt:=Columns.bytes_same eq
  exact ⟨(wd _).trans fs.height,(wd _).trans fs.owner,(wd _).trans fs.route,
    fun j=>(wd _).trans (fs.owners j),fun j=>(wd _).trans (fs.leaves j),fun j=>(wd _).trans (fs.offsets j),
    fun j k=>(bt _).trans (fs.digits j k),(eq _).trans fs.position⟩

theorem copied (sg:Bool) (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (s:MachineState)
    (p:s.pc=pcOf sg 0x2930) (sp:s.getReg .x2=entryStack sg) (src:s.getReg .x8=entryStack sg+0x22)
    (fs:MessageFields sg d s) (ra:s.getMem (addrSlot sg true)=link sg) :
    ∃t,Steps (image sg) s 345 345 t ∧ t.pc=link sg ∧ t.getReg .x1=link sg ∧ t.getReg .x2=callerSp sg ∧
      t.getReg .x8=s.getMem (addrSlot sg false) ∧ (∀i:Fin 13,2 ≤ i.val → t.getReg (slotReg i)=s.getReg (slotReg i)) ∧
      DecodedState t d ∧ t.getMem 0x1100=.ofNat 64 (flat d.position) ∧ MemEqOutside areas s t :=by
  let u:=state sg s
  have step:=run sg s p sp src
  have fr:=physical_frame sg s
  have cs:u.pc=pcOf sg 0x29e0:=by cases sg <;>rfl
  have st:u.getReg .x2=entryStack sg:=by cases sg <;>rfl
  have areasSlot:∀(b ra:Bool)(z:Nat×Nat), z∈areas→(addrSlot b ra).toNat<z.1 ∨ z.2≤(addrSlot b ra).toNat :=by
    intro b a z hz;rcases List.mem_cons.mp hz with rfl|hz
    · cases b <;>cases a <;>decide
    · rcases List.mem_singleton.mp hz with rfl;cases b <;>cases a <;>decide
  obtain ⟨ex,tc,ret,ts,r8,regs,mem⟩:=restore sg u cs st ((fr _ (areasSlot sg true)).trans ra)
  obtain ⟨obj,pos⟩:=fields sg x d hit s fs
  refine ⟨_,step.trans ex,tc,ret,ts,r8.trans (fr _ (areasSlot sg false)),?_,ram_congr mem obj,(mem _).trans pos,fun a o=>(mem a).trans (fr a o)⟩
  have check:∀(b:Bool)(i:Fin 13),2 ≤ i.val→E.beq ((result b).st.regs.get (slotReg i)) (.reg (slotReg i))=true:=by decide +kernel
  have rest:∀i:Fin 13,2 ≤ i.val→slotReg i∉[Reg.x1,.x2,.x8]:=by decide
  intro i hi
  rw [regs _ (rest i hi)]
  change ((result sg).toState s).getReg _=_
  rw [Result.toState_getReg,E.beq_eq (check sg i hi)]
  rfl
#print axioms copied
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CopyDecoded
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CopyDecoded
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address RowScalar
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
abbrev headerResult (sg:Bool) := if sg then SignDecodeCall.headerSym.res else VerifyDecodeCall.headerSym.res
abbrev headerState (sg:Bool) (s:MachineState) := (headerResult sg).toState s
def headerRanges (sg:Bool) : List (Nat×Nat) := [((addrSlot sg false).toNat,(callerSp sg).toNat)]

theorem header_run (sg:Bool) (s:MachineState) (p:s.pc=pcOf sg 0x2914) (sp:s.getReg .x2=callerSp sg) :
    let t:=headerState sg s
    Steps (image sg) s 7 7 t ∧ t.pc=atPC sg 0x3194 ∧ t.getReg .x1=returnAt sg ∧ t.getReg .x2=entryStack sg ∧
    t.getReg .x11=tmp sg ∧ t.getReg .x10=s.getReg .x10 ∧ MemEqOutside (headerRanges sg) s t :=by
  cases sg
  · exact VerifyDecodeCall.header s p sp
  · exact SignDecodeCall.header s p sp

theorem header_data (sg:Bool) (s:MachineState) (sp:s.getReg .x2=callerSp sg) :
    let t:=headerState sg s
    t.getReg .x8=entryStack sg+0x22 ∧ (∀i:Fin 13,2 ≤ i.val → t.getReg (slotReg i)=s.getReg (slotReg i)) ∧
    (∀b:Bool,t.getMem (addrSlot sg b)=s.getReg (if b then .x1 else .x8)) :=by
  refine ⟨?_,?_,?_⟩
  · cases sg <;>simp [headerState,headerResult,Result.toState_getReg,VerifyDecodeCall.headerSym.res,
      SignDecodeCall.headerSym.res,RegFile.get,E.eval,BinOp.eval,sp,callerSp,entryStack]
  · have c:∀(b:Bool)(i:Fin 13),2 ≤ i.val → E.beq ((headerResult b).st.regs.get (slotReg i)) (.reg (slotReg i)):=by decide +kernel
    intro i hi
    rw [Result.toState_getReg,E.beq_eq (c sg i hi)]
    rfl
  · have c:∀(b u:Bool),savedAt (callerSp b) (addrSlot b u) (headerResult b).st.mem=some (if u then Reg.x1 else .x8):=by decide +kernel
    intro b;exact savedAt_sound s _ _ sp _ _ (c sg b)

theorem message_snapshot (sg:Bool) {s t:MachineState} (eq:∀a,away sg a→t.getByte a=s.getByte a) (b:Bool) :
    t.getMem (addrSlot sg b)=s.getMem (addrSlot sg b):=by
  have c:∀(g k:Bool),(addrSlot g k).toNat%8=0 ∧ (addrSlot g k).toNat+8<2^64 ∧
      ∀i:Fin 8,away g (addrSlot g k+.ofNat 64 i.val):=by unfold away;decide +kernel
  obtain ⟨align,bound,lanes⟩:=c sg b
  exact word_by_lanes _ align bound (fun i=>eq _ (lanes i))

def stableByte (sg:Bool) (a:Word) : Prop :=
  (∀z∈areas,(alignToDword a).toNat<z.1 ∨ z.2≤(alignToDword a).toNat) ∧
  away sg a ∧ ∀z∈headerRanges sg,(alignToDword a).toNat<z.1 ∨ z.2≤(alignToDword a).toNat

theorem decode_hash (sg:Bool) (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (s:MachineState)
    (pc:s.pc=pcOf sg 0x2914) (sp:s.getReg .x2=callerSp sg) (ra:s.getReg .x1=link sg)
    (ptr:s.getReg .x10=0xdfff58#64) (rom:Loaded sg s) (raw:∀i:Fin 4,(s.getMem (rawAt i.val)).toNat=word64 x i.val) :
    ∃ (t:MachineState) (k c:Nat),Steps (image sg) s k c t ∧ k≤c ∧ c≤7001 ∧
      t.pc=link sg ∧ t.getReg .x1=link sg ∧ t.getReg .x2=callerSp sg ∧
      (∀i:Fin 13,t.getReg (slotReg i)=s.getReg (slotReg i)) ∧ DecodedState t d ∧
      t.getMem 0x1100=.ofNat 64 (flat d.position) ∧ ∀a,stableByte sg a→t.getByte a=s.getByte a :=by
  obtain ⟨first,vc,vr,vsp,dst,src,fr⟩:=header_run sg s pc sp
  obtain ⟨r8,held,save⟩:=header_data sg s sp
  let v:=headerState sg s
  have loaded:Loaded sg v:=by
    intro k hk
    have hi:=rom_above sg k hk
    change v.getByte (locationAt sg k)=_
    unfold MachineState.getByte
    have upper:(callerSp sg).toNat≤0xe00000:=by cases sg <;>decide
    rw [fr _ (by
      intro rs mem
      rcases List.mem_singleton.mp mem with rfl
      apply Or.inr
      change (callerSp sg).toNat≤(alignToDword (locationAt sg k)).toNat
      rw [alignToDword_toNat]
      omega)]
    exact rom k hk
  have rf:∀(g:Bool)(i:Fin 4)(rs:Nat×Nat),rs∈headerRanges g→(rawAt i.val).toNat<rs.1 ∨ rs.2≤(rawAt i.val).toNat:=by
    intro g i rs h;rcases List.mem_singleton.mp h with rfl
    have c:∀(b:Bool)(j:Fin 4),(callerSp b).toNat≤(rawAt j.val).toNat:=by decide +kernel
    exact Or.inr (c g i)
  have digest:∀i:Fin 4,(v.getMem (rawAt i.val)).toNat=word64 x i.val:=by
    intro i;rw [fr _ (rf sg i)];exact raw i
  obtain ⟨u,n,b,mid,bill,lim,uc,us,_,regs,data,_,outside⟩:=decode_msg sg x d hit v vc vsp vr (src.trans ptr) dst loaded digest
  have h8:u.getReg .x8=entryStack sg+0x22:=(regs 1).trans r8
  have rs:u.getMem (addrSlot sg true)=link sg:=(message_snapshot sg outside true).trans ((save true).trans ra)
  have up:u.pc=pcOf sg 0x2930:=uc.trans (by cases sg <;>rfl)
  obtain ⟨t,last,tc,tret,ts,t8,rest,fs,pos,tf⟩:=copied sg x d hit u up us h8 data rs
  refine ⟨t,_,_,(first.trans mid).trans last,by omega,by omega,tc,tret,ts,?_,fs,pos,?_⟩
  · intro i
    by_cases h:2 ≤ i.val
    · exact (rest i h).trans ((regs i).trans (held i h))
    · have low:i=0 ∨ i=1:=by omega
      rcases low with rfl|rfl
      · exact tret.trans ra.symm
      · exact t8.trans ((message_snapshot sg outside false).trans (save false))
  · intro a h
    obtain ⟨ha,hb,hc⟩:=h
    have e:t.getByte a=u.getByte a:=by unfold MachineState.getByte;rw[tf _ ha]
    have f:v.getByte a=s.getByte a:=by unfold MachineState.getByte;rw[fr _ hc]
    exact e.trans ((outside a hb).trans f)
#print axioms decode_hash
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CopyDecoded
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.CopyDecoded
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address RowScalar
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
abbrev rawResult (sg:Bool) := if sg then SignDecodeCall.callSym.res else VerifyDecodeCall.callSym.res
abbrev rawState (sg:Bool) (s:MachineState) := (rawResult sg).toState s
def rawPC (sg:Bool):Word:=if sg then 0x32d8 else 0x2ad0
def rawSteps (sg:Bool):Nat:=if sg then 12 else 13
def rawInput (sg:Bool) (s:MachineState) (x:BitVec 256):Prop:=if sg then
  s.getReg .x10=x.extractLsb' 0 64 ∧ s.getMem 0xdffee0=x.extractLsb' 64 64 ∧
  s.getMem 0xdffee8=x.extractLsb' 128 64 ∧ s.getMem 0xdffef0=x.extractLsb' 192 64 else
  s.getMem 0xdfff18=x.extractLsb' 0 64 ∧ s.getMem 0xdfff20=x.extractLsb' 64 64 ∧
  s.getMem 0xdfff28=x.extractLsb' 128 64 ∧ s.getMem 0xdfff30=x.extractLsb' 192 64

theorem raw_run (sg:Bool) (s:MachineState) (x:BitVec 256) (pc:s.pc=rawPC sg)
    (sp:s.getReg .x2=callerSp sg) (inp:rawInput sg s x) :
    let t:=rawState sg s
    Steps (image sg) s (rawSteps sg) (rawSteps sg) t ∧ t.pc=pcOf sg 0x2914 ∧ t.getReg .x1=link sg ∧
      t.getReg .x2=callerSp sg ∧ t.getReg .x10=0xdfff58#64 ∧ ∀i:Fin 4,(t.getMem (rawAt i.val)).toNat=word64 x i.val :=by
  cases sg
  · obtain ⟨step,p,r,stk,ptr,a,b,c,d⟩:=VerifyDecodeCall.call s pc sp x inp
    exact ⟨step,p,r,stk,ptr,fun i=>by fin_cases i <;>first|exact congrArg BitVec.toNat a|exact congrArg BitVec.toNat b|exact congrArg BitVec.toNat c|exact congrArg BitVec.toNat d⟩
  · obtain ⟨step,p,r,stk,ptr,a,b,c,d⟩:=SignDecodeCall.call s pc sp x inp
    exact ⟨step,p,r,stk,ptr,fun i=>by fin_cases i <;>first|exact congrArg BitVec.toNat a|exact congrArg BitVec.toNat b|exact congrArg BitVec.toNat c|exact congrArg BitVec.toNat d⟩

theorem raw_frame (sg:Bool) (s:MachineState) (sp:s.getReg .x2=callerSp sg) :
    MemEqOutside [(0xdfff58,0xdfff78)] s (rawState sg s) :=by
  cases sg
  · exact stack_frame s VerifyDecodeCall.callSym.res.st _ _ sp _ _ (by decide +kernel)
  · exact stack_frame s SignDecodeCall.callSym.res.st _ _ sp _ _ (by decide +kernel)

def far (a:Word) : Prop := a.toNat<0x1100 ∨ (0x1108≤a.toNat ∧ a.toNat<0x1b0000) ∨
  (0x1b00e0≤a.toNat ∧ a.toNat<0xdffdb0) ∨ 0xdfff78≤a.toNat

theorem far_stable (sg:Bool) (a:Word) (h:far a) : stableByte sg a ∧
    ∀z∈[(0xdfff58,0xdfff78)],(alignToDword a).toNat<z.1 ∨ z.2≤(alignToDword a).toNat :=by
  cases sg <;>
    simp only [stableByte,areas,headerRanges,away,stackAt,tmp,addrSlot,callerSp,entryStack,alignToDword_toNat,
      List.mem_cons,List.not_mem_nil,false_or,or_false,forall_eq_or_imp,forall_eq,Bool.false_eq_true,if_false,if_true,
      BitVec.reduceAdd,BitVec.reduceToNat,Prod.fst,Prod.snd] <;> unfold far at h <;>omega

theorem digest_body (sg:Bool) (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (s:MachineState)
    (pc:s.pc=rawPC sg) (sp:s.getReg .x2=callerSp sg) (rom:Loaded sg s) (inp:rawInput sg s x) :
    ∃ (t:MachineState) (k c:Nat),Steps (image sg) s k c t ∧ k≤c ∧ c≤7014 ∧ t.pc=link sg ∧
      t.getReg .x1=link sg ∧ t.getReg .x2=callerSp sg ∧
      (∀i:Fin 13,t.getReg (slotReg i)=(rawState sg s).getReg (slotReg i)) ∧ DecodedState t d ∧
      t.getMem 0x1100=.ofNat 64 (flat d.position) ∧ ∀a,far a→t.getByte a=s.getByte a :=by
  obtain ⟨step,uc,ret,stk,ptr,digest⟩:=raw_run sg s x pc sp inp
  have fr:=raw_frame sg s sp
  have bytes (a:Word) (h:far a):(rawState sg s).getByte a=s.getByte a:=by
    unfold MachineState.getByte;rw [fr _ (far_stable sg a h).2]
  have ro:Loaded sg (rawState sg s):=by
    intro k hk;change (rawState sg s).getByte (locationAt sg k)=_
    have hi:=rom_above sg k hk
    rw [bytes _ (Or.inr (Or.inr (Or.inr (by omega))))];exact rom k hk
  obtain ⟨t,n,b,path,bc,lim,tc,ra,ts,regs,fs,pos,frame⟩:=decode_hash sg x d hit _ uc stk ret ptr ro digest
  have small:rawSteps sg≤13:=by cases sg <;>decide
  exact ⟨_,_,_,step.trans path,by omega,by omega,tc,ra,ts,regs,fs,pos,
    fun a h=>(frame a (far_stable sg a h).1).trans (bytes a h)⟩
#print axioms digest_body
end ShrincsGolfCandidate.Caps2833.Forest.Physical.CopyDecoded
end
