-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.DirectMeter
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.EntrySlice
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.LocalUnrank
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.PinsChronology
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TraceUniform
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Security.PolySigner
import ShrincsGolfCandidate.CamusA156.Scheme.Security.UsableFlow
import ShrincsGolfCandidate.CamusA156.Scheme.Security.HardPath
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 2100000
set_option maxRecDepth 36000
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
shrincs_block leave:=pathRun {} verifyImage 0 19 0x1070 SymState.init
shrincs_block flag:=pathRun {} verifyImage 0x106c 3 0x1064 SymState.init
def tailState (s : MachineState):=leave.res.toState s
def flagState (s : MachineState):=flag.res.toState s
def parsedState (s : MachineState) :=
 (flagState s).setPC (if s.getReg .x10=0 then 0x10b4 else 0x1070)
theorem leave_steps (s : MachineState) (pc : s.pc=0x1070) (sp : s.getReg .x2=word 0xfcd250) :
  Steps verifyImage s 18 18 (tailState s) ∧
  fetch verifyImage (tailState s)=some (.base .ECALL):=by
 have ok : leave.res.obligs s:=by
  simp only [Result.obligs,leave.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp]
  decide +kernel
 have p:=pathRun_sound {} verifyImage 0 s _ _ _ _ leave ((Oblig.all_iff _ _).mp ok)
 rw [← pc,SymState.init_toState] at p
 exact ⟨p.1,p.2.2 rfl⟩
theorem leave_regs (s : MachineState) :
  (tailState s).pc=0x100c∧(tailState s).getReg .x5=1 ∧
  (tailState s).getReg .x10=s.getReg .x10 ∧
  (tailState s).getReg .x2=s.getReg .x2 + 0x1430:=by
 exact ⟨rfl,rfl,rfl,rfl⟩
theorem branch_step (s : MachineState) (pc : s.pc=0x106c) :
  Steps verifyImage s 1 1 (s.setPC (if s.getReg .x11=0 then 0x10b4 else 0x1070)):=by
 have a : fetch verifyImage s=some (.base (.BEQ .x11 .x0 72)):=by
  unfold fetch
  rw [pc]
  rfl
 refine Steps.step a ?_ (Steps.refl _)
 rw [classify_sound (m:= .branch .eq .x11 .x0 72) rfl]
 simp only [Micro.exec,CmpOp.eval,pc,show s.getReg .x0=0 from rfl,beq_iff_eq]
 rfl
theorem parsed_steps (s : MachineState) (pc : s.pc=0x1064) :
  Steps verifyImage s 3 3 (parsedState s):=by
 have f : Steps verifyImage s 2 2 (flagState s):=by
  apply Steps.of_eq (Entry.setup flag pc ?_) rfl rfl
  exact True.intro
 have b:=branch_step (flagState s) rfl
 exact f.trans b
theorem parsed_reg (s : MachineState) :
  (parsedState s).pc=(if s.getReg .x10=0 then 0x10b4 else 0x1070) ∧
  (parsedState s).getReg .x2=s.getReg .x2 ∧
  (parsedState s).getReg .x10=10 ∧
  (parsedState s).getMem=s.getMem :=
 ⟨rfl,rfl,rfl,rfl⟩
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling
attribute [local irreducible] verifyImage
open A156.LinkedDecode A156.CodecMachine
variable {s : MachineState} {v : Codec.CodecValue}
theorem quotient_parts (a b : Nat) (xa : a < 2^84) (xb : b < 200) :
  (a / 2^64 + b * 2^20) % 2^64 < 2^28 ∧
  a % 2^64 % 2^64 + 2^64*((a / 2^64 + b * 2^20) % 2^64)=2^84*b+a:=by
 rw [Nat.mod_mod,Nat.mod_eq_of_lt (show a / 2^64 + b * 2^20 < 2^64 by omega)]
 omega
theorem quot_pair (wire : MemWire s (toWireABI v)) :
   (highWord s).toNat < 2^28 ∧
   (lowWord s).toNat + 2^64*(highWord s).toNat=(v.quot .top).value:=by
 have hl : lowWord s=(UInt64.ofNat ((v.quot .top).lo.val%2^64)).toBitVec :=
   by
     exact Eq.trans (show lowWord s = s.getMem (word (0xfce300 + 16 * (⟨0, by decide⟩:Fin 5).val)) from rfl)
       ((wire.quotLo ⟨0,by decide⟩).trans (congrArg UInt64.toBitVec
         (show (toWireABI v).quotLo ⟨0,by decide⟩=UInt64.ofNat ((v.quot .top).lo.val%2^64) from rfl)))
 have hh : highWord s =
     (UInt64.ofNat ((v.quot .top).lo.val/2^64 + (v.quot .top).hi.val * 2^20)).toBitVec :=
   by
     exact Eq.trans (show highWord s = s.getMem (word (0xfce308 + 16 * (⟨0, by decide⟩:Fin 5).val)) from rfl)
       ((wire.quotHi ⟨0,by decide⟩).trans (congrArg UInt64.toBitVec
         (show (toWireABI v).quotHi ⟨0,by decide⟩ =
           UInt64.ofNat ((v.quot .top).lo.val / 2^64 + (v.quot .top).hi.val * 2^20) from rfl)))
 rw [hl,hh]
 simp only [UInt64.toNat_toBitVec,UInt64.toNat_ofNat']
 exact quotient_parts (v.quot .top).lo.val (v.quot .top).hi.val (v.quot .top).lo.isLt (v.quot .top).hi.isLt
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling
def byteWord (k : Nat):=bytesToWordLE ((verifyImage.data.drop (8*k)).take 8)
theorem gate_bytes :
  byteWord 0=0xe47ee74b6150517#64 ∧
  byteWord 2=0x5e41d81c4a857f#64 ∧
  byteWord 6=0x51c8263c43604d#64 ∧
  byteWord 16=0x699a6180d692162d#64:=by
 decide +kernel
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling
attribute [local irreducible] verifyImage
variable {s : MachineState} {v : Codec.CodecValue} {z : BitVec 256}
theorem fifthCheck (pc : s.pc=0x12d8) (sp : s.getReg .x2=word 0xfcd250)
  (x8 : s.getReg .x8=word 0xfcd450) (n : Nat) (eq : pairValue (next5 s)=n) :
  CheckAt s (next5 s) (n < Codec.cap .top):=by
 apply (guard5_steps s pc sp x8).iff
 rw [fifth_iff,eq]
 rfl
theorem validTop_iff :
  (Flow.cutOK z∧Flow.joinAt v .top (Flow.carry z).val < Codec.cap .top) ↔
   Flow.validTop v z:=by
 unfold Flow.validTop
 exact ⟨fun a=>⟨a.1,a.2,Flow.pad_exact _ _⟩,fun a=>⟨a.1,a.2.1⟩⟩
theorem fifth_regs (s : MachineState) :
  (next5 s).getReg .x14=s.getReg .x14 ∧
  (next5 s).getReg .x11=s.getReg .x11 ∧
  (next5 s).getReg .x15=s.getReg .x15 ∧
  (next5 s).getReg .x6=s.getReg .x8 + 3752#64 :=
 ⟨rfl,rfl,rfl,rfl⟩
theorem cut_regs (s : MachineState) :
  (cutState s).pc=0x12d8∧(cutState s).getReg .x2=s.getReg .x2 ∧
  (cutState s).getReg .x8=s.getReg .x8∧(cutState s).getMem=s.getMem :=
 ⟨rfl,rfl,rfl,rfl⟩
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
def direction (take : Bool) (op : CmpOp) (x y : E) : Oblig :=
 .ne ⟨some (.ite op x y (.c (if take then 1 else 0)) (.c (if take then 0 else 1))),0⟩
    ⟨none,0⟩
def choose (take : Bool) (pc : Word) (ctl : Option E) : Option (Word × List Oblig) :=
 match literalNext pc ctl with
 | some p=>some (p,[])
 | none =>
  match ctl with
  | some (.ite op x y (.c p) (.c q))=>some ((if take then p else q),[direction take op x y])
  | _=>none
theorem direction_iff (s : MachineState) (take : Bool) (op : CmpOp) (x y : E) :
  (direction take op x y).holds s ↔ op.eval (x.eval s) (y.eval s)=take:=by
 simp only [direction,Oblig.holds,Addr.eval,E.eval]
 cases take <;> cases op.eval (x.eval s) (y.eval s) <;> decide
theorem choose_ok {s : MachineState} {take : Bool} {pc : Word}
    {ctl : Option E} {k : Word × List Oblig}
    (eq : choose take pc ctl=some k)
    (good : ∀ o ∈ k.2,o.holds s) : nextPc s pc ctl=k.1:=by
  unfold choose at eq
  split at eq
  · next n hn =>
    cases eq
    exact literalNext_sound hn s
  · split at eq
    · next op x y p q _ =>
      cases eq
      have d:=(direction_iff s take op x y).mp (good _ (List.mem_singleton_self _))
      simp only [nextPc,E.eval,d]
    · contradiction
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
def guidedRun (hint : Word→ Bool) (cfg : Config) (image : Image) (stop : Word) :
   Nat→ Word→ SymState→ Option Result
 | 0,pc,state=>some ⟨state,.c pc,.fuel,0,0⟩
 | fuel + 1,pc,state =>
   if pc=stop then some ⟨state,.c pc,.endOfCode,0,0⟩ else
   match fetch image (initialMachine.setPC pc) with
   | none=>none
   | some instruction =>
     if isEcall instruction then some ⟨state,.c pc,.ecall,0,0⟩ else
     match classify instruction with
     | none=>none
     | some micro =>
       match symMicro cfg pc state micro with
       | none=>none
       | some (state',control) =>
         match choose (hint pc) pc control with
         | none=>none
         | some next =>
           match guidedRun hint cfg image stop fuel next.1 state' with
           | none=>none
           | some result => some { result with
               st:={result.st with obl:=next.2 ++ result.st.obl}
               steps:=result.steps + 1
               cycles:=instructionCycles instruction + result.cycles }
theorem guidedRun_sound (hint : Word→ Bool) (cfg : Config) (image : Image) (stop : Word) (s : MachineState) :
   ∀ fuel pc state result,
     guidedRun hint cfg image stop fuel pc state=some result→
     (∀ obligation ∈ result.st.obl,obligation.holds s)→
     Steps image (state.toState s pc) result.steps result.cycles (result.toState s) ∧
     state.obl ⊆ result.st.obl ∧
     (result.stop = .ecall→ fetch image (result.toState s)=some (.base .ECALL)):=by
 intro fuel
 induction fuel with
 | zero =>
     intro pc state result h _
     simp only [guidedRun,Option.some.injEq] at h
     subst result
     exact ⟨Steps.refl _,List.Subset.refl _,by simp⟩
 | succ fuel ih =>
     intro pc state result h hobligations
     simp only [guidedRun] at h
     split at h
     · simp only [Option.some.injEq] at h
       subst result
       exact ⟨Steps.refl _,List.Subset.refl _,by simp⟩
     · split at h
       · cases h
       · rename_i instruction hf
         split at h
         · rename_i hecall
           simp only [Option.some.injEq] at h
           subst result
           refine ⟨Steps.refl _,List.Subset.refl _,fun _ => ?_⟩
           rw [Result.toState,E.eval,fetch_toState,hf,isEcall_eq hecall]
         · split at h
           · cases h
           · rename_i micro hm
             split at h
             · cases h
             · rename_i state' control hs
               split at h
               · cases h
               · rename_i next hn
                 split at h
                 · cases h
                 · rename_i tail ht
                   simp only [Option.some.injEq] at h
                   subst result
                   have pair:=(List.forall_mem_append (p:=fun o=>o.holds s)
                     (l₁:=next.2) (l₂:=tail.st.obl)).mp hobligations
                   obtain ⟨hsteps,hsub,hecall⟩:=ih _ _ _ ht pair.2
                   obtain ⟨hsub',hstep⟩:=symMicro_sound hs s
                     (fun obligation hmem=>pair.2 obligation (hsub hmem))
                   refine ⟨?_, List.Subset.trans (List.Subset.trans hsub' hsub) (List.subset_append_right _ _), hecall⟩
                   apply Steps.step (i:=instruction) (fetch_toState image state s pc |>.trans hf)
                   · rw [classify_sound hm,hstep,choose_ok hn pair.1]
                   · exact hsteps
theorem from_hints {hint : Word→ Bool} {stop pc : Word} {n : Nat} {r : Result}
    (path : guidedRun hint {} verifyImage stop n pc digestInit=some r)
    {s : MachineState} (start : s.pc=pc) (sp : s.getReg .x2=word 0xfcd250)
    (valid : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s):=by
  have proof:=(guidedRun_sound hint {} verifyImage stop s _ _ _ _ path
    ((Oblig.all_iff _ _).mp valid)).1
  rwa [stack_init start sp] at proof
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
def xyX (r f a : Word) :=
 (((r <<< (39:Nat)) >>> (57:Nat)) |||
  shl32 (subtract32 f ((rv64_mulhu f a >>> (1:Nat)) * 39#64)) 7)
def xyY (r f a b : Word) :=
 let u:=rv64_mulhu f a >>> (1:Nat)
 (((r <<< (35:Nat)) >>> (60:Nat)) |||
  shl32 (subtract32 u (rv64_mulhu u b * 135#64)) 4)
structure PickRegs (s : MachineState) (z : BitVec 256) : Prop where
 pc : s.pc=0x13b4
 sp : s.getReg .x2=word 0xfcd250
 f0 : s.getReg .x5=rOf z &&& 511#64
 x : (s.getReg .x7).toNat=v1 (splitOf z)
 f : s.getReg .x10=fOf z
 a1 : s.getReg .x11 = z.extractLsb' 128 64
 y : (s.getReg .x12).toNat=v3 (splitOf z)
 k : s.getReg .x13=60736#64
 a4 : s.getReg .x14=hOf z
 a5 : s.getReg .x15 = z.extractLsb' 192 64
 r : s.getReg .x16=rOf z
 bar : s.getReg .x17=74#64
 q : (s.getReg .x29).toNat=v1 (splitOf z)/64
theorem picks_regs {s : MachineState} {z : BitVec 256}
    (w0 : s.getMem (word 0xfcd3f0)=rOf z) (a4 : s.getReg .x14=hOf z)
    (a1 : s.getReg .x11 = z.extractLsb' 128 64) (a5 : s.getReg .x15 = z.extractLsb' 192 64)
    (p : s.getMem (word 0xfce6c0)=0xd20d20d20d20d21#64)
    (q : s.getMem (word 0xfce730)=0x1e573ac901e573b#64) :
    PickRegs (atPicks s) z:=by
  have f : (atPicks s).getReg .x10=fOf z:=by
    change s.getReg .x14 >>> (4:Nat)=_
    rw [a4]
  have a : ((atPicks s).getReg .x7).toNat=v1 (splitOf z):=by
    change (xyX (s.getMem (word 0xfcd3f0)) (s.getReg .x14 >>> (4:Nat))
      (s.getMem (word 0xfce6c0))).toNat=_
    rw [w0,a4,p]
    exact slotX_ok z
  have b : ((atPicks s).getReg .x12).toNat=v3 (splitOf z):=by
    change (xyY (s.getMem (word 0xfcd3f0)) (s.getReg .x14 >>> (4:Nat))
      (s.getMem (word 0xfce6c0)) (s.getMem (word 0xfce730))).toNat=_
    rw [w0,a4,p,q]
    exact slotY_ok z
  refine ⟨rfl,rfl,congrArg (· &&& 511#64) w0,a,f,a1,b,rfl,a4,a5,w0,rfl,?_⟩
  change (shr32 ((atPicks s).getReg .x7) 6).toNat=_
  have small : ((atPicks s).getReg .x7).toNat < 2^31:=by
    rw [a]
    exact lt_trans (slot_bounds _).1 (by decide)
  rw [lsr_small _ 6 small,a]
  rfl
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
def steerOwner (dx dy : Bool) (pc : Word) : Bool :=
 if pc=0x1404 then dy else dx
shrincs_block xy00:=guidedRun (steerOwner false false) {} verifyImage 0x14d0 76 0x13b4 digestInit
shrincs_block xy01:=guidedRun (steerOwner false true) {} verifyImage 0x14d0 76 0x13b4 digestInit
shrincs_block xy10:=guidedRun (steerOwner true false) {} verifyImage 0x14d0 76 0x13b4 digestInit
shrincs_block xy11:=guidedRun (steerOwner true true) {} verifyImage 0x14d0 76 0x13b4 digestInit
def selected : Bool→ Bool→ Result
 | false,false=>xy00.res
 | false,true=>xy01.res
 | true,false=>xy10.res
 | true,true=>xy11.res
def entered (s : MachineState) (dx dy : Bool):=(selected dx dy).toState s
theorem chosen (dx dy : Bool) :
   guidedRun (steerOwner dx dy) {} verifyImage 0x14d0 76 0x13b4 digestInit =
     some (selected dx dy):=by
 cases dx <;> cases dy
 · exact xy00
 · exact xy01
 · exact xy10
 · exact xy11
def lastGuard (dx dy : Bool) :=
 if dy then direction dx .ltu (.c 74) (.reg .x29)
 else direction dx .geu (.reg .x29) (.c 75)
theorem guards (dx dy : Bool) : (selected dx dy).st.obl =
   [direction dx .ltu (.reg .x17) (.reg .x29),
    direction dy .ltu (.c 1559) (.reg .x12),
    lastGuard dx dy]:=by
 cases dx <;> cases dy <;> rfl
def longX (z : BitVec 256) : Bool:=decide (4800 ≤ v1 (splitOf z))
def longY (z : BitVec 256) : Bool:=decide (1560 ≤ v3 (splitOf z))
def enterSlots (s : MachineState) (z : BitVec 256):=entered s (longX z) (longY z)
theorem guard_ok {s : MachineState} {z : BitVec 256} (r : PickRegs s z) :
    (selected (longX z) (longY z)).obligs s:=by
  have gt : (74#64).ult (s.getReg .x29)=longX z:=by
    apply Bool.eq_iff_iff.mpr
    rw [BitVec.ult_iff_toNat_lt,r.q,longX,decide_eq_true_eq,show (74#64).toNat=74 by rfl]
    omega
  have ge : (!(s.getReg .x29).ult (75#64))=longX z:=by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true',← Bool.not_eq_true,BitVec.ult_iff_toNat_lt,
        r.q,longX,decide_eq_true_eq,show (75#64).toNat=75 by rfl]
    omega
  have gv : (1559#64).ult (s.getReg .x12)=longY z:=by
    apply Bool.eq_iff_iff.mpr
    rw [BitVec.ult_iff_toNat_lt,r.y,longY,decide_eq_true_eq,show (1559#64).toNat=1559 by rfl]
    omega
  apply (Oblig.all_iff _ _).mpr
  rw [guards]
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
      and_true,direction_iff,E.eval,CmpOp.eval,r.bar]
  refine ⟨gt,gv,?_⟩
  unfold lastGuard
  split
  · exact (direction_iff ..).mpr gt
  · exact (direction_iff ..).mpr ge
theorem owner_run {s : MachineState} {z : BitVec 256} (r : PickRegs s z) :
    Steps verifyImage s (selected (longX z) (longY z)).steps
      (selected (longX z) (longY z)).cycles (enterSlots s z) :=
  from_hints (chosen _ _) r.pc r.sp (guard_ok r)
theorem owner_limits (dx dy : Bool) :
  (selected dx dy).steps ≤ 49∧(selected dx dy).cycles ≤ 64:=by
 cases dx <;> cases dy <;> decide +kernel
theorem owner_mem (s : MachineState) (dx dy : Bool) :
  Entry.Outside 0xfcd310 0xfcd320 s (entered s dx dy):=by
 apply Entry.framed (selected dx dy)
 cases dx <;> cases dy <;>
  simp only [selected,xy00.res,xy01.res,xy10.res,xy11.res,List.forall_mem_cons,nil_addr,Addr.eval] <;>
  decide +kernel
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
def ox (x k : Word) (dx : Bool) :=
 if dx then small6 (x+k) + 960#64 else small5 x
def oy (y : Word) (dy : Bool) :=
 if dy then small6 (nY y) + 312#64 else small5 y
def shardX (x k : Word):=bit3 (rem6 (x+k) &&& 65535#64)
def shardY (y : Word) (dy : Bool):=if dy then bit3 (residueY y) else 0
def shardPair (x k y : Word) (dx dy : Bool) :=
 if dx then ((shardY y dy <<< (1:Nat)) ||| shardX x k) else shardY y dy
def extra (x y : Nat) :=
 if x < 4800 then sh 312 y else sh 960 x + 2*sh 312 y
theorem ox_ok (x : Word) (hi : x.toNat < 4992) :
   (ox x 60736#64 (decide (4800 ≤ x.toNat))).toNat=A156.Sampling.pick 960 x.toNat:=by
 unfold ox A156.Sampling.pick
 by_cases h : 4800 ≤ x.toNat
 · rw [if_pos (decide_eq_true h),if_neg (by omega)]
   have ex:=nx_eq _ h hi
   change (small6 (nX x) + 960#64).toNat=_
   rw [BitVec.toNat_add,small6_ok _ (by rw [ex];omega),ex,show (960#64).toNat=960 by rfl]
   omega
 · rw [if_neg (fun p => h (of_decide_eq_true p)),if_pos (by omega)]
   exact small5_ok x (by omega)
theorem oy_ok (y : Word) (hi : y.toNat < 2160) :
   (oy y (decide (1560 ≤ y.toNat))).toNat=A156.Sampling.pick 312 y.toNat:=by
 unfold oy A156.Sampling.pick
 by_cases h : 1560 ≤ y.toNat
 · rw [if_pos (decide_eq_true h),if_neg (by omega)]
   have ey:=ny_eq _ h hi
   rw [BitVec.toNat_add,small6_ok _ (by rw [ey];omega),ey,show (312#64).toNat=312 by rfl]
   omega
 · rw [if_neg (fun p => h (of_decide_eq_true p)),if_pos (by omega)]
   exact small5_ok y (by omega)
theorem shardX_ok (x : Word) (lo : 4800 ≤ x.toNat) (hi : x.toNat < 4992) :
  (shardX x 60736#64).toNat=sh 960 x.toNat:=by
 have ex:=residueX_ok _ lo hi
 change (bit3 (residueX x)).toNat=_
 rw [bit3_ok _ (by rw [ex];omega),ex,sh,if_neg (by omega)]
theorem shardY_ok (y : Word) (hi : y.toNat < 2160) :
   (shardY y (decide (1560 ≤ y.toNat))).toNat=sh 312 y.toNat:=by
 unfold shardY sh
 by_cases h : 1560 ≤ y.toNat
 · have ey:=residueY_ok _ h hi
   rw [if_pos (decide_eq_true h),if_neg (by omega),bit3_ok _ (by rw [ey];omega),ey]
 · rw [if_neg (fun p => h (of_decide_eq_true p)),if_pos (by omega)]
   rfl
theorem shard_bound (d n : Nat) : sh d n < 2:=by unfold sh;split <;> omega
theorem shardPair_ok (x y : Word) (hx : x.toNat < 4992) (hy : y.toNat < 2160) :
   (shardPair x 60736#64 y (decide (4800 ≤ x.toNat)) (decide (1560 ≤ y.toNat))).toNat =
     extra x.toNat y.toNat:=by
 unfold shardPair extra
 by_cases h : 4800 ≤ x.toNat
 · rw [if_pos (decide_eq_true h),if_neg (by omega),BitVec.toNat_or,BitVec.toNat_shiftLeft,
       Nat.shiftLeft_eq,shardX_ok _ h hx,shardY_ok _ hy]
   have small:=shard_bound 312 y.toNat
   rw [Nat.mod_eq_of_lt (by omega),Nat.or_comm]
   exact glue 1 (shard_bound 960 x.toNat)
 · rw [if_neg (fun p => h (of_decide_eq_true p)),if_pos (by omega)]
   exact shardY_ok y hy
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
def pos2 (r : Word):=(r <<< (46:Nat)) >>> (55:Nat)
def own4 (r : Word):=(r <<< (31:Nat)) >>> (60:Nat)
variable {s : MachineState} {z : BitVec 256}
structure RawOwner (s t : MachineState) (dx dy : Bool) : Prop where
 pc : t.pc=0x14d0
 sp : t.getReg .x2=word 0xfcd250
 f0 : t.getReg .x5=s.getReg .x5
 f1 : t.getReg .x6=ox (s.getReg .x7) (s.getReg .x13) dx
 f2 : t.getReg .x28=pos2 (s.getReg .x16)
 f3 : t.getReg .x30=oy (s.getReg .x12) dy
 f : t.getReg .x10=s.getReg .x10
 a1 : t.getReg .x11=s.getReg .x11
 a4 : t.getReg .x14=s.getReg .x14
 a5 : t.getReg .x15=s.getReg .x15
 a6 : t.getReg .x16=s.getReg .x16
 owner : t.getReg .x12=own4 (s.getReg .x16)
 high : t.getReg .x17=shardPair (s.getReg .x7) (s.getReg .x13) (s.getReg .x12) dx dy
 saved01 : t.getMem (word 0xfcd310) =
  StoreKind.w.merge (s.getMem (word 0xfcd310)) 4 (t.getReg .x6)
 saved23 : t.getMem (word 0xfcd318) =
  StoreKind.w.merge (StoreKind.w.merge (s.getMem (word 0xfcd318)) 0 (t.getReg .x28)) 4 (t.getReg .x30)
private theorem raw00 (s : MachineState) : RawOwner s (entered s false false) false false:=by
 refine ⟨rfl,rfl,rfl,?_,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
 · change (xy00.res.st.regs.r6).eval s=_
   rw [xy00.res]
   simp only [E.eval,BinOp.eval]
   simp only [ox,Bool.false_eq_true,↓reduceIte]
   rfl
 · change (xy00.res.st.regs.r30).eval s=_
   rw [xy00.res]
   simp only [E.eval,BinOp.eval]
   simp only [oy,Bool.false_eq_true,↓reduceIte]
   rfl
 · change (xy00.res.st.regs.r17).eval s=_
   rw [xy00.res]
   simp only [E.eval]
   simp only [shardPair,shardY,Bool.false_eq_true,↓reduceIte]
   rfl
private theorem raw01 (s : MachineState) : RawOwner s (entered s false true) false true:=by
 refine ⟨rfl,rfl,rfl,?_,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
 · change (xy01.res.st.regs.r6).eval s=_
   rw [xy01.res]
   simp only [E.eval,BinOp.eval]
   simp only [ox,Bool.false_eq_true,↓reduceIte]
   rfl
 · change (xy01.res.st.regs.r30).eval s=_
   rw [xy01.res]
   simp only [E.eval,BinOp.eval]
   simp only [oy,↓reduceIte]
   rfl
 · change (xy01.res.st.regs.r17).eval s=_
   rw [xy01.res]
   simp only [E.eval,BinOp.eval]
   simp only [shardPair,shardY,Bool.false_eq_true,↓reduceIte]
   rfl
private theorem raw10 (s : MachineState) : RawOwner s (entered s true false) true false:=by
 refine ⟨rfl,rfl,rfl,?_,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
 · change (xy10.res.st.regs.r6).eval s=_
   rw [xy10.res]
   simp only [E.eval,BinOp.eval]
   simp only [ox,↓reduceIte]
   rfl
 · change (xy10.res.st.regs.r30).eval s=_
   rw [xy10.res]
   simp only [E.eval,BinOp.eval]
   simp only [oy,Bool.false_eq_true,↓reduceIte]
   rfl
 · change (xy10.res.st.regs.r17).eval s=_
   rw [xy10.res]
   simp only [E.eval,BinOp.eval]
   simp only [shardPair,shardY,Bool.false_eq_true,↓reduceIte]
   rfl
private theorem raw11 (s : MachineState) : RawOwner s (entered s true true) true true:=by
 refine ⟨rfl,rfl,rfl,?_,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
 · change (xy11.res.st.regs.r6).eval s=_
   rw [xy11.res]
   simp only [E.eval,BinOp.eval]
   simp only [ox,↓reduceIte]
   rfl
 · change (xy11.res.st.regs.r30).eval s=_
   rw [xy11.res]
   simp only [E.eval,BinOp.eval]
   simp only [oy,↓reduceIte]
   rfl
 · change (xy11.res.st.regs.r17).eval s=_
   rw [xy11.res]
   simp only [E.eval,BinOp.eval]
   simp only [shardPair,shardY,↓reduceIte]
   rfl
theorem raw_owner (s : MachineState) (dx dy : Bool) :
   RawOwner s (entered s dx dy) dx dy:=by
 cases dx <;> cases dy
 · exact raw00 s
 · exact raw01 s
 · exact raw10 s
 · exact raw11 s
theorem pos2_ok (z : BitVec 256) : (pos2 (rOf z)).toNat=(readDraw z).pos.f2.val:=by
 rw [pos2,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_shiftLeft,
   Nat.shiftLeft_eq,rOf_eq]
 change _=(splitOf z).r / 512 % 512
 omega
theorem low_owner (z : BitVec 256) :
  (own4 (rOf z)).toNat=(splitOf z).r / 536870912 % 16:=by
 rw [own4,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_shiftLeft,
   Nat.shiftLeft_eq,rOf_eq]
 omega
theorem pos0_ok (z : BitVec 256) : ((rOf z) &&& 511#64).toNat=(readDraw z).pos.f0.val:=by
 rw [BitVec.toNat_and,rOf_eq,show (511#64).toNat = 2^9-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
     Nat.mod_mod_of_dvd _ (by decide)]
 rfl
def ownerValue (hi lo : Word):=(hi <<< (4:Nat)) ||| lo
theorem owner_ok (z : BitVec 256) (hi lo : Word)
  (lh : lo.toNat=(splitOf z).r / 536870912 % 16)
  (hh : hi.toNat=extra (v1 (splitOf z)) (v3 (splitOf z))) :
  (ownerValue hi lo).toNat=(readDraw z).owner.val:=by
 have small : hi.toNat < 4:=by
  rw [hh,extra]
  have sx:=shard_bound 960 (v1 (splitOf z))
  have sy:=shard_bound 312 (v3 (splitOf z))
  split <;> omega
 rw [ownerValue,BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
   Nat.mod_eq_of_lt (by omega),Nat.or_comm,glue 4 (by rw [lh];omega),lh,hh]
 rfl
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
structure OwnerRegs (s : MachineState) (z : BitVec 256) : Prop where
 pc : s.pc=0x14d0
 sp : s.getReg .x2=word 0xfcd250
 f0 : (s.getReg .x5).toNat=(readDraw z).pos.f0.val
 f1 : (s.getReg .x6).toNat=(readDraw z).pos.f1.val
 f2 : (s.getReg .x28).toNat=(readDraw z).pos.f2.val
 f3 : (s.getReg .x30).toNat=(readDraw z).pos.f3.val
 f : s.getReg .x10=fOf z
 a1 : s.getReg .x11 = z.extractLsb' 128 64
 a4 : s.getReg .x14=hOf z
 a5 : s.getReg .x15 = z.extractLsb' 192 64
 a6 : s.getReg .x16=rOf z
 owner : (ownerValue (s.getReg .x17) (s.getReg .x12)).toNat=(readDraw z).owner.val
theorem owner_regs {s : MachineState} {z : BitVec 256} (r : PickRegs s z) :
    OwnerRegs (enterSlots s z) z:=by
  have p : RawOwner s (enterSlots s z) (longX z) (longY z) :=
    raw_owner _ _ _
  have hx : (s.getReg .x7).toNat < 4992:=r.x ▸ (slot_bounds _).1
  have hy : (s.getReg .x12).toNat < 2160:=r.y ▸ (slot_bounds _).2
  have dx : longX z=decide (4800 ≤ (s.getReg .x7).toNat):=by rw [r.x];rfl
  have dy : longY z=decide (1560 ≤ (s.getReg .x12).toNat):=by rw [r.y];rfl
  refine ⟨p.pc,p.sp,?_,?_,?_,?_,p.f.trans r.f,p.a1.trans r.a1,p.a4.trans r.a4,
    p.a5.trans r.a5,p.a6.trans r.r,?_⟩
  · rw [p.f0,r.f0,pos0_ok]
  · rw [p.f1,r.k,dx,ox_ok _ hx,r.x]
    rfl
  · rw [p.f2,r.r,pos2_ok]
  · rw [p.f3,dy,oy_ok _ hy,r.y]
    rfl
  · apply owner_ok
    · rw [p.owner,r.r,low_owner]
    · rw [p.high,r.k,dx,dy,shardPair_ok _ _ hx hy,r.x,r.y]
def recordPair (s : MachineState) (p : Nat) (a b : Word) :=
 StoreKind.w.merge (StoreKind.w.merge (s.getMem (word p)) 0 a) 4 b
def atOwner (s : MachineState) (z : BitVec 256):=enterSlots (atPicks s) z
theorem save_halves {s : MachineState} {z : BitVec 256} :
    let t:=atOwner s z
    t.getMem (word 0xfcd310)=recordPair s 0xfcd310 (t.getReg .x5) (t.getReg .x6) ∧
    t.getMem (word 0xfcd318)=recordPair s 0xfcd318 (t.getReg .x28) (t.getReg .x30):=by
  let t:=atOwner s z
  have p : RawOwner (atPicks s) t (longX z) (longY z):=raw_owner _ _ _
  change t.getMem _=_∧t.getMem _=_
  have held : (atPicks s).getMem (word 0xfcd318)=_ :=
    picks_mem s _ (.inr (by decide))
  refine ⟨?_,?_⟩
  · rw [p.saved01,(picks_saved s).2.2.2]
    change _=recordPair _ _ (t.getReg .x5) _
    rw [p.f0]
    rfl
  · rw [p.saved23,held]
    rfl
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
shrincs_block packed:=pathRun {} verifyImage 0x1568 39 0x14d0 digestInit
shrincs_block routed:=pathRun {} verifyImage 0x15e0 31 0x1568 digestInit
shrincs_block startRing:=pathRun {} verifyImage 0x163c 24 0x15e0 digestInit
def atPacked (s : MachineState):=packed.res.toState s
def atRouted (s : MachineState):=routed.res.toState s
def atRing (s : MachineState):=startRing.res.toState s
variable {s : MachineState}
theorem packed_steps (p : s.pc=0x14d0) (h : s.getReg .x2=word 0xfcd250) :
  Steps verifyImage s 38 41 (atPacked s) :=
 stack_path packed p h (by change Oblig.all s [];trivial)
theorem routed_steps (p : s.pc=0x1568) (h : s.getReg .x2=word 0xfcd250) :
  Steps verifyImage s 30 30 (atRouted s) :=
 stack_path routed p h (by change Oblig.all s [];trivial)
theorem ring_steps (p : s.pc=0x15e0) (h : s.getReg .x2=word 0xfcd250) :
  Steps verifyImage s 23 29 (atRing s) :=
 stack_path startRing p h (by change Oblig.all s [];trivial)
def prepared (s : MachineState):=atRing (atRouted (atPacked s))
theorem prepare_steps (p : s.pc=0x14d0) (h : s.getReg .x2=word 0xfcd250) :
  Steps verifyImage s 91 100 (prepared s) :=
 ((packed_steps p h).trans (routed_steps (s:=atPacked s) rfl rfl)).trans
  (ring_steps (s:=atRouted (atPacked s)) rfl rfl)
theorem packed_mem (s : MachineState) : Entry.Outside 0xfcd320 0xfcd3f0 s (atPacked s):=by
 apply Entry.framed packed.res
 simp only [packed.res,List.forall_mem_cons,nil_addr,Addr.eval]
 decide +kernel
theorem routed_mem (s : MachineState) : Entry.Outside 0xfcd328 0xfcd340 s (atRouted s):=by
 apply Entry.framed routed.res
 simp only [routed.res,List.forall_mem_cons,nil_addr,Addr.eval]
 decide +kernel
theorem ring_mem (s : MachineState) : Entry.Outside 0xfcd390 0xfcd398 s (atRing s):=by
 apply Entry.framed startRing.res
 simp only [startRing.res,List.forall_mem_cons,nil_addr,Addr.eval]
 decide +kernel
theorem prepare_mem (s : MachineState) : Entry.Outside 0xfcd320 0xfcd3f0 s (prepared s):=by
 intro a ha
 exact (ring_mem (atRouted (atPacked s)) a (by omega)).trans
   ((routed_mem (atPacked s) a (by omega)).trans (packed_mem s a ha))
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.Flow A156.Fts
theorem glue4 (a b c d : Nat) (i j k : Nat)
  (ha : a < 2^i) (hb : a + 2^i*b < 2^j) (hc : a + 2^i*b + 2^j*c < 2^k) :
  ((d*2^k ||| (a ||| c*2^j)) ||| b*2^i)=a + 2^i*b + 2^j*c + 2^k*d:=by
 rw [show (d*2^k ||| (a ||| c*2^j)) ||| b*2^i =
   ((a ||| b*2^i) ||| c*2^j) ||| d*2^k by ac_rfl]
 rw [glue i ha,glue j hb,glue k hc]
def packFields (a b c d : Word) :=
 ((d <<< (28:Nat)) ||| (a ||| (c <<< (19:Nat)))) ||| (b <<< (9:Nat))
theorem pack_ok (p : Position) (a b c d : Word)
   (ha : a.toNat=p.f0.val) (hb : b.toNat=p.f1.val)
   (hc : c.toNat=p.f2.val) (hd : d.toNat=p.f3.val) :
   (packFields a b c d).toNat=positionWord p:=by
 have h:=positionWord_lt p
 unfold positionWord at h ⊢
 have h0:=p.f0.isLt
 have h1:=p.f1.isLt
 have h2:=p.f2.isLt
 have h3:=p.f3.isLt
 simp only [packFields,BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,ha,hb,hc,hd]
 rw [Nat.mod_eq_of_lt (by omega : p.f3.val*2^28 < 2^64),
     Nat.mod_eq_of_lt (by omega : p.f2.val*2^19 < 2^64),
     Nat.mod_eq_of_lt (by omega : p.f1.val*2^9 < 2^64),
     glue4 _ _ _ _ 9 19 28 (by omega) (by omega) (by omega)]
 omega
def highBit (x y : Word):=(if BitVec.ult x y then 1#64 else 0#64) ^^^ 1#64
def ptrU (x y : Word) :=
 (((highBit x 960#64 <<< (1:Nat)) ||| highBit y 312#64) * 36#64) + 0xfce828#64
def logU (x y : Word):=(highBit y 312#64 + highBit x 960#64) + 4#64
def offsetU (p : Position) : Nat:=0xfce828 + 36*(2*(f1 p).val+(f3 p).val)
theorem u_fields (p : Position) (x y : Word) (hx : x.toNat=p.f1.val) (hy : y.toNat=p.f3.val) :
  ptrU x y=word (offsetU p)∧logU x y=word (uLog p):=by
 have a : BitVec.ult x 960#64=decide (p.f1.val < 960):=by
  change decide (x.toNat < 960)=_
  rw [hx]
 have b : BitVec.ult y 312#64=decide (p.f3.val < 312):=by
  change decide (y.toNat < 312)=_
  rw [hy]
 simp only [ptrU,logU,highBit,a,b,offsetU,uLog,f1,f3,decide_eq_true_eq]
 by_cases hx' : p.f1.val < 960 <;> by_cases hy' : p.f3.val < 312 <;>
  simp only [hx',hy',↓reduceIte] <;> decide
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.Flow A156.Fts
def routeAssembly (r w1 w2 w3 : Word) :=
 ((((w2 <<< (59:Nat)) >>> (24:Nat)) ||| ((w1 <<< (60:Nat)) >>> (29:Nat))) |||
  (((w3 <<< (60:Nat)) >>> (20:Nat)) ||| (r >>> (33:Nat))))
theorem routeAssembly_num (r w1 w2 w3 : Word) :
   (routeAssembly r w1 w2 w3).toNat =
   r.toNat/2^33 + 2^31*(w1.toNat%16) + 2^35*(w2.toNat%32) + 2^40*(w3.toNat%16):=by
 have lt:=r.isLt
 simp only [routeAssembly,BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
   BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
 rw [show w2.toNat*2^59%2^64/2^24 = (w2.toNat%32)*2^35 by omega,
     show w1.toNat*2^60%2^64/2^29=(w1.toNat%16)*2^31 by omega,
     show w3.toNat*2^60%2^64/2^20=(w3.toNat%16)*2^40 by omega]
 have h:=glue4 (r.toNat/2^33) (w1.toNat%16) (w2.toNat%32) (w3.toNat%16)
   31 35 40 (by omega) (by omega) (by omega)
 exact (Eq.trans (by ac_rfl) h)
theorem route_ok (z : BitVec 256) :
  (routeAssembly (rOf z) (hOf z) (z.extractLsb' 128 64) (z.extractLsb' 192 64)).toNat =
   (readDraw z).route.val:=by
 rw [routeAssembly_num]
 simp only [rOf,hOf,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,
  readDraw,A156.Sampling.fields,Nat.div_div_eq_div_mul]
 omega
theorem and2 (n : Nat) : n &&& 2=n/2%2*2:=by
 rw [show (2:Nat)=(2^2-1) &&& 2 from rfl,← Nat.and_assoc,Nat.and_two_pow_sub_one_eq_mod]
 have h : n%4=0∨n%4=1∨n%4=2∨n%4=3:=by omega
 change (n%4) &&& 2=n/2%2*2
 rcases h with h|h|h|h <;> rw [h] <;> first | omega | (simp; omega)
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
def twoBits (a b : Word):=(a &&& 2#64) ||| (b &&& 1#64)
def growLeaf (a b : Word):=(a <<< (2:Nat)) ||| b
def guardOf (r : Word):=(r <<< (25:Nat)) >>> (63:Nat)
def leafOf (r : Word) :=
 let p:=twoBits (r >>> (32:Nat)) (r >>> (34:Nat))
 let q:=twoBits (r >>> (34:Nat)) (r >>> (36:Nat))
 let t:=((r >>> (36:Nat)) &&& 2#64) ||| guardOf r
 growLeaf (growLeaf p q) t
theorem twoBits_num (a b : Word) :
  (twoBits a b).toNat=2 * (a.toNat/2 % 2) + (b.toNat % 2):=by
 rw [twoBits,BitVec.toNat_or,BitVec.toNat_and,BitVec.toNat_and,
  show (2#64).toNat=2 by decide,show (1#64).toNat=2^1-1 by decide,
  and2,Nat.and_two_pow_sub_one_eq_mod,Nat.or_comm]
 exact (glue 1 (Nat.mod_lt _ (by decide : 0 < 2^1))).trans (Nat.add_comm _ _)
theorem grow_num (a b : Word) (ha : a.toNat < 16) (hb : b.toNat < 4) :
  (growLeaf a b).toNat=4*a.toNat + b.toNat:=by
 rw [growLeaf,BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
  Nat.mod_eq_of_lt (by omega : a.toNat*2^2 < 2^64),Nat.or_comm,glue 2 hb,Nat.add_comm,show (2:Nat)^2=4 by decide]
theorem guard_num (r : Word) : (guardOf r).toNat=r.toNat/2^38%2:=by
 rw [guardOf,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
  BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
 omega
theorem guard_eq (r : Word) : guardOf r=(r >>> (38:Nat)) &&& 1#64:=by
 apply BitVec.eq_of_toNat_eq
 rw [guard_num,BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
  show (1#64).toNat=2^1-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
theorem leaf_num (r : Word) :
  (leafOf r).toNat=32*(r.toNat/2^33%2) + 16*(r.toNat/2^34%2) + 8*(r.toNat/2^35%2) +
   4*(r.toNat/2^36%2) + 2*(r.toNat/2^37%2) + (r.toNat/2^38%2):=by
 unfold leafOf
 rw [guard_eq]
 let p:=twoBits (r >>> (32:Nat)) (r >>> (34:Nat))
 let q:=twoBits (r >>> (34:Nat)) (r >>> (36:Nat))
 let t:=twoBits (r >>> (36:Nat)) (r >>> (38:Nat))
 have bound (a b : Word) : (twoBits a b).toNat < 4:=by rw [twoBits_num]; omega
 have hp : p.toNat < 4:=bound _ _
 have hq : q.toNat < 4:=bound _ _
 have ht : t.toNat < 4:=bound _ _
 have pq:=grow_num p q (by omega) hq
 change (growLeaf (growLeaf p q) t).toNat=_
 rw [grow_num _ _ (by omega) ht,pq]
 simp only [p,q,t,twoBits_num,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
  show (2:Nat)^32*2=2^33 by decide,show (2:Nat)^34*2=2^35 by decide,
  show (2:Nat)^36*2=2^37 by decide]
 omega
theorem leaf_ok (z : BitVec 256) : (leafOf (rOf z)).toNat=leaf (readDraw z):=by
 rw [leaf_num,rOf_eq]
 simp only [leaf,bit]
 generalize hr : (readDraw z).route.val=u
 have e : u=(splitOf z).r/2^33:=hr.symm
 omega
theorem guard_ok_draw (z : BitVec 256) :
  (guardOf (rOf z)).toNat=guard (readDraw z):=by
 rw [guard_num,rOf_eq,(guard_rule _).2]
 change _=(splitOf z).r/2^33/32%2
 omega
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.Fts
def lifted (x y : Word):=(x <<< (7:Nat)) + (y <<< (1:Nat))
def ringQ (r : Word):=rv64_mulhu (r <<< (48:Nat)) 4284547072#64 >>> (27:Nat)
def firstSite (x y : Word):=let r:=lifted x y; r - ringQ r * 2053#64
theorem ringQ_ok (r : Word) (e : r.toNat < 8192) : (ringQ r).toNat=r.toNat/2053:=by
 rw [ringQ,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,mulhu_toNat,
  BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
  Nat.mod_eq_of_lt (by omega : r.toNat*2^48 < 2^64),Nat.div_div_eq_div_mul,
  show (4284547072#64).toNat=4284547072 by decide]
 omega
theorem owner_limit (d : Draw) : d.owner.val < 64:=by
 apply Nat.lt_of_lt_of_le d.owner.isLt
 unfold owners arity
 split <;> split <;> decide
theorem ringRem_ok (r : Word) (e : r.toNat < 8192) :
  (r - ringQ r * 2053#64).toNat=r.toNat%2053:=by
 rw [BitVec.toNat_sub,BitVec.toNat_mul,ringQ_ok r e,show (2053#64).toNat=2053 by rfl]
 omega
theorem firstSite_ok (d : Draw) (x y : Word) (hx : x.toNat=d.owner.val)
  (hy : y.toNat=leaf d) : (firstSite x y).toNat=ringSite d 0:=by
 have e:=owner_limit d
 have f:=(guard_rule d).1
 have p : (lifted x y).toNat=2*(64*d.owner.val + leaf d):=by
  simp only [lifted,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,hx,hy]
  omega
 change (lifted x y - ringQ (lifted x y) * 2053#64).toNat=_
 rw [ringRem_ok _ (by omega),p]
 rfl
theorem firstSiteMasked (d : Draw) (x y : Word) (hx : x.toNat=d.owner.val)
   (hy : y.toNat=leaf d) :
   firstSite x y &&& 65535#64=word (ringSite d 0):=by
 have h:=ringSite_lt d 0
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_and,show (65535#64).toNat=2^16-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
     firstSite_ok d x y hx hy,word,BitVec.toNat_ofNat]
 omega
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.Flow A156.Fts
variable {s t : MachineState} {z : BitVec 256}
theorem asWord {x : Word} {n : Nat} (h : x.toNat=n) : x=word n:=by
  subst n
  apply BitVec.eq_of_toNat_eq
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt x.isLt]
structure Packed (s t : MachineState) (z : BitVec 256) : Prop where
 owner : t.getReg .x17=word (readDraw z).owner.val
 w0 : t.getReg .x16=rOf z
 w1 : t.getReg .x14=hOf z
 w2 : t.getReg .x11 = z.extractLsb' 128 64
 w3 : t.getReg .x15 = z.extractLsb' 192 64
 ownerLow : t.getMem (word 0xfcd320) =
  StoreKind.w.merge (s.getMem (word 0xfcd320)) 0 (word (readDraw z).owner.val)
 logHigh : t.getMem (word 0xfcd328) =
  StoreKind.w.merge (s.getMem (word 0xfcd328)) 4 (word (uLog (readDraw z).pos))
 ptr : t.getMem (word 0xfcd3e8)=word (offsetU (readDraw z).pos)
 pos : t.getMem (word 0xfcd340)=word (positionWord (readDraw z).pos)
 pos9 : t.getMem (word 0xfcd348)=word (positionWord (readDraw z).pos) >>> (9:Nat)
 pos19 : t.getMem (word 0xfcd350)=word (positionWord (readDraw z).pos) >>> (19:Nat)
 f3 : t.getMem (word 0xfcd358)=word (readDraw z).pos.f3.val
 last : t.getMem (word 0xfcd360)=0
 f : (t.getReg .x10).toNat=(splitOf z).v.f₁
 g : (t.getReg .x29).toNat=(splitOf z).v.f₂
 j : (t.getReg .x12).toNat=(splitOf z).v.f₃
theorem pack_rows (a : OwnerRegs s z) : Packed s (atPacked s) z:=by
 have po:=asWord (pack_ok (readDraw z).pos _ _ _ _ a.f0 a.f1 a.f2 a.f3)
 have ow:=asWord a.owner
 obtain ⟨pts,log⟩:=u_fields _ _ _ a.f1 a.f3
 refine ⟨ow,a.a6,a.a4,a.a1,a.a5,?_,?_,?_,po,?_,?_,asWord a.f3,rfl,?_,?_,?_⟩
 · exact congrArg (StoreKind.w.merge (s.getMem (word 0xfcd320)) 0) ow
 · exact congrArg (StoreKind.w.merge (s.getMem (word 0xfcd328)) 4) log
 · exact pts
 · exact congrArg (fun x : Word=>x >>> (9:Nat)) po
 · exact congrArg (fun x : Word=>x >>> (19:Nat)) po
 · change (s.getReg .x10).toNat=_
   rw [a.f,fOf_eq]
 · change (s.getReg .x11 >>> (5:Nat)).toNat=_
   rw [a.a1,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
   exact limb2 z
 · change (s.getReg .x15 >>> (4:Nat)).toNat=_
   rw [a.a5,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
   exact limb3 z
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.Flow A156.Fts
variable {s t u : MachineState} {z : BitVec 256}
structure Routed (s t : MachineState) (z : BitVec 256) : Prop where
 owner : (t.getReg .x17).toNat=(readDraw z).owner.val
 route : t.getReg .x14=word (readDraw z).route.val
 atLeaf : (t.getReg .x15).toNat=leaf (readDraw z)
 guarded : t.getReg .x16=word (guard (readDraw z))
 low : t.getMem (word 0xfcd328) =
  StoreKind.w.merge (s.getMem (word 0xfcd328)) 0 (word (guard (readDraw z)))
 root : t.getMem (word 0xfcd330) =
  StoreKind.w.merge (s.getMem (word 0xfcd330)) 0 (word (leaf (readDraw z)))
 bits : t.getMem (word 0xfcd338)=word (readDraw z).route.val
theorem route_rows (p : Packed s t z) : Routed t (atRouted t) z:=by
 have c : routeAssembly (t.getReg .x16) (t.getReg .x14) (t.getReg .x11) (t.getReg .x15)
     = word (readDraw z).route.val:=by
   rw [p.w0,p.w1,p.w2,p.w3]
   exact asWord (route_ok z)
 have g : guardOf (t.getReg .x16)=word (guard (readDraw z)):=by
   rw [p.w0]
   exact asWord (guard_ok_draw z)
 have l : (leafOf (t.getReg .x16)).toNat=leaf (readDraw z):=by
   rw [p.w0,leaf_ok]
 refine ⟨?_,c,l,g,?_,?_,c⟩
 · change (t.getReg .x17).toNat=_
   rw [p.owner,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans
     (owner_limit (readDraw z)) (by decide))]
 · exact congrArg (StoreKind.w.merge (t.getMem (word 0xfcd328)) 0) g
 · exact congrArg (StoreKind.w.merge (t.getMem (word 0xfcd330)) 0) (asWord l)
structure RingRegs (s : MachineState) (z : BitVec 256) : Prop where
 pc : s.pc=0x163c
 sp : s.getReg .x2=word 0xfcd250
 cap : s.getReg .x5=2052
 sub : s.getReg .x6=63483
 count : s.getReg .x7=0
 f : (s.getReg .x10).toNat=(splitOf z).v.f₁
 j : (s.getReg .x12).toNat=(splitOf z).v.f₃
 workspace : s.getReg .x13=word 0xfce360
 route : s.getReg .x14=word (readDraw z).route.val
 powers : s.getReg .x15=word 0xfce8b8
 guarded : s.getReg .x16=word (guard (readDraw z))
 sites : s.getReg .x17=word 0xfcd398
 countEnd : s.getReg .x28=38
 g : (s.getReg .x29).toNat=(splitOf z).v.f₂
 site : s.getReg .x30=word (ringSite (readDraw z) 0)
 chain : s.getReg .x31=word 0xfcd880
theorem prepare_regs (a : OwnerRegs s z) : RingRegs (prepared s) z:=by
 have p:=pack_rows a
 have r:=route_rows p
 exact ⟨rfl,rfl,rfl,rfl,rfl,p.f,p.j,rfl,r.route,rfl,r.guarded,rfl,rfl,p.g,
  firstSiteMasked _ _ _ r.owner r.atLeaf,rfl⟩
theorem ring_store (r : Routed s t z) :
  (atRing t).getMem (word 0xfcd390) =
   StoreKind.h.merge (t.getMem (word 0xfcd390)) 6 (word (ringSite (readDraw z) 0)) :=
 congrArg (StoreKind.h.merge (t.getMem (word 0xfcd390)) 6)
  (asWord (firstSite_ok _ _ _ r.owner r.atLeaf))
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.Flow A156.Fts
variable {s t u : MachineState} {z : BitVec 256}
structure PackedRows (t : MachineState) (z : BitVec 256) : Prop where
 ownerLow : ∃ w,t.getMem (word 0xfcd320)=StoreKind.w.merge w 0 (word (readDraw z).owner.val)
 flags : ∃ w,t.getMem (word 0xfcd328) =
  StoreKind.w.merge (StoreKind.w.merge w 4 (word (uLog (readDraw z).pos))) 0
   (word (guard (readDraw z)))
 atLeaf : ∃ w,t.getMem (word 0xfcd330)=StoreKind.w.merge w 0 (word (leaf (readDraw z)))
 route : t.getMem (word 0xfcd338)=word (readDraw z).route.val
 pos : t.getMem (word 0xfcd340)=word (positionWord (readDraw z).pos)
 pos9 : t.getMem (word 0xfcd348)=word (positionWord (readDraw z).pos) >>> (9:Nat)
 pos19 : t.getMem (word 0xfcd350)=word (positionWord (readDraw z).pos) >>> (19:Nat)
 f3 : t.getMem (word 0xfcd358)=word (readDraw z).pos.f3.val
 last : t.getMem (word 0xfcd360)=0
 first : ∃ w,t.getMem (word 0xfcd390) =
  StoreKind.h.merge w 6 (word (ringSite (readDraw z) 0))
 ptr : t.getMem (word 0xfcd3e8)=word (offsetU (readDraw z).pos)
theorem packed_rows (a : OwnerRegs s z) : PackedRows (prepared s) z:=by
 let t:=atPacked s
 let u:=atRouted t
 have p : Packed s t z:=pack_rows a
 have r : Routed t u z:=route_rows p
 have ofu:=ring_mem u
 have oft:=routed_mem t
 change PackedRows (atRing u) z
 refine ⟨⟨s.getMem (word 0xfcd320),?_⟩,⟨s.getMem (word 0xfcd328),?_⟩,
   ⟨t.getMem (word 0xfcd330),?_⟩,?_,?_,?_,?_,?_,?_,⟨_,ring_store r⟩,?_⟩
 · rw [ofu _ (by decide),oft _ (by decide),p.ownerLow]
 · rw [ofu _ (by decide),r.low,p.logHigh]
 · rw [ofu _ (by decide),r.root]
 · rw [ofu _ (by decide),r.bits]
 · rw [ofu _ (by decide),oft _ (by decide),p.pos]
 · rw [ofu _ (by decide),oft _ (by decide),p.pos9]
 · rw [ofu _ (by decide),oft _ (by decide),p.pos19]
 · rw [ofu _ (by decide),oft _ (by decide),p.f3]
 · rw [ofu _ (by decide),oft _ (by decide),p.last]
 · rw [ofu _ (by decide),oft _ (by decide),p.ptr]
theorem PackedRows.keep (p : PackedRows s z) (out : Entry.Outside 0xfcd398 0xfcd3e8 s t) :
  PackedRows t z:=by
 rcases p with ⟨a,b,c,d,e,f,g,h,i,j,k⟩
 constructor <;> rw [out _ (by decide)] <;> assumption
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
theorem retain_reg (s : MachineState) (r : Reg) (v : Word) (ok : r ≠ .x0)
   (eq : s.getReg r=v) : s.setReg r v=s:=by
 subst v
 rw [setReg_of_ne _ _ ok]
 apply MachineState.ext' <;> try rfl
 funext i
 change (if i=r then s.getReg r else s.regs i)=s.regs i
 split
 · subst i
   cases r <;> first | contradiction | rfl
 · rfl
def fixedReg (s : SymState) (r : Reg) (n : Nat) :=
 {s with regs:=s.regs.set r (.c (word n))}
def termInit:=fixedReg (fixedReg digestInit .x13 0xfce360) .x31 0xfcd880
structure Fixed (s : MachineState) : Prop where
 sp : s.getReg .x2=word 0xfcd250
 ptr : s.getReg .x13=word 0xfce360
 opening : s.getReg .x31=word 0xfcd880
variable {s : MachineState}
theorem initial (f : Fixed s) {pc : Word} (hp : s.pc=pc) :
    termInit.toState s pc=s:=by
  unfold termInit fixedReg
  rw [← SymState.toState_setReg,← SymState.toState_setReg,stack_init hp f.sp]
  simp only [E.eval]
  rw [retain_reg _ _ _ (by decide) f.ptr,retain_reg _ _ _ (by decide) f.opening]
theorem fixed_steps {stop pc : Word} {n : Nat} {r : Result}
    (path : pathRun {} verifyImage stop n pc termInit=some r)
    (hp : s.pc=pc) (f : Fixed s) (valid : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s):=by
  have proof:=(pathRun_sound {} verifyImage stop s _ _ _ _ path
    ((Oblig.all_iff _ _).mp valid)).1
  rwa [initial f hp] at proof
shrincs_block startA:=pathRun {} verifyImage 0x1c1c 19 0x1bd4 termInit
shrincs_block readyA:=pathRun {} verifyImage 0x1c48 11 0x1c20 termInit
shrincs_block issueA:=pathRun {} verifyImage 0 13 0x1c48 termInit
shrincs_block recvA:=pathRun {} verifyImage 0x1cb8 16 0x1c7c termInit
shrincs_block lastA:=pathRun {} verifyImage 0x1cc0 2 0x1cbc termInit
def staged (s : MachineState):=startA.res.toState s
def active (s : MachineState):=readyA.res.toState s
def issued (s : MachineState):=issueA.res.toState s
def received (s : MachineState):=recvA.res.toState s
def moved (s : MachineState):=lastA.res.toState s
theorem start_steps (pc : s.pc=0x1bd4) (f : Fixed s) :
  Steps verifyImage s 18 18 (staged s) :=
 fixed_steps startA pc f (by change Oblig.all s []; trivial)
theorem ready_steps (pc : s.pc=0x1c20) (f : Fixed s) :
  Steps verifyImage s 10 10 (active s) :=
 fixed_steps readyA pc f (by change Oblig.all s []; trivial)
theorem issue_steps (pc : s.pc=0x1c48) (f : Fixed s) :
   Steps verifyImage s 12 12 (issued s)∧fetch verifyImage (issued s)=some (.base .ECALL):=by
 have proof:=pathRun_sound {} verifyImage 0 s _ _ _ _ issueA
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 rw [initial f pc] at proof
 exact ⟨proof.1,proof.2.2 rfl⟩
theorem recv_steps (pc : s.pc=0x1c7c) (f : Fixed s) :
  Steps verifyImage s 15 21 (received s) :=
 fixed_steps recvA pc f (by change Oblig.all s []; trivial)
theorem last_steps (pc : s.pc=0x1cbc) (f : Fixed s) :
  Steps verifyImage s 1 1 (moved s) :=
 fixed_steps lastA pc f (by change Oblig.all s []; trivial)
theorem stage_mem (s : MachineState) (a : Word)
  (spill : a ≠ word 0xfcd2f0) (outside : a.toNat < 0xfce3f8∨0xfce438 ≤ a.toNat) :
  (staged s).getMem a=s.getMem a:=by
 apply memEval_frame
 intro p hp
 simp only [startA.res,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [Addr.eval] <;> intro eq <;>
  first | exact spill eq | rw [eq] at outside; revert outside; decide
theorem issue_mem (s : MachineState) : Entry.Outside 0xfce3f8 0xfce418 s (issued s):=by
 apply Entry.framed issueA.res
 simp only [issueA.res,List.forall_mem_cons,nil_addr,Addr.eval]
 decide +kernel
end A156.VerifyWalk.Terminal
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
private theorem mask16_getLsbD (k : Nat) (hk : k < 64) :
  (0xffff#64 : BitVec 64).getLsbD k=decide (k < 16):=by
 revert k; decide
theorem extractHalfword_replaceHalfword_eq (w : Word) (pos : Nat) (hpos : pos < 4) (v : BitVec 16) :
  extractHalfword (replaceHalfword w pos v) pos=v:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [extractHalfword,replaceHalfword,BitVec.truncate,BitVec.zeroExtend,
  BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
  BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
 have hlt : pos * 16 + i < 64:=by omega
 have hsub : pos * 16 + i - pos * 16=i:=by omega
 have hi64 : i < 64:=by omega
 have hm:=mask16_getLsbD i hi64
 simp [hlt,hsub,hi,hi64,hm]
private theorem extractHalfword_replaceHalfword_ne (w : Word) (p1 p2 : Nat) (hp1 : p1 < 4) (hp2 : p2 < 4)
   (hne : p1 ≠ p2) (v : BitVec 16) :
   extractHalfword (replaceHalfword w p1 v) p2=extractHalfword w p2:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 simp only [extractHalfword,replaceHalfword,BitVec.truncate,BitVec.zeroExtend,
   BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,
   BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
 have hlt : p2 * 16 + i < 64:=by omega
 by_cases hle : p1 * 16 ≤ p2 * 16 + i
 · have hbig : 16 ≤ p2 * 16 + i - p1 * 16 := by omega
   have hv : v.getLsbD (p2 * 16 + i - p1 * 16)=false:=BitVec.getLsbD_of_ge v _ hbig
   have hm:=mask16_getLsbD (p2 * 16 + i - p1 * 16) (by omega)
   simp [hlt,show ¬ (p2 * 16 + i < p1 * 16) by omega,show ¬ (p2 * 16 + i - p1 * 16 < 16) by omega,hm,hv]
 · simp [hlt,show p2 * 16 + i < p1 * 16 by omega]
theorem getHalfword_setHalfword_eq (s : MachineState) (a : Word) (v : BitVec 16) :
  (s.setHalfword a v).getHalfword a=v:=by
 simp only [MachineState.getHalfword,MachineState.setHalfword,MachineState.getMem_setMem_eq]
 apply extractHalfword_replaceHalfword_eq
 rw [byteOffset_eq]; omega
theorem getHalfword_setHalfword_ne (s : MachineState) {a a' : Word}
    (ha : a.toNat % 2 = 0) (ha' : a'.toNat % 2 = 0) (hne : a ≠ a') (v : BitVec 16) :
    (s.setHalfword a v).getHalfword a' = s.getHalfword a' := by
  simp only [MachineState.getHalfword,MachineState.setHalfword]
  by_cases hwa : alignToDword a' = alignToDword a
  · rw [hwa,MachineState.getMem_setMem_eq]
    apply extractHalfword_replaceHalfword_ne
    · rw [byteOffset_eq]; omega
    · rw [byteOffset_eq]; omega
    · intro hpos
      apply hne
      apply BitVec.eq_of_toNat_eq
      have hal : (alignToDword a').toNat=(alignToDword a).toNat:=congrArg BitVec.toNat hwa
      rw [alignToDword_toNat,alignToDword_toNat] at hal
      rw [byteOffset_eq,byteOffset_eq] at hpos
      omega
  · rw [MachineState.getMem_setMem_ne hwa]
theorem half_mem {s t : MachineState} (mem : t.getMem=s.getMem) (a : Word) :
    t.getHalfword a=s.getHalfword a:=by
  rw [MachineState.getHalfword,MachineState.getHalfword,mem]
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.Fts
def clipped (r : Word):=(r <<< (48:Nat)) >>> (48:Nat)
def weightFor (route index weight : Word) :=
 BitVec.sshiftRight ((route >>> (index.toNat % 64)) <<< (57:Nat)) 63 &&& weight
def compensated (sum cap sub : Word) :=
 sum + ((0#64 - (if BitVec.ult cap sum then 1#64 else 0#64)) &&& sub)
def updated (route index weight site cap sub : Word) :=
 compensated (weightFor route index weight + clipped site) cap sub
theorem clip_num (r : Word) : (clipped r).toNat=r.toNat%65536:=by
 rw [clipped,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,scale16,
  Nat.mul_div_cancel _ (by decide)]
theorem sign_mask (r : Word) :
  BitVec.sshiftRight r 63=if r.toNat < 2^63 then 0#64 else BitVec.allOnes 64:=by
 apply BitVec.eq_of_toNat_eq
 have hr:=r.isLt
 simp only [BitVec.toNat_sshiftRight,BitVec.msb_eq_decide,decide_eq_true_eq,
  Nat.shiftRight_eq_div_pow]
 split <;> split <;>
  simp only [BitVec.toNat_allOnes,BitVec.toNat_ofNat] <;> omega
theorem chosen_num (r w : Word) :
   (BitVec.sshiftRight (r <<< (57:Nat)) 63 &&& w).toNat =
     r.toNat/64%2 * w.toNat:=by
 rw [sign_mask,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
 split
 · rw [BitVec.zero_and,show r.toNat/64%2 = 0 by omega,Nat.zero_mul]
   rfl
 · rw [BitVec.and_comm,BitVec.and_allOnes,show r.toNat/64%2=1 by omega,Nat.one_mul]
theorem word_num {n : Nat} (h : n < 2^64) : (word n).toNat=n:=by
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
theorem weightFor_num (d : Draw) (i : Nat) (hi : i < 38) (w : Word) :
  (weightFor (word d.route.val) (word i) w).toNat=bit d (6+i)*w.toNat:=by
 have hr : d.route.val < 2^44:=d.route.isLt
 rw [weightFor,chosen_num,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
  word_num (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega : i < 64),
  word_num (by omega : d.route.val < 2^64),Nat.div_div_eq_div_mul,
  bit,Nat.pow_add,Nat.mul_comm (2^6)]
theorem compensate_num (x : Word) (hx : x.toNat < 4106) :
   (compensated x 2052#64 63483#64).toNat % 65536=x.toNat%2053:=by
 have h : BitVec.ult 2052#64 x=decide (2052 < x.toNat):=rfl
 simp only [compensated,h,decide_eq_true_eq]
 split
 · rw [show (0#64 - 1#64) &&& 63483#64 = 63483#64 by decide,
     BitVec.toNat_add,show (63483#64).toNat=63483 from rfl]; omega
 · rw [show (0#64 - 0#64) &&& 63483#64=0#64 by decide,BitVec.add_zero]; omega
theorem updated_num (d : Draw) (i : Nat) (hi : i < 38) (w s : Word)
  (hw : w.toNat=1027^i%2053) (hs : s.toNat%65536=ringSite d i) :
  (updated (word d.route.val) (word i) w s 2052#64 63483#64).toNat % 65536=ringSite d (i+1):=by
 have hb : bit d (6+i) < 2:=Nat.mod_lt _ (by decide)
 have ht:=ringSite_lt d i
 have hw' : 1027^i%2053 < 2053 := Nat.mod_lt _ (by decide)
 have hm:=Nat.mul_le_mul_right (1027^i%2053) (show bit d (6+i) ≤ 1 by omega)
 rw [Nat.one_mul] at hm
 rw [updated,compensate_num,BitVec.toNat_add,weightFor_num d i hi,clip_num,hw,hs,
  Nat.mod_eq_of_lt (by omega : bit d (6+i) * (1027^i%2053) + ringSite d i < 2^64),
  ringSite,ringChild_bit_eq_mod _ _ _ hb,Nat.add_comm]
 rw [BitVec.toNat_add,weightFor_num d i hi,clip_num,hw,hs]
 omega
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.Fts
shrincs_block clip16:=pathRun {} verifyImage 0x1644 3 0x163c .init
shrincs_block addSite:=pathRun {} verifyImage 0x1670 11 0x1648 .init
shrincs_block advance:=pathRun {} verifyImage 0x167c 3 0x1674 .init
def beforeWeight (s : MachineState):=clip16.res.toState s
def readWeight (s : MachineState) :=
 (s.setReg .x8 ((s.getHalfword (s.getReg .x15)).zeroExtend 64)).setPC 0x1648
def beforeStore (s : MachineState):=addSite.res.toState (readWeight (beforeWeight s))
def writeSite (s : MachineState) :=
 (s.setHalfword (s.getReg .x17) ((s.getReg .x30).truncate 16)).setPC 0x1674
def beforeEnd (s : MachineState):=advance.res.toState (writeSite (beforeStore s))
def finish (s : MachineState) :=
 s.setPC (if s.getReg .x7=s.getReg .x28 then 0x1680 else 0x163c)
def tick (s : MachineState):=finish (beforeEnd s)
variable {s : MachineState}
theorem weight_step (hp : s.pc=0x1644) (ok : accessValid (s.getReg .x15) 2=true) :
  Steps verifyImage s 1 1 (readWeight s):=by
 have a : fetch verifyImage s=some (.base (.LHU .x8 .x15 0)):=by
  unfold fetch; rw [hp]; rfl
 refine Steps.step a ?_ (Steps.refl _)
 rw [classify_sound (m:= .load .hu .x8 .x15 0#64) rfl]
 simp only [Micro.exec,LoadKind.width,BitVec.add_zero,ok,hp,↓reduceIte]
 rfl
theorem store_step (hp : s.pc=0x1670) (ok : accessValid (s.getReg .x17) 2=true) :
  Steps verifyImage s 1 1 (writeSite s):=by
 have a : fetch verifyImage s=some (.base (.SH .x17 .x30 0)):=by
  unfold fetch; rw [hp]; rfl
 refine Steps.step a ?_ (Steps.refl _)
 rw [classify_sound (m:= .store .h .x17 .x30 0#64) rfl]
 simp only [Micro.exec,StoreKind.width,BitVec.add_zero,ok,hp,↓reduceIte]
 rfl
theorem finish_step (hp : s.pc=0x167c) : Steps verifyImage s 1 1 (finish s):=by
 have a : fetch verifyImage s=some (.base (.BNE .x7 .x28 8128)):=by
   unfold fetch; rw [hp]; rfl
 refine Steps.step a ?_ (Steps.refl _)
 rw [classify_sound (m:= .branch .ne .x7 .x28 0xffffffffffffffc0#64) rfl]
 simp only [Micro.exec,CmpOp.eval,hp,bne_iff_ne,finish]
 split
 · rfl
 · split <;> first | rfl | contradiction
theorem tick_steps (hp : s.pc=0x163c) (src : accessValid (s.getReg .x15) 2=true)
  (dst : accessValid (s.getReg .x17) 2=true) : Steps verifyImage s 17 17 (tick s):=by
 have p : Steps verifyImage s 2 2 (beforeWeight s):=Entry.setup clip16 hp True.intro
 have q:=weight_step (s:=beforeWeight s) rfl src
 have r : Steps verifyImage (readWeight (beforeWeight s)) 10 10 (beforeStore s) :=
  Entry.setup addSite rfl True.intro
 have t:=store_step (s:=beforeStore s) rfl dst
 have u : Steps verifyImage (writeSite (beforeStore s)) 2 2 (beforeEnd s) :=
  Entry.setup advance rfl True.intro
 exact ((((p.trans q).trans r).trans t).trans u).trans (finish_step rfl)
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.Fts
def powAddr (i : Nat):=word (0xfce8b8+2*i)
def siteAddr (i : Nat):=word (0xfcd396+2*i)
def answerStep (s : MachineState) :=
 updated (s.getReg .x14) (s.getReg .x7) ((s.getHalfword (s.getReg .x15)).zeroExtend 64)
  (s.getReg .x30) (s.getReg .x5) (s.getReg .x6)
structure TickState (s t : MachineState) : Prop where
 pc : t.pc=if s.getReg .x7 + 1#64=s.getReg .x28 then 0x1680 else 0x163c
 sp : t.getReg .x2=s.getReg .x2
 cap : t.getReg .x5=s.getReg .x5
 sub : t.getReg .x6=s.getReg .x6
 count : t.getReg .x7=s.getReg .x7 + 1#64
 f : t.getReg .x10=s.getReg .x10
 j : t.getReg .x12=s.getReg .x12
 workspace : t.getReg .x13=s.getReg .x13
 route : t.getReg .x14=s.getReg .x14
 powers : t.getReg .x15=s.getReg .x15 + 2#64
 guarded : t.getReg .x16=s.getReg .x16
 sites : t.getReg .x17=s.getReg .x17 + 2#64
 countEnd : t.getReg .x28=s.getReg .x28
 g : t.getReg .x29=s.getReg .x29
 site : t.getReg .x30=answerStep s
 chain : t.getReg .x31=s.getReg .x31
 mem : t.getMem=(s.setHalfword (s.getReg .x17) ((answerStep s).truncate 16)).getMem
theorem tick_state (s : MachineState) : TickState s (tick s):=by
 constructor <;> rfl
theorem pow_nat (i : Nat) (hi : i < 38) : (powAddr i).toNat=0xfce8b8 + 2*i :=
 word_num (by omega)
theorem site_nat (i : Nat) (hi : i ≤ 38) : (siteAddr i).toNat=0xfcd396 + 2*i :=
 word_num (by omega)
theorem tick_mem {s : MachineState} {i : Nat} (hi : i < 38)
    (a : s.getReg .x17=siteAddr (i+1)) :
    Entry.Outside 0xfcd398 0xfcd3e8 s (tick s):=by
  intro b hb
  rw [(tick_state s).mem,a,MachineState.setHalfword,MachineState.getMem_setMem_ne]
  intro h
  have eq:=congrArg BitVec.toNat h
  rw [alignToDword_toNat,site_nat _ hi] at eq
  omega
theorem tick_run {s : MachineState} {i : Nat} (hi : i < 38)
    (pc : s.pc=0x163c)
    (p : s.getReg .x15=powAddr i) (a : s.getReg .x17=siteAddr (i+1)) :
    Steps verifyImage s 17 17 (tick s):=by
  apply tick_steps pc
  · simp only [p,accessValid,rangeValid,MEMORY_BYTES,pow_nat i hi,Bool.and_eq_true,decide_eq_true_eq]
    omega
  · simp only [a,accessValid,rangeValid,MEMORY_BYTES,site_nat _ hi,Bool.and_eq_true,decide_eq_true_eq]
    omega
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
theorem table_exact : ∀ i : Fin 38,
  (extractHalfword (bytesToWordLE ((verifyImage.data.drop (8*(71+i.val/4))).take 8))
   (i.val%4)).toNat=1027^i.val%2053:=by
 decide +kernel
def Weights (s : MachineState) : Prop :=
 ∀ i,i < 38→ (s.getHalfword (powAddr i)).toNat=1027^i%2053
theorem weights_extract {s : MachineState}
    (data : ∀ k,8*k < 203136→ s.getMem (word (0xfce680 + 8*k)) =
      bytesToWordLE ((verifyImage.data.drop (8*k)).take 8)) : Weights s:=by
  intro i hi
  have adr : alignToDword (powAddr i)=word (0xfce680 + 8*(71+i/4)):=by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,pow_nat _ hi,word_num (by omega)]
    omega
  have off : byteOffset (powAddr i) / 2=i%4:=by
    rw [byteOffset_eq,pow_nat _ hi]; omega
  rw [MachineState.getHalfword,adr,off,data _ (by omega)]
  exact table_exact ⟨i,hi⟩
theorem Weights.keep {s t : MachineState} (w : Weights s) (out : Entry.Outside 0xfcd398 0xfcd3e8 s t) :
    Weights t:=by
  intro i hi
  rw [MachineState.getHalfword,out]
  · exact w i hi
  · rw [alignToDword_toNat,pow_nat _ hi]; omega
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Paths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.Fts
def SiteRows (s : MachineState) (z : BitVec 256) (n : Nat) : Prop :=
 ∀ i,i ≤ n→ (s.getHalfword (siteAddr i)).toNat=ringSite (readDraw z) i
variable {s : MachineState} {z : BitVec 256} {i : Nat}
theorem truncated16 (a : Word) : (a.truncate 16).toNat=a.toNat % 65536:=by
 rw [BitVec.truncate,BitVec.toNat_setWidth]
theorem SiteRows.init (frame : PackedRows s z) : SiteRows s z 0:=by
 intro i hi
 obtain rfl : i=0:=Nat.eq_zero_of_le_zero hi
 obtain ⟨w,eq⟩:=frame.first
 have h:=ringSite_lt (readDraw z) 0
 change (extractHalfword (s.getMem (word 0xfcd390)) 3).toNat=_
 rw [eq,StoreKind.merge,extractHalfword_replaceHalfword_eq _ _ (by decide),truncated16,
   word_num (by omega),Nat.mod_eq_of_lt (by omega)]
theorem SiteRows.next (rows : SiteRows s z i) (hi : i < 38)
   (adr : s.getReg .x17=siteAddr (i+1))
   (value : (answerStep s).toNat%65536=ringSite (readDraw z) (i+1)) :
   SiteRows (tick s) z (i+1):=by
 intro j hj
 rw [half_mem (tick_state s).mem,adr]
 by_cases eq : j=i+1
 · rw [eq,getHalfword_setHalfword_eq,truncated16,value]
 rw [getHalfword_setHalfword_ne]
 · exact rows j (by omega)
 · rw [site_nat _ hi]; omega
 · rw [site_nat _ (by omega)]; omega
 · intro e
   have a:=congrArg BitVec.toNat e
   rw [site_nat _ hi,site_nat _ (by omega)] at a
   omega
theorem weight_read (wt : Weights s) (hi : i < 38) :
  ((s.getHalfword (powAddr i)).zeroExtend 64).toNat=1027^i%2053:=by
 rw [BitVec.zeroExtend,BitVec.toNat_setWidth,wt i hi,Nat.mod_eq_of_lt]
 have h : 1027^i%2053 < 2053:=Nat.mod_lt _ (by decide)
 omega
theorem word_add (n m : Nat) : word n + word m=word (n+m):=by
 rw [word,word,word,BitVec.ofNat_add]
theorem next_weight (i : Nat) : powAddr i + 2#64=powAddr (i+1):=by
 change word _ + word 2=word _
 rw [word_add]
 congr 1
theorem next_site (i : Nat) : siteAddr i + 2#64=siteAddr (i+1):=by
 change word _ + word 2=word _
 rw [word_add]
 congr 1
theorem count_eq (hi : i < 38) : word i + 1#64=38 ↔ i+1=38:=by
 change word i + word 1=word 38 ↔ _
 rw [word_add]
 constructor
 · intro h
   have e:=congrArg BitVec.toNat h
   rwa [word_num (by omega),word_num (by decide)] at e
 · exact fun h=>congrArg word h
end A156.VerifyWalk.Paths
end
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
def liftedSite (w : BitVec 16) : Word :=
 (w.signExtend 64 <<< (52:Nat)) >>> (36:Nat)
def head0 (site comp step : Nat):=site*2^16 + (8*2^8 + comp*2^28) + step * 2^33
def highNode (x : Node) := x.extractLsb' 128 64
def baseReg (st p c : Word) : Word:=((st <<< (33:Nat)) ||| p) + c
theorem site_ok (u : BitVec 16) (small : u.toNat < 2053) :
  liftedSite u=word (u.toNat*2^16):=by
 apply asWord
 rw [liftedSite,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
  BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_signExtend,
  BitVec.msb_eq_decide,BitVec.toNat_setWidth,
  decide_eq_false (by omega : ¬ 2^(16-1) ≤ u.toNat)]
 simp only [Bool.false_eq_true,if_false,Nat.add_zero]
 omega
theorem start_num (d : Nat) (hd : d ≤ 5) : 5#64 - word d=word (5-d):=by
 apply asWord
 rw [BitVec.toNat_sub,word_num (by omega),show (5#64).toNat=5 by decide]
 omega
theorem baseReg_ok (site j i : Nat) (hs : site < 2053) (hj : j < 32) (hi : i ≤ 5) :
  baseReg (word i) (word (site*2^16)) (word (8*2^8+j*2^28))=word (head0 site j i):=by
 apply asWord
 rw [baseReg,BitVec.toNat_add,BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
  word_num (by omega),word_num (by omega),word_num (by omega),
  Nat.mod_eq_of_lt (by omega : i*2^33 < 2^64),Nat.or_comm,glue 33 (by omega)]
 unfold head0
 omega
theorem head_increment (site j i : Nat) :
  word (head0 site j i) + 8589934592#64=word (head0 site j (i+1)):=by
 rw [show 8589934592#64=word (2^33) by decide,word_add]
 have e : head0 site j i + 2^33=head0 site j (i+1):=by
  unfold head0
  rw [Nat.succ_mul i (2^33),Nat.add_assoc]
 exact congrArg word e
theorem head_mask (site j i : Nat) (x : Node) (hs : site < 2053) (hj : j < 32)
   (hi : i ≤ 5) :
   word (head0 site j i) ||| (highNode x <<< (40:Nat)) =
     word (hdr 0 8 0 site j i (A156.Flow.hi [x])):=by
 have h0 : head0 site j i < 2^40:=by unfold head0; omega
 have h1:=x.isLt
 have ht : x.toNat/2^128 < 2:=by omega
 apply asWord
 rw [BitVec.toNat_or,word_num (lt_trans h0 (by decide)),BitVec.toNat_shiftLeft,
   Nat.shiftLeft_eq,highNode,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,
   Nat.mod_eq_of_lt (by omega : x.toNat/2^128 < 2^64),
   Nat.mod_eq_of_lt (by omega : x.toNat/2^128*2^40 < 2^64),glue 40 h0]
 simp only [A156.Flow.hi,hdr,head0,Nat.mul_zero,Nat.add_zero]
 omega
theorem residue_mask (r : Word) :
   (r &&& 0x1ffffffffffffff#64)=(r <<< (7:Nat)) >>> (7:Nat):=by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_and, show (0x1ffffffffffffff#64).toNat = 2^57-1 by decide,
   Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
   BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
 omega
theorem counter_mask (i : Nat) (hn : i ≤ 5) :
   (word i &&& 4294967295#64)=word i:=by
 apply asWord
 rw [BitVec.toNat_and,word_num (by omega),show (4294967295#64).toNat = 2^32 - 1 by decide,
   Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
end A156.VerifyWalk.Terminal
end
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
variable {s : MachineState}
theorem entry_test (pc : s.pc=0x1c1c) (four : s.getReg .x9=4#64)
  (k : Nat) (hk : k ≤ 5) (ctr : s.getReg .x10=word (5-k)) :
  Steps verifyImage s 1 1 (s.setPC (if k=0 then 0x1cc0 else 0x1c20)):=by
 have a : fetch verifyImage s=some (.base (.BLTU .x9 .x10 164)):=by
  unfold fetch; rw [pc]; rfl
 refine Steps.step a ?_ (Steps.refl _)
 rw [classify_sound (m:= .branch .ltu .x9 .x10 164) rfl]
 have test : BitVec.ult 4#64 (word (5-k))=true ↔ k=0:=by
  change decide (4 < (word (5-k)).toNat)=true ↔ _
  rw [word_num (by omega),decide_eq_true_eq]
  omega
 simp only [Micro.exec,CmpOp.eval,four,ctr,pc,test]
 rfl
theorem repeat_test (pc : s.pc=0x1cb8) (five : s.getReg .x7=5#64)
   (k : Nat) (hk : k ≤ 5) (ctr : s.getReg .x10=word k) :
   Steps verifyImage s 1 1 (s.setPC (if k=5 then 0x1cbc else 0x1c48)):=by
 have a : fetch verifyImage s=some (.base (.BNE .x10 .x7 8080)):=by
   unfold fetch; rw [pc]; rfl
 refine Steps.step a ?_ (Steps.refl _)
 rw [classify_sound (m:= .branch .ne .x10 .x7 0xffffffffffffff90#64) rfl]
 have test : (word k ≠ 5#64) ↔ ¬k=5:=by
   apply not_congr
   constructor
   · intro h
     have eq:=congrArg BitVec.toNat h
     rwa [word_num (by omega),show (5#64).toNat=5 by decide] at eq
   · intro h; rw [h];rfl
 simp only [Micro.exec,CmpOp.eval,pc,ctr,five,bne_iff_ne,test]
 by_cases h : k=5 <;> simp only [h,not_true_eq_false,not_false_eq_true,↓reduceIte] <;> rfl
end A156.VerifyWalk.Terminal
end
