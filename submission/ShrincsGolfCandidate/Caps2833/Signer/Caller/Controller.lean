import ShrincsGolfCandidate.Caps2833.Signer.Caller.AdvanceInput
import ShrincsGolfCandidate.Caps2833.Signer.LayerPulse
import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafLength
import ShrincsGolfCandidate.Caps2833.Signer.FinalPhysical
import ShrincsGolfCandidate.Caps2833.Logical.Honest

set_option Elab.async false

section
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.Controller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 8192
abbrev History := Nat → Opening
def empty : History := fun _=>⟨0,0,[],[]⟩
def update(h:History)(k:Fin 4)(o:Opening) : History := fun j=>if j=k.val then o else h j
def materialHT(h:History) : HT := ⟨h 0,h 1,h 2,h 3⟩
theorem field(h:History)(k:Fin 4) : (materialHT h).atLayer k.val=h k.val := by fin_cases k <;>rfl
def used (p:Logical.Position)(i:Nat)(h:History):Nat :=
 (if 0 < i then coarse p 0 (h 0) else 0)+(if 1 < i then coarse p 1 (h 1) else 0)+
 (if 2 < i then coarse p 2 (h 2) else 0)+(if 3 < i then coarse p 3 (h 3) else 0)
theorem bumped (p:Logical.Position)(k:Fin 4)(h:History)(o:Opening) :
 used p (k.val+1) (update h k o)=used p k.val h+coarse p k o := by
 fin_cases k <;> simp [used,update]
structure Carry (s:MachineState) (sk:SecretKey)(f:Forest.Signed)(i:Nat)(child:Dig)(hist:History) : Prop where
  input (k:Fin 4) (index:k.val=i) : Caller.Input s sk f.decode.position k
  packed (last:i=4) : s.pc=0x1e10#64
  stack : s.getReg .x2=Caller.sp
  returnSlot : s.getMem HtEntry.savedRA=0x1018#64
  forest : ForestMaterial s f
  rom : rodata s
  tables : Caller.Boot.Tables s f.decode.position
  message : GrindSetup.Message s child
  total : s.getReg .x15=word (used f.decode.position i hist)
  paid : used f.decode.position i hist≤182
  tweak : s.getReg .x18=word (36+256*i)
  neg : s.getReg .x19=0#64-word i
  fields (k:Fin 4)(prev:k.val < i) : WireOutput.LayerAt s f.decode.position k (hist k.val)
  bounded (k:Fin 4)(prev:k.val < i) : Logical.OpeningOK (route f.decode.position) k (hist k.val)
abbrev oneSteps := 570000000
abbrev oneCycles := 2700000000
theorem one_budget (r:Bool)(k:Fin 4) : LayerPulse.allowance r k+204≤oneSteps ∧ LayerPulse.bill r k+261≤oneCycles := by decide +revert +kernel
abbrev rejected(s:MachineState) := s.pc=0x1e08#64 ∧ s.getReg .x2=Caller.sp ∧ s.getMem HtEntry.savedRA=0x1018#64
def post (s:MachineState)(sk:SecretKey)(f:Forest.Signed)(k:Fin 4)(h:History)(result:Dig × Option Opening) : Prop :=
 match capOpening f.decode.position k (used f.decode.position k.val h) result.2 with
 | none => rejected s
 | some o => Carry s sk f (k.val+1) result.1 (update h k o)
theorem initial {s t:MachineState}{sk:SecretKey}{f:Forest.Signed}(h:Boot.Output s t sk f)(ra:s.getReg .x1=0x1018#64) :
 Carry t sk f 0 f.claim empty := by
 have raw (j:Fin 4) : t.getMem (HtEntry.claimOffset j)=f.claim.extractLsb' (64*j.val) 64 := by
   rw [h.claims];apply BitVec.eq_of_toNat_eq
   change (f.claim.toNat / 2^(64*j.val)) % 2^64=(f.claim.toNat >>> (64*j.val)) % 2^64
   rw [Nat.shiftRight_eq_div_pow]
 refine ⟨fun k eq=>?_,fun impossible=>by omega,h.input.stack,h.returnSlot.trans ra,h.forest,h.input.rom,
   h.tables,⟨raw 0,raw 1,raw 2,raw 3⟩,h.x15,by change 0≤182;decide,h.x18,h.x19,fun _ e=>by omega,fun _ e=>by omega⟩
 have e:k=0:=Fin.ext eq;exact e ▸ h.input
#print axioms initial
end ShrincsGolfCandidate.Caps2833.Signer.Caller.Controller
end
end

section
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.Controller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 8192
def program (sk:SecretKey)(f:Forest.Signed) : List (Fin 4) → Dig → History → OracleComp HashSpec (Option (Bytes 2833))
| [],_,h=> pure (some (Wire.encode f.decode.route (material f.decode.route f.salt f.openings (materialHT h))))
| k::ks,child,h=>do
  let (next,v) ← layerProgram sk f.decode.position k child
  match capOpening f.decode.position k (used f.decode.position k.val h) v with
  | none=>pure none
  | some o=>program sk f ks next (update h k o)
inductive Remaining : Nat → List (Fin 4) → Prop
 | done : Remaining 4 []
 | next (k:Fin 4) {ks:List (Fin 4)} : Remaining (k.val+1) ks→Remaining k.val (k::ks)
theorem allLayers : Remaining 0 [0,1,2,3] := .next 0 (.next 1 (.next 2 (.next 3 .done)))
private theorem equal_bind {α β:Type} (m:OracleComp HashSpec α) {a b:α→OracleComp HashSpec β}
    (eq:∀i,a i=b i) : (m >>= a)= (m >>= b) := congrArg (fun k=>m >>= k) (funext eq)
theorem equivalent (sk:SecretKey)(f:Forest.Signed) : program sk f [0,1,2,3] f.claim empty=afterForest sk (some f) := by
  simp only [program,afterForest,htProgram,bind_assoc]
  simp only [show (0:Fin 4).val=0 from rfl,show (1:Fin 4).val=1 from rfl,show (2:Fin 4).val=2 from rfl,show (3:Fin 4).val=3 from rfl]
  apply equal_bind; rintro ⟨r0,v0⟩
  have zero:used f.decode.position 0 empty=0:=rfl
  change _ = _
  cases E0:capOpening f.decode.position 0 0 v0 with
  | none=>simp only [show used f.decode.position 0 empty=0 from rfl,E0,pure_bind,bind_assoc,Option.map_none,Option.map_some]
  | some a=>
    simp only [show used f.decode.position 0 empty=0 from rfl,E0,pure_bind,bind_assoc,Option.map_none,Option.map_some]
    apply equal_bind; rintro ⟨r1,v1⟩
    have u1:used f.decode.position 1 (update empty 0 a)=coarse f.decode.position 0 a:=by simp [used,update]
    cases E1:capOpening f.decode.position 1 (coarse f.decode.position 0 a) v1 with
    | none=>simp only [u1,E1,pure_bind,bind_assoc,Option.map_none,Option.map_some]
    | some b=>
      simp only [u1,E1,pure_bind,bind_assoc,Option.map_none,Option.map_some]
      apply equal_bind; rintro ⟨r2,v2⟩
      have u2:used f.decode.position 2 (update (update empty 0 a) 1 b)=coarse f.decode.position 0 a+coarse f.decode.position 1 b:=by simp [used,update]
      cases E2:capOpening f.decode.position 2 (coarse f.decode.position 0 a+coarse f.decode.position 1 b) v2 with
      | none=>simp only [u2,E2,pure_bind,bind_assoc,Option.map_none,Option.map_some]
      | some c=>
        simp only [u2,E2,pure_bind,bind_assoc,Option.map_none,Option.map_some]
        apply equal_bind; rintro ⟨r3,v3⟩
        have u3:used f.decode.position 3 (update (update (update empty 0 a) 1 b) 2 c)=coarse f.decode.position 0 a+coarse f.decode.position 1 b+coarse f.decode.position 2 c:=by simp [used,update]
        cases E3:capOpening f.decode.position 3 (coarse f.decode.position 0 a+coarse f.decode.position 1 b+coarse f.decode.position 2 c) v3 with
        | none=>simp only [u3,E3,pure_bind,bind_assoc,Option.map_none,Option.map_some]
        | some d=>simp only [u3,E3,pure_bind,bind_assoc,Option.map_none,Option.map_some];rfl
#print axioms equivalent
end ShrincsGolfCandidate.Caps2833.Signer.Caller.Controller
end
end

section
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.Controller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
abbrev bytes (f:Forest.Signed)(hist:History) := Wire.encode f.decode.route (material f.decode.route f.salt f.openings (materialHT hist))
def Returned (s:MachineState)(o:Option (Bytes 2833))(c:ExecCost)(bound:Nat) := s.pc=0x1018#64 ∧ represents s o ∧ c.cycles≤bound
theorem constants {s:MachineState}(ro:rodata s) : Wire.RV.constantsAt signImage s := by
  intro i hi
  have B:i<439936:=by change i<signData.length at hi;rw [signData_length] at hi;exact hi
  rw [sign_dataBase]
  exact rodata_loaded s ro i B
theorem route_cut (p:Logical.Position) : decide (62*2^30≤(word (Address.flat p)).toNat)=route p := by
  have sz:=Address.flat_bound p;have L:=p.2.isLt
  simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : Address.flat p<2^64),route]
  unfold Address.flat
  apply decide_eq_decide.mpr
  omega
theorem finish {s:MachineState}{sk:SecretKey}{f:Forest.Signed}{child:Dig}{hist:History}
    (st:Carry s sk f 4 child hist)(legal:Reachable.ForestLegal f) :
    SimRun signImage s (pure (some (bytes f hist))) 300017 (fun t o c=>Returned t o c 300017) := by
  let p:=f.decode.position
  let r:=f.decode.route
  let h:=materialHT hist
  let m:=material r f.salt f.openings h
  have bounds(i:Fin 4):OpeningOK (route p) i (h.atLayer i.val):=by rw [show h.atLayer i.val=hist i.val from field _ i];exact st.bounded i i.isLt
  have recs(i:Fin 4):WireOutput.LayerAt s p i (h.atLayer i.val):=by rw [show h.atLayer i.val=hist i.val from field _ i];exact st.fields i i.isLt
  have nodes:=WireOutput.physical_output s f h legal.route st.forest recs
  have safe (i:Fin (52+r.toNat)): f.openings i < (if i.val<50 then ChainSize else MerkleSize) := by
    have q:=legal.openings i
    by_cases small:i.val<50 <;>simpa [small,ChainSize,MerkleSize] using q
  have spent:coarse p 0 h.o0+coarse p 1 h.o1+coarse p 2 h.o2+coarse p 3 h.o3≤182:=st.paid
  have valid:=material_valid_of_openings p r legal.route f.salt legal.salt f.openings safe h bounds spent
  obtain ⟨t,n,fee,steps,nle,cle,ret,_,hp⟩:=Final.packed_actual s r m (word (Address.flat p))
    (st.packed rfl) st.stack st.returnSlot (constants st.rom) valid st.forest.position ((route_cut p).trans legal.route.symm) st.forest.salt nodes
  apply (SimRun.of_steps_val (some (bytes f hist)) steps).conseq (by omega)
  rintro u a c ⟨rfl,rfl,rfl⟩ _
  exact ⟨ret,hp,cle⟩
theorem failure {s:MachineState} (h:rejected s) (stepsBound cyclesBound:Nat)(stepsLimit:17≤stepsBound)(feeLimit:17≤cyclesBound) :
   SimRun signImage s (pure none) stepsBound (fun t o c=>Returned t o c cyclesBound) := by
  obtain ⟨t,run,ret,_,hp,_⟩:=Final.failed s h.1 h.2.1 h.2.2
  apply (SimRun.of_steps_val (none:Option (Bytes 2833)) run).conseq stepsLimit
  rintro u a c ⟨rfl,rfl,rfl⟩ _;exact ⟨ret,hp,feeLimit⟩
#print axioms finish
end ShrincsGolfCandidate.Caps2833.Signer.Caller.Controller
end
end

section
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.Controller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
theorem next_carry {s pre treeEnd w t : MachineState}{sk:SecretKey}{f:Forest.Signed}{k:Fin 4}{child:Dig}{h:History}
    {a:Nat}{os:List Nat}{ans:TreeResult}{o:Opening} (live:Carry s sk f k.val child h)
    (prep:Caller.Output s pre sk f.decode.position k)(tree:Stage.Complete pre treeEnd f.decode.position k ans)(auth:ans.auth=a::os)
    (hit:GrindSetup.Hit treeEnd w f.decode.position k a os o)
    (can:Advance.accepted f.decode.position k o.counter (used f.decode.position k.val h))
    (ok:OpeningOK (route f.decode.position) k o)
    (done:Advance.Success w t sk f.decode.position k o.counter (used f.decode.position k.val h) o.outer ans.root) :
    Carry t sk f (k.val+1) ans.root (update h k o) := by
  let p:=f.decode.position
  have afr:=Advance.from_hit (live.input k rfl) live.tables live.total live.paid live.neg prep tree auth hit
  have rom:rodata t:=by
    intro x lo hi
    have z:=lo;rw [sign_dataBase] at z
    apply (done.frame x ?_).trans (afr.rom x lo hi)
    rintro (eq|stk|cp)
    · rw [eq] at z;fin_cases k <;> contradiction
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at stk;rcases stk with rfl|rfl|rfl|rfl <;>contradiction
    · have up:=(Advance.copy_addr p k x cp).2;omega
  have preserve:=WireOutput.completed prep tree hit done
  have budget := can.2
  change used p k.val h+coarse p k o≤182 at budget
  refine ⟨?_,fun last=>done.pc.trans (if_pos (by omega)),done.stack,(preserve _ (Or.inr (Or.inr rfl))).trans live.returnSlot,
    WireOutput.forest_keep f live.forest preserve,rom,done.tables,done.child,?_,?_,done.tweak,done.negLayer,?_,?_⟩
  · intro j eq;have room:k.val+1<4:=eq ▸ j.isLt
    have id:j=⟨k.val+1,room⟩:=Fin.ext eq
    exact id ▸ done.next room
  · rw [bumped];exact done.paid
  · rw [bumped];exact budget
  · intro j past
    by_cases same:j=k
    · subst j;simp only [update,if_pos rfl]
      exact WireOutput.current hit done ok.chains ok.outer
    · have before:j.val<k.val:=by have z:j.val≠k.val:=fun h=>same (Fin.ext h);omega
      rw [show update h k o j.val=h j.val from if_neg (Nat.ne_of_lt before)]
      exact WireOutput.earlier before (live.fields j before) prep tree hit done
  · intro j past
    by_cases same:j=k
    · subst j;simpa [update] using ok
    · have before:j.val<k.val:=by have z:j.val≠k.val:=fun h=>same (Fin.ext h);omega
      rw [show update h k o j.val=h j.val from if_neg (Nat.ne_of_lt before)]
      exact live.bounded j before
theorem one (stage:Stage.Run) (s:MachineState)(sk:SecretKey)(f:Forest.Signed)(k:Fin 4)(child:Dig)(hist:History)
    (live:Carry s sk f k.val child hist) : SimRun signImage s (layerProgram sk f.decode.position k child) oneSteps
        (fun t o c=>post t sk f k hist o ∧ c.cycles≤oneCycles) := by
  let p:=f.decode.position
  let old:=used p k.val hist
  have limits:=one_budget (route p) k
  have st:LayerPulse.Start s sk p k child:=⟨live.input k rfl,live.tables,live.message,live.tweak⟩
  have run:=LayerPulse.run stage s sk p k child st
  refine SimRun.conseq (m₁:=LayerPulse.allowance (route p) k+204) (P₁:=fun t o c=>post t sk f k hist o ∧ c.cycles≤oneCycles) ?_ limits.1 (fun _ _ _ a _=>a)
  apply run.then_steps_var
  rintro w ⟨raw,value⟩ fee ⟨hitOr,charge⟩ _
  have guarantee := hitOr
  obtain ⟨pre,v,ans,a,os,prep,tree,auth,eq,hit⟩:=hitOr
  change raw=ans.root at eq;subst raw
  cases value with
  | none=>
    have keep:=WireOutput.searched (o:=none) prep tree hit HtEntry.savedRA (Or.inr (Or.inr rfl))
    refine ⟨0,0,w,by decide,Steps.refl _,?_,?_⟩
    · exact ⟨hit.1,hit.2.1,keep.trans live.returnSlot⟩
    · change fee.cycles+0≤oneCycles;omega
  | some o=>
    change GrindSetup.Hit v w p k a os o at hit
    have canon:=LayerPulse.openingOK guarantee
    have input:=Advance.from_hit (live.input k rfl) live.tables live.total live.paid live.neg prep tree auth hit
    obtain ⟨n,cy,t,steps,nle,cle,decided⟩:=Advance.run w sk p k o.counter old a o.outer ans.root input
    refine ⟨n,cy,t,nle,steps,?_,?_⟩
    · change (match capOpening p k old (some o) with | none=>rejected t | some opening=>Carry t sk f (k.val+1) ans.root (update hist k opening))
      have some_eq:capOpening p k old (some o)=(if 182<old+coarse p k o then none else some o):=rfl
      have within:o.counter<Advance.limit p k:=hit.inside
      by_cases cap:182<old+coarse p k o
      · have deny:¬Advance.accepted p k o.counter old:=fun a=>by have x:=a.2;change old+coarse p k o≤182 at x;omega
        rw [if_neg deny] at decided
        rw [some_eq,if_pos cap]
        exact ⟨decided.1,decided.2.1,(decided.2.2 _).trans ((WireOutput.searched (o:=some o) prep tree hit _ (Or.inr (Or.inr rfl))).trans live.returnSlot)⟩
      · have take:Advance.accepted p k o.counter old:=⟨within,Nat.le_of_not_gt cap⟩
        rw [if_pos take] at decided
        rw [some_eq,if_neg cap]
        exact next_carry live prep tree auth hit take canon decided
    · change fee.cycles+cy≤oneCycles;omega
#print axioms one
end ShrincsGolfCandidate.Caps2833.Signer.Caller.Controller
end
end

section
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.Controller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
abbrev steps (ks:List (Fin 4)) := oneSteps*ks.length+300017
abbrev cycles (ks:List (Fin 4)) := oneCycles*ks.length+300017
theorem run (stage:Stage.Run)(sk:SecretKey)(f:Forest.Signed)(legal:Reachable.ForestLegal f) {i:Nat}{ks:List (Fin 4)} (order:Remaining i ks)
    (s:MachineState)(child:Dig)(hist:History)(live:Carry s sk f i child hist) :
   SimRun signImage s (program sk f ks child hist) (steps ks) (fun t o c=>Returned t o c (cycles ks)) := by
  induction order generalizing s child hist with
  | done=>exact finish live legal
  | @next k ks rest ih=>
    let choose(result:Dig × Option Opening):OracleComp HashSpec (Option (Bytes 2833)):=
      match capOpening f.decode.position k (used f.decode.position k.val hist) result.2 with
      | none=>pure none
      | some o=>program sk f ks result.1 (update hist k o)
    have init:=one stage s sk f k child hist live
    have chain:=init.bind (ideal₂:=choose) (m₂:=steps ks)
       (P₂:=fun _ _ _ t result fee=>Returned t result fee (cycles ks))
       (fun t result fee h _=>by
          obtain ⟨mid,_⟩:=h
          unfold post at mid
          cases eq:capOpening f.decode.position k (used f.decode.position k.val hist) result.2 with
          | none=>
            change capOpening f.decode.position k (used f.decode.position k.val hist) result.2=none at eq
            rw [eq] at mid
            simpa only [choose,eq] using failure mid (steps ks) (cycles ks) (by unfold steps;omega) (by unfold cycles;omega)
          | some o=>
            change capOpening f.decode.position k (used f.decode.position k.val hist) result.2=some o at eq
            rw [eq] at mid
            simpa only [choose,eq] using ih t result.1 (update hist k o) mid)
    change SimRun signImage s (layerProgram sk f.decode.position k child >>= choose) (steps (k::ks)) _
    apply chain.conseq (by unfold steps;simp only [List.length_cons,Nat.mul_succ];omega)
    rintro t result fee ⟨u,raw,c1,c2,⟨_,stagefee⟩,_,⟨pc,rep,tailfee⟩,_,rfl⟩ _
    refine ⟨pc,rep,?_⟩
    change c1.cycles+c2.cycles≤oneCycles*(ks.length+1)+300017
    change c2.cycles≤oneCycles*ks.length+300017 at tailfee
    rw [Nat.mul_succ];omega
theorem htCall (stage:Stage.Run) : Reachable.HtCall 2280300094 10800300094 := by
  intro s sk f pc link stack sec ro forest legal
  obtain ⟨t,boot,ready⟩:=Boot.run s sk f pc stack sec ro forest
  have initialized:=initial ready link
  have all:=run stage sk f legal allLayers t f.claim empty initialized
  rw [equivalent] at all
  apply (SimRun.steps_then boot all).conseq (by decide)
  rintro u o cost ⟨fee,⟨before,rep,cap⟩,_,rfl⟩ _
  exact ⟨before,rep,by change 77+fee.cycles≤10800300094;change fee.cycles≤10800300017 at cap;omega⟩
#print axioms htCall
end ShrincsGolfCandidate.Caps2833.Signer.Caller.Controller
end
end
