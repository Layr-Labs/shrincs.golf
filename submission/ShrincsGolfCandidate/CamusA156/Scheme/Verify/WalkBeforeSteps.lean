-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkParseReject
import ShrincsGolfCandidate.CamusA156.Scheme.Security.ControlSuccs
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.DirectMeter
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TopSepCost
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OraclePlan
import ShrincsGolfCandidate.CamusA156.Scheme.Security.MatcherFrozenJoint
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OracleVerification16
import ShrincsGolfCandidate.CamusA156.Scheme.Images.Layout
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.KeyPrefixExit
import ShrincsGolfCandidate.Upstream.Rv64Machine
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.LocalFlow
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkEntry
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.EntryContract
import ShrincsGolfCandidate.CamusA156.Scheme.Security.Assembly
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.StoreBands
import ShrincsGolfCandidate.CamusA156.Scheme.Images.Scan
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.EntrySlice
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.LocalUnrank
import ShrincsGolfCandidate.CamusA156.Scheme.Security.UsableFlow
import ShrincsGolfCandidate.CamusA156.Scheme.Security.HardPath
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Security.PolySigner
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 8000000
set_option maxRecDepth 36000
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon A156.Paid A156.Trace
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Local A156.Cached A156.KeyExit OracleComp
attribute [local irreducible] keygenImage scanImage verifyImage Riscv.execute A156.Port.reference A156.Trace.play
def Settles (h : Hash) (s : MachineState) (x : Reply) : Prop :=
 ∃ n,∀ fuel,resultAt h (fuel+n) s=x
variable {s t : MachineState} {x : Reply} {h : Hash}
theorem before_walk {qs : Log} {n c b : Nat}
    (path : Walk verifyImage h s t qs n c b)
    (done : Settles h t x) : Settles h s (prepend qs x):=by
  obtain ⟨k,last⟩:=done
  refine ⟨k+n,fun f => ?_⟩
  rw [← Nat.add_assoc,across path,last]
theorem before_steps {n c : Nat} (path : Steps verifyImage s n c t)
    (done : Settles h t x) : Settles h s x :=
  before_walk (.ordinary path) done
private theorem cut_cycles {s : MachineState}
    (pc : s.pc=4096) (d : Disciplined h verifyImage s)
    (bound : blocks x.1 ≤ 2252)
    (pre : ∃ rest,x.1 =
      (Cached.observe h (execute verifyImage CYCLE_LIMIT s) [] 0 0).1 ++ rest) :
    (Cached.observe h (execute verifyImage CYCLE_LIMIT s) [] 0 0).2.cycles ≤ 549200:=by
  let p:=execute verifyImage CYCLE_LIMIT s
  obtain ⟨rest,eq⟩:=pre
  change x.1=Yukon.log h p ++ rest at eq
  have price:=local_price (im:=verifyImage) rfl h CYCLE_LIMIT s pc d
  change (evalWithAnswerFn h p).cycles ≤ 92044 + 203 * (evalWithAnswerFn h p).compressions at price
  have paid : (evalWithAnswerFn h p).compressions=blocks (Yukon.log h p) :=
    (Yukon.interpreter h verifyImage CYCLE_LIMIT s).1
  have log_le : blocks (Yukon.log h p) ≤ 2252:=by
    rw [eq] at bound
    simp only [blocks,List.map_append,List.sum_append] at bound
    exact Nat.le_trans (Nat.le_add_right _ _) bound
  rw [paid] at price
  simp only [Cached.observe,Execution.charge,Nat.zero_add]
  change (evalWithAnswerFn h p).cycles ≤ 549200
  omega
theorem settle_cut (pc : s.pc=4096) (d : Disciplined h verifyImage s)
  (bound : blocks x.1 ≤ 2252) (done : Settles h s x) :
  resultAt h CYCLE_LIMIT s=x:=by
 obtain ⟨k,last⟩:=done
 have many:=more_fuel verifyImage h CYCLE_LIMIT k s [] 0 0
 have eq:=last CYCLE_LIMIT
 rw [Nat.add_comm] at eq
 have pre : ∃ rest,x.1 =
   (Cached.observe h (execute verifyImage CYCLE_LIMIT s) [] 0 0).1 ++ rest:=by
  rw [← eq]
  exact many.1
 have small:=cut_cycles pc d bound pre
 exact (congrArg finished (many.2 (Nat.lt_of_le_of_lt small
  (by decide : 549200 < 0+CYCLE_LIMIT)))).trans eq
def Eventual : Prop :=
 ∀ m pk sig h,Settles h (reading m pk sig) (play h (Port.reference (.verify m pk sig)))
theorem discharge (reads : ReadContract (Assembly.candidate scanImage))
  (plan : Eventual) : Assembly.VerifySimulation:=by
 apply reduce.mpr
 intro m pk sig h
 have start:=(Entry.to_first_read keygenImage scanImage m pk sig).1
 have disc:=reads h (m,pk,sig)
 have all:=before_steps start (plan m pk sig h)
 have pc:=A156.DirectMeter.entry_pc (Assembly.candidate scanImage) (m,pk,sig)
 have cost:=(Port.verify_ceiling h pk m sig).2
 have cut:=settle_cut pc disc cost all
 unfold residual
 rw [← silent start h (CYCLE_LIMIT-41),show CYCLE_LIMIT-41+41=CYCLE_LIMIT by decide]
 exact cut
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon A156.Paid A156.Trace
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Local A156.Cached A156.KeyExit OracleComp
attribute [local irreducible] keygenImage scanImage verifyImage Riscv.execute A156.Port.reference A156.Trace.play
variable {s t : MachineState} {m : ShrincsGolf.Message}
  {pk : PublicKey} {sig : Bytes 2746} {v : Codec.CodecValue}
def answer (s : MachineState) : Option Unit :=
 if s.getReg .x10=0 then some () else none
theorem leave_result (h : Hash) (pc : s.pc=0x1070)
   (sp : s.getReg .x2=word 0xfcc250) (fuel : Nat) :
   resultAt h (fuel+19) s=([],answer s):=by
 obtain ⟨path,hf⟩:=leave_steps s pc sp
 have regs:=leave_regs s
 rw [show fuel+19=fuel+1+18 by omega,silent path]
 unfold resultAt
 rw [execute_halt _ hf regs.2.1,regs.2.2.1,observe_exit]
 by_cases zero : s.getReg .x10=0
 · rw [if_pos zero,answer,if_pos zero]; rfl
 · rw [if_neg zero,answer,if_neg zero]; rfl
theorem exit_walk {h : Hash} {qs : Log} {n c b : Nat}
    (path : Walk verifyImage h s t qs n c b)
    (pc : t.pc=0x1070) (sp : t.getReg .x2=word 0xfcc250) :
    Settles h s (qs,answer t):=by
  have done : Settles h t ([],answer t):=⟨19,leave_result h pc sp⟩
  simpa only [prepend,List.append_nil] using before_walk path done
theorem malformed (h : Hash) (pc : s.pc=0x1064)
   (sp : s.getReg .x2=word 0xfcc250) (bad : s.getReg .x10 ≠ 0) (fuel : Nat) :
   resultAt h (fuel+22) s=([],none):=by
 obtain ⟨addr,ptr,status,_⟩:=parsed_reg s
 rw [if_neg bad] at addr
 rw [show fuel+22 = fuel+19+3 by omega, silent (parsed_steps s pc),
   leave_result h addr (ptr.trans sp),answer,status,if_neg (by decide : (10:Word) ≠ 0)]
theorem parsed_good (pc : s.pc=0x1064)
  (sp : s.getReg .x2=word 0xfcc250) (ok : s.getReg .x10=0)
  (keep : Entry.Kept s m pk sig) :
  Steps verifyImage s 3 3 (parsedState s) ∧
  (parsedState s).pc=0x10b4 ∧
  (parsedState s).getReg .x2=word 0xfcc250 ∧
  Entry.Kept (parsedState s) m pk sig∧(parsedState s).getMem=s.getMem:=by
 obtain ⟨addr,ptr,_,mem⟩:=parsed_reg s
 rw [if_pos ok] at addr
 refine ⟨parsed_steps s pc,addr,ptr.trans sp,?_,mem⟩
 exact keep.keep (lo:=2828) (hi:=2828) (fun a _=>congrFun mem a) (by decide) (by decide)
def DecodePath (Payload : Codec.CodecValue→ MachineState→ Prop) : Prop :=
 ∀ m pk sig,∃ t n c,Steps verifyImage (reading m pk sig) n c t ∧
  t.pc=0x1064∧t.getReg .x2=word 0xfcc250 ∧
  match Codec.decode sig with
  | none=>t.getReg .x10 ≠ 0
  | some v=>t.getReg .x10=0∧t.getReg .x8=word 0xfcc450∧Entry.Kept t m pk sig∧Payload v t
def GoodPath (Payload : Codec.CodecValue→ MachineState→ Prop) : Prop :=
 ∀ m pk sig v,Codec.decode sig=some v→
  ∀ s : MachineState,s.pc=0x10b4→ s.getReg .x2=word 0xfcc250→
   s.getReg .x8=word 0xfcc450→ Entry.Kept s m pk sig→ Payload v s→
   ∀ h,Settles h s (play h (Port.reference (.verify m pk sig)))
theorem split_parser {Payload : Codec.CodecValue→ MachineState→ Prop}
    (read_mem : ∀ v s t,Payload v s→ t.getMem=s.getMem→ Payload v t)
    (dec : DecodePath Payload) (good : GoodPath Payload) : Eventual:=by
  intro m pk sig h
  obtain ⟨t,n,c,path,pc,sp,decoded⟩:=dec m pk sig
  apply before_steps path
  cases hv : Codec.decode sig with
  | none =>
    rw [hv] at decoded
    exact ⟨22,fun f=>(malformed h pc sp decoded f).trans (parse_reject m pk sig hv h).symm⟩
  | some v =>
    rw [hv] at decoded
    obtain ⟨flag,s0,kept,payload⟩:=decoded
    obtain ⟨steps,addr,ptr,live,mem⟩:=parsed_good pc sp flag kept
    exact before_steps steps (good m pk sig v hv _ addr ptr s0 live (read_mem _ _ _ payload mem) h)
end A156.VerifyWalk
end
section
namespace A156.Clock.Local.Layer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio A156.DirectMeter
open A156.EntryReads A156.Clock.Local.Flow
attribute [local irreducible] keygenImage verifyImage A156.Trace.play A156.Port.reference
theorem verify_prefix (key sign : Image) (v : A156.Assembly.VerifySimulation) :
  Prefixes (impl key sign verifyImage):=by
 intro h m pk sig
 have eq:=congrArg Prod.fst (v m pk sig h)
 exact ⟨[],(List.append_nil _).trans eq⟩
theorem verify_bounds (key sign : Image) (b : StoreBound key sign)
  (v : A156.Assembly.VerifySimulation) :
  (submitted (impl key sign verifyImage)).VerificationCycles 549200 ∧
  (submitted (impl key sign verifyImage)).VerificationCompressionLimit :=
 resources key sign b (verify_prefix key sign v)
end A156.Clock.Local.Layer
end
section
namespace A156.Clock.Local.Layer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio A156.DirectMeter
open A156.EntryReads A156.Clock.Local.Flow
attribute [local irreducible] keygenImage scanImage verifyImage
private theorem base_lt {x n : Nat} (h : 0xfcc2e0 ≤ x∧x+n ≤ 0xfcd680)
    (hp : 0 < n) : 0xfcc2e0 ≤ x∧x < 0xfcd680 :=
  ⟨h.1,Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hp) h.2⟩
theorem all_stores (key sign : Image) : StoreBound key sign:=by
 intro m pk sig h s l hr rs off mem
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ :=
   layer_dynamic_store_bands key sign m pk sig h hr
 simp only [dynamic,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
 rcases mem with ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩ | ⟨pc,rfl,rfl⟩
 · exact base_lt (h0 (BitVec.eq_of_toNat_eq pc)) (by decide)
 · exact base_lt (h1 (BitVec.eq_of_toNat_eq pc)) (by decide)
 · exact base_lt (h2 (BitVec.eq_of_toNat_eq pc)) (by decide)
 · exact base_lt (h3 (BitVec.eq_of_toNat_eq pc)) (by decide)
 · exact base_lt (h4 (BitVec.eq_of_toNat_eq pc)) (by decide)
 · exact base_lt (h5 (BitVec.eq_of_toNat_eq pc)) (by decide)
 · exact base_lt (h6 (BitVec.eq_of_toNat_eq pc)) (by decide)
 · exact base_lt (h7 (BitVec.eq_of_toNat_eq pc)) (by decide)
 · exact base_lt (h8 (BitVec.eq_of_toNat_eq pc)) (by decide)
 · exact base_lt (h9 (BitVec.eq_of_toNat_eq pc)) (by decide)
 · exact base_lt (h10 (BitVec.eq_of_toNat_eq pc)) (by decide)
theorem all_reads (key sign : Image) :
  ReadContract (submitted (impl key sign verifyImage)) :=
 local_contract key sign (all_stores key sign)
theorem scan_reads : ReadContract (A156.Assembly.candidate scanImage) :=
 all_reads keygenImage scanImage
theorem scan_cost (v : A156.Assembly.VerifySimulation) :
  (A156.Assembly.candidate scanImage).VerificationCycles 549200 ∧
  (A156.Assembly.candidate scanImage).VerificationCompressionLimit :=
 verify_bounds keygenImage scanImage (all_stores keygenImage scanImage) v
end A156.Clock.Local.Layer
end
section
namespace A156.Clock.Local.Layer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Ratio A156.DirectMeter
open A156.EntryReads A156.Clock.Local.Flow
attribute [local irreducible] verifyImage
def StaticData (s : MachineState) : Prop :=
 ∀ k,8*k < 207232→ s.getMem (word (0xfcd680 + 8*k)) =
  bytesToWordLE ((verifyImage.data.drop (8*k)).take 8)
theorem aligned_data (k : Nat) (hk : 8*k < 207232) :
   let a:=word (0xfcd680 + 8*k)
   alignToDword a=a∧0xfcd680 ≤ a.toNat:=by
 have eq : (word (0xfcd680 + 8*k)).toNat=0xfcd680 + 8*k:=by
   rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
 constructor
 · apply BitVec.eq_of_toNat_eq
   rw [alignToDword_toNat,eq]
   omega
 · rw [eq];omega
theorem static_frame {s t : MachineState} (keep : StaticData s)
    (outer : Entry.Outside 0xfcc3f0 0xfcc450 s t) : StaticData t:=by
  intro k hk
  have h:=(aligned_data k hk).2
  exact (outer _ (.inr (by omega))).trans (keep k hk)
variable (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey)
  (sig : Bytes 2746) (h : Hash) {s t : MachineState} {l : Nat}
theorem ordinary_readonly {i : Instruction} {a : Word}
    (path : Reach h verifyImage (Data.start key sign m pk sig) s l)
    (large : 0xfcd680 ≤ a.toNat) (normal : ordinaryStep s i=some t)
    (hc : plan.check s.pc i=true) (acts : action s.pc (classify i)=true) :
    t.getMem a=s.getMem a:=by
  have ex : ∃ u,classify i=some u:=by
    simp only [MPlan.check] at hc
    split at hc
    · contradiction
    split at hc
    · contradiction
    next u hu=>exact ⟨u,hu⟩
  obtain ⟨u,hu⟩:=ex
  rw [classify_sound hu] at normal
  rcases Classical.em (∃ k rs rt off,u = .store k rs rt off) with isStore|noStore
  · obtain ⟨k,rs,rt,off,rfl⟩:=isStore
    rw [hu,action] at acts
    have av:=protected_store key sign m pk sig h path
      (all_stores key sign m pk sig h _ _ path) acts
    rw [avoids,Bool.and_eq_true,decide_eq_true_eq] at av
    simp only [Micro.exec] at normal
    split at normal
    · next hv =>
        cases Option.some.inj normal
        rw [MachineState.getMem_setPC]
        apply store_getMem_ne _ _ _ _ _ hv
        intro heq
        rw [heq,alignToDword_toNat] at large
        omega
    contradiction
  exact mem_preserved_nonstore u normal (fun k rs rt off he=>noStore ⟨k,rs,rt,off,he⟩) a
theorem data_step {i : Instruction}
    (path : Reach h verifyImage (Data.start key sign m pk sig) s l)
    (live : StaticData s) (hf : fetch verifyImage s=some i)
    (step : Transition h s t)
    (run : ordinaryStep s i=some t∨(i = .base .ECALL∧t=writeHash s (h (hashInput s)))) :
    StaticData t:=by
  have g:=Layer.fetched Layer.checked hf
  simp only [gate,Bool.and_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨hc,hw⟩,_⟩:=g
  intro k hk
  obtain ⟨al,large⟩:=aligned_data k hk
  refine Eq.trans ?_ (live k hk)
  unfold writes at hw
  split at hw
  · obtain ⟨he,ha⟩:=Bool.and_eq_true_iff.mp hw
    rcases run with normal|⟨rfl,rfl⟩
    · exact ordinary_readonly key sign m pk sig h path large normal hc ha
    simp only [ecallOK,decide_eq_true_eq,calls,List.mem_cons,List.not_mem_nil,or_false] at he
    have range:=(layer_ecall_a2 key sign m pk sig h path he).2
    exact writeHash_getMem_outside _ _ _ (by omega) (.inr (le_trans range large))
  next outside =>
    exact nonlayer_step_preserves key sign m pk sig h path (fun h => outside (Or.inl h)) step _ al (.inr large)
theorem data_reachable (path : Reach h verifyImage (Data.start key sign m pk sig) s l) :
  StaticData s:=by
 induction path with
 | init=>exact Data.at_start key sign m pk sig
 | ordinary prev hf ho ih =>
  exact data_step key sign m pk sig h prev ih hf (.inl ⟨_,hf,ho⟩) (.inl ho)
 | hash prev hf hz hv ih =>
  exact data_step key sign m pk sig h prev ih hf (.inr ⟨hf,hz,hv,rfl⟩) (.inr ⟨rfl,rfl⟩)
theorem walk_steps {u : MachineState} {n c : Nat} (step : Steps verifyImage s n c t)
    (path : Reach h verifyImage u s l) : ∃ j,Reach h verifyImage u t j:=by
  induction step generalizing l with
  | refl=>exact ⟨_,path⟩
  | step hf ok _ ih=>exact ih (.ordinary path hf ok)
theorem data_return {n c : Nat} (step : Steps verifyImage (Entry.before_read key sign m pk sig) n c t) :
    StaticData t:=by
  obtain ⟨j,path⟩:=walk_steps (fun _=>0)
    ((Entry.to_first_read key sign m pk sig).1.trans step) .init
  exact data_reachable key sign m pk sig _ path
end A156.Clock.Local.Layer
end
section
namespace A156.KeyExit
open A156.Images A156.KeyPrefix ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyBytes
open A156.Paid A156.Trace A156.Cached A156.Yukon OracleComp
attribute [local irreducible] keygenImage Riscv.execute done4 afterFive play mid middleLog pair
theorem steps_time {im : Image} {s t : MachineState} {n c : Nat}
    (e : Steps im s n c t) : n ≤ c:=by
  induction e with
  | refl=>exact le_rfl
  | @step _ _ _ i _ _ _ _ _ ih =>
    have pos:=pos_cycles i
    omega
theorem Walk.time {im : Image} {s t : MachineState} {n c b : Nat} {h : Hash} {l : Log}
    (e : Walk im h s t l n c b) : n ≤ c:=by
  induction e with
  | ordinary a=>exact steps_time a
  | @hash s _ _ _ q _ =>
    have pos : 1 ≤ q.blocks:=Nat.succ_pos _
    unfold ORACLE_QUERY_RISCV_CYCLES
    omega
  | trans _ _ ih ih' => exact Nat.add_le_add ih ih'
def Timed := ∀ (h : Hash) (sk : SecretKey),
  ∃ s n c b,Segment h sk s n c b∧c + 1119 < CYCLE_LIMIT
theorem timed_iff : Timed ↔ Middle ∧ ∀ sk,Fast keygenImage (.keygen sk):=by
 constructor
 · intro run
   constructor
   · intro h sk
     obtain ⟨s,n,c,b,e,_⟩:=run h sk
     exact ⟨s,n,c,b,e⟩
   · intro sk h
     obtain ⟨s,n,c,b,e,small⟩:=run h sk
     have le:=e.path.time
     have eq : CYCLE_LIMIT-148=(CYCLE_LIMIT-345-n)+197+n:=by omega
     rw [charged,eq,e.run]
     dsimp only
     omega
 · rintro ⟨law,fast⟩ h sk
   obtain ⟨s,n,c,b,e⟩:=law h sk
   refine ⟨s,n,c,b,e,?_⟩
   have lt:=fast sk h
   rw [charged] at lt
   have short : (observed h sk (CYCLE_LIMIT-148)).2.cycles < CYCLE_LIMIT-148:=by omega
   rw [(e.truncated _).2 short,e.run] at lt
   dsimp only at lt
   omega
theorem direct (law : Timed) :
  Assembly.GenSimulation ∧ ∀ sk,Fast keygenImage (.keygen sk) :=
 let both:=timed_iff.mp law
 ⟨KeyPrefix.reduce.mpr (semantic both.1 both.2),both.2⟩
end A156.KeyExit
end
section
namespace A156.KG
open A156.Images A156.KeyPrefix ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
def value (lo hi top : Word) : Nat:=lo.toNat + 2^64 * hi.toNat + 2^128 * top.toNat
def high : Word:=0x2fffffffffffff16
def getBit (x : Word):=x >>> (63:Nat)
def feed (x b : Word):=(x <<< (1:Nat)) ||| b
theorem field_bound : 2^128 < Flow.prime∧Flow.prime < 2^129 ∧
  Flow.prime=1 + high.toNat * 2^64 + 2^128:=by decide +kernel
theorem getBit_nat (x : Word) : (getBit x).toNat=x.toNat / 2^63:=by
 rw [getBit,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
theorem getBit_small (x : Word) : (getBit x).toNat < 2:=by
 have hh:=x.isLt
 rw [getBit_nat]
 omega
theorem feed_nat (x b : Word) (hb : b.toNat < 2) :
  (feed x b).toNat=2 * (x.toNat % 2^63) + b.toNat:=by
 rw [feed,BitVec.toNat_or,BitVec.toNat_shiftLeft]
 have e : (x.toNat <<< 1) % 2^64=(x.toNat % 2^63) <<< 1:=by
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  exact Nat.mul_mod_mul_right 2 x.toNat (2^63)
 rw [e,← Nat.shiftLeft_add_eq_or_of_lt (show b.toNat < 2^1 from hb),Nat.shiftLeft_eq,Nat.mul_comm]
theorem shift_value (x y z b : Word) (hz : z.toNat < 2^63) (hb : b.toNat < 2) :
  value (feed x b) (feed y (getBit x)) (feed z (getBit y))=2 * value x y z + b.toNat:=by
 have hx:=x.isLt
 have hy:=y.isLt
 unfold value
 rw [feed_nat _ _ hb,feed_nat _ _ (getBit_small x),feed_nat _ _ (getBit_small y),
  getBit_nat,getBit_nat,Nat.mod_eq_of_lt hz]
 omega
theorem shift_field (x y z w : Word) (hr : value x y z < Flow.prime) :
  let v:=value (feed x (getBit w)) (feed y (getBit x)) (feed z (getBit y))
  v=2*value x y z + w.toNat / 2^63∧v < 2*Flow.prime:=by
 have st : z.toNat < 2^63:=by
  unfold value at hr
  have h:=field_bound.2.1
  omega
 have hb:=getBit_small w
 dsimp only
 rw [shift_value _ _ _ _ st hb,getBit_nat]
 rw [getBit_nat] at hb
 exact ⟨rfl,by omega⟩
def takeHi (x : Word) : Word:=(if x.ult 1 then (1 : Word) else 0) ||| high
def debit (x m : Word) : Word:=if x.ult m then 1 else 0
theorem takeHi_nat (x : Word) :
   (takeHi x).toNat=high.toNat + (if x.toNat=0 then 1 else 0):=by
 simp only [takeHi,BitVec.ult_iff_toNat_lt,show (1 : Word).toNat=1 by rfl]
 by_cases h : x.toNat=0
 · rw [h,if_pos (by decide),if_pos rfl]; decide +kernel
 · rw [if_neg (by omega),if_neg h]; decide +kernel
theorem sub_nat (x y : Word) :
   (x-y).toNat + y.toNat=x.toNat + 2^64 * (debit x y).toNat:=by
 have hx:=x.isLt
 have hy:=y.isLt
 rw [BitVec.toNat_sub]
 simp only [debit,BitVec.ult_iff_toNat_lt]
 split <;> simp only [show (1 : Word).toNat = 1 by rfl, show (0 : Word).toNat = 0 by rfl] <;>
   omega
theorem lo_sub (x : Word) :
  (x + 0xffffffffffffffff#64).toNat + 1=x.toNat + 2^64 * (if x.toNat=0 then 1 else 0):=by
 have hx:=x.isLt
 rw [BitVec.toNat_add]
 change (x.toNat + 0xffffffffffffffff) % 2^64 + 1=_
 split <;> omega
theorem debit_bit (x y : Word) : (debit x y).toNat ≤ 1:=by
 unfold debit
 split <;> decide
theorem subtract_value (x y z : Word) (lo : Flow.prime ≤ value x y z) :
  value (x + 0xffffffffffffffff#64) (y - takeHi x) (~~~(debit y (takeHi x)) + z)
   + Flow.prime=value x y z:=by
 have hx:=lo_sub x
 have hy:=sub_nat y (takeHi x)
 rw [takeHi_nat] at hy
 have sx:=(x + 0xffffffffffffffff#64).isLt
 have sy:=(y - takeHi x).isLt
 have sz:=z.isLt
 have hh:=debit_bit y (takeHi x)
 have hp:=field_bound.2.2
 unfold value at lo ⊢
 rw [BitVec.toNat_add _ z,BitVec.toNat_not]
 omega
end A156.KG
end
section
namespace A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
inductive Site | key | scan deriving DecidableEq
def Site.image : Site→ Image
 | .key=>keygenImage
 | .scan=>scanImage
def Site.addr (z : Site) (k : Nat) : Word :=
 BitVec.ofNat 64 (k + match z with | .key=>0 | .scan=>24584)
def Site.pc (z : Site) (k : Nat) (s : MachineState) : Prop:=s.pc=z.addr k
def Site.chunk (z : Site) (k n : Nat) : List (BitVec 32) :=
 (z.image.code.drop (((z.addr k).toNat-4096)/4)).take n
def Site.hiReg : Site→ Reg | .key => .x17 | .scan => .x15
def Site.oneReg : Site→ Reg | .key => .x26 | .scan => .x27
def Site.wordReg : Site→ Reg | .key => .x30 | .scan => .x29
def Site.baseReg : Site→ Reg | .key => .x29 | .scan => .x30
def Site.pitchReg : Site→ Reg | .key => .x19 | .scan => .x20
def Site.coeffReg : Site→ Reg | .key => .x20 | .scan => .x21
theorem Site.loc (z : Site) (k n : Nat) (lo : 4096 ≤ k) (hi : k + 4*n ≤ 10000)
  (al : k % 4=0) :
  CodeAt z.image (z.addr k) (z.chunk k n):=by
 have a : 4096 ≤ (z.addr k).toNat∧(z.addr k).toNat % 4=0 ∧
   (z.addr k).toNat + 4*n < 2^64:=by
  cases z <;> simp only [addr,BitVec.toNat_ofNat] <;> omega
 refine ⟨a.1,a.2.1,?_,List.take_prefix ..⟩
 exact Nat.lt_of_le_of_lt (Nat.add_le_add_left
  (Nat.mul_le_mul_left _ (List.length_take_le n _)) _) a.2.2
def evalAt (z : Site) (k n : Nat) : Option Result :=
 symRun {} (z.chunk k n) (z.addr k) n
theorem run_at {z : Site} {k n : Nat} {r : Result}
    (e : evalAt z k n=some r) (lo : 4096 ≤ k) (hi : k + 4*n ≤ 10000)
    (al : k % 4=0) (s : MachineState) (pc : z.pc k s) (ok : r.obligs s) :
    Steps z.image s r.steps r.cycles (r.toState s) :=
  symRun_sound e (z.loc k n lo hi al) _ pc ok
end A156.KG
end
section
namespace A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
def RegsPreserved (clobbered : List Reg) (s t : MachineState) : Prop :=
 ∀ r : Reg,r ∉ clobbered→ t.getReg r=s.getReg r
theorem RegsPreserved.refl (clob : List Reg) (s : MachineState) : RegsPreserved clob s s:=fun _ _=>rfl
theorem RegsPreserved.trans {c₁ c₂ c : List Reg} {s t u : MachineState}
    (h₁ : RegsPreserved c₁ s t) (h₂ : RegsPreserved c₂ t u)
    (hc₁ : ∀ r ∈ c₁,r ∈ c) (hc₂ : ∀ r ∈ c₂,r ∈ c) : RegsPreserved c s u:=fun r hr =>
  (h₂ r (fun hm=>hr (hc₂ r hm))).trans (h₁ r (fun hm=>hr (hc₁ r hm)))
theorem RegsPreserved.mono {c₁ c₂ : List Reg} {s t : MachineState}
    (h : RegsPreserved c₁ s t) (hsub : ∀ r ∈ c₁,r ∈ c₂) : RegsPreserved c₂ s t :=
  fun r hr=>h r (fun hm=>hr (hsub r hm))
private def allNonZeroRegs : List Reg :=
 [.x1,.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,
  .x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31]
private theorem mem_allNonZeroRegs {r : Reg} (h : r ≠ .x0) : r ∈ allNonZeroRegs:=by
  cases r <;> first | exact absurd rfl h | decide
def regFilePreserved (clob : List Reg) (rf : RegFile) : Bool :=
 allNonZeroRegs.all fun r=>decide (r ∈ clob) || E.beq (rf.get r) (.reg r)
theorem SymState.regsPreserved {clob : List Reg} {st : SymState}
    (h : regFilePreserved clob st.regs=true) (s : MachineState) (pc : Word) :
    RegsPreserved clob s (st.toState s pc):=by
  intro r hr
  by_cases h0 : r = .x0
  · subst h0; simp [MachineState.getReg]
  · have hall:=(List.all_eq_true.mp h) r (mem_allNonZeroRegs h0)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at hall
    rcases hall with hin | heq
    · exact absurd hin hr
    · rw [SymState.toState_getReg,E.beq_eq heq]; rfl
def Site.tmp : Site→ Reg | .key => .x15 | .scan => .x17
def Site.shift (z : Site) : List Reg:=[.x6,.x9,.x13,.x14,z.tmp]
def Site.bit (z : Site) : List Reg:=[.x8,.x31,z.wordReg] ++ z.shift
structure Motion (z : Site) (regs : List Reg) (s t : MachineState) (n : Nat) : Prop where
 run : Steps z.image s n n t
 keep : RegsPreserved regs s t
 mem : ∀ a : Word,t.getMem a=s.getMem a
theorem Motion.trans {z : Site} {rs : List Reg} {s t u : MachineState} {n m : Nat}
    (a : Motion z rs s t n) (b : Motion z rs t u m) : Motion z rs s u (n+m) :=
  ⟨a.run.trans b.run,fun r hr=>(b.keep r hr).trans (a.keep r hr),
    fun addr=>(b.mem addr).trans (a.mem addr)⟩
theorem Motion.widen {z : Site} {rs rs' : List Reg} {s t : MachineState} {n : Nat}
    (a : Motion z rs s t n) (ok : ∀ r ∈ rs, r ∈ rs') : Motion z rs' s t n :=
  ⟨a.run,a.keep.mono ok,a.mem⟩
theorem motion_at {z : Site} {k n : Nat} {r : Result} {rs : List Reg}
    (e : evalAt z k n=some r) (lo : 4096 ≤ k) (hi : k + 4*n ≤ 10000)
    (al : k % 4=0) (s : MachineState) (pc : z.pc k s) (ok : r.obligs s)
    (steps : r.steps=n) (cycles : r.cycles=n)
    (keep : regFilePreserved rs r.st.regs=true) (mem : r.st.mem=[]) :
    Motion z rs s (r.toState s) n :=
  ⟨(run_at e lo hi al s pc ok).of_eq steps cycles,
    SymState.regsPreserved keep s _,fun a=>by rw [Result.toState_getMem,mem];rfl⟩
def XX (z : Site) (s : MachineState):=feed (s.getReg .x13) (getBit (s.getReg z.wordReg))
def YY (s : MachineState):=feed (s.getReg .x14) (getBit (s.getReg .x13))
def ZZ (s : MachineState):=feed (s.getReg .x6) (getBit (s.getReg .x14))
def Site.m (z : Site) (s : MachineState) : Word:=s.getReg z.hiReg
def Site.unit (z : Site) (s : MachineState) : Word:=s.getReg z.oneReg
def adjust (lo m : Word):=(if lo.ult 1 then (1:Word) else 0) ||| m
structure Diff (t : MachineState) (lo hi top m : Word) : Prop where
 x : t.getReg .x13=lo + 0xffffffffffffffff#64
 y : t.getReg .x14=hi - adjust lo m
 z : t.getReg .x6 = ~~~(debit hi (adjust lo m)) + top
 b : t.getReg .x9=1
structure Unchanged (t : MachineState) (lo hi top b : Word) : Prop where
 x : t.getReg .x13=lo
 y : t.getReg .x14=hi
 z : t.getReg .x6=top
 bit : t.getReg .x9=b
end A156.KG
end
section
namespace A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
attribute [local irreducible] keygenImage scanImage
shrincs_block key4844:=evalAt .key 4844 10
shrincs_block scn4844:=evalAt .scan 4844 10
def st4844 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key4844.res.toState s
 | .scan=>scn4844.res.toState s
theorem run4844 {z : Site} {s : MachineState} (pc : z.pc 4844 s) :
    Motion z z.shift s (st4844 z s) 10:=by
  cases z
  · exact motion_at key4844 (by decide) (by decide) (by decide) s pc trivial rfl rfl rfl rfl
  · exact motion_at scn4844 (by decide) (by decide) (by decide) s pc trivial rfl rfl rfl rfl
shrincs_block key4884:=evalAt .key 4884 1
shrincs_block scn4884:=evalAt .scan 4884 1
def st4884 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key4884.res.toState s
 | .scan=>scn4884.res.toState s
theorem run4884 {z : Site} {s : MachineState} (pc : z.pc 4884 s) :
    Motion z z.shift s (st4884 z s) 1:=by
  cases z
  · exact motion_at key4884 (by decide) (by decide) (by decide) s pc trivial rfl rfl rfl rfl
  · exact motion_at scn4884 (by decide) (by decide) (by decide) s pc trivial rfl rfl rfl rfl
shrincs_block key4888:=evalAt .key 4888 2
shrincs_block scn4888:=evalAt .scan 4888 2
def st4888 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key4888.res.toState s
 | .scan=>scn4888.res.toState s
theorem run4888 {z : Site} {s : MachineState} (pc : z.pc 4888 s) :
    Motion z z.shift s (st4888 z s) 2:=by
  cases z
  · exact motion_at key4888 (by decide) (by decide) (by decide) s pc trivial rfl rfl rfl rfl
  · exact motion_at scn4888 (by decide) (by decide) (by decide) s pc trivial rfl rfl rfl rfl
shrincs_block key4896:=evalAt .key 4896 2
shrincs_block scn4896:=evalAt .scan 4896 2
def st4896 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key4896.res.toState s
 | .scan=>scn4896.res.toState s
theorem run4896 {z : Site} {s : MachineState} (pc : z.pc 4896 s) :
    Motion z z.shift s (st4896 z s) 2:=by
  cases z
  · exact motion_at key4896 (by decide) (by decide) (by decide) s pc trivial rfl rfl rfl rfl
  · exact motion_at scn4896 (by decide) (by decide) (by decide) s pc trivial rfl rfl rfl rfl
shrincs_block key4904:=evalAt .key 4904 2
shrincs_block scn4904:=evalAt .scan 4904 2
def st4904 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key4904.res.toState s
 | .scan=>scn4904.res.toState s
theorem run4904 {z : Site} {s : MachineState} (pc : z.pc 4904 s) :
    Motion z z.shift s (st4904 z s) 2:=by
  cases z
  · exact motion_at key4904 (by decide) (by decide) (by decide) s pc trivial rfl rfl rfl rfl
  · exact motion_at scn4904 (by decide) (by decide) (by decide) s pc trivial rfl rfl rfl rfl
shrincs_block key4912:=evalAt .key 4912 1
shrincs_block scn4912:=evalAt .scan 4912 1
def st4912 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key4912.res.toState s
 | .scan=>scn4912.res.toState s
theorem run4912 {z : Site} {s : MachineState} (pc : z.pc 4912 s) :
    Motion z z.shift s (st4912 z s) 1:=by
  cases z
  · exact motion_at key4912 (by decide) (by decide) (by decide) s pc trivial rfl rfl rfl rfl
  · exact motion_at scn4912 (by decide) (by decide) (by decide) s pc trivial rfl rfl rfl rfl
shrincs_block key4916:=evalAt .key 4916 2
shrincs_block scn4916:=evalAt .scan 4916 2
def st4916 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key4916.res.toState s
 | .scan=>scn4916.res.toState s
theorem run4916 {z : Site} {s : MachineState} (pc : z.pc 4916 s) :
    Motion z z.shift s (st4916 z s) 2:=by
  cases z
  · exact motion_at key4916 (by decide) (by decide) (by decide) s pc trivial rfl rfl rfl rfl
  · exact motion_at scn4916 (by decide) (by decide) (by decide) s pc trivial rfl rfl rfl rfl
shrincs_block key4924:=evalAt .key 4924 3
shrincs_block scn4924:=evalAt .scan 4924 3
def st4924 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key4924.res.toState s
 | .scan=>scn4924.res.toState s
theorem run4924 {z : Site} {s : MachineState} (pc : z.pc 4924 s) :
    Motion z z.shift s (st4924 z s) 3:=by
  cases z
  · exact motion_at key4924 (by decide) (by decide) (by decide) s pc trivial rfl rfl rfl rfl
  · exact motion_at scn4924 (by decide) (by decide) (by decide) s pc trivial rfl rfl rfl rfl
shrincs_block key4792:=evalAt .key 4792 8
shrincs_block scn4792:=evalAt .scan 4792 8
def st4792 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key4792.res.toState s
 | .scan=>scn4792.res.toState s
theorem run4792 {z : Site} {s : MachineState} (pc : z.pc 4792 s) :
    Motion z z.shift s (st4792 z s) 8:=by
  cases z
  · exact motion_at key4792 (by decide) (by decide) (by decide) s pc trivial rfl rfl rfl rfl
  · exact motion_at scn4792 (by decide) (by decide) (by decide) s pc trivial rfl rfl rfl rfl
shrincs_block key4824:=evalAt .key 4824 5
shrincs_block scn4824:=evalAt .scan 4824 5
def st4824 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key4824.res.toState s
 | .scan=>scn4824.res.toState s
theorem run4824 {z : Site} {s : MachineState} (pc : z.pc 4824 s) :
    Motion z z.bit s (st4824 z s) 5:=by
  cases z
  · exact motion_at key4824 (by decide) (by decide) (by decide) s pc trivial rfl rfl rfl rfl
  · exact motion_at scn4824 (by decide) (by decide) (by decide) s pc trivial rfl rfl rfl rfl
end A156.KG
end
section
namespace A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
attribute [local irreducible] keygenImage scanImage
theorem leg_zero {z : Site} {s : MachineState} (pc0 : z.pc 4844 s)
    (h1 : (ZZ s == 0)=true) :
    ∃ t,Motion z z.shift s t 12∧z.pc 4824 t ∧
    Unchanged t (XX z s) (YY s) (ZZ s) (ZZ s):=by
  let t1:=st4844 z s
  have pc1 : z.pc 4904 t1:=by
    have eq : t1.pc=if ZZ s == 0 then z.addr 4904 else z.addr 4884:=by
      cases z <;> rfl
    rw [if_pos h1] at eq
    exact eq
  let t2:=st4904 z t1
  refine ⟨t2,(run4844 pc0).trans (run4904 pc1),?_,?_⟩
  · cases z <;> rfl
  · constructor <;> cases z <;> rfl
theorem leg_lower {z : Site} {s : MachineState} (pc0 : z.pc 4844 s)
    (h1 : ¬ (ZZ s == 0)=true)
    (h2 : ¬ (ZZ s != z.unit s)=true)
    (h3 : ¬ (!(YY s).ult (z.m s))=true) :
    ∃ t,Motion z z.shift s t 15∧z.pc 4824 t ∧
    Unchanged t (XX z s) (YY s) 1 0:=by
  let t1:=st4844 z s
  have pc1 : z.pc 4884 t1:=by
    have eq : t1.pc=if ZZ s == 0 then z.addr 4904 else z.addr 4884:=by
      cases z <;> rfl
    rw [if_neg h1] at eq
    exact eq
  let t2:=st4884 z t1
  have pc2 : z.pc 4888 t2:=by
    have eq : t2.pc=if ZZ s != z.unit s then z.addr 4792 else z.addr 4888:=by
      cases z <;> rfl
    rw [if_neg h2] at eq
    exact eq
  let t3:=st4888 z t2
  have pc3 : z.pc 4896 t3:=by
    have eq : t3.pc=if !(YY s).ult (z.m s) then z.addr 4912 else z.addr 4896:=by
      cases z <;> rfl
    rw [if_neg h3] at eq
    exact eq
  let t4:=st4896 z t3
  refine ⟨t4,(((run4844 pc0).trans (run4884 pc1)).trans (run4888 pc2)).trans (run4896 pc3),?_,?_⟩
  · cases z <;> rfl
  · constructor <;> cases z <;> rfl
theorem leg_equal {z : Site} {s : MachineState} (pc0 : z.pc 4844 s)
    (h1 : ¬ (ZZ s == 0)=true)
    (h2 : ¬ (ZZ s != z.unit s)=true)
    (h3 : (!(YY s).ult (z.m s))=true)
    (h4 : ¬ (YY s != z.m s)=true)
    (h5 : ¬ (XX z s != 0)=true) :
    ∃ t,Motion z z.shift s t 19∧z.pc 4824 t ∧
    Unchanged t (XX z s) (z.m s) 1 0:=by
  let t1:=st4844 z s
  have pc1 : z.pc 4884 t1:=by
    have eq : t1.pc=if ZZ s == 0 then z.addr 4904 else z.addr 4884:=by
      cases z <;> rfl
    rw [if_neg h1] at eq
    exact eq
  let t2:=st4884 z t1
  have pc2 : z.pc 4888 t2:=by
    have eq : t2.pc=if ZZ s != z.unit s then z.addr 4792 else z.addr 4888:=by
      cases z <;> rfl
    rw [if_neg h2] at eq
    exact eq
  let t3:=st4888 z t2
  have pc3 : z.pc 4912 t3:=by
    have eq : t3.pc=if !(YY s).ult (z.m s) then z.addr 4912 else z.addr 4896:=by
      cases z <;> rfl
    rw [if_pos h3] at eq
    exact eq
  let t4:=st4912 z t3
  have pc4 : z.pc 4916 t4:=by
    have eq : t4.pc=if YY s != z.m s then z.addr 4792 else z.addr 4916:=by
      cases z <;> rfl
    rw [if_neg h4] at eq
    exact eq
  let t5:=st4916 z t4
  have pc5 : z.pc 4924 t5:=by
    have eq : t5.pc=if XX z s != 0 then z.addr 4792 else z.addr 4924:=by
      cases z <;> rfl
    rw [if_neg h5] at eq
    exact eq
  let t6:=st4924 z t5
  refine ⟨t6,(((((run4844 pc0).trans (run4884 pc1)).trans (run4888 pc2)).trans (run4912 pc3)).trans (run4916 pc4)).trans (run4924 pc5),?_,?_⟩
  · cases z <;> rfl
  · constructor <;> cases z <;> rfl
theorem leg_above {z : Site} {s : MachineState} (pc0 : z.pc 4844 s)
    (h1 : ¬ (ZZ s == 0)=true)
    (h2 : (ZZ s != z.unit s)=true) :
    ∃ t,Motion z z.shift s t 19∧z.pc 4824 t ∧
    Diff t (XX z s) (YY s) (ZZ s) (z.m s):=by
  let t1:=st4844 z s
  have pc1 : z.pc 4884 t1:=by
    have eq : t1.pc=if ZZ s == 0 then z.addr 4904 else z.addr 4884:=by
      cases z <;> rfl
    rw [if_neg h1] at eq
    exact eq
  let t2:=st4884 z t1
  have pc2 : z.pc 4792 t2:=by
    have eq : t2.pc=if ZZ s != z.unit s then z.addr 4792 else z.addr 4888:=by
      cases z <;> rfl
    rw [if_pos h2] at eq
    exact eq
  let t3:=st4792 z t2
  refine ⟨t3,((run4844 pc0).trans (run4884 pc1)).trans (run4792 pc2),?_,?_⟩
  · cases z <;> rfl
  · constructor
    · cases z <;> rfl
    · cases z <;> rfl
    · rw [← BitVec.xor_allOnes]; cases z <;> rfl
    · cases z <;> rfl
theorem leg_upper {z : Site} {s : MachineState} (pc0 : z.pc 4844 s)
    (h1 : ¬ (ZZ s == 0)=true)
    (h2 : ¬ (ZZ s != z.unit s)=true)
    (h3 : (!(YY s).ult (z.m s))=true)
    (h4 : (YY s != z.m s)=true) :
    ∃ t,Motion z z.shift s t 22∧z.pc 4824 t ∧
    Diff t (XX z s) (YY s) (ZZ s) (z.m s):=by
  let t1:=st4844 z s
  have pc1 : z.pc 4884 t1:=by
    have eq : t1.pc=if ZZ s == 0 then z.addr 4904 else z.addr 4884:=by
      cases z <;> rfl
    rw [if_neg h1] at eq
    exact eq
  let t2:=st4884 z t1
  have pc2 : z.pc 4888 t2:=by
    have eq : t2.pc=if ZZ s != z.unit s then z.addr 4792 else z.addr 4888:=by
      cases z <;> rfl
    rw [if_neg h2] at eq
    exact eq
  let t3:=st4888 z t2
  have pc3 : z.pc 4912 t3:=by
    have eq : t3.pc=if !(YY s).ult (z.m s) then z.addr 4912 else z.addr 4896:=by
      cases z <;> rfl
    rw [if_pos h3] at eq
    exact eq
  let t4:=st4912 z t3
  have pc4 : z.pc 4792 t4:=by
    have eq : t4.pc=if YY s != z.m s then z.addr 4792 else z.addr 4916:=by
      cases z <;> rfl
    rw [if_pos h4] at eq
    exact eq
  let t5:=st4792 z t4
  refine ⟨t5,((((run4844 pc0).trans (run4884 pc1)).trans (run4888 pc2)).trans (run4912 pc3)).trans (run4792 pc4),?_,?_⟩
  · cases z <;> rfl
  · constructor
    · cases z <;> rfl
    · cases z <;> rfl
    · rw [← BitVec.xor_allOnes]; cases z <;> rfl
    · cases z <;> rfl
theorem leg_carry {z : Site} {s : MachineState} (pc0 : z.pc 4844 s)
    (h1 : ¬ (ZZ s == 0)=true)
    (h2 : ¬ (ZZ s != z.unit s)=true)
    (h3 : (!(YY s).ult (z.m s))=true)
    (h4 : ¬ (YY s != z.m s)=true)
    (h5 : (XX z s != 0)=true) :
    ∃ t,Motion z z.shift s t 24∧z.pc 4824 t ∧
    Diff t (XX z s) (z.m s) (ZZ s) (z.m s):=by
  let t1:=st4844 z s
  have pc1 : z.pc 4884 t1:=by
    have eq : t1.pc=if ZZ s == 0 then z.addr 4904 else z.addr 4884:=by
      cases z <;> rfl
    rw [if_neg h1] at eq
    exact eq
  let t2:=st4884 z t1
  have pc2 : z.pc 4888 t2:=by
    have eq : t2.pc=if ZZ s != z.unit s then z.addr 4792 else z.addr 4888:=by
      cases z <;> rfl
    rw [if_neg h2] at eq
    exact eq
  let t3:=st4888 z t2
  have pc3 : z.pc 4912 t3:=by
    have eq : t3.pc=if !(YY s).ult (z.m s) then z.addr 4912 else z.addr 4896:=by
      cases z <;> rfl
    rw [if_pos h3] at eq
    exact eq
  let t4:=st4912 z t3
  have pc4 : z.pc 4916 t4:=by
    have eq : t4.pc=if YY s != z.m s then z.addr 4792 else z.addr 4916:=by
      cases z <;> rfl
    rw [if_neg h4] at eq
    exact eq
  let t5:=st4916 z t4
  have pc5 : z.pc 4792 t5:=by
    have eq : t5.pc=if XX z s != 0 then z.addr 4792 else z.addr 4924:=by
      cases z <;> rfl
    rw [if_pos h5] at eq
    exact eq
  let t6:=st4792 z t5
  refine ⟨t6,(((((run4844 pc0).trans (run4884 pc1)).trans (run4888 pc2)).trans (run4912 pc3)).trans (run4916 pc4)).trans (run4792 pc5),?_,?_⟩
  · cases z <;> rfl
  · constructor
    · cases z <;> rfl
    · cases z <;> rfl
    · rw [← BitVec.xor_allOnes]; cases z <;> rfl
    · cases z <;> rfl
end A156.KG
end
section
namespace A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
attribute [local irreducible] keygenImage scanImage
def remNat (s : MachineState):=value (s.getReg .x13) (s.getReg .x14) (s.getReg .x6)
def raw (z : Site) (s : MachineState):=value (XX z s) (YY s) (ZZ s)
structure Reduced (t : MachineState) (v : Nat) : Prop where
 digit : (t.getReg .x9).toNat < 2
 rem : remNat t < Flow.prime
 account : remNat t + (t.getReg .x9).toNat * Flow.prime=v
theorem Diff.done {s : MachineState} {x y a : Word}
    (d : Diff s x y a high) (lo : Flow.prime ≤ value x y a)
    (hi : value x y a < 2*Flow.prime) : Reduced s (value x y a):=by
  have hh : remNat s + Flow.prime=value x y a:=by
    rw [remNat,d.x,d.y,d.z]
    exact subtract_value _ _ _ lo
  refine ⟨by rw [d.b]; decide,by omega,?_⟩
  rw [d.b,show (1 : Word).toNat=1 by rfl,Nat.one_mul]
  exact hh
theorem Unchanged.done {s : MachineState} {x y a : Word}
    (d : Unchanged s x y a 0) (hi : value x y a < Flow.prime) : Reduced s (value x y a):=by
  have hh : remNat s=value x y a:=by rw [remNat,d.x,d.y,d.z]
  refine ⟨by rw [d.bit]; decide,hh.trans_lt hi,?_⟩
  rw [d.bit,show (0 : Word).toNat=0 by rfl,Nat.zero_mul,Nat.add_zero,hh]
theorem raw_small {z : Site} {s : MachineState} (hr : remNat s < Flow.prime) :
    raw z s=2 * remNat s + (s.getReg z.wordReg).toNat / 2^63 ∧
    raw z s < 2 * Flow.prime :=
  shift_field _ _ _ _ hr
theorem less_zero (x y : Word) : value x y 0 < Flow.prime:=by
 have hx:=x.isLt
 have hy:=y.isLt
 have hh:=field_bound.1
 unfold value
 rw [show (0 : Word).toNat=0 by rfl]
 omega
theorem larger_top (x y z : Word) (h0 : z ≠ 0) (h1 : z ≠ 1) : Flow.prime ≤ value x y z:=by
 have hz : 2 ≤ z.toNat:=by
  have g0 : z.toNat ≠ 0:=fun e=>h0 (BitVec.eq_of_toNat_eq e)
  have g1 : z.toNat ≠ 1:=fun e=>h1 (BitVec.eq_of_toNat_eq e)
  omega
 have hx:=field_bound.2.1
 unfold value
 omega
theorem less_one (x y : Word) (h : y.toNat < high.toNat) : value x y 1 < Flow.prime:=by
 have hx:=x.isLt
 have hp:=field_bound.2.2
 unfold value
 rw [show (1 : Word).toNat=1 by rfl]
 omega
theorem larger_mid (x y : Word) (h : high.toNat ≤ y.toNat) (ne : y ≠ high) :
  Flow.prime ≤ value x y 1:=by
 have hy : y.toNat ≠ high.toNat:=fun e=>ne (BitVec.eq_of_toNat_eq e)
 have hp:=field_bound.2.2
 unfold value
 rw [show (1 : Word).toNat=1 by rfl]
 omega
theorem carry_lo (x : Word) (ne : x ≠ 0) : Flow.prime ≤ value x high 1:=by
 have hx : x.toNat ≠ 0:=fun e=>ne (BitVec.eq_of_toNat_eq e)
 have hp:=field_bound.2.2
 unfold value
 rw [show (1 : Word).toNat=1 by rfl]
 omega
theorem reduce_bit {z : Site} {s : MachineState} (pc : z.pc 4844 s)
    (m : z.m s=high) (one : z.unit s=1) (hr : remNat s < Flow.prime) :
    ∃ t n,n ≤ 24∧Motion z z.shift s t n∧z.pc 4824 t∧Reduced t (raw z s):=by
  have hi:=(raw_small (z:=z) hr).2
  unfold raw at hi ⊢
  by_cases h0 : ZZ s=0
  · obtain ⟨t,run,loc,d⟩ := leg_zero pc (by simp [h0])
    rw [h0] at d ⊢
    exact ⟨t,_,by decide,run,loc,d.done (less_zero ..)⟩
  have g1 : ¬ (ZZ s == 0)=true:=by simpa using h0
  by_cases h1 : ZZ s=1
  swap
  · obtain ⟨t,run,loc,d⟩ := leg_above pc g1 (by simpa [one] using h1)
    rw [m] at d
    exact ⟨t,_,by decide,run,loc,d.done (larger_top _ _ _ h0 h1) hi⟩
  have g2 : ¬ (ZZ s != z.unit s)=true:=by simp [one,h1]
  rw [h1] at hi ⊢
  by_cases h2 : (YY s).toNat < high.toNat
  · obtain ⟨t,run,loc,d⟩ := leg_lower pc g1 g2 (by simp [m,BitVec.ult_eq_decide,h2])
    exact ⟨t,_,by decide,run,loc,d.done (less_one _ _ h2)⟩
  have g3 : (!(YY s).ult (z.m s))=true:=by simp [m,BitVec.ult_eq_decide,h2]
  by_cases hy : YY s=high
  swap
  · obtain ⟨t,run,loc,d⟩ := leg_upper pc g1 g2 g3 (by simpa [m] using hy)
    rw [h1,m] at d
    exact ⟨t,_,by decide,run,loc,d.done (larger_mid _ _ (by omega) hy) hi⟩
  have g4 : ¬ (YY s != z.m s)=true:=by simp [m,hy]
  rw [hy] at hi ⊢
  by_cases hx : XX z s=0
  · obtain ⟨t,run,loc,d⟩ := leg_equal pc g1 g2 g3 g4 (by simp [hx])
    rw [m,hx] at d
    rw [hx]
    exact ⟨t,_,by decide,run,loc,d.done (by decide +kernel)⟩
  · obtain ⟨t,run,loc,d⟩ := leg_carry pc g1 g2 g3 g4 (by simpa using hx)
    rw [h1,m] at d
    exact ⟨t,_,by decide,run,loc,d.done (carry_lo _ hx) hi⟩
end A156.KG
end
section
namespace A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
attribute [local irreducible] keygenImage scanImage
def ctr (n : Nat) : Word:=BitVec.ofNat 64 (2^64 - n)
def inc (w : Word) :=
 (wordResult .add (w.truncate 32) 1).signExtend 64
theorem inc_eq (k : Nat) (hk : k < 64) :
  inc (ctr (k+1))=ctr k∧((ctr k == 0)=true ↔ k=0):=by
 have hh : ∀ x : Fin 64,inc (ctr (x.val+1))=ctr x.val ∧
   ((ctr x.val == 0)=true ↔ x.val=0):=by decide +kernel
 exact hh ⟨k,hk⟩
def count (s : MachineState):=(s.getReg .x31).toNat
def total (s : MachineState):=remNat s + count s * Flow.prime
def remainingPC (k : Nat):=if k=0 then 4756 else 4844
structure Iter (z : Site) (s : MachineState) (k : Nat) : Prop where
 pc : z.pc (remainingPC k) s
 cnt : s.getReg .x8=ctr k
 bound : count s < 2^(64-k)
 rem : remNat s < Flow.prime
 one : z.unit s=1
 highOK : z.m s=high
theorem expand_q (q b : Word) {k : Nat} (hk : k < 64)
    (hq : q.toNat < 2^(64-(k+1))) (hb : b.toNat < 2) :
    (b ||| (q <<< (1:Nat))).toNat=2*q.toNat+b.toNat ∧
    (b ||| (q <<< (1:Nat))).toNat < 2^(64-k):=by
  have hq' := lt_of_lt_of_le hq (Nat.pow_le_pow_right (by decide : 0 < 2) (show 64-(k+1) ≤ 63 by omega))
  rw [BitVec.or_comm,show (q <<< (1:Nat) ||| b)=feed q b from rfl,feed_nat q b hb,Nat.mod_eq_of_lt hq']
  rw [show 64-k=64-(k+1)+1 by omega,Nat.pow_succ]
  exact ⟨rfl,by omega⟩
theorem tick {z : Site} {s : MachineState} {k : Nat}
    (hk : k < 64) (start : Iter z s (k+1)) :
    ∃ t n,n ≤ 29∧Motion z z.bit s t n∧Iter z t k ∧
      total t=2*total s + (s.getReg z.wordReg).toNat / 2^63 ∧
      t.getReg z.wordReg=s.getReg z.wordReg <<< (1:Nat):=by
  have p : z.pc 4844 s:=start.pc
  obtain ⟨u,l,lim,run,go,d⟩:=reduce_bit p start.highOK start.one start.rem
  let t:=st4824 z u
  have r : Motion z z.bit s t (l+5) :=
    (run.widen (rs':=z.bit) (fun _ h=>List.mem_append_right _ h)).trans (run4824 go)
  have c8 : u.getReg .x8=ctr (k+1) :=
    (run.keep _ (by cases z <;> decide)).trans start.cnt
  have c31 : u.getReg .x31=s.getReg .x31:=run.keep _ (by cases z <;> decide)
  have src : u.getReg z.wordReg=s.getReg z.wordReg:=run.keep _ (by cases z <;> decide)
  have get8 : t.getReg .x8=inc (u.getReg .x8):=by cases z <;> rfl
  have get31 : t.getReg .x31=u.getReg .x9 ||| (u.getReg .x31 <<< (1:Nat)):=by
    cases z <;> rfl
  have getRem : remNat t=remNat u:=by cases z <;> rfl
  have wherePC : t.pc =
      if inc (u.getReg .x8) == 0 then z.addr 4756 else z.addr 4844:=by cases z <;> rfl
  rw [c8,(inc_eq k hk).1] at get8 wherePC
  rw [c31] at get31
  have loc : z.pc (remainingPC k) t:=by
    unfold Site.pc remainingPC
    rw [wherePC]
    by_cases e : k=0
    · rw [if_pos ((inc_eq k hk).2.mpr e),if_pos e]
    · rw [if_neg (fun h=>e ((inc_eq k hk).2.mp h)),if_neg e]
  have g : count t=2*count s+(u.getReg .x9).toNat∧count t < 2^(64-k):=by
    unfold count
    rw [get31]
    exact expand_q _ _ hk start.bound d.digit
  have one : z.unit t=1:=(r.keep z.oneReg (by cases z <;> decide)).trans start.one
  have const : z.m t=high:=(r.keep z.hiReg (by cases z <;> decide)).trans start.highOK
  refine ⟨t,l+5,by omega,r,⟨loc,get8,g.2,getRem.trans_lt d.rem,one,const⟩,?_,?_⟩
  · unfold total
    rw [getRem,g.1,Nat.add_mul,Nat.mul_assoc]
    have eq:=d.account.trans (raw_small (z:=z) start.rem).1
    omega
  · rw [← src]
    cases z <;> rfl
end A156.KG
end
section
namespace A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
attribute [local irreducible] keygenImage scanImage
theorem feed_tail (x : Word) (k : Nat) (hk : k < 64) :
   x.toNat / 2^(64-(k+1)) =
     ((x <<< (1:Nat)).toNat / 2^(64-k)) + x.toNat / 2^63 * 2^k:=by
 have h : (x <<< (1:Nat)).toNat=(x.toNat % 2^63) * 2:=by
   rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
   exact Nat.mul_mod_mul_right 2 x.toNat (2^63)
 have eq : x.toNat=x.toNat % 2^63 + x.toNat / 2^63 * 2^k * 2^(64-(k+1)):=by
   rw [Nat.mul_assoc,← Nat.pow_add,show k+(64-(k+1))=63 by omega,Nat.add_comm]
   exact (Nat.div_add_mod' _ _).symm
 rw [h,show 64-k=64-(k+1)+1 by omega,Nat.pow_succ 2 (64-(k+1)),Nat.mul_div_mul_right _ _ (by decide)]
 exact (congrArg (· / 2^(64-(k+1))) eq).trans
   (Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)))
def remain (z : Site) (s : MachineState) (k : Nat) :=
 total s * 2^k + (s.getReg z.wordReg).toNat / 2^(64-k)
theorem word_loop {z : Site} {s : MachineState} {k : Nat}
    (hk : k ≤ 64) (start : Iter z s k) :
    ∃ t n,n ≤ 29*k∧Motion z z.bit s t n∧Iter z t 0∧total t=remain z s k:=by
  induction k generalizing s with
  | zero =>
    refine ⟨s,0,by decide,⟨Steps.refl s,RegsPreserved.refl _ _,fun _=>rfl⟩,start,?_⟩
    unfold remain
    rw [Nat.pow_zero,Nat.mul_one,Nat.sub_zero,Nat.div_eq_of_lt (s.getReg z.wordReg).isLt,
      Nat.add_zero]
  | succ k ih =>
    obtain ⟨u,n,lim,run,live,step,src⟩:=tick hk start
    obtain ⟨t,m,le,tail,fin,last⟩:=ih (by omega) live
    refine ⟨t,n+m,by omega,run.trans tail,fin,last.trans ?_⟩
    unfold remain
    rw [src,step,feed_tail (s.getReg z.wordReg) k hk,Nat.pow_succ 2 k,Nat.add_mul]
    rw [Nat.mul_assoc,Nat.mul_comm (2:Nat) (total s * 2^k),Nat.mul_assoc (total s)]
    omega
theorem to_div (r q v : Nat) (hr : r < Flow.prime) (e : r+q*Flow.prime=v) :
   q=v / Flow.prime∧r=v % Flow.prime:=by
 have h : v / Flow.prime=q:=by
   apply Nat.div_eq_of_lt_le
   · omega
   · rw [Nat.succ_mul]
     omega
 have h0 := Nat.div_add_mod' v Flow.prime
 rw [h] at h0
 exact ⟨h.symm,by omega⟩
theorem word_run {z : Site} {s : MachineState}
    (pc : z.pc 4844 s) (m : z.m s=high) (one : z.unit s=1)
    (ctr0 : s.getReg .x8=ctr 64) (q0 : s.getReg .x31=0) (hr : remNat s < Flow.prime) :
    let v:=remNat s * 2^64 + (s.getReg z.wordReg).toNat
    ∃ t n,n ≤ 1856∧Motion z z.bit s t n∧z.pc 4756 t ∧
      count t=v / Flow.prime∧remNat t=v % Flow.prime:=by
  have q : count s=0:=by rw [count,q0];rfl
  have h : Iter z s 64:=⟨pc,ctr0,by rw [q];decide,hr,one,m⟩
  obtain ⟨t,n,lim,run,fin,e⟩:=word_loop (by decide) h
  rw [remain,total.eq_def s,q,Nat.zero_mul,Nat.add_zero,Nat.sub_self,Nat.pow_zero,Nat.div_one] at e
  exact ⟨t,n,lim,run,fin.pc,to_div _ _ _ fin.rem e⟩
end A156.KG
end
section
namespace A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
attribute [local irreducible] keygenImage scanImage
shrincs_block key4692:=evalAt .key 4692 3
shrincs_block scn4692:=evalAt .scan 4692 3
def f4692 (z : Site) : Result :=
 match z with
 | .key=>key4692.res
 | .scan=>scn4692.res
theorem eq4692 (z : Site) : evalAt z 4692 3=some (f4692 z):=by
 cases z
 · exact key4692
 · exact scn4692
shrincs_block key4736:=evalAt .key 4736 5
shrincs_block scn4736:=evalAt .scan 4736 5
def f4736 (z : Site) : Result :=
 match z with
 | .key=>key4736.res
 | .scan=>scn4736.res
theorem eq4736 (z : Site) : evalAt z 4736 5=some (f4736 z):=by
 cases z
 · exact key4736
 · exact scn4736
shrincs_block key4764:=evalAt .key 4764 7
shrincs_block scn4764:=evalAt .scan 4764 7
def f4764 (z : Site) : Result :=
 match z with
 | .key=>key4764.res
 | .scan=>scn4764.res
theorem eq4764 (z : Site) : evalAt z 4764 7=some (f4764 z):=by
 cases z
 · exact key4764
 · exact scn4764
shrincs_block key4756:=evalAt .key 4756 2
shrincs_block scn4756:=evalAt .scan 4756 2
def f4756 (z : Site) : Result :=
 match z with
 | .key=>key4756.res
 | .scan=>scn4756.res
theorem eq4756 (z : Site) : evalAt z 4756 2=some (f4756 z):=by
 cases z
 · exact key4756
 · exact scn4756
shrincs_block key4704:=evalAt .key 4704 8
shrincs_block scn4704:=evalAt .scan 4704 8
def f4704 (z : Site) : Result :=
 match z with
 | .key=>key4704.res
 | .scan=>scn4704.res
theorem eq4704 (z : Site) : evalAt z 4704 8=some (f4704 z):=by
 cases z
 · exact key4704
 · exact scn4704
end A156.KG
end
section
namespace A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
def slot (base : Word) (i : Nat):=base + BitVec.ofNat 64 (8*i)
def read (s : MachineState) (base : Word) : Nat→ Nat
 | 0=>0
 | n+1=>read s base n + 2^(64*n) * (s.getMem (slot base n)).toNat
def Away (a base : Word) (k : Nat) := ∀ i < k,a ≠ slot base i
def Except (base : Word) (k : Nat) (s t : MachineState) :=
 ∀ a : Word,Away a base k→ t.getMem a=s.getMem a
structure Space (a d : Word) : Prop where
 base : a.toNat % 8=0
 room : a.toNat + 160 ≤ MEMORY_BYTES
 dst : d.toNat % 8=0
 earlier : d.toNat + 216 ≤ a.toNat
theorem slot_nat (a : Word) (i : Nat) (room : a.toNat + 8*i < 2^64) :
   (slot a i).toNat=a.toNat + 8*i:=by
 rw [slot,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 8*i < 2^64 by omega),
   Nat.mod_eq_of_lt room]
theorem slot_ne (a : Word) {i j : Nat} (hi : i < 32) (hj : j < 32) (ne : i ≠ j) :
    slot a i ≠ slot a j:=by
  intro h
  unfold slot at h
  have e:=congrArg BitVec.toNat ((BitVec.add_right_inj a).mp h)
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat] at e
  omega
theorem slot_valid (a : Word) (i : Nat) (al : a.toNat%8=0)
  (room : a.toNat + 8*i +8 ≤ MEMORY_BYTES) : accessValid (slot a i) 8=true:=by
 have bound : MEMORY_BYTES < 2^64:=by decide
 unfold accessValid rangeValid
 rw [slot_nat a i (by omega)]
 simp only [room,show (a.toNat + 8*i)%8=0 by omega,decide_true,Bool.and_self]
variable {a d : Word}
theorem Space.input (w : Space a d) (i : Nat) (hi : i < 20) :
  accessValid (slot a i) 8=true:=slot_valid _ _ w.base (by have:=w.room;omega)
theorem Space.output (w : Space a d) (i : Nat) (hi : i < 27) :
  accessValid (slot d i) 8=true :=
 slot_valid _ _ w.dst (by have:=w.earlier; have:=w.room; omega)
theorem Space.separate (w : Space a d) (i : Nat) (hi : i < 27) :
  Away (slot d i) a 20:=by
 have:=w.earlier
 have cap:=w.room
 have bound : MEMORY_BYTES < 2^64:=by decide
 intro j hj e
 have h:=congrArg BitVec.toNat e
 rw [slot_nat d i (by omega),slot_nat a j (by omega)] at h
 omega
theorem read_agree {s t : MachineState} {m : Nat}
    (eq : ∀ i < m,s.getMem (slot a i)=t.getMem (slot a i)) :
    read s a m=read t a m:=by
  induction m with
  | zero=>rfl
  | succ i ih=>rw [read,read,ih (fun j hj=>eq j (by omega)),eq i (by omega)]
theorem read_bound (s : MachineState) (base : Word) (m : Nat) :
  read s base m < 2^(64*m):=by
 induction m with
 | zero=>exact Nat.zero_lt_succ _
 | succ m ih =>
  rw [read,Nat.mul_succ,Nat.pow_add]
  have e:=Nat.mul_le_mul_left (2^(64*m)) (s.getMem (slot base m)).isLt
  rw [Nat.mul_succ] at e
  omega
theorem read_trim (s : MachineState) (base : Word) (m n : Nat) (le : m ≤ n)
   (hi : read s base n < 2^(64*m)) : read s base m=read s base n:=by
 induction n with
 | zero=>rw [show m=0 by omega]
 | succ n ih =>
   by_cases eq : m=n+1
   · rw [eq]
   have h : 2^(64*m) ≤ 2^(64*n) :=
     Nat.pow_le_pow_right (by decide) (by omega)
   rw [read] at hi ⊢
   have e : (s.getMem (slot base n)).toNat=0:=by
     by_contra ne
     have q:=Nat.mul_le_mul_left (2^(64*n))
       (show 1 ≤ (s.getMem (slot base n)).toNat by omega)
     rw [Nat.mul_one] at q
     omega
   rw [e,Nat.mul_zero,Nat.add_zero]
   exact ih (by omega) (by omega)
end A156.KG
end
section
namespace A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
attribute [local irreducible] keygenImage scanImage
def Site.limb (z : Site) : List Reg:=[.x5,.x12] ++ z.bit
def Site.coeff (z : Site) : List Reg:=[.x10,.x11] ++ z.limb
def prev (x : Word):=x + 0xffffffffffffffff#64
def target (z : Site) (s : MachineState) :=
 s.getReg z.baseReg + (prev (s.getReg .x12) <<< (3:Nat))
structure Const (z : Site) (s : MachineState) (a : Word) : Prop where
 base : s.getReg z.baseReg=a
 m : z.m s=high
 one : z.unit s=1
variable {z : Site} {s t u : MachineState} {a d : Word} {k : Nat}
theorem Const.keep (h : Const z s a) (r : RegsPreserved z.limb s t) : Const z t a :=
 ⟨(r _ (by cases z <;> decide)).trans h.base,
   (r _ (by cases z <;> decide)).trans h.m,
   (r _ (by cases z <;> decide)).trans h.one⟩
theorem prev_eq (i : Nat) :
  prev (BitVec.ofNat 64 (i+1))=BitVec.ofNat 64 i:=by
 rw [prev,BitVec.ofNat_add,BitVec.add_assoc]
 exact BitVec.add_zero _
theorem target_eq (reg : s.getReg .x12=BitVec.ofNat 64 (k+1)) (_hk : k < 20)
  (base : s.getReg z.baseReg=a) : target z s=slot a k:=by
 rw [target,reg,prev_eq,base,slot]
 congr 1
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
 omega
def atWord (k : Nat):=if k=0 then 4704 else 4764
structure Start (z : Site) (s : MachineState) (a : Word) (k : Nat) : Prop where
 addr : z.pc (atWord k) s
 idx : s.getReg .x12=BitVec.ofNat 64 k
 const : Const z s a
 rest : remNat s < Flow.prime
theorem load_limb (i : Start z s a (k+1)) (hk : k < 20)
   (ok : accessValid (slot a k) 8=true) :
   let t:=(f4764 z).toState s
   Motion z z.limb s t 7∧z.pc 4844 t ∧
   t.getReg .x8=ctr 64∧t.getReg .x31=0 ∧
   t.getReg .x12=BitVec.ofNat 64 k∧t.getReg .x5=slot a k ∧
   t.getReg z.wordReg=s.getMem (slot a k)∧remNat t=remNat s:=by
 have dst:=target_eq i.idx hk i.const.base
 have hv : (f4764 z).obligs s:=by
   have h : accessValid (target z s + 0#64) 8=true:=by rw [dst,BitVec.add_zero,ok]
   cases z <;> exact h
 have run : Motion z z.limb s ((f4764 z).toState s) 7 :=
   motion_at (eq4764 z) (by decide) (by decide) (by decide) s i.addr hv
     (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl) (by cases z <;> rfl)
 have q : prev (s.getReg .x12)=BitVec.ofNat 64 k:=by rw [i.idx,prev_eq]
 refine ⟨run,?_,?_,?_,?_,?_,?_,?_⟩
 · cases z <;> rfl
 · cases z <;> rfl
 · cases z <;> rfl
 · cases z <;> exact q
 · cases z <;> exact dst
 · rw [← dst];cases z <;> rfl
 · cases z <;> rfl
theorem store_limb (i : z.pc 4756 s) (hk : k < 20)
   (idx : s.getReg .x12=BitVec.ofNat 64 k) (addr : s.getReg .x5=slot a k)
   (ok : accessValid (slot a k) 8=true) :
   let t:=(f4756 z).toState s
   Steps z.image s 2 2 t∧RegsPreserved [] s t∧z.pc (atWord k) t ∧
   (∀ x,t.getMem x=(if x=slot a k then s.getReg .x31 else s.getMem x)):=by
 have hv : (f4756 z).obligs s:=by
   have h : accessValid (s.getReg .x5 + 0#64) 8=true:=by rw [addr,BitVec.add_zero,ok]
   cases z <;> exact h
 let t:=(f4756 z).toState s
 have run : Steps z.image s 2 2 t := (run_at (eq4756 z) (by decide) (by decide) (by decide)
   s i hv).of_eq (by cases z <;> rfl) (by cases z <;> rfl)
 have eqpc : t.pc=if s.getReg .x12 == 0 then z.addr 4704 else z.addr 4764:=by
   cases z <;> rfl
 have iff0 : (s.getReg .x12 == 0)=true ↔ k=0:=by
   rw [beq_iff_eq,idx]
   constructor
   · intro h
     have h0:=congrArg BitVec.toNat h
     rw [BitVec.toNat_ofNat,show (0:Word).toNat=0 by rfl] at h0
     omega
   · intro h;rw [h];rfl
 refine ⟨run,?_,?_,?_⟩
 · exact SymState.regsPreserved (st:=(f4756 z).st) (by cases z <;> rfl) _ _
 · change t.pc=z.addr (atWord k)
   rw [eqpc,atWord]
   by_cases h : k=0
   · rw [if_pos (iff0.mpr h),if_pos h]
   · rw [if_neg (fun g=>h (iff0.mp g)),if_neg h]
 · intro x
   rw [← addr]
   have hx : s.getReg .x5 + 0#64=s.getReg .x5:=BitVec.add_zero _
   change t.getMem x=_
   refine Eq.trans (b:=if x=s.getReg .x5 + 0#64 then s.getReg .x31 else s.getMem x) ?_ ?_
   · cases z <;> rfl
   · rw [hx]
end A156.KG
end
section
namespace A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
attribute [local irreducible] keygenImage scanImage
structure Band (z : Site) (s t : MachineState) (k : Nat) : Prop where
 run : Steps z.image s k k t
 keep : RegsPreserved z.limb s t
variable {z : Site} {s t u : MachineState} {a d : Word} {k : Nat}
theorem Band.trans {m n : Nat} (b : Band z s t m) (c : Band z t u n) :
    Band z s u (m+n) :=
  ⟨b.run.trans c.run,fun r h=>(c.keep r h).trans (b.keep r h)⟩
theorem limb_run (i : Start z s a (k+1)) (hk : k < 20)
   (ok : accessValid (slot a k) 8=true) :
   ∃ t n,n ≤ 1865∧Band z s t n∧Start z t a k ∧
      (∀ x,x ≠ slot a k→ t.getMem x=s.getMem x) ∧
      (t.getMem (slot a k)).toNat * Flow.prime + remNat t =
        remNat s * 2^64 + (s.getMem (slot a k)).toNat:=by
 let m:=(f4764 z).toState s
 obtain ⟨run1,loc1,ctr1,q1,idx1,dst1,w1,r1⟩:=load_limb i hk ok
 have c1 : Const z m a:=i.const.keep run1.keep
 obtain ⟨u,n,lim,run2,loc2,q2,r2⟩ :=
   word_run loc1 c1.m c1.one ctr1 q1 (r1.trans_lt i.rest)
 rw [w1,r1] at q2 r2
 have j2 : u.getReg .x12=BitVec.ofNat 64 k :=
   (run2.keep _ (by cases z <;> decide)).trans idx1
 have d2 : u.getReg .x5=slot a k:=(run2.keep _ (by cases z <;> decide)).trans dst1
 let t:=(f4756 z).toState u
 obtain ⟨run3,k3,loc3,m3⟩:=store_limb loc2 hk j2 d2 ok
 have b2:=run2.widen (rs':=z.limb) (fun _ h=>List.mem_append_right _ h)
 have keep:=run1.trans b2
 have kf : RegsPreserved z.limb s t :=
   fun r hr=>(k3 r (by simp)).trans (keep.keep _ hr)
 have rr : remNat t=remNat u:=by
   rw [remNat,remNat]
   rw [k3 .x13 (by decide),k3 .x14 (by decide),k3 .x6 (by decide)]
 have rf : remNat t < Flow.prime:=by
   rw [rr,r2]
   exact Nat.mod_lt _ (by decide : 0 < Flow.prime)
 exact ⟨t,7+n+2,by omega,⟨keep.run.trans run3,kf⟩,
   ⟨loc3,(k3 _ (by decide)).trans j2,i.const.keep kf,rf⟩,
   fun x h=>(m3 x).trans ((if_neg h).trans (keep.mem x)),by
     rw [m3 (slot a k),if_pos rfl,rr,← count,q2,r2]
     exact Nat.div_add_mod' _ _⟩
theorem assemble (p a b r r' m n q w : Nat)
  (high : q * p + r' = r * 2^64 + w)
  (low : b * p + m=a + 2^(64*n)*r') :
  (b + 2^(64*n)*q)*p + m=(a + 2^(64*n)*w) + 2^(64*(n+1))*r:=by
 rw [Nat.mul_succ,Nat.pow_add]
 calc
  _=b*p + m + 2^(64*n)*(q*p):=by ring
  _=a + 2^(64*n)*(q*p + r'):=by rw [low]; ring
  _=_:=by rw [high]; ring
theorem sweep (i : Start z s a k) (hk : k ≤ 20) (space : Space a d) :
   ∃ t n,n ≤ 1865*k∧Band z s t n∧Start z t a 0∧Except a k s t ∧
     read t a k * Flow.prime + remNat t=read s a k + 2^(64*k)*remNat s:=by
 induction k generalizing s with
 | zero =>
   exact ⟨s,0,by decide,⟨Steps.refl _,RegsPreserved.refl _ _⟩,i,fun _ _ => rfl,
         by simp only [read,Nat.zero_mul,Nat.mul_zero,Nat.zero_add,Nat.pow_zero,Nat.one_mul]⟩
 | succ k ih =>
   obtain ⟨u,n,lim,run,live,stable,step⟩:=limb_run i hk (space.input _ hk)
   obtain ⟨t,m,lim2,run2,fin,stable2,last⟩:=ih live (by omega)
   refine ⟨t,n+m,by omega,run.trans run2,fin,?_,?_⟩
   · intro x hx
     exact (stable2 x (fun j hj=>hx _ (by omega))).trans (stable x (hx k (by omega)))
   · have keep : t.getMem (slot a k)=u.getMem (slot a k) :=
       stable2 _ (fun j hj=>slot_ne _ (by omega) (by omega) (by omega))
     have rest : read u a k=read s a k :=
       read_agree (fun j hj=>stable _ (slot_ne _ (by omega) (by omega) (by omega)))
     rw [read,read,keep]
     rw [rest] at last
     exact assemble _ _ _ _ _ _ _ _ _ step last
end A156.KG
end
section
namespace A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
attribute [local irreducible] keygenImage scanImage
def pathPC (j : Nat):=if j=9 then 4936 else 4736
def width (j : Nat):=20 - 2*j
def digit (s : MachineState) (d : Word) (j : Nat) :=
 value (s.getMem (slot d (3*j))) (s.getMem (slot d (3*j+1)))
  (s.getMem (slot d (3*j+2)))
structure Params (z : Site) (s : MachineState) (a d : Word) : Prop extends Const z s a where
 dst : s.getReg z.coeffReg=d
 pitch : s.getReg z.pitchReg=24
 nine : s.getReg .x18=9
structure Index (s : MachineState) (j : Nat) : Prop where
 turn : s.getReg .x10=BitVec.ofNat 64 j
 len : s.getReg .x11=BitVec.ofNat 64 (width j)
def changed (d : Word) (j : Nat) (s t : MachineState) :=
 ∀ x,x ≠ slot d (3*j)→ x ≠ slot d (3*j+1)→ x ≠ slot d (3*j+2)→ t.getMem x=s.getMem x
def saveBase (z : Site) (s : MachineState) :=
 s.getReg z.coeffReg + s.getReg .x10 * s.getReg z.pitchReg
variable {z : Site} {s t : MachineState} {a d : Word} {j : Nat}
theorem Params.keep (h : Params z s a d) (r : RegsPreserved z.coeff s t) : Params z t a d :=
 ⟨⟨(r _ (by cases z <;> decide)).trans h.base,(r _ (by cases z <;> decide)).trans h.m,
     (r _ (by cases z <;> decide)).trans h.one⟩,
   (r _ (by cases z <;> decide)).trans h.dst,(r _ (by cases z <;> decide)).trans h.pitch,
   (r _ (by cases z <;> decide)).trans h.nine⟩
theorem Index.keep (h : Index s j) (r : RegsPreserved z.limb s t) : Index t j :=
 ⟨(r _ (by cases z <;> decide)).trans h.turn,(r _ (by cases z <;> decide)).trans h.len⟩
theorem save_eq (conf : Params z s a d) (idx : Index s j) (i : Nat) :
  saveBase z s + BitVec.ofNat 64 (8*i)=slot d (3*j+i):=by
 rw [saveBase,conf.dst,conf.pitch,idx.turn,slot,BitVec.add_assoc]
 change d + (BitVec.ofNat 64 j * BitVec.ofNat 64 24 + _)=_
 rw [← BitVec.ofNat_mul,← BitVec.ofNat_add,show j*24 + 8*i=8*(3*j+i) by omega]
theorem index_next (idx : Index s j) (lo : j < 9) :
  ((f4704 z).toState s).getReg .x10=BitVec.ofNat 64 (j+1) ∧
  ((f4704 z).toState s).getReg .x11=BitVec.ofNat 64 (width (j+1)):=by
 have h10 : s.getReg .x10 + (1 : Word)=BitVec.ofNat 64 (j+1):=by rw [idx.turn,BitVec.ofNat_add];rfl
 have h11 : s.getReg .x11 + 0xfffffffffffffffe#64=BitVec.ofNat 64 (width (j+1)):=by
  rw [idx.len,show width j=width (j+1)+2 by unfold width;omega,BitVec.ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _
 cases z <;> exact ⟨h10,h11⟩
theorem save_run (conf : Params z s a d) (idx : Index s j) (lo : j < 9)
   (space : Space a d) (pc : z.pc 4704 s) :
   let t:=(f4704 z).toState s
   Steps z.image s 8 11 t∧RegsPreserved z.coeff s t∧z.pc (pathPC (j+1)) t ∧
   Index t (j+1)∧changed d j s t∧digit t d j=remNat s:=by
 let t:=(f4704 z).toState s
 have e0 : saveBase z s + 0#64=slot d (3*j):=save_eq conf idx 0
 have e1 : saveBase z s + 8#64=slot d (3*j+1):=save_eq conf idx 1
 have e2 : saveBase z s + 16#64=slot d (3*j+2):=save_eq conf idx 2
 have hv : (f4704 z).obligs s:=by
   have v0:=space.output (3*j) (by omega)
   have v1:=space.output (3*j+1) (by omega)
   have v2:=space.output (3*j+2) (by omega)
   rw [← e0] at v0
   rw [← e1] at v1
   rw [← e2] at v2
   cases z <;> exact ⟨v2,v1,v0⟩
 have run : Steps z.image s 8 11 t :=
   (run_at (eq4704 z) (by decide) (by decide) (by decide) s pc hv).of_eq
     (by cases z <;> rfl) (by cases z <;> rfl)
 have mem (x : Word) : t.getMem x =
     if x=slot d (3*j+2) then s.getReg .x6
     else if x=slot d (3*j+1) then s.getReg .x14
     else if x=slot d (3*j) then s.getReg .x13 else s.getMem x:=by
   rw [← e0,← e1,← e2]
   cases z <;> rfl
 have loc : t.pc =
     if (s.getReg .x10 + 1) == s.getReg .x18 then z.addr 4936 else z.addr 4736:=by
   cases z <;> rfl
 have e : ((s.getReg .x10+1) == s.getReg .x18)=true ↔ j+1=9:=by
   rw [beq_iff_eq,conf.nine,idx.turn]
   change BitVec.ofNat 64 j + BitVec.ofNat 64 1=BitVec.ofNat 64 9 ↔ _
   rw [← BitVec.ofNat_add]
   constructor
   · intro he
     have f:=congrArg BitVec.toNat he
     rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat] at f
     omega
   · intro h;rw [h]
 have idx' := index_next (z:=z) idx lo
 refine ⟨run,?_,?_,⟨idx'.1,idx'.2⟩,?_,?_⟩
 · exact SymState.regsPreserved (st:=(f4704 z).st) (by cases z <;> rfl) _ _
 · change t.pc=_
   rw [pathPC,loc]
   by_cases h : j+1=9
   · rw [if_pos (e.mpr h),if_pos h]
   · rw [if_neg (fun x=>h (e.mp x)),if_neg h]
 · intro x ha hb hc
   rw [mem,if_neg hc,if_neg hb,if_neg ha]
 · change digit t d j=_
   rw [digit,mem,mem (slot d (3*j+1)),mem (slot d (3*j+2)),
     if_neg (slot_ne _ (by omega) (by omega) (by omega)),
     if_neg (slot_ne _ (by omega) (by omega) (by omega)),if_pos rfl,
     if_neg (slot_ne _ (by omega) (by omega) (by omega)),if_pos rfl,if_pos rfl]
   rfl
end A156.KG
end
section
namespace A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
attribute [local irreducible] keygenImage scanImage
structure Live (z : Site) (a d : Word) (v j : Nat) (s : MachineState) : Prop where
 params : Params z s a d
 atIndex : Index s j
 pc : z.pc (pathPC j) s
 left : read s a (width j)=v / Flow.prime^j
 seen : ∀ i < j,digit s d i=(v / Flow.prime ^ i) % Flow.prime
def Outside (a d : Word) (s t : MachineState) :=
 ∀ x,Away x a 20→ Away x d 27→ t.getMem x=s.getMem x
variable {z : Site} {s u t : MachineState} {a d : Word} {j v : Nat}
theorem begin_digit (i : Live z a d v j s) (lo : j < 9) :
   let t:=(f4736 z).toState s
   Motion z z.limb s t 5∧Start z t a (width j)∧remNat t=0:=by
 have pc:=i.pc
 rw [pathPC,if_neg (by omega : j ≠ 9)] at pc
 have st : Motion z z.limb s ((f4736 z).toState s) 5 :=
   motion_at (eq4736 z) (by decide) (by decide) (by decide) s pc
     (by cases z <;> trivial) (by cases z <;> rfl) (by cases z <;> rfl)
     (by cases z <;> rfl) (by cases z <;> rfl)
 have r : remNat ((f4736 z).toState s)=0:=by cases z <;> rfl
 refine ⟨st,⟨?_,?_,i.params.toConst.keep st.keep,r.trans_lt (by decide)⟩,r⟩
 · rw [atWord,if_neg (by unfold width;omega : width j ≠ 0)]
   cases z <;> rfl
 · cases z <;> exact i.atIndex.len
theorem trim_two (u s : MachineState) (a : Word) (lo : j < 9)
  (q : read u a (width j)=read s a (width j) / Flow.prime) :
  read u a (width (j+1))=read u a (width j):=by
 have hum : width (j+1) ≤ width j:=by unfold width;omega
 apply read_trim _ _ _ _ hum
 rw [q]
 apply Nat.div_lt_of_lt_mul
 have e : 64*width j=64*width (j+1)+128:=by unfold width;omega
 have r:=read_bound s a (width j)
 rw [e,Nat.pow_add] at r
 rw [Nat.mul_comm Flow.prime]
 exact r.trans_le (Nat.mul_le_mul_left _ (Nat.le_of_lt field_bound.1))
theorem previous (lo : j < 9) (reg : changed d j u t) (i : Nat) (hi : i < j) :
   digit t d i=digit u d i:=by
 have f (n : Nat) (hn : n < 3*j) : t.getMem (slot d n)=u.getMem (slot d n) :=
   reg _ (slot_ne _ (by omega) (by omega) (by omega))
     (slot_ne _ (by omega) (by omega) (by omega))
     (slot_ne _ (by omega) (by omega) (by omega))
 rw [digit,digit,f _ (by omega),f _ (by omega),f _ (by omega)]
theorem next_digit (w : Space a d) (i : Live z a d v j s) (lo : j < 9) :
   ∃ t n,n ≤ 1865*width j + 13∧Steps z.image s n (n+3) t ∧
     RegsPreserved z.coeff s t∧Outside a d s t∧Live z a d v (j+1) t:=by
 obtain ⟨load,idx0,zero⟩:=begin_digit i lo
 have small : width j ≤ 20:=by unfold width;omega
 obtain ⟨u,n,lim,run,idx,stay,eq⟩:=sweep idx0 small w
 have keep : RegsPreserved z.limb s u:=fun r hr=>(run.keep r hr).trans (load.keep r hr)
 have keep' := keep.mono (c₂:=z.coeff) (fun _ h => List.mem_append_right _ h)
 have par:=i.params.keep keep'
 have unchanged (x : Word) (e : Away x a 20) : u.getMem x=s.getMem x :=
   (stay _ (fun j hj=>e _ (by omega))).trans (load.mem x)
 have original : read ((f4736 z).toState s) a (width j)=read s a (width j) :=
   read_agree (fun _ _=>load.mem _)
 rw [zero,Nat.mul_zero,Nat.add_zero,original,Nat.add_comm] at eq
 have qr:=to_div _ _ _ idx.rest eq
 let t:=(f4704 z).toState u
 obtain ⟨save,pr,loc,ind,reg,new⟩:=save_run par (i.atIndex.keep keep) lo w idx.addr
 have all : RegsPreserved z.coeff s t := fun r h => (pr r h).trans (keep' r h)
 have fresh (n : Nat) (hn : n < 20) :
     t.getMem (slot a n)=u.getMem (slot a n) :=
   reg _ (Ne.symm (w.separate _ (by omega) _ hn)) (Ne.symm (w.separate _ (by omega) _ hn))
     (Ne.symm (w.separate _ (by omega) _ hn))
 refine ⟨t,5+n+8,by omega,
   ((load.run.trans run.run).trans save).of_eq rfl (by omega),all,?_,
   ⟨i.params.keep all,ind,loc,?_,?_⟩⟩
 · intro x ea ed
   exact (reg x (ed _ (by omega)) (ed _ (by omega)) (ed _ (by omega))).trans (unchanged x ea)
 · have same : read t a (width (j+1))=read u a (width (j+1)) :=
     read_agree (fun _ hi=>fresh _ (by unfold width at hi;omega))
   rw [same,trim_two _ _ _ lo qr.1,qr.1,i.left,Nat.div_div_eq_div_mul,← Nat.pow_succ]
 · intro k hk
   rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with earlier|rfl
   · have hold (q : Nat) (hq : q < 27) : u.getMem (slot d q)=s.getMem (slot d q) :=
       unchanged _ (w.separate q hq)
     rw [previous lo reg k earlier,← i.seen k earlier,digit,digit,
       hold _ (by omega),hold _ (by omega),hold _ (by omega)]
   · exact new.trans (qr.2.trans (congrArg (· % Flow.prime) i.left))
end A156.KG
end
section
namespace A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
attribute [local irreducible] keygenImage scanImage
def visits : Nat→ Nat
 | 0=>3
 | j+1=>visits j + (1865 * width j + 13)
variable {z : Site} {s t : MachineState} {a d : Word}
theorem until_digit (pc : z.pc 4692 s) (par : Params z s a d) (space : Space a d)
   (j : Nat) (hj : j ≤ 9) :
   ∃ t n,n ≤ visits j∧Steps z.image s n (n+3*j) t ∧
     RegsPreserved z.coeff s t∧Outside a d s t∧Live z a d (read s a 20) j t:=by
 induction j with
 | zero =>
   let t:=(f4692 z).toState s
   have r : Motion z z.coeff s t 3 :=
     motion_at (eq4692 z) (by decide) (by decide) (by decide) s pc
       (by cases z <;> trivial) (by cases z <;> rfl) (by cases z <;> rfl)
       (by cases z <;> rfl) (by cases z <;> rfl)
   refine ⟨t,3,by decide,r.run,r.keep,(fun x _ _ => r.mem x),
     ⟨par.keep r.keep,?_,?_,?_,fun i hi=>(Nat.not_lt_zero i hi).elim⟩⟩
   · cases z <;> exact ⟨rfl,rfl⟩
   · cases z <;> rfl
   · rw [Nat.pow_zero,Nat.div_one]
     exact read_agree (m:=20) (fun _ _=>r.mem _)
 | succ j ih =>
   obtain ⟨u,n,lim,run,regs,mem,ready⟩:=ih (by omega)
   obtain ⟨t,m,cap,step,kept,away,done⟩:=next_digit space ready hj
   exact ⟨t,n+m,by rw [visits];omega,
      (run.trans step).of_eq rfl (by omega),
      (fun r hr=>(kept r hr).trans (regs r hr)),
      (fun x ea ed=>(away x ea ed).trans (mem x ea ed)),done⟩
theorem digits (pc : z.pc 4692 s) (par : Params z s a d) (space : Space a d) :
  ∃ t n,n + 27 ≤ 201567∧Steps z.image s n (n+27) t∧z.pc 4936 t ∧
   RegsPreserved z.coeff s t∧Outside a d s t ∧
   ∀ i < 9,digit t d i=(read s a 20 / Flow.prime ^ i) % Flow.prime:=by
 obtain ⟨t,n,lim,run,regs,mem,done⟩:=until_digit pc par space 9 (by decide)
 rw [show visits 9=201540 by decide +kernel] at lim
 exact ⟨t,n,by omega,run,done.pc,regs,mem,done.seen⟩
end A156.KG
end
section
namespace A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
theorem slot_slot (a : Word) (m n : Nat) :
  slot (slot a m) n=slot a (m+n):=by
 rw [slot,slot,slot,BitVec.add_assoc,← BitVec.ofNat_add,Nat.mul_add]
theorem read_split (s : MachineState) (a : Word) (m n : Nat) :
  read s a (m+n)=read s a m + 2^(64*m) * read s (slot a m) n:=by
 induction n with
 | zero=>simp only [Nat.add_zero,read,Nat.mul_zero]
 | succ n ih =>
  rw [Nat.add_succ,read,read.eq_2 s (slot a m) n,ih,slot_slot,Nat.mul_add 64,
   Nat.pow_add,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
theorem stitch (x : Nat) (hx : x < 2^256) :
  ((x%2^64 + 2^64 * ((x/2^64)%2^64)) + 2^128 * ((x/2^128)%2^64)) +
   2^192 * ((x/2^192)%2^64)=x:=by
 have e0:=Nat.mod_add_div x (2^64)
 have e1:=Nat.mod_add_div (x/2^64) (2^64)
 have e2:=Nat.mod_add_div (x/2^128) (2^64)
 have e3:=Nat.mod_add_div (x/2^192) (2^64)
 rw [Nat.div_div_eq_div_mul,← Nat.pow_add] at e1 e2 e3
 rw [Nat.div_eq_of_lt hx,Nat.mul_zero,Nat.add_zero] at e3
 omega
theorem write_read (s : MachineState) (ans : BitVec 256) :
  read (writeHash s ans) (s.getReg .x12) 4=ans.toNat:=by
 have w:=writeHash_getMem_words s ans
 rw [read,read,read,read,read,Nat.mul_zero,Nat.pow_zero,Nat.one_mul,Nat.zero_add]
 rw [show slot (s.getReg .x12) 0=s.getReg .x12 from BitVec.add_zero _,w.1,
   show slot (s.getReg .x12) 1=s.getReg .x12 + 8#64 from rfl,w.2.1,
   show slot (s.getReg .x12) 2=s.getReg .x12 + 16#64 from rfl,w.2.2.1,
   show slot (s.getReg .x12) 3=s.getReg .x12 + 24#64 from rfl,w.2.2.2]
 simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.pow_zero,Nat.div_one]
 exact stitch ans.toNat ans.isLt
theorem write_keep (s : MachineState) (ans : BitVec 256) (a : Word) (n : Nat)
   (hn : n ≤ 16) (dst : s.getReg .x12=slot a n) :
   read (writeHash s ans) a n=read s a n:=by
 apply read_agree
 intro i hi
 have ne (j : Nat) (hj : j < 4) : slot a i ≠ slot (s.getReg .x12) j:=by
   rw [dst,slot_slot]
   exact slot_ne _ (by omega) (by omega) (by omega)
 apply KeyPrefix.writeHash_getMem_ne
 · have e := ne 0 (by decide)
   rw [show slot (s.getReg .x12) 0=s.getReg .x12 from BitVec.add_zero _] at e
   exact e
 · exact ne 1 (by decide)
 · exact ne 2 (by decide)
 · exact ne 3 (by decide)
theorem answer_append (s : MachineState) (ans : BitVec 256) (a : Word) (n : Nat)
  (hn : n ≤ 16) (dst : s.getReg .x12=slot a n) :
  read (writeHash s ans) a (n+4)=read s a n + 2^(64*n)*ans.toNat:=by
 rw [read_split,write_keep s ans _ _ hn dst,← dst,write_read]
theorem raw_snoc (ys : List (BitVec 256)) (ans : BitVec 256) :
  Flow.joinRaw (ys ++ [ans])=Flow.joinRaw ys + 2^(256*ys.length) * ans.toNat:=by
 induction ys with
 | nil=>simp only [List.nil_append,Flow.joinRaw,Nat.mul_zero,Nat.add_zero,
   List.length_nil,Nat.pow_zero,Nat.one_mul,Nat.zero_add]
 | cons y ys ih =>
  rw [List.cons_append,Flow.joinRaw,Flow.joinRaw,ih,List.length_cons,Nat.mul_succ,
   Nat.pow_add]
  ring
def AnswerBank (a : Word) (s : MachineState) (ys : List (BitVec 256)) :=
 read s a (4*ys.length)=Flow.joinRaw ys
theorem AnswerBank.snoc {a : Word} {s : MachineState} {ys : List (BitVec 256)}
    (old : AnswerBank a s ys) (ans : BitVec 256) (hy : ys.length ≤ 4)
    (dst : s.getReg .x12=slot a (4*ys.length)) :
    AnswerBank a (writeHash s ans) (ys ++ [ans]):=by
  unfold AnswerBank at old ⊢
  rw [List.length_append,List.length_singleton,Nat.mul_succ,answer_append _ _ _ _ (by omega) dst,
    old,raw_snoc,← Nat.mul_assoc]
end A156.KG
end
section
namespace A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KeyPrefix A156.Trace A156.Paid
attribute [local irreducible] keygenImage scanImage
def keySrc : Word:=16776120
def keyDst : Word:=16775904
theorem first_space : Space keySrc keyDst :=
 ⟨by decide,by decide,by decide,by decide⟩
theorem past_header {s t : MachineState} {ys : List (BitVec 256)}
    (h : AnswerBank keySrc s ys) (n : ys.length ≤ 5)
    (same : ∀ x,x ≠ input→ t.getMem x=s.getMem x) :
    AnswerBank keySrc t ys:=by
  refine Eq.trans (read_agree ?_) h
  intro i hi
  have e : slot keySrc i ≠ input:=by
    intro he
    have g:=congrArg BitVec.toNat he
    have src : keySrc.toNat=16776120:=rfl
    have ih : input.toNat=16776680:=rfl
    rw [slot_nat _ _ (by rw [src];omega),src,ih] at g
    omega
  exact same _ e
theorem saved1 (s : MachineState) (x : Word) (ne : x ≠ input) :
  (prf1.res.toState s).getMem x=s.getMem x:=by
 change (if x=input then 0#64 ||| s.getMem 16775808 else s.getMem x)=_
 exact if_neg ne
theorem saved2 (s : MachineState) (x : Word) (ne : x ≠ input) :
  (prf2.res.toState s).getMem x=s.getMem x:=by
 change (if x=input then 0#64 ||| s.getMem 16775800 else s.getMem x)=_
 exact if_neg ne
theorem saved3 (s : MachineState) (x : Word) (ne : x ≠ input) :
  (prf3.res.toState s).getMem x=s.getMem x:=by
 change (if x=input then 0#64 ||| s.getMem 16775792 else s.getMem x)=_
 exact if_neg ne
theorem saved4 (s : MachineState) (x : Word) (ne : x ≠ input) :
  (prf4.res.toState s).getMem x=s.getMem x:=by
 change (if x=input then 0#64 ||| s.getMem 16775784 else s.getMem x)=_
 exact if_neg ne
theorem first_bank (h : Hash) (sk : SecretKey) :
  read (KeyPrefix.done4 h sk) keySrc 20=Flow.joinRaw (play h (firstFive sk)).2:=by
 have chk : AnswerBank keySrc (st0 sk) []:=rfl
 have k0 : AnswerBank keySrc (done0 h sk) ([] ++ [h (request sk 0)]) :=
  chk.snoc _ (by decide) rfl
 have a1:=past_header k0 (by simp) (saved1 _)
 have k1:=a1.snoc (h (request sk 1)) (by simp) rfl
 have a2:=past_header k1 (by simp) (saved2 _)
 have k2:=a2.snoc (h (request sk 2)) (by simp) rfl
 have a3:=past_header k2 (by simp) (saved3 _)
 have k3:=a3.snoc (h (request sk 3)) (by simp) rfl
 have a4:=past_header k3 (by simp) (saved4 _)
 have k4:=a4.snoc (h (request sk 4)) (by simp) rfl
 exact k4
theorem first_regs (h : Hash) (sk : SecretKey) : Params .key (done4 h sk) keySrc keyDst :=
 ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
end A156.KG
end
section
namespace A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
open A156.KeyPrefix A156.Paid A156.Trace
theorem entry_pc (h : Hash) (sk : SecretKey) : Site.key.pc 4692 (done4 h sk):=rfl
attribute [local irreducible] keygenImage scanImage done4 firstFive play
structure First (h : Hash) (sk : SecretKey) (t : MachineState) (n : Nat) : Prop where
 ran : Steps keygenImage (done4 h sk) n (n+27) t
 cap : n + 27 ≤ 201567
 pc : t.pc=4936
 stable : RegsPreserved Site.key.coeff (done4 h sk) t
 outside : Outside keySrc keyDst (done4 h sk) t
 values : ∀ i < 9,digit t keyDst i =
   (Flow.joinRaw (play h (firstFive sk)).2 / Flow.prime ^ i) % Flow.prime
theorem entered (h : Hash) (sk : SecretKey) : ∃ t n,First h sk t n:=by
 obtain ⟨t,n,lim,run,loc,keep,out,vals⟩:=digits (entry_pc h sk) (first_regs h sk) first_space
 rw [first_bank h sk] at vals
 exact ⟨t,n,run,lim,loc,keep,out,vals⟩
def FromCoeffs := ∀ (h : Hash) (sk : SecretKey) (u : MachineState) (n : Nat),
  First h sk u n→
  ∃ t m c b,Walk keygenImage h u t (middleLog h sk) m c b ∧
   KeyExit.Frame t (pair h sk)∧(n+27) + c + 1119 < CYCLE_LIMIT
theorem timed (remaining : FromCoeffs) : Timed:=by
 intro h sk
 obtain ⟨u,n,e⟩:=entered h sk
 obtain ⟨t,m,c,b,run,ok,cap⟩:=remaining h sk u n e
 exact ⟨t,n+m,n+27+c,0+b,⟨(Walk.ordinary e.ran).trans run,ok⟩,cap⟩
theorem result (remaining : FromCoeffs) :
  Assembly.GenSimulation ∧ ∀ sk,Fast keygenImage (.keygen sk) :=
 KeyExit.direct (timed remaining)
end A156.KG
end
section
namespace A156.KG.Poly
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
structure Triple where
 x : Word
 y : Word
 z : Word
def num (v : Triple):=value v.x v.y v.z
def dbl (v : Triple) : Triple :=
 ⟨v.x <<< (1:Nat),feed v.y (getBit v.x),feed v.z (getBit v.y)⟩
def plus (u v : Triple) : Triple :=
 let x:=u.x + v.x
 let c:=debit x u.x
 let y0:=u.y + v.y
 let y:=y0 + c
 ⟨x,y,u.z+v.z+debit y0 u.y+debit y y0⟩
def sub (v : Triple) : Triple :=
 ⟨v.x + 0xffffffffffffffff#64,v.y - takeHi v.x,~~~(debit v.y (takeHi v.x)) + v.z⟩
theorem top (x : Triple) (lt : num x < Flow.prime) : x.z.toNat < 2:=by
 have hp:=field_bound.2.1
 unfold num value at lt
 omega
theorem double_ok (x : Triple) (lt : num x < Flow.prime) :
  num (dbl x)=2 * num x:=by
 have hh:=top _ lt
 have e:=shift_value x.x x.y x.z 0#64 (by omega) (by decide)
 rw [feed,BitVec.or_zero,show (0#64).toNat=0 by rfl,Nat.add_zero] at e
 exact e
theorem carry (x y : Word) :
  (x+y).toNat + 2^64 * (debit (x+y) x).toNat=x.toNat+y.toNat:=by
 have hx:=x.isLt
 have hy:=y.isLt
 simp only [debit,BitVec.ult_iff_toNat_lt,BitVec.toNat_add]
 split <;> simp only [show (1 : Word).toNat=1 by rfl,show (0 : Word).toNat=0 by rfl] <;> omega
theorem plus_ok (u v : Triple) (p : num u < Flow.prime) (q : num v < Flow.prime) :
  num (plus u v)=num u + num v:=by
 have hu:=top _ p
 have hv:=top _ q
 have h0:=carry u.x v.x
 have h1:=carry u.y v.y
 have h2:=carry (u.y+v.y) (debit (u.x+v.x) u.x)
 have c1:=debit_bit (u.y+v.y) u.y
 have c2:=debit_bit (u.y+v.y+debit (u.x+v.x) u.x) (u.y+v.y)
 simp only [num,plus,value]
 rw [BitVec.toNat_add (_+_+_) _,BitVec.toNat_add (u.z+v.z),BitVec.toNat_add u.z]
 omega
theorem sub_ok (v : Triple) (lo : Flow.prime ≤ num v) (hi : num v < 2*Flow.prime) :
  num (sub v)=num v % Flow.prime:=by
 have e : num (sub v) + Flow.prime=num v:=subtract_value _ _ _ lo
 exact (to_div (num (sub v)) 1 (num v) (by omega) (by rw [Nat.one_mul];exact e)).2
theorem canonical (v : Triple) (lo : num v < Flow.prime) : num v=num v % Flow.prime :=
 (Nat.mod_eq_of_lt lo).symm
theorem low_zero (w : Triple) (h : w.z=0) : num w < Flow.prime:=by
 rw [num,h];exact less_zero _ _
theorem greater (w : Triple) (h0 : w.z ≠ 0) (h1 : w.z ≠ 1) : Flow.prime ≤ num w :=
 larger_top _ _ _ h0 h1
theorem low_one (w : Triple) (h : w.z=1) (lt : w.y.toNat < high.toNat) :
  num w < Flow.prime:=by rw [num,h];exact less_one _ _ lt
theorem above_one (w : Triple) (h : w.z=1) (le : high.toNat ≤ w.y.toNat) (ne : w.y ≠ high) :
  Flow.prime ≤ num w:=by rw [num,h];exact larger_mid _ _ le ne
theorem nonzero (w : Triple) (h : w.z=1) (same : w.y=high) (nz : w.x ≠ 0) :
  Flow.prime ≤ num w:=by rw [num,h,same];exact carry_lo _ nz
theorem below (w : Triple) (h : w.z=1) (same : w.y=high) (zero : w.x=0) :
  num w < Flow.prime:=by rw [num,h,same,zero];decide +kernel
end A156.KG.Poly
end
section
namespace A156.KG.Poly
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
attribute [local irreducible] keygenImage scanImage
def adj (z : Site) (p : Nat):=p + (match z with | .key=>0 | .scan=>20)
def point (z : Site) (p : Nat):=z.addr (adj z p)
def Here (z : Site) (p : Nat) (s : MachineState):=s.pc=point z p
def evaluate (z : Site) (p n : Nat):=evalAt z (adj z p) n
def indexReg : Site→ Reg | .key => .x9 | .scan => .x19
def maskReg : Site→ Reg | .key => .x22 | .scan => .x23
def temps : Site→ List Reg
 | .key=>[.x7,.x8,.x14,.x15,.x30,.x31]
 | .scan=>[.x7,.x8,.x9,.x17,.x18,.x31]
def mulRegs (z : Site):=maskReg z :: temps z
def polyRegs (z : Site):=[indexReg z,.x10,.x11,.x12] ++ mulRegs z
def held (z : Site) (s : MachineState) : Triple :=
 match z with
 | .key=>⟨s.getReg .x30,s.getReg .x31,s.getReg .x15⟩
 | .scan=>⟨s.getReg .x9,s.getReg .x18,s.getReg .x17⟩
def acc (s : MachineState) : Triple :=
 ⟨s.getReg .x10,s.getReg .x11,s.getReg .x12⟩
def mask (z : Site) (s : MachineState):=s.getReg (maskReg z)
def index (z : Site) (s : MachineState):=s.getReg (indexReg z)
def mulArg (s : MachineState):=s.getReg .x5
def H (s : MachineState):=s.getReg .x16 + 0xffffffffffffff16#64
def hit (z : Site) (s : MachineState):=mask z s &&& mulArg s
def loadAt (s : MachineState) (addr : Word) : Triple :=
 ⟨s.getMem addr,s.getMem (addr+8#64),s.getMem (addr+16#64)⟩
def Readable (a : Word):=accessValid (a+16#64) 8=true ∧
  accessValid (a+8#64) 8=true∧accessValid (a+0#64) 8=true
def coeffAddr (z : Site) (s : MachineState) :=
 s.getReg z.coeffReg + prev (index z s) * s.getReg z.pitchReg
def doubled (z : Site) (s : MachineState):=dbl (held z s)
def added (z : Site) (s : MachineState):=plus (held z s) (acc s)
def advanced (z : Site) (s : MachineState):=plus (loadAt s (coeffAddr z s)) (held z s)
structure Silent (z : Site) (rs : List Reg) (s t : MachineState) (n c : Nat) : Prop where
 run : Steps z.image s n c t
 keep : RegsPreserved rs s t
 mem : ∀ a : Word,t.getMem a=s.getMem a
variable {z : Site} {rs : List Reg} {s t u : MachineState} {n m c d : Nat}
theorem Silent.trans (a : Silent z rs s t n c) (b : Silent z rs t u m d) :
  Silent z rs s u (n+m) (c+d) :=
 ⟨a.run.trans b.run,fun r h=>(b.keep r h).trans (a.keep r h),
  fun x=>(b.mem _).trans (a.mem x)⟩
theorem Silent.widen {rs' : List Reg} (a : Silent z rs s t n c) (sub : ∀ r ∈ rs, r ∈ rs') :
    Silent z rs' s t n c := ⟨a.run,a.keep.mono sub,a.mem⟩
theorem silent_at {p : Nat} {r : Result} (eq : evaluate z p n=some r)
    (lo : 4096 ≤ adj z p) (hi : adj z p + 4*n ≤ 10000) (al : adj z p % 4=0)
    (pc : Here z p s) (ok : r.obligs s) (steps : r.steps=n) (cycles : r.cycles=c)
    (pr : regFilePreserved rs r.st.regs=true) (mem : r.st.mem=[]) :
    Silent z rs s (r.toState s) n c :=
  ⟨(run_at eq lo hi al s pc ok).of_eq steps cycles,
    SymState.regsPreserved pr s _,fun x=>by rw [Result.toState_getMem,mem];rfl⟩
theorem Silent.toMul (a : Silent z (temps z) s t n c) : Silent z (mulRegs z) s t n c :=
 a.widen (fun _ h=>List.mem_cons_of_mem _ h)
theorem Silent.toPoly (a : Silent z (mulRegs z) s t n c) : Silent z (polyRegs z) s t n c :=
 a.widen (fun _ h=>List.mem_append_right _ h)
theorem Silent.acc (a : Silent z (mulRegs z) s t n c) : acc t=acc s:=by
 rw [Poly.acc,Poly.acc,a.keep .x10 (by cases z <;> decide),a.keep .x11 (by cases z <;> decide),
   a.keep .x12 (by cases z <;> decide)]
theorem Silent.mask (a : Silent z (temps z) s t n c) : mask z t=mask z s :=
 a.keep _ (by cases z <;> decide)
theorem Silent.index (a : Silent z (mulRegs z) s t n c) : index z t=index z s :=
 a.keep _ (by cases z <;> decide)
theorem Silent.arg (a : Silent z (polyRegs z) s t n c) : mulArg t=mulArg s :=
 a.keep _ (by cases z <;> decide)
structure Constants (z : Site) (s : MachineState) : Prop where
 unit : z.unit s=1
 high0 : H s=high
 modulus : z.m s=high
theorem Silent.constants (a : Silent z (polyRegs z) s t n c) (h : Constants z s) :
   Constants z t :=
 ⟨(a.keep _ (by cases z <;> decide)).trans h.unit,by
   rw [H,a.keep _ (by cases z <;> decide)];exact h.high0,
  (a.keep _ (by cases z <;> decide)).trans h.modulus⟩
end A156.KG.Poly
end
section
namespace A156.KG.Poly
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
attribute [local irreducible] keygenImage scanImage
shrincs_block key5492:=evaluate .key 5492 1
shrincs_block scn5492:=evaluate .scan 5492 1
def st5492 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5492.res.toState s
 | .scan=>scn5492.res.toState s
theorem run5492 {z : Site} {s : MachineState} (pc : Here z 5492 s) :
    Silent z (polyRegs z) s (st5492 z s) 1 1:=by
  cases z
  · exact silent_at key5492 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5492 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5496:=evaluate .key 5496 5
shrincs_block scn5496:=evaluate .scan 5496 5
def st5496 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5496.res.toState s
 | .scan=>scn5496.res.toState s
theorem run5496 {z : Site} {s : MachineState} (pc : Here z 5496 s) :
    Silent z (mulRegs z) s (st5496 z s) 5 5:=by
  cases z
  · exact silent_at key5496 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5496 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5548:=evaluate .key 5548 2
shrincs_block scn5548:=evaluate .scan 5548 2
def st5548 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5548.res.toState s
 | .scan=>scn5548.res.toState s
theorem run5548 {z : Site} {s : MachineState} (pc : Here z 5548 s) :
    Silent z (mulRegs z) s (st5548 z s) 2 2:=by
  cases z
  · exact silent_at key5548 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5548 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
shrincs_block key5668:=evaluate .key 5668 2
shrincs_block scn5668:=evaluate .scan 5668 2
def st5668 (z : Site) (s : MachineState) : MachineState :=
 match z with
 | .key=>key5668.res.toState s
 | .scan=>scn5668.res.toState s
theorem run5668 {z : Site} {s : MachineState} (pc : Here z 5668 s) :
    Silent z (temps z) s (st5668 z s) 2 2:=by
  cases z
  · exact silent_at key5668 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
  · exact silent_at scn5668 (by decide) (by decide) (by decide) pc trivial rfl rfl rfl rfl
end A156.KG.Poly
end
section
namespace A156.KG.Poly
open A156.KG
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyExit
def maskAt : Nat→ Word
 | 0=>0
 | k+1=>BitVec.ofNat 64 (2^k)
def down (x : Word):=(wordResult .srl (x.truncate 32) 1).signExtend 64
def bit (x k : Nat) : Nat:=x / 2^k % 2
def mulPc (k : Nat):=if k=0 then 5780 else 5556
theorem step_mask (k : Nat) (hk : k < 7) :
  down (maskAt (k+1))=maskAt k∧((maskAt k == 0)=true ↔ k=0) ∧
   (maskAt (k+1)).toNat=2^k:=by
 have hh : ∀ i : Fin 7,
   down (maskAt (i.val+1))=maskAt i.val∧((maskAt i.val == 0)=true ↔ i.val=0) ∧
   (maskAt (i.val+1)).toNat=2^i.val:=by decide +kernel
 exact hh ⟨k,hk⟩
theorem bit_bound (x k : Nat) : bit x k < 2:=Nat.mod_lt _ (by decide)
theorem test_bit (x : Word) (k : Nat) (hk : k < 7) :
   ((maskAt (k+1) &&& x) == 0)=true ↔ bit x.toNat k=0:=by
 rw [beq_iff_eq,← BitVec.toNat_inj,BitVec.toNat_and,(step_mask k hk).2.2,
   Nat.two_pow_and,show (0 : Word).toNat=0 by rfl,Nat.testBit_eq_decide_div_mod_eq]
 have hv:=bit_bound x.toNat k
 unfold bit at hv ⊢
 all_goals
   have hp : 0 < 2^k:=Nat.pow_pos (by decide)
   by_cases h : x.toNat / 2^k % 2=1
   · rw [decide_eq_true h,show true.toNat=1 by rfl,Nat.mul_one]
     omega
   · rw [decide_eq_false h,show false.toNat=0 by rfl,Nat.mul_zero]
     omega
theorem expand_bit (x k a : Nat) :
   (2 * (x / 2^(k+1) * a % Flow.prime) + bit x k * a) % Flow.prime =
      (x / 2^k * a) % Flow.prime:=by
 have h:=Nat.div_add_mod (x / 2^k) 2
 rw [Nat.div_div_eq_div_mul,← Nat.pow_succ] at h
 rw [Nat.add_mod,Nat.mul_mod_mod,← Nat.add_mod,← Nat.mul_assoc,
     ← Nat.add_mul,bit,h]
variable {z : Site} {s : MachineState} {k : Nat}
theorem step_pc (hk : k < 7) (hm : mask z s=maskAt (k+1)) :
   Here z (mulPc k) (st5548 z s)∧mask z (st5548 z s)=maskAt k ∧
   held z (st5548 z s)=held z s:=by
 have e : (st5548 z s).pc =
     if down (mask z s) == 0 then point z 5780 else point z 5556:=by cases z <;> rfl
 have f : mask z (st5548 z s)=down (mask z s):=by cases z <;> rfl
 rw [hm,(step_mask _ hk).1] at e f
 refine ⟨?_,f,by cases z <;> rfl⟩
 rw [Here,e,mulPc]
 by_cases h : k=0
 · rw [if_pos h,if_pos ((step_mask k hk).2.1.mpr h)]
 · rw [if_neg h,if_neg (mt (step_mask k hk).2.1.mp h)]
end A156.KG.Poly
end
