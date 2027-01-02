-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.FieldSteps
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.PrefixLimit
import ShrincsGolfCandidate.CamusA156.Scheme.Decode.Stage78Emit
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
    (bound : blocks x.1 ≤ 2244)
    (pre : ∃ rest,x.1 =
      (Cached.observe h (execute verifyImage CYCLE_LIMIT s) [] 0 0).1 ++ rest) :
    (Cached.observe h (execute verifyImage CYCLE_LIMIT s) [] 0 0).2.cycles ≤ 547200:=by
  let p:=execute verifyImage CYCLE_LIMIT s
  obtain ⟨rest,eq⟩:=pre
  change x.1=Yukon.log h p ++ rest at eq
  have price:=local_price (im:=verifyImage) rfl h CYCLE_LIMIT s pc d
  change (evalWithAnswerFn h p).cycles ≤ 91382 + 203 * (evalWithAnswerFn h p).compressions at price
  have paid : (evalWithAnswerFn h p).compressions=blocks (Yukon.log h p) :=
    (Yukon.interpreter h verifyImage CYCLE_LIMIT s).1
  have log_le : blocks (Yukon.log h p) ≤ 2244:=by
    rw [eq] at bound
    simp only [blocks,List.map_append,List.sum_append] at bound
    exact Nat.le_trans (Nat.le_add_right _ _) bound
  rw [paid] at price
  simp only [Cached.observe,Execution.charge,Nat.zero_add]
  change (evalWithAnswerFn h p).cycles ≤ 547200
  omega
theorem settle_cut (pc : s.pc=4096) (d : Disciplined h verifyImage s)
  (bound : blocks x.1 ≤ 2244) (done : Settles h s x) :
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
  (by decide : 547200 < 0+CYCLE_LIMIT)))).trans eq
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
  {pk : PublicKey} {sig : Bytes 2736} {v : Codec.CodecValue}
def answer (s : MachineState) : Option Unit :=
 if s.getReg .x10=0 then some () else none
theorem leave_result (h : Hash) (pc : s.pc=0x1070)
   (sp : s.getReg .x2=word 0xfbc250) (fuel : Nat) :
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
    (pc : t.pc=0x1070) (sp : t.getReg .x2=word 0xfbc250) :
    Settles h s (qs,answer t):=by
  have done : Settles h t ([],answer t):=⟨19,leave_result h pc sp⟩
  simpa only [prepend,List.append_nil] using before_walk path done
theorem malformed (h : Hash) (pc : s.pc=0x1064)
   (sp : s.getReg .x2=word 0xfbc250) (bad : s.getReg .x10 ≠ 0) (fuel : Nat) :
   resultAt h (fuel+22) s=([],none):=by
 obtain ⟨addr,ptr,status,_⟩:=parsed_reg s
 rw [if_neg bad] at addr
 rw [show fuel+22 = fuel+19+3 by omega, silent (parsed_steps s pc),
   leave_result h addr (ptr.trans sp),answer,status,if_neg (by decide : (10:Word) ≠ 0)]
theorem parsed_good (pc : s.pc=0x1064)
  (sp : s.getReg .x2=word 0xfbc250) (ok : s.getReg .x10=0)
  (keep : Entry.Kept s m pk sig) :
  Steps verifyImage s 3 3 (parsedState s) ∧
  (parsedState s).pc=0x10b4 ∧
  (parsedState s).getReg .x2=word 0xfbc250 ∧
  Entry.Kept (parsedState s) m pk sig∧(parsedState s).getMem=s.getMem:=by
 obtain ⟨addr,ptr,_,mem⟩:=parsed_reg s
 rw [if_pos ok] at addr
 refine ⟨parsed_steps s pc,addr,ptr.trans sp,?_,mem⟩
 exact keep.keep (lo:=2828) (hi:=2828) (fun a _=>congrFun mem a) (by decide) (by decide)
def DecodePath (Payload : Codec.CodecValue→ MachineState→ Prop) : Prop :=
 ∀ m pk sig,∃ t n c,Steps verifyImage (reading m pk sig) n c t ∧
  t.pc=0x1064∧t.getReg .x2=word 0xfbc250 ∧
  match Codec.decode sig with
  | none=>t.getReg .x10 ≠ 0
  | some v=>t.getReg .x10=0∧t.getReg .x8=word 0xfbc450∧Entry.Kept t m pk sig∧Payload v t
def GoodPath (Payload : Codec.CodecValue→ MachineState→ Prop) : Prop :=
 ∀ m pk sig v,Codec.decode sig=some v→
  ∀ s : MachineState,s.pc=0x10b4→ s.getReg .x2=word 0xfbc250→
   s.getReg .x8=word 0xfbc450→ Entry.Kept s m pk sig→ Payload v s→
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
  (submitted (impl key sign verifyImage)).VerificationCycles 547200 ∧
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
private theorem base_lt {x n : Nat} (h : 0xfbc2e0 ≤ x∧x+n ≤ 0xfbd680)
    (hp : 0 < n) : 0xfbc2e0 ≤ x∧x < 0xfbd680 :=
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
  (A156.Assembly.candidate scanImage).VerificationCycles 547200 ∧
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
 ∀ k,8*k < 272768→ s.getMem (word (0xfbd680 + 8*k)) =
  bytesToWordLE ((verifyImage.data.drop (8*k)).take 8)
theorem aligned_data (k : Nat) (hk : 8*k < 272768) :
   let a:=word (0xfbd680 + 8*k)
   alignToDword a=a∧0xfbd680 ≤ a.toNat:=by
 have eq : (word (0xfbd680 + 8*k)).toNat=0xfbd680 + 8*k:=by
   rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
 constructor
 · apply BitVec.eq_of_toNat_eq
   rw [alignToDword_toNat,eq]
   omega
 · rw [eq];omega
theorem static_frame {s t : MachineState} (keep : StaticData s)
    (outer : Entry.Outside 0xfbc3f0 0xfbc450 s t) : StaticData t:=by
  intro k hk
  have h:=(aligned_data k hk).2
  exact (outer _ (.inr (by omega))).trans (keep k hk)
variable (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey)
  (sig : Bytes 2736) (h : Hash) {s t : MachineState} {l : Nat}
theorem ordinary_readonly {i : Instruction} {a : Word}
    (path : Reach h verifyImage (Data.start key sign m pk sig) s l)
    (large : 0xfbd680 ≤ a.toNat) (normal : ordinaryStep s i=some t)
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
