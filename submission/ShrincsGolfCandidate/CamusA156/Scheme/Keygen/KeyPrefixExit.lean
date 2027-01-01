-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OracleVerification16
import ShrincsGolfCandidate.CamusA156.Scheme.Security.Assembly
import ShrincsGolfCandidate.CamusA156.Scheme.Security.ControlSuccs
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.DirectMeter
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TopSepCost
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OraclePlan
import ShrincsGolfCandidate.CamusA156.Scheme.Security.MatcherFrozenJoint
import ShrincsGolfCandidate.CamusA156.Scheme.Images.Layout
import ShrincsGolfCandidate.Upstream.Rv64Machine
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2000000
set_option maxRecDepth 35000
section
namespace A156.KeyPrefix
open A156.Images A156.Yukon ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open A156.Paid A156.Trace OracleComp
attribute [local irreducible] keygenImage Riscv.execute
abbrev Result:=Log × Option Flow.Key
def decode (v : Execution) : Option Flow.Key :=
 if v.exit = .success then some (readBuffer v.state 32 16) else none
def finish (p : Cached.Observation) : Result:=(p.1,decode p.2)
def withCalls (qs : Log) (w : Result) : Result:=(qs ++ w.1,w.2)
theorem cancel (qs : Log) {x y : Result} : withCalls qs x=withCalls qs y ↔ x=y:=by
  simp [withCalls,Prod.ext_iff]
def post (h : Hash) (sk : SecretKey) : Result :=
 finish (Cached.observe h (Riscv.execute keygenImage (CYCLE_LIMIT-148) (done4 h sk)) [] 0 0)
def suffix {A : Type} (h : Hash) : Nat→ Flow.Job A→ Flow.Job A
  | 0,p=>p
  | _+1,.done v => .done v
  | n+1,.ask q k=>suffix h n (k (h q))
def afterFive (h : Hash) (sk : SecretKey) :=
 suffix h 5 (Port.reference (.keygen sk))
def Begins {A B : Type} (p : Flow.Job A) (q : Flow.Job B) :=
  ∃ k : A→ Flow.Job B,q=link p k
theorem before_link {A B C : Type} {p : Flow.Job A} {q : Flow.Job B} {u : B→ Flow.Job C}
    (hp : Begins p q) : Begins p (link q u):=by
  rcases hp with ⟨f,rfl⟩
  refine ⟨fun x=>link (f x) u,?_⟩
  induction p with
  | done=>rfl
  | ask x k ih=>simp only [link]; congr 1; funext v; exact ih v
theorem skip_link {A B : Type} (p : Flow.Job A) (f : A→ Flow.Job B) (h : Hash) :
    suffix h (play h p).1.length (link p f)=f (play h p).2:=by
  induction p with
  | done=>rfl
  | ask x k ih=>simp only [play,List.length_cons,link,suffix]; exact ih _
def firstFive (sk : SecretKey) :=
 Flow.series (fun j=>Flow.query (request sk j)) 5 0
theorem begins (sk : SecretKey) :
  Begins (firstFive sk) (Port.reference (.keygen sk)):=by
 rw [Port.reference,Frozen.generate,Frozen.retained,Frozen.witnessRows,Flow.topRows,
  Flow.series,Flow.topGroup]
 iterate 5 apply before_link
 exact ⟨_,rfl⟩
theorem reference_prefix (h : Hash) (sk : SecretKey) :
  play h (Port.reference (.keygen sk)) =
   withCalls (queries h sk) (play h (afterFive h sk)):=by
 obtain ⟨k,e⟩:=begins sk
 have q : (play h (firstFive sk)).1=queries h sk:=by rfl
 have n : (play h (firstFive sk)).1.length=5:=by rw [q]; rfl
 have a:=skip_link (firstFive sk) k h
 rw [n] at a
 unfold afterFive
 rw [e,a,play_link]
 dsimp only [withCalls]
 rw [q]
 rfl
theorem start_view (sub : Submission) (p : Program) (sk : Input sub.sizes p) (h : Hash) :
  (Yukon.log h (sub.run p sk),(evalWithAnswerFn h (sub.run p sk)).output) =
   let raw:=Cached.observe h (execute (sub.image p) CYCLE_LIMIT (initialState sub p sk)) [] 0 0
   (raw.1,if raw.2.exit = .success then some (readOutput sub.sizes sub.layout p raw.2.state)
      else none):=by
 simp only [Submission.run,log_bind,log_pure,List.append_nil,evalWithAnswerFn_bind,
  evalWithAnswerFn_pure,Cached.observe,List.reverse_nil,List.nil_append,Execution.charge]
 rfl
theorem machine_prefix (h : Hash) (sk : SecretKey) :
   (Yukon.log h (machineRun (solo keygenImage) (.keygen sk)),
     (evalWithAnswerFn h (machineRun (solo keygenImage) (.keygen sk))).output.map
       (returned (.keygen sk)))=withCalls (queries h sk) (post h sk):=by
 have w:=congrArg finish (prefix_run h sk (CYCLE_LIMIT-148))
 rw [show CYCLE_LIMIT-148+148=CYCLE_LIMIT by decide] at w
 refine Eq.trans ?_ (w.trans ?_)
 · let sub := submitted (solo keygenImage)
   change (Yukon.log h (sub.run .keygen sk),
     Option.map (id : PublicKey→ PublicKey) (evalWithAnswerFn h (sub.run .keygen sk)).output)=_
   rw [Option.map_id]
   exact start_view sub .keygen sk h
 · simp only [finish,Cached.observe,decode,Execution.charge,withCalls,post,
     List.reverse_reverse,List.reverse_nil,List.nil_append]
   rfl
def Residual : Prop := ∀ sk h,post h sk=play h (afterFive h sk)
theorem reduce : Assembly.GenSimulation ↔ Residual:=by
 unfold Assembly.GenSimulation Agrees Residual
 apply forall_congr'
 intro sk
 apply forall_congr'
 intro h
 rw [machine_prefix,reference_prefix]
 exact cancel _
end A156.KeyPrefix
end
section
namespace A156.KeyExit
open A156.Images A156.KeyPrefix ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
def fp : Word:=16776912
def out : Word:=16776920
def src : Word:=16777000
def ra : Word:=16777128
def init : SymState:={ SymState.init with regs:=SymState.init.regs.set .x2 (.c fp) }
def outInit : SymState:={ init with regs:=init.regs.set .x12 (.c out) }
def copyInit : SymState:={ outInit with mem:=[(⟨none,ra⟩,.c 4104)] }
shrincs_block root:=symRunAux {} (cut 6724 28) 6724 28 init
theorem body (s : MachineState) (pc : s.pc=6724) (sptr : s.getReg .x2=fp) :
   Steps keygenImage s 27 27 (root.res.toState s) ∧
   fetch keygenImage (root.res.toState s)=some (.base .ECALL):=by
 have e:=symRunAux_sound {} keygenImage s _ _ _ _ _ root
   (at_cut _ _ (by decide) (by decide) (by decide))
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 have eq : init.toState s 6724=s:=by
   unfold init
   rw [← pc,← SymState.toState_setReg,SymState.init_toState]
   exact set_same _ _ _ (by decide) sptr
 rw [eq] at e
 exact ⟨e.1,e.2.2 rfl⟩
end A156.KeyExit
end
section
namespace A156.KeyExit
open A156.Images A156.KeyPrefix ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyBytes
open A156.Flow
attribute [local irreducible] keygenImage
def headerNat (x y : Node):=hdr 0 3 3 0 8 0 (hi [x,y])
def hiWord (x y : Word) :=
 ((((y <<< (1 : Nat)) &&& 2) ||| (x &&& 1)) <<< (40 : Nat)) ||| 2147496704
theorem last_cases (x : Node) : x.toNat / 2^128=0∨x.toNat / 2^128=1:=by
 have hh:=x.isLt
 omega
theorem header_eq (x y : Node) :
  hiWord (x.extractLsb' 128 64) (y.extractLsb' 128 64) = BitVec.ofNat 64 (headerNat x y) := by
 have h (z : Node) : z.extractLsb' 128 64 = BitVec.ofNat 64 (z.toNat / 2^128) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
 rw [h x,h y]
 simp only [headerNat,hi]
 rcases last_cases x with hx|hx <;> rcases last_cases y with hy|hy <;>
  rw [hx,hy] <;> decide +kernel
def middle (x y : Node):=y.setWidth 128 ++ x.setWidth 128
theorem payload_eq (x y : Node) : payload [x,y]=(middle x y).toNat:=by
 simp only [middle,payload,BitVec.toNat_append,BitVec.toNat_setWidth,
   Nat.mul_zero,Nat.add_zero]
 rw [← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt x.toNat (by decide : 0 < 2^128)) _,
     Nat.shiftLeft_eq,Nat.mul_comm,Nat.add_comm]
theorem packRoot (p : BitVec 256) (a : Nat) (ha : a < 2^64) :
   BitVec.ofNat 512 (a+p.toNat*2^128) =
     (p ++ (0#64 ++ BitVec.ofNat 64 a)).setWidth 512:=by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_ofNat,BitVec.toNat_setWidth]
 apply congrArg (fun n=>n % 2^512)
 rw [BitVec.toNat_append,BitVec.toNat_append]
 change a+p.toNat*2^128=p.toNat <<< 128 ||| ((0 <<< 64) ||| (a % 2^64))
 rw [Nat.zero_shiftLeft,Nat.zero_or,Nat.mod_eq_of_lt ha]
 exact (Nat.add_comm _ _).trans <| (congrArg (· + a)
   (Nat.shiftLeft_eq p.toNat 128).symm).trans
     (Nat.shiftLeft_add_eq_or_of_lt (lt_trans ha (by decide : 2^64 < 2^128)) _)
def encodedRoot (x y : Node) :=
 (middle x y ++ (0#64 ++ BitVec.ofNat 64 (headerNat x y))).setWidth 512
theorem encoded_root (x y : Node) : rootKey (x,y)=asQuery (encodedRoot x y):=by
 have hh : headerNat x y < 2^64:=by unfold headerNat hdr; omega
 have h0 : headerNat x y + 0%2^64*2^64 + payload [x,y]*2^128 =
   headerNat x y + (middle x y).toNat*2^128:=by rw [payload_eq]; simp
 exact (congrArg Flow.one h0).trans (congrArg asQuery (packRoot _ _ hh))
def rootWord (x y : Node) : Nat→ Word
 | 0=>BitVec.ofNat 64 (headerNat x y)
 | 2 => x.extractLsb' 0 64
 | 3 => x.extractLsb' 64 64
 | 4 => y.extractLsb' 0 64
 | 5 => y.extractLsb' 64 64
 | _=>BitVec.ofNat 64 0
theorem extract_root (x y : Node) (k : Nat) (hk : k < 8) :
   (encodedRoot x y).extractLsb' (64*k) 64 = rootWord x y k := by
 unfold encodedRoot middle
 apply BitVec.eq_of_getLsbD_eq
 intro i hi
 rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth,BitVec.getLsbD_append]
 interval_cases k <;> simp only [rootWord,BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth,
   BitVec.getLsbD_append,hi,decide_true,Bool.true_and]
 all_goals first | rfl | (simp (disch:=omega) [BitVec.getLsbD_of_ge])
 · simp [show i < 512 by omega,show i < 128 by omega,hi]
 · omega
 · simp [show 128+i < 512 by omega,show i < 128 by omega]
 · simp [show 192+i < 512 by omega,show ¬192+i < 128 by omega,
     show 192+i-128=64+i by omega,show 64+i < 128 by omega]
 · simp [show 256+i < 512 by omega,show ¬256+i < 128 by omega,
     show 256+i-128=128+i by omega,show ¬128+i < 128 by omega,
     show 128+i-128=i by omega,show i < 128 by omega]
 · simp [show 320+i < 512 by omega,show ¬320+i < 128 by omega,
     show 320+i-128=192+i by omega,show ¬192+i < 128 by omega,
     show 192+i-128=64+i by omega,show 64+i < 128 by omega]
 · intro _ _
   split <;> (try intro) <;> omega
 · omega
end A156.KeyExit
end
section
namespace A156.KeyExit
open A156.Images A156.KeyPrefix ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
shrincs_block output:=pathRun {} keygenImage 0 169 6836 copyInit
theorem copyInit_ok (s : MachineState) (pc : s.pc=6836) (sptr : s.getReg .x2=fp)
   (ptr : s.getReg .x12=out) (ret : s.getMem ra=4104) :
   copyInit.toState s 6836=s:=by
 have initOK : outInit.toState s 6836=s:=by
   unfold outInit init
   rw [← pc,← SymState.toState_setReg,← SymState.toState_setReg,SymState.init_toState,
       set_same _ _ _ (by decide) (show s.getReg .x2=(E.c fp).eval s from sptr)]
   exact set_same _ _ _ (by decide) ptr
 refine Eq.trans (SymState.toState_congr (σ:=copyInit) (s:=s) (σ':=outInit) rfl ?_ _) initOK
 funext x
 change (if x=ra then (4104 : Word) else s.getMem x)=s.getMem x
 split
 · next h=>rw [h,ret]
 · rfl
theorem copy_steps (s : MachineState) (pc : s.pc=6836) (sptr : s.getReg .x2=fp)
   (ptr : s.getReg .x12=out) (ret : s.getMem ra=4104) :
   Steps keygenImage s 168 168 (output.res.toState s) ∧
   fetch keygenImage (output.res.toState s)=some (.base .ECALL):=by
 have e:=pathRun_sound {} keygenImage 0 s _ _ _ _ output
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 rw [copyInit_ok s pc sptr ptr ret] at e
 exact ⟨e.1,e.2.2 rfl⟩
end A156.KeyExit
end
section
namespace A156.KeyExit
open A156.Images A156.KeyPrefix ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyBytes
theorem execute_halt {image : Image} {s : MachineState} (fuel : Nat)
    (hf : fetch image s=some (.base .ECALL)) (ht0 : s.getReg .x5=1#64) :
    Riscv.execute image (fuel + 1) s =
      pure { exit := if s.getReg .x10 = 0 then .success else .failure,
             state:=s,cycles:=1,compressions:=0 }:=by
  simp [Riscv.execute,hf,ht0]
private theorem getLsbD_mask8 (j : Nat) (hj : j < 64) : (0xFF#64).getLsbD j=decide (j < 8):=by
 have : 0xFF#64=BitVec.ofNat 64 (2 ^ 8 - 1):=rfl
 rw [this,BitVec.getLsbD_ofNat]; simp only [hj,decide_true,Bool.true_and,Nat.testBit_two_pow_sub_one]
theorem replaceByte_getLsbD (w : Word) (pos : Nat) (b : BitVec 8) (hpos : pos < 8)
   (j : Nat) (hj : j < 64) :
   (replaceByte w pos b).getLsbD j =
     if pos * 8 ≤ j∧j < pos * 8 + 8 then b.getLsbD (j - pos * 8) else w.getLsbD j:=by
 unfold replaceByte
 simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,
   BitVec.getLsbD_shiftLeft,BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,hj,
   decide_true,Bool.true_and]
 by_cases h1 : pos * 8 ≤ j
 · have hsublt : j - pos * 8 < 64 := by omega
   have hnotlt : ¬ (j < pos * 8):=by omega
   rw [getLsbD_mask8 (j - pos * 8) hsublt]
   by_cases h2 : j < pos * 8 + 8
   · simp [h1,h2,hnotlt,hsublt,show j - pos * 8 < 8 by omega]
   · have hb0 : b.getLsbD (j - pos * 8) = false := BitVec.getLsbD_of_ge b _ (by omega)
     simp [h1,h2,hnotlt,show ¬ (j - pos * 8 < 8) by omega,hb0]
 · simp [h1,show j < pos * 8 by omega]
theorem writeHash_getMem_words (s : MachineState) (ans : BitVec 256) :
   (writeHash s ans).getMem (s.getReg .x12) = ans.extractLsb' 0 64 ∧
   (writeHash s ans).getMem (s.getReg .x12 + 8#64) = ans.extractLsb' 64 64 ∧
   (writeHash s ans).getMem (s.getReg .x12 + 16#64) = ans.extractLsb' 128 64 ∧
   (writeHash s ans).getMem (s.getReg .x12 + 24#64) = ans.extractLsb' 192 64 := by
 unfold writeHash
 simp only [MachineState.getMem_setPC,MachineState.writeWords]
 generalize s.getReg .x12=d
 have hne8 : d ≠ d + 8#64:=by intro h; have:=congrArg (· - d) h; simp at this
 have hne16 : d ≠ d + 16#64:=by intro h; have:=congrArg (· - d) h; simp at this
 have hne24 : d ≠ d + 24#64:=by intro h; have:=congrArg (· - d) h; simp at this
 have hne8_16 : d + 8#64 ≠ d + 16#64:=by intro h; have:=congrArg (· - d) h; simp at this
 have hne8_24 : d + 8#64 ≠ d + 24#64:=by intro h; have:=congrArg (· - d) h; simp at this
 have hne16_24 : d + 16#64 ≠ d + 24#64:=by intro h; have:=congrArg (· - d) h; simp at this
 have h8 : (d + 8 : Word)=d + 8#64:=rfl
 have ha1 : d + 8#64 + 8=d + 16#64:=by rw [BitVec.add_assoc]; rfl
 have ha2 : d + 16#64 + 8=d + 24#64:=by rw [BitVec.add_assoc]; rfl
 rw [h8,ha1,ha2]
 refine ⟨?_,?_,?_,?_⟩
 · rw [MachineState.getMem_setMem_ne hne24,MachineState.getMem_setMem_ne hne16,
     MachineState.getMem_setMem_ne hne8,MachineState.getMem_setMem_eq]
 · rw [MachineState.getMem_setMem_ne hne8_24,MachineState.getMem_setMem_ne hne8_16,
     MachineState.getMem_setMem_eq]
 · rw [MachineState.getMem_setMem_ne hne16_24,MachineState.getMem_setMem_eq]
 · exact MachineState.getMem_setMem_eq
theorem read_pk (t : MachineState) (ans : BitVec 256) (h0 : t.getMem 32#64 = ans.extractLsb' 0 64) (h1 : t.getMem 40#64 = ans.extractLsb' 64 64) :
   readBuffer t 32 16=Flow.pkOf ans:=by
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 rw [readBuffer_getLsbD t 32 16 i hi]
 have hb:=getByte_aligned_eq t 32#64 (by decide) (i / 64) (i % 64 / 8) (by omega) (by simp; omega)
 rw [show (32#64 : Word).toNat + (8 * (i / 64) + i % 64 / 8)=32 + i / 8 by simp; omega] at hb
 rw [hb,extractByte_getLsbD,show i % 64 / 8 * 8 + i % 8=i % 64 by omega]
 have hw : t.getMem (32#64 + BitVec.ofNat 64 (8 * (i / 64))) = ans.extractLsb' (64 * (i / 64)) 64 := by
   rcases (show i / 64=0∨i / 64=1 by omega) with h | h <;> rw [h]
   exacts [h0,h1]
 rw [hw,BitVec.getLsbD_extractLsb',Flow.pkOf,BitVec.getLsbD_extractLsb']
 simp only [show i % 8 < 8 by omega, show i % 64 < 64 by omega, show i < 128 by omega, decide_true, Bool.true_and, Nat.zero_add,
   show 64 * (i / 64) + i % 64=i by omega]
def put (x old : Word) : Nat→ Word
 | 0=>old
 | n+1=>replaceByte (put x old n) n (extractByte x n)
theorem put_bit (x old : Word) (n : Nat) (hn : n ≤ 8) (j : Nat) (hj : j < n*8) :
   (put x old n).getLsbD j=x.getLsbD j:=by
 induction n with
 | zero=>omega
 | succ n ih =>
   rw [put,replaceByte_getLsbD _ _ _ (by omega) _ (by omega)]
   split
   · rw [extractByte_getLsbD, show n * 8 + (j - n * 8) = j by omega,
       show decide (j - n * 8 < 8)=true by exact decide_eq_true (by omega),Bool.true_and]
   · exact ih (by omega) (by omega)
theorem put_all (x old : Word) : put x old 8=x:=by
 apply BitVec.eq_of_getLsbD_eq
 exact fun j hj=>put_bit x old 8 (by decide) j hj
theorem low (s : MachineState) : (output.res.toState s).getMem 32=s.getMem out:=by
 change put (s.getMem out) (s.getMem 32) 8=_
 exact put_all _ _
theorem high (s : MachineState) : (output.res.toState s).getMem 40=s.getMem (out+8):=by
 change put (s.getMem (out+8)) (s.getMem 40) 8=_
 exact put_all _ _
theorem hash_output (s : MachineState) (p : s.getReg .x12=out) (a : BitVec 256) :
  readBuffer (output.res.toState (writeHash s a)) 32 16=Flow.pkOf a:=by
 have hh:=writeHash_getMem_words s a
 rw [p] at hh
 exact read_pk _ _ ((low _).trans hh.1) ((high _).trans hh.2.1)
end A156.KeyExit
end
section
namespace A156.KeyExit
open A156.Images A156.KeyPrefix ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyBytes
attribute [local irreducible] keygenImage
structure Frame (s : MachineState) (p : Flow.Pair) : Prop where
 pc : s.pc=6724
 ptr : s.getReg .x2=fp
 ret : s.getMem ra=4104
 x0 : s.getMem 16776952 = p.1.extractLsb' 0 64
 x1 : s.getMem 16776960 = p.1.extractLsb' 64 64
 x2 : s.getMem 16776968 = p.1.extractLsb' 128 64
 y0 : s.getMem 16776976 = p.2.extractLsb' 0 64
 y1 : s.getMem 16776984 = p.2.extractLsb' 64 64
 y2 : s.getMem 16776992 = p.2.extractLsb' 128 64
def ask (s : MachineState):=root.res.toState s
theorem words {s : MachineState} {p : Flow.Pair} (f : Frame s p) :
    ∀ i < 8,(ask s).getMem (src + BitVec.ofNat 64 (8*i))=rootWord p.1 p.2 i:=by
  intro i hi
  interval_cases i
  · change hiWord (s.getMem 16776968) (s.getMem 16776992)=_
    rw [f.x2,f.y2]
    exact header_eq _ _
  · rfl
  · exact f.x0
  · exact f.x1
  · exact f.y0
  · exact f.y1
  · rfl
  · rfl
theorem key_match {s : MachineState} {p : Flow.Pair} (f : Frame s p) :
    hashInput (ask s)=Flow.rootKey p:=by
  have arg : (ask s).getReg .x10=src:=rfl
  have len : (ask s).getReg .x11=64:=rfl
  unfold hashInput
  rw [arg,len,← Prod.eta p,encoded_root]
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact aligned_read (ask s) src 8 _ (by decide) (by decide)
    (fun i hi=>(words f i hi).trans (extract_root _ _ i hi).symm)
theorem admissible (s : MachineState) : hashArgumentsValid (ask s)=true:=by
 have arg : (ask s).getReg .x10=src:=rfl
 have len : (ask s).getReg .x11=64:=rfl
 have dst : (ask s).getReg .x12=out:=rfl
 unfold hashArgumentsValid
 rw [arg,len,dst]
 decide +kernel
def stop (s : MachineState) (a : BitVec 256) :=
 output.res.toState (writeHash (ask s) a)
theorem safe_return {s : MachineState} {p : Flow.Pair} (f : Frame s p) (a : BitVec 256) :
    Steps keygenImage (writeHash (ask s) a) 168 168 (stop s a) ∧
    fetch keygenImage (stop s a)=some (.base .ECALL):=by
  have keep : (ask s).getMem ra=s.getMem ra:=rfl
  have dst : (ask s).getReg .x12=out:=rfl
  apply copy_steps _ rfl rfl rfl
  rw [writeHash_getMem_ne,keep,f.ret] <;> rw [dst] <;> decide
end A156.KeyExit
end
section
namespace A156.KeyExit
open A156.Images A156.KeyPrefix ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyBytes
open A156.Paid A156.Cached OracleComp
attribute [local irreducible] keygenImage Riscv.execute
inductive Walk (im : Image) (h : Hash) :
   MachineState→ MachineState→ Log→ Nat→ Nat→ Nat→ Prop where
 | ordinary {s t k c} (hs : Steps im s k c t) : Walk im h s t [] k c 0
 | hash {s} (hf : fetch im s=some (.base .ECALL))
     (call : s.getReg .x5=0) (valid : hashArgumentsValid s=true) {q} (eq : hashInput s=q) :
     Walk im h s (writeHash s (h q)) [(q,h q)] 1
       (ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks
 | trans {s t u l l' n n' c c' b b'} (a : Walk im h s t l n c b)
     (d : Walk im h t u l' n' c' b') : Walk im h s u (l ++ l') (n+n') (c+c') (b+b')
variable {im : Image} {h : Hash} {s t : MachineState} {qs : Log} {k x y : Nat}
theorem Walk.run (w : Walk im h s t qs k x y) (fuel : Nat) (l : Log) (c b : Nat) :
   observe h (Riscv.execute im (fuel+k) s) l c b =
   observe h (Riscv.execute im fuel t) (qs.reverse ++ l) (c+x) (b+y):=by
 induction w generalizing fuel l c b with
 | ordinary st =>
   rw [st.execute,map_eq_bind_pure_comp,Function.comp_def,observe_next]
   rfl
 | @hash a hf call valid q eq =>
   rw [execute_hash _ hf call valid,eq]
   simp only [map_eq_bind_pure_comp,Function.comp_def]
   exact observe_hash h l c b q (fun v=>Riscv.execute im fuel (writeHash a v))
 | @trans a d e l1 l2 n n' x x' y y' left right ih ih' =>
   rw [show fuel+(n+n') = fuel+n'+n by omega, ih, ih',List.reverse_append,
     List.append_assoc,Nat.add_assoc,Nat.add_assoc]
theorem Walk.compress (w : Walk im h s t qs k x y) : y=blocks qs:=by
 induction w with
 | ordinary=>rfl
 | hash=>simp only [blocks,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]; rfl
 | trans _ _ ih ih' =>
  rw [ih,ih']
  simp only [blocks,List.map_append,List.sum_append]
end A156.KeyExit
end
section
namespace A156.KeyExit
open A156.Images A156.KeyPrefix ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyBytes
open A156.Paid A156.Cached OracleComp
attribute [local irreducible] keygenImage Riscv.execute
def finale (h : Hash) (p : Flow.Pair) : Log :=
 [(Flow.rootKey p,h (Flow.rootKey p))]
def finalState (s : MachineState) (h : Hash) (p : Flow.Pair) :=
 stop s (h (Flow.rootKey p))
theorem finish_walk {s : MachineState} {p : Flow.Pair} (f : Frame s p) (h : Hash) :
    Walk keygenImage h s (finalState s h p) (finale h p) 196 325 1:=by
  have b:=body _ f.pc f.ptr
  have a : Walk keygenImage h s (ask s) [] 27 27 0:=Walk.ordinary b.1
  have q:=Walk.hash (h:=h) (s:=ask s) b.2 rfl (admissible s) (key_match f)
  have t:=safe_return f (h (Flow.rootKey p))
  exact (a.trans q).trans (.ordinary t.1)
theorem finish_run {s : MachineState} {p : Flow.Pair} (f : Frame s p) (h : Hash)
    (fuel : Nat) (l : Log) (c b : Nat) :
    observe h (Riscv.execute keygenImage (fuel+197) s) l c b =
      (l.reverse ++ finale h p,⟨.success,finalState s h p,c+326,b+1⟩):=by
  have t:=safe_return f (h (Flow.rootKey p))
  have halt : (finalState s h p).getReg .x5=1:=rfl
  have zero : (finalState s h p).getReg .x10=0:=rfl
  rw [show fuel+197 = fuel+1+196 by omega,(finish_walk f h).run,
    execute_halt (s:=finalState s h p) _ t.2 halt,zero,if_pos rfl,observe_exit,List.reverse_append,List.reverse_reverse]
theorem bytes (s : MachineState) (p : Flow.Pair) (h : Hash) :
  readBuffer (finalState s h p) 32 16=Flow.pkOf (h (Flow.rootKey p)) :=
 hash_output (ask s) rfl _
end A156.KeyExit
end
section
namespace A156.KeyExit
open A156.Images A156.KeyPrefix ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyBytes
open A156.Paid A156.Trace A156.Cached OracleComp
attribute [local irreducible] keygenImage Riscv.execute
def mid (h : Hash) (sk : SecretKey) :=
 suffix h 5 (Frozen.retained (Flow.seedOf sk))
def middleLog (h : Hash) (sk : SecretKey):=(play h (mid h sk)).1
def pair (h : Hash) (sk : SecretKey):=Flow.root (Frozen.forget (play h (mid h sk)).2)
theorem begins_retained (sk : SecretKey) :
  Begins (firstFive sk) (Frozen.retained (Flow.seedOf sk)):=by
 rw [Frozen.retained,Frozen.witnessRows,Flow.topRows,Flow.series,Flow.topGroup]
 iterate 3 apply before_link
 exact ⟨_,rfl⟩
theorem retained_tail (h : Hash) (sk : SecretKey) :
  play h (Frozen.retained (Flow.seedOf sk)) =
   (queries h sk ++ middleLog h sk,(play h (mid h sk)).2):=by
 obtain ⟨k,e⟩:=begins_retained sk
 have q : (play h (firstFive sk)).1=queries h sk:=by rfl
 have n : (play h (firstFive sk)).1.length=5:=by rw [q]; rfl
 have a:=skip_link (firstFive sk) k h
 rw [n] at a
 unfold middleLog mid
 rw [e,a,play_link]
 dsimp only
 rw [q]
theorem retained_end (h : Hash) (r : Flow.Job Frozen.Matched) (a b : Log) (m : Frozen.Matched)
  (hr : play h r=(a ++ b,m)) :
  let u:=play h (link r (fun v => .ask (Flow.rootKey (Flow.root (Frozen.forget v))) (fun z => .done (Flow.pkOf z))))
  let pr:=Flow.root (Frozen.forget m)
  (u.1,some u.2)=withCalls a (b ++ finale h pr,some (Flow.pkOf (h (Flow.rootKey pr)))):=by
 rw [play_link,hr]
 simp only [play,withCalls,List.append_assoc]
 rfl
attribute [local irreducible] Frozen.retained mid
theorem reference_end (h : Hash) (sk : SecretKey) :
  play h (afterFive h sk) =
  (middleLog h sk ++ finale h (pair h sk),some (Flow.pkOf (h (Flow.rootKey (pair h sk))))):=by
 have a:=retained_end h _ _ _ _ (retained_tail h sk)
 have b:=(reference_prefix h sk).symm.trans (Port.gen_run h sk)
 exact (cancel (queries h sk)).mp (b.trans a)
end A156.KeyExit
end
section
namespace A156.KeyExit
open A156.Images A156.KeyPrefix ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyBytes
open A156.Paid A156.Cached OracleComp
def More (cutoff : Nat) (x y : Observation) : Prop :=
 (∃ more,y.1=x.1 ++ more)∧(x.2.cycles < cutoff→ x=y)
theorem More.self (n : Nat) (x : Observation) : More n x x :=
 ⟨⟨[],(List.append_nil _).symm⟩,fun _=>rfl⟩
theorem More.weaken {x y : Observation} {m n : Nat} (h : More n x y) (le : m ≤ n) :
    More m x y:=⟨h.1,fun lt=>h.2 (lt_of_lt_of_le lt le)⟩
theorem pos_cycles (i : Instruction) : 1 ≤ instructionCycles i:=by
 unfold instructionCycles
 split <;> decide
theorem more_fuel (im : Image) (h : Hash) (n m : Nat) (s : MachineState)
   (l : Log) (c b : Nat) :
   More (c+n)
     (observe h (Riscv.execute im n s) l c b)
     (observe h (Riscv.execute im (m+n) s) l c b):=by
 induction n generalizing s l c b with
 | zero =>
   rw [Riscv.execute,observe_exit]
   exact ⟨⟨_,rfl⟩,fun lt=>(lt_irrefl _ lt).elim⟩
 | succ n ih =>
   simp only [Nat.add_succ,Riscv.execute]
   cases hf : Riscv.fetch im s with
   | none=>exact More.self _ _
   | some i =>
     rcases Classical.em (i = .base .ECALL) with he | he
     · subst i
       by_cases hv : (s.getReg .x5=0 && hashArgumentsValid s)=true
       · simp only [hv,if_true,observe_hash]
         apply More.weaken (ih _ _ _ _)
         have pos : 1 ≤ (hashInput s).blocks:=Nat.succ_pos _
         unfold ORACLE_QUERY_RISCV_CYCLES
         omega
       · simp only [if_neg hv]
         exact More.self _ _
     · split
       · contradiction
       · next e=>exact (he (Option.some.inj e)).elim
       next _ eq =>
         cases eq
         cases ho : ordinaryStep s i with
         | none =>
           exact More.self _ _
         | some t =>
           simp only [observe_next]
           apply More.weaken (ih _ l _ b)
           have pos:=pos_cycles i
           omega
end A156.KeyExit
end
section
namespace A156.KeyExit
open A156.Images A156.KeyPrefix ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyBytes
open A156.Paid A156.Trace A156.Cached OracleComp
attribute [local irreducible] keygenImage Riscv.execute afterFive play mid middleLog pair
def observed (h : Hash) (sk : SecretKey) (n : Nat) :=
 observe h (Riscv.execute keygenImage n (done4 h sk)) [] 0 0
structure Segment (h : Hash) (sk : SecretKey) (s : MachineState) (n c b : Nat) : Prop where
 path : Walk keygenImage h (done4 h sk) s (middleLog h sk) n c b
 ready : Frame s (pair h sk)
def Middle := ∀ (h : Hash) (sk : SecretKey),∃ s n c b,Segment h sk s n c b
variable {h : Hash} {sk : SecretKey} {s : MachineState} {n c b : Nat}
theorem Segment.run (e : Segment h sk s n c b) (fuel : Nat) :
   observed h sk (fuel+197+n) =
     (middleLog h sk ++ finale h (pair h sk),
      ⟨.success,finalState s h (pair h sk),c+326,b+1⟩):=by
 unfold observed
 rw [e.path.run,finish_run e.ready,List.append_nil,List.reverse_reverse,Nat.zero_add,Nat.zero_add]
theorem Segment.finish (e : Segment h sk s n c b) (fuel : Nat) :
  KeyPrefix.finish (observed h sk (fuel+197+n))=play h (afterFive h sk):=by
 rw [e.run,reference_end]
 simp only [KeyPrefix.finish,KeyPrefix.decode,if_true,bytes]
theorem Segment.truncated (_e : Segment h sk s n c b) (fuel : Nat) :
  let x:=observed h sk fuel
  let y:=observed h sk (fuel+197+n)
  More fuel x y:=by
 have h0:=more_fuel keygenImage h fuel (197+n) (done4 h sk) [] 0 0
 rw [Nat.zero_add,show 197+n+fuel=fuel+197+n by omega] at h0
 exact h0
end A156.KeyExit
end
section
namespace A156.KeyExit
open A156.Images A156.KeyPrefix ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyBytes
open A156.Paid A156.Trace A156.Cached A156.Yukon OracleComp
attribute [local irreducible] keygenImage Riscv.execute done4 afterFive play mid middleLog pair
theorem charged (h : Hash) (sk : SecretKey) :
   (evalWithAnswerFn h (machineRun (solo keygenImage) (.keygen sk))).cycles =
   793 + (observed h sk (CYCLE_LIMIT-148)).2.cycles:=by
 have a:=congrArg (fun x : Observation=>x.2.cycles) (prefix_run h sk (CYCLE_LIMIT-148))
 rw [show CYCLE_LIMIT-148+148=CYCLE_LIMIT by decide] at a
 simp only [Cached.observe,Execution.charge,Nat.zero_add] at a
 refine Eq.trans ?_ (a.trans ?_)
 · let sub := submitted (solo keygenImage)
   change (evalWithAnswerFn h (sub.run .keygen sk)).cycles=_
   simp only [Submission.run,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
   rfl
 · simp only [observed,Cached.observe,Execution.charge,Nat.zero_add]
theorem semantic (law : Middle) (fast : ∀ sk,Fast keygenImage (.keygen sk)) :
  KeyPrefix.Residual:=by
 intro sk h
 obtain ⟨s,n,c,b,e⟩:=law h sk
 have f:=fast sk h
 rw [charged] at f
 have short : (observed h sk (CYCLE_LIMIT-148)).2.cycles < CYCLE_LIMIT-148:=by omega
 exact (congrArg KeyPrefix.finish ((e.truncated (CYCLE_LIMIT-148)).2 short)).trans
  (e.finish _)
end A156.KeyExit
end
