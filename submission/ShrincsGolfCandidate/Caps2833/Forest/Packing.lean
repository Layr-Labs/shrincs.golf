import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.F5_2871.Machine.Base
import ShrincsGolfCandidate.Caps2833.Forest.DecodedState

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf F5_2871.Requests F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

theorem frame_pack (a b c d e f g h : Nat) :
    frame a b c d e f g h = qBlock1 (.ofNat 64 a) (.ofNat 64 b) (.ofNat 64 c) (.ofNat 64 d)
      (.ofNat 64 e) (.ofNat 64 f) (.ofNat 64 g) (.ofNat 64 h) := by
  unfold frame qBlock1
  refine congrArg (fun x : BitVec 512 => (⟨0,x⟩ : Query)) ?_
  unfold packWords
  congr 1
  simp [Fin.sum_univ_succ,BitVec.toNat_ofNat]
  ring

theorem tagWord (n : Nat) : ((BitVec.ofNat 64 n <<< 8) + 3#64) = BitVec.ofNat 64 (3+256*n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  omega

end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def SaltAt (s : MachineState) (salt : Nat) : Prop :=
  s.getMem 0x10a0#64=BitVec.ofNat 64 salt ∧ s.getMem 0x10a8#64=BitVec.ofNat 64 (salt/2^64) ∧
  s.getMem 0x10b0#64=BitVec.ofNat 64 (salt/2^128)
def MsgAt (s : MachineState) (msg : Message) : Prop := ∀ j : Fin 4,
  s.getMem (BitVec.ofNat 64 (48+8*j.val))=BitVec.ofNat 64 (word64 msg j.val)

theorem hmsg_input (s : MachineState) (sp : s.getReg .x2=forestSp) (salt : Nat) (msg : Message)
    (hs : SaltAt s salt) (hm : MsgAt s msg) :
    hashInput (hmsgReady s) = hmsgQuery salt msg := by
  obtain ⟨_,_,src,len,_⟩ := hmsg_regs s sp
  obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩ := hmsg_words s sp
  change (hmsgReady s).getMem hmsgSrc = _ at w0
  unfold hmsgQuery
  rw [frame_pack]
  apply hashInput_eq_qBlock1 _ _ src len (by decide) (by decide)
  · rw [w0,hs.2.2,tagWord]
  · exact w1
  · exact w2.trans hs.1
  · exact w3.trans hs.2.1
  · exact w4.trans (hm 0)
  · exact w5.trans (hm 1)
  · exact w6.trans (hm 2)
  · exact w7.trans (hm 3)

theorem hmsg_valid (s : MachineState) (sp : s.getReg .x2=forestSp) : hashArgumentsValid (hmsgReady s) = true := by
  obtain ⟨_,_,src,len,dst⟩ := hmsg_regs s sp
  exact hashArgumentsValid_of _ hmsgSrc hmsgDst 1 src len dst (by decide) (by decide) (by decide) (by decide) (by decide)

theorem hmsg_query (s : MachineState) (pc : s.pc = 0x2a3c#64) (sp : s.getReg .x2=forestSp)
    (salt : Nat) (msg : Message) (hs : SaltAt s salt) (hm : MsgAt s msg) :
    SimRun verifyImage s (qQuery (hmsgQuery salt msg)) 24 (fun t ans c =>
      t=writeHash (hmsgReady s) ans ∧ c=⟨24,23+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  apply (SimRun.steps_then (hmsg_steps s pc sp)
    (SimRun.of_hash (hmsg_fetch s sp) (hmsg_regs s sp).2.1 (hmsg_valid s sp) (hmsg_input s sp salt msg hs hm))).conseq (by decide)
  rintro t ans c ⟨c',⟨ht,rfl⟩,_,rfl⟩ _
  exact ⟨ht,rfl⟩
#print axioms hmsg_query
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem decoded_gate_pc (answer : BitVec 256) :
    gatePC (answer.extractLsb' 0 64) = if (decode answer).isNone then 0x3158#64 else 0x2ad0#64 := by
  have law : (decode answer).isNone = decide (word64 answer 0 / 137438953472 ≥
      gateSize (decide (33285996544 ≤ word64 answer 0 % 137438953472))) := by
    unfold decode
    dsimp only [Id.run]
    split <;> rename_i hh
    · rw [decide_eq_true hh] <;> rfl
    · rw [decide_eq_false hh] <;> rfl
  have choose (p : Prop) [Decidable p] : (if p then 0x3158#64 else 0x2ad0#64)=
      (if decide p then 0x3158#64 else 0x2ad0#64) := by by_cases hp : p <;> simp [hp]
  rw [law]
  exact choose (word64 answer 0 / 137438953472 ≥ gateSize (decide (33285996544 ≤ word64 answer 0 % 137438953472)))

theorem table_after_hash (s : MachineState) (sp : s.getReg .x2=forestSp) (tab : gateTableAt s)
    (a : BitVec 256) : gateTableAt (writeHash (hmsgReady s) a) := by
  have dst := (hmsg_regs s sp).2.2.2.2
  obtain ⟨ta,tb⟩:=tab
  constructor
  all_goals
    rw [writeHash_getMem_ne _ _ _ (by rw [dst];decide) (by rw [dst];decide) (by rw [dst];decide) (by rw [dst];decide)]
    simp [hmsgReady,Result.toState,SymState.toState_getMem,hmsgSym.res,memEval,Addr.eval,E.eval,BinOp.eval,sp,forestSp,ta,tb]

theorem hmsg_gate (s : MachineState) (pc : s.pc=0x2a3c#64) (sp : s.getReg .x2=forestSp)
    (salt : Nat) (msg : Message) (hs : SaltAt s salt) (hm : MsgAt s msg) (tab : gateTableAt s) :
    SimRun verifyImage s (qQuery (hmsgQuery salt msg)) 37 (fun t ans c =>
      t.pc=(if (decode ans).isNone then 0x3158#64 else 0x2ad0#64) ∧ t.getReg .x10=1#64 ∧
      (∀ a, t.getMem a=(writeHash (hmsgReady s) ans).getMem a) ∧
      RegsPreserved [.x10,.x11,.x12] (writeHash (hmsgReady s) ans) t ∧
      c=⟨37,36+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  apply (hmsg_query s pc sp salt msg hs hm).then_steps_var (M:=13)
  rintro t ans c ⟨rfl,rfl⟩ _
  have pc' : (writeHash (hmsgReady s) ans).pc=0x2a9c#64 := by
    rw [writeHash_pc,(hmsg_regs s sp).1]; rfl
  have sp' : (writeHash (hmsgReady s) ans).getReg .x2=forestSp := by
    rw [writeHash_getReg];exact sp
  have raw:=(writeHash_getMem_words (hmsgReady s) ans).1
  rw [(hmsg_regs s sp).2.2.2.2] at raw
  obtain ⟨u,steps,done,flag,mem,regs⟩:=gate_steps _ pc' sp' (table_after_hash s sp tab ans) _ raw
  exact ⟨13,13,u,le_rfl,steps,done.trans (decoded_gate_pc ans),flag,mem,regs,rfl⟩

#print axioms hmsg_gate
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 8192

theorem hmsg_frame (s : MachineState) (sp : s.getReg .x2=forestSp) (answer : BitVec 256) :
    MemEqOutside [(0xdfff18,0xdfff98)] s (writeHash (hmsgReady s) answer) := by
  have first : MemEqOutside [(0xdfff18,0xdfff98)] s (hmsgReady s) :=
    stack_frame s hmsgSym.res.st _ _ sp _ _ (by decide +kernel)
  apply first.trans
  intro a ha
  have out := ha (0xdfff18,0xdfff98) (by simp)
  have target := (hmsg_regs s sp).2.2.2.2
  apply writeHash_getMem_ne
  all_goals rw [target];intro e;rw [e] at out; norm_num [hmsgDst] at out
#print axioms hmsg_frame
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def nodeLo (n : Nat) : Word := .ofNat 64 n
def nodeMiddle (n : Nat) (top : Bool) : Word := .ofNat 64 (if top then n/2^64 else n/2^64%2^62)
def nodeHigh (n : Nat) (top : Bool) : Word := .ofNat 64 (if top then 0 else n/2^126)

structure NodeWords (s : MachineState) (src : Word) (pos tag x y : Nat) (top : Bool) : Prop where
  tagWord : s.getMem src=BitVec.ofNat 64 tag
  position : s.getMem (src+8#64)=BitVec.ofNat 64 pos
  leftLow : s.getMem (src+16#64)=nodeLo x
  leftMiddle : s.getMem (src+24#64)=nodeMiddle x top
  rightLow : s.getMem (src+32#64)=nodeLo y
  rightMiddle : s.getMem (src+40#64)=nodeMiddle y top
  leftHigh : s.getMem (src+48#64)=nodeHigh x top
  rightHigh : s.getMem (src+56#64)=nodeHigh y top

theorem node_hash_input (s : MachineState) (src : Word) (pos tag x y : Nat) (top : Bool)
    (base : s.getReg .x10=src) (len : s.getReg .x11=64#64)
    (al : src.toNat%8=0) (bound : src.toNat+64<2^64)
    (words : NodeWords s src pos tag x y top) : hashInput s=nodeQuery pos tag x y top := by
  obtain ⟨t,p,x0,x1,y0,y1,x2,y2⟩:=words
  cases top <;> simp only [nodeQuery,Bool.false_eq_true,if_false,if_true,frame_pack] <;>
    exact hashInput_eq_qBlock1 s src base len al bound _ _ _ _ _ _ _ _ t p x0 x1 y0 y1 x2 y2

theorem node_query_run {im : Image} {entry ready : MachineState} {k cyc : Nat} {src : Word}
    (steps : Steps im entry k cyc ready) (fetching : fetch im ready=some (.base .ECALL))
    (zero : ready.getReg .x5=0#64) (valid : hashArgumentsValid ready=true)
    (pos tag x y : Nat) (top : Bool) (base : ready.getReg .x10=src) (len : ready.getReg .x11=64#64)
    (al : src.toNat%8=0) (bound : src.toNat+64<2^64) (words : NodeWords ready src pos tag x y top) :
    SimRun im entry (qQuery (nodeQuery pos tag x y top)) (k+1)
      (fun t ans c=>t=writeHash ready ans ∧ c=⟨k+1,cyc+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  apply (SimRun.steps_then steps (SimRun.of_hash fetching zero valid
    (node_hash_input ready src pos tag x y top base len al bound words))).conseq le_rfl
  rintro t ans c ⟨fee,⟨out,rfl⟩,_,rfl⟩ _
  refine ⟨out,?_⟩
  cases top <;> rfl
#print axioms node_query_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.ChildRequest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

def words : List (BitVec 32) := [0x0c513423#32, 0x0004b283#32, 0x0c513823#32, 0xffb08393#32, 0x0cb13c23#32, 0x0ec13023#32, 0x0f013423#32, 0x0ee13823#32, 0x0ea13c23#32, 0x10f13023#32, 0x0c810513#32, 0x04000593#32, 0x06810613#32, 0x00000293#32]
theorem code : CodeAt verifyImage 0x2d04#64 words :=
  Verify.Code.codeAt 1857 words (by decide) (by decide +kernel)
shrincs_block machine := symRun {noAlias:=true} words 0x2d04#64 15
abbrev ready (s : MachineState) := machine.res.toState s

theorem steps (s : MachineState) (pc : s.pc=0x2d04#64) (sp : s.getReg .x2=forestSp)
    (ptr : s.getReg .x9=0x1b00d8#64) : Steps verifyImage s 14 14 (ready s) := by
  apply symRun_sound machine code s pc
  simp [Result.obligs,machine.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,ptr,forestSp] <;> decide

theorem regs (s : MachineState) (sp : s.getReg .x2=forestSp) :
    (ready s).pc=0x2d3c#64 ∧ (ready s).getReg .x5=0#64 ∧ (ready s).getReg .x10=hmsgSrc ∧
    (ready s).getReg .x11=64#64 ∧ (ready s).getReg .x12=0xdffef8#64 := by
  simp [ready,Result.toState,SymState.toState_getReg,SymState.toState_pc,machine.res,RegFile.get,E.eval,BinOp.eval,sp,forestSp,hmsgSrc]

theorem run (s : MachineState) (pc : s.pc=0x2d04#64) (sp : s.getReg .x2=forestSp)
    (ptr : s.getReg .x9=0x1b00d8#64) (pos tag x y : Nat)
    (hpos : s.getMem 0x1b00d8#64=BitVec.ofNat 64 pos)
    (htag : s.getReg .x5=BitVec.ofNat 64 tag)
    (hx0 : s.getReg .x11=nodeLo x)
    (hx1 : s.getReg .x12=nodeMiddle x false)
    (hx2 : s.getReg .x10=nodeHigh x false)
    (hy0 : s.getReg .x16=nodeLo y)
    (hy1 : s.getReg .x14=nodeMiddle y false)
    (hy2 : s.getReg .x15=nodeHigh y false) :
    SimRun verifyImage s (qQuery (nodeQuery pos tag x y false)) 15
      (fun t ans c=>t=writeHash (ready s) ans ∧ c=⟨15,14+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  obtain ⟨rpc,zero,source,len,target⟩:=regs s sp
  have fetching : fetch verifyImage (ready s)=some (.base .ECALL) :=
    (CodeAt.fetch (Verify.Code.codeAt 1871 [0x73#32] (by decide) (by decide +kernel)) _ rpc).trans rfl
  have valid:=hashArgumentsValid_of (ready s) hmsgSrc 0xdffef8#64 1 source len target
    (by decide) (by decide) (by decide) (by decide) (by decide)
  apply node_query_run (steps s pc sp ptr) fetching zero valid pos tag x y false source len (by decide) (by decide)
  constructor <;> simp [ready,Result.toState,SymState.toState_getMem,machine.res,memEval,Addr.eval,E.eval,
    BinOp.eval,sp,ptr,forestSp,hmsgSrc,hpos,htag,hx0,hx1,hx2,hy0,hy1,hy2,nodeLo,nodeMiddle,nodeHigh] <;> rfl
#print axioms run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.ChildRequest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.ClaimExit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def words : List (BitVec 32) := [0x04013503#32, 0x00013603#32, 0x00a63023#32, 0x03813503#32, 0x00a63423#32, 0x03013503#32, 0x00a63823#32, 0x02813583#32, 0x00000513#32, 0x00b63c23#32]
theorem code : CodeAt verifyImage 0x3130#64 words :=
  Verify.Code.codeAt 2124 words (by decide) (by decide +kernel)
shrincs_block machine := symRun {noAlias:=true} words 0x3130#64 11
abbrev after (s : MachineState) := machine.res.toState s

def stored (s : MachineState) (x : BitVec 256) : Prop :=
  s.getMem 0xdffed0#64=x.extractLsb' (64*0) 64 ∧ s.getMem 0xdffec8#64=x.extractLsb' (64*1) 64 ∧
  s.getMem 0xdffec0#64=x.extractLsb' (64*2) 64 ∧ s.getMem 0xdffeb8#64=x.extractLsb' (64*3) 64

theorem store_steps (s : MachineState) (pc : s.pc=0x3130#64) (sp : s.getReg .x2=forestSp)
    (ptr : s.getMem forestSp=0x1080#64) :
    Steps verifyImage s 10 10 (after s) ∧ (after s).pc=0x3158#64 ∧
    (after s).getReg .x2=forestSp ∧ (after s).getReg .x10=0#64 := by
  refine ⟨?_,rfl,sp,rfl⟩
  apply symRun_sound machine code s pc
  simp [Result.obligs,machine.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,sp,forestSp] at ptr ⊢
  simp (disch:=decide) [ptr] <;> decide

theorem store_words (s : MachineState) (sp : s.getReg .x2=forestSp)
    (ptr : s.getMem forestSp=0x1080#64) (x : BitVec 256) (raw : stored s x) :
    ∀ i : Fin 4,(after s).getMem (.ofNat 64 (0x1080+8*i.val))=x.extractLsb' (64*i.val) 64 := by
  obtain ⟨a,b,c,d⟩:=raw
  change s.getMem 0xdffe90#64=0x1080#64 at ptr
  intro i
  fin_cases i <;> simp [after,Result.toState,SymState.toState_getMem,machine.res,memEval,Addr.eval,E.eval,
    BinOp.eval,sp,forestSp,ptr,a,b,c,d]

theorem store_frame (s : MachineState) (sp : s.getReg .x2=forestSp)
    (ptr : s.getMem forestSp=0x1080#64) : MemEqOutside [(0x1080,0x10a0)] s (after s) := by
  intro a outside
  have ha:=outside (0x1080,0x10a0) (by simp)
  have different (b : Word) (low : 0x1080≤b.toNat) (high : b.toNat<0x10a0) : a≠b := by
    intro e;rw [e] at ha;omega
  change s.getMem 0xdffe90#64=0x1080#64 at ptr
  simp (disch:=decide) [after,Result.toState,SymState.toState_getMem,machine.res,memEval,Addr.eval,E.eval,
    BinOp.eval,sp,forestSp,ptr,different]

theorem success (s : MachineState) (pc : s.pc=0x3130#64) (sp : s.getReg .x2=forestSp)
    (ptr : s.getMem forestSp=0x1080#64) (x : BitVec 256) (raw : stored s x)
    (link : s.getMem 0xdffff8#64=0x100c#64) :
    ∃ t,Steps verifyImage s 25 25 t ∧ t.pc=0x100c#64 ∧ t.getReg .x1=0x100c#64 ∧
      t.getReg .x2=0xe00000#64 ∧ t.getReg .x10=0#64 ∧ MemEqOutside [(0x1080,0x10a0)] s t ∧
      ∀ i : Fin 4,t.getMem (.ofNat 64 (0x1080+8*i.val))=x.extractLsb' (64*i.val) 64 := by
  obtain ⟨st,pc',sp',flag⟩:=store_steps s pc sp ptr
  have frame:=store_frame s sp ptr
  obtain ⟨ret,done,ra,stack,rv,mem⟩:=forest_return_steps (after s) pc' sp' ((frame _ (by decide)).trans link)
  exact ⟨_,st.trans ret,done,ra,stack,rv.trans flag,fun a outside=>(mem a).trans (frame a outside),
    fun i=>(mem _).trans (store_words s sp ptr x raw i)⟩
#print axioms success
end ShrincsGolfCandidate.Caps2833.Forest.Physical.ClaimExit
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.ClaimExit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def lastWords : List (BitVec 32) := [0x0a813503#32, 0x0b013583#32, 0x0b813603#32, 0x0c013283#32, 0x04a13023#32, 0x02b13c23#32, 0x02c13823#32, 0x02513423#32, 0xf00400e3#32]
theorem lastCode : CodeAt verifyImage 0x30d8#64 lastWords :=
  Verify.Code.codeAt 2102 lastWords (by decide) (by decide +kernel)
shrincs_block lastSym := symRun {noAlias:=true} lastWords 0x30d8#64 10
abbrev lastState (s : MachineState) := lastSym.res.toState s

def heightWords : List (BitVec 32) := [0x00138393#32, 0xfffe0e13#32, 0x00130313#32, 0x12a3f463#32]
theorem heightCode : CodeAt verifyImage 0x2ffc#64 heightWords :=
  Verify.Code.codeAt 2047 heightWords (by decide) (by decide +kernel)
shrincs_block heightSym := symRun {noAlias:=true} heightWords 0x2ffc#64 5
abbrev heightState (s : MachineState) := heightSym.res.toState s

theorem final_hash (s : MachineState) (pc : s.pc=0x30d8#64) (sp : s.getReg .x2=forestSp)
    (level : s.getReg .x8=0#64) (ans : BitVec 256)
    (h0 : s.getMem 0xdfff38#64=ans.extractLsb' 0 64) (h1 : s.getMem 0xdfff40#64=ans.extractLsb' 64 64)
    (h2 : s.getMem 0xdfff48#64=ans.extractLsb' 128 64) (h3 : s.getMem 0xdfff50#64=ans.extractLsb' 192 64) :
    let t:=lastState s
    Steps verifyImage s 9 9 t ∧ t.pc=0x2ff8#64 ∧ stored t ans ∧
    RegsPreserved [.x5,.x10,.x11,.x12] s t ∧ MemEqOutside [(0xdffeb8,0xdffed8)] s t := by
  refine ⟨?_,?_,?_,SymState.regsPreserved (st:=lastSym.res.st) (by decide) s _,
    stack_frame s lastSym.res.st _ _ sp _ _ (by decide +kernel)⟩
  · apply symRun_sound lastSym lastCode s pc
    exact stackValid_sound s _ sp _ (by decide +kernel)
  · simp [lastState,Result.toState_pc,lastSym.res,CmpOp.eval,E.eval,level]
  · simp [stored,lastState,Result.toState,SymState.toState_getMem,lastSym.res,memEval,Addr.eval,E.eval,
      BinOp.eval,sp,forestSp,h0,h1,h2,h3]

theorem limit_read (s : MachineState) (pc : s.pc=0x2ff8#64) (ptr : s.getReg .x17=0x1b0000#64) :
    let t:=(s.setReg .x10 ((s.getWord32 0x1b0000#64).zeroExtend 64)).setPC 0x2ffc#64
    Steps verifyImage s 1 1 t := by
  have f : fetch verifyImage s=some (.base (.LWU .x10 .x17 0)) :=
    (CodeAt.fetch (Verify.Code.codeAt 2046 [0x0008e503#32] (by decide) (by decide +kernel)) _ pc).trans rfl
  refine Steps.step f ?_ (Steps.refl _)
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,ptr,pc]
  rfl

theorem limit_branch (s : MachineState) (pc : s.pc=0x2ffc#64)
    (bound : (s.getReg .x10).toNat≤(s.getReg .x7+1#64).toNat) :
    let t:=heightState s
    Steps verifyImage s 4 4 t ∧ t.pc=0x3130#64 ∧ (∀a,t.getMem a=s.getMem a) ∧ RegsPreserved [.x7,.x28,.x6] s t := by
  refine ⟨symRun_sound heightSym heightCode s pc (by trivial),?_,fun _=>rfl,
    SymState.regsPreserved (st:=heightSym.res.st) (by decide) s _⟩
  simp [heightState,Result.toState_pc,heightSym.res,E.eval,BinOp.eval,CmpOp.eval,BitVec.ult,Nat.not_lt_of_ge bound]
  simp [BitVec.toNat_add] at bound
  omega
#print axioms final_hash
#print axioms limit_read
#print axioms limit_branch
end ShrincsGolfCandidate.Caps2833.Forest.Physical.ClaimExit
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.ClaimExit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def exitWrites : List (Nat×Nat) := [(0xdffeb8,0xdffed8),(0x1080,0x10a0)]

/-- Return the untruncated final 256-bit forest root from the last ECALL. -/
theorem finish (s : MachineState) (x : BitVec 256) (pc : s.pc=0x30d8#64)
    (sp : s.getReg .x2=forestSp) (level : s.getReg .x8=0#64)
    (row : s.getReg .x17=0x1b0000#64)
    (limit : ((s.getWord32 0x1b0000#64).zeroExtend 64).toNat≤(s.getReg .x7+1#64).toNat)
    (ptr : s.getMem forestSp=0x1080#64) (ra : s.getMem 0xdffff8#64=0x100c#64)
    (a : s.getMem 0xdfff38#64=x.extractLsb' 0 64) (b : s.getMem 0xdfff40#64=x.extractLsb' 64 64)
    (c : s.getMem 0xdfff48#64=x.extractLsb' 128 64) (d : s.getMem 0xdfff50#64=x.extractLsb' 192 64) :
    ∃ t,Steps verifyImage s 39 39 t ∧ t.pc=0x100c#64 ∧ t.getReg .x1=0x100c#64 ∧
      t.getReg .x2=0xe00000#64 ∧ t.getReg .x10=0#64 ∧ MemEqOutside exitWrites s t ∧
      ∀ i : Fin 4,t.getMem (.ofNat 64 (0x1080+8*i.val))=x.extractLsb' (64*i.val) 64 := by
  obtain ⟨step,lpc,words,reg,fr⟩:=final_hash s pc sp level x a b c d
  let l:=lastState s
  let h:=((l.setReg .x10 ((l.getWord32 0x1b0000#64).zeroExtend 64)).setPC 0x2ffc#64)
  have read : Steps verifyImage l 1 1 h := limit_read l lpc ((reg _ (by decide)).trans row)
  have hm : l.getWord32 0x1b0000#64=s.getWord32 0x1b0000#64 := by
    exact congrArg (fun v=>extractWord32 v (byteOffset 0x1b0000#64/4))
      (fr (alignToDword 0x1b0000#64) (by decide))
  have l7 : l.getReg .x7=s.getReg .x7 := reg _ (by decide)
  have hlim : (h.getReg .x10).toNat≤(h.getReg .x7+1#64).toNat := by
    change ((l.getWord32 0x1b0000#64).zeroExtend 64).toNat≤(l.getReg .x7+1#64).toNat
    rw [hm,l7];exact limit
  obtain ⟨advance,endpc,m,r⟩:=limit_branch h rfl hlim
  have sm : ∀j,(heightState h).getMem j=l.getMem j := fun j=>m j
  have stack : (heightState h).getReg .x2=forestSp :=
    (r _ (by decide)).trans ((reg _ (by decide)).trans sp)
  have capture : stored (heightState h) x := by simpa only [stored,sm] using words
  obtain ⟨t,stop,rpc,rlink,rsp,ok,fw,claim⟩:=success (heightState h) endpc stack
    ((sm _).trans ((fr _ (by decide)).trans ptr)) x capture ((sm _).trans ((fr _ (by decide)).trans ra))
  refine ⟨t,((step.trans read).trans advance).trans stop,rpc,rlink,rsp,ok,?_,claim⟩
  intro addr out
  have left : ¬ (0xdffeb8≤addr.toNat ∧ addr.toNat<0xdffed8) := by
    simp [exitWrites] at out;omega
  have right : ¬ (0x1080≤addr.toNat ∧ addr.toNat<0x10a0) := by
    simp [exitWrites] at out;omega
  exact (fw addr (by simp;omega)).trans ((sm addr).trans (fr addr (by simp;omega)))
#print axioms finish
end ShrincsGolfCandidate.Caps2833.Forest.Physical.ClaimExit
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.OnPathRequest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

def words : List (BitVec 32) := [0x0d813423#32, 0x0004b503#32, 0x0ca13823#32, 0x0d013c23#32, 0x0ee13023#32, 0x0e013423#32, 0x0e013823#32, 0x0ef13c23#32, 0x10013023#32, 0x0c810513#32, 0x04000593#32, 0x0a810613#32, 0x00000293#32]
theorem code : CodeAt verifyImage 0x2e6c#64 words :=
  Verify.Code.codeAt 1947 words (by decide) (by decide +kernel)
shrincs_block machine := symRun {noAlias:=true} words 0x2e6c#64 14
abbrev ready (s : MachineState) := machine.res.toState s

theorem steps (s : MachineState) (pc : s.pc=0x2e6c#64) (sp : s.getReg .x2=forestSp)
    (ptr : s.getReg .x9=0x1b00d8#64) : Steps verifyImage s 13 13 (ready s) := by
  apply symRun_sound machine code s pc
  simp [Result.obligs,machine.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,ptr,forestSp] <;> decide

theorem regs (s : MachineState) (sp : s.getReg .x2=forestSp) :
    (ready s).pc=0x2ea0#64 ∧ (ready s).getReg .x5=0#64 ∧ (ready s).getReg .x10=hmsgSrc ∧
    (ready s).getReg .x11=64#64 ∧ (ready s).getReg .x12=0xdfff38#64 := by
  simp [ready,Result.toState,SymState.toState_getReg,SymState.toState_pc,machine.res,RegFile.get,E.eval,BinOp.eval,sp,forestSp,hmsgSrc]

theorem run (s : MachineState) (pc : s.pc=0x2e6c#64) (sp : s.getReg .x2=forestSp)
    (ptr : s.getReg .x9=0x1b00d8#64) (pos tag x : Nat)
    (hpos : s.getMem 0x1b00d8#64=BitVec.ofNat 64 pos)
    (htag : s.getReg .x24=BitVec.ofNat 64 tag)
    (hx0 : s.getReg .x16=nodeLo x)
    (hx1 : s.getReg .x14=nodeMiddle x false)
    (hx2 : s.getReg .x15=nodeHigh x false) :
    SimRun verifyImage s (qQuery (nodeQuery pos tag x 0 false)) 14
      (fun t ans c=>t=writeHash (ready s) ans ∧ c=⟨14,13+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  obtain ⟨rpc,zero,source,len,target⟩:=regs s sp
  have fetching : fetch verifyImage (ready s)=some (.base .ECALL) :=
    (CodeAt.fetch (Verify.Code.codeAt 1960 [0x73#32] (by decide) (by decide +kernel)) _ rpc).trans rfl
  have valid:=hashArgumentsValid_of (ready s) hmsgSrc 0xdfff38#64 1 source len target
    (by decide) (by decide) (by decide) (by decide) (by decide)
  apply node_query_run (steps s pc sp ptr) fetching zero valid pos tag x 0 false source len (by decide) (by decide)
  constructor <;> simp [ready,Result.toState,SymState.toState_getMem,machine.res,memEval,Addr.eval,E.eval,
    BinOp.eval,sp,ptr,forestSp,hmsgSrc,hpos,htag,hx0,hx1,hx2,nodeLo,nodeMiddle,nodeHigh] <;> rfl
#print axioms run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.OnPathRequest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Outer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192

def baseWords : List (BitVec 32) := [0x0ca13423#32, 0x0004b503#32, 0x0ca13823#32, 0x0d413c23#32, 0x0e513023#32, 0x0f213423#32, 0x0ec13823#32, 0x0f313c23#32, 0x10b13023#32, 0x02038263#32]
theorem baseCode : CodeAt verifyImage 0x307c#64 baseWords :=
  Verify.Code.codeAt 2079 baseWords (by decide) (by decide +kernel)
shrincs_block baseSym := symRun {noAlias:=true} baseWords 0x307c#64 11
abbrev baseState (s : MachineState) := baseSym.res.toState s

def patchWords : List (BitVec 32) := [0x03d99993#32, 0x0059e533#32, 0x0ea13023#32, 0x03d59593#32, 0x00b665b3#32, 0x0eb13823#32, 0x0e013c23#32, 0x10013023#32]
theorem patchCode : CodeAt verifyImage 0x30a4#64 patchWords :=
  Verify.Code.codeAt 2089 patchWords (by decide) (by decide +kernel)
shrincs_block patchSym := symRun {noAlias:=true} patchWords 0x30a4#64 9
abbrev patchState (s : MachineState) := patchSym.res.toState s

def setupWords : List (BitVec 32) := [0x0c810513#32, 0x04000593#32, 0x0a810613#32, 0x00000293#32]
theorem setupCode : CodeAt verifyImage 0x30c4#64 setupWords :=
  Verify.Code.codeAt 2097 setupWords (by decide) (by decide +kernel)
shrincs_block setupSym := symRun {noAlias:=true} setupWords 0x30c4#64 5
abbrev setupState (s : MachineState) := setupSym.res.toState s
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Outer
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Outer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSimpArgs false

def mid (x : Nat) (top : Bool) : Word := .ofNat 64 (x/2^64 % 2^(if top then 61 else 62))
def hp (x : Nat) (top : Bool) : Word := .ofNat 64 (x/2^(if top then 125 else 126))
theorem merge_middle (x : Nat) (bound : x<2^128) :
    (hp x true <<< 61) ||| mid x true=nodeMiddle x true := by
  rw [BitVec.or_comm]
  change BitVec.ofNat 64 (x/2^64%2^61) ||| ((BitVec.ofNat 64 (x/2^125)) <<< 61)=BitVec.ofNat 64 (x/2^64)
  rw [bv_or_shift_eq_add (Nat.mod_lt _ (by decide)) (by decide) (by omega)]
  congr 1
  have eq : x/2^64/2^61=x/2^125 := by rw [Nat.div_div_eq_div_mul];rfl
  omega

structure Input (s : MachineState) (p tag x y : Nat) (top : Bool) : Prop where
  ptr : s.getReg .x9=0x1b00d8#64
  loc : s.getMem 0x1b00d8#64=BitVec.ofNat 64 p
  tagged : s.getReg .x10=BitVec.ofNat 64 tag
  xlo : s.getReg .x20=nodeLo x
  xmid : s.getReg .x5=mid x top
  xhi : s.getReg .x19=hp x top
  ylo : s.getReg .x18=nodeLo y
  ymid : s.getReg .x12=mid y top
  yhi : s.getReg .x11=hp y top
  flag : (s.getReg .x7 ≠ 0#64) = (top=true)

structure Buffer (s : MachineState) (p tag x y : Nat) (top : Bool) : Prop where
  tagW : s.getMem hmsgSrc=BitVec.ofNat 64 tag
  position : s.getMem (hmsgSrc+8#64)=BitVec.ofNat 64 p
  xl : s.getMem (hmsgSrc+16#64)=nodeLo x
  xm : s.getMem (hmsgSrc+24#64)=mid x top
  yl : s.getMem (hmsgSrc+32#64)=nodeLo y
  ym : s.getMem (hmsgSrc+40#64)=mid y top
  xh : s.getMem (hmsgSrc+48#64)=hp x top
  yh : s.getMem (hmsgSrc+56#64)=hp y top

theorem base_steps (s : MachineState) (pc : s.pc=0x307c#64) (sp : s.getReg .x2=forestSp)
    (p tag x y : Nat) (top : Bool) (start : Input s p tag x y top) :
    Steps verifyImage s 10 10 (baseState s) ∧ (baseState s).pc=(if top then 0x30a4#64 else 0x30c4#64) ∧
    Buffer (baseState s) p tag x y top ∧ RegsPreserved [.x10] s (baseState s) := by
  obtain ⟨ptr,loc,t,a,b,c,d,e,f,flag⟩:=start
  refine ⟨?_,?_,?_,SymState.regsPreserved (by decide) s _⟩
  · apply symRun_sound baseSym baseCode s pc
    simp [Result.obligs,baseSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,ptr,forestSp] <;> decide
  · change (if (s.getReg .x7 == 0#64) then 0x30c4#64 else 0x30a4#64)=_
    by_cases zero : s.getReg .x7=0#64 <;> cases top <;> simp_all
  · constructor <;> simp [baseState,Result.toState,SymState.toState_getMem,baseSym.res,memEval,Addr.eval,E.eval,
      BinOp.eval,sp,ptr,forestSp,hmsgSrc,t,a,b,c,d,e,f,loc]
#print axioms base_steps
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Outer
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Outer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSimpArgs false

theorem patch_steps (s : MachineState) (pc : s.pc=0x30a4#64) (sp : s.getReg .x2=forestSp)
    (p tag x y : Nat) (buffer : Buffer s p tag x y true) (xb : x<2^128) (yb : y<2^128)
    (xm : s.getReg .x5=mid x true) (xh : s.getReg .x19=hp x true)
    (ym : s.getReg .x12=mid y true) (yh : s.getReg .x11=hp y true) :
    Steps verifyImage s 8 8 (patchState s) ∧ (patchState s).pc=0x30c4#64 ∧
    (patchState s).getReg .x2=forestSp ∧ NodeWords (patchState s) hmsgSrc p tag x y true := by
  obtain ⟨t,opos,x0,_,y0,_,_,_⟩:=buffer
  simp [hmsgSrc] at t opos x0 y0
  refine ⟨?_,rfl,sp,?_⟩
  · apply symRun_sound patchSym patchCode s pc
    simp [Result.obligs,patchSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,forestSp] <;> decide
  · constructor <;> simp [patchState,Result.toState,SymState.toState_getMem,patchSym.res,memEval,Addr.eval,E.eval,
      BinOp.eval,sp,forestSp,hmsgSrc,xm,xh,ym,yh,merge_middle x xb,merge_middle y yb,t,opos,x0,y0,
      nodeHigh,BitVec.or_comm (mid y true)]

theorem end_query (s : MachineState) (pc : s.pc=0x30c4#64) (sp : s.getReg .x2=forestSp)
    (p tag x y : Nat) (top : Bool) (buf : NodeWords s hmsgSrc p tag x y top) :
    SimRun verifyImage s (qQuery (nodeQuery p tag x y top)) 5
      (fun t ans c=>t=writeHash (setupState s) ans ∧ c=⟨5,4+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  have steps : Steps verifyImage s 4 4 (setupState s) := symRun_sound setupSym setupCode s pc (by trivial)
  have f : fetch verifyImage (setupState s)=some (.base .ECALL) :=
    (CodeAt.fetch (Verify.Code.codeAt 2101 [0x73#32] (by decide) (by decide +kernel)) _ rfl).trans rfl
  have a : (setupState s).getReg .x10=hmsgSrc ∧ (setupState s).getReg .x11=64#64 ∧
      (setupState s).getReg .x12=0xdfff38#64 := by
    simp [setupState,Result.toState,SymState.toState_getReg,setupSym.res,RegFile.get,E.eval,BinOp.eval,sp,forestSp,hmsgSrc]
  have valid:=hashArgumentsValid_of (setupState s) hmsgSrc 0xdfff38#64 1 a.1 a.2.1 a.2.2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact node_query_run steps f rfl valid p tag x y top a.1 a.2.1 (by decide) (by decide)
    ⟨buf.tagWord,buf.position,buf.leftLow,buf.leftMiddle,buf.rightLow,buf.rightMiddle,buf.leftHigh,buf.rightHigh⟩

def dstState (s : MachineState) (top : Bool) := setupState (if top then patchState (baseState s) else baseState s)

theorem run (s : MachineState) (pc : s.pc=0x307c#64) (sp : s.getReg .x2=forestSp)
    (p tag x y : Nat) (top : Bool) (xb : top=true → x<2^128) (yb : top=true → y<2^128) (input : Input s p tag x y top) :
    SimRun verifyImage s (qQuery (nodeQuery p tag x y top)) 23
      (fun t ans c=>t=writeHash (dstState s top) ans ∧
        c=⟨15+8*top.toNat,14+8*top.toNat+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  obtain ⟨first,rpc,buf,regs⟩:=base_steps s pc sp p tag x y top input
  have bsp := (regs .x2 (by decide)).trans sp
  cases top with
  | false =>
    have nw : NodeWords (baseState s) hmsgSrc p tag x y false :=
      ⟨buf.tagW,buf.position,buf.xl,buf.xm,buf.yl,buf.ym,buf.xh,buf.yh⟩
    apply (SimRun.steps_then first (end_query _ rpc bsp p tag x y false nw)).conseq (by decide)
    rintro u a c ⟨cc,⟨h,rfl⟩,_,rfl⟩ _
    exact ⟨h,rfl⟩
  | true =>
    obtain ⟨second,ppc,psp,nw⟩:=patch_steps _ rpc bsp p tag x y buf (xb rfl) (yb rfl)
      ((regs _ (by decide)).trans input.xmid) ((regs _ (by decide)).trans input.xhi)
      ((regs _ (by decide)).trans input.ymid) ((regs _ (by decide)).trans input.yhi)
    apply (SimRun.steps_then (first.trans second) (end_query _ ppc psp p tag x y true nw)).conseq le_rfl
    rintro u a c ⟨cc,⟨h,rfl⟩,_,rfl⟩ _
    exact ⟨h,rfl⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Outer
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Outer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def lastHashRanges : List (Nat×Nat) := [(0xdfff38,0xdfff98)]
def lastRanges : List (Nat×Nat) := [(0xdfff38,0xdfff98),(0xdffeb8,0xdffed8),(0x1080,0x10a0)]
abbrev answered (s : MachineState) (x : BitVec 256) := writeHash (dstState s true) x

theorem final_regs (s : MachineState) (x : BitVec 256) :
    RegsPreserved [.x5,.x10,.x11,.x12,.x19] s (answered s x) := by
  let excludes : List Reg := [.x5,.x10,.x11,.x12,.x19]
  have first : RegsPreserved excludes s (baseState s) := SymState.regsPreserved (st:=baseSym.res.st) (by decide) s _
  have patch : RegsPreserved excludes (baseState s) (patchState (baseState s)) :=
    SymState.regsPreserved (st:=patchSym.res.st) (by decide) (baseState s) _
  have setup : RegsPreserved excludes (patchState (baseState s)) (dstState s true) :=
    SymState.regsPreserved (st:=setupSym.res.st) (by decide) (patchState (baseState s)) _
  intro r hr
  exact (writeHash_getReg _ _ _).trans ((setup r hr).trans ((patch r hr).trans (first r hr)))

theorem final_dst (s : MachineState) (sp : s.getReg .x2=forestSp) :
    (dstState s true).getReg .x12=0xdfff38#64 := by
  change (s.getReg .x2+0xa8#64)=0xdfff38#64
  rw [sp];rfl

theorem final_frame (s : MachineState) (sp : s.getReg .x2=forestSp) (x : BitVec 256) :
    MemEqOutside lastHashRanges s (answered s x) := by
  have a : MemEqOutside lastHashRanges s (baseState s) :=
    stack_frame s baseSym.res.st _ _ sp _ _ (by decide +kernel)
  have bsp : (baseState s).getReg .x2=forestSp := sp
  have b : MemEqOutside lastHashRanges (baseState s) (patchState (baseState s)) :=
    stack_frame _ patchSym.res.st _ _ bsp _ _ (by decide +kernel)
  apply (a.trans b).trans
  intro addr ha
  have out := ha (0xdfff38,0xdfff98) (by simp [lastHashRanges])
  change (answered s x).getMem addr=(dstState s true).getMem addr
  apply writeHash_getMem_ne
  all_goals rw [final_dst s sp]; intro e;rw [e] at out; norm_num at out

theorem finish (s : MachineState) (pc : s.pc=0x307c#64) (sp : s.getReg .x2=forestSp)
    (p tag x y : Nat) (xb : x<2^128) (yb : y<2^128) (input : Input s p tag x y true)
    (level : s.getReg .x8=0#64) (row : s.getReg .x17=0x1b0000#64)
    (limit : ((s.getWord32 0x1b0000#64).zeroExtend 64).toNat≤(s.getReg .x7+1#64).toNat)
    (ptr : s.getMem forestSp=0x1080#64) (ra : s.getMem 0xdffff8#64=0x100c#64) :
    SimRun verifyImage s (qQuery (nodeQuery p tag x y true)) 62 (fun t ans c=>
      t.pc=0x100c#64 ∧ t.getReg .x1=0x100c#64 ∧ t.getReg .x2=0xe00000#64 ∧ t.getReg .x10=0#64 ∧
      MemEqOutside lastRanges s t ∧ (∀i : Fin 4,t.getMem (.ofNat 64 (0x1080+8*i.val))=ans.extractLsb' (64*i.val) 64) ∧
      c=⟨62,61+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  apply (run s pc sp p tag x y true (fun _=>xb) (fun _=>yb) input).then_steps_var (M:=39)
  rintro t ans fee ⟨rfl,rfl⟩ _
  let u:=answered s ans
  have reg:=final_regs s ans
  have fr:=final_frame s sp ans
  have data:=writeHash_getMem_words (dstState s true) ans
  rw [final_dst s sp] at data
  have rawPC : u.pc=0x30d8#64 := (writeHash_pc _ _).trans rfl
  have m : u.getWord32 0x1b0000#64=s.getWord32 0x1b0000#64 :=
    congrArg (fun v=>extractWord32 v (byteOffset 0x1b0000#64/4)) (fr _ (by decide))
  have ul : ((u.getWord32 0x1b0000#64).zeroExtend 64).toNat≤(u.getReg .x7+1#64).toNat := by
    rw [m,show u.getReg .x7=s.getReg .x7 from reg _ (by decide)]
    exact limit
  obtain ⟨end',steps,endpc,link,stack,flag,f,contents⟩:=ClaimExit.finish u ans rawPC ((reg _ (by decide)).trans sp)
    ((reg _ (by decide)).trans level) ((reg _ (by decide)).trans row) ul ((fr _ (by decide)).trans ptr)
    ((fr _ (by decide)).trans ra) data.1 data.2.1 data.2.2.1 data.2.2.2
  refine ⟨39,39,end',le_rfl,steps,endpc,link,stack,flag,?_,contents,by decide⟩
  exact (fr.mono (by intro a h; simp [lastRanges,lastHashRanges] at h ⊢;omega)).trans
    (f.mono (by intro a h;simp [lastRanges,ClaimExit.exitWrites] at h ⊢;omega))
#print axioms finish
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Outer
end
