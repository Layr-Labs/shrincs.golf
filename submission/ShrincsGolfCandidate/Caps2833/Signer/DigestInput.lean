import ShrincsGolfCandidate.Caps2833.Signer.Entry
import ShrincsGolfCandidate.Caps2833.Logical.Count
import ShrincsGolfCandidate.Caps2833.Forest.Packing
import ShrincsGolfCandidate.Caps2833.Images
import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.F5_2871.Machine.Base
import ShrincsGolfCandidate.Caps2833.Signer.HtControlBlocksA
import ShrincsGolfCandidate.Caps2833.Logical.GateMass
import ShrincsGolfCandidate.Caps2833.Signer.PoolGeometry

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Digest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

abbrev stack : Word := 0xdffe70#64
abbrev source : Word := stack+232
abbrev destination : Word := stack+200
shrincs_block inputBlock := symRun { noAlias := true } digestInput 0x1c18#64 17
abbrev ready (s : MachineState) := inputBlock.res.toState s

def tag (l lf c : Nat) := 36+256*l+4096*lf+2^24*c

theorem digest_frame (l lf tree c : Nat) (child : BitVec 256) :
    Logical.digestQuery l lf tree c child =
    qBlock1 (.ofNat 64 (tag l lf c)) (.ofNat 64 tree)
      (child.extractLsb' 0 64) (child.extractLsb' 64 64)
      (child.extractLsb' 128 64) (child.extractLsb' 192 64) 0#64 0#64 := by
  unfold qBlock1 Logical.digestQuery
  apply congrArg (fun x : BitVec 512 => (⟨0,x⟩ : Query))
  unfold ShrincsGolfCandidate.F5_2871.Requests.packWords
  apply congrArg (BitVec.ofNat 512)
  have hc:=child.isLt
  simp [Fin.sum_univ_succ,BitVec.toNat_ofNat,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,tag]
  omega

def frame (s : MachineState) := qBlock1 (s.getReg .x28) (s.getReg .x9)
  (s.getMem (stack+192)) (s.getMem (stack+184)) (s.getMem (stack+176)) (s.getMem (stack+168)) 0#64 0#64

def args (s : MachineState) (l lf tree c : Nat) (child : BitVec 256) : Prop :=
  s.getReg .x28=BitVec.ofNat 64 (tag l lf c) ∧ s.getReg .x9=BitVec.ofNat 64 tree ∧
  s.getMem (stack+192)=child.extractLsb' 0 64 ∧ s.getMem (stack+184)=child.extractLsb' 64 64 ∧
  s.getMem (stack+176)=child.extractLsb' 128 64 ∧ s.getMem (stack+168)=child.extractLsb' 192 64

theorem physical_frame (s : MachineState) (sp : s.getReg .x2=stack) : hashInput (ready s)=frame s := by
  apply hashInput_eq_qBlock1 _ source
  · change s.getReg .x2+232=source;rw [sp]
  · rfl
  · decide
  · decide
  all_goals simp [ready,inputBlock.res,Result.toState,SymState.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,sp,source,stack] <;> rfl

theorem ready_steps (s : MachineState) (pc : s.pc = 0x1c18) (sp : s.getReg .x2=stack) :
    Steps signImage s 16 16 (ready s) := by
  apply symRun_sound inputBlock digestInput_at s pc
  simp [Result.obligs,inputBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,stack] <;> decide

theorem digest_query (s : MachineState) (pc : s.pc = 0x1c18) (sp : s.getReg .x2=stack)
    (l lf tree c : Nat) (child : BitVec 256) (a : args s l lf tree c child) :
    SimRun signImage s (qQuery (Logical.digestQuery l lf tree c child)) 17 (fun t ans z =>
      t=writeHash (ready s) ans ∧ z=⟨17,16+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  have hf : fetch signImage (ready s) = some (.base .ECALL) :=
    CodeAt.fetch digestEcall_at (ready s) rfl
  have hv : hashArgumentsValid (ready s)=true := by
    apply hashArgumentsValid_of _ source destination 1
    · change s.getReg .x2+232=source;rw [sp]
    · rfl
    · change s.getReg .x2+200=destination;rw [sp]
    all_goals decide
  have hq : hashInput (ready s)=Logical.digestQuery l lf tree c child := by
    obtain ⟨ha,hb,hc,hd,he,hf'⟩:=a
    rw [physical_frame _ sp,digest_frame,frame,ha,hb,hc,hd,he,hf']
  apply (SimRun.steps_then (ready_steps s pc sp) (SimRun.of_hash hf rfl hv hq)).conseq (by decide)
  rintro t ans z ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  exact ⟨rfl,rfl⟩

#print axioms digest_query
end ShrincsGolfCandidate.Caps2833.Signer.Digest
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Digest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
shrincs_block nextBlock := symRun {} advance 0x1cb8#64 5
abbrev next (s : MachineState) := nextBlock.res.toState s

theorem next_steps (s : MachineState) (p : s.pc=0x1cb8#64) :
    Steps signImage s 4 4 (next s) := symRun_sound nextBlock advance_at s p (by trivial)

private theorem increment (c : Nat) (small : c+1<2^31) :
    (((BitVec.ofNat 64 c).truncate 32 + 1#32).signExtend 64)=BitVec.ofNat 64 (c+1) := by
  have add : (BitVec.ofNat 64 c).truncate 32+1#32=BitVec.ofNat 32 (c+1) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth,BitVec.toNat_add] <;> omega
  rw [add]
  apply BitVec.eq_of_toNat_eq
  have valid : c+1<2^32 := by omega
  have large : c+1<2^64 := by omega
  simp only [BitVec.toNat_signExtend,BitVec.msb_eq_decide,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  change ((c+1)%4294967296%18446744073709551616+
    (if decide (2147483648≤(c+1)%4294967296) then 18446744069414584320 else 0))=(c+1)%18446744073709551616
  have v0 : (c+1)%4294967296=c+1:=Nat.mod_eq_of_lt valid
  have v1 : (c+1)%18446744073709551616=c+1:=Nat.mod_eq_of_lt large
  have v2 : ¬2147483648≤c+1:=by omega
  simp [v0,v1,v2]

private theorem dispatchZero (x : Word) :
   (if (x != 0#64)=true then 0x1c18#64 else 0x1cc8#64)=(if x=0#64 then 0x1cc8#64 else 0x1c18#64) := by
  by_cases h:x=0#64 <;> simp [h]

private theorem branch_form (s : MachineState) : (next s).pc=
    (if s.getReg .x7+0xffffffffffffffff#64=0#64 then 0x1cc8#64 else 0x1c18#64) := by
  simp only [next,Result.toState_pc,nextBlock.res,E.eval,CmpOp.eval,BinOp.eval]
  exact dispatchZero _

private theorem next_remaining (s : MachineState) : (next s).getReg .x7=s.getReg .x7+0xffffffffffffffff#64:=rfl

private theorem next_counter (s : MachineState) : (next s).getReg .x27=((s.getReg .x27).truncate 32+1#32).signExtend 64 := rfl

private theorem decrement (n : Nat) (bound:n+1<2^64) :
    BitVec.ofNat 64 (n+1)+0xffffffffffffffff#64=BitVec.ofNat 64 n := by
  rw [←show -(1#64)=0xffffffffffffffff#64 from rfl,←BitVec.sub_eq_add_neg]
  exact (bv_ofNat_sub (by omega : 1≤n+1) bound).trans (congrArg (BitVec.ofNat 64) (Nat.add_sub_cancel n 1))

private theorem target (n : Nat) (bound:n+1<2^64) :
    (if BitVec.ofNat 64 n=0#64 then 0x1cc8#64 else 0x1c18#64)=(if n=0 then 0x1cc8#64 else 0x1c18#64) := by
  by_cases h:n=0
  · simp [h]
  · have ne:BitVec.ofNat 64 n≠0#64:=by
      intro eq;have val:=congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n<2^64)] at val
      exact h val
    rw [if_neg ne,if_neg h]

theorem next_count (s : MachineState) (c n : Nat)
    (counter : s.getReg .x27=BitVec.ofNat 64 c) (left : s.getReg .x7=BitVec.ofNat 64 (n+1))
    (small : c+1<2^31) (bound : n+1<2^64) :
    (next s).getReg .x27=BitVec.ofNat 64 (c+1) ∧ (next s).getReg .x7=BitVec.ofNat 64 n ∧
    (next s).pc=(if n=0 then 0x1cc8#64 else 0x1c18#64) := by
  have sub: s.getReg .x7+0xffffffffffffffff#64=BitVec.ofNat 64 n :=
    (congrArg (·+0xffffffffffffffff#64) left).trans (decrement n bound)
  exact ⟨(next_counter s).trans ((congrArg (fun x : Word=>((x.truncate 32)+1#32).signExtend 64) counter).trans (increment c small)),
    (next_remaining s).trans sub, (branch_form s).trans ((congrArg (fun x : Word=>if x=0#64 then 0x1cc8#64 else 0x1c18#64) sub).trans (target n bound))⟩

theorem next_args (s : MachineState) (l lf tree c : Nat) (child : BitVec 256)
    (hs : args s l lf tree c child) (stride : s.getReg .x30=0x1000000#64) :
    args (next s) l lf tree (c+1) child := by
  obtain ⟨addr,site,lo,m1,m2,hi⟩:=hs
  refine ⟨?_,site,lo,m1,m2,hi⟩
  change s.getReg .x28+s.getReg .x30=_
  rw [addr,stride,show 0x1000000#64=BitVec.ofNat 64 (2^24) from rfl,←BitVec.ofNat_add]
  apply congrArg (BitVec.ofNat 64)
  unfold tag
  omega

theorem next_keep (s : MachineState) : RegsPreserved [.x7,.x27,.x28] s (next s) :=
  SymState.regsPreserved (st:=nextBlock.res.st) (by decide +kernel) _ _

#print axioms next_steps
#print axioms next_count
#print axioms next_args
end ShrincsGolfCandidate.Caps2833.Signer.Digest
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false

def wordAt (s : MachineState) (a v : Nat) := s.getMem (.ofNat 64 a) = .ofNat 64 v

/-- BGS uses its original 126/125-bit split in RAM, with the remaining high bits in the third word. -/
def forestOpenedAt (s : MachineState) (i v : Nat) : Prop :=
  let width := if i<50 then 126 else 125
  let a := 0x190000+24*i
  wordAt s a v ∧ wordAt s (a+8) (v/2^64 % 2^(width-64)) ∧ wordAt s (a+16) (v/2^width)

structure ForestMaterial (s : MachineState) (m : Forest.Signed) : Prop where
  position : wordAt s 0x1100 (F5Caps2833.Address.flat m.decode.position)
  claim : ∀ i : Fin 4, wordAt s (0x1080+8*i.val) (m.claim.toNat / 2^(64*i.val))
  salt : ∀ i : Fin 3, wordAt s (0x10a0+8*i.val) (m.salt / 2^(64*i.val))
  opened : ∀ i : Fin (52+m.decode.route.toNat), forestOpenedAt s i.val (m.openings i)

def forestPost (entry : MachineState) (cycleBound : Nat) (s : MachineState)
    (out : Option Forest.Signed) (cost : ExecCost) : Prop :=
  s.pc = 0x100c ∧ s.getReg .x2 = 0xe00000 ∧
  (∀ a : Word, a.toNat<80 ∨ dataBase signImage ≤ a.toNat → s.getMem a = entry.getMem a) ∧
  cost.steps ≤ cost.cycles ∧ cost.cycles ≤ cycleBound ∧ cost.calls=cost.blocks ∧
  match out with
  | none => s.getReg .x10 ≠ 0 ∧ cost.blocks=1+2^25
  | some m => s.getReg .x10 = 0 ∧ ForestMaterial s m ∧
    cost.blocks=Logical.Count.forestFixed m.decode.route+m.trials

/-- The wrapper can specialize this contract to its actual entry state. Memory hypotheses
are limited to the two inputs and the initialized physical read-only image section. -/
def ForestCall (stepBound cycleBound : Nat) : Prop :=
  ∀ (s : MachineState) (sk : SecretKey) (msg : Message),
    s.pc=0x3004 → s.getReg .x1=0x100c → s.getReg .x2=0xe00000 →
    readBuffer s 0 32 = sk → readBuffer s 48 32 = msg →
    (∀ a : Word, dataBase signImage ≤ a.toNat → a.toNat < MEMORY_BYTES →
      s.getMem a = (initialMachine.writeBytesAsWords (.ofNat 64 (dataBase signImage)) signImage.data).getMem a) →
    SimRun signImage s (Forest.signM sk msg) stepBound (forestPost s cycleBound)

end ShrincsGolfCandidate.Caps2833.Signer
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.HtEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev sp : Word := 0xdffe70#64
abbrev oldSp : Word := 0xe00000#64
abbrev savedRA : Word := 0xdffff8#64

def outside (x : Word) := x.toNat<sp.toNat ∨ oldSp.toNat≤x.toNat

private theorem fixed_ne (x a : Word) (hx : outside x) (inside : sp.toNat≤a.toNat ∧ a.toNat<oldSp.toNat) : x≠a := by
  rintro rfl
  unfold outside at hx
  omega

private theorem allocateStep (s : MachineState) (p:s.pc=0x18d4#64) (ss:s.getReg .x2=oldSp) :
    Steps signImage s 12 12 (b18d4 s) := by
  apply b18d4_steps s p
  simp only [Result.obligs,b18d4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,ss]
  decide

private theorem reserve (s : MachineState) (ss:s.getReg .x2=oldSp) :
    (b18d4 s).getMem savedRA=s.getReg .x1 := by
  let key : Addr:=⟨some (.reg .x2),0xfffffffffffffff8#64⟩
  have found: readMem {noAlias:=true} key b18d4Sym.res.st.mem=some (.reg .x1,[]) := rfl
  have a:key.eval s=savedRA:=by change s.getReg .x2+0xfffffffffffffff8#64=_;rw [ss];rfl
  have observed : (b18d4Sym.res.toState s).getMem (key.eval s)=(E.reg .x1).eval s :=
    Result.toState_getMem_of_read b18d4Sym.res s found (by trivial)
  exact (congrArg (fun x=>(b18d4Sym.res.toState s).getMem x) a.symm).trans observed

private theorem allocateFrame (s : MachineState) (ss:s.getReg .x2=oldSp) (x : Word) (hx:outside x) :
    (b18d4 s).getMem x=s.getMem x := by
  change memEval s b18d4Sym.res.st.mem x=_
  apply memEval_eq_of_ne;intro e he
  apply fixed_ne x _ hx
  have event : ∀e∈b18d4Sym.res.st.mem,
      sp.toNat ≤ (Addr.eval s e.1).toNat ∧ (Addr.eval s e.1).toNat < oldSp.toNat := by
    intro entry here
    simp only [b18d4Sym.res,List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [Addr.eval,E.eval,BinOp.eval,ss];decide
  exact event e he

theorem enter (s : MachineState) (p:s.pc=0x18d4#64) (ss:s.getReg .x2=oldSp) :
    Steps signImage s 12 12 (b18d4 s) ∧ (b18d4 s).pc=0x1904#64 ∧ (b18d4 s).getReg .x2=sp ∧
    (b18d4 s).getMem savedRA=s.getReg .x1 ∧ (∀x,outside x→(b18d4 s).getMem x=s.getMem x) := by
  refine ⟨allocateStep s p ss,rfl,?_,reserve s ss,allocateFrame s ss⟩
  change s.getReg .x2+0xfffffffffffffe70#64=sp
  rw [ss];rfl

abbrev claimOffset (k : Fin 4) : Word := sp+BitVec.ofNat 64 (192-8*k.val)
abbrev inputClaim (k : Fin 4) : Word := .ofNat 64 (0x1080+8*k.val)

theorem load_claim (s : MachineState) (p:s.pc=0x1904#64) (ss:s.getReg .x2=sp) :
    Steps signImage s 12 12 (b1904 s) ∧ (b1904 s).pc=0x1934#64 ∧ (b1904 s).getReg .x10=0x1080#64 ∧
    (∀ k:Fin 4,(b1904 s).getMem (claimOffset k)=s.getMem (inputClaim k)) ∧
    (∀x,outside x→(b1904 s).getMem x=s.getMem x) ∧ (b1904 s).getMem savedRA=s.getMem savedRA := by
  refine ⟨b1904_steps s p ?_,rfl,rfl,?_,?_,?_⟩
  · simp only [Result.obligs,b1904Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,ss]
    decide +kernel
  · intro k
    fin_cases k <;> simp [b1904,Result.toState_getMem,b1904Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,
      claimOffset,inputClaim,ss,sp]
  · intro x hx
    change memEval s b1904Sym.res.st.mem x=_
    apply memEval_eq_of_ne
    intro e he
    simp only [b1904Sym.res,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals apply fixed_ne x _ hx
    all_goals simp only [Addr.eval,E.eval,ss]
    all_goals decide +kernel
  · simp [b1904,Result.toState_getMem,b1904Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,ss,sp,savedRA]

#check enter
#check load_claim
end ShrincsGolfCandidate.Caps2833.Signer.HtEntry
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.GrindBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem to32 (n:Nat) : (BitVec.ofNat 64 n).truncate 32=BitVec.ofNat 32 n :=by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth,BitVec.toNat_ofNat]

private theorem small (n:Nat) (hn:n<400) : (BitVec.ofNat 32 n).signExtend 64=BitVec.ofNat 64 n :=by
  have trial:∀j:Fin 400,(BitVec.ofNat 32 j.val).signExtend 64=BitVec.ofNat 64 j.val:=by decide +kernel
  exact trial ⟨n,hn⟩

private theorem divWord (c b:Nat) (cb:c<2^32) (bb:b<2^32) (pos:0<b) (sm:c/b<183) :
    BinOp.eval (.w .divu) (.ofNat 64 c) (.ofNat 64 b)=.ofNat 64 (c/b) :=by
  change (wordResult .divu ((BitVec.ofNat 64 c).truncate 32) ((BitVec.ofNat 64 b).truncate 32)).signExtend 64=_
  rw [to32,to32]
  have dvd:BitVec.ofNat 32 b≠0#32:=by intro h;have eq:=congrArg BitVec.toNat h;simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bb] at eq;omega
  simp only [wordResult]
  have val:BitVec.ofNat 32 c/BitVec.ofNat 32 b=BitVec.ofNat 32 (c/b):=by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt cb,Nat.mod_eq_of_lt bb,Nat.mod_eq_of_lt (by omega : c/b<2^32)]
  rw [val,if_neg (show BitVec.ofNat 32 b ≠ (0:BitVec 32) from dvd),small _ (by omega)]

theorem charge (s:MachineState) (p:s.pc=0x1d9c#64) (c b old:Nat)
    (counter:s.getReg .x27=.ofNat 64 c) (bound:s.getReg .x31=.ofNat 64 b)
    (total:s.getReg .x15=.ofNat 64 old) (cb:c<2^32) (bb:b<2^32) (pos:0<b) (sm:c/b<183) (room:old≤182) :
    Steps signImage s 4 7 (b1d9c s) ∧ (b1d9c s).getReg .x15=.ofNat 64 (old+c/b) ∧
    (b1d9c s).pc=(if 182<old+c/b then 0x1e08#64 else 0x1dac#64) :=by
  have quotient:BinOp.eval (.w .divu) (s.getReg .x27) (s.getReg .x31)=.ofNat 64 (c/b):=by
    rw [counter,bound];exact divWord c b cb bb pos sm
  have joined:(b1d9c s).getReg .x15=.ofNat 64 (old+c/b):=by
    change BinOp.eval (.w .add) (BinOp.eval (.w .divu) (s.getReg .x27) (s.getReg .x31)) (s.getReg .x15)=_
    rw [quotient,total]
    change (wordResult .add ((BitVec.ofNat 64 (c/b)).truncate 32) ((BitVec.ofNat 64 old).truncate 32)).signExtend 64=_
    rw [to32,to32];change (BitVec.ofNat 32 (c/b)+BitVec.ofNat 32 old).signExtend 64=_
    rw [←BitVec.ofNat_add,Nat.add_comm,small _ (by omega)]
  refine ⟨b1d9c_steps s p (by trivial),joined,?_⟩
  change (if (182#64).ult ((b1d9c s).getReg .x15) then _ else _)=_
  rw [joined]
  unfold BitVec.ult;simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : old+c/b<2^64)]
  by_cases excessive:182<old+c/b <;>simp [excessive,E.eval]

#check charge
end ShrincsGolfCandidate.Caps2833.Signer.GrindBudget
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.HtRoute
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000

def marker (p : Position) : Word := if route p then 0#64 else 1#64

theorem decideRoute (p : Position) :
    (if (BitVec.ofNat 64 (Address.flat p) >>> 31).ult 31#64 then 1#64 else 0#64)=marker p := by
  have sm:=Address.flat_bound p
  have thresh:decide (31≤Address.flat p/2^31)=route p:=by
    change decide (31≤Address.flat p/2^31)=decide (124≤p.1.val)
    have bound:=p.2.isLt
    unfold Address.flat
    congr 1;apply propext;omega
  have bits:(BitVec.ofNat 64 (Address.flat p) >>> 31).toNat=Address.flat p/2^31:=by
    simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : Address.flat p<2^64),
      Nat.shiftRight_eq_div_pow]
  unfold BitVec.ult marker
  rw [bits,←thresh]
  have C:(31#64).toNat=31:=rfl
  rw [C]
  by_cases short:31≤Address.flat p/2^31
  · have no : ¬Address.flat p/2^31 < 31:=Nat.not_lt.mpr short
    rw [decide_eq_false no,decide_eq_true short];rfl
  · have yes : Address.flat p/2^31 < 31:=Nat.lt_of_not_ge short
    rw [decide_eq_true yes,decide_eq_false short];rfl

theorem dispatch (s : MachineState) (pc:s.pc=0x1934#64) (position : Position)
    (base:s.getReg .x10=0x1080#64) (stored:s.getMem 0x1100#64=.ofNat 64 (Address.flat position)) :
    Steps signImage s 12 12 (b1934 s) ∧ (b1934 s).pc=0x1964#64 ∧
    (b1934 s).getReg .x10=.ofNat 64 (Address.flat position) ∧ (b1934 s).getReg .x11=marker position ∧
    (b1934 s).getReg .x14=(if route position then 1#64 else 0#64) ∧
    (b1934 s).getReg .x16=(if route position then 37#64 else 38#64) ∧
    (b1934 s).getReg .x15=0#64 ∧ (b1934 s).getReg .x19=0#64 ∧ (b1934 s).getReg .x20=0#64 ∧
    (∀x,(b1934 s).getMem x=s.getMem x) := by
  have read:s.getMem (s.getReg .x10+128#64)=.ofNat 64 (Address.flat position):=by rw [base];exact stored
  have flag:(b1934 s).getReg .x11=marker position := by
    change (if (s.getMem (s.getReg .x10+128#64) >>> 31).ult 31#64 then 1#64 else 0#64)=_
    rw [read,decideRoute]
  refine ⟨b1934_steps s pc ?_,rfl,read,flag,?_,?_,rfl,rfl,rfl,fun _=>rfl⟩
  · simp [Result.obligs,b1934Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base] <;> decide
  · change (b1934 s).getReg .x11 ^^^ 1#64=_
    rw [flag];cases h:route position <;> simp [marker,h]
  · change (b1934 s).getReg .x11+37#64=_
    rw [flag];cases h:route position <;> simp [marker,h]
#check dispatch
end ShrincsGolfCandidate.Caps2833.Signer.HtRoute
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.HtBoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev sp:=HtEntry.sp
abbrev middle(s:MachineState):=b1994 (b1964 s)
abbrev finish(s:MachineState):=b19f4 (b19c4 (middle s))
abbrev offset (p:Logical.Position) : Word:=if route p then 16#64 else 0#64

theorem steps (s:MachineState) (p:s.pc=0x1964#64) (ss:s.getReg .x2=sp) :
    Steps signImage s 41 41 (finish s) ∧ (finish s).pc=0x1a58#64 :=by
  have a:=b1964_steps s p (by simp [Result.obligs,b1964Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,sp] <;> decide)
  have next (t:MachineState) (p:t.pc=0x1994#64) (st:t.getReg .x2=sp) := b1994_steps t p (by
    simp [Result.obligs,b1994Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,st,sp] <;> decide)
  have third (t:MachineState) (p:t.pc=0x19c4#64) (st:t.getReg .x2=sp) := b19c4_steps t p (by
    simp [Result.obligs,b19c4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,st,sp] <;> decide)
  have fourth (t:MachineState) (p:t.pc=0x19f4#64) (st:t.getReg .x2=sp) := b19f4_steps t p (by
    simp [Result.obligs,b19f4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,st,sp] <;> decide)
  exact ⟨((a.trans (next _ rfl ss)).trans (third _ rfl ss)).trans (fourth _ rfl ss),rfl⟩

private theorem normalized (p:Logical.Position) :
    BitVec.ofNat 64 (Address.flat p)+((HtRoute.marker p-1#64) &&& 0xfffffff840000000#64) = BitVec.ofNat 64 (Address.loc p) :=by
  by_cases deep:Address.deep p
  · have r:route p=false:=by unfold route;exact decide_eq_false (by exact Nat.not_le.mpr deep)
    rw [HtRoute.marker,r];simp only [Bool.false_eq_true,if_false]
    rw [(Address.local_deep p deep).1];exact BitVec.add_zero _
  · have r:route p=true:=by unfold route;exact decide_eq_true (Nat.le_of_not_gt deep)
    rw [HtRoute.marker,r];simp only [if_true]
    have eq:=(Address.local_short p deep).1
    rw [eq,BitVec.ofNat_add,BitVec.add_assoc];exact BitVec.add_zero _

theorem normalized_at (s:MachineState) (p:Logical.Position) (v:s.getReg .x10=.ofNat 64 (Address.flat p))
    (sub:s.getReg .x12=HtRoute.marker p-1#64) (bias:s.getReg .x13=0xffffffffffffffe1#64) :
    (b1964 s).getReg .x13=BitVec.ofNat 64 (Address.loc p) :=by
  change s.getReg .x10+(s.getReg .x12 &&& (s.getReg .x13 <<< 30))=_
  rw [v,sub,bias];exact normalized p

private theorem minus_one (x:Word) : x+0xffffffffffffffff#64=x-1#64:=by rw [BitVec.sub_eq_add_neg];rfl

theorem additional (s:MachineState) (p:Logical.Position) (v:(b1934 s).getReg .x11=HtRoute.marker p) :
    (b1934 s).getReg .x12=HtRoute.marker p-1#64 ∧ (b1934 s).getReg .x13=0xffffffffffffffe1#64 ∧
    (b1934 s).getReg .x29=0xffffffff#64 :=by
  refine ⟨?_,rfl,rfl⟩
  have h : (b1934 s).getReg .x12 = (b1934 s).getReg .x11 + 0xffffffffffffffff#64 := rfl
  calc
    _ = (b1934 s).getReg .x11 + 0xffffffffffffffff#64 := h
    _ = HtRoute.marker p + 0xffffffffffffffff#64 := congrArg (fun x : Word => x + 0xffffffffffffffff#64) v
    _ = _ := minus_one (HtRoute.marker p)

#check steps
#check normalized_at
end ShrincsGolfCandidate.Caps2833.Signer.HtBoot
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafBegin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
abbrev sp:Word:=0xdffc80#64
abbrev fork (s:MachineState):=b170c (b16f8 s)
abbrev branch (r:Bool) (l:Fin 4) := r && decide (l.val=3)
def picked (s:MachineState) (r:Bool) (l:Fin 4) :=
  if branch r l then b1728 (fork s) else b1720 (fork s)
abbrev ready (s:MachineState) (r:Bool) (l:Fin 4) := b1764 (b1734 (picked s r l))
structure Inputs (s:MachineState) (r:Bool) (l:Fin 4) : Prop where
 stack : s.getReg .x2=sp
 route : s.getReg .x11=if r then 1#64 else 0#64
 layerId : s.getReg .x12=.ofNat 64 l.val
 length : s.getReg .x28=.ofNat 64 (params r l.val).len

private theorem shape:∀(r:Bool) (l:Fin 4), BitVec.ofNat 64 (params r l.val).len≠0#64 :=by
 intro r (l:Fin 4);cases r <;>fin_cases l <;>decide +kernel

theorem steps (s:MachineState) (pc:s.pc=0x16f8#64) (r:Bool) (l:Fin 4) (a:Inputs s r l) :
  let n:=if branch r l then 38 else 37
  let c:=if branch r l then 47 else 46
  Steps keygenImage s n c (ready s r l) ∧ (ready s r l).pc=0x17e8#64 :=by
  let t:=b16f8 s
  have p1:=b16f8_steps s pc (by simp [Result.obligs,b16f8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a.stack,sp] <;> decide)
  have tpc:t.pc=0x170c#64:=by
    change (if s.getReg .x28==0#64 then _ else _)=_
    simp [a.length,shape r l,E.eval]
  have p2:=b170c_steps t tpc (by trivial)
  have branches:(fork s).pc=(if branch r l then 0x1728#64 else 0x1720#64):=by
    have rt:t.getReg .x11=if r then 1#64 else 0#64:=a.route
    have lt:t.getReg .x12=.ofNat 64 l.val:=a.layerId
    change (b170c t).pc=_
    simp only [b170c,b170cSym.res,Result.toState_pc,E.eval,BinOp.eval,CmpOp.eval,rt,lt]
    cases r <;>fin_cases l <;>rfl
  have tail (u:MachineState) (here:u.pc=0x1734#64):
    Steps keygenImage u 25 31 (b1764 (b1734 u)):=
    (b1734_steps u here (by trivial)).trans (b1764_steps _ rfl (by trivial))
  by_cases z:branch r l=true
  · rw [if_pos z] at branches
    have p3:=b1728_steps (fork s) branches (by trivial)
    have allSteps:=((p1.trans p2).trans p3).trans (tail (b1728 (fork s)) rfl)
    simpa only [picked,ready,z,if_true] using And.intro allSteps (show (b1764 (b1734 (b1728 (fork s)))).pc=0x17e8#64 from rfl)
  · rw [if_neg z] at branches
    have p3:=b1720_steps (fork s) branches (by trivial)
    have allSteps:=((p1.trans p2).trans p3).trans (tail (b1720 (fork s)) rfl)
    simpa only [picked,ready,if_neg z] using And.intro allSteps (show (b1764 (b1734 (b1720 (fork s)))).pc=0x17e8#64 from rfl)

#print axioms steps
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafBegin
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev sp : Word := 0xdffc80#64
abbrev caller : Word := 0xdffee0#64
abbrev head (s : MachineState) := b16d0 (b16a0 (b1670 s))
abbrev lengthState (s : MachineState) := b16f4 (head s)
def lenSlot (r : Bool) (l : Fin 4) : Word := .ofNat 64 (16776288+4*((if r then 4 else 0)+l.val))
set_option linter.unusedSimpArgs false

theorem first_frame (s : MachineState) (p:s.pc=0x1670#64) (ss:s.getReg .x2=caller) :
    Steps keygenImage s 12 12 (b1670 s) ∧ (b1670 s).pc=0x16a0#64 ∧ (b1670 s).getReg .x2=sp := by
  refine ⟨b1670_steps s p ?_,rfl,?_⟩
  · simp only [Result.obligs,b1670Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,ss]
    decide +kernel
  · change s.getReg .x2+0xfffffffffffffda0#64=sp
    rw [ss];rfl

theorem second_frame (s : MachineState) (p:s.pc=0x16a0#64) (ss:s.getReg .x2=sp) :
    Steps keygenImage s 12 12 (b16a0 s) ∧ (b16a0 s).pc=0x16d0#64 ∧ (b16a0 s).getReg .x2=sp := by
  refine ⟨b16a0_steps s p ?_,rfl,ss⟩
  simp only [Result.obligs,b16a0Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,ss]
  decide +kernel

theorem table_pointer (s : MachineState) (r : Bool) (l : Fin 4)
    (rr:s.getReg .x11=if r then 1#64 else 0#64) (ll:s.getReg .x12=.ofNat 64 l.val) :
    (b16d0 s).getReg .x10=lenSlot r l :=by
  simp only [b16d0,Result.toState_getReg,b16d0Sym.res,RegFile.get,E.eval,BinOp.eval,rr,ll]
  cases r <;>fin_cases l <;>decide +kernel

#check first_frame
#check second_frame
#check table_pointer
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafPrologue
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem first_regs (s:MachineState) :
    (b1670 s).getReg .x11=s.getReg .x11 ∧ (b1670 s).getReg .x12=s.getReg .x12 := ⟨rfl,rfl⟩
theorem second_regs (s:MachineState) :
    (b16a0 s).getReg .x11=s.getReg .x11 ∧ (b16a0 s).getReg .x12=s.getReg .x12 := ⟨rfl,rfl⟩
theorem pointer_frame (s:MachineState) (p:s.pc=0x16d0#64) :
    Steps keygenImage s 9 9 (b16d0 s) ∧ (b16d0 s).pc=0x16f4#64 ∧
    (b16d0 s).getReg .x2=s.getReg .x2 := ⟨b16d0_steps s p (by trivial),rfl,rfl⟩
theorem length_frame (s:MachineState) (p:s.pc=0x16f4#64)
    (va:accessValid (s.getReg .x10) 4=true) :
    Steps keygenImage s 1 1 (b16f4 s) ∧ (b16f4 s).pc=0x16f8#64 ∧
    (b16f4 s).getReg .x2=s.getReg .x2 :=by
  have add_zero (x:Word) : x+signExtend12 0#12=x :=by
    change x+(0:Word)=x; exact BitVec.add_zero x
  refine ⟨b16f4_steps s p (by rw [add_zero];exact va),?_,rfl⟩
  change s.pc+4=0x16f8#64;rw [p];rfl
#check length_frame
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafPrologue
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafBegin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def capSrc (r:Bool) (l:Fin 4) : Word := .ofNat 64 (16776320+92*((if r then 4 else 0)+l.val))

theorem src (s:MachineState) (r:Bool) (l:Fin 4) (route:s.getReg .x11=if r then 1#64 else 0#64)
    (layer:s.getReg .x12=.ofNat 64 l.val) :
    (b1764 (b1734 s)).getReg .x13=capSrc r l := by
  simp only [b1764,b1734,b1764Sym.res,b1734Sym.res,Result.toState_getReg,RegFile.get,E.eval,BinOp.eval,route,layer]
  cases r <;>fin_cases l <;>decide +kernel

theorem leaf_pool (s:MachineState) (r:Bool) (l:Fin 4) (lf:Nat) (a:Inputs s r l) (leaf:s.getReg .x13=.ofNat 64 lf) :
    (picked s r l).getReg .x29=.ofNat 64 (Pool.base r l lf) := by
  by_cases h:branch r l=true
  · rw [picked,if_pos h]
    change s.getReg .x13*20#64+124#64=_
    rw [leaf];unfold Pool.base
    rw [show (r && decide (l.val=3))=true from h]
    simp only [if_true]
    change BitVec.ofNat 64 lf*BitVec.ofNat 64 20+BitVec.ofNat 64 124=_
    rw [←BitVec.ofNat_mul,←BitVec.ofNat_add,Nat.mul_comm]
  · rw [picked,if_neg h]
    change s.getReg .x28*s.getReg .x13=_
    rw [a.length,leaf,←BitVec.ofNat_mul];unfold Pool.base
    rw [if_neg h]

theorem capture_mark (s:MachineState) (lf sel:Word) (ls:s.getReg .x13=lf) (ss:s.getReg .x15=sel) :
    (b1764 (b1734 s)).getReg .x19=if sel=lf then 0xffffffffffffffff#64 else 0#64 := by
  simp only [b1764,b1734,b1764Sym.res,b1734Sym.res,Result.toState_getReg,RegFile.get,E.eval,BinOp.eval,ls,ss]
  by_cases same:sel=lf
  · rw [if_pos same,same,BitVec.xor_self];rfl
  · have nz:(sel ^^^ lf)≠0#64:=fun e=>same (BitVec.xor_eq_zero_iff.mp e)
    have pos:0<(sel ^^^ lf).toNat:=by
      apply Nat.pos_of_ne_zero
      intro eq;apply nz;exact BitVec.eq_of_toNat_eq eq
    have test:(0#64).ult (sel ^^^ lf)=true:=BitVec.ult_iff_toNat_lt.mpr pos
    simp only [test,if_true,if_neg same];rfl

#print axioms capture_mark
#check leaf_pool
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafBegin
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem inData : ∀r l, accessValid (lenSlot r l) 4=true ∧ caller.toNat≤(lenSlot r l).toNat ∧
  caller.toNat≤(alignToDword (lenSlot r l)).toNat := by intro r l;cases r <;>fin_cases l <;>decide +kernel

#check inData
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafPrologue
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem call (s : MachineState) (p:s.pc=0x1670#64) (ss:s.getReg .x2=caller) (r : Bool) (l : Fin 4)
    (rr:s.getReg .x11=if r then 1#64 else 0#64) (ll:s.getReg .x12=.ofNat 64 l.val) :
    Steps keygenImage s 34 34 (lengthState s) ∧ (lengthState s).pc=0x16f8#64 ∧
    (lengthState s).getReg .x2=sp ∧ (head s).getReg .x10=lenSlot r l := by

  let a:=b1670 s
  let b:=b16a0 a
  let c:=b16d0 b
  obtain ⟨stepA,pcA,spA⟩:=first_frame s p ss
  obtain ⟨stepB,pcB,spB⟩:=second_frame a pcA spA
  obtain ⟨stepC,pcC,spC⟩:=pointer_frame b pcB
  have ar:a.getReg .x11=s.getReg .x11:=(first_regs s).1
  have al:a.getReg .x12=s.getReg .x12:=(first_regs s).2
  have br:b.getReg .x11=a.getReg .x11:=(second_regs a).1
  have bl:b.getReg .x12=a.getReg .x12:=(second_regs a).2
  have addr:c.getReg .x10=lenSlot r l:=table_pointer b r l (br.trans (ar.trans rr)) (bl.trans (al.trans ll))
  have ok:accessValid (c.getReg .x10) 4=true:=by rw [addr];exact (inData r l).1
  obtain ⟨stepD,pcD,spD⟩:=length_frame c pcC ok
  exact ⟨((stepA.trans stepB).trans stepC).trans stepD,pcD,spD.trans (spC.trans spB),addr⟩
#check call
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafPrologue
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem memory_high (s : MachineState) (ss:s.getReg .x2=caller) (a : Word) (high:caller.toNat≤a.toNat) :
    (head s).getMem a=s.getMem a := by
  have below (o : Nat) (ho:o<608) : a≠sp+BitVec.ofNat 64 o := by
    intro e
    have q:=congrArg BitVec.toNat e
    change 0xdffee0≤a.toNat at high
    rw [BitVec.toNat_add,show sp.toNat=0xdffc80 from rfl,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at q
    omega
  have B (off : Word) (h:off.toNat<608) : a≠sp+off:=by simpa using below off.toNat h
  have base : caller+0xfffffffffffffda0#64=sp:=rfl
  simp only [head,b16d0,b16a0,b1670,Result.toState_getMem,Result.toState_getReg,
    b16d0Sym.res,b16a0Sym.res,b1670Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,ss,base]
  have C (off:Word) (lo:(caller+off).toNat<caller.toNat) : a≠caller+off:=by
    intro e;rw [e] at high;omega
  repeat' first | rw [if_neg (B _ (by decide))] | rw [if_neg (C _ (by decide))] | rfl

#check memory_high
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafPrologue
end
