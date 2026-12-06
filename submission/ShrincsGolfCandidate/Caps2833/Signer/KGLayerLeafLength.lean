import ShrincsGolfCandidate.Caps2833.Signer.DigestInput
import ShrincsGolfCandidate.Caps2833.KG.Caps
import ShrincsGolfCandidate.Caps2833.Logical.GateMass
import ShrincsGolfCandidate.Caps2833.Signer.GrindCharge
import ShrincsGolfCandidate.Caps2833.Signer.Entry
import ShrincsGolfCandidate.Caps2833.Signer.HtControlBlocksA
import ShrincsGolfCandidate.Caps2833.Signer.AllBounded
import ShrincsGolfCandidate.F5_2871.Machine.Base
import ShrincsGolfCandidate.Caps2833.Signer.DivideMiddle
import ShrincsGolfCandidate.Caps2833.Signer.PoolGeometry

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem read_length (s : MachineState) (r : Bool) (l : Fin 4) (ss:s.getReg .x2=caller)
    (rom:(s.getWord32 (lenSlot r l)).toNat=(params r l.val).len) (addr:(head s).getReg .x10=lenSlot r l) :
    (lengthState s).getReg .x28=.ofNat 64 (params r l.val).len := by
  have same:(head s).getWord32 (lenSlot r l)=s.getWord32 (lenSlot r l):=by
    unfold MachineState.getWord32
    rw [memory_high s ss _ (inData r l).2.2]
  change LoadKind.read (head s) ((head s).getReg .x10+signExtend12 0#12) .wu=_
  have noOffset (x:Word) : x+signExtend12 0#12=x:=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,show (signExtend12 0#12).toNat=0 from rfl,Nat.add_zero,Nat.mod_eq_of_lt x.isLt]
  rw [noOffset,addr]
  change ((head s).getWord32 (lenSlot r l)).zeroExtend 64=_
  rw [same]
  apply BitVec.eq_of_toNat_eq
  have obs: (s.getWord32 (lenSlot r l)).toNat=(params r l.val).len:=rom
  simp [BitVec.toNat_setWidth,BitVec.toNat_ofNat,obs]

#check read_length
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafPrologue
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.TopData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical KG.Caps
set_option autoImplicit false
set_option maxHeartbeats 850000
def ll (r:Bool) : Word := if r then 0xfffc7c#64 else 0xfffc6c#64
def cap (r:Bool) : Word := if r then 0xffff04#64 else 0xfffd94#64

theorem len (s:MachineState) (p:TopTable s) (r:Bool) :
    (s.getWord32 (ll r)).toNat=(params r 3).len := by
  cases r
  · rw [show ll false=0xfffc6c#64 from rfl,p.deepLength];rfl
  · rw [show ll true=0xfffc7c#64 from rfl,p.shortLength];rfl

theorem value (s:MachineState) (p:TopTable s) (r:Bool) (k:Fin 23) (live:k.val<(params r 3).len) :
    (s.getWord32 (cap r+BitVec.ofNat 64 (4*k.val))).zeroExtend 64=BitVec.ofNat 64 ((params r 3).cap k.val) := by
  cases r
  · let j:Fin 21:=⟨k.val,live⟩
    change (s.getWord32 (0xfffd94#64+BitVec.ofNat 64 (4*j.val))).zeroExtend 64=_
    rw [p.deepCap j]
    change (BitVec.ofNat 32 (if k.val<16 then 53 else 52)).zeroExtend 64=_
    fin_cases k <;> first | decide +kernel | omega
  · let j:Fin 20:=⟨k.val,live⟩
    change (s.getWord32 (0xffff04#64+BitVec.ofNat 64 (4*j.val))).zeroExtend 64=_
    rw [p.shortCap j]
    have f:∀a:Fin 20,(65#32).zeroExtend 64=BitVec.ofNat 64 ((params true 3).cap a.val):=by decide +kernel
    exact f j

theorem valid (r:Bool) (k:Fin 23) :
    accessValid (cap r+BitVec.ofNat 64 (4*k.val)) 4=true ∧
    0xfffc40≤(alignToDword (cap r+BitVec.ofNat 64 (4*k.val))).toNat := by
  cases r <;>fin_cases k <;>first | decide +kernel | omega

#check value
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.TopData
end

section

noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000

def rodata (s : MachineState) := ∀ a : Word, dataBase signImage ≤ a.toNat → a.toNat < MEMORY_BYTES →
  s.getMem a = (initialMachine.writeBytesAsWords (.ofNat 64 (dataBase signImage)) signImage.data).getMem a

def represents (s : MachineState) : Option (Bytes 2833) → Prop
 | none => s.getReg .x10 ≠ 0
 | some b => s.getReg .x10 = 0 ∧ readBuffer s 80 2833=b

def HtCall (steps cycles : Nat) : Prop :=
  ∀ (s : MachineState) (sk : SecretKey) (f : Forest.Signed),
    s.pc=0x18d4 → s.getReg .x1=0x1018 → s.getReg .x2=0xe00000 →
    readBuffer s 0 32 = sk → rodata s → ForestMaterial s f →
    SimRun signImage s (afterForest sk (some f)) steps
      (fun t o c => t.pc=0x1018 ∧ represents t o ∧ c.cycles≤cycles)

def Frame (s t : MachineState) :=
  ∀ a : Word, a.toNat<80 ∨ dataBase signImage ≤ a.toNat → t.getMem a = s.getMem a

theorem frame_sk (s t : MachineState) (keep : Frame s t) : readBuffer t 0 32 = readBuffer s 0 32 := by
  change readBuffer t (0#64).toNat (8*4) = readBuffer s (0#64).toNat (8*4)
  rw [readBuffer_eq_packWords _ _ _ (by decide) (by decide),readBuffer_eq_packWords _ _ _ (by decide) (by decide)]
  apply congrArg (ShrincsGolfCandidate.F5_2871.Requests.packWords 4)
  funext j
  apply keep
  left
  fin_cases j <;> decide

theorem frame_rodata (s t : MachineState) (hs : rodata s) (keep : Frame s t) : rodata t :=
  fun a ha hb => (keep a (.inr ha)).trans (hs _ ha hb)

def beforeHalt (m : Nat) (s : MachineState) (o : Option (Bytes 2833)) (c : ExecCost) :=
  s.pc=0x1018 ∧ represents s o ∧ c.cycles≤m

theorem callerAfter (sk : SecretKey) (base t : MachineState) (out : Option Forest.Signed)
    (fc : ExecCost) (foreCycles hs hc : Nat) (ht : HtCall hs hc)
    (keepSk : readBuffer base 0 32=sk) (ro : rodata base) (post : forestPost base foreCycles t out fc) :
    SimRun signImage t (afterForest sk out) (3+hs) (beforeHalt (3+hc)) := by
  obtain ⟨pc,sp,keep,_,_,_,outc⟩:=post
  have branch:=Entry.forestBranch t pc
  cases out with
  | none =>
    rcases outc with ⟨ne,_⟩
    rw [if_neg ne] at branch
    apply (SimRun.of_steps_val (none : Option (Bytes 2833)) branch).conseq (by omega)
    rintro u a c ⟨rfl,rfl,rfl⟩ _
    exact ⟨rfl,ne,by dsimp;omega⟩
  | some f =>
    rcases outc with ⟨zero,material,_⟩
    rw [if_pos zero] at branch
    let u:=Entry.htState (t.setPC 0x1010)
    have call:=Entry.callHt (t.setPC 0x1010) rfl
    have m : ForestMaterial u f := ⟨material.position,material.claim,material.salt,material.opened⟩
    have hrun:=ht u sk f rfl rfl sp ((frame_sk base t keep).trans keepSk) (frame_rodata base t ro keep) m
    apply (SimRun.steps_then (branch.trans call) hrun).conseq (by omega)
    rintro v a c ⟨c',⟨pc',result,cb⟩,_,rfl⟩ _
    exact ⟨pc',result,by dsimp [ExecCost.add];omega⟩

theorem body (s : MachineState) (sk : SecretKey) (msg : Message) (fs fc hs hc : Nat)
    (forest : ForestCall fs fc) (ht : HtCall hs hc)
    (pc : s.pc=0x1000) (key : readBuffer s 0 32=sk) (message : readBuffer s 48 32=msg) (ro : rodata s) :
    SimRun signImage s (signProgram sk msg) (3+fs+(3+hs)) (beforeHalt (3+fc+(3+hc))) := by
  let u:=Entry.forestState s
  have fore:=forest u sk msg rfl rfl rfl key message ro
  have hf:=SimRun.bind fore (fun t o c post _ => callerAfter sk u t o c fc hs hc ht key ro post)
  apply (SimRun.steps_then (Entry.callForest s pc) hf).conseq (by omega)
  rintro v o c ⟨c',⟨t,a,cA,cB,post,_,⟨vpc,out,lastB⟩,_,rfl⟩,_,rfl⟩ _
  have bound:=post.2.2.2.2.1
  exact ⟨vpc,out,by dsimp [ExecCost.add];omega⟩

def outcome (e : Execution) : Option (Bytes 2833) → Prop
 | none => e.exit = .failure
 | some b => e.exit = .success ∧ readBuffer e.state 80 2833=b

theorem run (s : MachineState) (sk : SecretKey) (msg : Message) (fs fc hs hc fuel : Nat)
    (forest : ForestCall fs fc) (ht : HtCall hs hc)
    (pc : s.pc=0x1000) (key : readBuffer s 0 32=sk) (message : readBuffer s 48 32=msg) (ro : rodata s)
    (budget : 8+fs+hs≤fuel) :
    ExecSim (fun e o blocks _ => outcome e o ∧ e.cycles≤8+fc+hc ∧ e.compressions=blocks)
      (Riscv.execute signImage fuel s) (signProgram sk msg) := by
  have full:=body s sk msg fs fc hs hc forest ht pc key message ro
  have term:=full.then_steps (f:=Entry.exitState) (fun u _ _ post _=>Entry.setExit u post.1)
  apply term.halt (by omega)
  rintro t o c ⟨u,c',⟨pc',out,cb⟩,_,rfl,rfl⟩ _
  refine ⟨Entry.exitFetch _ rfl,rfl,?_,by dsimp [ExecCost.add];omega,rfl⟩
  cases o with
  | none => exact if_neg out
  | some b => exact ⟨if_pos out.1,out.2⟩

#print axioms run
end ShrincsGolfCandidate.Caps2833.Signer
end
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev sp : Word := 0xdffe70#64
abbrev slot : Word := 0xdffff8#64
abbrev done (s : MachineState) := b1e48 (b1e18 s)

theorem epilogue (s : MachineState) (pc:s.pc=0x1e18#64) (stk:s.getReg .x2=sp) (ra:s.getMem slot=0x1018#64) :
    Steps signImage s 15 15 (done s) ∧ (done s).pc=0x1018#64 ∧ (done s).getReg .x2=0xe00000#64 ∧
    (done s).getReg .x10=s.getReg .x10 ∧ (∀ a,(done s).getMem a=s.getMem a) ∧
    readBuffer (done s) 80 2833=readBuffer s 80 2833 := by
  let t:=b1e18 s
  have st:t.getReg .x2=sp:=stk
  have rr:t.getReg .x1=0x1018#64:=by change s.getMem (s.getReg .x2+392#64)=_;rw [stk];exact ra
  have first:=b1e18_steps s pc (by simp [Result.obligs,b1e18Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stk,sp] <;> decide)
  have last:=b1e48_steps t rfl (by simp [Result.obligs,b1e48Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,st,sp] <;> decide)
  refine ⟨first.trans last,?_,?_,rfl,fun _=>rfl,rfl⟩
  · change (b1e48 t).pc=_
    simp only [b1e48,Result.toState_pc,b1e48Sym.res,E.eval,BinOp.eval,rr] <;> rfl
  · change t.getReg .x2+400#64=_;rw [st];rfl

theorem failed (s : MachineState) (pc:s.pc=0x1e08#64) (stk:s.getReg .x2=sp) (ra:s.getMem slot=0x1018#64) :
    ∃ t,Steps signImage s 17 17 t ∧ t.pc=0x1018#64 ∧ t.getReg .x2=0xe00000#64 ∧ represents t none ∧
      ∀ a,t.getMem a=s.getMem a := by
  let t:=b1e08 s
  have zero:=b1e08_steps s pc (by trivial)
  obtain ⟨e,ret,outer,status,mem,_⟩:=epilogue t rfl stk ra
  refine ⟨done t,zero.trans e,ret,outer,?_,mem⟩
  show (done t).getReg .x10≠0
  rw [status];change 1#64≠0#64;decide

theorem pack_entry (s : MachineState) (pc:s.pc=0x1e10#64) :
    Steps signImage s 2 2 (b1e10 s) ∧ (b1e10 s).pc=0x25b8#64 ∧ (b1e10 s).getReg .x1=0x1e18#64 ∧
    (b1e10 s).getReg .x2=s.getReg .x2 ∧ ∀ a,(b1e10 s).getMem a=s.getMem a :=
  ⟨b1e10_steps s pc (by trivial),rfl,rfl,rfl,fun _=>rfl⟩

#print axioms epilogue
#print axioms failed
#print axioms pack_entry
end ShrincsGolfCandidate.Caps2833.Signer.Final
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev start (sk : SecretKey) (msg : Message) := initialState submission .sign (sk,msg)
private def dataState := initialMachine.writeBytesAsWords (.ofNat 64 (dataBase signImageT)) signImageT.data
private def withKey (sk : SecretKey) := dataState.writeBytesAsWords 0 (bytes sk)
private def withMessage (sk : SecretKey) (msg : Message) := (withKey sk).writeBytesAsWords 48 (bytes msg)

private theorem pc_written (s : MachineState) (a : Word) (bs : List Byte) :
  (s.writeBytesAsWords a bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s a with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b tl =>
      rw [MachineState.writeBytesAsWords]
      have hn : ((b::tl).drop 8).length < (b::tl).length := by simp
      rw [ih _ hn];rfl

private theorem outside (s : MachineState) (base : Nat) (v : Bytes 32) (a : Word)
    (small : base≤48) (out : a.toNat<base ∨ base+32≤a.toNat) :
    (s.writeBytesAsWords (.ofNat 64 base) (bytes v)).getMem a=s.getMem a := by
  apply getMem_writeBytesAsWords_ne
  intro k hk eq
  have nn:=congrArg BitVec.toNat eq
  simp [bytes] at hk
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at nn
  omega

private theorem installed (s : MachineState) (base : Nat) (sb : base≤48) (al : base%8=0) (v : Bytes 32) :
    readBuffer (s.writeBytesAsWords (.ofNat 64 base) (bytes v)) base 32=v := by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  rw [readBuffer_getLsbD _ _ _ i hi]
  have frame:=getByte_writeBytesAsWords_bytes s (.ofNat 64 base) v
    (by simp only [BitVec.toNat_ofNat];omega) (by simp only [BitVec.toNat_ofNat];omega) (i/8) (by omega)
  rw [←BitVec.ofNat_add] at frame
  rw [frame, BitVec.getLsbD_extractLsb']
  simp only [show i%8<8 by omega,decide_true,Bool.true_and,show 8*(i/8)+i%8=i by omega]

private theorem below_message (s : MachineState) (msg : Message) :
    readBuffer (s.writeBytesAsWords 48 (bytes msg)) 0 32 = readBuffer s 0 32 := by
  change readBuffer _ (0#64).toNat (8*4)=readBuffer _ (0#64).toNat (8*4)
  rw [readBuffer_eq_packWords _ _ _ (by decide) (by decide),readBuffer_eq_packWords _ _ _ (by decide) (by decide)]
  apply congrArg (ShrincsGolfCandidate.F5_2871.Requests.packWords 4)
  funext j
  apply outside _ 48 msg _ (by decide)
  left
  fin_cases j <;> decide

private theorem ready_key (sk : SecretKey) (msg : Message) : readBuffer (withMessage sk msg) 0 32=sk :=
  (below_message (withKey sk) msg).trans (installed dataState 0 (by decide) (by decide) sk)

private theorem ready_msg (sk : SecretKey) (msg : Message) : readBuffer (withMessage sk msg) 48 32=msg :=
  installed (withKey sk) 48 (by decide) (by decide) msg

private theorem ready_data (sk : SecretKey) (msg : Message) (a : Word) (hb : 80≤a.toNat) :
    (withMessage sk msg).getMem a=dataState.getMem a :=
  (outside (withKey sk) 48 msg a (by decide) (by omega)).trans
    (outside dataState 0 sk a (by decide) (by omega))

theorem inputs (sk : SecretKey) (msg : Message) : let s:=start sk msg
    s.pc=0x1000 ∧ readBuffer s 0 32=sk ∧ readBuffer s 48 32=msg ∧ rodata s := by
  refine ⟨?_,ready_key sk msg,ready_msg sk msg,?_⟩
  · change (withMessage sk msg).pc=0x1000
    simp only [withMessage,withKey,dataState,pc_written];rfl
  · intro a ha _
    rw [← c33trim_load_sign]
    apply ready_data
    rw [sign_dataBase] at ha
    omega

theorem sign_run (sk : SecretKey) (msg : Message) (fs fc hs hc : Nat)
    (forest : ForestCall fs fc) (ht : HtCall hs hc) (budget : 8+fs+hs≤CYCLE_LIMIT) :
    ExecSim (fun e o blocks _ => outcome e o ∧ e.cycles≤8+fc+hc ∧ e.compressions=blocks)
      (Riscv.execute signImage CYCLE_LIMIT (start sk msg)) (signProgram sk msg) :=
  let ⟨pc,key,message,ro⟩:=inputs sk msg
  run _ sk msg fs fc hs hc CYCLE_LIMIT forest ht pc key message ro budget

#print axioms inputs
#print axioms sign_run
end ShrincsGolfCandidate.Caps2833.Signer
end

section

noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.Reachable
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000

/-- Finite wire ranges and route agreement produced by every successful physical forest call. -/
structure ForestLegal (m : Forest.Signed) : Prop where
  salt : m.salt < 36079*2^113
  openings : ∀ i, m.openings i < (if i.val<50 then 2 else 1)*36079*2^112
  route : m.decode.route = decide (124≤m.decode.position.1.val)

def legal : Option Forest.Signed → Prop
 | none => True
 | some m => ForestLegal m

def ForestCall (stepBound cycleBound : Nat) : Prop :=
  ∀ (s : MachineState) (sk : SecretKey) (msg : Message),
    s.pc=0x3004 → s.getReg .x1=0x100c → s.getReg .x2=0xe00000 →
    readBuffer s 0 32 = sk → readBuffer s 48 32 = msg →
    (∀ a : Word, dataBase signImage ≤ a.toNat → a.toNat < MEMORY_BYTES →
      s.getMem a = (initialMachine.writeBytesAsWords (.ofNat 64 (dataBase signImage)) signImage.data).getMem a) →
    SimRun signImage s (Forest.signM sk msg) stepBound (fun t o c => forestPost s cycleBound t o c ∧ legal o)

def HtCall (steps cycles : Nat) : Prop :=
  ∀ (s : MachineState) (sk : SecretKey) (f : Forest.Signed),
    s.pc=0x18d4 → s.getReg .x1=0x1018 → s.getReg .x2=0xe00000 →
    readBuffer s 0 32 = sk → rodata s → ForestMaterial s f → ForestLegal f →
    SimRun signImage s (afterForest sk (some f)) steps
      (fun t o c => t.pc=0x1018 ∧ represents t o ∧ c.cycles≤cycles)

theorem callerAfter (sk : SecretKey) (base t : MachineState) (out : Option Forest.Signed)
    (fc : ExecCost) (foreCycles hs hc : Nat) (ht : HtCall hs hc)
    (keepSk : readBuffer base 0 32=sk) (ro : rodata base) (post : forestPost base foreCycles t out fc ∧ legal out) :
    SimRun signImage t (afterForest sk out) (3+hs) (beforeHalt (3+hc)) := by
  obtain ⟨pc,sp,keep,_,_,_,outc⟩:=post.1
  have branch:=Entry.forestBranch t pc
  cases out with
  | none =>
    rcases outc with ⟨ne,_⟩
    rw [if_neg ne] at branch
    apply (SimRun.of_steps_val (none : Option (Bytes 2833)) branch).conseq (by omega)
    rintro u a c ⟨rfl,rfl,rfl⟩ _
    exact ⟨rfl,ne,by dsimp;omega⟩
  | some f =>
    rcases outc with ⟨zero,material,_⟩
    rw [if_pos zero] at branch
    let u:=Entry.htState (t.setPC 0x1010)
    have call:=Entry.callHt (t.setPC 0x1010) rfl
    have m : ForestMaterial u f := ⟨material.position,material.claim,material.salt,material.opened⟩
    have hrun:=ht u sk f rfl rfl sp ((frame_sk base t keep).trans keepSk) (frame_rodata base t ro keep) m post.2
    apply (SimRun.steps_then (branch.trans call) hrun).conseq (by omega)
    rintro v a c ⟨c',⟨pc',result,cb⟩,_,rfl⟩ _
    exact ⟨pc',result,by dsimp [ExecCost.add];omega⟩

theorem body (s : MachineState) (sk : SecretKey) (msg : Message) (fs fc hs hc : Nat)
    (forest : ForestCall fs fc) (ht : HtCall hs hc)
    (pc : s.pc=0x1000) (key : readBuffer s 0 32=sk) (message : readBuffer s 48 32=msg) (ro : rodata s) :
    SimRun signImage s (signProgram sk msg) (3+fs+(3+hs)) (beforeHalt (3+fc+(3+hc))) := by
  let u:=Entry.forestState s
  have fore:=forest u sk msg rfl rfl rfl key message ro
  have hf:=SimRun.bind fore (fun t o c post _ => callerAfter sk u t o c fc hs hc ht key ro post)
  apply (SimRun.steps_then (Entry.callForest s pc) hf).conseq (by omega)
  rintro v o c ⟨c',⟨t,a,cA,cB,post,_,⟨vpc,out,lastB⟩,_,rfl⟩,_,rfl⟩ _
  have bound:=post.1.2.2.2.2.1
  exact ⟨vpc,out,by dsimp [ExecCost.add];omega⟩

theorem run (s : MachineState) (sk : SecretKey) (msg : Message) (fs fc hs hc fuel : Nat)
    (forest : ForestCall fs fc) (ht : HtCall hs hc)
    (pc : s.pc=0x1000) (key : readBuffer s 0 32=sk) (message : readBuffer s 48 32=msg) (ro : rodata s)
    (budget : 8+fs+hs≤fuel) :
    ExecSim (fun e o blocks _ => outcome e o ∧ e.cycles≤8+fc+hc ∧ e.compressions=blocks)
      (Riscv.execute signImage fuel s) (signProgram sk msg) := by
  have full:=body s sk msg fs fc hs hc forest ht pc key message ro
  have term:=full.then_steps (f:=Entry.exitState) (fun u _ _ post _=>Entry.setExit u post.1)
  apply term.halt (by omega)
  rintro t o c ⟨u,c',⟨pc',out,cb⟩,_,rfl,rfl⟩ _
  refine ⟨Entry.exitFetch _ rfl,rfl,?_,by dsimp [ExecCost.add];omega,rfl⟩
  cases o with
  | none => exact if_neg out
  | some b => exact ⟨if_pos out.1,out.2⟩

theorem sign_run (sk : SecretKey) (msg : Message) (fs fc hs hc : Nat)
    (forest : ForestCall fs fc) (ht : HtCall hs hc) (budget : 8+fs+hs≤CYCLE_LIMIT) :
    ExecSim (fun e o blocks _ => outcome e o ∧ e.cycles≤8+fc+hc ∧ e.compressions=blocks)
      (Riscv.execute signImage CYCLE_LIMIT (start sk msg)) (signProgram sk msg) :=
  let ⟨pc,key,message,ro⟩:=inputs sk msg
  run _ sk msg fs fc hs hc CYCLE_LIMIT forest ht pc key message ro budget

#print axioms sign_run
end ShrincsGolfCandidate.Caps2833.Signer.Reachable
end
end

section
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.Reachable.Results
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Spec
set_option autoImplicit false
set_option maxHeartbeats 1300000

structure Routines : Prop where
  known : ∃ fs fc hs hc, ForestCall fs fc ∧ HtCall hs hc ∧ 8+fs+hs≤CYCLE_LIMIT ∧ 8+fc+hc<CYCLE_LIMIT

abbrev physical (sk : SecretKey) (msg : Message) := Riscv.execute signImage CYCLE_LIMIT (Signer.start sk msg)

theorem sign_calls (m : Routines) (h : Hash) (sk : SecretKey) (msg : Message) :
    hashCalls h (submission.run .sign (sk,msg))=hashCalls h (signProgram sk msg) := by
  obtain ⟨fs,fc,hs,hc,forest,ht,budget,_⟩:=m.known
  unfold Submission.run;rw [c33trim_execute_sign,hashCalls_bind];simp only [hashCalls_pure,Nat.add_zero]
  exact (sign_run sk msg fs fc hs hc forest ht budget).hashCalls_eq h

theorem sign_bounded (m : Routines) (sk : SecretKey) (msg : Message) : AllQueriesBounded (submission.run .sign (sk,msg)) := by
  obtain ⟨fs,fc,hs,hc,forest,ht,budget,_⟩:=m.known
  unfold Submission.run
  rw [c33trim_execute_sign]
  exact allQueriesBounded_bind ((sign_run sk msg fs fc hs hc forest ht budget).allQueriesBounded (Bounds.sign sk msg)) (fun _=>trivial)

theorem sign_result (m : Routines) (h : Hash) (sk : SecretKey) (msg : Message) :
    let profile:=evalWithAnswerFn h (submission.run .sign (sk,msg))
    profile.output=Logical.sign h sk msg ∧ profile.compressions=blocks h (signProgram sk msg) ∧ profile.cycles<CYCLE_LIMIT := by
  obtain ⟨fs,fc,hs,hc,forest,ht,budget,cycles⟩:=m.known
  obtain ⟨result,cost,bill⟩:=(sign_run sk msg fs fc hs hc forest ht budget).eval h
  rw [sign_eval] at result
  dsimp only
  unfold Submission.run;rw [c33trim_execute_sign];simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  have cutoff:=Nat.lt_of_le_of_lt cost cycles
  refine ⟨?_,bill,cutoff⟩
  let e:=evalWithAnswerFn h (physical sk msg)
  change (if e.exit=.success then some (readBuffer e.state 80 2833) else none)=_
  cases eq:Logical.sign h sk msg with
  | none =>
    rw [eq] at result
    change e.exit=.failure at result
    simp [result]
  | some raw=>
    rw [eq] at result
    change e.exit=.success ∧ readBuffer e.state 80 2833=raw at result
    simp [result.1,result.2]

#print axioms sign_calls
#print axioms sign_bounded
#print axioms sign_result
end ShrincsGolfCandidate.Caps2833.Signer.Reachable.Results
end
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.HtRoute
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def radix (p:Logical.Position) (l:Fin 4) := 2^(params (route p) l.val).height
def consumed (l:Fin 4) := match l.val with | 0=>0 | 1=>10 | 2=>20 | _=>29
def remaining (p:Logical.Position) (l:Fin 4) := (if route p then 37 else 38)-
  (consumed l+(params (route p) l.val).height)
def parent (p:Logical.Position) (l:Fin 4) := Address.loc p / Address.stride l / radix p l
def index (p:Logical.Position) (l:Fin 4) := (Address.loc p / Address.stride l) % radix p l

theorem leaf_number (p:Logical.Position) (l:Fin 4) :
    index p l+(if l.val=3 ∧ route p=true then 62 else 0)=(Address.physical p l).2 :=by
  by_cases deep:Address.deep p
  · have a:route p=false:=by exact decide_eq_false (Nat.not_le.mpr deep)
    have h:=p.2.isLt;have hl:=p.1.isLt
    fin_cases l <;>simp [index,radix,Address.physical,Address.stride,Address.heightSize,a,params,Address.loc,deep]
    all_goals unfold Address.deep at deep;omega
  · have a:route p=true:=by exact decide_eq_true (Nat.le_of_not_gt deep)
    have h:=p.2.isLt;have hl:=p.1.isLt
    fin_cases l <;>simp [index,radix,Address.physical,Address.stride,Address.heightSize,a,params,Address.loc,deep]
    all_goals unfold Address.deep at deep;omega

theorem tree_number (p:Logical.Position) (l:Fin 4) :
    (if remaining p l=0 then 0 else 2^(remaining p l)+parent p l)=(Address.physical p l).1 :=by
  by_cases deep:Address.deep p
  · have a:route p=false:=by exact decide_eq_false (Nat.not_le.mpr deep)
    fin_cases l <;>simp [remaining,consumed,parent,radix,Address.physical,Address.afterSize,Address.stride,Address.heightSize,
      Address.flag,a,params,deep,Nat.div_div_eq_div_mul]
  · have a:route p=true:=by exact decide_eq_true (Nat.le_of_not_gt deep)
    fin_cases l <;>simp [remaining,consumed,parent,radix,Address.physical,Address.afterSize,Address.stride,Address.heightSize,
      Address.flag,a,params,deep,Nat.div_div_eq_div_mul]

theorem next_stage (p:Logical.Position) (k:Fin 3) :
    parent p ⟨k.val,by omega⟩=Address.loc p/Address.stride ⟨k.val+1,by omega⟩ :=by
  cases a:route p <;>fin_cases k <;>simp [parent,radix,Address.stride,params,a,Nat.div_div_eq_div_mul]

#check leaf_number
#check tree_number
end ShrincsGolfCandidate.Caps2833.Signer.HtRoute
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafBegin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
abbrev sp:Word:=0xdffb30#64
abbrev fork (s:MachineState):=b2334 (b2320 s)
abbrev branch (r:Bool) (l:Fin 4) := r && decide (l.val=3)
def picked (s:MachineState) (r:Bool) (l:Fin 4) :=
  if branch r l then b2350 (fork s) else b2348 (fork s)
abbrev ready (s:MachineState) (r:Bool) (l:Fin 4) := b238c (b235c (picked s r l))
structure Inputs (s:MachineState) (r:Bool) (l:Fin 4) : Prop where
 stack : s.getReg .x2=sp
 route : s.getReg .x11=if r then 1#64 else 0#64
 layerId : s.getReg .x12=.ofNat 64 l.val
 length : s.getReg .x28=.ofNat 64 (params r l.val).len

private theorem shape:∀(r:Bool) (l:Fin 4), BitVec.ofNat 64 (params r l.val).len≠0#64 :=by
 intro r (l:Fin 4);cases r <;>fin_cases l <;>decide +kernel

theorem steps (s:MachineState) (pc:s.pc=0x2320#64) (r:Bool) (l:Fin 4) (a:Inputs s r l) :
  let n:=if branch r l then 38 else 37
  let c:=if branch r l then 47 else 46
  Steps signImage s n c (ready s r l) ∧ (ready s r l).pc=0x2410#64 :=by
  let t:=b2320 s
  have p1:=b2320_steps s pc (by simp [Result.obligs,b2320Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a.stack,sp] <;> decide)
  have tpc:t.pc=0x2334#64:=by
    change (if s.getReg .x28==0#64 then _ else _)=_
    simp [a.length,shape r l,E.eval]
  have p2:=b2334_steps t tpc (by trivial)
  have branches:(fork s).pc=(if branch r l then 0x2350#64 else 0x2348#64):=by
    have rt:t.getReg .x11=if r then 1#64 else 0#64:=a.route
    have lt:t.getReg .x12=.ofNat 64 l.val:=a.layerId
    change (b2334 t).pc=_
    simp only [b2334,b2334Sym.res,Result.toState_pc,E.eval,BinOp.eval,CmpOp.eval,rt,lt]
    cases r <;>fin_cases l <;>rfl
  have tail (u:MachineState) (here:u.pc=0x235c#64):
    Steps signImage u 25 31 (b238c (b235c u)):=
    (b235c_steps u here (by trivial)).trans (b238c_steps _ rfl (by trivial))
  by_cases z:branch r l=true
  · rw [if_pos z] at branches
    have p3:=b2350_steps (fork s) branches (by trivial)
    have allSteps:=((p1.trans p2).trans p3).trans (tail (b2350 (fork s)) rfl)
    simpa only [picked,ready,z,if_true] using And.intro allSteps (show (b238c (b235c (b2350 (fork s)))).pc=0x2410#64 from rfl)
  · rw [if_neg z] at branches
    have p3:=b2348_steps (fork s) branches (by trivial)
    have allSteps:=((p1.trans p2).trans p3).trans (tail (b2348 (fork s)) rfl)
    simpa only [picked,ready,if_neg z] using And.intro allSteps (show (b238c (b235c (b2348 (fork s)))).pc=0x2410#64 from rfl)

#print axioms steps
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafBegin
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev sp : Word := 0xdffb30#64
abbrev caller : Word := 0xdffd90#64
abbrev head (s : MachineState) := b22f8 (b22c8 (b2298 s))
abbrev lengthState (s : MachineState) := b231c (head s)
def lenSlot (r : Bool) (l : Fin 4) : Word := .ofNat 64 (16762164+4*((if r then 4 else 0)+l.val))
set_option linter.unusedSimpArgs false

theorem first_frame (s : MachineState) (p:s.pc=0x2298#64) (ss:s.getReg .x2=caller) :
    Steps signImage s 12 12 (b2298 s) ∧ (b2298 s).pc=0x22c8#64 ∧ (b2298 s).getReg .x2=sp := by
  refine ⟨b2298_steps s p ?_,rfl,?_⟩
  · simp only [Result.obligs,b2298Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,ss]
    decide +kernel
  · change s.getReg .x2+0xfffffffffffffda0#64=sp
    rw [ss];rfl

theorem second_frame (s : MachineState) (p:s.pc=0x22c8#64) (ss:s.getReg .x2=sp) :
    Steps signImage s 12 12 (b22c8 s) ∧ (b22c8 s).pc=0x22f8#64 ∧ (b22c8 s).getReg .x2=sp := by
  refine ⟨b22c8_steps s p ?_,rfl,ss⟩
  simp only [Result.obligs,b22c8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,ss]
  decide +kernel

theorem table_pointer (s : MachineState) (r : Bool) (l : Fin 4)
    (rr:s.getReg .x11=if r then 1#64 else 0#64) (ll:s.getReg .x12=.ofNat 64 l.val) :
    (b22f8 s).getReg .x10=lenSlot r l :=by
  simp only [b22f8,Result.toState_getReg,b22f8Sym.res,RegFile.get,E.eval,BinOp.eval,rr,ll]
  cases r <;>fin_cases l <;>decide +kernel

#check first_frame
#check second_frame
#check table_pointer
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafPrologue
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem first_regs (s:MachineState) :
    (b2298 s).getReg .x11=s.getReg .x11 ∧ (b2298 s).getReg .x12=s.getReg .x12 := ⟨rfl,rfl⟩
theorem second_regs (s:MachineState) :
    (b22c8 s).getReg .x11=s.getReg .x11 ∧ (b22c8 s).getReg .x12=s.getReg .x12 := ⟨rfl,rfl⟩
theorem pointer_frame (s:MachineState) (p:s.pc=0x22f8#64) :
    Steps signImage s 9 9 (b22f8 s) ∧ (b22f8 s).pc=0x231c#64 ∧
    (b22f8 s).getReg .x2=s.getReg .x2 := ⟨b22f8_steps s p (by trivial),rfl,rfl⟩
theorem length_frame (s:MachineState) (p:s.pc=0x231c#64)
    (va:accessValid (s.getReg .x10) 4=true) :
    Steps signImage s 1 1 (b231c s) ∧ (b231c s).pc=0x2320#64 ∧
    (b231c s).getReg .x2=s.getReg .x2 :=by
  have add_zero (x:Word) : x+signExtend12 0#12=x :=by
    change x+(0:Word)=x; exact BitVec.add_zero x
  refine ⟨b231c_steps s p (by rw [add_zero];exact va),?_,rfl⟩
  change s.pc+4=0x2320#64;rw [p];rfl
#check length_frame
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafPrologue
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafBegin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def capSrc (r:Bool) (l:Fin 4) : Word := .ofNat 64 (16765832+92*((if r then 4 else 0)+l.val))

theorem src (s:MachineState) (r:Bool) (l:Fin 4) (route:s.getReg .x11=if r then 1#64 else 0#64)
    (layer:s.getReg .x12=.ofNat 64 l.val) :
    (b238c (b235c s)).getReg .x13=capSrc r l := by
  simp only [b238c,b235c,b238cSym.res,b235cSym.res,Result.toState_getReg,RegFile.get,E.eval,BinOp.eval,route,layer]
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
    (b238c (b235c s)).getReg .x19=if sel=lf then 0xffffffffffffffff#64 else 0#64 := by
  simp only [b238c,b235c,b238cSym.res,b235cSym.res,Result.toState_getReg,RegFile.get,E.eval,BinOp.eval,ls,ss]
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
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafBegin
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem inData : ∀r l, accessValid (lenSlot r l) 4=true ∧ caller.toNat≤(lenSlot r l).toNat ∧
  caller.toNat≤(alignToDword (lenSlot r l)).toNat := by intro r l;cases r <;>fin_cases l <;>decide +kernel

#check inData
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafPrologue
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem call (s : MachineState) (p:s.pc=0x2298#64) (ss:s.getReg .x2=caller) (r : Bool) (l : Fin 4)
    (rr:s.getReg .x11=if r then 1#64 else 0#64) (ll:s.getReg .x12=.ofNat 64 l.val) :
    Steps signImage s 34 34 (lengthState s) ∧ (lengthState s).pc=0x2320#64 ∧
    (lengthState s).getReg .x2=sp ∧ (head s).getReg .x10=lenSlot r l := by

  let a:=b2298 s
  let b:=b22c8 a
  let c:=b22f8 b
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
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafPrologue
end
