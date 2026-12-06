import ShrincsGolfCandidate.Caps2833.Forest.CdfProbe
import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.Caps2833.Forest.PairRequest
import ShrincsGolfCandidate.Caps2833.Forest.RomParams

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

theorem mask (sg:Bool) (j:Fin 12) (s:MachineState) (pc:s.pc=atPC sg 0x32d8) (row:s.getReg .x12=.ofNat 64 j.val) :
    ∃ (t:MachineState) (n:Nat),Steps (image sg) s n n t ∧ n≤4 ∧ t.pc=atPC sg 0x32e8 ∧
      t.getReg .x16=.ofNat 64 (2^(rowDepth j)-1) ∧ RegsPreserved [.x7,.x16] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  let u:=leafMaskState sg s
  have work:=leafMask_run sg s pc
  have next:u.pc=(if s.getReg .x12=11#64 then atPC sg 0x32e8 else atPC sg 0x32e4):=by
    cases sg <;>simp [u,leafMaskState,leafMaskResult,Result.toState_pc,leafMaskVerifySym.res,leafMaskSignSym.res,E.eval,CmpOp.eval,atPC]
  have regs:RegsPreserved [.x7,.x16] s u:=by
    cases sg
    · exact SymState.regsPreserved (st:=leafMaskVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=leafMaskSignSym.res.st) (by decide) s _
  have mem:∀a,u.getMem a=s.getMem a:=by cases sg <;>exact fun _=>rfl
  have eq:∀i:Fin 12,(BitVec.ofNat 64 i.val=11#64)↔i.val=11:=by decide +kernel
  rw [row] at next
  by_cases narrow:j.val=11
  · rw [if_pos ((eq j).mpr narrow)] at next
    exact ⟨u,3,work,by decide,next,by cases sg <;>change 7#64=_ <;>rw[rowDepth,if_pos narrow] <;>decide,regs,mem⟩
  · rw [if_neg (fun e=>narrow ((eq j).mp e))] at next
    let t:=wideMaskState sg u
    have rr:RegsPreserved [.x16] u t:=by
      cases sg
      · exact SymState.regsPreserved (st:=wideMaskVerifySym.res.st) (by decide) u _
      · exact SymState.regsPreserved (st:=wideMaskSignSym.res.st) (by decide) u _
    exact ⟨t,4,work.trans (wideMask_run sg u next),by decide,by cases sg <;>rfl,
      by cases sg <;>change 15#64=_ <;>rw[rowDepth,if_neg narrow] <;>decide,regs.trans rr (by decide) (by decide),
      by cases sg <;>exact mem⟩

theorem leaf_number (j:Fin 12) (v:Word) (raw:BitVec 256) (d:Decoded) (hit:decode raw=some d)
    (limb:v.toNat=word64 raw 1) :
    ((v >>> (((BitVec.ofNat 64 j.val) <<< 2).toNat%64)) &&& .ofNat 64 (2^(rowDepth j)-1)).toNat=d.leaves j :=by
  have off:∀i:Fin 12,((BitVec.ofNat 64 i.val <<< 2).toNat%64)=4*i.val:=by decide +kernel
  have mm:∀i:Fin 12,(BitVec.ofNat 64 (2^(rowDepth i)-1)).toNat=2^(rowDepth i)-1:=by decide +kernel
  rw [off,BitVec.toNat_and,BitVec.toNat_ushiftRight,mm,Nat.and_two_pow_sub_one_eq_mod,limb,(decoded_fields raw d hit j).1]
  rfl
#print axioms mask
#print axioms leaf_number
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests
open WotsRank.Machine RomParams
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def signAddr (r : Bool) : Word := if r then 0xffd6a0#64 else 0xffd69e#64

theorem address_run (s : MachineState) (pc : s.pc=0x3288#64) (sp : s.getReg .x2=0xdffea0#64)
    (ptr : s.getReg .x15=0xdffec8#64) (base : s.getReg .x16=0xffd69e#64) (w : Word)
    (low : s.getMem 0xdffec0#64=w) :
    let t:=addressState s
    Steps signImage s 10 10 t ∧ t.pc=0x32b0#64 ∧ t.getReg .x10=w ∧
    t.getReg .x6=signAddr (routeOf w) ∧ t.getReg .x11=s.getMem 0xdffec8#64 ∧
    t.getReg .x12=s.getMem 0xdffed0#64 ∧ t.getReg .x5=s.getMem 0xdffed8#64 ∧
    RegsPreserved [.x5,.x6,.x10,.x11,.x12] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  refine ⟨?_,rfl,?_,?_,?_,?_,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · apply symRun_sound addressSym addressCode s pc
    simp [Result.obligs,addressSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,ptr] <;> decide
  all_goals simp [addressState,Result.toState,SymState.toState_getReg,addressSym.res,RegFile.get,E.eval,BinOp.eval,sp,ptr,base,low]
  rw [gate_bits]
  cases routeOf w <;> decide

abbrev loadedState (s : MachineState) := (s.setReg .x6 ((s.getHalfword (s.getReg .x6)).zeroExtend 64)).setPC 0x32b4#64

theorem load_run (s : MachineState) (pc : s.pc=0x32b0#64) (r : Bool) (addr : s.getReg .x6=signAddr r)
    (rom : Loaded true s) :
    Steps signImage s 1 1 (loadedState s) ∧ (loadedState s).getReg .x6=BitVec.ofNat 64 (gateSize r) ∧
    RegsPreserved [.x6] s (loadedState s) := by
  have ok : accessValid (s.getReg .x6) 2=true := by rw [addr];cases r <;> decide
  have f : fetch signImage s=some (.base (.LHU .x6 .x6 0)) := CodeAt.fetch_at readCode 0 0x00035303#32 rfl s pc
  refine ⟨Steps.step f ?_ (Steps.refl _),?_,?_⟩
  · simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,pc,ok,loadedState]
  · change ((s.getHalfword (s.getReg .x6)).zeroExtend 64)=_
    rw [addr]
    have lit:=gate_loaded rom r
    have eq : signAddr r=locationAt true (gateOff true r) := by cases r <;> decide
    rw [←eq] at lit
    apply BitVec.eq_of_toNat_eq
    simpa [BitVec.zeroExtend,BitVec.toNat_ofNat,lit] using congrArg (·%2^64) lit
  · intro q nq
    have ne : q≠.x6 := by simpa using nq
    simp only [loadedState,MachineState.getReg_setPC]
    apply MachineState.getReg_setReg_ne <;> first | exact ne | exact Ne.symm ne

def dest (w : Word) : Word := if w.toNat/137438953472 ≥ gateSize (routeOf w) then 0x32c8#64 else 0x32d8#64

theorem branch_run (s : MachineState) (pc : s.pc=0x32b4#64) (sp : s.getReg .x2=0xdffea0#64)
    (w : Word) (low : s.getReg .x10=w) (lim : s.getReg .x6=BitVec.ofNat 64 (gateSize (routeOf w))) :
    let t:=branchState s
    Steps signImage s 5 5 t ∧ t.pc=dest w ∧ t.getMem 0xdffee0#64=s.getReg .x11 ∧
    t.getMem 0xdffee8#64=s.getReg .x12 ∧ t.getMem 0xdffef0#64=s.getReg .x5 ∧ RegsPreserved [.x11] s t := by
  refine ⟨?_,?_,?_,?_,?_,SymState.regsPreserved (by decide) s _⟩
  · apply symRun_sound branchSym branchCode s pc
    simp [Result.obligs,branchSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp] <;> decide
  · change (if (s.getReg .x10 >>> 37).ult (s.getReg .x6) then 0x32d8#64 else 0x32c8#64)=_
    rw [low,lim]
    have test : (w >>> 37).ult (BitVec.ofNat 64 (gateSize (routeOf w))) =
        decide (w.toNat/137438953472<gateSize (routeOf w)) := by
      simp only [BitVec.ult,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
      have h : gateSize (routeOf w)<2^64 := by cases routeOf w <;> decide
      rw [Nat.mod_eq_of_lt h]
    rw [test]
    unfold dest
    by_cases ok : w.toNat/137438953472<gateSize (routeOf w)
    · simp [ok,Nat.not_le_of_lt ok]
    · simp [ok,Nat.le_of_not_gt ok]
  all_goals simp [branchState,Result.toState,SymState.toState_getMem,branchSym.res,memEval,Addr.eval,E.eval,BinOp.eval,sp]
#print axioms address_run
#print axioms load_run
#print axioms branch_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests WotsRank.Machine
open OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem gate_run (s : MachineState) (pc : s.pc=0x3288#64) (sp : s.getReg .x2=0xdffea0#64)
    (ptr : s.getReg .x15=0xdffec8#64) (base : s.getReg .x16=0xffd69e#64) (w : Word)
    (low : s.getMem 0xdffec0#64=w) (rom : Loaded true s) :
    ∃ t,Steps signImage s 16 16 t ∧ t.pc=dest w ∧ t.getReg .x10=w ∧
      t.getMem 0xdffee0#64=s.getMem 0xdffec8#64 ∧ t.getMem 0xdffee8#64=s.getMem 0xdffed0#64 ∧
      t.getMem 0xdffef0#64=s.getMem 0xdffed8#64 := by
  let t:=addressState s
  obtain ⟨stepA,pcA,aw,whereA,h1,h2,h3,regs,mem⟩:=address_run s pc sp ptr base w low
  have ro : Loaded true t := by
    intro i hi
    have read:=rom i hi
    unfold MachineState.getByte at read ⊢
    rw [mem];exact read
  obtain ⟨stepL,lim,regsL⟩:=load_run t pcA _ whereA ro
  let v:=loadedState t
  have g10 : v.getReg .x10=w := (regsL _ (by decide)).trans aw
  have vsp : v.getReg .x2=0xdffea0#64 := (regsL _ (by decide)).trans ((regs _ (by decide)).trans sp)
  obtain ⟨stepB,done,m1,m2,m3,regsB⟩:=branch_run v rfl vsp w g10 lim
  exact ⟨branchState v,(stepA.trans stepL).trans stepB,done,(regsB _ (by decide)).trans g10,
    m1.trans ((regsL _ (by decide)).trans h1),m2.trans ((regsL _ (by decide)).trans h2),
    m3.trans ((regsL _ (by decide)).trans h3)⟩

theorem preserve_rom {s t : MachineState} (rom : Loaded true s)
    (same : ∀ a : Word,16337280≤a.toNat → t.getMem a=s.getMem a) : Loaded true t := by
  intro i hi
  rw [←rom i hi]
  unfold MachineState.getByte
  rw [same]
  rw [alignToDword_toNat,addrValue true i (Nat.le_of_lt hi)]
  change 16337280 ≤ (16337280+i)-(16337280+i)%8
  omega

theorem trial_rom (s : MachineState) (sp : s.getReg .x2=0xdffea0#64)
    (ptr : s.getReg .x19=0x10a0#64) (a : BitVec 256) (rom : Loaded true s) :
    Loaded true (writeHash (trialReady s) a) := by
  apply preserve_rom rom
  intro addr above
  have notAddr (n : Word) (below : n.toNat<16337280) : addr≠n := by intro e;rw [e] at above;omega
  have dst:=(trial_regs s sp).2.2.2.2
  rw [writeHash_getMem_ne _ _ _ (by rw [dst];apply notAddr;decide) (by rw [dst];apply notAddr;decide)
    (by rw [dst];apply notAddr;decide) (by rw [dst];apply notAddr;decide)]
  simp (disch:=decide) [trialReady,Result.toState,SymState.toState_getMem,trialSym.res,memEval,Addr.eval,E.eval,
    BinOp.eval,sp,ptr,notAddr]

theorem decoded_dest (ans : BitVec 256) : dest (ans.extractLsb' 0 64)=
    (if (decode ans).isNone then 0x32c8#64 else 0x32d8#64) := by
  let w:=ans.extractLsb' 0 64
  have g:=decoded_gate_pc ans
  change gatePC w=_ at g
  unfold gatePC at g
  unfold dest
  change (if w.toNat/137438953472 ≥ gateSize (routeOf w) then _ else _)=_
  split at g <;> split at g <;> simp_all

theorem trial_dispatch (s : MachineState) (pc : s.pc=0x3228#64) (sp : s.getReg .x2=0xdffea0#64)
    (salt : Nat) (msg : Message) (ptr : s.getReg .x19=0x10a0#64)
    (low : s.getReg .x13 ^^^ s.getReg .x14=BitVec.ofNat 64 salt)
    (mid : s.getMem 0x10a8#64=BitVec.ofNat 64 (salt/2^64))
    (top : s.getMem 0x10b0#64=BitVec.ofNat 64 (salt/2^128)) (hm : MsgAt s msg)
    (dptr : s.getReg .x15=0xdffec8#64) (base : s.getReg .x16=0xffd69e#64) (rom : Loaded true s) :
    SimRun signImage s (qQuery (hmsgQuery salt msg)) 40 (fun t ans c=>
      t.pc=(if (decode ans).isNone then 0x32c8#64 else 0x32d8#64) ∧ t.getReg .x10=ans.extractLsb' 0 64 ∧
      t.getMem 0xdffee0#64=ans.extractLsb' 64 64 ∧ t.getMem 0xdffee8#64=ans.extractLsb' 128 64 ∧
      t.getMem 0xdffef0#64=ans.extractLsb' 192 64 ∧ c=⟨40,39+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  apply (trial_query s pc sp salt msg ptr low mid top hm).then_steps_var (M:=16)
  rintro t ans c ⟨rfl,rfl⟩ _
  let t:=writeHash (trialReady s) ans
  have here : t.pc=0x3288#64 := by rw [show t.pc=(trialReady s).pc+4#64 from writeHash_pc _ _,(trial_regs s sp).1];rfl
  have ur (r : Reg) : t.getReg r=(trialReady s).getReg r := writeHash_getReg _ _ _
  have words:=writeHash_getMem_words (trialReady s) ans
  rw [(trial_regs s sp).2.2.2.2] at words
  obtain ⟨a,b,c,e⟩:=words
  have q:=gate_run t here ((ur .x2).trans sp) ((ur .x15).trans dptr) ((ur .x16).trans base)
    _ a (trial_rom s sp ptr ans rom)
  obtain ⟨u,steps,done,w,x,y,z⟩:=q
  exact ⟨16,16,u,le_rfl,steps,done.trans (decoded_dest ans),w,x.trans b,y.trans c,z.trans e,rfl⟩
#print axioms trial_dispatch
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.Block WotsRank.Machine
open F5_2871.Machine.Base F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

def Far (g:Nat) (a:Word) : Prop := PacketContract.away a 0x160000 0x2040 ∧
  PacketContract.away a (0x610000+12288*g) 12288 ∧ PacketContract.away a 0xdff980 (0xdffe48-0xdff980)
def Frame (g:Nat) (s t:MachineState) := ∀a:Word,Far g a→t.getMem a=s.getMem a

theorem destNat (g:Fin 8):(groupDest g.val).toNat=0x610000+12288*g.val:=by revert g;decide +kernel

theorem header_far (s:MachineState) (g:Nat): Frame g s (headerState s):=by
  intro a ha;apply header_frame s a;intro z mem;rcases List.mem_singleton.mp mem with rfl
  have p:=ha.2.2;unfold PacketContract.away at p;dsimp;omega

theorem hash_far {s t:MachineState} (g:Nat) (h:keep s t 0 258): Frame g s t:=by
  intro a ha;apply h
  · intro eq;have c:=ha.2.2;rw [eq] at c;exact (by unfold PacketContract.away;decide : ¬PacketContract.away src 0xdff980 (0xdffe48-0xdff980)) c
  · intro k eq;have c:=ha.2.2;rw [eq] at c;have bad:∀j:Fin 4,¬PacketContract.away (dst+.ofNat 64 (8*j.val)) 0xdff980 (0xdffe48-0xdff980):=by unfold PacketContract.away;decide
    exact bad k c
  · rintro ⟨i,hi,k,eq⟩;have c:=ha.1;rw [eq] at c
    have bound:∀(i:Fin 258)(k:Fin 4),¬PacketContract.away (location (0+i.val) k) 0x160000 0x2040:=by unfold PacketContract.away;decide +kernel
    exact bound ⟨i,hi⟩ k c

theorem loaded_far {s t:MachineState} (g:Fin 8) (rom:Loaded true s) (h:Frame g.val s t):Loaded true t:=by
  apply SignerGate.preserve_rom rom
  intro a high;apply h;have hi:=g.isLt;unfold Far PacketContract.away; omega

theorem steps_cost {image:Image} {s t:MachineState} {n c:Nat} (h:Steps image s n c t):n≤c:=by
  induction h with
  | refl=>exact le_rfl
  | @step s t u i k c _ _ _ ih=>
    have one : 1 ≤ instructionCycles i := by unfold instructionCycles;split <;>decide
    omega

theorem store_congr (s t:MachineState) (eq:∀a,t.getMem a=s.getMem a) (j:Nat) (xs:List (BitVec 256)) (h:stored s j xs) :stored t j xs:=by
  induction xs generalizing j with
  | nil=>trivial
  | cons a xs ih=>exact ⟨fun k=>(eq _).trans (h.1 k),ih _ h.2⟩

theorem decode_one (s:MachineState) (r:Fin 12) (tree:Nat) (g:Fin 8)
    (pc:s.pc=0x1140#64) (ctl:Control s r tree g.val) (addr:s.getReg .x13=w (512*g.val))
    (xs:List (BitVec 256)) (len:xs.length=258) (raw:stored s 0 xs) (rom:Loaded true s) :
    ∃t n c,Steps signImage s n c t ∧ n≤3500008 ∧ c≤5000011 ∧ n≤c ∧
      t.pc=(if g.val+1=groups r then 0x1160#64 else 0x10b8#64) ∧ Control t r tree (g.val+1) ∧
      t.getReg .x26=s.getReg .x26 ∧ t.getReg .x27=s.getReg .x27 ∧
      PacketContract.NodesAt t (groupDest g.val) 512 (answer xs) ∧ Frame g.val s t :=by
  let u:=b1140 s
  have pre:=b1140_steps s pc trivial
  have out:u.getReg .x12=groupDest g.val:=by
    change s.getReg .x8+(s.getReg .x13*s.getReg .x25)=_
    rw [ctl.out,addr,ctl.width];have cert:∀k:Fin 8,0x610000#64+w (512*k.val)*24#64=groupDest k.val:=by decide +kernel
    exact cert g
  have args:=arguments u g xs len (store_congr s u (fun _=>rfl) 0 xs raw) rfl rfl out ctl.ptr rom
  obtain ⟨n,c,v,inner,nn,cc,ret⟩:=PacketSignCall.physical u 512 _ _ _ (answer xs) rfl args
  have link:u.getReg .x1=0x1158#64:=rfl
  have vp:v.pc=0x1158#64:=by rw [ret.pc,link];rfl
  let t:=b1158 v
  have post:=b1158_steps v vp trivial
  have co:Control v r tree g.val:=control_copy ctl (fun q h=>(ret.regs q (fun mem=>h (List.mem_cons_of_mem _ mem))).trans (by cases q <;>first|rfl|simp [PacketContract.callerSaved] at h))
  have ei:(w g.val+1#64)=w (g.val+1):=by simp [w,BitVec.ofNat_add]
  have jump:∀(i:Fin 8)(l:Fin 12),((if (w (i.val+1)!=w (groups l)) then 0x10b8#64 else 0x1160#64) = (if i.val+1=groups l then 0x1160#64 else 0x10b8#64)):=by decide +kernel
  refine ⟨t,_,_,(pre.trans inner).trans post,by omega,by omega,steps_cost ((pre.trans inner).trans post),?_,?_,
    ret.regs .x26 (by decide),ret.regs .x27 (by decide),ret.nodes,?_⟩
  · simp only [t,b1158,Result.toState_pc,b1158Sym.res,E.eval,CmpOp.eval,BinOp.eval,co.index,co.total,ei]
    exact jump g r
  · obtain ⟨a,b,c,i,e,f,g,h,j,k,l⟩:=co
    refine ⟨a,b,c,?_,e,f,g,h,j,k,l⟩
    change v.getReg .x18+1#64=_;rw [i,ei]
  · intro a ha;apply ret.unchanged
    · rw [destNat];exact ha.2.1
    · have h:=ha.2.2;unfold PacketContract.away at h ⊢;change a.toNat<0xdff980 ∨ 0xdff980+1120≤a.toNat;omega
#print axioms decode_one
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer OracleComp OracleSpec WotsRank.Machine
open F5_2871.Machine.Base F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
structure GroupOutput (r:Fin 12) (tree:Nat) (g:Fin 8) (s t:MachineState) (xs:List (BitVec 256)) (c:ExecCost):Prop where
  control:Control t r tree (g.val+1)
  pc:t.pc=(if g.val+1=groups r then 0x1160#64 else 0x10b8#64)
  x26:t.getReg .x26=s.getReg .x26
  x27:t.getReg .x27=s.getReg .x27
  nodes:PacketContract.NodesAt t (groupDest g.val) 512 (answer xs)
  frame:Frame g.val s t
  blocks:c.blocks=258
  calls:c.calls=258
  limit:c.cycles≤5038000
  order:c.steps≤c.cycles

theorem group_run (s:MachineState) (sk:SecretKey) (r:Fin 12) (tree:Nat) (g:Fin 8)
    (pc:s.pc=0x10b8#64) (ctl:Control s r tree g.val)
    (key:s.getMem 0=sk.extractLsb' 0 64 ∧ s.getMem 8=sk.extractLsb' 64 64) (rom:Loaded true s) :
    SimRun signImage s (batch (fun b=>ask (Logical.privateQuery sk 46 r.val tree b)) 258 (258*g.val))
      3505000 (fun t xs c=>GroupOutput r tree g s t xs c) :=by
  let u:=headerState s
  obtain ⟨p,raw,ix,inp,ctrl,k26,k27⟩:=header_data s sk r tree g ctl key
  have loop:=hash_loop sk r.val tree 258 (258*g.val) 0 u (by decide) p inp raw ctrl.limit ctrl.inc
  let Q:=fun (v:MachineState)(xs:List (BitVec 256)) (_:ExecCost)(t:MachineState)(ys:List (BitVec 256))(c:ExecCost)=>
    ys=xs ∧ t.pc=(if g.val+1=groups r then 0x1160#64 else 0x10b8#64) ∧ Control t r tree (g.val+1) ∧
    t.getReg .x26=v.getReg .x26 ∧ t.getReg .x27=v.getReg .x27 ∧ PacketContract.NodesAt t (groupDest g.val) 512 (answer xs) ∧
    Frame g.val v t ∧ c.calls=0 ∧ c.blocks=0 ∧ c.cycles≤5000011 ∧ c.steps≤c.cycles
  have block:=loop.bind (ideal₂:=fun xs=>pure xs) (m₂:=3500008) (P₂:=Q) (fun v xs c h _=>by
    have vc:=control_copy ctrl (h.regs.mono (by intro q mem; simp [clobbered] at mem;simp [PacketContract.callerSaved]; tauto))
    have vi: v.getReg .x13=w (512*g.val):=(h.regs _ (by decide)).trans ix
    have vr:=loaded_far g (loaded_far g rom (header_far _ _)) (hash_far g.val h.frame)
    obtain ⟨t,n,b,run,lim,fee,order,atPc,endCtl,held26,held27,nodes,fr⟩:=decode_one v r tree g h.pc vc vi xs h.length h.vals vr
    refine (SimRun.of_steps_val xs run).conseq lim ?_
    rintro t' ys c' ⟨rfl,rfl,rfl⟩ _
    exact ⟨rfl,atPc,endCtl,held26,held27,nodes,fr,rfl,rfl,fee,order⟩)
  rw [bind_pure] at block
  apply (SimRun.steps_then (header_run s pc ctl.ptr) block).conseq (by decide)
  rintro t ys c ⟨z,⟨v,xs,c1,c2,h,_,q,_,rfl⟩,_,rfl⟩ _
  obtain ⟨rfl,atPc,endCtl,held26,held27,nodes,fr,calls,blocks,fee,order⟩:=q
  refine ⟨endCtl,atPc,held26.trans ((h.regs _ (by decide)).trans k26),held27.trans ((h.regs _ (by decide)).trans k27),nodes,
    fun a ha=>(fr a ha).trans (((hash_far g.val h.frame) a ha).trans ((header_far _ _ a ha))),?_,?_,?_,?_⟩ <;>
    rw [h.cost] <;>simp only [ExecCost.add,blocks,calls,ORACLE_QUERY_RISCV_CYCLES] <;> change _ ≤ _ <;>omega
#print axioms group_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
end
