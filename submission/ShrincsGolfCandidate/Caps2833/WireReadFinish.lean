import ShrincsGolfCandidate.Caps2833.WireRouteRow10
import ShrincsGolfCandidate.Caps2833.WireDecodeFrame
import ShrincsGolfCandidate.Caps2833.WirePackSimplexSegments
import ShrincsGolfCandidate.Caps2833.WireRecoverNode

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireSaltEnd
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000

abbrev bodyClobbers : List Reg := [.x2,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30,.x31]
def BodySpec := ∀ (s : MachineState) (raw : Raw),s.pc=0x1d8c#64 → stackOK s → constantsAt verifyImage s → wireAt s raw →
  ∃ (t : MachineState) (k c : Nat), Steps verifyImage s k c t ∧ k≤c ∧ c≤1007 ∧ t.pc=0x1ec8#64 ∧
  t.getReg .x10=0xb60 ∧ (t.getReg .x11).toNat=saltCarry raw ∧ wireAt t raw ∧
  t.getReg .x2=s.getReg .x2-80 ∧ RegsPreserved bodyClobbers s t ∧
  MemEqOutside [((s.getReg .x2).toNat-80,(s.getReg .x2).toNat)] s t

theorem even_ret (a : Word) (h : a.toNat%2=0) : a &&& 0xfffffffffffffffe#64=a := by
  have low : (a &&& 1#64)=0#64 := by
    apply BitVec.eq_of_toNat_eq
    change (a.toNat &&& 1)=0
    rwa [Nat.and_one_is_mod]
  have split : (a &&& 0xfffffffffffffffe#64) ||| (a &&& 1#64)=a := by
    rw [←BitVec.and_or_distrib_left]
    exact BitVec.and_allOnes
  rw [low] at split
  exact BitVec.or_zero.symm.trans split

theorem read_salt_of_body (h : BodySpec) : ReadSaltSpec := by
  intro s raw pc stack ro wire
  obtain ⟨u,n,c,pre,nc,bc,up,base,carry,wraw,usp,regs,fr⟩:=h s raw pc stack ro wire
  obtain ⟨t,k,run,lim,rpc,sp,ret,salt,frame,kr⟩:=exit_salt up base wraw carry
  have ra := regs .x1 (by decide)
  have align := stack.2.2.2
  refine ⟨t,n+k,c+k,pre.trans run,by omega,by omega,⟨by rw [rpc,ra,even_ret _ align],?_⟩,ret,salt,?_⟩
  · intro r hr
    by_cases q : r=.x2
    · subst r;rw [sp,usp];bv_omega
    · exact (kr r (by cases r <;> first | decide | exact (hr (by decide)).elim | exact (q rfl).elim)).trans
        (regs r (by cases r <;> first | decide | exact (hr (by decide)).elim | exact (q rfl).elim))
  · intro a ha
    rw [frame a (fun q hq=>ha q (List.mem_cons_of_mem _ hq))]
    exact fr a (fun q hq=>ha q (by rcases List.mem_singleton.mp hq with rfl;exact List.mem_cons_self))
#print axioms read_salt_of_body
end ShrincsGolfCandidate.Caps2833.WireSaltEnd
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def intact (s u : MachineState) := 
    u.getReg .x2=s.getReg .x2-256 ∧ u.getReg .x3=s.getReg .x3 ∧ u.getReg .x4=s.getReg .x4 ∧
    ∀ i : Fin 13,u.getMem (u.getReg .x2+BitVec.ofNat 64 (248-8*i.val))=s.getReg (savedReg i.val)

theorem saved (s : MachineState) : intact s (saveState s) := by
  refine ⟨?_,rfl,rfl,?_⟩
  · change s.getReg .x2+0xffffffffffffff00#64=s.getReg .x2-256;bv_omega
  · intro i
    have H:=save_slot s i
    have p : (saveState s).getReg .x2=s.getReg .x2+0xffffffffffffff00#64 := rfl
    rw [p]
    convert H using 2
    have h:=i.isLt
    bv_omega

theorem return_intact {s u : MachineState} (ok : stackOK s) (h : intact s u) : returned s (restoreState u) := by
  obtain ⟨sp,gp,tp,bank⟩:=h
  have loads (i : Fin 13) : (restoreState u).getReg (savedReg i.val)=s.getReg (savedReg i.val) :=
    (restore_slot u i).trans (bank i)
  have ⟨_,rsp,ret,_⟩:=restored u
  have ra : u.getMem (u.getReg .x2+248)=s.getReg .x1 := bank 0
  have esp : (restoreState u).getReg .x2=s.getReg .x2 := by rw [rsp,sp];bv_omega
  obtain ⟨_,_,_,even⟩:=ok
  constructor
  · rw [ret,ra,WireSaltEnd.even_ret _ even]
  · intro r hr
    cases r
    · rfl
    · exact loads 0
    · exact esp
    · exact gp
    · exact tp
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact loads 1
    · exact loads 2
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact loads 3
    · exact loads 4
    · exact loads 5
    · exact loads 6
    · exact loads 7
    · exact loads 8
    · exact loads 9
    · exact loads 10
    · exact loads 11
    · exact loads 12
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim


theorem exit_value {s u : MachineState} (ok : stackOK s) (kept : intact s u)
    (pc : u.pc=0x2290#64) (valid : restoreSym.res.obligs u) :
    Steps verifyImage u 15 15 (restoreState u) ∧ returned s (restoreState u) ∧
    (restoreState u).getReg .x10=u.getReg .x10 ∧ ∀ a,(restoreState u).getMem a=u.getMem a :=
  ⟨restore_steps u pc valid,return_intact ok kept,(restored u).1,(restored u).2.2.2⟩

#print axioms return_intact
end ShrincsGolfCandidate.Caps2833.WireDecodeFrame
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
def intact (s u : MachineState) := 
    u.getReg .x2=s.getReg .x2-944 ∧ u.getReg .x3=s.getReg .x3 ∧ u.getReg .x4=s.getReg .x4 ∧
    ∀ i : Fin 13,u.getMem (u.getReg .x2+BitVec.ofNat 64 (936-8*i.val))=s.getReg (savedReg i.val)

theorem return_intact {s u : MachineState} (ok : stackOK s) (h : intact s u) : returned s (restoreState u) := by
  obtain ⟨sp,gp,tp,bank⟩:=h
  have loads (i : Fin 13) : (restoreState u).getReg (savedReg i.val)=s.getReg (savedReg i.val) :=
    (restore_slot u i).trans (bank i)
  have ⟨_,rsp,ret,_⟩:=restored u
  have ra : u.getMem (u.getReg .x2+936)=s.getReg .x1 := bank 0
  have esp : (restoreState u).getReg .x2=s.getReg .x2 := by rw [rsp,sp];bv_omega
  obtain ⟨_,_,_,even⟩:=ok
  constructor
  · rw [ret,ra,WireSaltEnd.even_ret _ even]
  · intro r hr
    cases r
    · rfl
    · exact loads 0
    · exact esp
    · exact gp
    · exact tp
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact loads 1
    · exact loads 2
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact loads 3
    · exact loads 4
    · exact loads 5
    · exact loads 6
    · exact loads 7
    · exact loads 8
    · exact loads 9
    · exact loads 10
    · exact loads 11
    · exact loads 12
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim
    · exact (hr (by decide)).elim


private def restoreOb (i : Fin 13) : Oblig := .valid ⟨some (.reg .x2),.ofNat 64 (840+8*i.val)⟩ 8

private theorem restoreObs : restoreSym.res.st.obl=List.ofFn restoreOb := rfl

private theorem valid_double {n : Nat} (al : n%8=0) (room : n+8<2^24) :
    accessValid (.ofNat 64 n) 8=true := by
  simp [accessValid,rangeValid,BitVec.toNat_ofNat,MEMORY_BYTES];omega

theorem restore_access (s u : MachineState) (stk : stackOK s) (sp : u.getReg .x2=s.getReg .x2-944) : restoreSym.res.obligs u := by
  obtain ⟨aligned,lo,hi,_⟩:=stk
  rw [Result.obligs,restoreObs,Oblig.all_iff]
  intro o h;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
  have room:=i.isLt
  have addr : (s.getReg .x2-944)+BitVec.ofNat 64 (840+8*i.val)=BitVec.ofNat 64 ((s.getReg .x2).toNat-104+8*i.val) := by bv_omega
  change accessValid (u.getReg .x2+BitVec.ofNat 64 (840+8*i.val)) 8=true
  rw [sp,addr];exact valid_double (by omega) (by omega)

theorem initial_intact (s u : MachineState) (r : Bool) (start : InitialBody s u r) : intact s u := by
  refine ⟨start.sp,start.gp,start.tp,?_⟩
  intro i
  have H := start.saved i
  have I := i.isLt
  have E : u.getReg .x2+BitVec.ofNat 64 (936-8*i.val)=savedAddress s i := by
    rw [start.sp];unfold savedAddress;bv_omega
  rw [E,H]

theorem finish {s u : MachineState} {r : Bool} {m : Material}
    (stk : stackOK s) (p : u.pc=0x2fc4#64) (kept : intact s u)
    (buf : wireAt u (encode r m)) (frame : MemEqOutside (ranges s) s u) :
    let t:=restoreState u
    Steps signImage u 16 16 t ∧ returned s t ∧ t.getReg .x10=0 ∧ wireAt t (encode r m) ∧
       MemEqOutside (ranges s) s t := by
  exact ⟨restore_steps u p (restore_access s u stk kept.1),return_intact stk kept,(restored u).1,buf,frame⟩

#print axioms finish
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WireSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireDecodeFrame
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 8192
def ws : List (BitVec 32) := [0x00a13423#32,0x00000293#32,0xfff00313#32,0x01035893#32,0x02035693#32,0x001c1537#32,0x0685059b#32,0x00001537#32,0xb605071b#32,0x00005537#32,0xb4050613#32,0x02c13023#32,0x02410613#32,0xdb950a93#32,0x16200e93#32,0x04100f13#32,0x3a207537#32,0xd3750f93#32,0x020f9f93#32,0x00009537#32,0xcef5041b#32,0x00cef537#32,0x02551513#32,0xfff50513#32,0x00a13c23#32,0x08800913#32,0x01800993#32,0x001c0a37#32,0x4d964537#32,0x72150b1b#32,0x02810b93#32,0x0180006f#32]

theorem ca : CodeAt verifyImage 0x1f68#64 ws := Verify.Code.codeAt 986 ws (by decide) (by decide +kernel)
shrincs_block initSym := symRun {} ws 0x1f68 32
abbrev init (s : MachineState) := initSym.res.toState s
def off (i : Fin 3) : Nat := [24,32,8][i.val]?.getD 0
private def ob (i : Fin 3) : Oblig := .valid ⟨some (.reg .x2),.ofNat 64 (off i)⟩ 8
private theorem obs : initSym.res.st.obl=List.ofFn ob := rfl
private theorem valid_double {n : Nat} (al : n%8=0) (room : n+8<2^24) :
    accessValid (.ofNat 64 n) 8=true := by
  simp [accessValid,rangeValid,BitVec.toNat_ofNat,MEMORY_BYTES];omega

theorem init_steps (s : MachineState) (p : s.pc=0x1f68#64)
    (lo : 0x3000≤(s.getReg .x2).toNat) (hi : (s.getReg .x2).toNat<0xf00000) (al : (s.getReg .x2).toNat%8=0) :
    Steps verifyImage s 32 32 (init s) := by
  apply symRun_sound initSym ca s p
  rw [Result.obligs,obs,Oblig.all_iff]
  intro o h;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
  have cap : off i≤32 := by fin_cases i <;> decide
  have mult : off i%8=0 := by fin_cases i <;> decide
  have addr : s.getReg .x2+BitVec.ofNat 64 (off i)=BitVec.ofNat 64 ((s.getReg .x2).toNat+off i) := by bv_omega
  change accessValid (s.getReg .x2+BitVec.ofNat 64 (off i)) 8=true
  rw [addr];exact valid_double (by omega) (by omega)

theorem initial_constants (s : MachineState) :
    let t:=init s
    t.pc=0x1ffc#64 ∧ t.getReg .x2=s.getReg .x2 ∧ t.getReg .x5=0 ∧ t.getReg .x6=0xffffffffffffffff#64 ∧
    t.getReg .x8=36079 ∧ t.getReg .x11=0x1c1068 ∧ t.getReg .x12=s.getReg .x2+36 ∧ t.getReg .x13=0xffffffff ∧
    t.getReg .x14=0xb60 ∧ t.getReg .x17=0xffffffffffff ∧ t.getReg .x18=136 ∧ t.getReg .x19=24 ∧
    t.getReg .x20=0x1c0000 ∧ t.getReg .x21=19897 ∧ t.getReg .x22=36079^2 ∧ t.getReg .x23=s.getReg .x2+40 ∧
    t.getReg .x29=354 ∧ t.getReg .x30=65 ∧ t.getReg .x31=0x3a206d3700000000 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem startup_slots (s : MachineState) :
    (init s).getMem (s.getReg .x2+8)=s.getReg .x10 ∧
    (init s).getMem (s.getReg .x2+24)=0x19ddffffffffffff ∧
    (init s).getMem (s.getReg .x2+32)=19264 := by
  have rd (i : Fin 3) : readMem {} ⟨some (.reg .x2), .ofNat 64 (off i)⟩ initSym.res.st.mem =
      some ([E.c 0x19ddffffffffffff,E.c 19264,E.reg .x10][i.val]?.getD (.c 0),[]) := by fin_cases i <;> rfl
  exact ⟨Result.toState_getMem_of_read initSym.res s (rd 2) (by trivial),
    Result.toState_getMem_of_read initSym.res s (rd 0) (by trivial),
    Result.toState_getMem_of_read initSym.res s (rd 1) (by trivial)⟩

#print axioms init_steps
#print axioms startup_slots
end ShrincsGolfCandidate.Caps2833.WireSetup
end

section
namespace F5Caps2833.Wire.RV
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Caps2833
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
set_option exponentiation.threshold 24000

def sourceWord (s : MachineState) (k : Nat) : Word :=
  if k=354 then (s.getByte 0xb60#64).zeroExtend 64 else s.getMem (80#64+BitVec.ofNat 64 (8*k))

theorem source_word_eq (s : MachineState) (raw : Raw) (wire : wireAt s raw) (k : Nat) (room : k≤354) :
    sourceWord s k=raw.extractLsb' (64*k) 64 := by
  by_cases last : k=354
  · subst k
    unfold sourceWord
    rw [if_pos rfl]
    have b := raw_byte wire 2832 (by decide)
    change s.getByte 0xb60#64=raw.extractLsb' 22656 8 at b
    rw [b]
    apply BitVec.eq_of_getLsbD_eq;intro i hi
    by_cases small : i<8
    · simp [BitVec.getLsbD_extractLsb',hi,small]
    · have large : 8*2833≤22656+i := by omega
      simp [BitVec.getLsbD_extractLsb',hi,small,BitVec.getLsbD_of_ge raw _ large]
  · rw [sourceWord,if_neg last,raw_word wire k (by omega)]

theorem read_one (raw : Raw) (base shift width : Nat) (fits : shift+width≤64) :
    ((raw.extractLsb' base 64 >>> shift).truncate width)=raw.extractLsb' (base+shift) width := by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp [BitVec.getLsbD_extractLsb',hi,show i+shift<64 by omega,show shift+i<64 by omega,
    show base+(i+shift)=base+shift+i by omega,show base+(shift+i)=base+shift+i by omega]

theorem read_cross (raw : Raw) (base shift width : Nat) (offset : shift<64) (size : width≤64) :
    (((raw.extractLsb' base 64 >>> shift) ||| (raw.extractLsb' (base+64) 64 <<< (64-shift))).truncate width)
      =raw.extractLsb' (base+shift) width := by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  have ib : i < 64 := Nat.lt_of_lt_of_le hi size
  have add : base + (shift+i) = base+shift+i := by omega
  by_cases a : i < 64-shift
  · have fits : shift+i < 64 := by omega
    simp [BitVec.getLsbD_extractLsb',hi,a,ib,fits,add]
  · have past : ¬ (shift+i < 64) := by omega
    have remain : i-(64-shift) < 64 := by omega
    have eq : base+64+(i-(64-shift))=base+shift+i := by omega
    simp [BitVec.getLsbD_extractLsb',hi,a,ib,past,remain,eq]

/-- At the final eight bits the image switches to its LBU path, so arbitrary following memory is irrelevant. -/
theorem physical_slice (s : MachineState) (raw : Raw) (wire : wireAt s raw) (p width : Nat)
    (room : p<8*2833) (fits : p+width≤8*2833) (size : width≤64) :
    let k:=p/64
    let sh:=p%64
    let low:=sourceWord s k >>> sh
    let rawBits:=if sh+width≤64 then low else low ||| (sourceWord s (k+1) <<< (64-sh))
    rawBits.truncate width=raw.extractLsb' p width := by
  dsimp only
  have eq : 64*(p/64)+p%64=p := by omega
  rw [source_word_eq s raw wire _ (by omega)]
  by_cases one : p%64+width≤64
  · rw [if_pos one,read_one _ _ _ _ one,eq]
  · rw [if_neg one,source_word_eq s raw wire _ (by omega),show 64*(p/64+1)=64*(p/64)+64 by omega,
      read_cross _ _ _ _ (Nat.mod_lt _ (by decide)) size,eq]
#print axioms physical_slice
end F5Caps2833.Wire.RV
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeReads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
inductive Kind where | width | cap | index | read | offset | second | ordinary | lastByte | splice
def block : Kind → Block
  | .width => ⟨8292#64,[0x02000c93#32,0x000c0813#32,0x019c6463#32]⟩
  | .cap => ⟨8304#64,[0x02000813#32]⟩
  | .index => ⟨8308#64,[0x006add1b#32,0x01dd1663#32]⟩
  | .read => ⟨8324#64,[0x003d1c93#32,0x050cbc83#32]⟩
  | .offset => ⟨8332#64,[0x03fafd93#32,0x010d80bb#32,0x01bcdcb3#32,0xfbe0e2e3#32]⟩
  | .second => ⟨8348#64,[0x001d0d13#32,0xf9dd14e3#32]⟩
  | .ordinary => ⟨8232#64,[0x003d1d13#32,0x050d3d03#32]⟩
  | .lastByte => ⟨8356#64,[0x00074d03#32,0xf89ff06f#32]⟩
  | .splice => ⟨8240#64,[0x41b00dbb#32,0x01bd1d33#32,0x019d6cb3#32]⟩
theorem kindAt (k : Kind) : CodeAt verifyImage (block k).pc (block k).code := by
  cases k
  · exact Verify.Code.codeAt 1049 (block .width).code (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1052 (block .cap).code (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1053 (block .index).code (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1057 (block .read).code (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1059 (block .offset).code (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1063 (block .second).code (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1034 (block .ordinary).code (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1065 (block .lastByte).code (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1036 (block .splice).code (by decide) (by decide +kernel)
def bits (g : Nat) := if g=4 then 587 else 545
def bitOffset (g i : Nat) := 19897+545*g+32*i
def pieceWidth (g i : Nat) := min 32 (bits g-32*i)
def cross (g i : Nat) : Bool := decide (64 < (bitOffset g i)%64 + pieceWidth g i)
def kinds (g i : Nat) : List Kind :=
  [.width] ++ (if bits g-32*i <32 then [] else [.cap]) ++ [.index,.read,.offset] ++
    (if cross g i then [Kind.second, if (bitOffset g i)/64+1=354 then Kind.lastByte else Kind.ordinary,Kind.splice] else [])

def seed (g i : Nat) : SymState := {SymState.init with regs:={RegFile.init with
  r14:=.c 0xb60, r21:=.c (.ofNat 64 (bitOffset g i)), r24:=.c (.ofNat 64 (bits g-32*i)),
  r29:=.c 354, r30:=.c 65}}
def path (g i : Nat) := (kinds g i).map block
def fixed (g i : Nat) : Option Result := do
  let c ← walk {} 0x203c (path g i) (seed g i)
  if c.guards.all WireRows.guardOK then some ⟨c.st,.c 0x203c,.endOfCode,c.steps,c.cycles⟩ else none

theorem computed {g i : Nat} {t : Result} (e : fixed g i=some t) (s : MachineState) (obs : t.obligs s) :
    Steps verifyImage ((seed g i).toState s 0x2064) t.steps t.cycles (t.toState s) := by
  unfold fixed at e
  cases h : walk {} 0x203c (path g i) (seed g i) with
  | none => rw [h] at e;cases e
  | some z =>
    rw [h] at e
    change (if z.guards.all WireRows.guardOK then some ⟨z.st,.c 0x203c,.endOfCode,z.steps,z.cycles⟩ else none)=some t at e
    by_cases ok : z.guards.all WireRows.guardOK=true
    · simp only [ok,if_true,Option.some.injEq] at e;subst t
      have K (a : E×Word) (ha : a∈z.guards) := WireRows.guard_sound (List.all_eq_true.mp ok a ha) s
      have V {b : Block} (hb : b∈path g i) : CodeAt verifyImage b.pc b.code := by
        obtain ⟨j,_,rfl⟩:=List.mem_map.mp hb;exact kindAt j
      exact (sound {} verifyImage s 0x203c _ _ _ h (fun _ m=>V m) ((Oblig.all_iff _ _).mp obs) K).1
    · rw [if_neg ok] at e;cases e
def Input (g i : Nat) (s : MachineState) : Prop := s.pc=0x2064#64 ∧ s.getReg .x14=0xb60 ∧
  s.getReg .x21=.ofNat 64 (bitOffset g i) ∧ s.getReg .x24=.ofNat 64 (bits g-32*i) ∧ s.getReg .x29=354 ∧ s.getReg .x30=65

theorem seed_eq {s : MachineState} {g i : Nat} (h : Input g i s) : (seed g i).toState s 0x2064=s := by
  obtain ⟨pc,a,b,c,d,e⟩:=h
  apply MachineState.ext' (a:=(seed g i).toState s 0x2064) (b:=s) ?_ rfl rfl pc.symm rfl rfl rfl rfl
  funext reg
  cases reg <;> first | rfl | exact a.symm | exact b.symm | exact c.symm | exact d.symm | exact e.symm
def merged (s : MachineState) (g i : Nat) : Word :=
  let p:=bitOffset g i; let k:=p/64; let shift:=p%64; let a:=sourceWord s k >>> shift
  if cross g i then (sourceWord s (k+1) <<< (64-shift)) ||| a else a

def Read (g i : Nat) : Prop := ∀ s : MachineState, Input g i s →
  ∃ (t : MachineState) (n : Nat), Steps verifyImage s n n t ∧ n≤20 ∧ t.pc=0x203c#64 ∧
    t.getReg .x25=merged s g i ∧ t.getReg .x16=.ofNat 64 (pieceWidth g i) ∧
    RegsPreserved [.x1,.x16,.x25,.x26,.x27] s t ∧ ∀ a,t.getMem a=s.getMem a
end ShrincsGolfCandidate.Caps2833.WireDecodeReads
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeReads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

shrincs_block g0i0 := fixed 0 0
theorem read_0_0 : Read 0 0 := by
  intro s arg
  have st : Steps verifyImage ((seed 0 0).toState s 0x2064) 19 19 (g0i0.res.toState s) := computed g0i0 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g0i0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g0i0.res.toState s).getReg reg=((seed 0 0).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g0i1 := fixed 0 1
theorem read_0_1 : Read 0 1 := by
  intro s arg
  have st : Steps verifyImage ((seed 0 1).toState s 0x2064) 12 12 (g0i1.res.toState s) := computed g0i1 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g0i1.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g0i1.res.toState s).getReg reg=((seed 0 1).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g0i2 := fixed 0 2
theorem read_0_2 : Read 0 2 := by
  intro s arg
  have st : Steps verifyImage ((seed 0 2).toState s 0x2064) 19 19 (g0i2.res.toState s) := computed g0i2 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g0i2.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g0i2.res.toState s).getReg reg=((seed 0 2).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g0i3 := fixed 0 3
theorem read_0_3 : Read 0 3 := by
  intro s arg
  have st : Steps verifyImage ((seed 0 3).toState s 0x2064) 12 12 (g0i3.res.toState s) := computed g0i3 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g0i3.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g0i3.res.toState s).getReg reg=((seed 0 3).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g0i4 := fixed 0 4
theorem read_0_4 : Read 0 4 := by
  intro s arg
  have st : Steps verifyImage ((seed 0 4).toState s 0x2064) 19 19 (g0i4.res.toState s) := computed g0i4 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g0i4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g0i4.res.toState s).getReg reg=((seed 0 4).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g0i5 := fixed 0 5
theorem read_0_5 : Read 0 5 := by
  intro s arg
  have st : Steps verifyImage ((seed 0 5).toState s 0x2064) 12 12 (g0i5.res.toState s) := computed g0i5 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g0i5.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g0i5.res.toState s).getReg reg=((seed 0 5).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same

shrincs_block g0i6 := fixed 0 6
theorem read_0_6 : Read 0 6 := by
  intro s arg
  have st : Steps verifyImage ((seed 0 6).toState s 0x2064) 19 19 (g0i6.res.toState s) := computed g0i6 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g0i6.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g0i6.res.toState s).getReg reg=((seed 0 6).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g0i7 := fixed 0 7
theorem read_0_7 : Read 0 7 := by
  intro s arg
  have st : Steps verifyImage ((seed 0 7).toState s 0x2064) 12 12 (g0i7.res.toState s) := computed g0i7 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g0i7.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g0i7.res.toState s).getReg reg=((seed 0 7).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g0i8 := fixed 0 8
theorem read_0_8 : Read 0 8 := by
  intro s arg
  have st : Steps verifyImage ((seed 0 8).toState s 0x2064) 19 19 (g0i8.res.toState s) := computed g0i8 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g0i8.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g0i8.res.toState s).getReg reg=((seed 0 8).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g0i9 := fixed 0 9
theorem read_0_9 : Read 0 9 := by
  intro s arg
  have st : Steps verifyImage ((seed 0 9).toState s 0x2064) 12 12 (g0i9.res.toState s) := computed g0i9 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g0i9.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g0i9.res.toState s).getReg reg=((seed 0 9).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g0i10 := fixed 0 10
theorem read_0_10 : Read 0 10 := by
  intro s arg
  have st : Steps verifyImage ((seed 0 10).toState s 0x2064) 19 19 (g0i10.res.toState s) := computed g0i10 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g0i10.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g0i10.res.toState s).getReg reg=((seed 0 10).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g0i11 := fixed 0 11
theorem read_0_11 : Read 0 11 := by
  intro s arg
  have st : Steps verifyImage ((seed 0 11).toState s 0x2064) 12 12 (g0i11.res.toState s) := computed g0i11 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g0i11.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g0i11.res.toState s).getReg reg=((seed 0 11).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same

shrincs_block g0i12 := fixed 0 12
theorem read_0_12 : Read 0 12 := by
  intro s arg
  have st : Steps verifyImage ((seed 0 12).toState s 0x2064) 19 19 (g0i12.res.toState s) := computed g0i12 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g0i12.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g0i12.res.toState s).getReg reg=((seed 0 12).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g0i13 := fixed 0 13
theorem read_0_13 : Read 0 13 := by
  intro s arg
  have st : Steps verifyImage ((seed 0 13).toState s 0x2064) 12 12 (g0i13.res.toState s) := computed g0i13 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g0i13.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g0i13.res.toState s).getReg reg=((seed 0 13).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g0i14 := fixed 0 14
theorem read_0_14 : Read 0 14 := by
  intro s arg
  have st : Steps verifyImage ((seed 0 14).toState s 0x2064) 19 19 (g0i14.res.toState s) := computed g0i14 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g0i14.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g0i14.res.toState s).getReg reg=((seed 0 14).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g0i15 := fixed 0 15
theorem read_0_15 : Read 0 15 := by
  intro s arg
  have st : Steps verifyImage ((seed 0 15).toState s 0x2064) 12 12 (g0i15.res.toState s) := computed g0i15 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g0i15.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g0i15.res.toState s).getReg reg=((seed 0 15).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g0i16 := fixed 0 16
theorem read_0_16 : Read 0 16 := by
  intro s arg
  have st : Steps verifyImage ((seed 0 16).toState s 0x2064) 19 19 (g0i16.res.toState s) := computed g0i16 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g0i16.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g0i16.res.toState s).getReg reg=((seed 0 16).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g0i17 := fixed 0 17
theorem read_0_17 : Read 0 17 := by
  intro s arg
  have st : Steps verifyImage ((seed 0 17).toState s 0x2064) 11 11 (g0i17.res.toState s) := computed g0i17 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,11,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g0i17.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g0i17.res.toState s).getReg reg=((seed 0 17).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
theorem group0 (i : Fin 18) : Read 0 i := by
  fin_cases i
  · exact read_0_0
  · exact read_0_1
  · exact read_0_2
  · exact read_0_3
  · exact read_0_4
  · exact read_0_5
  · exact read_0_6
  · exact read_0_7
  · exact read_0_8
  · exact read_0_9
  · exact read_0_10
  · exact read_0_11
  · exact read_0_12
  · exact read_0_13
  · exact read_0_14
  · exact read_0_15
  · exact read_0_16
  · exact read_0_17
#print axioms group0
end ShrincsGolfCandidate.Caps2833.WireDecodeReads
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeReads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

shrincs_block g1i0 := fixed 1 0
theorem read_1_0 : Read 1 0 := by
  intro s arg
  have st : Steps verifyImage ((seed 1 0).toState s 0x2064) 12 12 (g1i0.res.toState s) := computed g1i0 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g1i0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g1i0.res.toState s).getReg reg=((seed 1 0).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g1i1 := fixed 1 1
theorem read_1_1 : Read 1 1 := by
  intro s arg
  have st : Steps verifyImage ((seed 1 1).toState s 0x2064) 19 19 (g1i1.res.toState s) := computed g1i1 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g1i1.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g1i1.res.toState s).getReg reg=((seed 1 1).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g1i2 := fixed 1 2
theorem read_1_2 : Read 1 2 := by
  intro s arg
  have st : Steps verifyImage ((seed 1 2).toState s 0x2064) 12 12 (g1i2.res.toState s) := computed g1i2 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g1i2.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g1i2.res.toState s).getReg reg=((seed 1 2).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g1i3 := fixed 1 3
theorem read_1_3 : Read 1 3 := by
  intro s arg
  have st : Steps verifyImage ((seed 1 3).toState s 0x2064) 19 19 (g1i3.res.toState s) := computed g1i3 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g1i3.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g1i3.res.toState s).getReg reg=((seed 1 3).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g1i4 := fixed 1 4
theorem read_1_4 : Read 1 4 := by
  intro s arg
  have st : Steps verifyImage ((seed 1 4).toState s 0x2064) 12 12 (g1i4.res.toState s) := computed g1i4 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g1i4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g1i4.res.toState s).getReg reg=((seed 1 4).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g1i5 := fixed 1 5
theorem read_1_5 : Read 1 5 := by
  intro s arg
  have st : Steps verifyImage ((seed 1 5).toState s 0x2064) 19 19 (g1i5.res.toState s) := computed g1i5 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g1i5.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g1i5.res.toState s).getReg reg=((seed 1 5).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same

shrincs_block g1i6 := fixed 1 6
theorem read_1_6 : Read 1 6 := by
  intro s arg
  have st : Steps verifyImage ((seed 1 6).toState s 0x2064) 12 12 (g1i6.res.toState s) := computed g1i6 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g1i6.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g1i6.res.toState s).getReg reg=((seed 1 6).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g1i7 := fixed 1 7
theorem read_1_7 : Read 1 7 := by
  intro s arg
  have st : Steps verifyImage ((seed 1 7).toState s 0x2064) 19 19 (g1i7.res.toState s) := computed g1i7 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g1i7.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g1i7.res.toState s).getReg reg=((seed 1 7).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g1i8 := fixed 1 8
theorem read_1_8 : Read 1 8 := by
  intro s arg
  have st : Steps verifyImage ((seed 1 8).toState s 0x2064) 12 12 (g1i8.res.toState s) := computed g1i8 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g1i8.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g1i8.res.toState s).getReg reg=((seed 1 8).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g1i9 := fixed 1 9
theorem read_1_9 : Read 1 9 := by
  intro s arg
  have st : Steps verifyImage ((seed 1 9).toState s 0x2064) 19 19 (g1i9.res.toState s) := computed g1i9 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g1i9.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g1i9.res.toState s).getReg reg=((seed 1 9).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g1i10 := fixed 1 10
theorem read_1_10 : Read 1 10 := by
  intro s arg
  have st : Steps verifyImage ((seed 1 10).toState s 0x2064) 12 12 (g1i10.res.toState s) := computed g1i10 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g1i10.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g1i10.res.toState s).getReg reg=((seed 1 10).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g1i11 := fixed 1 11
theorem read_1_11 : Read 1 11 := by
  intro s arg
  have st : Steps verifyImage ((seed 1 11).toState s 0x2064) 19 19 (g1i11.res.toState s) := computed g1i11 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g1i11.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g1i11.res.toState s).getReg reg=((seed 1 11).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same

shrincs_block g1i12 := fixed 1 12
theorem read_1_12 : Read 1 12 := by
  intro s arg
  have st : Steps verifyImage ((seed 1 12).toState s 0x2064) 12 12 (g1i12.res.toState s) := computed g1i12 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g1i12.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g1i12.res.toState s).getReg reg=((seed 1 12).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g1i13 := fixed 1 13
theorem read_1_13 : Read 1 13 := by
  intro s arg
  have st : Steps verifyImage ((seed 1 13).toState s 0x2064) 19 19 (g1i13.res.toState s) := computed g1i13 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g1i13.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g1i13.res.toState s).getReg reg=((seed 1 13).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g1i14 := fixed 1 14
theorem read_1_14 : Read 1 14 := by
  intro s arg
  have st : Steps verifyImage ((seed 1 14).toState s 0x2064) 12 12 (g1i14.res.toState s) := computed g1i14 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g1i14.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g1i14.res.toState s).getReg reg=((seed 1 14).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g1i15 := fixed 1 15
theorem read_1_15 : Read 1 15 := by
  intro s arg
  have st : Steps verifyImage ((seed 1 15).toState s 0x2064) 19 19 (g1i15.res.toState s) := computed g1i15 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g1i15.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g1i15.res.toState s).getReg reg=((seed 1 15).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g1i16 := fixed 1 16
theorem read_1_16 : Read 1 16 := by
  intro s arg
  have st : Steps verifyImage ((seed 1 16).toState s 0x2064) 12 12 (g1i16.res.toState s) := computed g1i16 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g1i16.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g1i16.res.toState s).getReg reg=((seed 1 16).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g1i17 := fixed 1 17
theorem read_1_17 : Read 1 17 := by
  intro s arg
  have st : Steps verifyImage ((seed 1 17).toState s 0x2064) 11 11 (g1i17.res.toState s) := computed g1i17 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,11,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g1i17.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g1i17.res.toState s).getReg reg=((seed 1 17).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
theorem group1 (i : Fin 18) : Read 1 i := by
  fin_cases i
  · exact read_1_0
  · exact read_1_1
  · exact read_1_2
  · exact read_1_3
  · exact read_1_4
  · exact read_1_5
  · exact read_1_6
  · exact read_1_7
  · exact read_1_8
  · exact read_1_9
  · exact read_1_10
  · exact read_1_11
  · exact read_1_12
  · exact read_1_13
  · exact read_1_14
  · exact read_1_15
  · exact read_1_16
  · exact read_1_17
#print axioms group1
end ShrincsGolfCandidate.Caps2833.WireDecodeReads
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeReads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

shrincs_block g2i0 := fixed 2 0
theorem read_2_0 : Read 2 0 := by
  intro s arg
  have st : Steps verifyImage ((seed 2 0).toState s 0x2064) 19 19 (g2i0.res.toState s) := computed g2i0 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g2i0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g2i0.res.toState s).getReg reg=((seed 2 0).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g2i1 := fixed 2 1
theorem read_2_1 : Read 2 1 := by
  intro s arg
  have st : Steps verifyImage ((seed 2 1).toState s 0x2064) 12 12 (g2i1.res.toState s) := computed g2i1 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g2i1.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g2i1.res.toState s).getReg reg=((seed 2 1).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g2i2 := fixed 2 2
theorem read_2_2 : Read 2 2 := by
  intro s arg
  have st : Steps verifyImage ((seed 2 2).toState s 0x2064) 19 19 (g2i2.res.toState s) := computed g2i2 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g2i2.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g2i2.res.toState s).getReg reg=((seed 2 2).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g2i3 := fixed 2 3
theorem read_2_3 : Read 2 3 := by
  intro s arg
  have st : Steps verifyImage ((seed 2 3).toState s 0x2064) 12 12 (g2i3.res.toState s) := computed g2i3 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g2i3.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g2i3.res.toState s).getReg reg=((seed 2 3).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g2i4 := fixed 2 4
theorem read_2_4 : Read 2 4 := by
  intro s arg
  have st : Steps verifyImage ((seed 2 4).toState s 0x2064) 19 19 (g2i4.res.toState s) := computed g2i4 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g2i4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g2i4.res.toState s).getReg reg=((seed 2 4).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g2i5 := fixed 2 5
theorem read_2_5 : Read 2 5 := by
  intro s arg
  have st : Steps verifyImage ((seed 2 5).toState s 0x2064) 12 12 (g2i5.res.toState s) := computed g2i5 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g2i5.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g2i5.res.toState s).getReg reg=((seed 2 5).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same

shrincs_block g2i6 := fixed 2 6
theorem read_2_6 : Read 2 6 := by
  intro s arg
  have st : Steps verifyImage ((seed 2 6).toState s 0x2064) 19 19 (g2i6.res.toState s) := computed g2i6 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g2i6.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g2i6.res.toState s).getReg reg=((seed 2 6).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g2i7 := fixed 2 7
theorem read_2_7 : Read 2 7 := by
  intro s arg
  have st : Steps verifyImage ((seed 2 7).toState s 0x2064) 12 12 (g2i7.res.toState s) := computed g2i7 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g2i7.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g2i7.res.toState s).getReg reg=((seed 2 7).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g2i8 := fixed 2 8
theorem read_2_8 : Read 2 8 := by
  intro s arg
  have st : Steps verifyImage ((seed 2 8).toState s 0x2064) 19 19 (g2i8.res.toState s) := computed g2i8 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g2i8.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g2i8.res.toState s).getReg reg=((seed 2 8).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g2i9 := fixed 2 9
theorem read_2_9 : Read 2 9 := by
  intro s arg
  have st : Steps verifyImage ((seed 2 9).toState s 0x2064) 12 12 (g2i9.res.toState s) := computed g2i9 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g2i9.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g2i9.res.toState s).getReg reg=((seed 2 9).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g2i10 := fixed 2 10
theorem read_2_10 : Read 2 10 := by
  intro s arg
  have st : Steps verifyImage ((seed 2 10).toState s 0x2064) 19 19 (g2i10.res.toState s) := computed g2i10 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g2i10.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g2i10.res.toState s).getReg reg=((seed 2 10).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g2i11 := fixed 2 11
theorem read_2_11 : Read 2 11 := by
  intro s arg
  have st : Steps verifyImage ((seed 2 11).toState s 0x2064) 12 12 (g2i11.res.toState s) := computed g2i11 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g2i11.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g2i11.res.toState s).getReg reg=((seed 2 11).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same

shrincs_block g2i12 := fixed 2 12
theorem read_2_12 : Read 2 12 := by
  intro s arg
  have st : Steps verifyImage ((seed 2 12).toState s 0x2064) 19 19 (g2i12.res.toState s) := computed g2i12 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g2i12.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g2i12.res.toState s).getReg reg=((seed 2 12).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g2i13 := fixed 2 13
theorem read_2_13 : Read 2 13 := by
  intro s arg
  have st : Steps verifyImage ((seed 2 13).toState s 0x2064) 12 12 (g2i13.res.toState s) := computed g2i13 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g2i13.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g2i13.res.toState s).getReg reg=((seed 2 13).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g2i14 := fixed 2 14
theorem read_2_14 : Read 2 14 := by
  intro s arg
  have st : Steps verifyImage ((seed 2 14).toState s 0x2064) 19 19 (g2i14.res.toState s) := computed g2i14 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g2i14.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g2i14.res.toState s).getReg reg=((seed 2 14).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g2i15 := fixed 2 15
theorem read_2_15 : Read 2 15 := by
  intro s arg
  have st : Steps verifyImage ((seed 2 15).toState s 0x2064) 12 12 (g2i15.res.toState s) := computed g2i15 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g2i15.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g2i15.res.toState s).getReg reg=((seed 2 15).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g2i16 := fixed 2 16
theorem read_2_16 : Read 2 16 := by
  intro s arg
  have st : Steps verifyImage ((seed 2 16).toState s 0x2064) 19 19 (g2i16.res.toState s) := computed g2i16 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g2i16.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g2i16.res.toState s).getReg reg=((seed 2 16).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g2i17 := fixed 2 17
theorem read_2_17 : Read 2 17 := by
  intro s arg
  have st : Steps verifyImage ((seed 2 17).toState s 0x2064) 11 11 (g2i17.res.toState s) := computed g2i17 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,11,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g2i17.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g2i17.res.toState s).getReg reg=((seed 2 17).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
theorem group2 (i : Fin 18) : Read 2 i := by
  fin_cases i
  · exact read_2_0
  · exact read_2_1
  · exact read_2_2
  · exact read_2_3
  · exact read_2_4
  · exact read_2_5
  · exact read_2_6
  · exact read_2_7
  · exact read_2_8
  · exact read_2_9
  · exact read_2_10
  · exact read_2_11
  · exact read_2_12
  · exact read_2_13
  · exact read_2_14
  · exact read_2_15
  · exact read_2_16
  · exact read_2_17
#print axioms group2
end ShrincsGolfCandidate.Caps2833.WireDecodeReads
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeReads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

shrincs_block g3i0 := fixed 3 0
theorem read_3_0 : Read 3 0 := by
  intro s arg
  have st : Steps verifyImage ((seed 3 0).toState s 0x2064) 12 12 (g3i0.res.toState s) := computed g3i0 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g3i0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g3i0.res.toState s).getReg reg=((seed 3 0).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g3i1 := fixed 3 1
theorem read_3_1 : Read 3 1 := by
  intro s arg
  have st : Steps verifyImage ((seed 3 1).toState s 0x2064) 19 19 (g3i1.res.toState s) := computed g3i1 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g3i1.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g3i1.res.toState s).getReg reg=((seed 3 1).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g3i2 := fixed 3 2
theorem read_3_2 : Read 3 2 := by
  intro s arg
  have st : Steps verifyImage ((seed 3 2).toState s 0x2064) 12 12 (g3i2.res.toState s) := computed g3i2 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g3i2.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g3i2.res.toState s).getReg reg=((seed 3 2).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g3i3 := fixed 3 3
theorem read_3_3 : Read 3 3 := by
  intro s arg
  have st : Steps verifyImage ((seed 3 3).toState s 0x2064) 19 19 (g3i3.res.toState s) := computed g3i3 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g3i3.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g3i3.res.toState s).getReg reg=((seed 3 3).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g3i4 := fixed 3 4
theorem read_3_4 : Read 3 4 := by
  intro s arg
  have st : Steps verifyImage ((seed 3 4).toState s 0x2064) 12 12 (g3i4.res.toState s) := computed g3i4 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g3i4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g3i4.res.toState s).getReg reg=((seed 3 4).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g3i5 := fixed 3 5
theorem read_3_5 : Read 3 5 := by
  intro s arg
  have st : Steps verifyImage ((seed 3 5).toState s 0x2064) 19 19 (g3i5.res.toState s) := computed g3i5 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g3i5.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g3i5.res.toState s).getReg reg=((seed 3 5).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same

shrincs_block g3i6 := fixed 3 6
theorem read_3_6 : Read 3 6 := by
  intro s arg
  have st : Steps verifyImage ((seed 3 6).toState s 0x2064) 12 12 (g3i6.res.toState s) := computed g3i6 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g3i6.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g3i6.res.toState s).getReg reg=((seed 3 6).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g3i7 := fixed 3 7
theorem read_3_7 : Read 3 7 := by
  intro s arg
  have st : Steps verifyImage ((seed 3 7).toState s 0x2064) 19 19 (g3i7.res.toState s) := computed g3i7 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g3i7.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g3i7.res.toState s).getReg reg=((seed 3 7).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g3i8 := fixed 3 8
theorem read_3_8 : Read 3 8 := by
  intro s arg
  have st : Steps verifyImage ((seed 3 8).toState s 0x2064) 12 12 (g3i8.res.toState s) := computed g3i8 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g3i8.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g3i8.res.toState s).getReg reg=((seed 3 8).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g3i9 := fixed 3 9
theorem read_3_9 : Read 3 9 := by
  intro s arg
  have st : Steps verifyImage ((seed 3 9).toState s 0x2064) 19 19 (g3i9.res.toState s) := computed g3i9 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g3i9.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g3i9.res.toState s).getReg reg=((seed 3 9).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g3i10 := fixed 3 10
theorem read_3_10 : Read 3 10 := by
  intro s arg
  have st : Steps verifyImage ((seed 3 10).toState s 0x2064) 12 12 (g3i10.res.toState s) := computed g3i10 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g3i10.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g3i10.res.toState s).getReg reg=((seed 3 10).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g3i11 := fixed 3 11
theorem read_3_11 : Read 3 11 := by
  intro s arg
  have st : Steps verifyImage ((seed 3 11).toState s 0x2064) 19 19 (g3i11.res.toState s) := computed g3i11 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g3i11.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g3i11.res.toState s).getReg reg=((seed 3 11).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same

shrincs_block g3i12 := fixed 3 12
theorem read_3_12 : Read 3 12 := by
  intro s arg
  have st : Steps verifyImage ((seed 3 12).toState s 0x2064) 12 12 (g3i12.res.toState s) := computed g3i12 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g3i12.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g3i12.res.toState s).getReg reg=((seed 3 12).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g3i13 := fixed 3 13
theorem read_3_13 : Read 3 13 := by
  intro s arg
  have st : Steps verifyImage ((seed 3 13).toState s 0x2064) 19 19 (g3i13.res.toState s) := computed g3i13 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g3i13.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g3i13.res.toState s).getReg reg=((seed 3 13).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g3i14 := fixed 3 14
theorem read_3_14 : Read 3 14 := by
  intro s arg
  have st : Steps verifyImage ((seed 3 14).toState s 0x2064) 12 12 (g3i14.res.toState s) := computed g3i14 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g3i14.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g3i14.res.toState s).getReg reg=((seed 3 14).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g3i15 := fixed 3 15
theorem read_3_15 : Read 3 15 := by
  intro s arg
  have st : Steps verifyImage ((seed 3 15).toState s 0x2064) 19 19 (g3i15.res.toState s) := computed g3i15 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g3i15.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g3i15.res.toState s).getReg reg=((seed 3 15).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g3i16 := fixed 3 16
theorem read_3_16 : Read 3 16 := by
  intro s arg
  have st : Steps verifyImage ((seed 3 16).toState s 0x2064) 12 12 (g3i16.res.toState s) := computed g3i16 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g3i16.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g3i16.res.toState s).getReg reg=((seed 3 16).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g3i17 := fixed 3 17
theorem read_3_17 : Read 3 17 := by
  intro s arg
  have st : Steps verifyImage ((seed 3 17).toState s 0x2064) 11 11 (g3i17.res.toState s) := computed g3i17 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,11,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g3i17.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g3i17.res.toState s).getReg reg=((seed 3 17).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
theorem group3 (i : Fin 18) : Read 3 i := by
  fin_cases i
  · exact read_3_0
  · exact read_3_1
  · exact read_3_2
  · exact read_3_3
  · exact read_3_4
  · exact read_3_5
  · exact read_3_6
  · exact read_3_7
  · exact read_3_8
  · exact read_3_9
  · exact read_3_10
  · exact read_3_11
  · exact read_3_12
  · exact read_3_13
  · exact read_3_14
  · exact read_3_15
  · exact read_3_16
  · exact read_3_17
#print axioms group3
end ShrincsGolfCandidate.Caps2833.WireDecodeReads
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeReads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

shrincs_block g4i0 := fixed 4 0
theorem read_4_0 : Read 4 0 := by
  intro s arg
  have st : Steps verifyImage ((seed 4 0).toState s 0x2064) 19 19 (g4i0.res.toState s) := computed g4i0 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g4i0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g4i0.res.toState s).getReg reg=((seed 4 0).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g4i1 := fixed 4 1
theorem read_4_1 : Read 4 1 := by
  intro s arg
  have st : Steps verifyImage ((seed 4 1).toState s 0x2064) 12 12 (g4i1.res.toState s) := computed g4i1 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g4i1.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g4i1.res.toState s).getReg reg=((seed 4 1).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g4i2 := fixed 4 2
theorem read_4_2 : Read 4 2 := by
  intro s arg
  have st : Steps verifyImage ((seed 4 2).toState s 0x2064) 19 19 (g4i2.res.toState s) := computed g4i2 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g4i2.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g4i2.res.toState s).getReg reg=((seed 4 2).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g4i3 := fixed 4 3
theorem read_4_3 : Read 4 3 := by
  intro s arg
  have st : Steps verifyImage ((seed 4 3).toState s 0x2064) 12 12 (g4i3.res.toState s) := computed g4i3 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g4i3.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g4i3.res.toState s).getReg reg=((seed 4 3).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g4i4 := fixed 4 4
theorem read_4_4 : Read 4 4 := by
  intro s arg
  have st : Steps verifyImage ((seed 4 4).toState s 0x2064) 19 19 (g4i4.res.toState s) := computed g4i4 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g4i4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g4i4.res.toState s).getReg reg=((seed 4 4).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g4i5 := fixed 4 5
theorem read_4_5 : Read 4 5 := by
  intro s arg
  have st : Steps verifyImage ((seed 4 5).toState s 0x2064) 12 12 (g4i5.res.toState s) := computed g4i5 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g4i5.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g4i5.res.toState s).getReg reg=((seed 4 5).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same

shrincs_block g4i6 := fixed 4 6
theorem read_4_6 : Read 4 6 := by
  intro s arg
  have st : Steps verifyImage ((seed 4 6).toState s 0x2064) 19 19 (g4i6.res.toState s) := computed g4i6 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g4i6.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g4i6.res.toState s).getReg reg=((seed 4 6).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g4i7 := fixed 4 7
theorem read_4_7 : Read 4 7 := by
  intro s arg
  have st : Steps verifyImage ((seed 4 7).toState s 0x2064) 12 12 (g4i7.res.toState s) := computed g4i7 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g4i7.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g4i7.res.toState s).getReg reg=((seed 4 7).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g4i8 := fixed 4 8
theorem read_4_8 : Read 4 8 := by
  intro s arg
  have st : Steps verifyImage ((seed 4 8).toState s 0x2064) 19 19 (g4i8.res.toState s) := computed g4i8 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g4i8.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g4i8.res.toState s).getReg reg=((seed 4 8).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g4i9 := fixed 4 9
theorem read_4_9 : Read 4 9 := by
  intro s arg
  have st : Steps verifyImage ((seed 4 9).toState s 0x2064) 12 12 (g4i9.res.toState s) := computed g4i9 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g4i9.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g4i9.res.toState s).getReg reg=((seed 4 9).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g4i10 := fixed 4 10
theorem read_4_10 : Read 4 10 := by
  intro s arg
  have st : Steps verifyImage ((seed 4 10).toState s 0x2064) 19 19 (g4i10.res.toState s) := computed g4i10 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g4i10.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g4i10.res.toState s).getReg reg=((seed 4 10).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g4i11 := fixed 4 11
theorem read_4_11 : Read 4 11 := by
  intro s arg
  have st : Steps verifyImage ((seed 4 11).toState s 0x2064) 12 12 (g4i11.res.toState s) := computed g4i11 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g4i11.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g4i11.res.toState s).getReg reg=((seed 4 11).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same

shrincs_block g4i12 := fixed 4 12
theorem read_4_12 : Read 4 12 := by
  intro s arg
  have st : Steps verifyImage ((seed 4 12).toState s 0x2064) 19 19 (g4i12.res.toState s) := computed g4i12 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g4i12.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g4i12.res.toState s).getReg reg=((seed 4 12).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g4i13 := fixed 4 13
theorem read_4_13 : Read 4 13 := by
  intro s arg
  have st : Steps verifyImage ((seed 4 13).toState s 0x2064) 12 12 (g4i13.res.toState s) := computed g4i13 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g4i13.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g4i13.res.toState s).getReg reg=((seed 4 13).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g4i14 := fixed 4 14
theorem read_4_14 : Read 4 14 := by
  intro s arg
  have st : Steps verifyImage ((seed 4 14).toState s 0x2064) 19 19 (g4i14.res.toState s) := computed g4i14 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g4i14.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g4i14.res.toState s).getReg reg=((seed 4 14).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g4i15 := fixed 4 15
theorem read_4_15 : Read 4 15 := by
  intro s arg
  have st : Steps verifyImage ((seed 4 15).toState s 0x2064) 12 12 (g4i15.res.toState s) := computed g4i15 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g4i15.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g4i15.res.toState s).getReg reg=((seed 4 15).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g4i16 := fixed 4 16
theorem read_4_16 : Read 4 16 := by
  intro s arg
  have st : Steps verifyImage ((seed 4 16).toState s 0x2064) 19 19 (g4i16.res.toState s) := computed g4i16 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,19,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g4i16.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g4i16.res.toState s).getReg reg=((seed 4 16).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
shrincs_block g4i17 := fixed 4 17
theorem read_4_17 : Read 4 17 := by
  intro s arg
  have st : Steps verifyImage ((seed 4 17).toState s 0x2064) 12 12 (g4i17.res.toState s) := computed g4i17 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,12,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g4i17.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g4i17.res.toState s).getReg reg=((seed 4 17).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same

shrincs_block g4i18 := fixed 4 18
theorem read_4_18 : Read 4 18 := by
  intro s arg
  have st : Steps verifyImage ((seed 4 18).toState s 0x2064) 18 18 (g4i18.res.toState s) := computed g4i18 s (by trivial)
  rw [seed_eq arg] at st
  refine ⟨_,18,st,by decide,rfl,?_,rfl,?_,fun _=>rfl⟩
  · simp only [Result.toState_getReg,g4i18.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval]
    rfl
  · intro reg hr
    have same : (g4i18.res.toState s).getReg reg=((seed 4 18).toState s 0x2064).getReg reg := by
      cases reg <;> first | rfl | exact (hr (by decide)).elim
    rw [seed_eq arg] at same;exact same
theorem group4 (i : Fin 19) : Read 4 i := by
  fin_cases i
  · exact read_4_0
  · exact read_4_1
  · exact read_4_2
  · exact read_4_3
  · exact read_4_4
  · exact read_4_5
  · exact read_4_6
  · exact read_4_7
  · exact read_4_8
  · exact read_4_9
  · exact read_4_10
  · exact read_4_11
  · exact read_4_12
  · exact read_4_13
  · exact read_4_14
  · exact read_4_15
  · exact read_4_16
  · exact read_4_17
  · exact read_4_18
#print axioms group4
end ShrincsGolfCandidate.Caps2833.WireDecodeReads
end

section

namespace ShrincsGolfCandidate.Caps2833.WireDecodeReads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
def count (g : Nat) := if g=4 then 19 else 18

theorem all_rows (g : Fin 5) (i : Fin (count g)) : Read g i := by
  fin_cases g
  · exact group0 i
  · exact group1 i
  · exact group2 i
  · exact group3 i
  · exact group4 i

theorem range (g : Fin 5) (i : Fin (count g)) :
    bitOffset g i<8*2833 ∧ bitOffset g i+pieceWidth g i≤8*2833 ∧ pieceWidth g i≤32 := by
  have gsmall:=g.isLt;have ismall:=i.isLt
  unfold bitOffset pieceWidth bits count at *
  by_cases last : g.val=4 <;> simp only [last,if_true,if_false] at * <;> omega

theorem observed (s : MachineState) (raw : Raw) (wire : wireAt s raw) (g : Fin 5) (i : Fin (count g)) :
    (merged s g i).truncate (pieceWidth g i)=raw.extractLsb' (bitOffset g i) (pieceWidth g i) := by
  obtain ⟨inside,fit,w32⟩:=range g i
  have H:=physical_slice s raw wire (bitOffset g i) (pieceWidth g i) inside fit (by omega)
  dsimp only at H
  unfold merged cross
  by_cases small : (bitOffset g i)%64+pieceWidth g i≤64
  · simp only [show ¬ 64 < (bitOffset g i)%64+pieceWidth g i by omega,decide_false,Bool.false_eq_true,if_false]
    simpa only [if_pos small] using H
  · simp only [show 64 < (bitOffset g i)%64+pieceWidth g i by omega,decide_true,if_true]
    rw [BitVec.or_comm];simpa only [if_neg small] using H

/-- Each of the 91 physical load paths extracts precisely the specified untrusted raw bits. -/
theorem physical_row (g : Fin 5) (i : Fin (count g)) (s : MachineState) (raw : Raw)
    (start : Input g i s) (wire : wireAt s raw) :
    ∃ (t : MachineState) (n : Nat), Steps verifyImage s n n t ∧ n≤20 ∧ t.pc=0x203c#64 ∧
      (t.getReg .x25).truncate (pieceWidth g i)=raw.extractLsb' (bitOffset g i) (pieceWidth g i) ∧
      t.getReg .x16=.ofNat 64 (pieceWidth g i) ∧ RegsPreserved [.x1,.x16,.x25,.x26,.x27] s t ∧
      ∀ a,t.getMem a=s.getMem a := by
  obtain ⟨t,n,run,bound,p,d,w,regs,frame⟩:=all_rows g i s start
  exact ⟨t,n,run,bound,p,(congrArg (BitVec.truncate _) d).trans (observed s raw wire g i),w,regs,frame⟩
#print axioms physical_row
end ShrincsGolfCandidate.Caps2833.WireDecodeReads
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WirePath
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
inductive Kind where | low | look | read | merge | high | more | two | shift | put
def block : Kind → Block
  | .low => ⟨8988#64,[0xfc030793#32,0x0067d49b#32,0x00349f13#32,0x050f3403#32,0x0307ff13#32,0x0302ff93#32,0x01f45433#32,0x020f0463#32]⟩
  | .look => ⟨9020#64,[0x00148493#32,0x01c49663#32]⟩
  | .read => ⟨9036#64,[0x00349493#32,0x0504b483#32]⟩
  | .merge => ⟨9044#64,[0x41e007bb#32,0x00f497b3#32,0x0087e433#32]⟩
  | .high => ⟨9056#64,[0x00853023#32,0x0063541b#32,0x00341793#32,0x0507b783#32,0x01f7dfb3#32,0xf87f66e3#32]⟩
  | .more => ⟨9080#64,[0x00140413#32,0xf7c418e3#32]⟩
  | .two => ⟨8940#64,[0x00341413#32,0x05043403#32]⟩
  | .shift => ⟨8948#64,[0x41e007bb#32,0x00f417b3#32,0x01f7efb3#32]⟩
  | .put => ⟨8960#64,[0x011ff7b3#32,0x00f53423#32,0x00052a23#32,0x01850513#32,0x07028293#32,0x07030313#32,0x07d50863#32]⟩
theorem kindAt (k : Kind) : CodeAt verifyImage (block k).pc (block k).code := by
  cases k
  · exact Verify.Code.codeAt 1223 (block .low).code (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1231 (block .look).code (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1235 (block .read).code (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1237 (block .merge).code (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1240 (block .high).code (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1246 (block .more).code (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1211 (block .two).code (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1213 (block .shift).code (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1216 (block .put).code (by decide) (by decide +kernel)
def base (i : Nat) := 0x1c0000+24*i
def kinds (i : Nat) : List Kind := [.low] ++ (if (112*i)%64=0 then [] else [.look,.read,.merge]) ++
  [.high] ++ (if (112*i)%64<17 then [] else [.more,.two,.shift]) ++ [.put]

def seed (i : Nat) : SymState := {SymState.init with regs:={RegFile.init with
  r5:=.c (.ofNat 64 (112*i)),r6:=.c (.ofNat 64 (112*i+64)),r7:=.c 17,r10:=.c (.ofNat 64 (base i)),
  r14:=.c 0xb60,r17:=.c 0xffffffffffff,r28:=.c 354,r29:=.c 0x1c1020}}
def path (i : Nat) := (kinds i).map block
def exitPc (i : Nat) : Word := if i+1=172 then 0x2388 else 0x231c
def fixed (i : Nat) : Option Result := do
  let c ← walk {} (exitPc i) (path i) (seed i)
  if c.guards.all WireRows.guardOK then some ⟨c.st,.c (exitPc i),.endOfCode,c.steps,c.cycles⟩ else none

theorem computed {i : Nat} {t : Result} (e : fixed i=some t) (s : MachineState) (obs : t.obligs s) :
    Steps verifyImage ((seed i).toState s 0x231c) t.steps t.cycles (t.toState s) := by
  unfold fixed at e
  cases h : walk {} (exitPc i) (path i) (seed i) with
  | none => rw [h] at e;cases e
  | some z =>
    rw [h] at e
    change (if z.guards.all WireRows.guardOK then some ⟨z.st,.c (exitPc i),.endOfCode,z.steps,z.cycles⟩ else none)=some t at e
    by_cases ok : z.guards.all WireRows.guardOK=true
    · simp only [ok,if_true,Option.some.injEq] at e;subst t
      have K (a : E×Word) (ha : a∈z.guards) := WireRows.guard_sound (List.all_eq_true.mp ok a ha) s
      have V {b : Block} (hb : b∈path i) : CodeAt verifyImage b.pc b.code := by
        obtain ⟨j,_,rfl⟩:=List.mem_map.mp hb;exact kindAt j
      exact (sound {} verifyImage s (exitPc i) _ _ _ h (fun _ m=>V m) ((Oblig.all_iff _ _).mp obs) K).1
    · rw [if_neg ok] at e;cases e

def Input (i : Nat) (s : MachineState) : Prop := s.pc=0x231c#64 ∧
  s.getReg .x5=.ofNat 64 (112*i) ∧ s.getReg .x6=.ofNat 64 (112*i+64) ∧ s.getReg .x7=17 ∧
  s.getReg .x10=.ofNat 64 (base i) ∧ s.getReg .x14=0xb60 ∧ s.getReg .x17=0xffffffffffff ∧
  s.getReg .x28=354 ∧ s.getReg .x29=0x1c1020

theorem seed_eq {s : MachineState} {i : Nat} (h : Input i s) : (seed i).toState s 0x231c=s := by
  obtain ⟨pc,a,b,c,d,e,f,g,h⟩:=h
  apply MachineState.ext' (a:=(seed i).toState s 0x231c) (b:=s) ?_ rfl rfl pc.symm rfl rfl rfl rfl
  funext reg
  cases reg <;> first | rfl | exact a.symm | exact b.symm | exact c.symm | exact d.symm | exact e.symm | exact f.symm | exact g.symm | exact h.symm

def clobbered : List Reg := [.x5,.x6,.x8,.x9,.x10,.x15,.x30,.x31]
end ShrincsGolfCandidate.Caps2833.WireLow
end

section
namespace ShrincsGolfCandidate.Caps2833.WireLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5Caps2833.Wire F5Caps2833.Wire.RV F5Caps2833.Wire.Radix
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option exponentiation.threshold 24000

def merged (s : MachineState) (p n : Nat) : Word :=
  let k:=p/64;let sh:=p%64
  let lo:=sourceWord s k >>> sh
  if sh+n≤64 then lo else (sourceWord s (k+1) <<< (64-sh)) ||| lo

theorem extracted {s : MachineState} {raw : Raw} (wire : wireAt s raw) (p n : Nat)
    (room : p<8*2833) (fits : p+n≤8*2833) (wn : n≤64) :
    (merged s p n).truncate n=raw.extractLsb' p n := by
  have H:=physical_slice s raw wire p n room fits wn
  dsimp only at H
  by_cases h : p%64+n≤64
  · simpa only [merged,if_pos h] using H
  · simpa only [merged,if_neg h,BitVec.or_comm (sourceWord s (p/64) >>> (p%64))] using H

theorem low112 (r : Bool) (raw : Raw) (i : Fin 172) :
    (assemble r (readPlane raw)).nodes i%nodeBase=(raw.extractLsb' (112*i.val) 112).toNat := by
  rw [node_low,digit_formula,volume_const,field_offset]
  change ((raw.toNat/1%2^(172*112))/((2^112)^i.val))%2^112=_
  rw [Nat.div_one,←pow_mul,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  have h:=i.isLt
  have split : 2^(172*112)=2^(112*i.val)*(2^112*2^(112*(171-i.val))) := by
    rw [←pow_add,←pow_add];congr 1;omega
  rw [split,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]

theorem words {s : MachineState} {raw : Raw} (wire : wireAt s raw) (r : Bool) (i : Fin 172) :
    (merged s (112*i.val) 64).toNat=(assemble r (readPlane raw)).nodes i%2^64 ∧
    ((merged s (112*i.val+64) 48).truncate 48).toNat=(assemble r (readPlane raw)).nodes i/2^64%2^48 := by
  let v:=(assemble r (readPlane raw)).nodes i
  have h:=i.isLt
  have E:=low112 r raw i
  change v%2^112=(raw.extractLsb' (112*i.val) 112).toNat at E
  have one:=extracted wire (112*i.val) 64 (by omega) (by omega) (by decide)
  have two:=extracted wire (112*i.val+64) 48 (by omega) (by omega) (by decide)
  have low : merged s (112*i.val) 64=raw.extractLsb' (112*i.val) 64 := by simpa using one
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] at E
  rw [low,two]
  simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  constructor
  · have eq:=congrArg (·%2^64) E
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 2^64∣2^112)] using eq.symm
  · have eq:=congrArg (·/2^64) E
    rw [show (2:Nat)^112=2^64*2^48 by decide,Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at eq
    simpa only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,pow_add,Nat.div_div_eq_div_mul] using eq.symm
#print axioms words
end ShrincsGolfCandidate.Caps2833.WireLow
end
