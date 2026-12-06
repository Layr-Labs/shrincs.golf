import ShrincsGolfCandidate.Caps2833.Signer.DivideMiddle
import ShrincsGolfCandidate.Caps2833.Verify.BootStable
import ShrincsGolfCandidate.Caps2833.Signer.HtControlBlocksA

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block ShrincsGolfCandidate.Caps2833.Verify
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev sp : Word := 0xdffb30#64
abbrev source : Word := sp+448
abbrev destination : Word := sp+416
def q (s : MachineState) : Query := qBlock1 (s.getMem source) (s.getMem (source+8))
  (s.getReg .x10) (s.getReg .x12) (s.getMem (source+32)) (s.getMem (source+40))
  (s.getReg .x11) (s.getMem (source+56))
abbrev pre (s : MachineState) := b24c0 s
abbrev first (s : MachineState) (a : BitVec 256) := b24e0 (writeHash (pre s) a)
abbrev post (s : MachineState) (a : BitVec 256) := b2500 (first s a)

private theorem pre_ok (s : MachineState) (stack : s.getReg .x2=sp) :
    b24c0Sym.res.obligs s := by
  simp [Result.obligs,b24c0Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stack] <;> decide

private theorem first_ok (s : MachineState) (stack : s.getReg .x2=sp) :
    b24e0Sym.res.obligs s := by
  simp [Result.obligs,b24e0Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stack] <;> decide

private theorem post_ok (s : MachineState) (stack : s.getReg .x2=sp) :
    b2500Sym.res.obligs s := by
  simp [Result.obligs,b2500Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stack] <;> decide

theorem form_query (s : MachineState) (stack : s.getReg .x2=sp) :
    hashInput (pre s)=q s := by
  apply hashInput_eq_qBlock1 (pre s) source
  · change s.getReg .x2+448=source;rw [stack]
  · rfl
  · decide
  · decide
  all_goals simp [pre,b24c0,b24c0Sym.res,Result.toState,SymState.toState_getMem,
    memEval,Addr.eval,E.eval,stack,source,sp]

theorem hash_valid (s : MachineState) (stack : s.getReg .x2=sp) :
    hashArgumentsValid (pre s)=true := by
  apply hashArgumentsValid_of (pre s) source destination 1
  · change s.getReg .x2+448=source;rw [stack]
  · rfl
  · change s.getReg .x2+416=destination;rw [stack]
  all_goals decide

theorem round_head (s : MachineState) (pc : s.pc=0x24c0#64) (stack : s.getReg .x2=sp) :
    Steps signImage s 7 7 (pre s) ∧ (pre s).pc=0x24dc#64 ∧
    (pre s).getReg .x5=0#64 ∧ hashArgumentsValid (pre s)=true ∧ hashInput (pre s)=q s :=
  ⟨b24c0_steps s pc (pre_ok s stack),rfl,rfl,hash_valid s stack,form_query s stack⟩

private theorem processed (u : MachineState) :
    let z := b2500 (b24e0 u)
    (z.getReg .x10,z.getReg .x12,z.getReg .x11) =
      (u.getMem (u.getReg .x2+416), (u.getMem (u.getReg .x2+424) <<< 15) >>> 15,
       rv64_remu (rv64_remu (u.getMem (u.getReg .x2+440)) (u.getReg .x21) * u.getReg .x7 +
         rv64_remu (u.getMem (u.getReg .x2+432)) (u.getReg .x21)) (u.getReg .x21)) := by rfl

theorem raw_tail (s : MachineState) (a : BitVec 256) (stack : s.getReg .x2=sp)
    (divisor : s.getReg .x21=36079#64) (res : s.getReg .x7=22193#64)
    :
    Steps signImage (writeHash (pre s) a) 15 27 (post s a) ∧
    (post s a).pc=(if s.getReg .x24 == 0#64 then 0x24b4#64 else 0x251c#64) ∧
    ((post s a).getReg .x10,(post s a).getReg .x12,(post s a).getReg .x11)=Projection.triple 49 a := by
  have sp0 : (writeHash (pre s) a).getReg .x2=sp := stack
  have sp1 : (first s a).getReg .x2=sp:=stack
  have e1 := b24e0_steps (writeHash (pre s) a) rfl (first_ok _ sp0)
  have e2 := b2500_steps (first s a) rfl (post_ok _ sp1)
  refine ⟨e1.trans e2,?_,?_⟩
  · rfl
  · obtain ⟨v0,v1,v2,v3⟩:=writeHash_getMem_words (pre s) a
    have output : (pre s).getReg .x12=destination:=by change s.getReg .x2+416=destination;rw [stack]
    rw [output] at v0 v1 v2 v3
    let u := writeHash (pre s) a
    change ((b2500 (b24e0 u)).getReg .x10,(b2500 (b24e0 u)).getReg .x12,(b2500 (b24e0 u)).getReg .x11)=_
    rw [processed u]
    have hs : u.getReg .x2=sp:=stack
    have hd : u.getReg .x21=36079#64:=divisor
    have hr : u.getReg .x7=22193#64:=res
    rw [hs,hd,hr]
    change (u.getMem destination,(u.getMem (destination+8) <<< 15) >>> 15,
      rv64_remu (rv64_remu (u.getMem (destination+24)) 36079#64 * 22193#64+
        rv64_remu (u.getMem (destination+16)) 36079#64) 36079#64)=_
    rw [show u.getMem destination=_ from v0,show u.getMem (destination+8)=_ from v1,
      show u.getMem (destination+16)=_ from v2,show u.getMem (destination+24)=_ from v3,BitVec.add_comm]
    rfl

theorem round_tail (s : MachineState) (a : BitVec 256) (stack : s.getReg .x2=sp)
    (divisor : s.getReg .x21=36079#64) (res : s.getReg .x7=22193#64)
    (nocapture : s.getReg .x24=0#64) :
    Steps signImage (writeHash (pre s) a) 15 27 (post s a) ∧
    (post s a).pc=0x24b4#64 ∧
    ((post s a).getReg .x10,(post s a).getReg .x12,(post s a).getReg .x11)=Projection.triple 49 a := by
  obtain ⟨steps,pc,node⟩:=raw_tail s a stack divisor res
  exact ⟨steps,by simpa [nocapture] using pc,node⟩

#print axioms round_head
#print axioms round_tail
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests ShrincsGolfCandidate.Caps2833.Verify
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def tap (chain digit : Nat) : Word := .ofNat 64 (0x30000+24*(70*chain+digit))

theorem tap_span (ch d : Nat) (hc : ch<23) (hd : d<70) :
    ∀ k : Fin 3, accessValid (tap ch d+BitVec.ofNat 64 (8*k.val)) 8=true ∧
      (tap ch d+BitVec.ofNat 64 (8*k.val)).toNat<sp.toNat := by
  intro k
  have hk:=k.isLt
  have flat : (tap ch d+BitVec.ofNat 64 (8*k.val)).toNat=0x30000+24*(70*ch+d)+8*k.val := by
    simp only [tap,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  simp [accessValid,rangeValid,flat,sp,MEMORY_BYTES];omega

def capture (s : MachineState) (a : BitVec 256) := b251c (post s a)

theorem capture_step (s : MachineState) (p : s.pc=0x251c#64) (ch d : Nat) (hc : ch<23) (hd : d<70)
    (ptr : s.getReg .x26=tap ch d+16#64) :
    let t:=b251c s
    Steps signImage s 4 4 t ∧ t.pc=0x24b4#64 ∧
    t.getMem (tap ch d)=s.getReg .x10 ∧ t.getMem (tap ch d+8)=s.getReg .x12 ∧
    t.getMem (tap ch d+16)=s.getReg .x11 ∧
    (∀ x,x≠tap ch d→x≠tap ch d+8→x≠tap ch d+16→ t.getMem x=s.getMem x) ∧
    (∀ r,t.getReg r=s.getReg r) := by
  have n0 : s.getReg .x26+0xfffffffffffffff0#64=tap ch d := by rw [ptr,BitVec.add_assoc,show (16#64+0xfffffffffffffff0#64)=0#64 from rfl,BitVec.add_zero]
  have n8 : s.getReg .x26+0xfffffffffffffff8#64=tap ch d+8#64 := by rw [ptr,BitVec.add_assoc];rfl
  have good:=tap_span ch d hc hd
  have a0 : accessValid (tap ch d) 8=true := by simpa using (good 0).1
  have a1 : accessValid (tap ch d+8#64) 8=true := (good 1).1
  have a2 : accessValid (tap ch d+16#64) 8=true := (good 2).1
  refine ⟨b251c_steps s p ?_,rfl,?_,?_,?_,?_,?_⟩
  · simp [Result.obligs,b251cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,n0,n8,ptr,a0,a1,a2,BitVec.add_assoc]
  · simp [b251c,Result.toState_getMem,b251cSym.res,memEval,Addr.eval,E.eval,n0,n8,ptr,BitVec.add_assoc]
  · simp [b251c,Result.toState_getMem,b251cSym.res,memEval,Addr.eval,E.eval,n0,n8,ptr,BitVec.add_assoc]
  · simp [b251c,Result.toState_getMem,b251cSym.res,memEval,Addr.eval,E.eval,n0,n8,ptr,BitVec.add_assoc]
  · intro x h0 h8 h16
    change x≠tap ch d+8#64 at h8
    change x≠tap ch d+16#64 at h16
    simp [b251c,Result.toState_getMem,b251cSym.res,memEval,Addr.eval,E.eval,ptr,BitVec.add_assoc,h0,h8,h16]
  · intro r;cases r <;> rfl

/-- The extra capture path stores the freshly projected node without issuing any additional query. -/
theorem round_capture (s : MachineState) (pc : s.pc=0x24c0#64) (stack : s.getReg .x2=sp)
    (divisor : s.getReg .x21=36079#64) (radix : s.getReg .x7=22193#64)
    (enabled : s.getReg .x24≠0#64) (ch d : Nat) (hc : ch<23) (hd : d<70)
    (ptr : s.getReg .x26=tap ch d+16#64) :
    SimRun signImage s (qQuery (q s)) 27 (fun t ans c=>
      t=capture s ans ∧ t.pc=0x24b4#64 ∧
      (t.getMem (tap ch d),t.getMem (tap ch d+8),t.getMem (tap ch d+16))=Projection.triple 49 ans ∧
      c=⟨27,168,1,1⟩) := by
  obtain ⟨st,hpc,flag,valid,query⟩:=round_head s pc stack
  have oracle:=SimRun.steps_then st (SimRun.of_hash (b24dc_fetch _ hpc) flag valid query)
  apply oracle.then_steps_var (M:=19)
  rintro t ans c ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  obtain ⟨tail,atBranch,triple⟩:= raw_tail s ans stack divisor radix
  have pc' : (post s ans).pc=0x251c#64 := by simpa [enabled] using atBranch
  have ptr' : (post s ans).getReg .x26=tap ch d+16#64:=ptr
  obtain ⟨copied,next,lo,hi,q',_,_⟩:=capture_step _ pc' ch d hc hd ptr'
  refine ⟨19,31,capture s ans,by decide,tail.trans copied,rfl,next,?_,rfl⟩
  change ((b251c _).getMem _,(b251c _).getMem _,(b251c _).getMem _) = _
  rw [lo,hi,q']
  exact triple

#print axioms capture_step
#print axioms round_capture
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- The nonzero mask is created by the RV comparison of the selected and actual leaf indices. -/
theorem selected_pointer (s : MachineState) (ch : Nat) (ctr:s.getReg .x30=.ofNat 64 ch)
    (scale:s.getReg .x15=1680#64) (enabled:s.getReg .x19=0xffffffffffffffff#64) :
    (b2454 s).getReg .x24=tap ch 0 := by
  change (s.getReg .x19 &&& ((s.getReg .x30+117#64)*s.getReg .x15+48#64))=_
  rw [ctr,scale,enabled,show 0xffffffffffffffff#64 = BitVec.allOnes 64 from rfl,BitVec.allOnes_and]
  rw [show 117#64=BitVec.ofNat 64 117 from rfl,show 1680#64=BitVec.ofNat 64 1680 from rfl,
    show 48#64=BitVec.ofNat 64 48 from rfl,←BitVec.ofNat_add,←BitVec.ofNat_mul,←BitVec.ofNat_add]
  unfold tap;apply congrArg (BitVec.ofNat 64);omega

/-- The initial chain node is written even when its cap is zero. -/
theorem seed_write (s : MachineState) (pc:s.pc=0x2490#64) (ch : Nat) (hch:ch<23) (addr:s.getReg .x24=tap ch 0) :
    Steps signImage s 3 3 (b2490 s) ∧ (b2490 s).pc=0x249c#64 ∧
    ((b2490 s).getMem (tap ch 0),(b2490 s).getMem (tap ch 0+8),(b2490 s).getMem (tap ch 0+16))=
      (s.getReg .x10,s.getReg .x12,s.getReg .x11) ∧
    (∀ x,x≠tap ch 0→x≠tap ch 0+8→x≠tap ch 0+16→(b2490 s).getMem x=s.getMem x) ∧
    (∀r,(b2490 s).getReg r=s.getReg r) := by
  have g:=tap_span ch 0 hch (by decide)
  have w0:accessValid (tap ch 0) 8=true:=by simpa using (g 0).1
  have w1:accessValid (tap ch 0+8#64) 8=true:=(g 1).1
  have w2:accessValid (tap ch 0+16#64) 8=true:=(g 2).1
  have diff (x : Word) : x≠x+8 ∧ x≠x+16 ∧ x+8≠x+16 := by
    constructor
    · intro h;have eq:=congrArg (·-x) h;simp at eq
    · constructor <;> intro h <;> have eq:=congrArg (·-x) h <;> simp at eq
  obtain ⟨a,b,c⟩:=diff (tap ch 0)
  refine ⟨b2490_steps s pc ?_,rfl,?_,?_,fun r=>by cases r <;>rfl⟩
  · simp [Result.obligs,b2490Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr,w0,w1,w2]
  · simp [b2490,Result.toState_getMem,b2490Sym.res,memEval,Addr.eval,E.eval,addr,a,b,c,a.symm,b.symm,c.symm]
  · intro x x0 x1 x2
    change x≠tap ch 0+8#64 at x1
    change x≠tap ch 0+16#64 at x2
    simp [b2490,Result.toState_getMem,b2490Sym.res,memEval,Addr.eval,E.eval,addr,x0,x1,x2]

#print axioms selected_pointer
#print axioms seed_write
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open SignLeaf.Chain
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev dest (k : Nat) : Word := .ofNat 64 (0x11000+24*k)
abbrev digits (ch : Nat) : Word := .ofNat 64 (0xdffe70+232+ch)

def readArgs (s : MachineState) (ch d : Nat) := s.getReg .x11=digits ch ∧ s.getByte (digits ch)=BitVec.ofNat 8 d

theorem read (s : MachineState) (pc:s.pc=0x1d44#64) (ch : Fin 23) (d : Fin 70) (input:readArgs s ch d) :
    Steps signImage s 1 1 (b1d44 s) ∧ (b1d44 s).pc=0x1d48#64 ∧
    (b1d44 s).getReg .x14=BitVec.ofNat 64 d.val ∧ ∀x,(b1d44 s).getMem x=s.getMem x := by
  obtain ⟨index,value⟩:=input
  have range:=ch.isLt
  have valid:accessValid (digits ch) 1=true := by simp [digits,accessValid,rangeValid,MEMORY_BYTES];omega
  refine ⟨b1d44_steps s pc (by rw [index,show signExtend12 0#12=0#64 from rfl,BitVec.add_zero];exact valid),?_,?_,fun _=>rfl⟩
  · change s.pc+4=_;rw [pc];rfl
  · change (LoadKind.read s (s.getReg .x11+signExtend12 0#12) .bu)=_
    rw [index,show signExtend12 0#12=0#64 from rfl,BitVec.add_zero]
    change (s.getByte (digits ch)).zeroExtend 64=_
    rw [value]
    apply BitVec.eq_of_toNat_eq
    have bound:=d.isLt
    simp [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega

/-- Addresses used by all 86 chronological WOTS outputs, with distinct private path, digit and packet arenas. -/
theorem spans (ch : Fin 23) (d : Fin 70) (k : Fin 86) (off : Fin 3) :
    accessValid (tap ch d+BitVec.ofNat 64 (8*off.val)) 8=true ∧
    accessValid (dest k+BitVec.ofNat 64 (8*off.val)) 8=true ∧
    (dest k+BitVec.ofNat 64 (8*off.val)).toNat<0x20000 := by
  have hc:=ch.isLt;have hd:=d.isLt;have hk:=k.isLt;have ho:=off.isLt
  have val:(dest k+BitVec.ofNat 64 (8*off.val)).toNat=0x11000+24*k.val+8*off.val:=by
    simp only [dest,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  exact ⟨(tap_span ch d hc hd off).1,by simp [accessValid,rangeValid,val,MEMORY_BYTES];omega,by rw [val];omega⟩

#print axioms read
#print axioms spans
end ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open SignLeaf.Chain
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
private theorem up (n : Nat) : BitVec.ofNat 64 n+1#64=BitVec.ofNat 64 (n+1) := by
  rw [show 1#64=BitVec.ofNat 64 1 from rfl,←BitVec.ofNat_add]
private theorem inc_digits (ch : Nat) : digits ch+1#64=digits (ch+1):=by
  unfold digits;rw [up];apply congrArg (BitVec.ofNat 64);omega
private theorem inc_tap (ch : Nat) : tap ch 0+1680#64=tap (ch+1) 0:=by
  unfold tap;rw [show 1680#64=BitVec.ofNat 64 1680 from rfl,←BitVec.ofNat_add]
  apply congrArg (BitVec.ofNat 64);omega
private theorem inj (a b : Nat) (sa:a≤23) (sb:b≤23) : digits a=digits b ↔ a=b := by
  constructor
  · intro eq;have t:=congrArg BitVec.toNat eq;simp only [digits,BitVec.toNat_ofNat] at t;omega
  · rintro rfl;rfl

theorem advance (s : MachineState) (pc:s.pc=0x1d78#64) (ch stop k : Nat) (active:ch<stop) (lim:stop≤23)
    (idx:s.getReg .x10=BitVec.ofNat 64 k) (p:s.getReg .x11=digits ch) (endp:s.getReg .x12=digits stop)
    (src:s.getReg .x13=tap ch 0) :
    Steps signImage s 4 4 (b1d78 s) ∧
    (b1d78 s).pc=(if ch+1=stop then 0x1d88#64 else 0x1d44#64) ∧
    (b1d78 s).getReg .x10=BitVec.ofNat 64 (k+1) ∧ (b1d78 s).getReg .x11=digits (ch+1) ∧
    (b1d78 s).getReg .x13=tap (ch+1) 0 ∧ RegsPreserved [.x10,.x11,.x13] s (b1d78 s) ∧
    (∀x,(b1d78 s).getMem x=s.getMem x) := by
  have j:(b1d78 s).getReg .x10=BitVec.ofNat 64 (k+1):=by change s.getReg .x10+1#64=_;rw [idx,up]
  have i:s.getReg .x11+1#64=digits (ch+1):=(congrArg (·+1#64) p).trans (inc_digits ch)
  have t:s.getReg .x13+1680#64=tap (ch+1) 0:=(congrArg (·+1680#64) src).trans (inc_tap ch)
  refine ⟨b1d78_steps s pc (by trivial),?_,j,i,t,SymState.regsPreserved (st:=b1d78Sym.res.st) (by decide +kernel) _ _,fun _=>rfl⟩
  change (if (s.getReg .x11+1#64) != s.getReg .x12 then 0x1d44#64 else 0x1d88#64)=_
  rw [i,endp];by_cases eq:ch+1=stop
  · simp [eq]
  · have ne:=mt (inj (ch+1) stop (by omega) lim).1 eq
    simp [eq,ne]

#print axioms advance
end ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 SignLeaf.Chain
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
abbrev atOut (k : Nat) (i : Fin 3) : Word := dest k+BitVec.ofNat 64 (8*i.val)
def range (k n : Nat) (x : Word) : Prop := ∃j,j<n ∧ ∃i:Fin 3,x=atOut (k+j) i

theorem outVal (k : Nat) (i : Fin 3) (sm:k<86) : (atOut k i).toNat=69632+24*k+8*i.val := by
  have si:=i.isLt
  simp only [atOut,dest,BitVec.toNat_add,BitVec.toNat_ofNat];omega

theorem splitRange (k n : Nat) (x : Word) : range k (n+1) x ↔ (∃i:Fin 3,x=atOut k i) ∨ range (k+1) n x := by
  constructor
  · rintro ⟨j,hj,m,h⟩;cases j with
    | zero=>exact .inl ⟨m,by simpa using h⟩
    | succ j=>exact .inr ⟨j,by omega,m,by simpa only [show k+1+j=k+(j+1) by omega] using h⟩
  · rintro (⟨m,h⟩|⟨j,hj,m,h⟩)
    · exact ⟨0,by omega,m,by simpa using h⟩
    · exact ⟨j+1,by omega,m,by simpa only [show k+(j+1)=k+1+j by omega] using h⟩

theorem separate (k n : Nat) (sm:k+1+n≤86) (i : Fin 3) : ¬range (k+1) n (atOut k i) := by
  rintro ⟨j,hj,m,h⟩
  have e:=congrArg BitVec.toNat h
  rw [outVal _ _ (by omega),outVal _ _ (by omega)] at e
  have si:=i.isLt;have sm:=m.isLt;omega

theorem high_out (k n : Nat) (sm:k+n≤86) (x : Word) (hi:0x20000≤x.toNat) : ¬range k n x := by
  rintro ⟨j,hj,i,rfl⟩
  rw [outVal _ _ (by omega)] at hi
  have si:=i.isLt;omega

theorem digit_high (j : Fin 23) : 0x20000≤(alignToDword (digits j)).toNat := by
  have sm:=j.isLt
  rw [alignToDword_toNat]
  simp only [digits,BitVec.toNat_ofNat];omega

theorem path_high (ch : Fin 23) (d : Fin 70) (i : Fin 3) :
    0x20000≤(tap ch d+BitVec.ofNat 64 (8*i.val)).toNat := by
  have hc:=ch.isLt;have hd:=d.isLt;have hi:=i.isLt
  have val:(tap ch d+BitVec.ofNat 64 (8*i.val)).toNat=0x30000+24*(70*ch.val+d.val)+8*i.val:=by
    simp only [tap,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  rw [val];omega
#check separate
end ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block ShrincsGolfCandidate.Caps2833.Verify
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev advance (s : MachineState) (a : BitVec 256) := b24b4 (post s a)
def clobbered : List Reg := [.x5,.x10,.x11,.x12,.x25,.x26,.x27]

theorem round_run (s : MachineState) (start : s.pc=0x24c0#64) (stack : s.getReg .x2=sp)
    (divisor : s.getReg .x21=36079#64) (res : s.getReg .x7=22193#64)
    (nocapture : s.getReg .x24=0#64) :
    SimRun signImage s (qQuery (q s)) 26 (fun t a c=>t=advance s a ∧ c=⟨26,167,1,1⟩) := by
  obtain ⟨step,pc,flag,valid,query⟩:=round_head s start stack
  have oracle:=SimRun.of_hash (b24dc_fetch _ pc) flag valid query
  have prehash:=SimRun.steps_then step oracle
  apply prehash.then_steps_var (M:=18)
  intro t a c hc _
  obtain ⟨c',⟨rfl,rfl⟩,_,rfl⟩:=hc
  obtain ⟨tail,ret,_⟩:=round_tail s a stack divisor res nocapture
  have branch:=b24b4_steps (post s a) ret (by trivial)
  exact ⟨18,30,advance s a,by decide,tail.trans branch,rfl,rfl⟩


private theorem keep94 (s : MachineState) : RegsPreserved clobbered s (b24c0 s) :=
  SymState.regsPreserved (st:=b24c0Sym.res.st) (by decide +kernel) _ _
private theorem keepb4 (s : MachineState) : RegsPreserved clobbered s (b24e0 s) :=
  SymState.regsPreserved (st:=b24e0Sym.res.st) (by decide +kernel) _ _
private theorem keepd4 (s : MachineState) : RegsPreserved clobbered s (b2500 s) :=
  SymState.regsPreserved (st:=b2500Sym.res.st) (by decide +kernel) _ _
private theorem keep88 (s : MachineState) : RegsPreserved [.x25,.x26] s (b24b4 s) :=
  SymState.regsPreserved (st:=b24b4Sym.res.st) (by decide +kernel) _ _

theorem advance_registers (s : MachineState) (a : BitVec 256) (r : Reg) (stable : r∉clobbered) :
    (advance s a).getReg r = s.getReg r := by
  have b : r∉[Reg.x25,.x26] := by simp [clobbered] at stable ⊢;tauto
  exact (keep88 _ r b).trans ((keepd4 _ _ stable).trans ((keepb4 _ _ stable).trans
    ((writeHash_regsPreserved clobbered _ _ _ stable).trans (keep94 _ _ stable))))

theorem advance_node (s : MachineState) (a : BitVec 256) (stack : s.getReg .x2=sp)
    (divisor : s.getReg .x21=36079#64) (res : s.getReg .x7=22193#64)
    (nocapture : s.getReg .x24=0#64) :
    ((advance s a).getReg .x10,(advance s a).getReg .x12,(advance s a).getReg .x11)=Projection.triple 49 a := by
  unfold advance
  rw [keep88 _ .x10 (by decide),keep88 _ .x12 (by decide),keep88 _ .x11 (by decide)]
  exact (round_tail s a stack divisor res nocapture).2.2

private theorem dec_count (t : MachineState) :
    (b24b4 t).getReg .x25=t.getReg .x25-1 ∧
    (b24b4 t).pc=(if t.getReg .x25-1=0#64 then 0x23c0#64 else 0x24c0#64) := by
  have ar (x : Word) : x+0xffffffffffffffff#64=x-1:=by rw [BitVec.sub_eq_add_neg];rfl
  constructor
  · exact ar _
  · simp only [b24b4,Result.toState_pc,b24b4Sym.res,E.eval,CmpOp.eval,BinOp.eval,beq_iff_eq,ar]

theorem advance_count (s : MachineState) (a : BitVec 256) :
    (advance s a).getReg .x25=s.getReg .x25-1 ∧
    (advance s a).pc=(if s.getReg .x25-1=0#64 then 0x23c0#64 else 0x24c0#64) := by
  have n94 (t : MachineState) : (b24c0 t).getReg .x25=t.getReg .x25:=rfl
  have nb4 (t : MachineState) : (b24e0 t).getReg .x25=t.getReg .x25:=rfl
  have nd4 (t : MachineState) : (b2500 t).getReg .x25=t.getReg .x25:=rfl
  simpa only [post,first,pre,nd4,nb4,writeHash_getReg,n94] using dec_count (post s a)

private theorem post_mem (t : MachineState) (a : Word) :
    (b24b4 (b2500 (b24e0 t))).getMem a =
      if a=t.getReg .x2+448 then t.getMem (t.getReg .x2+448)+t.getReg .x22 else t.getMem a := by
  change (if a=(t.getReg .x2+448#64) then t.getMem (t.getReg .x2+448#64)+t.getReg .x22 else t.getMem a)=_
  rfl

private theorem pre_mem (s : MachineState) (a : Word) :
    (pre s).getMem a=(if a=s.getReg .x2+496 then s.getReg .x11 else
      if a=s.getReg .x2+472 then s.getReg .x12 else
      if a=s.getReg .x2+464 then s.getReg .x10 else s.getMem a) := by
  simp only [pre,b24c0,Result.toState_getMem,b24c0Sym.res,memEval,Addr.eval,E.eval]
  rfl

theorem advance_untouched (s : MachineState) (ans : BitVec 256) (stack : s.getReg .x2=sp) (a : Word)
    (n0 : a≠destination) (n1 : a≠destination+8) (n2 : a≠destination+16) (n3 : a≠destination+24)
    (n4 : a≠source) (n5 : a≠sp+464) (n6 : a≠sp+472) (n7 : a≠sp+496) :
    (advance s ans).getMem a=s.getMem a := by
  have d0 : (pre s).getReg .x12=destination:=by change s.getReg .x2+416=destination;rw [stack]
  let u:=writeHash (pre s) ans
  have sp0:u.getReg .x2=sp:=(writeHash_getReg _ _ _).trans (keep94 _ .x2 (by decide) |>.trans stack)
  change (b24b4 (b2500 (b24e0 u))).getMem a=_
  rw [post_mem,sp0,show sp+448=source from rfl,if_neg n4]
  change (writeHash (pre s) ans).getMem a=_
  rw [writeHash_getMem_ne _ _ _ (d0 ▸ n0) (d0 ▸ n1) (d0 ▸ n2) (d0 ▸ n3),
    pre_mem,stack,if_neg n7,if_neg n6,if_neg n5]

theorem advance_frame (s : MachineState) (ans : BitVec 256) (stack : s.getReg .x2=sp) (a : Word)
    (outside : a.toNat<destination.toNat ∨ source.toNat+64≤a.toNat) :
    (advance s ans).getMem a=s.getMem a := by
  apply advance_untouched s ans stack a <;> rintro rfl <;> exact absurd outside (by decide)

theorem advance_header (s : MachineState) (ans : BitVec 256) (stack : s.getReg .x2=sp)
    (stride : s.getReg .x22=0x100000000#64) :
    (advance s ans).getMem source=s.getMem source+0x100000000#64 := by
  let u:=writeHash (pre s) ans
  have sp0:u.getReg .x2=sp:=(writeHash_getReg _ _ _).trans (keep94 _ .x2 (by decide) |>.trans stack)
  have st:u.getReg .x22=0x100000000#64:=(writeHash_getReg _ _ _).trans (keep94 _ .x22 (by decide) |>.trans stride)
  have dest : (pre s).getReg .x12=destination:=by change s.getReg .x2+416=destination;rw [stack]
  change (b24b4 (b2500 (b24e0 u))).getMem source=_
  rw [post_mem,sp0,st,show sp+448=source from rfl,if_pos rfl]
  change (writeHash (pre s) ans).getMem source+_=_
  rw [writeHash_getMem_ne _ _ _ (by rw [dest];decide) (by rw [dest];decide) (by rw [dest];decide) (by rw [dest];decide),
      pre_mem,stack,if_neg (by decide),if_neg (by decide),if_neg (by decide)]

#print axioms round_run
#print axioms advance_frame
#print axioms advance_header
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests ShrincsGolfCandidate.Caps2833.Verify
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev savedAdvance (s : MachineState) (a : BitVec 256) := b24b4 (capture s a)

private theorem compared_regs (t : MachineState) (r : Reg) :
    (b24b4 (b251c t)).getReg r=(b24b4 t).getReg r := by
  cases r <;> rfl

theorem saved_regs (s : MachineState) (a : BitVec 256) (r : Reg) :
    (savedAdvance s a).getReg r=(advance s a).getReg r := compared_regs (post s a) r

private theorem compared_branch (t : MachineState) : (b24b4 (b251c t)).pc=(b24b4 t).pc := rfl
theorem saved_pc (s : MachineState) (a : BitVec 256) :
    (savedAdvance s a).pc=(advance s a).pc := compared_branch (post s a)
private theorem post_pointer (s : MachineState) (a : BitVec 256) : (post s a).getReg .x26=s.getReg .x26 := by
  have p0 (t : MachineState) : (b24c0 t).getReg .x26=t.getReg .x26 := rfl
  have p1 (t : MachineState) : (b24e0 t).getReg .x26=t.getReg .x26 := rfl
  have p2 (t : MachineState) : (b2500 t).getReg .x26=t.getReg .x26 := rfl
  simp only [post,first,pre,p0,p1,p2,writeHash_getReg]

private theorem last_mem (t : MachineState) (x : Word) : (b24b4 t).getMem x=t.getMem x := rfl

theorem saved_pointer (s : MachineState) (a : BitVec 256) (ch d : Nat)
    (ptr : s.getReg .x26=tap ch d+16#64) :
    (savedAdvance s a).getReg .x26=tap ch (d+1)+16#64 := by
  have step (t : MachineState) : (b24b4 (b251c t)).getReg .x26=t.getReg .x26+24#64:=rfl
  change (b24b4 (b251c (post s a))).getReg .x26 = _
  rw [step]
  rw [post_pointer]
  rw [ptr]
  simp only [tap,show 16#64=BitVec.ofNat 64 16 from rfl,show 24#64=BitVec.ofNat 64 24 from rfl,←BitVec.ofNat_add]
  congr 1 <;> omega

theorem saved_outside (s : MachineState) (a : BitVec 256) (ch d : Nat)
    (hc : ch<23) (hd : d<70) (ptr : s.getReg .x26=tap ch d+16#64)
    (enabled : s.getReg .x24≠0#64)
    (stack : s.getReg .x2=sp) (divisor : s.getReg .x21=36079#64) (radix : s.getReg .x7=22193#64)
    (x : Word) (h0 : x≠tap ch d) (h8 : x≠tap ch d+8) (h16 : x≠tap ch d+16) :
    (savedAdvance s a).getMem x=(advance s a).getMem x := by
  let t:=post s a
  have p := (raw_tail s a stack divisor radix).2.1
  have pc : t.pc=0x251c#64 := by simpa only [beq_iff_eq,if_neg enabled] using p
  have xp : t.getReg .x26=tap ch d+16#64 := (post_pointer s a).trans ptr
  have h := (capture_step t pc ch d hc hd xp).2.2.2.2.2.1 x h0 h8 h16
  change (b24b4 (b251c t)).getMem x=(b24b4 t).getMem x
  rw [last_mem,last_mem]
  exact h

theorem saved_chain_round (s : MachineState) (p : s.pc=0x24c0#64) (stack : s.getReg .x2=sp)
    (divisor : s.getReg .x21=36079#64) (radix : s.getReg .x7=22193#64)
    (enabled : s.getReg .x24≠0#64) (ch d : Nat) (hc : ch<23) (hd : d<70)
    (ptr : s.getReg .x26=tap ch d+16#64) :
    SimRun signImage s (qQuery (q s)) 30 (fun t ans c=>t=savedAdvance s ans ∧
      (t.getMem (tap ch d),t.getMem (tap ch d+8),t.getMem (tap ch d+16))=Projection.triple 49 ans ∧
      c=⟨30,171,1,1⟩) := by
  have hr:=round_capture s p stack divisor radix enabled ch d hc hd ptr
  apply hr.then_steps_var (M:=3)
  rintro t a c ⟨id,cur,mem,cost⟩ _
  refine ⟨3,3,b24b4 t,by decide,b24b4_steps t cur (by trivial),congrArg b24b4 id,?_,?_⟩
  · rw [last_mem,last_mem,last_mem]
    exact mem
  · subst c;rfl

#print axioms saved_pointer
#print axioms saved_outside
#print axioms saved_chain_round
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
end
