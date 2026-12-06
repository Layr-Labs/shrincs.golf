import ShrincsGolfCandidate.Caps2833.WireEntryArithmetic
import ShrincsGolfCandidate.Caps2833.WireLimb
import ShrincsGolfCandidate.Caps2833.WirePackGroupsInvoke
import ShrincsGolfCandidate.Caps2833.WireReadFinish
import ShrincsGolfCandidate.Caps2833.WirePackStartNodes
import ShrincsGolfCandidate.Caps2833.Verify.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.WirePackSaltWrites
import ShrincsGolfCandidate.Caps2833.WireRouteRow10
import ShrincsGolfCandidate.Caps2833.WireDecodeFrame

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WirePass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV F5Caps2833.Wire.Pass
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem pass (b : Nat) (align : b%8=0) (lo : 4≤b) (bound : b<0xf00000) (xs : Nat→Nat) :
    ∀ n≤18, ∀ (s : MachineState) (c : Nat), c<R →
      s.pc=(if n=0 then 0x1e94#64 else 0x1e68#64) →
      s.getReg .x11=BitVec.ofNat 64 c → s.getReg .x12=BitVec.ofNat 64 (4*n) →
      s.getReg .x13=BitVec.ofNat 64 PacketModel.magic → s.getReg .x14=BitVec.ofNat 64 (b-4) →
      s.getReg .x15=BitVec.ofInt 64 (-36079) →
      (∀ j < n,(s.getWord32 (addr b j)).toNat=xs j) →
      ∃ t, Steps verifyImage s (11*n) (17*n) t ∧ t.pc=0x1e94#64 ∧
        (t.getReg .x11).toNat=fold xs n c ∧ RegsPreserved clobs s t ∧ MemEqOutside [(b,b+72)] s t := by
  intro n
  induction n with
  | zero =>
    intro _ s c hc pc h11 _ _ _ _ _
    simp only [if_pos rfl] at pc
    refine ⟨s,Steps.refl _,pc,?_,RegsPreserved.refl _ _,MemEqOutside.refl _ _⟩
    exact (congrArg BitVec.toNat h11).trans (carry_nat c hc)
  | succ n ih =>
    intro hn s c hc pc h11 h12 h13 h14 h15 hxs
    simp only [Nat.succ_ne_zero,if_false] at pc
    have Hn : n<18 := hn
    have small : n<20 := Hn.trans (by decide)
    have hw : (s.getReg .x11).toNat=c := (congrArg BitVec.toNat h11).trans (carry_nat c hc)
    have ad : s.getReg .x14+s.getReg .x12=addr b n := by
      rw [h14,h12];exact add_pointer b n lo
    have hv : accessValid (s.getReg .x14+s.getReg .x12) 4=true := by
      rw [ad];exact scratch_valid b n align bound small
    obtain ⟨u,st,up,uc,_,cnt,mem,regs⟩ :=
      WireLimb.run WireLimb.actual s pc (by rw [hw];exact hc) h13 h15 hv
    let d := (c*B+xs n)%R
    have ud : (u.getReg .x11).toNat=d := by rw [uc,ad,hxs n (Nat.lt_succ_self _),hw]
    have dc : d<R := Nat.mod_lt _ (by decide)
    have un : u.getReg .x12=BitVec.ofNat 64 (4*n) := by
      rw [cnt,h12];exact previous_count n
    have sc := WireSaltStart.limbBranch_closed u (by exact up)
    let w := WireSaltStart.limbBranchState u
    have wpc := branch_pc u n Hn un
    have wmem (a : Word) : w.getMem a=(s.setWord32 (addr b n)
        (BitVec.ofNat 32 ((c*B+xs n)/R))).getMem a := by
      rw [branch_mem,mem,hw,ad,hxs n (Nat.lt_succ_self _)]
    have wb (j : Nat) (hj : j<n) : (w.getWord32 (addr b j)).toNat=xs j := by
      have same := scratch_other b n j align bound small (hj.trans small) (Ne.symm (Nat.ne_of_lt hj)) s (BitVec.ofNat 32 ((c*B+xs n)/R))
      exact (congrArg BitVec.toNat ((getWord32_congr _ _ wmem _).trans same)).trans (hxs j (Nat.lt_trans hj (Nat.lt_succ_self _)))
    have wreg (r : Reg) (hr : r∉clobs) : w.getReg r=s.getReg r := (branch_reg u r).trans (regs r hr)
    have frame : MemEqOutside [(b,b+72)] s w := by
      intro a ha;rw [wmem];exact one_store_frame b n align bound Hn s _ a ha
    have wd : w.getReg .x11=.ofNat 64 d := by
      rw [branch_reg];apply BitVec.eq_of_toNat_eq;exact ud.trans (carry_nat d dc).symm
    obtain ⟨t,run,tp,tc,repr,tf⟩ := ih (Nat.le_of_lt Hn) w d dc wpc wd ((branch_reg u _).trans un)
      ((wreg _ (by decide)).trans h13) ((wreg _ (by decide)).trans h14) ((wreg _ (by decide)).trans h15) wb
    have answer := tc.trans (fold_succ xs n c).symm
    refine ⟨t,?_,tp,answer,?_,frame.trans tf⟩
    · exact ((st.trans sc).trans run).of_eq (join_fees 11 n) (join_fees 17 n)
    · intro r hr;exact (repr r hr).trans (wreg r hr)
end ShrincsGolfCandidate.Caps2833.WirePass
end

section
namespace ShrincsGolfCandidate.Caps2833.WireSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireDecodeFrame
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
private def negAddr (i : Fin 13) : Addr := ⟨some (.reg .x2),0#64-.ofNat 64 (104-8*i.val)⟩
private def posAddr (i : Fin 3) : Addr := ⟨some (.reg .x2),.ofNat 64 (off i)⟩
private theorem save_addrs : saveSym.res.st.mem.map Prod.fst=List.ofFn negAddr := rfl
private theorem init_addrs : initSym.res.st.mem.map Prod.fst=List.ofFn posAddr := rfl
def savedArea (s : MachineState) := [((s.getReg .x2).toNat-256,(s.getReg .x2).toNat)]

theorem save_frame (s : MachineState) (stk : stackOK s) : MemEqOutside (savedArea s) s (saveState s) := by
  obtain ⟨al,lo,hi,_⟩:=stk
  intro a ha
  have far:=ha ((s.getReg .x2).toNat-256,(s.getReg .x2).toNat) (by simp [savedArea])
  apply Result.toState_getMem_frame
  intro q h eq
  have hh:=List.mem_map_of_mem (f:=Prod.fst) h
  rw [save_addrs] at hh
  obtain ⟨i,ei⟩:=List.mem_ofFn.mp hh
  rw [eq,←ei] at far
  change (s.getReg .x2+(0#64-.ofNat 64 (104-8*i.val))).toNat<_ ∨ _≤(s.getReg .x2+(0#64-.ofNat 64 (104-8*i.val))).toNat at far
  have hi':=i.isLt
  have z : (s.getReg .x2+(0#64-.ofNat 64 (104-8*i.val))).toNat=(s.getReg .x2).toNat-(104-8*i.val) := by bv_omega
  rw [z] at far;omega

theorem init_frame (s : MachineState) (hi : (s.getReg .x2).toNat<0xf00000) :
    MemEqOutside [((s.getReg .x2).toNat,(s.getReg .x2).toNat+40)] s (init s) := by
  intro a ha
  have far:=ha ((s.getReg .x2).toNat,(s.getReg .x2).toNat+40) (by simp)
  apply Result.toState_getMem_frame
  intro q h eq
  have hh:=List.mem_map_of_mem (f:=Prod.fst) h
  rw [init_addrs] at hh
  obtain ⟨i,ei⟩:=List.mem_ofFn.mp hh
  rw [eq,←ei] at far
  change (s.getReg .x2+.ofNat 64 (off i)).toNat<_ ∨ _≤(s.getReg .x2+.ofNat 64 (off i)).toNat at far
  have cap : off i≤32 := by fin_cases i <;> decide
  have z : (s.getReg .x2+.ofNat 64 (off i)).toNat=(s.getReg .x2).toNat+off i := by bv_omega
  rw [z] at far;omega

theorem intact_init (s : MachineState) (stk : stackOK s) : intact s (init (saveState s)) := by
  obtain ⟨sp,gp,tp,reg⟩:=saved s
  obtain ⟨_,lo,hi,_⟩:=stk
  let u:=saveState s
  have usp : (u.getReg .x2).toNat=(s.getReg .x2).toNat-256 := by change ((saveState s).getReg .x2).toNat=_;rw [sp];bv_omega
  have low : (u.getReg .x2).toNat<0xf00000 := by rw [usp];omega
  refine ⟨sp,gp,tp,?_⟩
  intro i
  change (init u).getMem (u.getReg .x2+.ofNat 64 (248-8*i.val))=_
  rw [init_frame u low];exact reg i
  intro a ha
  obtain rfl:=List.mem_singleton.mp ha
  have cap:=i.isLt
  have z : (u.getReg .x2+.ofNat 64 (248-8*i.val)).toNat=(u.getReg .x2).toNat+(248-8*i.val) := by bv_omega
  rw [z];right;omega

theorem startup (s : MachineState) (pc : s.pc=0x1f30#64) (stk : stackOK s) :
    Steps verifyImage s 46 46 (init (saveState s)) ∧ intact s (init (saveState s)) ∧
    MemEqOutside (savedArea s) s (init (saveState s)) := by
  let u:=saveState s
  have sp := (saved s).1
  have stk₀:=stk
  obtain ⟨al,lo,hi,_⟩:=stk₀
  have usp : (u.getReg .x2).toNat=(s.getReg .x2).toNat-256 := by change ((saveState s).getReg .x2).toNat=_;rw [sp];bv_omega
  have high : (u.getReg .x2).toNat<0xf00000 := by rw [usp];omega
  have a:=save_steps s pc (save_access s stk)
  have b:=init_steps u rfl (by rw [usp];omega) high (by rw [usp];omega)
  refine ⟨a.trans b,intact_init s stk,?_⟩
  intro addr far
  have fh:=far ((s.getReg .x2).toNat-256,(s.getReg .x2).toNat) (by simp [savedArea])
  have fb : (init u).getMem addr=u.getMem addr := by
    apply init_frame u high
    intro z hz;obtain rfl:=List.mem_singleton.mp hz
    dsimp only at *;rw [usp];omega
  exact fb.trans (save_frame s stk addr far)
#print axioms startup
end ShrincsGolfCandidate.Caps2833.WireSetup
end

section
namespace ShrincsGolfCandidate.Caps2833.WireTransfer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def copyQsWords : List (BitVec 32) := [0x00000513#32,0xfb85b603#32,0xfc05b683#32,0x0105b703#32,0x000127b7#32,0xba07881b#32,0x02d83c23#32,0x04e83c23#32,0xfd05b683#32,0x0185b703#32,0x02c83823#32,0xfc85b603#32,0x02d83423#32,0x04e83823#32,0xfe05b683#32,0x0205b703#32,0x02c83023#32,0xfd85b603#32,0x00d83c23#32,0x04e83423#32,0xff05b683#32,0xfe85b703#32,0x0285b583#32,0x00c83823#32,0x00d83423#32,0xbae7b023#32,0x04b83023#32,0x981ff06f#32]
theorem copyQsCode : CodeAt verifyImage 0x28a4#64 copyQsWords :=
  Verify.Code.codeAt 1577 copyQsWords (by decide) (by decide +kernel)
shrincs_block copyQsSym := symRun {noAlias:=true} copyQsWords 0x28a4#64 29
abbrev copyQsState (s : MachineState) := copyQsSym.res.toState s
theorem copyQs_steps (s : MachineState) (p : s.pc = 0x28a4#64) (mem : copyQsSym.res.obligs s) :
    Steps verifyImage s 28 28 (copyQsState s) := symRun_sound copyQsSym copyQsCode s p mem

def nodeWords : List (BitVec 32) := [0xff88b903#32,0x0088a983#32,0x01243023#32,0x0008b903#32,0x009e1a3b#32,0xfffa4a13#32,0x0149fa33#32,0x030a1a13#32,0x01496933#32,0x01243423#32,0x0099d4bb#32,0x02049493#32,0x0204d493#32,0x00943823#32,0x00160613#32,0x01888893#32,0x01828293#32,0x0018081b#32,0x03d60e63#32]
theorem nodeCode : CodeAt verifyImage 0x2820#64 nodeWords :=
  Verify.Code.codeAt 1544 nodeWords (by decide) (by decide +kernel)
shrincs_block nodeSym := symRun {noAlias:=true} nodeWords 0x2820#64 20
abbrev nodeState (s : MachineState) := nodeSym.res.toState s
theorem node_steps (s : MachineState) (p : s.pc = 0x2820#64) (mem : nodeSym.res.obligs s) :
    Steps verifyImage s 19 19 (nodeState s) := symRun_sound nodeSym nodeCode s p mem

end ShrincsGolfCandidate.Caps2833.WireTransfer
end

section
namespace ShrincsGolfCandidate.Caps2833.WireTransfer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV WireRoute
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
private abbrev w (i : Nat) : Word := .ofNat 64 i

private theorem next_index (i : Nat) : w i+1#64=w (i+1) :=
  (BitVec.ofNat_add (n:=64) (x:=i) (y:=1)).symm
private theorem next_field (i : Nat) : w (0x1c0008+24*i)+24#64=w (0x1c0008+24*(i+1)) := by
  rw [show 0x1c0008+24*(i+1)=0x1c0008+24*i+24 by omega];exact (BitVec.ofNat_add (n:=64) (0x1c0008+24*i) 24).symm
private theorem next_stride (i : Nat) : (w (24*i)-3264)+24#64=w (24*(i+1))-3264 := by
  rw [show 24*(i+1)=24*i+24 by omega]
  change ((BitVec.ofNat 64 (24*i)-3264)+24)=BitVec.ofNat 64 (24*i+24)-3264
  rw [BitVec.ofNat_add];bv_omega
private theorem next_signed (i : Nat) (hi : i<172) :
    (wordResult .add ((w i-136).truncate 32) 1#32).signExtend 64=w (i+1)-136 := by
  interval_cases i <;> decide +kernel

abbrev node_changes : List Reg := [.x5,.x9,.x12,.x16,.x17,.x18,.x19,.x20]
theorem node_keeps (s : MachineState) : RegsPreserved node_changes s (nodeState s) :=
  SymState.regsPreserved (st:=nodeSym.res.st) (by decide) s _

theorem node_advance_registers (s : MachineState) (r : Bool) (i : Fin 172) (u : Cursor r i s) :
    Cursor r (i+1 : Nat) (nodeState s) ∧ (nodeState s).pc=(if i.val+1=172 then 0x28a4#64 else 0x286c#64) := by
  have regs:=node_keeps s
  constructor
  · refine ⟨?_,(regs _ (by decide)).trans u.x6,(regs _ (by decide)).trans u.x7,(regs _ (by decide)).trans u.x10,?_,
    (regs _ (by decide)).trans u.x13,(regs _ (by decide)).trans u.x14,(regs _ (by decide)).trans u.x15,?_,
    (regs _ (by decide)).trans u.x30,(regs _ (by decide)).trans u.x31,?_,(regs _ (by decide)).trans u.mask,(regs _ (by decide)).trans u.count⟩
    · change s.getReg .x5+24#64=_
      exact (congrArg (·+24#64) u.x5).trans (next_stride i)
    · change s.getReg .x12+1#64=_
      exact (congrArg (·+1#64) u.x12).trans (next_index i)
    · change (wordResult .add ((s.getReg .x16).truncate 32) 1#32).signExtend 64=_
      rw [u.x16];exact next_signed i i.isLt
    · change s.getReg .x17+24#64=_
      exact (congrArg (·+24#64) u.src).trans (next_field i)
  · have near : i.val+1<2^64 := by have hi:=i.isLt;omega
    have test : (s.getReg .x12+1#64=s.getReg .x29) ↔ i.val+1=172 := by
      rw [u.x12,u.count,next_index]
      constructor
      · intro same;have z:=congrArg BitVec.toNat same
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt near] at z;exact z
      · intro z;rw [z];rfl
    by_cases last : i.val+1=172
    · have eq:=test.2 last;simp [nodeState,Result.toState_pc,nodeSym.res,E.eval,BinOp.eval,CmpOp.eval,eq,last]
    · have ne:=mt test.1 last;simp [nodeState,Result.toState_pc,nodeSym.res,E.eval,BinOp.eval,CmpOp.eval,ne,last]
#print axioms node_advance_registers
end ShrincsGolfCandidate.Caps2833.WireTransfer
end

section
namespace ShrincsGolfCandidate.Caps2833.WireTrim
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WireSaltStart
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def idxSeed (i : Nat) : SymState := {SymState.init with regs:={RegFile.init with r12:=.c (.ofNat 64 i)}}

theorem idx_seed_eq (s : MachineState) (p : s.pc=0x1ea8#64) (i : Nat)
    (counter : s.getReg .x12=BitVec.ofNat 64 i) : (idxSeed i).toState s 0x1ea8=s := by
  apply MachineState.ext' (a:=(idxSeed i).toState s 0x1ea8) (b:=s) ?_ rfl rfl p.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | exact counter.symm | rfl

theorem one {i : Nat} {t : Result} (e : symRunAux {} trimTestWords 0x1ea8 5 (idxSeed i)=some t)
    (s : MachineState) (p : s.pc=0x1ea8#64) (idx : s.getReg .x12=BitVec.ofNat 64 i)
    (ob : t.obligs s) : Steps verifyImage s t.steps t.cycles (t.toState s) := by
  have H := (symRunAux_sound {} verifyImage s _ _ _ _ _ e trimTestCode ((Oblig.all_iff _ _).mp ob)).1
  rwa [idx_seed_eq s p i idx] at H

def TrimPost (i : Nat) (s t : MachineState) : Prop :=
  (t.pc=0x1ec8 ∨ t.pc=0x1ebc) ∧ RegsPreserved [.x15] s t ∧ (∀ a,t.getMem a=s.getMem a)

def TrimHead (i : Nat) := ∀ (s : MachineState), s.pc=0x1ea8#64 → s.getReg .x12=.ofNat 64 i →
  (s.getReg .x13).toNat%8=0 → (s.getReg .x13).toNat≤0xe00000 →
  ∃ t,Steps verifyImage s 5 5 t ∧ TrimPost i s t
end ShrincsGolfCandidate.Caps2833.WireTrim
end

section
namespace ShrincsGolfCandidate.Caps2833.WireTrim
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV WireSaltStart
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 8192

def addrWords:=trimTestWords.take 3
def branchWords:=trimTestWords.drop 4
theorem addr_code : CodeAt verifyImage 0x1ea8#64 addrWords := CodeAt.sub trimTestCode 0 3 (by decide)
theorem branch_code : CodeAt verifyImage 0x1eb8#64 branchWords := CodeAt.sub trimTestCode 4 1 (by decide)
shrincs_block addrCalc := symRun {} addrWords 0x1ea8 3
shrincs_block jumpCalc := symRun {} branchWords 0x1eb8 1
abbrev addrS (s : MachineState) := addrCalc.res.toState s
abbrev jumpS (s : MachineState) := jumpCalc.res.toState s

theorem offset_math (i : Nat) (h : i<18) : ((BitVec.ofNat 64 i <<< 32) >>> 30)=BitVec.ofNat 64 (4*i) := by
  interval_cases i <;> decide +kernel

theorem addr_output (i : Nat) (hi : i<18) (s : MachineState) (idx : s.getReg .x12=.ofNat 64 i) :
    (addrS s).getReg .x15=s.getReg .x13+BitVec.ofNat 64 (4*i) := by
  change s.getReg .x13+((s.getReg .x12 <<< 32) >>> 30)=_
  rw [idx,offset_math i hi]

theorem get_valid (a : Word) (i : Nat) (hi : i<18) (al : a.toNat%8=0) (bound : a.toNat≤0xe00000) :
    accessValid (a+BitVec.ofNat 64 (4*i)) 4=true := by
  have eq : a+BitVec.ofNat 64 (4*i)=BitVec.ofNat 64 (a.toNat+4*i) := by bv_omega
  rw [eq];apply scratch_valid _ _ al (by omega) (by omega)

theorem trim_every (i : Fin 18) : TrimHead i := by
  intro s pc idx align bound
  let u:=addrS s
  have ss : Steps verifyImage s 3 3 u := symRun_sound addrCalc addr_code s pc (by trivial)
  have au:= addr_output i i.isLt s idx
  have hv : accessValid (u.getReg .x15) 4=true := by rw [au];exact get_valid _ _ i.isLt align bound
  let v:=(u.setReg .x15 ((u.getWord32 (u.getReg .x15)).signExtend 64)).setPC 0x1eb8
  have hf : fetch verifyImage u=some (.base (.LW .x15 .x15 0)) :=
    (CodeAt.fetch_at trimTestCode 3 0x0007a783#32 rfl u rfl).trans rfl
  have he : ordinaryStep u (.base (.LW .x15 .x15 0))=some v :=
    WireOps.lw0 u _ .x15 .x15 0x1eb8 rfl rfl hv
  have read : Steps verifyImage u 1 1 v := (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  have branch : Steps verifyImage v 1 1 (jumpS v) := symRun_sound jumpCalc branch_code v rfl (by trivial)
  refine ⟨_,(ss.trans read).trans branch,?_,?_,fun _=>rfl⟩
  · change ((if _ then 0x1ec8#64 else 0x1ebc#64)=0x1ec8#64 ∨ (if _ then 0x1ec8#64 else 0x1ebc#64)=0x1ebc#64)
    split <;> simp_all
  · intro r hr;cases r <;> first | exact (hr (by decide)).elim | rfl
#print axioms trim_every
end ShrincsGolfCandidate.Caps2833.WireTrim
end

section
namespace ShrincsGolfCandidate.Caps2833.WireTrim
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV WireSaltStart
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

theorem decStore (s : MachineState) (p : s.pc=0x1ebc#64) (valid : accessValid (s.getReg .x2+76) 4=true) :
    Steps verifyImage s 1 1 ((s.setWord32 (s.getReg .x2+76) ((s.getReg .x12).truncate 32)).setPC 0x1ec0) := by
  have hf : fetch verifyImage s=some (.base (.SW .x2 .x12 76)):= (trimDecCode.fetch s p).trans rfl
  have hs : ordinaryStep s (.base (.SW .x2 .x12 76))=some ((s.setWord32 (s.getReg .x2+76)
      ((s.getReg .x12).truncate 32)).setPC 0x1ec0) := by
    rw [classify_sound (show classify (.base (.SW .x2 .x12 76))=some (.store .w .x2 .x12 76) from rfl)]
    simp only [Micro.exec,StoreKind.write,StoreKind.width,p,valid]
    rfl
  exact (Steps.step hf hs (Steps.refl _)).of_eq rfl (by decide)

def tailWords : List (BitVec 32) := [0xfff6061b#32,0xfee612e3#32]
theorem tailCode : CodeAt verifyImage 0x1ec0#64 tailWords := trimDecCode.tail
shrincs_block decTail := symRun {} tailWords 0x1ec0 2
abbrev decState (s : MachineState) := decTail.res.toState s

theorem decAfter (s : MachineState) (p : s.pc=0x1ec0#64) : Steps verifyImage s 2 2 (decState s) :=
  symRun_sound decTail tailCode s p (by trivial)

theorem dec_next (s : MachineState) (i : Nat) (hi : i<18) (idx : s.getReg .x12=.ofNat 64 i)
    (neg : s.getReg .x14=0xffffffffffffffff#64) :
    (decState s).pc=(if i=0 then 0x1ec8#64 else 0x1ea8#64) ∧
    (i≠0 → (decState s).getReg .x12=.ofNat 64 (i-1)) := by
  simp only [decState,Result.toState_pc,Result.toState_getReg,decTail.res,RegFile.get,E.eval,BinOp.eval,CmpOp.eval,idx,neg]
  interval_cases i <;> decide +kernel

def kept : List Reg := [.x12,.x15]
theorem trim_pass (b : Nat) (al : b%8=0) (bound : b<0xf00000) (heads : ∀ i : Fin 18, TrimHead i) :
  ∀ i<18,∀ s : MachineState,s.pc=0x1ea8#64 → s.getReg .x12=.ofNat 64 i →
    s.getReg .x2=.ofNat 64 b → s.getReg .x13=.ofNat 64 b → b≤0xe00000 → s.getReg .x14=0xffffffffffffffff#64 →
    ∃ (t : MachineState) (k : Nat), Steps verifyImage s k k t ∧ k≤8*(i+1) ∧ t.pc=0x1ec8#64 ∧
      RegsPreserved kept s t ∧ MemEqOutside [(b,b+80)] s t := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi s pc idx sp base top neg
    have natb : (BitVec.ofNat 64 b).toNat=b := Nat.mod_eq_of_lt (by omega)
    obtain ⟨u,run,up,ur,um⟩:=heads ⟨i,hi⟩ s pc idx (by rw [base,natb];exact al) (by rw [base,natb];exact top)
    have early : RegsPreserved kept s u := fun r hr=>ur r (fun h=>hr (List.mem_cons_of_mem _ h))
    have f0 : MemEqOutside [(b,b+80)] s u := fun a _=>um a
    rcases up with done|cont
    · exact ⟨u,5,run,by omega,done,early,f0⟩
    · have us:= (ur .x2 (by decide)).trans sp
      have address : u.getReg .x2+76=BitVec.ofNat 64 (b+4*19) := by rw [us];bv_omega
      have valid : accessValid (u.getReg .x2+76) 4=true := by rw [address];exact scratch_valid b 19 al bound (by decide)
      let v:=(u.setWord32 (u.getReg .x2+76) ((u.getReg .x12).truncate 32)).setPC 0x1ec0
      have write:=decStore u cont valid
      let o:=decState v
      have next:=decAfter v rfl
      have ⟨pc',idx'⟩:=dec_next v i hi ((ur .x12 (by decide)).trans idx) ((ur .x14 (by decide)).trans neg)
      have ao : RegsPreserved kept s o := by
        intro r hr
        have e : o.getReg r=u.getReg r := by cases r <;> first | exact (hr (by decide)).elim | rfl
        exact e.trans (early r hr)
      have af : MemEqOutside [(b,b+80)] s o := by
        apply f0.trans
        intro a ha
        change (u.setWord32 (u.getReg .x2+76) ((u.getReg .x12).truncate 32)).getMem a=u.getMem a
        rw [address];exact scratch_store b 19 al bound (by decide) u _ a ha
      have path := (run.trans write).trans next
      by_cases z : i=0
      · exact ⟨o,8,path,by omega,pc'.trans (if_pos z),ao,af⟩
      · obtain ⟨t,k,run',k',end',ar,am⟩:=ih (i-1) (by omega) (by omega) o (pc'.trans (if_neg z)) (idx' z)
          ((ao _ (by decide)).trans sp) ((ao _ (by decide)).trans base) top ((ao _ (by decide)).trans neg)
        exact ⟨t,8+k,path.trans run',by omega,end',fun r h=>(ar r h).trans (ao r h),af.trans am⟩
end ShrincsGolfCandidate.Caps2833.WireTrim
end

section
namespace ShrincsGolfCandidate.Caps2833.WireTrim
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV WireSaltStart
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 8192

theorem real_trim (b : Nat) (al : b%8=0) (bound : b<0xf00000) (top : b≤0xe00000) (s : MachineState)
    (pc : s.pc=0x1ea8#64) (idx : s.getReg .x12=17) (sp : s.getReg .x2=.ofNat 64 b)
    (base : s.getReg .x13=.ofNat 64 b) (neg : s.getReg .x14=0xffffffffffffffff#64) :
    ∃ (t : MachineState) (k : Nat), Steps verifyImage s k k t ∧ k≤144 ∧ t.pc=0x1ec8#64 ∧
      RegsPreserved kept s t ∧ MemEqOutside [(b,b+80)] s t :=
  trim_pass b al bound trim_every 17 (by decide) s pc idx sp base top neg

#print axioms real_trim
end ShrincsGolfCandidate.Caps2833.WireTrim
end

section
namespace ShrincsGolfCandidate.Caps2833.WireTrim
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV WireSaltStart
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 8192

def startTail := trimHeadWords.drop 1
theorem startCode : CodeAt verifyImage 0x1e98#64 startTail := trimHeadCode.tail
shrincs_block startGate := symRun {} startTail 0x1e98 1
abbrev startState (s : MachineState) := startGate.res.toState s

def entered (s : MachineState) := trimInitState (startState ((s.setReg .x12 18).setPC 0x1e98))
theorem trim_enter (b : Nat) (al : b%8=0) (bound : b<0xf00000) (s : MachineState)
    (pc : s.pc=0x1e94#64) (sp : s.getReg .x2=.ofNat 64 b) (h18 : s.getWord32 (.ofNat 64 (b+4*19))=18) :
    Steps verifyImage s 5 5 (entered s) := by
  have adr : s.getReg .x2+76=BitVec.ofNat 64 (b+4*19) := by rw [sp];bv_omega
  have ok : accessValid (s.getReg .x2+76) 4=true := by rw [adr];exact scratch_valid b 19 al bound (by decide)
  let u := (s.setReg .x12 18).setPC 0x1e98
  have hf : fetch verifyImage s=some (.base (.LW .x12 .x2 76)):= (trimHeadCode.fetch s pc).trans rfl
  have he : ordinaryStep s (.base (.LW .x12 .x2 76))=some u := by
    rw [classify_sound (show classify (.base (.LW .x12 .x2 76))=some (.load .w .x12 .x2 76) from rfl)]
    simp only [Micro.exec,LoadKind.read,LoadKind.width,ok,pc]
    rw [adr,h18];rfl
  have st : Steps verifyImage s 1 1 u := (Steps.step hf he (Steps.refl _)).of_eq rfl (by decide)
  have jump : Steps verifyImage u 1 1 (startState u) := symRun_sound startGate startCode u rfl (by trivial)
  have ini := trimInit_steps (startState u) rfl (by trivial)
  exact (st.trans jump).trans ini

theorem entered_facts (s : MachineState) :
    (entered s).pc=0x1ea8#64 ∧ (entered s).getReg .x12=17 ∧
    (entered s).getReg .x13=s.getReg .x2 ∧ (entered s).getReg .x14=0xffffffffffffffff#64 ∧
    RegsPreserved [.x12,.x13,.x14] s (entered s) ∧ (∀ a,(entered s).getMem a=s.getMem a) := by
  let u := (s.setReg .x12 18).setPC 0x1e98
  have regs (r : Reg) : (startState u).getReg r=u.getReg r := by cases r <;> rfl
  have a : (startState u).getReg .x12=18#64 := (regs _).trans rfl
  have b : (startState u).getReg .x2=s.getReg .x2 := (regs _).trans rfl
  refine ⟨rfl,?_,b,rfl,?_,fun _=>rfl⟩
  · change (startState u).getReg .x12+0xffffffffffffffff#64=17#64
    rw [a];decide +kernel
  · intro r hr;cases r <;> first | exact (hr (by decide)).elim | rfl

end ShrincsGolfCandidate.Caps2833.WireTrim
end

section
namespace ShrincsGolfCandidate.Caps2833.WireTransfer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

def src (i : Fin 172) := 0x1c0000+24*i.val
def fieldKey (n : Nat) : Addr := ⟨some (.reg .x8),.ofNat 64 (8*n)⟩
def fieldExpr (n : Nat) : E := ((nodeSym.res.st.mem[2-n]?).getD (⟨none,0⟩,.c 0)).2

theorem node_written (s : MachineState) (n : Fin 3) :
    (nodeState s).getMem ((fieldKey n.val).eval s)=(fieldExpr n.val).eval s := by
  have read : readMem {} (fieldKey n.val) nodeSym.res.st.mem=some (fieldExpr n.val,[]) := by
    fin_cases n <;> rfl
  exact Result.toState_getMem_of_read nodeSym.res s read (by trivial)

theorem write_frame (s : MachineState) (r : Bool) (i : Fin 172)
    (base : s.getReg .x8=BitVec.ofNat 64 (slot r i.val)) :
    MemEqOutside [(slot r i.val,slot r i.val+24)] s (nodeState s) := by
  intro a ha
  have far := ha (slot r i.val,slot r i.val+24) (by simp)
  have room : slot r i.val+24 < 2^64 := by
    rcases slot_regions r i with H|H|H <;> omega
  apply Result.toState_getMem_frame
  intro q h eq
  have shape : nodeSym.res.st.mem.map Prod.fst=[fieldKey 2,fieldKey 1,fieldKey 0] := rfl
  have key := List.mem_map_of_mem (f:=Prod.fst) h
  rw [shape] at key
  simp only [List.mem_cons,List.not_mem_nil,or_false] at key
  have atKey (j : Fin 3) : (fieldKey j.val).eval s=BitVec.ofNat 64 (slot r i.val+8*j.val) := by
    change s.getReg .x8+BitVec.ofNat 64 (8*j.val)=_
    rw [base,BitVec.ofNat_add]
  have range (j : Fin 3) : slot r i.val≤((fieldKey j.val).eval s).toNat ∧ ((fieldKey j.val).eval s).toNat<slot r i.val+24 := by
    have H:=j.isLt
    rw [atKey,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : slot r i.val+8*j.val<2^64)];omega
  have inside : slot r i.val≤(q.1.eval s).toNat ∧ (q.1.eval s).toNat<slot r i.val+24 := by
    rcases key with k|k|k <;> rw [k] <;> first | exact range 2 | exact range 1 | exact range 0
  rw [eq] at far
  simp only at far;omega

private def addr (r : Reg) (o : Word) : Addr := ⟨some (.reg r),o⟩
private theorem obligations : nodeSym.res.st.obl=[
    .valid (addr .x8 16) 8, .valid (addr .x8 8) 8, .ne (addr .x17 0) (addr .x8 0),
    .valid (addr .x17 0) 8, .valid (addr .x8 0) 8, .align8 (.reg .x17),
    .valid (addr .x17 8) 4, .valid (addr .x17 0xfffffffffffffff8) 8] := rfl

private theorem validWord (n : Nat) (al : n%8=0) (room : n+8<2^24) :
    accessValid (.ofNat 64 n) 8=true ∧ accessValid (.ofNat 64 n) 4=true := by
  simp [accessValid,rangeValid,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n<2^64),MEMORY_BYTES];omega

theorem node_access (s : MachineState) (r : Bool) (i : Fin 172)
    (rd : s.getReg .x8=BitVec.ofNat 64 (slot r i.val))
    (rs : s.getReg .x17=BitVec.ofNat 64 (src i+8)) : nodeSym.res.obligs s := by
  have separate := slot_regions r i
  have al := slot_aligned r i
  have hn := i.isLt
  have dst : slot r i.val+24 < 0x1c0000 := by rcases separate with h|h|h <;> omega
  have room : src i+24 < 0x1c2000 := by unfold src;omega
  have sal : src i%8=0 := by unfold src;omega
  have alo : (src i+8)%8=0 := by omega
  have neg : BitVec.ofNat 64 (src i+8)+0xfffffffffffffff8=BitVec.ofNat 64 (src i) := by bv_omega
  have distinct : BitVec.ofNat 64 (src i+8)≠BitVec.ofNat 64 (slot r i.val) := by
    intro eq;have e:=congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : src i+8<2^64),
      Nat.mod_eq_of_lt (by omega : slot r i.val<2^64)] at e
    unfold src at e;omega
  have va (j : Fin 3) : accessValid (BitVec.ofNat 64 (slot r i.val)+BitVec.ofNat 64 (8*j.val)) 8=true := by
    have h:=j.isLt
    rw [←BitVec.ofNat_add];exact (validWord _ (by omega) (by omega)).1
  unfold Result.obligs
  rw [obligations]
  simp only [Oblig.all,Oblig.holds,addr,Addr.eval,E.eval,rd,rs,BitVec.add_zero,neg]
  rw [show (BitVec.ofNat 64 (src i+8)+0)=BitVec.ofNat 64 (src i+8) by bv_omega,
    show (BitVec.ofNat 64 (slot r i.val)+0)=BitVec.ofNat 64 (slot r i.val) by bv_omega]
  refine ⟨va 2,va 1,distinct,(validWord _ alo (by omega)).1,?_,?_,?_,(validWord _ sal (by omega)).1⟩
  · exact (validWord _ al (by omega)).1
  · simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : src i+8<2^64)] using alo
  · rw [show (BitVec.ofNat 64 (src i+8)+8)=BitVec.ofNat 64 (src i+16) by bv_omega]
    exact (validWord _ (by omega) (by omega)).2

#print axioms node_written
#print axioms write_frame
#print axioms node_access
end ShrincsGolfCandidate.Caps2833.WireTransfer
end

section
namespace ShrincsGolfCandidate.Caps2833.WireTransfer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

theorem native_fields (s : MachineState) (mask : s.getReg .x28=0xffffffffffffffff#64) :
  (fieldExpr 0).eval s=s.getMem (s.getReg .x17+0xfffffffffffffff8#64) ∧
  (fieldExpr 1).eval s=s.getMem (s.getReg .x17) ||| nativeMask (s.getMem (s.getReg .x17+8)) (s.getReg .x9) ∧
  (fieldExpr 2).eval s=nativeHigh (s.getMem (s.getReg .x17+8)) (s.getReg .x9) := by
  refine ⟨rfl,?_,rfl⟩
  have expr : fieldExpr 1=.bin .or (.ld (.reg .x17))
      (.bin .sll (.bin .and (.un (.ld .w 0) (.ld (.bin .add (.reg .x17) (.c 8))))
        (.bin .xor (.bin (.w .sll) (.reg .x28) (.reg .x9)) (.c 0xffffffffffffffff))) (.c 48)) := rfl
  rw [expr]
  simp only [E.eval,BinOp.eval,mask]
  rfl

theorem node_result (s : MachineState) (r : Bool) (m : Material) (valid : Valid r m) (i : Fin 172)
    (pc : s.pc=0x2820#64) (dest : s.getReg .x8=.ofNat 64 (slot r i.val))
    (k9 : s.getReg .x9=.ofNat 64 (shift r i.val)) (mask : s.getReg .x28=0xffffffffffffffff#64)
    (ptr : s.getReg .x17=.ofNat 64 (src i+8)) (inputs : fieldAt s i (m.nodes i)) :
    Steps verifyImage s 19 19 (nodeState s) ∧ nodeAt (nodeState s) r i.val (m.nodes i) ∧
      MemEqOutside [(slot r i.val,slot r i.val+24)] s (nodeState s) := by
  refine ⟨node_steps s pc (node_access s r i dest ptr),?_,write_frame s r i dest⟩
  let v:=m.nodes i
  let k:=shift r i.val
  have low : s.getMem (s.getReg .x17+0xfffffffffffffff8#64)=BitVec.ofNat 64 v := by
    rw [ptr,show (BitVec.ofNat 64 (src i+8)+0xfffffffffffffff8#64)=BitVec.ofNat 64 (src i) by bv_omega];exact inputs.1
  have mid : s.getMem (s.getReg .x17)=BitVec.ofNat 64 (v/2^64%2^48) := by rw [ptr];exact inputs.2.1
  have top : s.getMem (s.getReg .x17+8)=BitVec.ofNat 64 (v/nodeBase) := by
    rw [ptr,show (BitVec.ofNat 64 (src i+8)+8)=BitVec.ofNat 64 (src i+16) by bv_omega];exact inputs.2.2
  have vcap : v/nodeBase<2^17 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<nodeBase)).2
    have H:=valid.1 i;change v<radix*(nodeFactor i.val*nodeBase) at H
    unfold nodeFactor radix at H;split at H <;> dsimp only [nodeBase] at H ⊢ <;> omega
  let vm:=BitVec.ofNat 48 (v/2^64%2^48)
  let vt:=BitVec.ofNat 17 (v/nodeBase)
  have km : vm.toNat=v/2^64%2^48 := by simp [vm,BitVec.toNat_ofNat]
  have kt : vt.toNat=v/nodeBase := Nat.mod_eq_of_lt vcap
  have em : BitVec.ofNat 64 (v/2^64%2^48)=vm.zeroExtend 64 := by rw [←km];apply BitVec.eq_of_toNat_eq;simp [BitVec.zeroExtend,BitVec.toNat_setWidth]
  have et : BitVec.ofNat 64 (v/nodeBase)=vt.zeroExtend 64 := by rw [←kt];apply BitVec.eq_of_toNat_eq;simp [BitVec.zeroExtend,BitVec.toNat_setWidth]
  have target (j : Fin 3) : (nodeState s).getMem (.ofNat 64 (slot r i.val+8*j.val))=(fieldExpr j.val).eval s := by
    have h:=node_written s j
    change (nodeState s).getMem (s.getReg .x8+.ofNat 64 (8*j.val))=_ at h
    rw [dest] at h;simpa only [BitVec.ofNat_add] using h
  have second : (nodeState s).getMem (.ofNat 64 (slot r i.val+8))=(fieldExpr 1).eval s := target 1
  have third : (nodeState s).getMem (.ofNat 64 (slot r i.val+16))=(fieldExpr 2).eval s := target 2
  obtain ⟨x,y,z⟩:=native_fields s mask
  refine ⟨(target 0).trans (x.trans low),?_,?_⟩
  · change (nodeState s).getMem (.ofNat 64 (slot r i.val+8))=_
    rw [second,y,mid,top,k9,em,et]
    apply BitVec.eq_of_toNat_eq
    rw [packed_numeric vm vt _ (shift_values _ _),km,kt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (native_room r m valid i).1]
  · change (nodeState s).getMem (.ofNat 64 (slot r i.val+16))=_
    rw [third,z,top,k9,et,high_lane vt _ (shift_values _ _)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_setWidth,kt,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
    change (v/nodeBase%2^64)/2^(shift r i.val)=(v/nodeBase/2^(shift r i.val))%2^64
    rw [Nat.mod_eq_of_lt (vcap.trans (by decide : 2^17<2^64)),
      Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (vcap.trans (by decide : 2^17<2^64)))]
#print axioms node_result
end ShrincsGolfCandidate.Caps2833.WireTransfer
end

section
namespace ShrincsGolfCandidate.Caps2833.WireTransfer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV WireRoute
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

def outputs : List (Nat×Nat) := [(0x190000,0x190000+53*24),(0x11000,0x11000+3888)]
abbrev loopRegs : List Reg := [.x5,.x8,.x9,.x12,.x16,.x17,.x18,.x19,.x20]
def CursorState (s : MachineState) (r : Bool) (m : Material) (k : Nat) : Prop :=
  s.pc=(if k=172 then 0x28a4#64 else 0x286c#64) ∧ Cursor r k s ∧ nodePrefix s r m k ∧
  ∀ i : Fin 172,fieldAt s i (m.nodes i)

theorem frame_output {s t : MachineState} {r : Bool} (i : Fin 172)
    (fr : MemEqOutside [(slot r i,slot r i+24)] s t) : MemEqOutside outputs s t := by
  intro a ha;apply fr;intro z hz
  obtain rfl:=List.mem_singleton.mp hz
  have lower:=ha (0x11000,0x11000+3888) (by decide)
  have upper:=ha (0x190000,0x190000+53*24) (by decide)
  have sep:=slot_regions r i
  simp only at *;rcases sep with h|h|h <;> omega

theorem inputFields_kept {s t : MachineState} {m : Material} (old : ∀ i,fieldAt s i (m.nodes i))
    (fr : MemEqOutside outputs s t) : ∀ i,fieldAt t i (m.nodes i) := by
  intro i
  have kv (j : Nat) (hj : j≤16) : t.getMem (.ofNat 64 (0x1c0000+24*i.val+j))=s.getMem (.ofNat 64 (0x1c0000+24*i.val+j)) := by
    apply fr;intro q hq;right
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have z:=i.isLt;omega)]
    change q∈[(0x190000,0x190000+53*24),(0x11000,0x11000+3888)] at hq
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
    rcases hq with rfl|rfl <;> simp only <;> omega
  have z:=kv 0 (by decide);simp only [Nat.add_zero] at z
  simpa only [fieldAt,atWord,z,kv 8 (by decide),kv 16 (by decide)] using old i

theorem copy_one (r : Bool) (m : Material) (ok : Valid r m) (i : Fin 172) (s : MachineState)
    (current : CursorState s r m i) :
    ∃ (t : MachineState) (n c : Nat), Steps verifyImage s n c t ∧ n≤29 ∧ c≤29 ∧
      CursorState t r m (i.val+1) ∧ RegsPreserved loopRegs s t ∧ MemEqOutside outputs s t := by
  obtain ⟨pc,cursor,pr,dataAt⟩:=current
  rw [if_neg (Nat.ne_of_lt i.isLt)] at pc
  obtain ⟨u,n,c,walk,bk,bc,ep,a8,a9,uc,saved,mem⟩:=choose_slot s r i pc cursor (all_checks r i)
  have dataU (j : Fin 172) : fieldAt u j (m.nodes j) := by
    simpa only [fieldAt,atWord,mem] using dataAt j
  have prior : nodePrefix u r m i := by
    intro j h;simpa only [nodeAt,atWord,mem] using pr j h
  have addr : u.getReg .x17=BitVec.ofNat 64 (src i+8) := by
    rw [show src i+8=0x1c0008+24*i.val by unfold src;omega];exact uc.src
  obtain ⟨run,node,frame⟩:=node_result u r m ok i ep a8 a9 uc.mask addr (dataU i)
  obtain ⟨newcursor,pc'⟩:=node_advance_registers u r i uc
  have fr:=frame_output i frame
  refine ⟨_,n+19,c+19,walk.trans run,by omega,by omega,
    ⟨pc',newcursor,node_advance i prior node frame,inputFields_kept dataU fr⟩,?_,?_⟩
  · intro j h
    exact (node_keeps u j (by cases j <;> first | decide | exact (h (by decide)).elim)).trans
      (saved j (by cases j <;> first | decide | exact (h (by decide)).elim))
  · intro a ha;exact (fr a ha).trans (mem a)

theorem all_nodes (r : Bool) (m : Material) (ok : Valid r m) (s : MachineState) (initial : CursorState s r m 0) :
    ∀ j≤172,∃ (t : MachineState) (n c : Nat), Steps verifyImage s n c t ∧ n≤29*j ∧ c≤29*j ∧
      CursorState t r m j ∧ RegsPreserved loopRegs s t ∧ MemEqOutside outputs s t := by
  intro j
  induction j with
  | zero => intro _;exact ⟨s,0,0,Steps.refl _,le_rfl,le_rfl,initial,RegsPreserved.refl _ _,MemEqOutside.refl _ _⟩
  | succ j ih =>
    intro h
    obtain ⟨u,n,c,su,bn,bc,state,ru,fu⟩:=ih (Nat.le_of_lt h)
    obtain ⟨t,a,b,ut,ba,bb,final,rt,ft⟩:=copy_one r m ok ⟨j,h⟩ u state
    exact ⟨t,n+a,c+b,su.trans ut,by omega,by omega,final,fun reg k=>(rt reg k).trans (ru reg k),fu.trans ft⟩
#print axioms all_nodes
end ShrincsGolfCandidate.Caps2833.WireTransfer
end

section
namespace ShrincsGolfCandidate.Caps2833.WireTransfer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

def qSeed : SymState := {SymState.init with regs:={RegFile.init with r11:=.c 0x1c1068#64}}
shrincs_block qMove := symRunAux {} copyQsWords 0x28a4 28 qSeed
abbrev qState (s : MachineState) := qMove.res.toState s

theorem qSeed_eq (s : MachineState) (p : s.pc=0x28a4#64) (base : s.getReg .x11=0x1c1068#64) :
    qSeed.toState s 0x28a4=s := by
  apply MachineState.ext' (a:=qSeed.toState s 0x28a4) (b:=s) ?_ rfl rfl p.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | exact base.symm | rfl

theorem move_quotients (s : MachineState) (p : s.pc=0x28a4#64) (base : s.getReg .x11=0x1c1068#64) :
    Steps verifyImage s 28 28 (qState s) := by
  have H := (symRunAux_sound {} verifyImage s copyQsWords 0x28a4 28 qSeed qMove.res
    qMove copyQsCode (by intro o ho;change o∈([] : List Oblig) at ho;cases ho)).1
  rw [qSeed_eq s p base] at H
  exact H

theorem move_next (s : MachineState) : (qState s).getReg .x10=0 ∧ (qState s).pc=0x2290#64 :=
  ⟨rfl,rfl⟩

theorem move_words (s : MachineState) (i : Fin 4) :
    (qState s).getMem (.ofNat 64 (0x11000+2976+16*(3-i.val))) =
      s.getMem (.ofNat 64 (0x1c0000+4128+16*i.val)) ∧
    (qState s).getMem (.ofNat 64 (0x11000+2984+16*(3-i.val))) =
      s.getMem (.ofNat 64 (0x1c0000+4136+16*i.val)) ∧
    (qState s).getMem (.ofNat 64 (0x11000+3040+8*(3-i.val))) =
      s.getMem (.ofNat 64 (0x1c0000+4216+8*i.val)) := by
  fin_cases i <;> exact ⟨rfl,rfl,rfl⟩

theorem memEval_not (s : MachineState) (a : Word) (xs : SymMem)
    (h : ∀ q∈xs,a≠q.1.eval s) : memEval s xs a=s.getMem a := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    rw [memEval,if_neg (h q (List.mem_cons_self))]
    exact ih (fun z hz=>h z (List.mem_cons_of_mem _ hz))

theorem move_frame (s : MachineState) : MemEqOutside [(0x11000+2976,0x11000+3072)] s (qState s) := by
  intro a ha
  have no := ha (0x11000+2976,0x11000+3072) (by simp)
  apply memEval_not
  intro q h eq
  have room : (q.1.eval s).toNat≥0x11000+2976 ∧ (q.1.eval s).toNat<0x11000+3072 := by
    change q∈qMove.res.st.mem at h
    simp only [qMove.res,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> subst q <;> simp only [Addr.eval] <;> decide +kernel
  rw [eq] at no
  simp only at no;omega

#print axioms move_quotients
#print axioms move_words
end ShrincsGolfCandidate.Caps2833.WireTransfer
end

section
namespace ShrincsGolfCandidate.Caps2833.WireTransfer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV WireRoute
set_option autoImplicit false
set_option maxHeartbeats 230000

def extraInput (s : MachineState) (m : Material) := ∀ i : Fin 4,
  atWord s (0x1c0000+4128+16*i.val) (m.quotients i) ∧
  atWord s (0x1c0000+4136+16*i.val) (m.quotients i/2^64) ∧
  atWord s (0x1c0000+4216+8*i.val) (m.counters i)

theorem extras_frame {s u : MachineState} {m : Material} (h : extraInput s m)
    (fr : MemEqOutside outputs s u) : extraInput u m := by
  intro i
  have n:=i.isLt
  have same (a : Nat) (lo : 0x1c0000≤a) (hi : a<0x1c2000) :
      u.getMem (.ofNat 64 a)=s.getMem (.ofNat 64 a) := by
    apply fr;intro q hq;right
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change q∈[(0x190000,0x190000+53*24),(0x11000,0x11000+3888)] at hq
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
    rcases hq with rfl|rfl <;> simp only <;> omega
  simpa only [atWord,same (0x1c0000+4128+16*i.val) (by omega) (by omega),
    same (0x1c0000+4136+16*i.val) (by omega) (by omega),
    same (0x1c0000+4216+8*i.val) (by omega) (by omega)] using h i

theorem node_after_q {r : Bool} (i : Fin 172) (s : MachineState) (v : Nat) (h : nodeAt s r i.val v) :
    nodeAt (qState s) r i.val v := by
  have region:=slot_regions r i
  have room:=slot_hi r i
  have free (j : Nat) (hi : j<24) :
      (qState s).getMem (.ofNat 64 (slot r i.val+j))=s.getMem (.ofNat 64 (slot r i.val+j)) := by
    apply move_frame;intro q hq
    obtain rfl:=List.mem_singleton.mp hq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rcases region with A|A|A <;> simp only <;> omega
  have lo:=free 0 (by decide);simp only [Nat.add_zero] at lo
  simpa only [nodeAt,atWord,lo,free 8 (by decide),free 16 (by decide)] using h

def transferRegs : List Reg := [.x5,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20]
theorem transfer (r : Bool) (m : Material) (ok : Valid r m) (s : MachineState)
    (entry : CursorState s r m 0) (extra : extraInput s m) (qbase : s.getReg .x11=0x1c1068#64) :
    ∃ (t : MachineState) (n c : Nat), Steps verifyImage s n c t ∧ n≤5016 ∧ c≤5016 ∧
      t.pc=0x2290#64 ∧ t.getReg .x10=0 ∧ outputAt t r m ∧
      RegsPreserved transferRegs s t ∧ MemEqOutside outputs s t := by
  obtain ⟨u,n,c,walk,nle,cle,W,regs,fr⟩:=all_nodes r m ok s entry 172 (by decide)
  obtain ⟨pc,_,nodes,_⟩:=W
  rw [if_pos rfl] at pc
  have last:=move_quotients u pc ((regs .x11 (by decide)).trans qbase)
  have ex:=extras_frame extra fr
  have ⟨ret,ep⟩:=move_next u
  refine ⟨_,n+28,c+28,walk.trans last,by omega,by omega,ep,ret,?_,?_,?_⟩
  · constructor
    · intro i;exact node_after_q i u _ (nodes i i.isLt)
    · intro i
      obtain ⟨a,b,c⟩:=move_words u i
      obtain ⟨z,x,y⟩:=ex i
      exact ⟨a.trans z,b.trans x,c.trans y⟩
  · intro j hj
    have same : (qState u).getReg j=u.getReg j := by
      cases j <;> first | exact (hj (by decide)).elim | rfl
    exact same.trans (regs j (by cases j <;> first | decide | exact (hj (by decide)).elim))
  · intro a ha
    rw [move_frame]
    · exact fr a ha
    · intro q hq
      obtain rfl:=List.mem_singleton.mp hq
      have far:=ha (0x11000,0x11000+3888) (by decide)
      simp only at *;omega
#print axioms transfer
end ShrincsGolfCandidate.Caps2833.WireTransfer
end
