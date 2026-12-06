import ShrincsGolfCandidate.Caps2833.WirePackTables

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePut
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

structure BankReady (s t : MachineState) (r : Bool) (m : Material) (msk : Mask) : Prop where
  live : SaltEnd r (localSP s) m msk t
  highDigits : ∀j,j<173 → t.getWord32 (highSlot (localSP s) j)=.ofNat 32 (F5Caps2833.Wire.hi m j)
  direct : covers msk 0 19897
  rom : constantsAt signImage t
  preserved : intact s t
  frame : MemEqOutside (ranges s) s t

theorem pack_ready (s : MachineState) (r : Bool) (m : Material)
    (pc : s.pc=0x25b8#64) (stk : stackOK s) (rom : constantsAt signImage s)
    (valid : Valid r m) (route : decide (62*2^30≤(s.getMem 0x1100#64).toNat)=r)
    (salt : saltAt s m.salt) (data : outputAt s r m) :
    ∃ t n c msk, Steps signImage s n c t ∧ c≤59542 ∧ BankReady s t r m msk := by
  let sp:=localSP s
  have bounds : GoodSp sp := by
    obtain ⟨al,lo,hi,ra⟩:=stk;dsimp [GoodSp,sp,localSP];omega
  obtain ⟨u,n,c,m0,first,cost,pack⟩:=pack_nodes s r m pc stk rom valid route salt data
  have U : u.getReg .x2=.ofNat 64 sp := pack.nodes.fixed.stack
  obtain ⟨v,n1,c1,m1,middle,cost1,quot,moreQ,gp,tp,midFrame⟩:=start_quots u r sp m m0 bounds valid
    pack.nodes.pc U pack.route pack.nodes.data pack.rom pack.nodes.output
  have ptr : v.getMem (v.getReg .x2+8#64)=0xa07#64 := by
    rw [quot.fixed.stack]
    have old:=pack.wireParityBase;rw [U] at old
    have addr : BitVec.ofNat 64 sp+8#64=.ofNat 64 (sp+8) := (BitVec.ofNat_add ..).symm
    rw [addr] at old ⊢
    exact (qhold_word bounds midFrame (sp+8) (by omega) (by right;omega) (by left;omega)).trans old
  obtain ⟨t,n2,m2,last,cost2,live,moreS,gt,tt,lastFrame⟩:=start_salt v r sp m m1 bounds valid quot
    (qhold_salt bounds midFrame pack.salt) ptr
  have both : MemEqOutside (qRanges sp) u t := fun q h=>(lastFrame q h).trans (midFrame q h)
  have frame : MemEqOutside (ranges s) s t := by
    intro q out
    have S:=out (stackFrame s) (by simp [ranges])
    change q.toNat<(s.getReg .x2).toNat-944 ∨ (s.getReg .x2).toNat≤q.toNat at S
    refine (both q (fun rng hr=>?_)).trans (pack.frame q out)
    simp only [qRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl;exact out _ (by simp [ranges])
    have floor:=stk.2.1;dsimp [sp,localSP];omega
  have keep : intact s t := by
    rcases pack.preserved with ⟨savedSP,savedGP,savedTP,saved⟩
    refine ⟨live.stack.trans (U.symm.trans savedSP),gt.trans (gp.trans savedGP),tt.trans (tp.trans savedTP),?_⟩
    intro i;have I:=i.isLt
    have old:=saved i;rw [U] at old;rw [live.stack]
    apply Eq.trans _ old;apply both;intro rng hr
    simp only [qRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> right <;> dsimp only <;> simp only [BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega
  have allHigh (j : Nat) (room : j<173) : t.getWord32 (highSlot sp j)=.ofNat 32 (F5Caps2833.Wire.hi m j) := by
    cases j with
    | zero =>exact live.saltDigit
    | succ k =>exact qhold_high bounds both pack.nodes.digits _ (by omega) (by omega)
  have more (i : BitIndex) (h : has m0 i) : has m2 i := moreS i (moreQ i h)
  have nlow : covers m2 0 19264 := covers_more pack.nodes.lowBits more
  have qs : covers m2 19264 384 := covers_more quot.span moreS
  have par : covers m2 19760 136 := covers_more pack.nodes.parityBits more
  have lo : covers m2 0 19648 := covers_join nlow qs
  have sl : covers m2 0 19760 := covers_join lo live.saltLow
  have p : covers m2 0 19896 := covers_join sl par
  exact ⟨t,n+n1+n2,c+c1+n2,m2,(first.trans middle).trans last,by omega,live,allHigh,covers_join p live.parity,
    sign_rom_preserved s t stk rom frame,keep,frame⟩
#print axioms pack_ready
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePut
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def GroupTail : Prop := ∀ (s u : MachineState) (r : Bool) (m : Material) (msk : Mask),
  stackOK s → Valid r m → BankReady s u r m msk →
  ∃ t n c, Steps signImage u n c t ∧ c≤240442 ∧ t.pc=0x2fc4#64 ∧
    intact s t ∧ wireAt t (encode r m) ∧ MemEqOutside (ranges s) s t

theorem steps_le_cost {im : Image} {s t : MachineState} {n c : Nat} (run : Steps im s n c t) : n≤c := by
  induction run with
  | refl => exact le_rfl
  | @step s t u i k c _ _ _ ih =>
    have pos : 1 ≤ instructionCycles i := by unfold instructionCycles;split <;> decide
    omega

theorem pack_of_groups (tail : GroupTail) : PackSpec := by
  intro s r m pos pc stk rom valid atPos route salt data
  obtain ⟨u,n,c,m0,first,cost,ready⟩:=pack_ready s r m pc stk rom valid (atPos.symm ▸ route) salt data
  obtain ⟨v,k,f,next,price,atRestore,kept,buf,frame⟩:=tail s u r m m0 stk valid ready
  obtain ⟨ending,returned,flag,wire,mem⟩:=finish stk atRestore kept buf frame
  have full:Steps signImage s (n+k+16) (c+f+16) _ := (first.trans next).trans ending
  exact ⟨_,_,_,full,steps_le_cost full,by omega,returned,flag,wire,mem⟩
#print axioms pack_of_groups
end ShrincsGolfCandidate.Caps2833.WirePack
end
