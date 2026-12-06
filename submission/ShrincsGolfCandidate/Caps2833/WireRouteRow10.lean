import ShrincsGolfCandidate.Caps2833.WirePackSaltWrites
import ShrincsGolfCandidate.Caps2833.WirePackSimplexSegments
import ShrincsGolfCandidate.Caps2833.WireAppend
import ShrincsGolfCandidate.Caps2833.WireDecodeFrame
import ShrincsGolfCandidate.Caps2833.Verify.Code
import ShrincsGolfCandidate.Caps2833.WireLimb
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.WireUnpack
import ShrincsGolfCandidate.Caps2833.WireSalt

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireRoute
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
theorem group10 : ∀ (r : Bool) (i : Fin 12),check r (160+i.val)=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.WireRoute
end

section
namespace ShrincsGolfCandidate.Caps2833.WireRoute
set_option maxHeartbeats 600000
theorem all_checks (r : Bool) (i : Fin 172) : check r i=true := by
  have cap:=i.isLt
  by_cases h0 : i.val<16
  · have K:=group0 r ⟨i.val-0,by omega⟩
    simpa only [show 0+(i.val-0)=i.val by omega] using K
  by_cases h1 : i.val<32
  · have K:=group1 r ⟨i.val-16,by omega⟩
    simpa only [show 16+(i.val-16)=i.val by omega] using K
  by_cases h2 : i.val<48
  · have K:=group2 r ⟨i.val-32,by omega⟩
    simpa only [show 32+(i.val-32)=i.val by omega] using K
  by_cases h3 : i.val<64
  · have K:=group3 r ⟨i.val-48,by omega⟩
    simpa only [show 48+(i.val-48)=i.val by omega] using K
  by_cases h4 : i.val<80
  · have K:=group4 r ⟨i.val-64,by omega⟩
    simpa only [show 64+(i.val-64)=i.val by omega] using K
  by_cases h5 : i.val<96
  · have K:=group5 r ⟨i.val-80,by omega⟩
    simpa only [show 80+(i.val-80)=i.val by omega] using K
  by_cases h6 : i.val<112
  · have K:=group6 r ⟨i.val-96,by omega⟩
    simpa only [show 96+(i.val-96)=i.val by omega] using K
  by_cases h7 : i.val<128
  · have K:=group7 r ⟨i.val-112,by omega⟩
    simpa only [show 112+(i.val-112)=i.val by omega] using K
  by_cases h8 : i.val<144
  · have K:=group8 r ⟨i.val-128,by omega⟩
    simpa only [show 128+(i.val-128)=i.val by omega] using K
  by_cases h9 : i.val<160
  · have K:=group9 r ⟨i.val-144,by omega⟩
    simpa only [show 144+(i.val-144)=i.val by omega] using K
  by_cases h10 : i.val<172
  · have K:=group10 r ⟨i.val-160,by omega⟩
    simpa only [show 160+(i.val-160)=i.val by omega] using K
  omega
end ShrincsGolfCandidate.Caps2833.WireRoute
end

section
namespace ShrincsGolfCandidate.Caps2833.WireRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833 F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 24000

def ReadsAt (i : Nat) (s : MachineState) := s.pc=0x1e00#64 ∧
  s.getReg .x13=BitVec.ofNat 64 (545-32*i) ∧ s.getReg .x14=.ofNat 64 (19897+32*i) ∧
  s.getReg .x15=354 ∧ s.getReg .x16=65 ∧ s.getReg .x17=0xffffffffffffffff#64

theorem seed_eq {s : MachineState} {i : Nat} (h : ReadsAt i s) : (seed i).toState s 0x1e00=s := by
  obtain ⟨pc,a,b,c,d,e⟩:=h
  apply MachineState.ext' (a:=(seed i).toState s 0x1e00) (b:=s) ?_ rfl rfl pc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact a.symm | exact b.symm | exact c.symm | exact d.symm | exact e.symm

def merged (s : MachineState) (i : Nat) : Word :=
  let k := (19897+32*i)/64
  let lo := s.getMem (.ofNat 64 (80+8*k))
  if i%2=0 then (s.getMem (.ofNat 64 (80+8*(k+1)))<<<7) ||| (lo>>>57) else lo>>>25

def need (i : Nat) := min 32 (545-32*i)
def masked (w : Word) (n : Nat) := (w &&& ~~~((0xffffffffffffffff#64)<<<n)).truncate 32

def WordRead (i : Nat) := ∀ (s : MachineState),ReadsAt i s →
  ∃ (t : MachineState) (n : Nat), Steps verifyImage s n n t ∧ n≤19 ∧ t.pc=0x1dd8#64 ∧
    t.getReg .x6=merged s i ∧ t.getReg .x5=BitVec.ofNat 64 (need i) ∧
    RegsPreserved [.x5,.x6,.x7,.x28,.x29] s t ∧ (∀ a,t.getMem a=s.getMem a)

theorem masked32 (w : Word) : masked w 32=w.truncate 32 := by
  unfold masked
  change (w &&& 0x00000000ffffffff#64).setWidth 32=w.setWidth 32
  rw [BitVec.setWidth_and];exact BitVec.and_allOnes
theorem masked1 (w : Word) : masked w 1=(w &&& 1#64).truncate 32 := by rfl

private theorem below_pow_range (x n k w : Nat) (room : k+w≤n) :
    (x%2^n / 2^k)%2^w=x/2^k%2^w := by
  have P : (2:Nat)^n=2^k*2^(n-k) := by rw [←pow_add];congr 1;omega
  rw [P,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega))]

private theorem ordinary_digit (r : Raw) (i : Nat) (hi : i<17) :
    saltGroup r/(2^32)^i%2^32=r.toNat/2^(19897+32*i)%2^32 := by
  unfold saltGroup
  rw [←pow_mul,below_pow_range _ _ _ _ (by omega),Nat.div_div_eq_div_mul,←pow_add]

private theorem final_digit (r : Raw) :
    saltGroup r/(2^32)^17%2^32=r.toNat/2^(19897+32*17)%2 := by
  unfold saltGroup
  rw [←pow_mul,show (2:Nat)^545=2^(32*17)*2 from rfl,Nat.mod_mul_right_div_self]
  rw [Nat.mod_eq_of_lt (by have q:=Nat.mod_lt (r.toNat/2^19897/2^(32*17)) (by decide : 0<2);omega),
    Nat.div_div_eq_div_mul,←pow_add]

theorem merged_eq {s : MachineState} {r : Raw} (raw : wireAt s r) (i : Fin 18) :
    (masked (merged s i.val) (need i.val)).toNat=
      saltGroup r / (2^32)^i.val % 2^32 := by
  have I := i.isLt
  let k := (19897+32*i.val)/64
  have lk : k<354 := by dsimp [k];omega
  have hk : k+1<354 := by dsimp [k];omega
  have lo := raw_word raw k lk
  have hi := raw_word raw (k+1) hk
  have ad (j : Nat) : (80#64+BitVec.ofNat 64 (8*j))=BitVec.ofNat 64 (80+8*j) := by bv_omega
  rw [ad] at lo hi
  unfold merged
  by_cases z : i.val=17
  · have K : k=319 := by dsimp [k];omega
    have pe : i.val%2≠0 := by omega
    rw [if_neg pe,show need i.val=1 by unfold need;omega,masked1,lo,last32]
    rw [K,z,final_digit]
    simp [BitVec.toNat_setWidth,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
    exact lt_trans (Nat.mod_lt _ (by decide : 0<2)) (by decide)
  · have n : need i.val=32 := by unfold need;omega
    rw [ordinary_digit r _ (by omega)]
    by_cases ev : i.val%2=0
    · have off : 64*k+57=19897+32*i.val := by dsimp [k];omega
      rw [if_pos ev,n,masked32,hi,lo,show 64*(k+1)=64*k+64 by omega,BitVec.or_comm,cross32,
        BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,off]
    · have off : 64*k+25=19897+32*i.val := by dsimp [k];omega
      rw [if_neg ev,n,masked32,lo,within32,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,off]
#print axioms merged_eq
end ShrincsGolfCandidate.Caps2833.WireRows
end

section
namespace ShrincsGolfCandidate.Caps2833.WireRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
shrincs_block reading0 := fixed 0
theorem steps0 (s : MachineState) : Steps verifyImage ((seed 0).toState s 0x1e00) 19 19 (reading0.res.toState s) := fixed_run reading0 s (by trivial)
theorem words0 (s : MachineState) : (reading0.res.toState s).getReg .x6=((s.getMem 2568#64 <<< 7) ||| (s.getMem 2560#64 >>> 57)) ∧ (reading0.res.toState s).getReg .x5=32 ∧ (reading0.res.toState s).pc=0x1dd8#64 := by
  simp only [Result.toState_getReg,Result.toState_pc,reading0.res,RegFile.get,E.eval,BinOp.eval]
  exact ⟨rfl,rfl,True.intro⟩

theorem word_read0 : WordRead 0 := by
  intro s head
  have H := steps0 s
  rw [seed_eq head] at H
  obtain ⟨rx,width,pc⟩:=words0 s
  refine ⟨_,19,H,by decide,pc,rx,width,?_,fun _=>rfl⟩
  intro reg hr
  have eq : (reading0.res.toState s).getReg reg=((seed 0).toState s 0x1e00).getReg reg := by
    cases reg <;> first | rfl | exact (hr (by decide)).elim
  rw [seed_eq head] at eq
  exact eq
shrincs_block reading1 := fixed 1
theorem steps1 (s : MachineState) : Steps verifyImage ((seed 1).toState s 0x1e00) 12 12 (reading1.res.toState s) := fixed_run reading1 s (by trivial)
theorem words1 (s : MachineState) : (reading1.res.toState s).getReg .x6=(s.getMem 2568#64 >>> 25) ∧ (reading1.res.toState s).getReg .x5=32 ∧ (reading1.res.toState s).pc=0x1dd8#64 := by
  simp only [Result.toState_getReg,Result.toState_pc,reading1.res,RegFile.get,E.eval,BinOp.eval]
  exact ⟨rfl,rfl,True.intro⟩

theorem word_read1 : WordRead 1 := by
  intro s head
  have H := steps1 s
  rw [seed_eq head] at H
  obtain ⟨rx,width,pc⟩:=words1 s
  refine ⟨_,12,H,by decide,pc,rx,width,?_,fun _=>rfl⟩
  intro reg hr
  have eq : (reading1.res.toState s).getReg reg=((seed 1).toState s 0x1e00).getReg reg := by
    cases reg <;> first | rfl | exact (hr (by decide)).elim
  rw [seed_eq head] at eq
  exact eq
shrincs_block reading2 := fixed 2
theorem steps2 (s : MachineState) : Steps verifyImage ((seed 2).toState s 0x1e00) 19 19 (reading2.res.toState s) := fixed_run reading2 s (by trivial)
theorem words2 (s : MachineState) : (reading2.res.toState s).getReg .x6=((s.getMem 2576#64 <<< 7) ||| (s.getMem 2568#64 >>> 57)) ∧ (reading2.res.toState s).getReg .x5=32 ∧ (reading2.res.toState s).pc=0x1dd8#64 := by
  simp only [Result.toState_getReg,Result.toState_pc,reading2.res,RegFile.get,E.eval,BinOp.eval]
  exact ⟨rfl,rfl,True.intro⟩

theorem word_read2 : WordRead 2 := by
  intro s head
  have H := steps2 s
  rw [seed_eq head] at H
  obtain ⟨rx,width,pc⟩:=words2 s
  refine ⟨_,19,H,by decide,pc,rx,width,?_,fun _=>rfl⟩
  intro reg hr
  have eq : (reading2.res.toState s).getReg reg=((seed 2).toState s 0x1e00).getReg reg := by
    cases reg <;> first | rfl | exact (hr (by decide)).elim
  rw [seed_eq head] at eq
  exact eq
shrincs_block reading3 := fixed 3
theorem steps3 (s : MachineState) : Steps verifyImage ((seed 3).toState s 0x1e00) 12 12 (reading3.res.toState s) := fixed_run reading3 s (by trivial)
theorem words3 (s : MachineState) : (reading3.res.toState s).getReg .x6=(s.getMem 2576#64 >>> 25) ∧ (reading3.res.toState s).getReg .x5=32 ∧ (reading3.res.toState s).pc=0x1dd8#64 := by
  simp only [Result.toState_getReg,Result.toState_pc,reading3.res,RegFile.get,E.eval,BinOp.eval]
  exact ⟨rfl,rfl,True.intro⟩

theorem word_read3 : WordRead 3 := by
  intro s head
  have H := steps3 s
  rw [seed_eq head] at H
  obtain ⟨rx,width,pc⟩:=words3 s
  refine ⟨_,12,H,by decide,pc,rx,width,?_,fun _=>rfl⟩
  intro reg hr
  have eq : (reading3.res.toState s).getReg reg=((seed 3).toState s 0x1e00).getReg reg := by
    cases reg <;> first | rfl | exact (hr (by decide)).elim
  rw [seed_eq head] at eq
  exact eq
shrincs_block reading4 := fixed 4
theorem steps4 (s : MachineState) : Steps verifyImage ((seed 4).toState s 0x1e00) 19 19 (reading4.res.toState s) := fixed_run reading4 s (by trivial)
theorem words4 (s : MachineState) : (reading4.res.toState s).getReg .x6=((s.getMem 2584#64 <<< 7) ||| (s.getMem 2576#64 >>> 57)) ∧ (reading4.res.toState s).getReg .x5=32 ∧ (reading4.res.toState s).pc=0x1dd8#64 := by
  simp only [Result.toState_getReg,Result.toState_pc,reading4.res,RegFile.get,E.eval,BinOp.eval]
  exact ⟨rfl,rfl,True.intro⟩

theorem word_read4 : WordRead 4 := by
  intro s head
  have H := steps4 s
  rw [seed_eq head] at H
  obtain ⟨rx,width,pc⟩:=words4 s
  refine ⟨_,19,H,by decide,pc,rx,width,?_,fun _=>rfl⟩
  intro reg hr
  have eq : (reading4.res.toState s).getReg reg=((seed 4).toState s 0x1e00).getReg reg := by
    cases reg <;> first | rfl | exact (hr (by decide)).elim
  rw [seed_eq head] at eq
  exact eq
shrincs_block reading5 := fixed 5
theorem steps5 (s : MachineState) : Steps verifyImage ((seed 5).toState s 0x1e00) 12 12 (reading5.res.toState s) := fixed_run reading5 s (by trivial)
theorem words5 (s : MachineState) : (reading5.res.toState s).getReg .x6=(s.getMem 2584#64 >>> 25) ∧ (reading5.res.toState s).getReg .x5=32 ∧ (reading5.res.toState s).pc=0x1dd8#64 := by
  simp only [Result.toState_getReg,Result.toState_pc,reading5.res,RegFile.get,E.eval,BinOp.eval]
  exact ⟨rfl,rfl,True.intro⟩

theorem word_read5 : WordRead 5 := by
  intro s head
  have H := steps5 s
  rw [seed_eq head] at H
  obtain ⟨rx,width,pc⟩:=words5 s
  refine ⟨_,12,H,by decide,pc,rx,width,?_,fun _=>rfl⟩
  intro reg hr
  have eq : (reading5.res.toState s).getReg reg=((seed 5).toState s 0x1e00).getReg reg := by
    cases reg <;> first | rfl | exact (hr (by decide)).elim
  rw [seed_eq head] at eq
  exact eq
end ShrincsGolfCandidate.Caps2833.WireRows
end

section
namespace ShrincsGolfCandidate.Caps2833.WireRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
shrincs_block reading6 := fixed 6
theorem steps6 (s : MachineState) : Steps verifyImage ((seed 6).toState s 0x1e00) 19 19 (reading6.res.toState s) := fixed_run reading6 s (by trivial)
theorem words6 (s : MachineState) : (reading6.res.toState s).getReg .x6=((s.getMem 2592#64 <<< 7) ||| (s.getMem 2584#64 >>> 57)) ∧ (reading6.res.toState s).getReg .x5=32 ∧ (reading6.res.toState s).pc=0x1dd8#64 := by
  simp only [Result.toState_getReg,Result.toState_pc,reading6.res,RegFile.get,E.eval,BinOp.eval]
  exact ⟨rfl,rfl,True.intro⟩

theorem word_read6 : WordRead 6 := by
  intro s head
  have H := steps6 s
  rw [seed_eq head] at H
  obtain ⟨rx,width,pc⟩:=words6 s
  refine ⟨_,19,H,by decide,pc,rx,width,?_,fun _=>rfl⟩
  intro reg hr
  have eq : (reading6.res.toState s).getReg reg=((seed 6).toState s 0x1e00).getReg reg := by
    cases reg <;> first | rfl | exact (hr (by decide)).elim
  rw [seed_eq head] at eq
  exact eq
shrincs_block reading7 := fixed 7
theorem steps7 (s : MachineState) : Steps verifyImage ((seed 7).toState s 0x1e00) 12 12 (reading7.res.toState s) := fixed_run reading7 s (by trivial)
theorem words7 (s : MachineState) : (reading7.res.toState s).getReg .x6=(s.getMem 2592#64 >>> 25) ∧ (reading7.res.toState s).getReg .x5=32 ∧ (reading7.res.toState s).pc=0x1dd8#64 := by
  simp only [Result.toState_getReg,Result.toState_pc,reading7.res,RegFile.get,E.eval,BinOp.eval]
  exact ⟨rfl,rfl,True.intro⟩

theorem word_read7 : WordRead 7 := by
  intro s head
  have H := steps7 s
  rw [seed_eq head] at H
  obtain ⟨rx,width,pc⟩:=words7 s
  refine ⟨_,12,H,by decide,pc,rx,width,?_,fun _=>rfl⟩
  intro reg hr
  have eq : (reading7.res.toState s).getReg reg=((seed 7).toState s 0x1e00).getReg reg := by
    cases reg <;> first | rfl | exact (hr (by decide)).elim
  rw [seed_eq head] at eq
  exact eq
shrincs_block reading8 := fixed 8
theorem steps8 (s : MachineState) : Steps verifyImage ((seed 8).toState s 0x1e00) 19 19 (reading8.res.toState s) := fixed_run reading8 s (by trivial)
theorem words8 (s : MachineState) : (reading8.res.toState s).getReg .x6=((s.getMem 2600#64 <<< 7) ||| (s.getMem 2592#64 >>> 57)) ∧ (reading8.res.toState s).getReg .x5=32 ∧ (reading8.res.toState s).pc=0x1dd8#64 := by
  simp only [Result.toState_getReg,Result.toState_pc,reading8.res,RegFile.get,E.eval,BinOp.eval]
  exact ⟨rfl,rfl,True.intro⟩

theorem word_read8 : WordRead 8 := by
  intro s head
  have H := steps8 s
  rw [seed_eq head] at H
  obtain ⟨rx,width,pc⟩:=words8 s
  refine ⟨_,19,H,by decide,pc,rx,width,?_,fun _=>rfl⟩
  intro reg hr
  have eq : (reading8.res.toState s).getReg reg=((seed 8).toState s 0x1e00).getReg reg := by
    cases reg <;> first | rfl | exact (hr (by decide)).elim
  rw [seed_eq head] at eq
  exact eq
shrincs_block reading9 := fixed 9
theorem steps9 (s : MachineState) : Steps verifyImage ((seed 9).toState s 0x1e00) 12 12 (reading9.res.toState s) := fixed_run reading9 s (by trivial)
theorem words9 (s : MachineState) : (reading9.res.toState s).getReg .x6=(s.getMem 2600#64 >>> 25) ∧ (reading9.res.toState s).getReg .x5=32 ∧ (reading9.res.toState s).pc=0x1dd8#64 := by
  simp only [Result.toState_getReg,Result.toState_pc,reading9.res,RegFile.get,E.eval,BinOp.eval]
  exact ⟨rfl,rfl,True.intro⟩

theorem word_read9 : WordRead 9 := by
  intro s head
  have H := steps9 s
  rw [seed_eq head] at H
  obtain ⟨rx,width,pc⟩:=words9 s
  refine ⟨_,12,H,by decide,pc,rx,width,?_,fun _=>rfl⟩
  intro reg hr
  have eq : (reading9.res.toState s).getReg reg=((seed 9).toState s 0x1e00).getReg reg := by
    cases reg <;> first | rfl | exact (hr (by decide)).elim
  rw [seed_eq head] at eq
  exact eq
shrincs_block reading10 := fixed 10
theorem steps10 (s : MachineState) : Steps verifyImage ((seed 10).toState s 0x1e00) 19 19 (reading10.res.toState s) := fixed_run reading10 s (by trivial)
theorem words10 (s : MachineState) : (reading10.res.toState s).getReg .x6=((s.getMem 2608#64 <<< 7) ||| (s.getMem 2600#64 >>> 57)) ∧ (reading10.res.toState s).getReg .x5=32 ∧ (reading10.res.toState s).pc=0x1dd8#64 := by
  simp only [Result.toState_getReg,Result.toState_pc,reading10.res,RegFile.get,E.eval,BinOp.eval]
  exact ⟨rfl,rfl,True.intro⟩

theorem word_read10 : WordRead 10 := by
  intro s head
  have H := steps10 s
  rw [seed_eq head] at H
  obtain ⟨rx,width,pc⟩:=words10 s
  refine ⟨_,19,H,by decide,pc,rx,width,?_,fun _=>rfl⟩
  intro reg hr
  have eq : (reading10.res.toState s).getReg reg=((seed 10).toState s 0x1e00).getReg reg := by
    cases reg <;> first | rfl | exact (hr (by decide)).elim
  rw [seed_eq head] at eq
  exact eq
shrincs_block reading11 := fixed 11
theorem steps11 (s : MachineState) : Steps verifyImage ((seed 11).toState s 0x1e00) 12 12 (reading11.res.toState s) := fixed_run reading11 s (by trivial)
theorem words11 (s : MachineState) : (reading11.res.toState s).getReg .x6=(s.getMem 2608#64 >>> 25) ∧ (reading11.res.toState s).getReg .x5=32 ∧ (reading11.res.toState s).pc=0x1dd8#64 := by
  simp only [Result.toState_getReg,Result.toState_pc,reading11.res,RegFile.get,E.eval,BinOp.eval]
  exact ⟨rfl,rfl,True.intro⟩

theorem word_read11 : WordRead 11 := by
  intro s head
  have H := steps11 s
  rw [seed_eq head] at H
  obtain ⟨rx,width,pc⟩:=words11 s
  refine ⟨_,12,H,by decide,pc,rx,width,?_,fun _=>rfl⟩
  intro reg hr
  have eq : (reading11.res.toState s).getReg reg=((seed 11).toState s 0x1e00).getReg reg := by
    cases reg <;> first | rfl | exact (hr (by decide)).elim
  rw [seed_eq head] at eq
  exact eq
end ShrincsGolfCandidate.Caps2833.WireRows
end

section
namespace ShrincsGolfCandidate.Caps2833.WireRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
shrincs_block reading12 := fixed 12
theorem steps12 (s : MachineState) : Steps verifyImage ((seed 12).toState s 0x1e00) 19 19 (reading12.res.toState s) := fixed_run reading12 s (by trivial)
theorem words12 (s : MachineState) : (reading12.res.toState s).getReg .x6=((s.getMem 2616#64 <<< 7) ||| (s.getMem 2608#64 >>> 57)) ∧ (reading12.res.toState s).getReg .x5=32 ∧ (reading12.res.toState s).pc=0x1dd8#64 := by
  simp only [Result.toState_getReg,Result.toState_pc,reading12.res,RegFile.get,E.eval,BinOp.eval]
  exact ⟨rfl,rfl,True.intro⟩

theorem word_read12 : WordRead 12 := by
  intro s head
  have H := steps12 s
  rw [seed_eq head] at H
  obtain ⟨rx,width,pc⟩:=words12 s
  refine ⟨_,19,H,by decide,pc,rx,width,?_,fun _=>rfl⟩
  intro reg hr
  have eq : (reading12.res.toState s).getReg reg=((seed 12).toState s 0x1e00).getReg reg := by
    cases reg <;> first | rfl | exact (hr (by decide)).elim
  rw [seed_eq head] at eq
  exact eq
shrincs_block reading13 := fixed 13
theorem steps13 (s : MachineState) : Steps verifyImage ((seed 13).toState s 0x1e00) 12 12 (reading13.res.toState s) := fixed_run reading13 s (by trivial)
theorem words13 (s : MachineState) : (reading13.res.toState s).getReg .x6=(s.getMem 2616#64 >>> 25) ∧ (reading13.res.toState s).getReg .x5=32 ∧ (reading13.res.toState s).pc=0x1dd8#64 := by
  simp only [Result.toState_getReg,Result.toState_pc,reading13.res,RegFile.get,E.eval,BinOp.eval]
  exact ⟨rfl,rfl,True.intro⟩

theorem word_read13 : WordRead 13 := by
  intro s head
  have H := steps13 s
  rw [seed_eq head] at H
  obtain ⟨rx,width,pc⟩:=words13 s
  refine ⟨_,12,H,by decide,pc,rx,width,?_,fun _=>rfl⟩
  intro reg hr
  have eq : (reading13.res.toState s).getReg reg=((seed 13).toState s 0x1e00).getReg reg := by
    cases reg <;> first | rfl | exact (hr (by decide)).elim
  rw [seed_eq head] at eq
  exact eq
shrincs_block reading14 := fixed 14
theorem steps14 (s : MachineState) : Steps verifyImage ((seed 14).toState s 0x1e00) 19 19 (reading14.res.toState s) := fixed_run reading14 s (by trivial)
theorem words14 (s : MachineState) : (reading14.res.toState s).getReg .x6=((s.getMem 2624#64 <<< 7) ||| (s.getMem 2616#64 >>> 57)) ∧ (reading14.res.toState s).getReg .x5=32 ∧ (reading14.res.toState s).pc=0x1dd8#64 := by
  simp only [Result.toState_getReg,Result.toState_pc,reading14.res,RegFile.get,E.eval,BinOp.eval]
  exact ⟨rfl,rfl,True.intro⟩

theorem word_read14 : WordRead 14 := by
  intro s head
  have H := steps14 s
  rw [seed_eq head] at H
  obtain ⟨rx,width,pc⟩:=words14 s
  refine ⟨_,19,H,by decide,pc,rx,width,?_,fun _=>rfl⟩
  intro reg hr
  have eq : (reading14.res.toState s).getReg reg=((seed 14).toState s 0x1e00).getReg reg := by
    cases reg <;> first | rfl | exact (hr (by decide)).elim
  rw [seed_eq head] at eq
  exact eq
shrincs_block reading15 := fixed 15
theorem steps15 (s : MachineState) : Steps verifyImage ((seed 15).toState s 0x1e00) 12 12 (reading15.res.toState s) := fixed_run reading15 s (by trivial)
theorem words15 (s : MachineState) : (reading15.res.toState s).getReg .x6=(s.getMem 2624#64 >>> 25) ∧ (reading15.res.toState s).getReg .x5=32 ∧ (reading15.res.toState s).pc=0x1dd8#64 := by
  simp only [Result.toState_getReg,Result.toState_pc,reading15.res,RegFile.get,E.eval,BinOp.eval]
  exact ⟨rfl,rfl,True.intro⟩

theorem word_read15 : WordRead 15 := by
  intro s head
  have H := steps15 s
  rw [seed_eq head] at H
  obtain ⟨rx,width,pc⟩:=words15 s
  refine ⟨_,12,H,by decide,pc,rx,width,?_,fun _=>rfl⟩
  intro reg hr
  have eq : (reading15.res.toState s).getReg reg=((seed 15).toState s 0x1e00).getReg reg := by
    cases reg <;> first | rfl | exact (hr (by decide)).elim
  rw [seed_eq head] at eq
  exact eq
shrincs_block reading16 := fixed 16
theorem steps16 (s : MachineState) : Steps verifyImage ((seed 16).toState s 0x1e00) 19 19 (reading16.res.toState s) := fixed_run reading16 s (by trivial)
theorem words16 (s : MachineState) : (reading16.res.toState s).getReg .x6=((s.getMem 2632#64 <<< 7) ||| (s.getMem 2624#64 >>> 57)) ∧ (reading16.res.toState s).getReg .x5=32 ∧ (reading16.res.toState s).pc=0x1dd8#64 := by
  simp only [Result.toState_getReg,Result.toState_pc,reading16.res,RegFile.get,E.eval,BinOp.eval]
  exact ⟨rfl,rfl,True.intro⟩

theorem word_read16 : WordRead 16 := by
  intro s head
  have H := steps16 s
  rw [seed_eq head] at H
  obtain ⟨rx,width,pc⟩:=words16 s
  refine ⟨_,19,H,by decide,pc,rx,width,?_,fun _=>rfl⟩
  intro reg hr
  have eq : (reading16.res.toState s).getReg reg=((seed 16).toState s 0x1e00).getReg reg := by
    cases reg <;> first | rfl | exact (hr (by decide)).elim
  rw [seed_eq head] at eq
  exact eq
shrincs_block reading17 := fixed 17
theorem steps17 (s : MachineState) : Steps verifyImage ((seed 17).toState s 0x1e00) 11 11 (reading17.res.toState s) := fixed_run reading17 s (by trivial)
theorem words17 (s : MachineState) : (reading17.res.toState s).getReg .x6=(s.getMem 2632#64 >>> 25) ∧ (reading17.res.toState s).getReg .x5=1 ∧ (reading17.res.toState s).pc=0x1dd8#64 := by
  simp only [Result.toState_getReg,Result.toState_pc,reading17.res,RegFile.get,E.eval,BinOp.eval]
  exact ⟨rfl,rfl,True.intro⟩

theorem word_read17 : WordRead 17 := by
  intro s head
  have H := steps17 s
  rw [seed_eq head] at H
  obtain ⟨rx,width,pc⟩:=words17 s
  refine ⟨_,11,H,by decide,pc,rx,width,?_,fun _=>rfl⟩
  intro reg hr
  have eq : (reading17.res.toState s).getReg reg=((seed 17).toState s 0x1e00).getReg reg := by
    cases reg <;> first | rfl | exact (hr (by decide)).elim
  rw [seed_eq head] at eq
  exact eq
end ShrincsGolfCandidate.Caps2833.WireRows
end

section
namespace ShrincsGolfCandidate.Caps2833.WireRows
theorem allRead (i : Fin 18) : WordRead i.val := by
  fin_cases i
  · exact word_read0
  · exact word_read1
  · exact word_read2
  · exact word_read3
  · exact word_read4
  · exact word_read5
  · exact word_read6
  · exact word_read7
  · exact word_read8
  · exact word_read9
  · exact word_read10
  · exact word_read11
  · exact word_read12
  · exact word_read13
  · exact word_read14
  · exact word_read15
  · exact word_read16
  · exact word_read17
end ShrincsGolfCandidate.Caps2833.WireRows
end

section
namespace ShrincsGolfCandidate.Caps2833.WireSaltStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

def baseWords : List (BitVec 32) := [0xfb010113#32,0x00000593#32,0x00001537#32,0xb605051b#32,0x01200613#32,0x04c12623#32,0x00010613#32,0x22100693#32,0x00005737#32,0xdb970713#32,0x16200793#32,0x04100813#32,0xfff00893#32,0x0400006f#32]
theorem baseCode : CodeAt verifyImage 0x1d8c#64 baseWords :=
  Verify.Code.codeAt 867 baseWords (by decide) (by decide +kernel)
shrincs_block baseSym := symRun {} baseWords 0x1d8c#64 15
abbrev baseState (s : MachineState) := baseSym.res.toState s
theorem base_steps (s : MachineState) (p : s.pc = 0x1d8c#64) (mem : baseSym.res.obligs s) :
    Steps verifyImage s 14 14 (baseState s) := symRun_sound baseSym baseCode s p mem

def setupWords : List (BitVec 32) := [0x00229613#32,0x00ffb697#32,0x8346b683#32,0xffc10713#32,0xffff77b7#32,0x31178793#32]
theorem setupCode : CodeAt verifyImage 0x1e50#64 setupWords :=
  Verify.Code.codeAt 916 setupWords (by decide) (by decide +kernel)
shrincs_block setupSym := symRun {} setupWords 0x1e50#64 7
abbrev setupState (s : MachineState) := setupSym.res.toState s
theorem setup_steps (s : MachineState) (p : s.pc = 0x1e50#64) (mem : setupSym.res.obligs s) :
    Steps verifyImage s 6 6 (setupState s) := symRun_sound setupSym setupCode s p mem

def limbBranchWords : List (BitVec 32) := [0xfc061ce3#32]
theorem limbBranchCode : CodeAt verifyImage 0x1e90#64 limbBranchWords :=
  Verify.Code.codeAt 932 limbBranchWords (by decide) (by decide +kernel)
shrincs_block limbBranchSym := symRun {} limbBranchWords 0x1e90#64 2
abbrev limbBranchState (s : MachineState) := limbBranchSym.res.toState s
theorem limbBranch_steps (s : MachineState) (p : s.pc = 0x1e90#64) (mem : limbBranchSym.res.obligs s) :
    Steps verifyImage s 1 1 (limbBranchState s) := symRun_sound limbBranchSym limbBranchCode s p mem

def trimHeadWords : List (BitVec 32) := [0x04c12603#32,0x02060863#32]
theorem trimHeadCode : CodeAt verifyImage 0x1e94#64 trimHeadWords :=
  Verify.Code.codeAt 933 trimHeadWords (by decide) (by decide +kernel)
shrincs_block trimHeadSym := symRun {} trimHeadWords 0x1e94#64 3
abbrev trimHeadState (s : MachineState) := trimHeadSym.res.toState s
theorem trimHead_steps (s : MachineState) (p : s.pc = 0x1e94#64) (mem : trimHeadSym.res.obligs s) :
    Steps verifyImage s 2 2 (trimHeadState s) := symRun_sound trimHeadSym trimHeadCode s p mem

def trimInitWords : List (BitVec 32) := [0xfff60613#32,0x00010693#32,0xfff00713#32]
theorem trimInitCode : CodeAt verifyImage 0x1e9c#64 trimInitWords :=
  Verify.Code.codeAt 935 trimInitWords (by decide) (by decide +kernel)
shrincs_block trimInitSym := symRun {} trimInitWords 0x1e9c#64 4
abbrev trimInitState (s : MachineState) := trimInitSym.res.toState s
theorem trimInit_steps (s : MachineState) (p : s.pc = 0x1e9c#64) (mem : trimInitSym.res.obligs s) :
    Steps verifyImage s 3 3 (trimInitState s) := symRun_sound trimInitSym trimInitCode s p mem

def trimTestWords : List (BitVec 32) := [0x02061793#32,0x01e7d793#32,0x00f687b3#32,0x0007a783#32,0x00079863#32]
theorem trimTestCode : CodeAt verifyImage 0x1ea8#64 trimTestWords :=
  Verify.Code.codeAt 938 trimTestWords (by decide) (by decide +kernel)
shrincs_block trimTestSym := symRun {} trimTestWords 0x1ea8#64 6
abbrev trimTestState (s : MachineState) := trimTestSym.res.toState s
theorem trimTest_steps (s : MachineState) (p : s.pc = 0x1ea8#64) (mem : trimTestSym.res.obligs s) :
    Steps verifyImage s 5 5 (trimTestState s) := symRun_sound trimTestSym trimTestCode s p mem

def trimDecWords : List (BitVec 32) := [0x04c12623#32,0xfff6061b#32,0xfee612e3#32]
theorem trimDecCode : CodeAt verifyImage 0x1ebc#64 trimDecWords :=
  Verify.Code.codeAt 943 trimDecWords (by decide) (by decide +kernel)
shrincs_block trimDecSym := symRun {} trimDecWords 0x1ebc#64 4
abbrev trimDecState (s : MachineState) := trimDecSym.res.toState s
theorem trimDec_steps (s : MachineState) (p : s.pc = 0x1ebc#64) (mem : trimDecSym.res.obligs s) :
    Steps verifyImage s 3 3 (trimDecState s) := symRun_sound trimDecSym trimDecCode s p mem

end ShrincsGolfCandidate.Caps2833.WireSaltStart
end

section
namespace ShrincsGolfCandidate.Caps2833.WireSaltStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 70000
set_option maxRecDepth 8192

theorem setup_closed (s : MachineState) (p : s.pc=0x1e50#64) :
    Steps verifyImage s 6 6 (setupState s) := by
  apply setup_steps _ p
  simp [Result.obligs,setupSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] <;> decide +kernel

theorem limbBranch_closed (s : MachineState) (p : s.pc=0x1e90#64) :
    Steps verifyImage s 1 1 (limbBranchState s) := limbBranch_steps _ p (by trivial)

theorem limbBranch_pc (s : MachineState) :
    (limbBranchState s).pc=(if s.getReg .x12 = 0 then 0x1e94#64 else 0x1e68#64) := by
  change (if !((s.getReg .x12)==0#64) then 0x1e68#64 else 0x1e94#64)=_
  by_cases e:s.getReg .x12=0 <;> simp [e]

#print axioms setup_closed
end ShrincsGolfCandidate.Caps2833.WireSaltStart
end

section
namespace ShrincsGolfCandidate.Caps2833.WireSaltEnd
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def loadWords : List (BitVec 32) := [0xea754603#32,0x00159693#32,0xe8853703#32,0xe9053783#32,0x00167613#32,0x00d66633#32,0x54e53023#32,0x01079793#32,0x0107d793#32,0x03061613#32,0x00f66633#32,0x54c53423#32,0x02159593#32,0x0305d593#32,0x54b53823#32,0x00059863#32]
theorem loadCode : CodeAt verifyImage 0x1ec8#64 loadWords :=
  Verify.Code.codeAt 946 loadWords (by decide) (by decide +kernel)
shrincs_block loadSym := symRun {} loadWords 0x1ec8#64 17
abbrev loadState (s : MachineState) := loadSym.res.toState s
theorem load_steps (s : MachineState) (p : s.pc = 0x1ec8#64) (hb : s.getReg .x10=0xb60#64) :
    Steps verifyImage s 16 16 (loadState s) := by
  apply symRun_sound loadSym loadCode s p
  simp [Result.obligs,loadSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hb] <;> decide +kernel

def zeroWords : List (BitVec 32) := [0x00000513#32,0x05010113#32,0x00008067#32]
theorem zeroCode : CodeAt verifyImage 0x1f08#64 zeroWords :=
  Verify.Code.codeAt 962 zeroWords (by decide) (by decide +kernel)
shrincs_block zeroSym := symRun {} zeroWords 0x1f08#64 4
abbrev zeroState (s : MachineState) := zeroSym.res.toState s
theorem zero_steps (s : MachineState) (p : s.pc = 0x1f08#64) :
    Steps verifyImage s 3 3 (zeroState s) := by
  apply symRun_sound zeroSym zeroCode s p
  simp [Result.obligs,zeroSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] <;> decide +kernel

def highWords : List (BitVec 32) := [0x54853503#32,0x00cef5b7#32,0x02559593#32,0xfff58593#32,0x00a5b533#32,0x05010113#32,0x00008067#32]
theorem highCode : CodeAt verifyImage 0x1f14#64 highWords :=
  Verify.Code.codeAt 965 highWords (by decide) (by decide +kernel)
shrincs_block highSym := symRun {} highWords 0x1f14#64 8
abbrev highState (s : MachineState) := highSym.res.toState s
theorem high_steps (s : MachineState) (p : s.pc = 0x1f14#64) (hb : s.getReg .x10=0xb60#64) :
    Steps verifyImage s 7 7 (highState s) := by
  apply symRun_sound highSym highCode s p
  simp [Result.obligs,highSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hb] <;> decide +kernel

theorem zero_exit (s : MachineState) : (zeroState s).getReg .x10=0 ∧
    (zeroState s).getReg .x2=s.getReg .x2+80 ∧ (zeroState s).pc=(s.getReg .x1 &&& 0xfffffffffffffffe#64) :=
  ⟨rfl,rfl,rfl⟩
theorem high_sp (s : MachineState) : (highState s).getReg .x2=s.getReg .x2+80 ∧
    (highState s).pc=(s.getReg .x1 &&& 0xfffffffffffffffe#64) := ⟨rfl,rfl⟩
theorem zero_frame (s : MachineState) (a : Word) : (zeroState s).getMem a=s.getMem a := rfl
theorem high_frame (s : MachineState) (a : Word) : (highState s).getMem a=s.getMem a := rfl
#print axioms load_steps
#print axioms high_steps
end ShrincsGolfCandidate.Caps2833.WireSaltEnd
end

section
namespace ShrincsGolfCandidate.Caps2833.WireSaltEnd
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def rawMid (a d : Word) (e : BitVec 8) : Word :=
  ((((e.zeroExtend 64 &&& 1) ||| (d <<< 1)) <<< 48) ||| ((a <<< 16) >>> 16))

def rawHigh (d : Word) := (d <<< 33) >>> 48

private theorem join_low {k : Nat} (x : BitVec k) (v : Word) :
    x.zeroExtend 64 ||| (v <<< k) = x.zeroExtend 64 + (v <<< k) := by
  apply (BitVec.add_eq_or_of_and_eq_zero _ _ ?_).symm
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  by_cases small : i<k
  · have below : ¬ (k ≤ i) := Nat.not_le_of_lt small
    simp [BitVec.getLsbD_shiftLeft, hi, below]
  · have off := BitVec.getLsbD_of_ge x i (by omega : k ≤ i)
    simp [hi,off]

theorem rawMid_nat (a d : Word) (e : BitVec 8) :
    rawMid a d e=BitVec.ofNat 64 (a.toNat%2^48+2^48*(e.toNat%2+2*d.toNat)) := by
  have A : BitVec.ofNat 64 (a.toNat%2^48)=(a.truncate 48).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth] <;> omega
  have E : BitVec.ofNat 64 (e.toNat%2)=(e.truncate 1).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth] <;> omega
  have lo : (a <<< 16) >>> 16=(a.truncate 48).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow] <;> omega
  have edge : (e.zeroExtend 64 &&& (1#64))=(e.truncate 1).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and,BitVec.toNat_setWidth,Nat.and_one_is_mod] <;> omega
  change (((e.zeroExtend 64 &&& (1#64) ||| (d <<< 1)) <<< 48) ||| ((a <<< 16) >>> 16))=_
  rw [lo,edge,join_low (e.truncate 1) d,BitVec.or_comm _ ((a.truncate 48).zeroExtend 64),join_low (a.truncate 48)]
  simp only [BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat,A,E,BitVec.shiftLeft_eq_mul_twoPow]
  rw [BitVec.mul_comm d,BitVec.mul_comm (_+_)]
  rfl

theorem rawHigh_nat (d : Word) (hd : d.toNat<36079) :
    rawHigh d=BitVec.ofNat 64 (d.toNat/2^15) := by
  apply BitVec.eq_of_toNat_eq
  simp [rawHigh,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

def outSeed : SymState := {SymState.init with regs:={RegFile.init with r10:=.c 0xb60#64}}
shrincs_block stores := symRunAux {} loadWords 0x1ec8 16 outSeed
abbrev outState (s : MachineState) := stores.res.toState s
theorem output_seed (s : MachineState) (p : s.pc=0x1ec8#64) (base : s.getReg .x10=0xb60#64) :
    outSeed.toState s 0x1ec8=s := by
  apply MachineState.ext' (a:=outSeed.toState s 0x1ec8) (b:=s) ?_ rfl rfl p.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | exact base.symm | rfl

theorem stores_run (s : MachineState) (p : s.pc=0x1ec8#64) (base : s.getReg .x10=0xb60#64) :
    Steps verifyImage s 16 16 (outState s) := by
  have H := (symRunAux_sound {} verifyImage s _ _ _ outSeed _ stores loadCode
    (by intro o ho;change o∈([] : List Oblig) at ho;cases ho)).1
  rwa [output_seed s p base] at H

theorem output_words (s : MachineState) :
    (outState s).getMem 0x10a0#64 = s.getMem 0x9e8#64 ∧
    (outState s).getMem 0x10a8#64 = rawMid (s.getMem 0x9f0#64) (s.getReg .x11) (s.getByte 0xa07#64) ∧
    (outState s).getMem 0x10b0#64 = rawHigh (s.getReg .x11) := ⟨rfl,rfl,rfl⟩

theorem output_pc (s : MachineState) : (outState s).pc =
    (if rawHigh (s.getReg .x11)=0 then 0x1f08#64 else 0x1f14#64) := by
  change (if !((rawHigh (s.getReg .x11))==0#64) then 0x1f14#64 else 0x1f08#64)=_
  by_cases z : rawHigh (s.getReg .x11)=0 <;> simp [z]

theorem output_frame (s : MachineState) : MemEqOutside [(0x10a0,0x10b8)] s (outState s) := by
  intro a ha
  have outside:=ha (0x10a0,0x10b8) (by simp)
  apply Result.toState_getMem_frame
  intro q h eq
  have inside : (q.1.eval s).toNat≥0x10a0 ∧ (q.1.eval s).toNat<0x10b8 := by
    simp only [stores.res,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h <;> subst q <;> simp only [Addr.eval] <;> decide +kernel
  rw [eq] at outside
  simp only at outside;omega
#print axioms stores_run
#print axioms rawMid_nat
#print axioms output_words
end ShrincsGolfCandidate.Caps2833.WireSaltEnd
end

section
namespace ShrincsGolfCandidate.Caps2833.WireSaltStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

theorem entry_regs (s : MachineState) :
    (baseState s).getReg .x2 = s.getReg .x2 + 0xffffffffffffffb0#64 ∧ (baseState s).pc=0x1e00#64 ∧
    (baseState s).getReg .x10=0xb60#64 ∧ (baseState s).getReg .x11=0 ∧
    (baseState s).getReg .x12=s.getReg .x2+0xffffffffffffffb0#64 ∧ (baseState s).getReg .x13=545 ∧
    (baseState s).getReg .x14=19897 ∧ (baseState s).getReg .x15=354 ∧
    (baseState s).getReg .x16=65 ∧ (baseState s).getReg .x17=0xffffffffffffffff#64 := by
  simp only [baseState,Result.toState_pc,Result.toState_getReg,baseSym.res,RegFile.get,E.eval,BinOp.eval]
  all_goals first | rfl | decide +kernel

theorem setup_state (s : MachineState) :
    (setupState s).pc=0x1e68#64 ∧ (setupState s).getReg .x13=s.getMem 0xffc688#64 ∧
    (setupState s).getReg .x14=s.getReg .x2+0xfffffffffffffffc#64 ∧
    (setupState s).getReg .x15=0xffffffffffff7311#64 := by
  simp only [setupState,Result.toState_pc,Result.toState_getReg,setupSym.res,RegFile.get,E.eval,BinOp.eval]
  all_goals first | rfl | decide +kernel

end ShrincsGolfCandidate.Caps2833.WireSaltStart
end

section
namespace F5Caps2833.Wire.RV
open RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option exponentiation.threshold 24000

def saltLo (r : Raw) := r.toNat/2^19648%2^64
def saltHi (r : Raw) := r.toNat/2^19712%2^48
def saltE (r : Raw) := r.toNat/2^19896%2
def saltCarry (r : Raw) := r.toNat/2^19897%2^545%36079
def saltUpper (r : Raw) := saltHi r+2^48*(saltE r+2*saltCarry r)

theorem salt_lanes (r : Raw) : readSalt (readPlane r)=saltLo r+2^64*saltUpper r := by
  rw [physical_salt_formula]
  have sub : r.toNat/2^19648%2^112=saltLo r+2^64*saltHi r := by
    unfold saltLo saltHi
    rw [show (2:Nat)^112=2^64*2^48 from rfl, Nat.mod_mul,Nat.div_div_eq_div_mul]
    rfl
  rw [sub]
  unfold saltUpper saltE saltCarry
  ring

theorem salt_lanes_bounds (r : Raw) :
    saltLo r<2^64 ∧ saltHi r<2^48 ∧ saltE r<2 ∧ saltCarry r<36079 :=
  ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩

theorem upper_floor (r : Raw) : saltUpper r / 2^64=saltCarry r / 2^15 := by
  have ⟨_,h,e,d⟩:=salt_lanes_bounds r
  unfold saltUpper
  omega

theorem physical_lanes {s : MachineState} {r : Raw} (h : wireAt s r) :
    (s.getMem 0x9e8#64).toNat=saltLo r ∧ (s.getMem 0x9f0#64).toNat%2^48=saltHi r ∧
    (s.getByte 0xa07#64).toNat%2=saltE r := by
  have lo := raw_word h 307 (by decide)
  have hi := raw_word h 308 (by decide)
  have ed := raw_byte h 2487 (by decide)
  change s.getMem 0x9e8#64=_ at lo
  change s.getMem 0x9f0#64=_ at hi
  change s.getByte 0xa07#64=_ at ed
  rw [lo,hi,ed]
  simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  unfold saltLo saltHi saltE
  exact ⟨rfl,Nat.mod_mod_of_dvd _ (by decide),Nat.mod_mod_of_dvd _ (by decide)⟩

theorem stored_salt {s : MachineState} (r : Raw)
    (lo : s.getMem 0x10a0#64=.ofNat 64 (saltLo r))
    (mi : s.getMem 0x10a8#64=.ofNat 64 (saltUpper r))
    (hi : s.getMem 0x10b0#64=.ofNat 64 (saltCarry r/2^15)) : saltAt s (readSalt (readPlane r)) := by
  intro i
  have L := (salt_lanes_bounds r).1
  have D : readSalt (readPlane r)/2^64=saltUpper r := by
    rw [salt_lanes,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt L,Nat.zero_add]
  have E : readSalt (readPlane r)/2^128=saltCarry r/2^15 := by
    rw [show (2:Nat)^128=2^64*2^64 from rfl,←Nat.div_div_eq_div_mul,D,upper_floor]
  fin_cases i
  · change s.getMem 0x10a0#64=.ofNat 64 (readSalt (readPlane r)/1)
    rw [Nat.div_one,lo,salt_lanes]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
  · change s.getMem 0x10a8#64=.ofNat 64 (readSalt (readPlane r)/2^64)
    rw [D,mi]
  · change s.getMem 0x10b0#64=.ofNat 64 (readSalt (readPlane r)/2^128)
    rw [E,hi]
end F5Caps2833.Wire.RV
end

section
namespace ShrincsGolfCandidate.Caps2833.WireSaltEnd
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem packed_at {s : MachineState} {r : Raw} (raw : wireAt s r)
    (carry : (s.getReg .x11).toNat=saltCarry r) : saltAt (outState s) (readSalt (readPlane r)) := by
  obtain ⟨L,M,E⟩:= physical_lanes raw
  obtain ⟨a,b,c⟩:=output_words s
  have bounds:=salt_lanes_bounds r
  apply stored_salt
  · rw [a,←L,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · rw [b,rawMid_nat,M,E,carry]
    rfl
  · rw [c,rawHigh_nat _ (by rw [carry];exact bounds.2.2.2),carry]

theorem preserves_ro (s : MachineState) :
    (outState s).getReg .x10=0xb60#64 ∧ (outState s).getReg .x2=s.getReg .x2 ∧
    (outState s).getReg .x1=s.getReg .x1 := ⟨rfl,rfl,rfl⟩

theorem high_result (t : MachineState) (base : t.getReg .x10=0xb60#64)
    (small : (t.getMem 0x10a8#64).toNat<1863927295777964032) : (highState t).getReg .x10=0 := by
  simp only [highState,Result.toState_getReg,highSym.res,RegFile.get,E.eval,BinOp.eval,base]
  change (if (1863927295777964031#64).ult (t.getMem 0x10a8#64) then 1#64 else 0#64)=0#64
  have no : ¬ (1863927295777964031#64).ult (t.getMem 0x10a8#64) := by
    change ¬decide (1863927295777964031<(t.getMem 0x10a8#64).toNat)=true
    simp;omega
  rw [if_neg no]

abbrev exitClobs : List Reg := [.x2,.x10,.x11,.x12,.x13,.x14,.x15]
theorem exit_regs_zero (s : MachineState) : RegsPreserved exitClobs s (zeroState (outState s)) := by
  intro r hr
  cases r <;> first | exact (hr (by decide)).elim | rfl

theorem exit_regs_high (s : MachineState) : RegsPreserved exitClobs s (highState (outState s)) := by
  intro r hr
  cases r <;> first | exact (hr (by decide)).elim | rfl

theorem exit_salt {s : MachineState} {r : Raw} (p : s.pc=0x1ec8#64)
    (base : s.getReg .x10=0xb60#64) (raw : wireAt s r) (carry : (s.getReg .x11).toNat=saltCarry r) :
    ∃ (t : MachineState) (k : Nat), Steps verifyImage s k k t ∧ k≤23 ∧
      t.pc=(s.getReg .x1 &&& 0xfffffffffffffffe#64) ∧ t.getReg .x2=s.getReg .x2+80 ∧ t.getReg .x10=0 ∧
      saltAt t (readSalt (readPlane r)) ∧ MemEqOutside [(0x10a0,0x10b8)] s t ∧ RegsPreserved exitClobs s t := by
  let w:=outState s
  have run:=stores_run s p base
  have out:=packed_at raw carry
  obtain ⟨wb,wsp,wra⟩ := preserves_ro s
  have pc:=output_pc s
  have same (u : MachineState) (h : ∀ a,u.getMem a=w.getMem a) :
      saltAt u (readSalt (readPlane r)) ∧ MemEqOutside [(0x10a0,0x10b8)] s u := by
    constructor
    · intro i
      unfold atWord
      rw [h];exact out i
    · intro a ha;rw [h];exact output_frame s a ha
  by_cases z : rawHigh (s.getReg .x11)=0
  · have st:=zero_steps w (pc.trans (if_pos z))
    obtain ⟨ok,sp,ret⟩:=zero_exit w
    have H:=same _ (zero_frame w)
    exact ⟨_,19,run.trans st,by decide,by rw [ret,wra],by rw [sp,wsp],ok,H.1,H.2,exit_regs_zero s⟩
  · have st:=high_steps w (pc.trans (if_neg z)) wb
    have hi : readSalt (readPlane r)/2^128≠0 := by
      intro eq
      apply z
      have word := out (2 : Fin 3)
      change w.getMem 0x10b0#64=BitVec.ofNat 64 (readSalt (readPlane r)/2^128) at word
      rw [eq] at word
      exact (output_words s).2.2.symm.trans word
    have low : (w.getMem 0x10a8#64).toNat<1863927295777964032 := by
      have word := out (1 : Fin 3)
      change w.getMem 0x10a8#64=BitVec.ofNat 64 (readSalt (readPlane r)/2^64) at word
      rw [word,BitVec.toNat_ofNat]
      have h := salt_return_zero r
      omega
    obtain ⟨sp,ret⟩:=high_sp w
    have H:=same _ (high_frame w)
    exact ⟨_,23,run.trans st,by decide,by rw [ret,wra],by rw [sp,wsp],high_result w wb low,H.1,H.2,exit_regs_high s⟩
#print axioms exit_salt
end ShrincsGolfCandidate.Caps2833.WireSaltEnd
end
