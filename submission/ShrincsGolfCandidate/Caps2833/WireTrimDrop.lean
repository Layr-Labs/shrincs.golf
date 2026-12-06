import ShrincsGolfCandidate.Caps2833.WireLimb
import ShrincsGolfCandidate.Caps2833.WireBucketPass
import ShrincsGolfCandidate.Caps2833.Verify.Code

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireDrop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 8192

inductive Variant where | group | quot | bucket
def Variant.pc : Variant → Word | .group=>0x2154 | .quot=>0x24b4 | .bucket=>0x25c4
def Variant.done : Variant → Word | .group=>0x218c | .quot=>0x2514 | .bucket=>0x2540
def Variant.idx : Variant → Reg | .group=>.x10 | .quot=>.x20 | .bucket=>.x28
def Variant.test : Variant → Word | .group=>0x215c | .quot=>0x24bc | .bucket=>0x25cc

def words : Variant → List (BitVec 32)
 | .group=>[0x06a12a23,0x02050a63] | .quot=>[0x07412a23,0x040a0e63] | .bucket=>[0x07c12a23,0xf60e0ce3]
theorem code (v : Variant) : CodeAt verifyImage v.pc (words v) := by
  cases v
  · exact Verify.Code.codeAt 1109 _ (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1325 _ (by decide) (by decide +kernel)
  · exact Verify.Code.codeAt 1393 _ (by decide) (by decide +kernel)
def header (s : MachineState) := s.getReg .x2+116
def update (s : MachineState) (k : Nat) := s.setWord32 (header s) (.ofNat 32 k)

theorem drop (v : Variant) (s : MachineState) (k : Nat) (small : k≤19) (p : s.pc=v.pc)
    (idx : s.getReg v.idx=.ofNat 64 k) (valid : accessValid (header s) 4=true) :
    let t:=(update s k).setPC (if k=0 then v.done else v.test)
    Steps verifyImage s 2 2 t := by
  let i:=(Instruction.base (.SW .x2 v.idx 116))
  have fetch0 : fetch verifyImage s=some i := by
    cases v <;> exact ((code _).fetch s p).trans rfl
  have hc : classify i=some (.store .w .x2 v.idx 116) := by cases v <;> rfl
  have sw:=WireOps.sw s i .x2 v.idx 116 (v.pc+4) hc (congrArg (·+4#64) p) valid
  rw [idx] at sw
  have trunc : (BitVec.ofNat 64 k).truncate 32=BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq;exact Nat.mod_mod_of_dvd _ (by decide : 2^32∣2^64)
  rw [trunc] at sw
  let u := (update s k).setPC (v.pc+4)
  have st : Steps verifyImage s 1 1 u := by
    cases v <;> exact (Steps.step fetch0 sw (Steps.refl _)).of_eq rfl (by decide)
  have zero : (BitVec.ofNat 64 k=0#64) ↔ k=0 := by
    constructor
    · intro e;have h:=congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k<2^64)] at h;exact h
    · rintro rfl;rfl
  have reg : u.getReg v.idx=.ofNat 64 k := idx
  have zreg : u.getReg .x0=0 := rfl
  dsimp only
  cases v
  · let target:=(update s k).setPC (if k=0 then Variant.done .group else Variant.test .group)
    have F:=(CodeAt.fetch_at (code .group) 1 0x02050a63#32 rfl u rfl)
    have fetch1 : fetch verifyImage u=some (.base (.BEQ .x10 .x0 52)) := F.trans rfl
    have H : ordinaryStep u (.base (.BEQ .x10 .x0 52))=some target := by
      rw [classify_sound (show classify (.base (.BEQ .x10 .x0 52))=some (.branch .eq .x10 .x0 52#64) from rfl)]
      change some (u.setPC (if (u.getReg .x10 == u.getReg .x0) then u.pc+52#64 else u.pc+4))=_
      have R : u.getReg .x10=BitVec.ofNat 64 k := reg
      rw [R,zreg]
      by_cases last : k=0
      · subst k;rfl
      · have ne := mt zero.mp last
        have no : ¬ (BitVec.ofNat 64 k == (0 : Word))=true := fun h=>ne (eq_of_beq h)
        rw [if_neg no];simp only [target,if_neg last];rfl
    have step : Steps verifyImage u 1 1 target := (Steps.step fetch1 H (Steps.refl _)).of_eq rfl (by decide)
    exact st.trans step
  · let target:=(update s k).setPC (if k=0 then Variant.done .quot else Variant.test .quot)
    have F:=(CodeAt.fetch_at (code .quot) 1 0x040a0e63#32 rfl u rfl)
    have fetch1 : fetch verifyImage u=some (.base (.BEQ .x20 .x0 92)) := F.trans rfl
    have H : ordinaryStep u (.base (.BEQ .x20 .x0 92))=some target := by
      rw [classify_sound (show classify (.base (.BEQ .x20 .x0 92))=some (.branch .eq .x20 .x0 92#64) from rfl)]
      change some (u.setPC (if (u.getReg .x20 == u.getReg .x0) then u.pc+92#64 else u.pc+4))=_
      have R : u.getReg .x20=BitVec.ofNat 64 k := reg
      rw [R,zreg]
      by_cases last : k=0
      · subst k;rfl
      · have ne := mt zero.mp last
        have no : ¬ (BitVec.ofNat 64 k == (0 : Word))=true := fun h=>ne (eq_of_beq h)
        rw [if_neg no];simp only [target,if_neg last];rfl
    have step : Steps verifyImage u 1 1 target := (Steps.step fetch1 H (Steps.refl _)).of_eq rfl (by decide)
    exact st.trans step
  · let target:=(update s k).setPC (if k=0 then Variant.done .bucket else Variant.test .bucket)
    have F:=(CodeAt.fetch_at (code .bucket) 1 0xf60e0ce3#32 rfl u rfl)
    have fetch1 : fetch verifyImage u=some (.base (.BEQ .x28 .x0 8056)) := F.trans rfl
    have H : ordinaryStep u (.base (.BEQ .x28 .x0 8056))=some target := by
      rw [classify_sound (show classify (.base (.BEQ .x28 .x0 8056))=some (.branch .eq .x28 .x0 0xffffffffffffff78#64) from rfl)]
      change some (u.setPC (if (u.getReg .x28 == u.getReg .x0) then u.pc+0xffffffffffffff78#64 else u.pc+4))=_
      have R : u.getReg .x28=BitVec.ofNat 64 k := reg
      rw [R,zreg]
      by_cases last : k=0
      · subst k
        have pc0 : u.pc=0x25c8#64 := rfl
        rw [pc0]
        simp only [beq_self_eq_true,if_true,target]
        rw [show 0x25c8#64+0xffffffffffffff78#64=0x2540#64 by decide]
        rfl
      · have ne := mt zero.mp last
        have no : ¬ (BitVec.ofNat 64 k == (0 : Word))=true := fun h=>ne (eq_of_beq h)
        rw [if_neg no];simp only [target,if_neg last];rfl
    have step : Steps verifyImage u 1 1 target := (Steps.step fetch1 H (Steps.refl _)).of_eq rfl (by decide)
    exact st.trans step
#print axioms drop
end ShrincsGolfCandidate.Caps2833.WireDrop
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDrop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
def Variant.base : Variant → Reg | .group=>.x23 | .quot=>.x8 | .bucket=>.x17
def Variant.tmp : Variant → Reg | .group=>.x16 | .quot=>.x15 | .bucket=>.x16
def Variant.found : Variant → Word | .group=>0x2174 | .quot=>0x24d4 | .bucket=>0x25e4

theorem scaled_index (i : Fin 19) :
  let a := (wordResult .add ((BitVec.ofNat 64 (i.val+1)).truncate 32) 0xffffffff#32).signExtend 64
  a=BitVec.ofNat 64 i.val ∧ ((a <<< 32) >>> 30)=BitVec.ofNat 64 (4*i.val) := by
  fin_cases i <;> decide +kernel

theorem sext_zero (w : BitVec 32) : w.signExtend 64=0#64 ↔ w=0#32 := by
  constructor
  · intro e
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have H := congrArg (fun z : Word => z.getLsbD k) e
    have kb : k<64 := by omega
    simpa [BitVec.getLsbD_signExtend,BitVec.getElem_signExtend,hk,kb] using H
  · rintro rfl;rfl

def Probe (v : Variant) : Prop := ∀ (i : Fin 19) (b : Nat) (al : b%8=0) (room : b<0xf00000) (s : MachineState),
  s.pc=v.test → s.getReg v.idx=BitVec.ofNat 64 (i.val+1) → s.getReg v.base=BitVec.ofNat 64 b →
  ∃ t,Steps verifyImage s 6 6 t ∧ t.pc=(if s.getWord32 (WireBank.slot b i)=0 then v.pc else v.found) ∧
    t.getReg v.idx=BitVec.ofNat 64 i.val ∧ RegsPreserved [v.idx,v.tmp] s t ∧ ∀ a,t.getMem a=s.getMem a

#print axioms sext_zero
end ShrincsGolfCandidate.Caps2833.WireDrop
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDrop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 8192
theorem branch_sign_zero {s : MachineState} {r : Reg} {I : Instruction} {imm start dst tail : Word} {w : BitVec 32}
    (c : classify I=some (.branch .eq r .x0 imm)) (atPc : s.pc=start) (yes : start+imm=dst)
    (no : start+4=tail) (reg : s.getReg r=w.signExtend 64) :
    ordinaryStep s I=some (s.setPC (if w=0#32 then dst else tail)) := by
  rw [classify_sound c]
  change some (s.setPC (if s.getReg r == s.getReg .x0 then s.pc+imm else s.pc+4))=_
  rw [reg,atPc,yes,no]
  by_cases zero : w=0#32
  · subst w;rfl
  · have ne:=mt (sext_zero _).mp zero
    have B : ¬ (w.signExtend 64 == (0 : Word))=true := fun h=>ne (eq_of_beq h)
    change some (s.setPC (if w.signExtend 64 == (0:Word) then dst else tail))=_
    rw [if_neg B,if_neg zero]
#print axioms branch_sign_zero
end ShrincsGolfCandidate.Caps2833.WireDrop
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDrop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 8192
def Variant.after (v : Variant) (zero : Bool) : Word :=
  match v with | .group=>0x2194 | .quot=>0x24e4 | .bucket=>if zero then 0x2548 else 0x25f4
def Variant.lengthReg : Variant → Reg | .group=>.x1 | .quot=>.x20 | .bucket=>.x7

def Finishes (v : Variant) (zero : Bool) : Prop := ∀ (s : MachineState) (k : Nat),k≤19 →
    (zero=true ↔ k=0) → s.pc=(if zero then v.done else v.found) → s.getReg v.idx=.ofNat 64 (k-1) →
    ∃ (t : MachineState) (c : Nat),Steps verifyImage s c c t ∧ c≤3 ∧ t.pc=v.after zero ∧
        t.getReg v.lengthReg=.ofNat 64 k ∧ t.getReg .x16=.ofNat 64 k ∧
        RegsPreserved [.x16,v.lengthReg] s t ∧ ∀ a,t.getMem a=s.getMem a
private def groupZeroWs : List (BitVec 32) := [0x00000813#32,0x00000093#32]
private theorem groupZeroCode : CodeAt verifyImage 8588#64 groupZeroWs := Verify.Code.codeAt 1123 _ (by decide) (by decide +kernel)
shrincs_block groupZero := symRun {} groupZeroWs 8588 2
theorem groupZero_finish : Finishes .group true := by
  intro s k small flag pc idx
  have R:=symRun_sound groupZero groupZeroCode s pc (by trivial)
  have K : k=0 := flag.mp rfl
  subst k
  refine ⟨_,_,R,by decide,rfl,rfl,rfl,?_,fun _=>rfl⟩
  intro j hj;cases j <;> first | exact (hj (by decide)).elim | rfl
private def groupPositiveWs : List (BitVec 32) := [0x00150813#32,0x00080093#32,0x0180006f#32]
private theorem groupPositiveCode : CodeAt verifyImage 8564#64 groupPositiveWs := Verify.Code.codeAt 1117 _ (by decide) (by decide +kernel)
shrincs_block groupPositive := symRun {} groupPositiveWs 8564 3
theorem groupPositive_finish : Finishes .group false := by
  intro s k small flag pc idx
  have R:=symRun_sound groupPositive groupPositiveCode s pc (by trivial)
  have nz : 0<k := by by_contra! h;have eq:=flag.mpr (by omega);contradiction
  have I : s.getReg .x10=BitVec.ofNat 64 (k-1) := idx
  have A : s.getReg .x10+1#64=BitVec.ofNat 64 k := by rw [I];bv_omega
  refine ⟨_,_,R,by decide,rfl,A,A,?_,fun _=>rfl⟩
  intro j hj;cases j <;> first | exact (hj (by decide)).elim | rfl
private def quotZeroWs : List (BitVec 32) := [0x00000813#32,0xfcdff06f#32]
private theorem quotZeroCode : CodeAt verifyImage 9492#64 quotZeroWs := Verify.Code.codeAt 1349 _ (by decide) (by decide +kernel)
shrincs_block quotZero := symRun {} quotZeroWs 9492 2
theorem quotZero_finish : Finishes .quot true := by
  intro s k small flag pc idx
  have R:=symRun_sound quotZero quotZeroCode s pc (by trivial)
  have K : k=0 := flag.mp rfl
  subst k
  refine ⟨_,_,R,by decide,rfl,idx,rfl,?_,fun _=>rfl⟩
  intro j hj;cases j <;> first | exact (hj (by decide)).elim | rfl
private def quotPositiveWs : List (BitVec 32) := [0x001a0813#32,0x00080a13#32,0x0080006f#32]
private theorem quotPositiveCode : CodeAt verifyImage 9428#64 quotPositiveWs := Verify.Code.codeAt 1333 _ (by decide) (by decide +kernel)
shrincs_block quotPositive := symRun {} quotPositiveWs 9428 3
theorem quotPositive_finish : Finishes .quot false := by
  intro s k small flag pc idx
  have R:=symRun_sound quotPositive quotPositiveCode s pc (by trivial)
  have nz : 0<k := by by_contra! h;have eq:=flag.mpr (by omega);contradiction
  have I : s.getReg .x20=BitVec.ofNat 64 (k-1) := idx
  have A : s.getReg .x20+1#64=BitVec.ofNat 64 k := by rw [I];bv_omega
  refine ⟨_,_,R,by decide,rfl,A,A,?_,fun _=>rfl⟩
  intro j hj;cases j <;> first | exact (hj (by decide)).elim | rfl
private def bucketZeroWs : List (BitVec 32) := [0x00000813#32,0x00000393#32]
private theorem bucketZeroCode : CodeAt verifyImage 9536#64 bucketZeroWs := Verify.Code.codeAt 1360 _ (by decide) (by decide +kernel)
shrincs_block bucketZero := symRun {} bucketZeroWs 9536 2
theorem bucketZero_finish : Finishes .bucket true := by
  intro s k small flag pc idx
  have R:=symRun_sound bucketZero bucketZeroCode s pc (by trivial)
  have K : k=0 := flag.mp rfl
  subst k
  refine ⟨_,_,R,by decide,rfl,rfl,rfl,?_,fun _=>rfl⟩
  intro j hj;cases j <;> first | exact (hj (by decide)).elim | rfl
private def bucketPositiveWs : List (BitVec 32) := [0x001e0813#32,0x00080393#32,0x0080006f#32]
private theorem bucketPositiveCode : CodeAt verifyImage 9700#64 bucketPositiveWs := Verify.Code.codeAt 1401 _ (by decide) (by decide +kernel)
shrincs_block bucketPositive := symRun {} bucketPositiveWs 9700 3
theorem bucketPositive_finish : Finishes .bucket false := by
  intro s k small flag pc idx
  have R:=symRun_sound bucketPositive bucketPositiveCode s pc (by trivial)
  have nz : 0<k := by by_contra! h;have eq:=flag.mpr (by omega);contradiction
  have I : s.getReg .x28=BitVec.ofNat 64 (k-1) := idx
  have A : s.getReg .x28+1#64=BitVec.ofNat 64 k := by rw [I];bv_omega
  refine ⟨_,_,R,by decide,rfl,A,A,?_,fun _=>rfl⟩
  intro j hj;cases j <;> first | exact (hj (by decide)).elim | rfl
theorem finish (v : Variant) (zero : Bool) : Finishes v zero := by
  cases v <;> cases zero <;> first | exact groupPositive_finish | exact groupZero_finish | exact quotPositive_finish | exact quotZero_finish | exact bucketPositive_finish | exact bucketZero_finish
#print axioms finish
end ShrincsGolfCandidate.Caps2833.WireDrop
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDrop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 8192
def Variant.begin : Variant → Word | .group=>0x2130 | .quot=>0x2494 | .bucket=>0x25a0
def Variant.emptyExit : Variant → Word | .group=>0x2190 | .quot=>0x24e0 | .bucket=>0x2544
def Variant.first (v : Variant) : Word := v.begin+8
private theorem small_word (i : Fin 20) : (BitVec.ofNat 32 i.val).signExtend 64=BitVec.ofNat 64 i.val := by fin_cases i <;> decide +kernel
private theorem zero_word (i : Fin 20) : BitVec.ofNat 32 i.val=0#32 ↔ i.val=0 := by fin_cases i <;> decide +kernel
private def groupInitWs : List (BitVec 32) := [0x07412803#32,0x04080e63#32]
private theorem groupInitCode : CodeAt verifyImage 8496#64 groupInitWs := Verify.Code.codeAt 1100 _ (by decide) (by decide +kernel)
private def quotInitWs : List (BitVec 32) := [0x07412803#32,0x04080463#32]
private theorem quotInitCode : CodeAt verifyImage 9364#64 quotInitWs := Verify.Code.codeAt 1317 _ (by decide) (by decide +kernel)
private def bucketInitWs : List (BitVec 32) := [0x07412803#32,0xfa0800e3#32]
private theorem bucketInitCode : CodeAt verifyImage 9632#64 bucketInitWs := Verify.Code.codeAt 1384 _ (by decide) (by decide +kernel)
def Start (v : Variant) : Prop := ∀ (s : MachineState) (k : Fin 20),s.pc=v.begin →
    accessValid (header s) 4=true → s.getWord32 (header s)=BitVec.ofNat 32 k.val →
    let t:=(s.setReg .x16 (BitVec.ofNat 64 k.val)).setPC (if k.val=0 then v.emptyExit else v.first)
    Steps verifyImage s 2 2 t

theorem group_start : Start .group := by
  intro s k pc good value
  let x:=(s.setReg .x16 (BitVec.ofNat 64 k.val)).setPC 8500#64
  have f : fetch verifyImage s=some (.base (.LW .x16 .x2 116)) := (groupInitCode.fetch s pc).trans rfl
  have hp : s.pc+4#64=8500#64 := by rw [pc];rfl
  have load:=WireOps.lw s (.base (.LW .x16 .x2 116)) .x16 .x2 116 8500#64 rfl hp good
  change s.getWord32 (s.getReg .x2+116)=_ at value
  rw [value,small_word] at load
  have first : Steps verifyImage s 1 1 x := (Steps.step f load (Steps.refl _)).of_eq rfl (by decide)
  have f' : fetch verifyImage x=some (.base (.BEQ .x16 .x0 92)) :=
    (CodeAt.fetch_at groupInitCode 1 _ rfl x rfl).trans rfl
  have e:=branch_sign_zero (s:=x) (w:=BitVec.ofNat 32 k.val) (dst:=8592#64) (tail:=8504#64)
    (I:=.base (.BEQ .x16 .x0 92)) (r:=.x16) (start:=8500#64) (imm:=0x000000000000005c#64) rfl rfl (by decide) (by decide) (small_word k).symm
  simp only [zero_word k] at e
  have next : Steps verifyImage x 1 1 (x.setPC (if k.val=0 then 8592#64 else 8504#64)) :=
    (Steps.step f' e (Steps.refl _)).of_eq rfl (by decide)
  exact first.trans next
theorem quot_start : Start .quot := by
  intro s k pc good value
  let x:=(s.setReg .x16 (BitVec.ofNat 64 k.val)).setPC 9368#64
  have f : fetch verifyImage s=some (.base (.LW .x16 .x2 116)) := (quotInitCode.fetch s pc).trans rfl
  have hp : s.pc+4#64=9368#64 := by rw [pc];rfl
  have load:=WireOps.lw s (.base (.LW .x16 .x2 116)) .x16 .x2 116 9368#64 rfl hp good
  change s.getWord32 (s.getReg .x2+116)=_ at value
  rw [value,small_word] at load
  have first : Steps verifyImage s 1 1 x := (Steps.step f load (Steps.refl _)).of_eq rfl (by decide)
  have f' : fetch verifyImage x=some (.base (.BEQ .x16 .x0 72)) :=
    (CodeAt.fetch_at quotInitCode 1 _ rfl x rfl).trans rfl
  have e:=branch_sign_zero (s:=x) (w:=BitVec.ofNat 32 k.val) (dst:=9440#64) (tail:=9372#64)
    (I:=.base (.BEQ .x16 .x0 72)) (r:=.x16) (start:=9368#64) (imm:=0x0000000000000048#64) rfl rfl (by decide) (by decide) (small_word k).symm
  simp only [zero_word k] at e
  have next : Steps verifyImage x 1 1 (x.setPC (if k.val=0 then 9440#64 else 9372#64)) :=
    (Steps.step f' e (Steps.refl _)).of_eq rfl (by decide)
  exact first.trans next
theorem bucket_start : Start .bucket := by
  intro s k pc good value
  let x:=(s.setReg .x16 (BitVec.ofNat 64 k.val)).setPC 9636#64
  have f : fetch verifyImage s=some (.base (.LW .x16 .x2 116)) := (bucketInitCode.fetch s pc).trans rfl
  have hp : s.pc+4#64=9636#64 := by rw [pc];rfl
  have load:=WireOps.lw s (.base (.LW .x16 .x2 116)) .x16 .x2 116 9636#64 rfl hp good
  change s.getWord32 (s.getReg .x2+116)=_ at value
  rw [value,small_word] at load
  have first : Steps verifyImage s 1 1 x := (Steps.step f load (Steps.refl _)).of_eq rfl (by decide)
  have f' : fetch verifyImage x=some (.base (.BEQ .x16 .x0 8096)) :=
    (CodeAt.fetch_at bucketInitCode 1 _ rfl x rfl).trans rfl
  have e:=branch_sign_zero (s:=x) (w:=BitVec.ofNat 32 k.val) (dst:=9540#64) (tail:=9640#64)
    (I:=.base (.BEQ .x16 .x0 8096)) (r:=.x16) (start:=9636#64) (imm:=0xffffffffffffffa0#64) rfl rfl (by decide) (by decide) (small_word k).symm
  simp only [zero_word k] at e
  have next : Steps verifyImage x 1 1 (x.setPC (if k.val=0 then 9540#64 else 9640#64)) :=
    (Steps.step f' e (Steps.refl _)).of_eq rfl (by decide)
  exact first.trans next
theorem start (v : Variant) : Start v := by
  cases v
  · exact group_start
  · exact quot_start
  · exact bucket_start
#print axioms start
end ShrincsGolfCandidate.Caps2833.WireDrop
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDrop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 8192
def Variant.firstChanges : Variant → List Reg
  | .group=>[.x10,.x25,.x1] | .quot=>[.x20,.x15] | .bucket=>[.x28,.x7,.x29]
def Variant.firstFound : Variant → Word | .group=>0x2194 | .quot=>0x24d8 | .bucket=>0x25f4
def InitProbe (v : Variant) : Prop := ∀ (i : Fin 19) (b : Nat) (al : b%8=0) (room : b<0xf00000) (s : MachineState),
  s.pc=v.first → s.getReg .x16=BitVec.ofNat 64 (i.val+1) → s.getReg v.base=BitVec.ofNat 64 b →
  ∃ (t : MachineState) (c : Nat),Steps verifyImage s c c t ∧ c≤7 ∧
    t.pc=(if s.getWord32 (WireBank.slot b i)=0 then v.pc else v.firstFound) ∧ t.getReg v.idx=BitVec.ofNat 64 i.val ∧
    (v≠.quot → t.getReg v.lengthReg=BitVec.ofNat 64 (i.val+1)) ∧
    RegsPreserved v.firstChanges s t ∧ ∀ a,t.getMem a=s.getMem a
end ShrincsGolfCandidate.Caps2833.WireDrop
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDrop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 8192
private def firstBucketAddrWs : List (BitVec 32) := [0xfff80e1b#32,0x020e1393#32,0x01e3d393#32,0x007883b3#32]
private theorem firstBucketAddrCode : CodeAt verifyImage 9640#64 firstBucketAddrWs := Verify.Code.codeAt 1386 _ (by decide) (by decide +kernel)
shrincs_block firstBucketAddr := symRun {} firstBucketAddrWs 9640 4
private def firstBucketLoadWs : List (BitVec 32) := [0x0003ae83#32]
private theorem firstBucketLoadCode : CodeAt verifyImage 9656#64 firstBucketLoadWs := Verify.Code.codeAt 1390 _ (by decide) (by decide +kernel)
private def firstBucketTailWs : List (BitVec 32) := [0x00080393#32,0x020e9a63#32]
private theorem firstBucketTailCode : CodeAt verifyImage 9660#64 firstBucketTailWs := Verify.Code.codeAt 1391 _ (by decide) (by decide +kernel)
shrincs_block firstBucketTail := symRun {} firstBucketTailWs 9660 2
private theorem bucketFirstAddr (s : MachineState) (i : Fin 19) (b : Nat) (pc : s.pc=Variant.bucket.first)
    (ih : s.getReg .x16=BitVec.ofNat 64 (i.val+1)) (ib : s.getReg .x17=BitVec.ofNat 64 b) :
    ∃ t,Steps verifyImage s 4 4 t ∧ t.pc=9656#64 ∧ t.getReg .x7=WireBank.slot b i ∧
       t.getReg .x28=BitVec.ofNat 64 i.val ∧ RegsPreserved (Variant.bucket.firstChanges) s t ∧ ∀ z,t.getMem z=s.getMem z := by
  let t:=firstBucketAddr.res.toState s
  have st : Steps verifyImage s 4 4 t := symRun_sound firstBucketAddr firstBucketAddrCode s pc (by trivial)
  have addr : t.getReg .x7=WireBank.slot b i := by
    simp only [t,Result.toState_getReg,firstBucketAddr.res,RegFile.get,E.eval,BinOp.eval,ih,ib]
    change BitVec.ofNat 64 b + ((((wordResult .add ((BitVec.ofNat 64 (i.val+1)).truncate 32) 0xffffffff#32).signExtend 64) <<< 32) >>> 30) = _
    rw [(scaled_index i).2];exact (BitVec.ofNat_add b (4*i.val)).symm
  have dec : t.getReg .x28=BitVec.ofNat 64 i.val := by
    simp only [t,Result.toState_getReg,firstBucketAddr.res,RegFile.get,E.eval,BinOp.eval,ih];exact (scaled_index i).1
  exact ⟨t,st,rfl,addr,dec,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
private def bucketIn (t : MachineState) := (t.setReg .x29 ((t.getWord32 (t.getReg .x7)).signExtend 64)).setPC 9660#64
private theorem bucketFirstLoad (t : MachineState) (p : t.pc=9656#64) (valid : accessValid (t.getReg .x7) 4=true) :
    Steps verifyImage t 1 1 (bucketIn t) := by
  have f : fetch verifyImage t=some (.base (.LW .x29 .x7 0)) := (firstBucketLoadCode.fetch t p).trans rfl
  have hp : t.pc+4#64=9660#64 := by rw [p];rfl
  have st:=WireOps.lw0 t (.base (.LW .x29 .x7 0)) .x29 .x7 9660#64 rfl hp valid
  exact (Steps.step f st (Steps.refl _)).of_eq rfl (by decide)
private theorem bucketFirstExit (x : MachineState) (w : BitVec 32) (pc : x.pc=9660#64) (reg : x.getReg .x29=w.signExtend 64) :
    let y:=firstBucketTail.res.toState x
    Steps verifyImage x 2 2 y ∧ y.pc=(if w=0#32 then 9668#64 else 9716#64) := by
  refine ⟨symRun_sound firstBucketTail firstBucketTailCode x pc (by trivial),?_⟩
  change (if (x.getReg .x29 != 0#64)=true then 9716#64 else 9668#64)=_
  rw [reg]
  by_cases zero : w=0#32
  · subst w;rfl
  · have ne:=mt (sext_zero _).mp zero
    simp [bne,zero,ne]
theorem bucket_first : InitProbe .bucket := by
  intro i b al room s pc idx base
  obtain ⟨t,entry,tp,addr,dec,rt,mem⟩:=bucketFirstAddr s i b pc idx base
  have valid : accessValid (t.getReg .x7) 4=true := by
    rw [addr];exact scratch_valid b i al room (by have hi:=i.isLt;omega)
  let x:=bucketIn t
  have read : Steps verifyImage t 1 1 x := bucketFirstLoad t tp valid
  have val : x.getReg .x29=(s.getWord32 (WireBank.slot b i)).signExtend 64 := by
    change (t.getWord32 (t.getReg .x7)).signExtend 64=_;rw [addr,getWord32_congr _ _ mem]
  let y:=firstBucketTail.res.toState x
  have ⟨last,ep⟩:=bucketFirstExit x _ rfl val
  refine ⟨y,7,(entry.trans read).trans last,by decide,ep,dec,?_,?_,mem⟩
  · intro _;exact (rt .x16 (by decide)).trans idx
  · intro reg hr
    have unchanged : y.getReg reg=t.getReg reg := by cases reg <;> first | exact (hr (by decide)).elim | rfl
    exact unchanged.trans (rt reg hr)
#print axioms bucket_first
end ShrincsGolfCandidate.Caps2833.WireDrop
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDrop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 8192
private def firstGroupAddrWs : List (BitVec 32) := [0xfff8051b#32,0x02051c93#32,0x01ecdc93#32,0x019b8cb3#32]
private theorem firstGroupAddrCode : CodeAt verifyImage 8504#64 firstGroupAddrWs := Verify.Code.codeAt 1102 _ (by decide) (by decide +kernel)
shrincs_block firstGroupAddr := symRun {} firstGroupAddrWs 8504 4
private def firstGroupLoadWs : List (BitVec 32) := [0x000cac83#32]
private theorem firstGroupLoadCode : CodeAt verifyImage 8520#64 firstGroupLoadWs := Verify.Code.codeAt 1106 _ (by decide) (by decide +kernel)
private def firstGroupTailWs : List (BitVec 32) := [0x00080093#32,0x040c9263#32]
private theorem firstGroupTailCode : CodeAt verifyImage 8524#64 firstGroupTailWs := Verify.Code.codeAt 1107 _ (by decide) (by decide +kernel)
shrincs_block firstGroupTail := symRun {} firstGroupTailWs 8524 2
private theorem groupFirstAddr (s : MachineState) (i : Fin 19) (b : Nat) (pc : s.pc=Variant.group.first)
    (ih : s.getReg .x16=BitVec.ofNat 64 (i.val+1)) (ib : s.getReg .x23=BitVec.ofNat 64 b) :
    ∃ t,Steps verifyImage s 4 4 t ∧ t.pc=8520#64 ∧ t.getReg .x25=WireBank.slot b i ∧
       t.getReg .x10=BitVec.ofNat 64 i.val ∧ RegsPreserved (Variant.group.firstChanges) s t ∧ ∀ z,t.getMem z=s.getMem z := by
  let t:=firstGroupAddr.res.toState s
  have st : Steps verifyImage s 4 4 t := symRun_sound firstGroupAddr firstGroupAddrCode s pc (by trivial)
  have addr : t.getReg .x25=WireBank.slot b i := by
    simp only [t,Result.toState_getReg,firstGroupAddr.res,RegFile.get,E.eval,BinOp.eval,ih,ib]
    change BitVec.ofNat 64 b + ((((wordResult .add ((BitVec.ofNat 64 (i.val+1)).truncate 32) 0xffffffff#32).signExtend 64) <<< 32) >>> 30) = _
    rw [(scaled_index i).2];exact (BitVec.ofNat_add b (4*i.val)).symm
  have dec : t.getReg .x10=BitVec.ofNat 64 i.val := by
    simp only [t,Result.toState_getReg,firstGroupAddr.res,RegFile.get,E.eval,BinOp.eval,ih];exact (scaled_index i).1
  exact ⟨t,st,rfl,addr,dec,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
private def groupIn (t : MachineState) := (t.setReg .x25 ((t.getWord32 (t.getReg .x25)).signExtend 64)).setPC 8524#64
private theorem groupFirstLoad (t : MachineState) (p : t.pc=8520#64) (valid : accessValid (t.getReg .x25) 4=true) :
    Steps verifyImage t 1 1 (groupIn t) := by
  have f : fetch verifyImage t=some (.base (.LW .x25 .x25 0)) := (firstGroupLoadCode.fetch t p).trans rfl
  have hp : t.pc+4#64=8524#64 := by rw [p];rfl
  have st:=WireOps.lw0 t (.base (.LW .x25 .x25 0)) .x25 .x25 8524#64 rfl hp valid
  exact (Steps.step f st (Steps.refl _)).of_eq rfl (by decide)
private theorem groupFirstExit (x : MachineState) (w : BitVec 32) (pc : x.pc=8524#64) (reg : x.getReg .x25=w.signExtend 64) :
    let y:=firstGroupTail.res.toState x
    Steps verifyImage x 2 2 y ∧ y.pc=(if w=0#32 then 8532#64 else 8596#64) := by
  refine ⟨symRun_sound firstGroupTail firstGroupTailCode x pc (by trivial),?_⟩
  change (if (x.getReg .x25 != 0#64)=true then 8596#64 else 8532#64)=_
  rw [reg]
  by_cases zero : w=0#32
  · subst w;rfl
  · have ne:=mt (sext_zero _).mp zero
    simp [bne,zero,ne]
theorem group_first : InitProbe .group := by
  intro i b al room s pc idx base
  obtain ⟨t,entry,tp,addr,dec,rt,mem⟩:=groupFirstAddr s i b pc idx base
  have valid : accessValid (t.getReg .x25) 4=true := by
    rw [addr];exact scratch_valid b i al room (by have hi:=i.isLt;omega)
  let x:=groupIn t
  have read : Steps verifyImage t 1 1 x := groupFirstLoad t tp valid
  have val : x.getReg .x25=(s.getWord32 (WireBank.slot b i)).signExtend 64 := by
    change (t.getWord32 (t.getReg .x25)).signExtend 64=_;rw [addr,getWord32_congr _ _ mem]
  let y:=firstGroupTail.res.toState x
  have ⟨last,ep⟩:=groupFirstExit x _ rfl val
  refine ⟨y,7,(entry.trans read).trans last,by decide,ep,dec,?_,?_,mem⟩
  · intro _;exact (rt .x16 (by decide)).trans idx
  · intro reg hr
    have unchanged : y.getReg reg=t.getReg reg := by cases reg <;> first | exact (hr (by decide)).elim | rfl
    exact unchanged.trans (rt reg hr)
#print axioms group_first
end ShrincsGolfCandidate.Caps2833.WireDrop
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDrop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 8192
private def firstQuotAddrWs : List (BitVec 32) := [0xfff80a1b#32,0x020a1793#32,0x01e7d793#32,0x00f407b3#32]
private theorem firstQuotAddrCode : CodeAt verifyImage 9372#64 firstQuotAddrWs := Verify.Code.codeAt 1319 _ (by decide) (by decide +kernel)
shrincs_block firstQuotAddr := symRun {} firstQuotAddrWs 9372 4
private def firstQuotLoadWs : List (BitVec 32) := [0x0007a783#32]
private theorem firstQuotLoadCode : CodeAt verifyImage 9388#64 firstQuotLoadWs := Verify.Code.codeAt 1323 _ (by decide) (by decide +kernel)
private def firstQuotTailWs : List (BitVec 32) := [0x02079463#32]
private theorem firstQuotTailCode : CodeAt verifyImage 9392#64 firstQuotTailWs := Verify.Code.codeAt 1324 _ (by decide) (by decide +kernel)
shrincs_block firstQuotTail := symRun {} firstQuotTailWs 9392 1
private theorem quotFirstAddr (s : MachineState) (i : Fin 19) (b : Nat) (pc : s.pc=Variant.quot.first)
    (ih : s.getReg .x16=BitVec.ofNat 64 (i.val+1)) (ib : s.getReg .x8=BitVec.ofNat 64 b) :
    ∃ t,Steps verifyImage s 4 4 t ∧ t.pc=9388#64 ∧ t.getReg .x15=WireBank.slot b i ∧
       t.getReg .x20=BitVec.ofNat 64 i.val ∧ RegsPreserved (Variant.quot.firstChanges) s t ∧ ∀ z,t.getMem z=s.getMem z := by
  let t:=firstQuotAddr.res.toState s
  have st : Steps verifyImage s 4 4 t := symRun_sound firstQuotAddr firstQuotAddrCode s pc (by trivial)
  have addr : t.getReg .x15=WireBank.slot b i := by
    simp only [t,Result.toState_getReg,firstQuotAddr.res,RegFile.get,E.eval,BinOp.eval,ih,ib]
    change BitVec.ofNat 64 b + ((((wordResult .add ((BitVec.ofNat 64 (i.val+1)).truncate 32) 0xffffffff#32).signExtend 64) <<< 32) >>> 30) = _
    rw [(scaled_index i).2];exact (BitVec.ofNat_add b (4*i.val)).symm
  have dec : t.getReg .x20=BitVec.ofNat 64 i.val := by
    simp only [t,Result.toState_getReg,firstQuotAddr.res,RegFile.get,E.eval,BinOp.eval,ih];exact (scaled_index i).1
  exact ⟨t,st,rfl,addr,dec,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
private def quotIn (t : MachineState) := (t.setReg .x15 ((t.getWord32 (t.getReg .x15)).signExtend 64)).setPC 9392#64
private theorem quotFirstLoad (t : MachineState) (p : t.pc=9388#64) (valid : accessValid (t.getReg .x15) 4=true) :
    Steps verifyImage t 1 1 (quotIn t) := by
  have f : fetch verifyImage t=some (.base (.LW .x15 .x15 0)) := (firstQuotLoadCode.fetch t p).trans rfl
  have hp : t.pc+4#64=9392#64 := by rw [p];rfl
  have st:=WireOps.lw0 t (.base (.LW .x15 .x15 0)) .x15 .x15 9392#64 rfl hp valid
  exact (Steps.step f st (Steps.refl _)).of_eq rfl (by decide)
private theorem quotFirstExit (x : MachineState) (w : BitVec 32) (pc : x.pc=9392#64) (reg : x.getReg .x15=w.signExtend 64) :
    let y:=firstQuotTail.res.toState x
    Steps verifyImage x 1 1 y ∧ y.pc=(if w=0#32 then 9396#64 else 9432#64) := by
  refine ⟨symRun_sound firstQuotTail firstQuotTailCode x pc (by trivial),?_⟩
  change (if (x.getReg .x15 != 0#64)=true then 9432#64 else 9396#64)=_
  rw [reg]
  by_cases zero : w=0#32
  · subst w;rfl
  · have ne:=mt (sext_zero _).mp zero
    simp [bne,zero,ne]
theorem quot_first : InitProbe .quot := by
  intro i b al room s pc idx base
  obtain ⟨t,entry,tp,addr,dec,rt,mem⟩:=quotFirstAddr s i b pc idx base
  have valid : accessValid (t.getReg .x15) 4=true := by
    rw [addr];exact scratch_valid b i al room (by have hi:=i.isLt;omega)
  let x:=quotIn t
  have read : Steps verifyImage t 1 1 x := quotFirstLoad t tp valid
  have val : x.getReg .x15=(s.getWord32 (WireBank.slot b i)).signExtend 64 := by
    change (t.getWord32 (t.getReg .x15)).signExtend 64=_;rw [addr,getWord32_congr _ _ mem]
  let y:=firstQuotTail.res.toState x
  have ⟨last,ep⟩:=quotFirstExit x _ rfl val
  refine ⟨y,6,(entry.trans read).trans last,by decide,ep,dec,?_,?_,mem⟩
  · intro neq;exact (neq rfl).elim
  · intro reg hr
    have unchanged : y.getReg reg=t.getReg reg := by cases reg <;> first | exact (hr (by decide)).elim | rfl
    exact unchanged.trans (rt reg hr)
#print axioms quot_first
end ShrincsGolfCandidate.Caps2833.WireDrop
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDrop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 8192
def Direct (v : Variant) : Prop := ∀ (s : MachineState) (k : Nat),s.pc=(if k=0 then v.emptyExit else v.firstFound) →
    s.getReg .x16=.ofNat 64 k → (k≠0 → v≠.quot → s.getReg v.lengthReg=.ofNat 64 k) →
    ∃ (t : MachineState) (c : Nat),Steps verifyImage s c c t ∧ c≤2 ∧ t.pc=v.after (decide (k=0)) ∧
       t.getReg v.lengthReg=.ofNat 64 k ∧ t.getReg .x16=.ofNat 64 k ∧
       RegsPreserved [v.lengthReg] s t ∧ ∀ a,t.getMem a=s.getMem a
private def groupemptyWords : List (BitVec 32) := [0x00000093#32]
private theorem groupemptyCode : CodeAt verifyImage 8592#64 groupemptyWords := Verify.Code.codeAt 1124 _ (by decide) (by decide +kernel)
shrincs_block groupempty := symRun {} groupemptyWords 8592 1
theorem group_direct : Direct .group := by
  intro s k pc len reg
  by_cases zero : k=0
  · subst k
    rw [if_pos rfl] at pc
    have H:=symRun_sound groupempty groupemptyCode s pc (by trivial)
    refine ⟨_,_,H,by decide,rfl,rfl,len,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · rw [if_neg zero] at pc
    simp only [decide_eq_false zero]
    exact ⟨s,0,Steps.refl _,by decide,pc,reg zero (by intro h;cases h),len,RegsPreserved.refl _ _,fun _=>rfl⟩
private def quotemptyWords : List (BitVec 32) := [0x00000a13#32]
private theorem quotemptyCode : CodeAt verifyImage 9440#64 quotemptyWords := Verify.Code.codeAt 1336 _ (by decide) (by decide +kernel)
shrincs_block quotempty := symRun {} quotemptyWords 9440 1
private def quotdirectWords : List (BitVec 32) := [0x00080a13#32,0x0080006f#32]
private theorem quotdirectCode : CodeAt verifyImage 9432#64 quotdirectWords := Verify.Code.codeAt 1334 _ (by decide) (by decide +kernel)
shrincs_block quotdirect := symRun {} quotdirectWords 9432 2
theorem quot_direct : Direct .quot := by
  intro s k pc len reg
  by_cases zero : k=0
  · subst k
    rw [if_pos rfl] at pc
    have H:=symRun_sound quotempty quotemptyCode s pc (by trivial)
    refine ⟨_,_,H,by decide,rfl,rfl,len,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · rw [if_neg zero] at pc
    simp only [decide_eq_false zero]
    have H:=symRun_sound quotdirect quotdirectCode s pc (by trivial)
    exact ⟨_,_,H,by decide,rfl,len,len,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
private def bucketemptyWords : List (BitVec 32) := [0x00000393#32]
private theorem bucketemptyCode : CodeAt verifyImage 9540#64 bucketemptyWords := Verify.Code.codeAt 1361 _ (by decide) (by decide +kernel)
shrincs_block bucketempty := symRun {} bucketemptyWords 9540 1
theorem bucket_direct : Direct .bucket := by
  intro s k pc len reg
  by_cases zero : k=0
  · subst k
    rw [if_pos rfl] at pc
    have H:=symRun_sound bucketempty bucketemptyCode s pc (by trivial)
    refine ⟨_,_,H,by decide,rfl,rfl,len,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · rw [if_neg zero] at pc
    simp only [decide_eq_false zero]
    exact ⟨s,0,Steps.refl _,by decide,pc,reg zero (by intro h;cases h),len,RegsPreserved.refl _ _,fun _=>rfl⟩
theorem direct (v : Variant) : Direct v := by
  cases v
  · exact group_direct
  · exact quot_direct
  · exact bucket_direct
#print axioms direct
end ShrincsGolfCandidate.Caps2833.WireDrop
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDrop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
def bucketAddrWords : List (BitVec 32) := [0xfffe0e1b#32,0x020e1813#32,0x01e85813#32,0x01088833#32]
theorem bucketAddrCode : CodeAt verifyImage 9676#64 bucketAddrWords := Verify.Code.codeAt 1395 bucketAddrWords (by decide) (by decide +kernel)
def bucketLoadWords : List (BitVec 32) := [0x00082803#32]
theorem bucketLoadCode : CodeAt verifyImage 9692#64 bucketLoadWords := Verify.Code.codeAt 1399 bucketLoadWords (by decide) (by decide +kernel)
def bucketEndWords : List (BitVec 32) := [0xfe0802e3#32]
theorem bucketEndCode : CodeAt verifyImage 9696#64 bucketEndWords := Verify.Code.codeAt 1400 bucketEndWords (by decide) (by decide +kernel)
shrincs_block bucketAddr := symRun {} bucketAddrWords 9676 4
shrincs_block bucketEnd := symRun {} bucketEndWords 9696 1
theorem bucketBranch (x : MachineState) (w : BitVec 32) (pc : x.pc=9696#64) (val : x.getReg .x16=w.signExtend 64) :
    Steps verifyImage x 1 1 (x.setPC (if w=0#32 then 9668#64 else 9700#64)) := by
  let y:=x.setPC (if w=0#32 then 9668#64 else 9700#64)
  have last : fetch verifyImage x=some (.base (.BEQ .x16 .x0 8164)) := (bucketEndCode.fetch x pc).trans rfl
  have branch : Steps verifyImage x 1 1 y := (Steps.step last
    (branch_sign_zero (s:=x) (r:=.x16) (dst:=9668#64) (tail:=9700#64) (I:=.base (.BEQ .x16 .x0 8164)) (imm:=0xffffffffffffffe4#64) (start:=9696#64) rfl pc (by decide) (by decide) val) (Steps.refl _)).of_eq rfl (by decide)
  exact branch
theorem bucketAddress (s : MachineState) (i : Fin 19) (b : Nat) (pc : s.pc=Variant.bucket.test)
    (index : s.getReg Variant.bucket.idx=BitVec.ofNat 64 (i.val+1)) (sb : s.getReg Variant.bucket.base=BitVec.ofNat 64 b) :
    ∃ t,Steps verifyImage s 4 4 t ∧ t.pc=9692#64 ∧ t.getReg .x16=WireBank.slot b i ∧
        t.getReg .x28=BitVec.ofNat 64 i.val ∧ RegsPreserved [Variant.bucket.idx,Variant.bucket.tmp] s t ∧ ∀ z,t.getMem z=s.getMem z := by
  let t:=bucketAddr.res.toState s
  have entry : Steps verifyImage s 4 4 t := symRun_sound bucketAddr bucketAddrCode s pc (by trivial)
  have ih : s.getReg .x28=BitVec.ofNat 64 (i.val+1) := index
  have ib : s.getReg .x17=BitVec.ofNat 64 b := sb
  have addr : t.getReg .x16=WireBank.slot b i := by
    simp only [t,Result.toState_getReg,bucketAddr.res,RegFile.get,E.eval,BinOp.eval,ih,ib]
    change BitVec.ofNat 64 b + ((((wordResult .add ((BitVec.ofNat 64 (i.val+1)).truncate 32) 0xffffffff#32).signExtend 64) <<< 32) >>> 30) = _
    rw [(scaled_index i).2];exact (BitVec.ofNat_add b (4*i.val)).symm
  have dec : t.getReg .x28=BitVec.ofNat 64 i.val := by
    simp only [t,Result.toState_getReg,bucketAddr.res,RegFile.get,E.eval,BinOp.eval,ih];exact (scaled_index i).1
  refine ⟨t,entry,rfl,addr,dec,?_,fun a=>rfl⟩
  exact SymState.regsPreserved (by decide) s _
def bucketLoaded (t : MachineState) := (t.setReg .x16 ((t.getWord32 (t.getReg .x16)).signExtend 64)).setPC 9696#64
theorem bucketLoad (t : MachineState) (p : t.pc=9692#64) (valid : accessValid (t.getReg .x16) 4=true) :
    Steps verifyImage t 1 1 (bucketLoaded t) := by
  have f : fetch verifyImage t=some (.base (.LW .x16 .x16 0)) := (bucketLoadCode.fetch t p).trans rfl
  have hp : t.pc+4#64=9696#64 := by rw [p];rfl
  have step:=WireOps.lw0 t (.base (.LW .x16 .x16 0)) .x16 .x16 9696#64 rfl hp valid
  exact (Steps.step f step (Steps.refl _)).of_eq rfl (by decide)
theorem bucket_probe : Probe .bucket := by
  intro i b al room s pc index sb
  obtain ⟨t,entry,tp,addr,dec,rt,mem⟩:=bucketAddress s i b pc index sb
  have valid : accessValid (t.getReg .x16) 4=true := by
    rw [addr];exact scratch_valid b i al room (by have hi:=i.isLt;omega)
  let x:=bucketLoaded t
  have load : Steps verifyImage t 1 1 x := bucketLoad t tp valid
  have val : x.getReg .x16=(s.getWord32 (WireBank.slot b i)).signExtend 64 := by
    change (t.getWord32 (t.getReg .x16)).signExtend 64=_;rw [addr,getWord32_congr _ _ mem]
  let y:=x.setPC (if s.getWord32 (WireBank.slot b i)=0#32 then 9668#64 else 9700#64)
  have last : Steps verifyImage x 1 1 y := bucketBranch x _ rfl val
  refine ⟨y,(entry.trans load).trans last,rfl,dec,?_,mem⟩
  intro reg hr
  have unchanged : y.getReg reg=t.getReg reg := by
    cases reg <;> first | exact (hr (by decide)).elim | rfl
  exact unchanged.trans (rt reg hr)
#print axioms bucket_probe
end ShrincsGolfCandidate.Caps2833.WireDrop
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDrop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
def groupAddrWords : List (BitVec 32) := [0xfff5051b#32,0x02051813#32,0x01e85813#32,0x010b8833#32]
theorem groupAddrCode : CodeAt verifyImage 8540#64 groupAddrWords := Verify.Code.codeAt 1111 groupAddrWords (by decide) (by decide +kernel)
def groupLoadWords : List (BitVec 32) := [0x00082803#32]
theorem groupLoadCode : CodeAt verifyImage 8556#64 groupLoadWords := Verify.Code.codeAt 1115 groupLoadWords (by decide) (by decide +kernel)
def groupEndWords : List (BitVec 32) := [0xfe0802e3#32]
theorem groupEndCode : CodeAt verifyImage 8560#64 groupEndWords := Verify.Code.codeAt 1116 groupEndWords (by decide) (by decide +kernel)
shrincs_block groupAddr := symRun {} groupAddrWords 8540 4
shrincs_block groupEnd := symRun {} groupEndWords 8560 1
theorem groupBranch (x : MachineState) (w : BitVec 32) (pc : x.pc=8560#64) (val : x.getReg .x16=w.signExtend 64) :
    Steps verifyImage x 1 1 (x.setPC (if w=0#32 then 8532#64 else 8564#64)) := by
  let y:=x.setPC (if w=0#32 then 8532#64 else 8564#64)
  have last : fetch verifyImage x=some (.base (.BEQ .x16 .x0 8164)) := (groupEndCode.fetch x pc).trans rfl
  have branch : Steps verifyImage x 1 1 y := (Steps.step last
    (branch_sign_zero (s:=x) (r:=.x16) (dst:=8532#64) (tail:=8564#64) (I:=.base (.BEQ .x16 .x0 8164)) (imm:=0xffffffffffffffe4#64) (start:=8560#64) rfl pc (by decide) (by decide) val) (Steps.refl _)).of_eq rfl (by decide)
  exact branch
theorem groupAddress (s : MachineState) (i : Fin 19) (b : Nat) (pc : s.pc=Variant.group.test)
    (index : s.getReg Variant.group.idx=BitVec.ofNat 64 (i.val+1)) (sb : s.getReg Variant.group.base=BitVec.ofNat 64 b) :
    ∃ t,Steps verifyImage s 4 4 t ∧ t.pc=8556#64 ∧ t.getReg .x16=WireBank.slot b i ∧
        t.getReg .x10=BitVec.ofNat 64 i.val ∧ RegsPreserved [Variant.group.idx,Variant.group.tmp] s t ∧ ∀ z,t.getMem z=s.getMem z := by
  let t:=groupAddr.res.toState s
  have entry : Steps verifyImage s 4 4 t := symRun_sound groupAddr groupAddrCode s pc (by trivial)
  have ih : s.getReg .x10=BitVec.ofNat 64 (i.val+1) := index
  have ib : s.getReg .x23=BitVec.ofNat 64 b := sb
  have addr : t.getReg .x16=WireBank.slot b i := by
    simp only [t,Result.toState_getReg,groupAddr.res,RegFile.get,E.eval,BinOp.eval,ih,ib]
    change BitVec.ofNat 64 b + ((((wordResult .add ((BitVec.ofNat 64 (i.val+1)).truncate 32) 0xffffffff#32).signExtend 64) <<< 32) >>> 30) = _
    rw [(scaled_index i).2];exact (BitVec.ofNat_add b (4*i.val)).symm
  have dec : t.getReg .x10=BitVec.ofNat 64 i.val := by
    simp only [t,Result.toState_getReg,groupAddr.res,RegFile.get,E.eval,BinOp.eval,ih];exact (scaled_index i).1
  refine ⟨t,entry,rfl,addr,dec,?_,fun a=>rfl⟩
  exact SymState.regsPreserved (by decide) s _
def groupLoaded (t : MachineState) := (t.setReg .x16 ((t.getWord32 (t.getReg .x16)).signExtend 64)).setPC 8560#64
theorem groupLoad (t : MachineState) (p : t.pc=8556#64) (valid : accessValid (t.getReg .x16) 4=true) :
    Steps verifyImage t 1 1 (groupLoaded t) := by
  have f : fetch verifyImage t=some (.base (.LW .x16 .x16 0)) := (groupLoadCode.fetch t p).trans rfl
  have hp : t.pc+4#64=8560#64 := by rw [p];rfl
  have step:=WireOps.lw0 t (.base (.LW .x16 .x16 0)) .x16 .x16 8560#64 rfl hp valid
  exact (Steps.step f step (Steps.refl _)).of_eq rfl (by decide)
theorem group_probe : Probe .group := by
  intro i b al room s pc index sb
  obtain ⟨t,entry,tp,addr,dec,rt,mem⟩:=groupAddress s i b pc index sb
  have valid : accessValid (t.getReg .x16) 4=true := by
    rw [addr];exact scratch_valid b i al room (by have hi:=i.isLt;omega)
  let x:=groupLoaded t
  have load : Steps verifyImage t 1 1 x := groupLoad t tp valid
  have val : x.getReg .x16=(s.getWord32 (WireBank.slot b i)).signExtend 64 := by
    change (t.getWord32 (t.getReg .x16)).signExtend 64=_;rw [addr,getWord32_congr _ _ mem]
  let y:=x.setPC (if s.getWord32 (WireBank.slot b i)=0#32 then 8532#64 else 8564#64)
  have last : Steps verifyImage x 1 1 y := groupBranch x _ rfl val
  refine ⟨y,(entry.trans load).trans last,rfl,dec,?_,mem⟩
  intro reg hr
  have unchanged : y.getReg reg=t.getReg reg := by
    cases reg <;> first | exact (hr (by decide)).elim | rfl
  exact unchanged.trans (rt reg hr)
#print axioms group_probe
end ShrincsGolfCandidate.Caps2833.WireDrop
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDrop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
def quotAddrWords : List (BitVec 32) := [0xfffa0a1b#32,0x020a1793#32,0x01e7d793#32,0x00f407b3#32]
theorem quotAddrCode : CodeAt verifyImage 9404#64 quotAddrWords := Verify.Code.codeAt 1327 quotAddrWords (by decide) (by decide +kernel)
def quotLoadWords : List (BitVec 32) := [0x0007a783#32]
theorem quotLoadCode : CodeAt verifyImage 9420#64 quotLoadWords := Verify.Code.codeAt 1331 quotLoadWords (by decide) (by decide +kernel)
def quotEndWords : List (BitVec 32) := [0xfe0782e3#32]
theorem quotEndCode : CodeAt verifyImage 9424#64 quotEndWords := Verify.Code.codeAt 1332 quotEndWords (by decide) (by decide +kernel)
shrincs_block quotAddr := symRun {} quotAddrWords 9404 4
shrincs_block quotEnd := symRun {} quotEndWords 9424 1
theorem quotBranch (x : MachineState) (w : BitVec 32) (pc : x.pc=9424#64) (val : x.getReg .x15=w.signExtend 64) :
    Steps verifyImage x 1 1 (x.setPC (if w=0#32 then 9396#64 else 9428#64)) := by
  let y:=x.setPC (if w=0#32 then 9396#64 else 9428#64)
  have last : fetch verifyImage x=some (.base (.BEQ .x15 .x0 8164)) := (quotEndCode.fetch x pc).trans rfl
  have branch : Steps verifyImage x 1 1 y := (Steps.step last
    (branch_sign_zero (s:=x) (r:=.x15) (dst:=9396#64) (tail:=9428#64) (I:=.base (.BEQ .x15 .x0 8164)) (imm:=0xffffffffffffffe4#64) (start:=9424#64) rfl pc (by decide) (by decide) val) (Steps.refl _)).of_eq rfl (by decide)
  exact branch
theorem quotAddress (s : MachineState) (i : Fin 19) (b : Nat) (pc : s.pc=Variant.quot.test)
    (index : s.getReg Variant.quot.idx=BitVec.ofNat 64 (i.val+1)) (sb : s.getReg Variant.quot.base=BitVec.ofNat 64 b) :
    ∃ t,Steps verifyImage s 4 4 t ∧ t.pc=9420#64 ∧ t.getReg .x15=WireBank.slot b i ∧
        t.getReg .x20=BitVec.ofNat 64 i.val ∧ RegsPreserved [Variant.quot.idx,Variant.quot.tmp] s t ∧ ∀ z,t.getMem z=s.getMem z := by
  let t:=quotAddr.res.toState s
  have entry : Steps verifyImage s 4 4 t := symRun_sound quotAddr quotAddrCode s pc (by trivial)
  have ih : s.getReg .x20=BitVec.ofNat 64 (i.val+1) := index
  have ib : s.getReg .x8=BitVec.ofNat 64 b := sb
  have addr : t.getReg .x15=WireBank.slot b i := by
    simp only [t,Result.toState_getReg,quotAddr.res,RegFile.get,E.eval,BinOp.eval,ih,ib]
    change BitVec.ofNat 64 b + ((((wordResult .add ((BitVec.ofNat 64 (i.val+1)).truncate 32) 0xffffffff#32).signExtend 64) <<< 32) >>> 30) = _
    rw [(scaled_index i).2];exact (BitVec.ofNat_add b (4*i.val)).symm
  have dec : t.getReg .x20=BitVec.ofNat 64 i.val := by
    simp only [t,Result.toState_getReg,quotAddr.res,RegFile.get,E.eval,BinOp.eval,ih];exact (scaled_index i).1
  refine ⟨t,entry,rfl,addr,dec,?_,fun a=>rfl⟩
  exact SymState.regsPreserved (by decide) s _
def quotLoaded (t : MachineState) := (t.setReg .x15 ((t.getWord32 (t.getReg .x15)).signExtend 64)).setPC 9424#64
theorem quotLoad (t : MachineState) (p : t.pc=9420#64) (valid : accessValid (t.getReg .x15) 4=true) :
    Steps verifyImage t 1 1 (quotLoaded t) := by
  have f : fetch verifyImage t=some (.base (.LW .x15 .x15 0)) := (quotLoadCode.fetch t p).trans rfl
  have hp : t.pc+4#64=9424#64 := by rw [p];rfl
  have step:=WireOps.lw0 t (.base (.LW .x15 .x15 0)) .x15 .x15 9424#64 rfl hp valid
  exact (Steps.step f step (Steps.refl _)).of_eq rfl (by decide)
theorem quot_probe : Probe .quot := by
  intro i b al room s pc index sb
  obtain ⟨t,entry,tp,addr,dec,rt,mem⟩:=quotAddress s i b pc index sb
  have valid : accessValid (t.getReg .x15) 4=true := by
    rw [addr];exact scratch_valid b i al room (by have hi:=i.isLt;omega)
  let x:=quotLoaded t
  have load : Steps verifyImage t 1 1 x := quotLoad t tp valid
  have val : x.getReg .x15=(s.getWord32 (WireBank.slot b i)).signExtend 64 := by
    change (t.getWord32 (t.getReg .x15)).signExtend 64=_;rw [addr,getWord32_congr _ _ mem]
  let y:=x.setPC (if s.getWord32 (WireBank.slot b i)=0#32 then 9396#64 else 9428#64)
  have last : Steps verifyImage x 1 1 y := quotBranch x _ rfl val
  refine ⟨y,(entry.trans load).trans last,rfl,dec,?_,mem⟩
  intro reg hr
  have unchanged : y.getReg reg=t.getReg reg := by
    cases reg <;> first | exact (hr (by decide)).elim | rfl
  exact unchanged.trans (rt reg hr)
#print axioms quot_probe
end ShrincsGolfCandidate.Caps2833.WireDrop
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDrop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
theorem probe (v : Variant) : Probe v := by
  cases v
  · exact group_probe
  · exact quot_probe
  · exact bucket_probe
#print axioms probe
end ShrincsGolfCandidate.Caps2833.WireDrop
end
