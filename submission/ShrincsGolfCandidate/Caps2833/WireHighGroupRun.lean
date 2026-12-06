import ShrincsGolfCandidate.Caps2833.WireHighTraverse
import ShrincsGolfCandidate.Caps2833.WireHighGroups

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WireHighCtx
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads F5Caps2833.Wire.Cost
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 8192
def groupFee (raw : Raw) (g : Fin 5) := 30*count g+32+16*highCharge raw g+8*count g+85*pairs g
def atEnd (g : Fin 5) : Word := if g.val=4 then 0x22cc#64 else 0x1ffc#64
structure Accepted (p : Nat) (r : Bool) (raw : Raw) (g : Fin 5) (s : MachineState) : Prop where
  pc : s.pc=atEnd g
  group : s.getReg .x5=BitVec.ofNat 64 (g.val+1)
  bit : s.getReg .x21=BitVec.ofNat 64 (bitOffset (g.val+1) 0)
  nodes : Prefix r raw s (36*g.val+WireHigh.length g)
  width : s.getReg .x16=BitVec.ofNat 64 (widthAfter raw g)
  header : s.getWord32 (WireBank.slot (p+40) 19)=BitVec.ofNat 32 (widthAfter raw g)
  bank : BankAt s (p+40) (count g) (tailValue raw g)

theorem one_group (p : Nat) (r : Bool) (raw : Raw) (g : Fin 5) (s : MachineState) (pnl : Panel p raw s)
    (pc : s.pc=0x1ffc#64) (group : s.getReg .x5=BitVec.ofNat 64 g.val) (bit : s.getReg .x21=.ofNat 64 (bitOffset g 0))
    (pref : Prefix r raw s (36*g.val)) :
    ∃ (t : MachineState) (n c : Nat), Steps verifyImage s n c t ∧ c≤groupFee raw g ∧ Panel p raw t ∧
        RegsPreserved outerChanges s t ∧ MemEqOutside (outerWrites p) s t ∧
        (if fitsGroup raw g then Accepted p r raw g t else t.pc=0x228c#64) := by
  obtain ⟨u,n,c,su,cu,init,pu,mark,ur,uf⟩:=loaded p r raw g s pnl pc group bit pref
  obtain ⟨v,m,e,uv,cv,vpc,ctx,P,sz,hdr,bk,vr,vf⟩:=traverse p r raw g u init
  have vfr:=narrow vf
  have pnlV : Panel p raw v := pu.keep (narrow_regs vr) vfr (by intro k hk;apply aux_read pu vf k;simp only [List.mem_cons,List.not_mem_nil,or_false] at hk;omega)
  have bothR : RegsPreserved outerChanges s v := fun k h=>(narrow_regs vr k h).trans (ur k h)
  have bothF := uf.trans vfr
  by_cases ok:fitsGroup raw g
  · rw [if_pos ok] at vpc
    simp only [if_pos ok]
    obtain ⟨t,vt,ep,nx,off,rt,mt⟩:=next_group v p raw g ctx vpc ((aux_read pu vf 16 (by decide)).trans mark)
    have tr : RegsPreserved outerChanges v t := fun k hk=>rt k (by cases k <;> first | decide | exact (hk (by decide)).elim)
    refine ⟨_,_,_,(su.trans uv).trans vt,by unfold groupFee;omega,pnlV.keep tr (fun a _=>mt a) (fun _ _=>mt _),
      fun k h=>(tr k h).trans (bothR k h),fun a ha=>(mt a).trans (bothF a ha),?_⟩
    exact ⟨ep,nx,off,prefix_same mt P,(rt _ (by decide)).trans sz,(getWord32_congr _ _ mt _).trans hdr,
       fun i hi=>(getWord32_congr _ _ mt _).trans (bk i hi)⟩
  · rw [if_neg ok] at vpc
    simp only [if_neg ok]
    exact ⟨_,_,_,su.trans uv,by unfold groupFee;omega,pnlV,bothR,bothF,vpc⟩

theorem fee4 (raw : Raw) (g : Fin 5) (early : g.val<4) : groupFee raw g≤4982 := by
  have Z : g.val≠4 := by omega
  have A : groupNat raw g<2^545 := by change _%2^(bits g)<_;rw [bits,if_neg Z];exact Nat.mod_lt _ (by decide)
  have n:=loaded_le groups 18 (groupNat raw g) (2^545-1) (by omega) (by decide +kernel)
  rw [group_max] at n
  unfold groupFee highCharge count pairs
  simp only [if_neg Z];omega

theorem fee5 (raw : Raw) : groupFee raw 4≤4941 := by
  have A : groupNat raw 4<2^587 := Nat.mod_lt _ (by decide)
  have n:=loaded_le tail 19 (groupNat raw 4) (2^587-1) (by omega) (by decide +kernel)
  rw [tail_max] at n
  change 30*19+32+16*loadedCharge 19 (groupNat raw 4) tail+8*19+85*15≤4941
  omega
#print axioms one_group
#print axioms fee4
#print axioms fee5
end ShrincsGolfCandidate.Caps2833.WireHighCtx
