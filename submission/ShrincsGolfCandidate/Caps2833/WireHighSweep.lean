import ShrincsGolfCandidate.Caps2833.WireHighGroupRun
import ShrincsGolfCandidate.Caps2833.WireCanonical

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WireHighCtx
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads F5Caps2833.Wire.Cost
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
def good (raw : Raw) (n : Nat) := ∀ i : Fin n,groupNat raw i.val<radix^36
instance (raw : Raw) (n : Nat) : Decidable (good raw n) := inferInstanceAs (Decidable (∀ i : Fin n,groupNat raw i.val<radix^36))
theorem good_succ (raw : Raw) (n : Nat) : good raw (n+1) ↔ good raw n ∧ groupNat raw n<radix^36 := by
  constructor
  · intro H;exact ⟨fun i=>H ⟨i.val,by omega⟩,H ⟨n,by omega⟩⟩
  · rintro ⟨H,z⟩ i
    by_cases small:i.val<n
    · exact H ⟨i.val,small⟩
    · have eq:i.val=n := by have:=i.isLt;omega
      rw [eq];exact z

def Entry (s : MachineState) (r : Bool) (raw : Raw) (g : Nat) := s.pc=0x1ffc#64 ∧
  s.getReg .x5=BitVec.ofNat 64 g ∧ s.getReg .x21=BitVec.ofNat 64 (bitOffset g 0) ∧ Prefix r raw s (36*g)

theorem early (p : Nat) (r : Bool) (raw : Raw) (s : MachineState) (pnl : Panel p raw s) (initial : Entry s r raw 0) :
    ∀ n≤4,∃ (t : MachineState) (ns c : Nat), Steps verifyImage s ns c t ∧ c≤4982*n ∧ Panel p raw t ∧
      RegsPreserved outerChanges s t ∧ MemEqOutside (outerWrites p) s t ∧
      (if good raw n then Entry t r raw n else t.pc=0x228c#64) := by
  intro n
  induction n with
  | zero =>
    intro _
    have G : good raw 0 := by intro i;exact Fin.elim0 i
    exact ⟨s,0,0,Steps.refl _,by decide,pnl,RegsPreserved.refl _ _,MemEqOutside.refl _ _,by rw [if_pos G];exact initial⟩
  | succ n ih =>
    intro cap
    obtain ⟨u,n₁,c₁,su,b₁,pU,r₁,f₁,atU⟩:=ih (by omega)
    by_cases old : good raw n
    · rw [if_pos old] at atU
      obtain ⟨pc,group,bit,P⟩:=atU
      let g : Fin 5:=⟨n,by omega⟩
      obtain ⟨t,n₂,c₂,ut,b₂,pT,r₂,f₂,atT⟩:=one_group p r raw g u pU pc group bit P
      have early : g.val<4 := by dsimp [g];omega
      have fee:=fee4 raw g early
      have rule : fitsGroup raw g ↔ good raw (n+1) := by
        unfold fitsGroup;change (n=4 ∨ groupNat raw n<radix^36) ↔ _
        rw [good_succ];simp [old,show n≠4 by omega]
      refine ⟨_,_,_,su.trans ut,by omega,pT,fun k h=>(r₂ k h).trans (r₁ k h),f₁.trans f₂,?_⟩
      by_cases ok : good raw (n+1)
      · rw [if_pos (rule.mpr ok)] at atT;rw [if_pos ok]
        have pos : atEnd g=0x1ffc#64 := if_neg early.ne
        have len : WireHigh.length g=36 := if_neg early.ne
        have nn : 36*g.val+WireHigh.length g=36*(n+1) := by rw [len];dsimp [g];omega
        exact ⟨atT.pc.trans pos,atT.group,atT.bit,nn ▸ atT.nodes⟩
      · rw [if_neg (mt rule.mp ok)] at atT;rw [if_neg ok];exact atT
    · rw [if_neg old] at atU
      have bad : ¬good raw (n+1) := fun h=>old ((good_succ raw n).mp h).1
      refine ⟨_,_,_,su,by omega,pU,r₁,f₁,?_⟩
      rw [if_neg bad];exact atU

theorem all_groups (p : Nat) (r : Bool) (raw : Raw) (s : MachineState) (pnl : Panel p raw s) (initial : Entry s r raw 0) :
    ∃ (t : MachineState) (ns c : Nat), Steps verifyImage s ns c t ∧ c≤24869 ∧ Panel p raw t ∧
      RegsPreserved outerChanges s t ∧ MemEqOutside (outerWrites p) s t ∧
      (if good raw 4 then Accepted p r raw 4 t else t.pc=0x228c#64) := by
  obtain ⟨u,n,c,su,cb,pu,ur,uf,E⟩:=early p r raw s pnl initial 4 (by decide)
  by_cases ok : good raw 4
  · rw [if_pos ok] at E
    simp only [if_pos ok]
    obtain ⟨pc,group,bit,P⟩:=E
    obtain ⟨t,m,w,ut,bb,pp,rr,ff,here⟩:=one_group p r raw 4 u pu pc group bit P
    have H : fitsGroup raw 4 := Or.inl rfl
    rw [if_pos H] at here
    exact ⟨_,_,_,su.trans ut,by have z:=fee5 raw;omega,pp,fun k h=>(rr k h).trans (ur k h),uf.trans ff,here⟩
  · rw [if_neg ok] at E
    simp only [if_neg ok]
    exact ⟨_,_,_,su,by omega,pu,ur,uf,E⟩

theorem rejected {r : Bool} {raw : Raw} (bad : ¬good raw 4) : decode r raw=none := by
  by_contra! h
  have P:=(decode_iff_physicalChecks r raw).mp (Option.isSome_iff_ne_none.mpr h)
  apply bad;intro i
  have G:=group_plane raw (⟨i.val,by have:=i.isLt;omega⟩ : Fin 5)
  exact G ▸ P.1 i.val i.isLt
#print axioms all_groups
#print axioms rejected
end ShrincsGolfCandidate.Caps2833.WireHighCtx
