import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.FinalByte
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.BranchTactic
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LimbFrame
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLayerPrep
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignCompare
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.PrefixMath
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SourceRank

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignRoute0
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev mass (s : MachineState) := (extractHalfword (s.getMem (s.getReg .x9)) 2).setWidth 64
abbrev width (s : MachineState) := (extractHalfword (s.getMem (s.getReg .x9)) 3).setWidth 64
abbrev halfMass (s : MachineState) := mass s >>> 1
def frame (r : Reg) := r≠.x8 ∧ r≠.x14 ∧ r≠.x18 ∧ r≠.x20 ∧ r≠.x21 ∧ r≠.x31
private theorem unpack {a : Option (Result × List Guard)} {r : Result} {g : List Guard}
    (hr : a.map Prod.fst=some r) (hg : (a.map Prod.snd).getD []=g) : a=some (r,g) := by
  cases a with
  | none => cases hr
  | some p => obtain ⟨x,y⟩:=p; simp_all
def site : List OpLine := [(0x1f7c#64,0x0044da03#32),(0x1f80#64,0x000e8f93#32),(0x1f84#64,0x000f0413#32),(0x1f88#64,0x0b47fe63#32),(0x1f8c#64,0x001a5913#32),(0x1f90#64,0x08f96463#32),(0x1f94#64,0x00078a13#32),(0x1f98#64,0x0064da83#32),(0x1f9c#64,0x080a8663#32),(0x2018#64,0xfff7c713#32),(0x201c#64,0x00ea0a33#32),(0x2020#64,0x0064da83#32),(0x2024#64,0xf60a9ee3#32)]
theorem located : Located signImage site := by
  intro x hx; simp only [site,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 991 [0x0044da03#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 992 [0x000e8f93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 993 [0x000f0413#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 994 [0x0b47fe63#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 995 [0x001a5913#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 996 [0x08f96463#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 997 [0x00078a13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 998 [0x0064da83#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 999 [0x080a8663#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1030 [0xfff7c713#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1031 [0x00ea0a33#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1032 [0x0064da83#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1033 [0xf60a9ee3#32] (by decide) (by decide +kernel)
def saturatedTape : List OpLine := [(0x1f7c#64,0x0044da03#32),(0x1f80#64,0x000e8f93#32),(0x1f84#64,0x000f0413#32),(0x1f88#64,0x0b47fe63#32)]
private theorem saturated_loc : Located signImage saturatedTape := fun z hz=>located z ((show saturatedTape ⊆ site by decide) hz)
shrincs_block saturatedResult := (branchRun {noAlias:=true} 8260#64 saturatedTape SymState.init).map Prod.fst
wots_guards saturatedGuard := ((branchRun {noAlias:=true} 8260#64 saturatedTape SymState.init).map Prod.snd).getD []
theorem saturated_run (s : MachineState) (p : s.pc = 8060#64)
    (room : Within (s.getReg .x9) 8) (range : (s.getReg .x15).ult (mass s)=false) :
    let t:=saturatedResult.res.toState s
    Steps signImage s 4 4 t ∧ t.pc=8260#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
    t.getReg .x31=s.getReg .x29 ∧ t.getReg .x8=s.getReg .x30 := by
  have g : GuardsHold s saturatedGuard.val := by
    intro x hx
    simp only [saturatedGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · change (if !(s.getReg .x15).ult (mass s) then 8260#64 else 8076#64) = 8260#64
      simp [range]
  have ok : saturatedResult.res.obligs s := by
    simp only [Result.obligs,saturatedResult.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact room.1 | exact room.halfAccess 4 (by decide) (by decide) | exact room.halfAccess 6 (by decide) (by decide)
  have st:=(branchRun_sound _ _ s _ _ _ _ _ saturated_loc (unpack saturatedResult saturatedGuard) ((Oblig.all_iff ..).mp ok) g).1
  change Steps signImage (SymState.init.toState s 8060#64) 4 4 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl⟩
  intro r fr; cases r <;> simp [frame] at fr <;> rfl
def directTape : List OpLine := [(0x1f7c#64,0x0044da03#32),(0x1f80#64,0x000e8f93#32),(0x1f84#64,0x000f0413#32),(0x1f88#64,0x0b47fe63#32),(0x1f8c#64,0x001a5913#32),(0x1f90#64,0x08f96463#32),(0x1f94#64,0x00078a13#32),(0x1f98#64,0x0064da83#32),(0x1f9c#64,0x080a8663#32)]
private theorem direct_loc : Located signImage directTape := fun z hz=>located z ((show directTape ⊆ site by decide) hz)
shrincs_block directResult := (branchRun {noAlias:=true} 8096#64 directTape SymState.init).map Prod.fst
wots_guards directGuard := ((branchRun {noAlias:=true} 8096#64 directTape SymState.init).map Prod.snd).getD []
theorem direct_run (s : MachineState) (p : s.pc = 8060#64)
    (room : Within (s.getReg .x9) 8) (range : (s.getReg .x15).ult (mass s)=true)
    (side : (halfMass s).ult (s.getReg .x15)=false) (nz : width s ≠ 0) :
    let t:=directResult.res.toState s
    Steps signImage s 9 9 t ∧ t.pc=8096#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
    t.getReg .x18=halfMass s ∧ t.getReg .x21=width s ∧ t.getReg .x20=s.getReg .x15 := by
  have g : GuardsHold s directGuard.val := by
    intro x hx
    simp only [directGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · change (if !(s.getReg .x15).ult (mass s) then 8260#64 else 8076#64) = 8076#64
      simp [range]
    · change (if (halfMass s).ult (s.getReg .x15) then 8216#64 else 8084#64) = 8084#64
      simp [side]
    · change (if width s == 0 then 8232#64 else 8096#64) = 8096#64
      simp [nz] <;> exact nz
  have ok : directResult.res.obligs s := by
    simp only [Result.obligs,directResult.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact room.1 | exact room.halfAccess 4 (by decide) (by decide) | exact room.halfAccess 6 (by decide) (by decide)
  have st:=(branchRun_sound _ _ s _ _ _ _ _ direct_loc (unpack directResult directGuard) ((Oblig.all_iff ..).mp ok) g).1
  change Steps signImage (SymState.init.toState s 8060#64) 9 9 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl,rfl⟩
  intro r fr; cases r <;> simp [frame] at fr <;> rfl
def mirrorTape : List OpLine := [(0x1f7c#64,0x0044da03#32),(0x1f80#64,0x000e8f93#32),(0x1f84#64,0x000f0413#32),(0x1f88#64,0x0b47fe63#32),(0x1f8c#64,0x001a5913#32),(0x1f90#64,0x08f96463#32),(0x2018#64,0xfff7c713#32),(0x201c#64,0x00ea0a33#32),(0x2020#64,0x0064da83#32),(0x2024#64,0xf60a9ee3#32)]
private theorem mirror_loc : Located signImage mirrorTape := fun z hz=>located z ((show mirrorTape ⊆ site by decide) hz)
shrincs_block mirrorResult := (branchRun {noAlias:=true} 8096#64 mirrorTape SymState.init).map Prod.fst
wots_guards mirrorGuard := ((branchRun {noAlias:=true} 8096#64 mirrorTape SymState.init).map Prod.snd).getD []
theorem mirror_run (s : MachineState) (p : s.pc = 8060#64)
    (room : Within (s.getReg .x9) 8) (range : (s.getReg .x15).ult (mass s)=true)
    (side : (halfMass s).ult (s.getReg .x15)=true) (nz : width s ≠ 0) :
    let t:=mirrorResult.res.toState s
    Steps signImage s 10 10 t ∧ t.pc=8096#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
    t.getReg .x18=halfMass s ∧ t.getReg .x21=width s ∧ t.getReg .x20=mass s + (~~~s.getReg .x15) := by
  have g : GuardsHold s mirrorGuard.val := by
    intro x hx
    simp only [mirrorGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · change (if !(s.getReg .x15).ult (mass s) then 8260#64 else 8076#64) = 8076#64
      simp [range]
    · change (if (halfMass s).ult (s.getReg .x15) then 8216#64 else 8084#64) = 8216#64
      simp [side]
    · change (if width s != 0 then 8096#64 else 8232#64) = 8096#64
      simp [nz] <;> exact nz
  have ok : mirrorResult.res.obligs s := by
    simp only [Result.obligs,mirrorResult.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact room.1 | exact room.halfAccess 4 (by decide) (by decide) | exact room.halfAccess 6 (by decide) (by decide)
  have st:=(branchRun_sound _ _ s _ _ _ _ _ mirror_loc (unpack mirrorResult mirrorGuard) ((Oblig.all_iff ..).mp ok) g).1
  change Steps signImage (SymState.init.toState s 8060#64) 10 10 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl,?_⟩
  intro r fr; cases r <;> simp [frame] at fr <;> rfl
  change mass s+((s.getReg .x15) ^^^ BitVec.allOnes 64)=_
  rw [BitVec.xor_allOnes]
#print axioms mirror_run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignRoute0
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignPrefix0
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def reflectFrame (r : Reg) := r≠.x14 ∧ r≠.x8 ∧ r≠.x31
def frame (r : Reg) := SignRoute0.frame r ∧ SignCell0.frame r ∧ reflectFrame r
private theorem direct_preserves (s : MachineState) (r : Reg) (hr : reflectFrame r) :
    (SignReflect0.directResult.res.toState s).getReg r=s.getReg r := by
  cases r <;> simp [reflectFrame] at hr <;> rfl
private theorem reflected_preserves (s : MachineState) (r : Reg) (hr : reflectFrame r) :
    (SignReflect0.reflectedResult.res.toState s).getReg r=s.getReg r := by
  cases r <;> simp [reflectFrame] at hr <;> rfl

/-- Execute one entire prefix-count lookup, including descriptor loads and every variable-width table read. -/
theorem run (s : MachineState) (x : Desc) (m : Nat) (caps : List Nat)
    (pc : s.pc = 8060#64) (rom : Loaded true s)
    (rid : x.id<124) (safe : SafeDesc x) (header : Header true x) (cells : Cells true x)
    (spec : x.t.Spec caps) (desc : s.getReg .x9=dataAddr true (rowAddr true x.id))
    (base : s.getReg .x28=baseFor true) (massIn : s.getReg .x15=BitVec.ofNat 64 m)
    (m_bound : m<2048) (total : pairNat (s.getReg .x29) (s.getReg .x30)=x.t.total) :
    ∃ (n c : Nat) (t : MachineState), n≤85 ∧ c≤88 ∧ Steps signImage s n c t ∧ t.pc=8260#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x31) (t.getReg .x8)=readHalf x.t.raw x.t.mass x.t.total m := by
  obtain ⟨rm,ww⟩:=rom.desc_values x rid desc header
  change SignRoute0.mass s=BitVec.ofNat 64 x.t.mass at rm
  change SignRoute0.width s=BitVec.ofNat 64 x.width at ww
  have room : Within (s.getReg .x9) 8 := desc ▸ allocated true _ 8 (row_aligned true _) (by have z:=row_inside true _ rid;omega)
  have bound:=safe.2.2.2.2.1
  have halfEq : SignRoute0.halfMass s=BitVec.ofNat 64 (x.t.mass/2) := by
    change ((_ : BitVec 64) >>> 1)=_
    rw [rm,half_word _ bound]
  have range : (s.getReg .x15).ult (SignRoute0.mass s)=decide (m<x.t.mass) := by
    change (s.getReg .x15).ult _=_
    rw [massIn,rm,word_ult_small _ _ (by omega) (by omega)]
  have side : (SignRoute0.halfMass s).ult (s.getReg .x15)=decide (x.t.mass/2<m) := by
    rw [halfEq,massIn,word_ult_small _ _ (by omega) (by omega)]
  have nz : SignRoute0.width s≠0 := by
    intro h
    have ep := congrArg BitVec.toNat (ww.symm.trans h)
    have small:=safe.2.2.2.1
    have positive:=safe.2.2.1
    change x.width%(2^64)=0 at ep;omega
  by_cases inside : m<x.t.mass
  · have inrange : (s.getReg .x15).ult (SignRoute0.mass s)=true := range.trans (by simp [inside])
    by_cases mirrored : x.t.mass/2<m
    · have hside : (SignRoute0.halfMass s).ult (s.getReg .x15)=true := side.trans (by simp [mirrored])
      let u:=SignRoute0.mirrorResult.res.toState s
      obtain ⟨a,pcU,memU,regsU,halfU,widthU,indexU⟩:=SignRoute0.mirror_run s pc room inrange hside nz
      have idxU : u.getReg .x20=BitVec.ofNat 64 (x.t.mass-1-m) := by
        rw [show u.getReg .x20=_ from indexU,rm,massIn,mirrored_word _ _ bound inside]
      have left : (x.t.mass-1-m)≤x.t.mass/2 := by omega
      have proper : (x.t.mass-1-m)<x.t.mass := by omega
      have key9 : u.getReg .x9=s.getReg .x9 := regsU _ (by simp [SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame])
      have key28 : u.getReg .x28=s.getReg .x28 := regsU _ (by simp [SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame])
      obtain ⟨n,c,t,bn,bc,b,pcT,memT,regsT,value⟩:=SignCell0.run u x (x.t.mass-1-m) (rom.mem_eq memU) pcU rid safe header cells
        (key9.trans desc) (key28.trans base) idxU (widthU.trans ww) left
      have stable (r : Reg) (h0 : SignRoute0.frame r) (h1 : SignCell0.frame r) : t.getReg r=s.getReg r :=
        (regsT r h1).trans (regsU r h0)
      have tot : SignReflect0.rowTotal t=x.t.total := by
        change pairNat (t.getReg .x29) (t.getReg .x30)=_
        rw [stable .x29 (by simp [SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame]) (by simp [SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame]),stable .x30 (by simp [SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame]) (by simp [SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame])];exact total
      have ord : SignReflect0.rawValue t≤SignReflect0.rowTotal t := by
        rw [tot];exact Nat.le_trans (Nat.le_of_eq value) (row_raw_le_total x caps spec (x.t.mass-1-m) proper left)
      have bit : (t.getReg .x18).ult (t.getReg .x15)=true := by
        rw [regsT .x18 (by simp [SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame]),halfU,stable .x15 (by simp [SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame]) (by simp [SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame])]
        exact hside
      obtain ⟨d,fin,mfin,res⟩:=SignReflect0.reflected_run t pcT bit ord
      refine ⟨10+n+5,10+c+5,_,by omega,by omega,(a.trans b).trans d,fin,?_,?_,?_⟩
      · intro addr; exact (mfin addr).trans ((memT addr).trans (memU addr))
      · intro r hr;exact (reflected_preserves t r hr.2.2).trans (stable r hr.1 hr.2.1)
      · rw [res]
        change SignReflect0.rowTotal t-SignReflect0.rawValue t=_
        simp only [readHalf,if_neg (Nat.not_le.mpr inside),if_pos mirrored]
        rw [tot]; exact congrArg (x.t.total-·) value
    · have hside : (SignRoute0.halfMass s).ult (s.getReg .x15)=false := side.trans (by simp [mirrored])
      let u:=SignRoute0.directResult.res.toState s
      obtain ⟨a,pcU,memU,regsU,halfU,widthU,indexU⟩:=SignRoute0.direct_run s pc room inrange hside nz
      have idxU : u.getReg .x20=BitVec.ofNat 64 m := by
        rw [show u.getReg .x20=_ from indexU,massIn]
      have left : m≤x.t.mass/2 := by omega
      have proper : m<x.t.mass := by omega
      have key9 : u.getReg .x9=s.getReg .x9 := regsU _ (by simp [SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame])
      have key28 : u.getReg .x28=s.getReg .x28 := regsU _ (by simp [SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame])
      obtain ⟨n,c,t,bn,bc,b,pcT,memT,regsT,value⟩:=SignCell0.run u x m (rom.mem_eq memU) pcU rid safe header cells
        (key9.trans desc) (key28.trans base) idxU (widthU.trans ww) left
      have stable (r : Reg) (h0 : SignRoute0.frame r) (h1 : SignCell0.frame r) : t.getReg r=s.getReg r :=
        (regsT r h1).trans (regsU r h0)
      have tot : SignReflect0.rowTotal t=x.t.total := by
        change pairNat (t.getReg .x29) (t.getReg .x30)=_
        rw [stable .x29 (by simp [SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame]) (by simp [SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame]),stable .x30 (by simp [SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame]) (by simp [SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame])];exact total
      have ord : SignReflect0.rawValue t≤SignReflect0.rowTotal t := by
        rw [tot];exact Nat.le_trans (Nat.le_of_eq value) (row_raw_le_total x caps spec m proper left)
      have bit : (t.getReg .x18).ult (t.getReg .x15)=false := by
        rw [regsT .x18 (by simp [SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame]),halfU,stable .x15 (by simp [SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame]) (by simp [SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame])]
        exact hside
      obtain ⟨d,fin,mfin,res⟩:=SignReflect0.direct_run t pcT bit ord
      refine ⟨9+n+1,9+c+1,_,by omega,by omega,(a.trans b).trans d,fin,?_,?_,?_⟩
      · intro addr; exact (mfin addr).trans ((memT addr).trans (memU addr))
      · intro r hr;exact (direct_preserves t r hr.2.2).trans (stable r hr.1 hr.2.1)
      · rw [res]
        change SignReflect0.rawValue t=_
        simp only [readHalf,if_neg (Nat.not_le.mpr inside),if_neg mirrored]
        exact value
  · have out : (s.getReg .x15).ult (SignRoute0.mass s)=false := range.trans (by simp [inside])
    obtain ⟨a,pcT,memT,regsT,lo,hi⟩:=SignRoute0.saturated_run s pc room out
    refine ⟨4,4,_,by decide,by decide,a,pcT,memT,fun r h=>regsT r h.1,?_⟩
    rw [lo,hi,total,readHalf,if_pos (Nat.le_of_not_gt inside)]
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignPrefix0
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignRoute1
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev mass (s : MachineState) := (extractHalfword (s.getMem (s.getReg .x9)) 2).setWidth 64
abbrev width (s : MachineState) := (extractHalfword (s.getMem (s.getReg .x9)) 3).setWidth 64
abbrev halfMass (s : MachineState) := mass s >>> 1
def frame (r : Reg) := r≠.x14 ∧ r≠.x22 ∧ r≠.x23 ∧ r≠.x24 ∧ r≠.x26 ∧ r≠.x27
private theorem unpack {a : Option (Result × List Guard)} {r : Result} {g : List Guard}
    (hr : a.map Prod.fst=some r) (hg : (a.map Prod.snd).getD []=g) : a=some (r,g) := by
  cases a with
  | none => cases hr
  | some p => obtain ⟨x,y⟩:=p; simp_all
def site : List OpLine := [(0x20d4#64,0x0044dd03#32),(0x20d8#64,0x000e8b13#32),(0x20dc#64,0x000f0c13#32),(0x20e0#64,0x0baafe63#32),(0x20e4#64,0x001d5b93#32),(0x20e8#64,0x095be463#32),(0x20ec#64,0x000a8d13#32),(0x20f0#64,0x0064dd83#32),(0x20f4#64,0x080d8663#32),(0x2170#64,0xfffac713#32),(0x2174#64,0x00ed0d33#32),(0x2178#64,0x0064dd83#32),(0x217c#64,0xf60d9ee3#32)]
theorem located : Located signImage site := by
  intro x hx; simp only [site,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1077 [0x0044dd03#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1078 [0x000e8b13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1079 [0x000f0c13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1080 [0x0baafe63#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1081 [0x001d5b93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1082 [0x095be463#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1083 [0x000a8d13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1084 [0x0064dd83#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1085 [0x080d8663#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1116 [0xfffac713#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1117 [0x00ed0d33#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1118 [0x0064dd83#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1119 [0xf60d9ee3#32] (by decide) (by decide +kernel)
def saturatedTape : List OpLine := [(0x20d4#64,0x0044dd03#32),(0x20d8#64,0x000e8b13#32),(0x20dc#64,0x000f0c13#32),(0x20e0#64,0x0baafe63#32)]
private theorem saturated_loc : Located signImage saturatedTape := fun z hz=>located z ((show saturatedTape ⊆ site by decide) hz)
shrincs_block saturatedResult := (branchRun {noAlias:=true} 8604#64 saturatedTape SymState.init).map Prod.fst
wots_guards saturatedGuard := ((branchRun {noAlias:=true} 8604#64 saturatedTape SymState.init).map Prod.snd).getD []
theorem saturated_run (s : MachineState) (p : s.pc = 8404#64)
    (room : Within (s.getReg .x9) 8) (range : (s.getReg .x21).ult (mass s)=false) :
    let t:=saturatedResult.res.toState s
    Steps signImage s 4 4 t ∧ t.pc=8604#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
    t.getReg .x22=s.getReg .x29 ∧ t.getReg .x24=s.getReg .x30 := by
  have g : GuardsHold s saturatedGuard.val := by
    intro x hx
    simp only [saturatedGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · change (if !(s.getReg .x21).ult (mass s) then 8604#64 else 8420#64) = 8604#64
      simp [range]
  have ok : saturatedResult.res.obligs s := by
    simp only [Result.obligs,saturatedResult.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact room.1 | exact room.halfAccess 4 (by decide) (by decide) | exact room.halfAccess 6 (by decide) (by decide)
  have st:=(branchRun_sound _ _ s _ _ _ _ _ saturated_loc (unpack saturatedResult saturatedGuard) ((Oblig.all_iff ..).mp ok) g).1
  change Steps signImage (SymState.init.toState s 8404#64) 4 4 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl⟩
  intro r fr; cases r <;> simp [frame] at fr <;> rfl
def directTape : List OpLine := [(0x20d4#64,0x0044dd03#32),(0x20d8#64,0x000e8b13#32),(0x20dc#64,0x000f0c13#32),(0x20e0#64,0x0baafe63#32),(0x20e4#64,0x001d5b93#32),(0x20e8#64,0x095be463#32),(0x20ec#64,0x000a8d13#32),(0x20f0#64,0x0064dd83#32),(0x20f4#64,0x080d8663#32)]
private theorem direct_loc : Located signImage directTape := fun z hz=>located z ((show directTape ⊆ site by decide) hz)
shrincs_block directResult := (branchRun {noAlias:=true} 8440#64 directTape SymState.init).map Prod.fst
wots_guards directGuard := ((branchRun {noAlias:=true} 8440#64 directTape SymState.init).map Prod.snd).getD []
theorem direct_run (s : MachineState) (p : s.pc = 8404#64)
    (room : Within (s.getReg .x9) 8) (range : (s.getReg .x21).ult (mass s)=true)
    (side : (halfMass s).ult (s.getReg .x21)=false) (nz : width s ≠ 0) :
    let t:=directResult.res.toState s
    Steps signImage s 9 9 t ∧ t.pc=8440#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
    t.getReg .x23=halfMass s ∧ t.getReg .x27=width s ∧ t.getReg .x26=s.getReg .x21 := by
  have g : GuardsHold s directGuard.val := by
    intro x hx
    simp only [directGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · change (if !(s.getReg .x21).ult (mass s) then 8604#64 else 8420#64) = 8420#64
      simp [range]
    · change (if (halfMass s).ult (s.getReg .x21) then 8560#64 else 8428#64) = 8428#64
      simp [side]
    · change (if width s == 0 then 8576#64 else 8440#64) = 8440#64
      simp [nz] <;> exact nz
  have ok : directResult.res.obligs s := by
    simp only [Result.obligs,directResult.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact room.1 | exact room.halfAccess 4 (by decide) (by decide) | exact room.halfAccess 6 (by decide) (by decide)
  have st:=(branchRun_sound _ _ s _ _ _ _ _ direct_loc (unpack directResult directGuard) ((Oblig.all_iff ..).mp ok) g).1
  change Steps signImage (SymState.init.toState s 8404#64) 9 9 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl,rfl⟩
  intro r fr; cases r <;> simp [frame] at fr <;> rfl
def mirrorTape : List OpLine := [(0x20d4#64,0x0044dd03#32),(0x20d8#64,0x000e8b13#32),(0x20dc#64,0x000f0c13#32),(0x20e0#64,0x0baafe63#32),(0x20e4#64,0x001d5b93#32),(0x20e8#64,0x095be463#32),(0x2170#64,0xfffac713#32),(0x2174#64,0x00ed0d33#32),(0x2178#64,0x0064dd83#32),(0x217c#64,0xf60d9ee3#32)]
private theorem mirror_loc : Located signImage mirrorTape := fun z hz=>located z ((show mirrorTape ⊆ site by decide) hz)
shrincs_block mirrorResult := (branchRun {noAlias:=true} 8440#64 mirrorTape SymState.init).map Prod.fst
wots_guards mirrorGuard := ((branchRun {noAlias:=true} 8440#64 mirrorTape SymState.init).map Prod.snd).getD []
theorem mirror_run (s : MachineState) (p : s.pc = 8404#64)
    (room : Within (s.getReg .x9) 8) (range : (s.getReg .x21).ult (mass s)=true)
    (side : (halfMass s).ult (s.getReg .x21)=true) (nz : width s ≠ 0) :
    let t:=mirrorResult.res.toState s
    Steps signImage s 10 10 t ∧ t.pc=8440#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
    t.getReg .x23=halfMass s ∧ t.getReg .x27=width s ∧ t.getReg .x26=mass s + (~~~s.getReg .x21) := by
  have g : GuardsHold s mirrorGuard.val := by
    intro x hx
    simp only [mirrorGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · change (if !(s.getReg .x21).ult (mass s) then 8604#64 else 8420#64) = 8420#64
      simp [range]
    · change (if (halfMass s).ult (s.getReg .x21) then 8560#64 else 8428#64) = 8560#64
      simp [side]
    · change (if width s != 0 then 8440#64 else 8576#64) = 8440#64
      simp [nz] <;> exact nz
  have ok : mirrorResult.res.obligs s := by
    simp only [Result.obligs,mirrorResult.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact room.1 | exact room.halfAccess 4 (by decide) (by decide) | exact room.halfAccess 6 (by decide) (by decide)
  have st:=(branchRun_sound _ _ s _ _ _ _ _ mirror_loc (unpack mirrorResult mirrorGuard) ((Oblig.all_iff ..).mp ok) g).1
  change Steps signImage (SymState.init.toState s 8404#64) 10 10 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl,?_⟩
  intro r fr; cases r <;> simp [frame] at fr <;> rfl
  change mass s+((s.getReg .x21) ^^^ BitVec.allOnes 64)=_
  rw [BitVec.xor_allOnes]
#print axioms mirror_run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignRoute1
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignPrefix1
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def reflectFrame (r : Reg) := r≠.x14 ∧ r≠.x5 ∧ r≠.x22 ∧ r≠.x24
def frame (r : Reg) := SignRoute1.frame r ∧ SignCell1.frame r ∧ reflectFrame r
private theorem direct_preserves (s : MachineState) (r : Reg) (hr : reflectFrame r) :
    (SignReflect1.directResult.res.toState s).getReg r=s.getReg r := by
  cases r <;> simp [reflectFrame] at hr <;> rfl
private theorem reflected_preserves (s : MachineState) (r : Reg) (hr : reflectFrame r) :
    (SignReflect1.reflectedResult.res.toState s).getReg r=s.getReg r := by
  cases r <;> simp [reflectFrame] at hr <;> rfl

/-- Execute one entire prefix-count lookup, including descriptor loads and every variable-width table read. -/
theorem run (s : MachineState) (x : Desc) (m : Nat) (caps : List Nat)
    (pc : s.pc = 8404#64) (rom : Loaded true s)
    (rid : x.id<124) (safe : SafeDesc x) (header : Header true x) (cells : Cells true x)
    (spec : x.t.Spec caps) (desc : s.getReg .x9=dataAddr true (rowAddr true x.id))
    (base : s.getReg .x28=baseFor true) (massIn : s.getReg .x21=BitVec.ofNat 64 m)
    (m_bound : m<2048) (total : pairNat (s.getReg .x29) (s.getReg .x30)=x.t.total) :
    ∃ (n c : Nat) (t : MachineState), n≤85 ∧ c≤88 ∧ Steps signImage s n c t ∧ t.pc=8604#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x22) (t.getReg .x24)=readHalf x.t.raw x.t.mass x.t.total m := by
  obtain ⟨rm,ww⟩:=rom.desc_values x rid desc header
  change SignRoute1.mass s=BitVec.ofNat 64 x.t.mass at rm
  change SignRoute1.width s=BitVec.ofNat 64 x.width at ww
  have room : Within (s.getReg .x9) 8 := desc ▸ allocated true _ 8 (row_aligned true _) (by have z:=row_inside true _ rid;omega)
  have bound:=safe.2.2.2.2.1
  have halfEq : SignRoute1.halfMass s=BitVec.ofNat 64 (x.t.mass/2) := by
    change ((_ : BitVec 64) >>> 1)=_
    rw [rm,half_word _ bound]
  have range : (s.getReg .x21).ult (SignRoute1.mass s)=decide (m<x.t.mass) := by
    change (s.getReg .x21).ult _=_
    rw [massIn,rm,word_ult_small _ _ (by omega) (by omega)]
  have side : (SignRoute1.halfMass s).ult (s.getReg .x21)=decide (x.t.mass/2<m) := by
    rw [halfEq,massIn,word_ult_small _ _ (by omega) (by omega)]
  have nz : SignRoute1.width s≠0 := by
    intro h
    have ep := congrArg BitVec.toNat (ww.symm.trans h)
    have small:=safe.2.2.2.1
    have positive:=safe.2.2.1
    change x.width%(2^64)=0 at ep;omega
  by_cases inside : m<x.t.mass
  · have inrange : (s.getReg .x21).ult (SignRoute1.mass s)=true := range.trans (by simp [inside])
    by_cases mirrored : x.t.mass/2<m
    · have hside : (SignRoute1.halfMass s).ult (s.getReg .x21)=true := side.trans (by simp [mirrored])
      let u:=SignRoute1.mirrorResult.res.toState s
      obtain ⟨a,pcU,memU,regsU,halfU,widthU,indexU⟩:=SignRoute1.mirror_run s pc room inrange hside nz
      have idxU : u.getReg .x26=BitVec.ofNat 64 (x.t.mass-1-m) := by
        rw [show u.getReg .x26=_ from indexU,rm,massIn,mirrored_word _ _ bound inside]
      have left : (x.t.mass-1-m)≤x.t.mass/2 := by omega
      have proper : (x.t.mass-1-m)<x.t.mass := by omega
      have key9 : u.getReg .x9=s.getReg .x9 := regsU _ (by simp [SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])
      have key28 : u.getReg .x28=s.getReg .x28 := regsU _ (by simp [SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])
      obtain ⟨n,c,t,bn,bc,b,pcT,memT,regsT,value⟩:=SignCell1.run u x (x.t.mass-1-m) (rom.mem_eq memU) pcU rid safe header cells
        (key9.trans desc) (key28.trans base) idxU (widthU.trans ww) left
      have stable (r : Reg) (h0 : SignRoute1.frame r) (h1 : SignCell1.frame r) : t.getReg r=s.getReg r :=
        (regsT r h1).trans (regsU r h0)
      have tot : SignReflect1.rowTotal t=x.t.total := by
        change pairNat (t.getReg .x29) (t.getReg .x30)=_
        rw [stable .x29 (by simp [SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]) (by simp [SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]),stable .x30 (by simp [SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]) (by simp [SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])];exact total
      have ord : SignReflect1.rawValue t≤SignReflect1.rowTotal t := by
        rw [tot];exact Nat.le_trans (Nat.le_of_eq value) (row_raw_le_total x caps spec (x.t.mass-1-m) proper left)
      have bit : (t.getReg .x23).ult (t.getReg .x21)=true := by
        rw [regsT .x23 (by simp [SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]),halfU,stable .x21 (by simp [SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]) (by simp [SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])]
        exact hside
      obtain ⟨d,fin,mfin,res⟩:=SignReflect1.reflected_run t pcT bit ord
      refine ⟨10+n+5,10+c+5,_,by omega,by omega,(a.trans b).trans d,fin,?_,?_,?_⟩
      · intro addr; exact (mfin addr).trans ((memT addr).trans (memU addr))
      · intro r hr;exact (reflected_preserves t r hr.2.2).trans (stable r hr.1 hr.2.1)
      · rw [res]
        change SignReflect1.rowTotal t-SignReflect1.rawValue t=_
        simp only [readHalf,if_neg (Nat.not_le.mpr inside),if_pos mirrored]
        rw [tot]; exact congrArg (x.t.total-·) value
    · have hside : (SignRoute1.halfMass s).ult (s.getReg .x21)=false := side.trans (by simp [mirrored])
      let u:=SignRoute1.directResult.res.toState s
      obtain ⟨a,pcU,memU,regsU,halfU,widthU,indexU⟩:=SignRoute1.direct_run s pc room inrange hside nz
      have idxU : u.getReg .x26=BitVec.ofNat 64 m := by
        rw [show u.getReg .x26=_ from indexU,massIn]
      have left : m≤x.t.mass/2 := by omega
      have proper : m<x.t.mass := by omega
      have key9 : u.getReg .x9=s.getReg .x9 := regsU _ (by simp [SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])
      have key28 : u.getReg .x28=s.getReg .x28 := regsU _ (by simp [SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])
      obtain ⟨n,c,t,bn,bc,b,pcT,memT,regsT,value⟩:=SignCell1.run u x m (rom.mem_eq memU) pcU rid safe header cells
        (key9.trans desc) (key28.trans base) idxU (widthU.trans ww) left
      have stable (r : Reg) (h0 : SignRoute1.frame r) (h1 : SignCell1.frame r) : t.getReg r=s.getReg r :=
        (regsT r h1).trans (regsU r h0)
      have tot : SignReflect1.rowTotal t=x.t.total := by
        change pairNat (t.getReg .x29) (t.getReg .x30)=_
        rw [stable .x29 (by simp [SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]) (by simp [SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]),stable .x30 (by simp [SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]) (by simp [SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])];exact total
      have ord : SignReflect1.rawValue t≤SignReflect1.rowTotal t := by
        rw [tot];exact Nat.le_trans (Nat.le_of_eq value) (row_raw_le_total x caps spec m proper left)
      have bit : (t.getReg .x23).ult (t.getReg .x21)=false := by
        rw [regsT .x23 (by simp [SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]),halfU,stable .x21 (by simp [SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]) (by simp [SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])]
        exact hside
      obtain ⟨d,fin,mfin,res⟩:=SignReflect1.direct_run t pcT bit ord
      refine ⟨9+n+1,9+c+1,_,by omega,by omega,(a.trans b).trans d,fin,?_,?_,?_⟩
      · intro addr; exact (mfin addr).trans ((memT addr).trans (memU addr))
      · intro r hr;exact (direct_preserves t r hr.2.2).trans (stable r hr.1 hr.2.1)
      · rw [res]
        change SignReflect1.rawValue t=_
        simp only [readHalf,if_neg (Nat.not_le.mpr inside),if_neg mirrored]
        exact value
  · have out : (s.getReg .x21).ult (SignRoute1.mass s)=false := range.trans (by simp [inside])
    obtain ⟨a,pcT,memT,regsT,lo,hi⟩:=SignRoute1.saturated_run s pc room out
    refine ⟨4,4,_,by decide,by decide,a,pcT,memT,fun r h=>regsT r h.1,?_⟩
    rw [lo,hi,total,readHalf,if_pos (Nat.le_of_not_gt inside)]
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignPrefix1
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignRoute2
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev mass (s : MachineState) := (extractHalfword (s.getMem (s.getReg .x9)) 2).setWidth 64
abbrev width (s : MachineState) := (extractHalfword (s.getMem (s.getReg .x9)) 3).setWidth 64
abbrev halfMass (s : MachineState) := mass s >>> 1
def frame (r : Reg) := r≠.x14 ∧ r≠.x18 ∧ r≠.x21 ∧ r≠.x22
private theorem unpack {a : Option (Result × List Guard)} {r : Result} {g : List Guard}
    (hr : a.map Prod.fst=some r) (hg : (a.map Prod.snd).getD []=g) : a=some (r,g) := by
  cases a with
  | none => cases hr
  | some p => obtain ⟨x,y⟩:=p; simp_all
def site : List OpLine := [(0x2074#64,0x0044da83#32),(0x2078#64,0xeb57fce3#32),(0x207c#64,0x001ad913#32),(0x2080#64,0x18f96a63#32),(0x2084#64,0x00078a93#32),(0x2088#64,0x0064db03#32),(0x208c#64,0x180b0c63#32),(0x2214#64,0xfff7c713#32),(0x2218#64,0x00ea8ab3#32),(0x221c#64,0x0064db03#32),(0x2220#64,0xe60b18e3#32)]
theorem located : Located signImage site := by
  intro x hx; simp only [site,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1053 [0x0044da83#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1054 [0xeb57fce3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1055 [0x001ad913#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1056 [0x18f96a63#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1057 [0x00078a93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1058 [0x0064db03#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1059 [0x180b0c63#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1157 [0xfff7c713#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1158 [0x00ea8ab3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1159 [0x0064db03#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1160 [0xe60b18e3#32] (by decide) (by decide +kernel)
def saturatedTape : List OpLine := [(0x2074#64,0x0044da83#32),(0x2078#64,0xeb57fce3#32)]
private theorem saturated_loc : Located signImage saturatedTape := fun z hz=>located z ((show saturatedTape ⊆ site by decide) hz)
shrincs_block saturatedResult := (branchRun {noAlias:=true} 7984#64 saturatedTape SymState.init).map Prod.fst
wots_guards saturatedGuard := ((branchRun {noAlias:=true} 7984#64 saturatedTape SymState.init).map Prod.snd).getD []
theorem saturated_run (s : MachineState) (p : s.pc = 8308#64)
    (room : Within (s.getReg .x9) 8) (range : (s.getReg .x15).ult (mass s)=false) :
    let t:=saturatedResult.res.toState s
    Steps signImage s 2 2 t ∧ t.pc=7984#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
    t.getReg .x29=s.getReg .x29 ∧ t.getReg .x30=s.getReg .x30 := by
  have g : GuardsHold s saturatedGuard.val := by
    intro x hx
    simp only [saturatedGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · change (if !(s.getReg .x15).ult (mass s) then 7984#64 else 8316#64) = 7984#64
      simp [range]
  have ok : saturatedResult.res.obligs s := by
    simp only [Result.obligs,saturatedResult.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact room.1 | exact room.halfAccess 4 (by decide) (by decide) | exact room.halfAccess 6 (by decide) (by decide)
  have st:=(branchRun_sound _ _ s _ _ _ _ _ saturated_loc (unpack saturatedResult saturatedGuard) ((Oblig.all_iff ..).mp ok) g).1
  change Steps signImage (SymState.init.toState s 8308#64) 2 2 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl⟩
  intro r fr; cases r <;> simp [frame] at fr <;> rfl
def directTape : List OpLine := [(0x2074#64,0x0044da83#32),(0x2078#64,0xeb57fce3#32),(0x207c#64,0x001ad913#32),(0x2080#64,0x18f96a63#32),(0x2084#64,0x00078a93#32),(0x2088#64,0x0064db03#32),(0x208c#64,0x180b0c63#32)]
private theorem direct_loc : Located signImage directTape := fun z hz=>located z ((show directTape ⊆ site by decide) hz)
shrincs_block directResult := (branchRun {noAlias:=true} 8336#64 directTape SymState.init).map Prod.fst
wots_guards directGuard := ((branchRun {noAlias:=true} 8336#64 directTape SymState.init).map Prod.snd).getD []
theorem direct_run (s : MachineState) (p : s.pc = 8308#64)
    (room : Within (s.getReg .x9) 8) (range : (s.getReg .x15).ult (mass s)=true)
    (side : (halfMass s).ult (s.getReg .x15)=false) (nz : width s ≠ 0) :
    let t:=directResult.res.toState s
    Steps signImage s 7 7 t ∧ t.pc=8336#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
    t.getReg .x18=halfMass s ∧ t.getReg .x22=width s ∧ t.getReg .x21=s.getReg .x15 := by
  have g : GuardsHold s directGuard.val := by
    intro x hx
    simp only [directGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · change (if !(s.getReg .x15).ult (mass s) then 7984#64 else 8316#64) = 8316#64
      simp [range]
    · change (if (halfMass s).ult (s.getReg .x15) then 8724#64 else 8324#64) = 8324#64
      simp [side]
    · change (if width s == 0 then 8740#64 else 8336#64) = 8336#64
      simp [nz] <;> exact nz
  have ok : directResult.res.obligs s := by
    simp only [Result.obligs,directResult.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact room.1 | exact room.halfAccess 4 (by decide) (by decide) | exact room.halfAccess 6 (by decide) (by decide)
  have st:=(branchRun_sound _ _ s _ _ _ _ _ direct_loc (unpack directResult directGuard) ((Oblig.all_iff ..).mp ok) g).1
  change Steps signImage (SymState.init.toState s 8308#64) 7 7 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl,rfl⟩
  intro r fr; cases r <;> simp [frame] at fr <;> rfl
def mirrorTape : List OpLine := [(0x2074#64,0x0044da83#32),(0x2078#64,0xeb57fce3#32),(0x207c#64,0x001ad913#32),(0x2080#64,0x18f96a63#32),(0x2214#64,0xfff7c713#32),(0x2218#64,0x00ea8ab3#32),(0x221c#64,0x0064db03#32),(0x2220#64,0xe60b18e3#32)]
private theorem mirror_loc : Located signImage mirrorTape := fun z hz=>located z ((show mirrorTape ⊆ site by decide) hz)
shrincs_block mirrorResult := (branchRun {noAlias:=true} 8336#64 mirrorTape SymState.init).map Prod.fst
wots_guards mirrorGuard := ((branchRun {noAlias:=true} 8336#64 mirrorTape SymState.init).map Prod.snd).getD []
theorem mirror_run (s : MachineState) (p : s.pc = 8308#64)
    (room : Within (s.getReg .x9) 8) (range : (s.getReg .x15).ult (mass s)=true)
    (side : (halfMass s).ult (s.getReg .x15)=true) (nz : width s ≠ 0) :
    let t:=mirrorResult.res.toState s
    Steps signImage s 8 8 t ∧ t.pc=8336#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
    t.getReg .x18=halfMass s ∧ t.getReg .x22=width s ∧ t.getReg .x21=mass s + (~~~s.getReg .x15) := by
  have g : GuardsHold s mirrorGuard.val := by
    intro x hx
    simp only [mirrorGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · change (if !(s.getReg .x15).ult (mass s) then 7984#64 else 8316#64) = 8316#64
      simp [range]
    · change (if (halfMass s).ult (s.getReg .x15) then 8724#64 else 8324#64) = 8724#64
      simp [side]
    · change (if width s != 0 then 8336#64 else 8740#64) = 8336#64
      simp [nz] <;> exact nz
  have ok : mirrorResult.res.obligs s := by
    simp only [Result.obligs,mirrorResult.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact room.1 | exact room.halfAccess 4 (by decide) (by decide) | exact room.halfAccess 6 (by decide) (by decide)
  have st:=(branchRun_sound _ _ s _ _ _ _ _ mirror_loc (unpack mirrorResult mirrorGuard) ((Oblig.all_iff ..).mp ok) g).1
  change Steps signImage (SymState.init.toState s 8308#64) 8 8 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl,?_⟩
  intro r fr; cases r <;> simp [frame] at fr <;> rfl
  change mass s+((s.getReg .x15) ^^^ BitVec.allOnes 64)=_
  rw [BitVec.xor_allOnes]
#print axioms mirror_run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignRoute2
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignPrefix2
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def reflectFrame (r : Reg) := r≠.x14 ∧ r≠.x17 ∧ r≠.x9 ∧ r≠.x19 ∧ r≠.x29 ∧ r≠.x30
def frame (r : Reg) := SignRoute2.frame r ∧ SignCell2.frame r ∧ reflectFrame r
private theorem direct_preserves (s : MachineState) (r : Reg) (hr : reflectFrame r) :
    (SignReflect2.directResult.res.toState s).getReg r=s.getReg r := by
  cases r <;> simp [reflectFrame] at hr <;> rfl
private theorem reflected_preserves (s : MachineState) (r : Reg) (hr : reflectFrame r) :
    (SignReflect2.reflectedResult.res.toState s).getReg r=s.getReg r := by
  cases r <;> simp [reflectFrame] at hr <;> rfl

/-- Execute one entire prefix-count lookup, including descriptor loads and every variable-width table read. -/
theorem run (s : MachineState) (x : Desc) (m : Nat) (caps : List Nat)
    (pc : s.pc = 8308#64) (rom : Loaded true s)
    (rid : x.id<124) (safe : SafeDesc x) (header : Header true x) (cells : Cells true x)
    (spec : x.t.Spec caps) (desc : s.getReg .x9=dataAddr true (rowAddr true x.id))
    (base : s.getReg .x28=baseFor true) (massIn : s.getReg .x15=BitVec.ofNat 64 m)
    (m_bound : m<2048) (total : pairNat (s.getReg .x29) (s.getReg .x30)=x.t.total) :
    ∃ (n c : Nat) (t : MachineState), n≤85 ∧ c≤88 ∧ Steps signImage s n c t ∧ t.pc=7984#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x29) (t.getReg .x30)=readHalf x.t.raw x.t.mass x.t.total m := by
  obtain ⟨rm,ww⟩:=rom.desc_values x rid desc header
  change SignRoute2.mass s=BitVec.ofNat 64 x.t.mass at rm
  change SignRoute2.width s=BitVec.ofNat 64 x.width at ww
  have room : Within (s.getReg .x9) 8 := desc ▸ allocated true _ 8 (row_aligned true _) (by have z:=row_inside true _ rid;omega)
  have bound:=safe.2.2.2.2.1
  have halfEq : SignRoute2.halfMass s=BitVec.ofNat 64 (x.t.mass/2) := by
    change ((_ : BitVec 64) >>> 1)=_
    rw [rm,half_word _ bound]
  have range : (s.getReg .x15).ult (SignRoute2.mass s)=decide (m<x.t.mass) := by
    change (s.getReg .x15).ult _=_
    rw [massIn,rm,word_ult_small _ _ (by omega) (by omega)]
  have side : (SignRoute2.halfMass s).ult (s.getReg .x15)=decide (x.t.mass/2<m) := by
    rw [halfEq,massIn,word_ult_small _ _ (by omega) (by omega)]
  have nz : SignRoute2.width s≠0 := by
    intro h
    have ep := congrArg BitVec.toNat (ww.symm.trans h)
    have small:=safe.2.2.2.1
    have positive:=safe.2.2.1
    change x.width%(2^64)=0 at ep;omega
  by_cases inside : m<x.t.mass
  · have inrange : (s.getReg .x15).ult (SignRoute2.mass s)=true := range.trans (by simp [inside])
    by_cases mirrored : x.t.mass/2<m
    · have hside : (SignRoute2.halfMass s).ult (s.getReg .x15)=true := side.trans (by simp [mirrored])
      let u:=SignRoute2.mirrorResult.res.toState s
      obtain ⟨a,pcU,memU,regsU,halfU,widthU,indexU⟩:=SignRoute2.mirror_run s pc room inrange hside nz
      have idxU : u.getReg .x21=BitVec.ofNat 64 (x.t.mass-1-m) := by
        rw [show u.getReg .x21=_ from indexU,rm,massIn,mirrored_word _ _ bound inside]
      have left : (x.t.mass-1-m)≤x.t.mass/2 := by omega
      have proper : (x.t.mass-1-m)<x.t.mass := by omega
      have key9 : u.getReg .x9=s.getReg .x9 := regsU _ (by simp [SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])
      have key28 : u.getReg .x28=s.getReg .x28 := regsU _ (by simp [SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])
      obtain ⟨n,c,t,bn,bc,b,pcT,memT,regsT,value⟩:=SignCell2.run u x (x.t.mass-1-m) (rom.mem_eq memU) pcU rid safe header cells
        (key9.trans desc) (key28.trans base) idxU (widthU.trans ww) left
      have stable (r : Reg) (h0 : SignRoute2.frame r) (h1 : SignCell2.frame r) : t.getReg r=s.getReg r :=
        (regsT r h1).trans (regsU r h0)
      have tot : SignReflect2.rowTotal t=x.t.total := by
        change pairNat (t.getReg .x29) (t.getReg .x30)=_
        rw [stable .x29 (by simp [SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]) (by simp [SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]),stable .x30 (by simp [SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]) (by simp [SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])];exact total
      have ord : SignReflect2.rawValue t≤SignReflect2.rowTotal t := by
        rw [tot];exact Nat.le_trans (Nat.le_of_eq value) (row_raw_le_total x caps spec (x.t.mass-1-m) proper left)
      have bit : (t.getReg .x18).ult (t.getReg .x15)=true := by
        rw [regsT .x18 (by simp [SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]),halfU,stable .x15 (by simp [SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]) (by simp [SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])]
        exact hside
      obtain ⟨d,fin,mfin,res⟩:=SignReflect2.reflected_run t pcT bit ord
      refine ⟨8+n+8,8+c+8,_,by omega,by omega,(a.trans b).trans d,fin,?_,?_,?_⟩
      · intro addr; exact (mfin addr).trans ((memT addr).trans (memU addr))
      · intro r hr;exact (reflected_preserves t r hr.2.2).trans (stable r hr.1 hr.2.1)
      · rw [res]
        change SignReflect2.rowTotal t-SignReflect2.rawValue t=_
        simp only [readHalf,if_neg (Nat.not_le.mpr inside),if_pos mirrored]
        rw [tot]; exact congrArg (x.t.total-·) value
    · have hside : (SignRoute2.halfMass s).ult (s.getReg .x15)=false := side.trans (by simp [mirrored])
      let u:=SignRoute2.directResult.res.toState s
      obtain ⟨a,pcU,memU,regsU,halfU,widthU,indexU⟩:=SignRoute2.direct_run s pc room inrange hside nz
      have idxU : u.getReg .x21=BitVec.ofNat 64 m := by
        rw [show u.getReg .x21=_ from indexU,massIn]
      have left : m≤x.t.mass/2 := by omega
      have proper : m<x.t.mass := by omega
      have key9 : u.getReg .x9=s.getReg .x9 := regsU _ (by simp [SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])
      have key28 : u.getReg .x28=s.getReg .x28 := regsU _ (by simp [SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])
      obtain ⟨n,c,t,bn,bc,b,pcT,memT,regsT,value⟩:=SignCell2.run u x m (rom.mem_eq memU) pcU rid safe header cells
        (key9.trans desc) (key28.trans base) idxU (widthU.trans ww) left
      have stable (r : Reg) (h0 : SignRoute2.frame r) (h1 : SignCell2.frame r) : t.getReg r=s.getReg r :=
        (regsT r h1).trans (regsU r h0)
      have tot : SignReflect2.rowTotal t=x.t.total := by
        change pairNat (t.getReg .x29) (t.getReg .x30)=_
        rw [stable .x29 (by simp [SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]) (by simp [SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]),stable .x30 (by simp [SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]) (by simp [SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])];exact total
      have ord : SignReflect2.rawValue t≤SignReflect2.rowTotal t := by
        rw [tot];exact Nat.le_trans (Nat.le_of_eq value) (row_raw_le_total x caps spec m proper left)
      have bit : (t.getReg .x18).ult (t.getReg .x15)=false := by
        rw [regsT .x18 (by simp [SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]),halfU,stable .x15 (by simp [SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]) (by simp [SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])]
        exact hside
      obtain ⟨d,fin,mfin,res⟩:=SignReflect2.direct_run t pcT bit ord
      refine ⟨7+n+4,7+c+4,_,by omega,by omega,(a.trans b).trans d,fin,?_,?_,?_⟩
      · intro addr; exact (mfin addr).trans ((memT addr).trans (memU addr))
      · intro r hr;exact (direct_preserves t r hr.2.2).trans (stable r hr.1 hr.2.1)
      · rw [res]
        change SignReflect2.rawValue t=_
        simp only [readHalf,if_neg (Nat.not_le.mpr inside),if_neg mirrored]
        exact value
  · have out : (s.getReg .x15).ult (SignRoute2.mass s)=false := range.trans (by simp [inside])
    obtain ⟨a,pcT,memT,regsT,lo,hi⟩:=SignRoute2.saturated_run s pc room out
    refine ⟨2,2,_,by decide,by decide,a,pcT,memT,fun r h=>regsT r h.1,?_⟩
    rw [lo,hi,total,readHalf,if_pos (Nat.le_of_not_gt inside)]
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignPrefix2
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignSave
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def code : List (BitVec 32) := [0xf8010113#32,0x06113c23#32,0x06813823#32,0x06913423#32,0x07213023#32,0x05313c23#32,0x05413823#32,0x05513423#32,0x05613023#32,0x03713c23#32,0x03813823#32,0x03913423#32,0x03a13023#32,0x01b13c23#32,0x00d13823#32]
theorem located : CodeAt signImage 7764#64 code := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 917 code (by decide) (by decide +kernel)
shrincs_block save := symRun {noAlias:=true} code 7764#64 16
private theorem addr0 (s : MachineState) (sp : Word) (old : s.getReg .x2=sp+128) :
    s.getReg .x2+18446744073709551488#64=byteAt sp 0 := by rw [old,BitVec.add_assoc];rfl
private theorem addr16 (s : MachineState) (sp : Word) (old : s.getReg .x2=sp+128) :
    s.getReg .x2+18446744073709551504#64=byteAt sp 16 := by rw [old,BitVec.add_assoc];rfl
private theorem addr24 (s : MachineState) (sp : Word) (old : s.getReg .x2=sp+128) :
    s.getReg .x2+18446744073709551512#64=byteAt sp 24 := by rw [old,BitVec.add_assoc];rfl
private theorem addr32 (s : MachineState) (sp : Word) (old : s.getReg .x2=sp+128) :
    s.getReg .x2+18446744073709551520#64=byteAt sp 32 := by rw [old,BitVec.add_assoc];rfl
private theorem addr40 (s : MachineState) (sp : Word) (old : s.getReg .x2=sp+128) :
    s.getReg .x2+18446744073709551528#64=byteAt sp 40 := by rw [old,BitVec.add_assoc];rfl
private theorem addr48 (s : MachineState) (sp : Word) (old : s.getReg .x2=sp+128) :
    s.getReg .x2+18446744073709551536#64=byteAt sp 48 := by rw [old,BitVec.add_assoc];rfl
private theorem addr56 (s : MachineState) (sp : Word) (old : s.getReg .x2=sp+128) :
    s.getReg .x2+18446744073709551544#64=byteAt sp 56 := by rw [old,BitVec.add_assoc];rfl
private theorem addr64 (s : MachineState) (sp : Word) (old : s.getReg .x2=sp+128) :
    s.getReg .x2+18446744073709551552#64=byteAt sp 64 := by rw [old,BitVec.add_assoc];rfl
private theorem addr72 (s : MachineState) (sp : Word) (old : s.getReg .x2=sp+128) :
    s.getReg .x2+18446744073709551560#64=byteAt sp 72 := by rw [old,BitVec.add_assoc];rfl
private theorem addr80 (s : MachineState) (sp : Word) (old : s.getReg .x2=sp+128) :
    s.getReg .x2+18446744073709551568#64=byteAt sp 80 := by rw [old,BitVec.add_assoc];rfl
private theorem addr88 (s : MachineState) (sp : Word) (old : s.getReg .x2=sp+128) :
    s.getReg .x2+18446744073709551576#64=byteAt sp 88 := by rw [old,BitVec.add_assoc];rfl
private theorem addr96 (s : MachineState) (sp : Word) (old : s.getReg .x2=sp+128) :
    s.getReg .x2+18446744073709551584#64=byteAt sp 96 := by rw [old,BitVec.add_assoc];rfl
private theorem addr104 (s : MachineState) (sp : Word) (old : s.getReg .x2=sp+128) :
    s.getReg .x2+18446744073709551592#64=byteAt sp 104 := by rw [old,BitVec.add_assoc];rfl
private theorem addr112 (s : MachineState) (sp : Word) (old : s.getReg .x2=sp+128) :
    s.getReg .x2+18446744073709551600#64=byteAt sp 112 := by rw [old,BitVec.add_assoc];rfl
private theorem addr120 (s : MachineState) (sp : Word) (old : s.getReg .x2=sp+128) :
    s.getReg .x2+18446744073709551608#64=byteAt sp 120 := by rw [old,BitVec.add_assoc];rfl
def memory (s : MachineState) (sp a : Word) : Word :=
  if a=byteAt sp 16 then s.getReg .x13 else
  if a=byteAt sp 24 then s.getReg .x27 else
  if a=byteAt sp 32 then s.getReg .x26 else
  if a=byteAt sp 40 then s.getReg .x25 else
  if a=byteAt sp 48 then s.getReg .x24 else
  if a=byteAt sp 56 then s.getReg .x23 else
  if a=byteAt sp 64 then s.getReg .x22 else
  if a=byteAt sp 72 then s.getReg .x21 else
  if a=byteAt sp 80 then s.getReg .x20 else
  if a=byteAt sp 88 then s.getReg .x19 else
  if a=byteAt sp 96 then s.getReg .x18 else
  if a=byteAt sp 104 then s.getReg .x9 else
  if a=byteAt sp 112 then s.getReg .x8 else
  if a=byteAt sp 120 then s.getReg .x1 else
  s.getMem a

private theorem slot_eq (sp : Word) (a b : Nat) (ha : a<128) (hb : b<128) :
    byteAt sp a=byteAt sp b ↔ a=b := by
  constructor
  · intro eq
    have q:=congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at q
    have hs:=sp.isLt;omega
  · intro eq;rw [eq]

theorem stored (s : MachineState) (sp : Word) (old : s.getReg .x2=sp+128) (a : Word) :
    (save.res.toState s).getMem a=memory s sp a := by
  change memEval s save.res.st.mem a=_
  simp only [save.res,memEval,Addr.eval,E.eval,addr16 s sp old,addr24 s sp old,addr32 s sp old,addr40 s sp old,addr48 s sp old,addr56 s sp old,addr64 s sp old,addr72 s sp old,addr80 s sp old,addr88 s sp old,addr96 s sp old,addr104 s sp old,addr112 s sp old,addr120 s sp old,memory]
theorem run (s : MachineState) (sp buf : Word) (len : Nat) (p : s.pc = 7764#64)
    (stk : s.getReg .x2=sp+128) (base : OutputBuffer true sp buf len) :
    let t:=save.res.toState s
    Steps signImage s 15 15 t ∧ t.pc=7824#64 ∧ t.getReg .x2=sp ∧ (∀ r,r≠.x2→t.getReg r=s.getReg r) ∧
       Saved s t sp ∧ t.getMem (sp+16)=s.getReg .x13 ∧
       ∀ a, (∀ k,k<128→k%8=0→a≠byteAt sp k)→t.getMem a=s.getMem a := by
  have ok : save.res.obligs s := by
    simp only [Result.obligs,save.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr16 s sp stk,addr24 s sp stk,addr32 s sp stk,addr40 s sp stk,addr48 s sp stk,addr56 s sp stk,addr64 s sp stk,addr72 s sp stk,addr80 s sp stk,addr88 s sp stk,addr96 s sp stk,addr104 s sp stk,addr112 s sp stk,addr120 s sp stk]
    exact ⟨(base.stack_at 16 (by decide) (by decide)).1, (base.stack_at 24 (by decide) (by decide)).1, (base.stack_at 32 (by decide) (by decide)).1, (base.stack_at 40 (by decide) (by decide)).1, (base.stack_at 48 (by decide) (by decide)).1, (base.stack_at 56 (by decide) (by decide)).1, (base.stack_at 64 (by decide) (by decide)).1, (base.stack_at 72 (by decide) (by decide)).1, (base.stack_at 80 (by decide) (by decide)).1, (base.stack_at 88 (by decide) (by decide)).1, (base.stack_at 96 (by decide) (by decide)).1, (base.stack_at 104 (by decide) (by decide)).1, (base.stack_at 112 (by decide) (by decide)).1, (base.stack_at 120 (by decide) (by decide)).1⟩
  have a:=symRun_sound save located s p ok
  have sp0:=addr0 s sp stk
  have slot (i : Nat) (k : Nat) (hi : i<128) (hk : k<128) : (byteAt sp i=byteAt sp k) ↔ i=k := slot_eq _ _ _ hi hk
  refine ⟨a,rfl,?_,?_,?_,?_,?_⟩
  · exact sp0.trans (BitVec.add_zero _)
  · intro r hr;cases r <;> first | contradiction | rfl
  · intro i
    fin_cases i
    · change (save.res.toState s).getMem (byteAt sp 120)=s.getReg .x1;rw [stored s sp stk];simp only [memory,slot 120 16 (by decide) (by decide),slot 120 24 (by decide) (by decide),slot 120 32 (by decide) (by decide),slot 120 40 (by decide) (by decide),slot 120 48 (by decide) (by decide),slot 120 56 (by decide) (by decide),slot 120 64 (by decide) (by decide),slot 120 72 (by decide) (by decide),slot 120 80 (by decide) (by decide),slot 120 88 (by decide) (by decide),slot 120 96 (by decide) (by decide),slot 120 104 (by decide) (by decide),slot 120 112 (by decide) (by decide),slot 120 120 (by decide) (by decide)];first | rfl | norm_num
    · change (save.res.toState s).getMem (byteAt sp 112)=s.getReg .x8;rw [stored s sp stk];simp only [memory,slot 112 16 (by decide) (by decide),slot 112 24 (by decide) (by decide),slot 112 32 (by decide) (by decide),slot 112 40 (by decide) (by decide),slot 112 48 (by decide) (by decide),slot 112 56 (by decide) (by decide),slot 112 64 (by decide) (by decide),slot 112 72 (by decide) (by decide),slot 112 80 (by decide) (by decide),slot 112 88 (by decide) (by decide),slot 112 96 (by decide) (by decide),slot 112 104 (by decide) (by decide),slot 112 112 (by decide) (by decide)];first | rfl | norm_num
    · change (save.res.toState s).getMem (byteAt sp 104)=s.getReg .x9;rw [stored s sp stk];simp only [memory,slot 104 16 (by decide) (by decide),slot 104 24 (by decide) (by decide),slot 104 32 (by decide) (by decide),slot 104 40 (by decide) (by decide),slot 104 48 (by decide) (by decide),slot 104 56 (by decide) (by decide),slot 104 64 (by decide) (by decide),slot 104 72 (by decide) (by decide),slot 104 80 (by decide) (by decide),slot 104 88 (by decide) (by decide),slot 104 96 (by decide) (by decide),slot 104 104 (by decide) (by decide)];first | rfl | norm_num
    · change (save.res.toState s).getMem (byteAt sp 96)=s.getReg .x18;rw [stored s sp stk];simp only [memory,slot 96 16 (by decide) (by decide),slot 96 24 (by decide) (by decide),slot 96 32 (by decide) (by decide),slot 96 40 (by decide) (by decide),slot 96 48 (by decide) (by decide),slot 96 56 (by decide) (by decide),slot 96 64 (by decide) (by decide),slot 96 72 (by decide) (by decide),slot 96 80 (by decide) (by decide),slot 96 88 (by decide) (by decide),slot 96 96 (by decide) (by decide)];first | rfl | norm_num
    · change (save.res.toState s).getMem (byteAt sp 88)=s.getReg .x19;rw [stored s sp stk];simp only [memory,slot 88 16 (by decide) (by decide),slot 88 24 (by decide) (by decide),slot 88 32 (by decide) (by decide),slot 88 40 (by decide) (by decide),slot 88 48 (by decide) (by decide),slot 88 56 (by decide) (by decide),slot 88 64 (by decide) (by decide),slot 88 72 (by decide) (by decide),slot 88 80 (by decide) (by decide),slot 88 88 (by decide) (by decide)];first | rfl | norm_num
    · change (save.res.toState s).getMem (byteAt sp 80)=s.getReg .x20;rw [stored s sp stk];simp only [memory,slot 80 16 (by decide) (by decide),slot 80 24 (by decide) (by decide),slot 80 32 (by decide) (by decide),slot 80 40 (by decide) (by decide),slot 80 48 (by decide) (by decide),slot 80 56 (by decide) (by decide),slot 80 64 (by decide) (by decide),slot 80 72 (by decide) (by decide),slot 80 80 (by decide) (by decide)];first | rfl | norm_num
    · change (save.res.toState s).getMem (byteAt sp 72)=s.getReg .x21;rw [stored s sp stk];simp only [memory,slot 72 16 (by decide) (by decide),slot 72 24 (by decide) (by decide),slot 72 32 (by decide) (by decide),slot 72 40 (by decide) (by decide),slot 72 48 (by decide) (by decide),slot 72 56 (by decide) (by decide),slot 72 64 (by decide) (by decide),slot 72 72 (by decide) (by decide)];first | rfl | norm_num
    · change (save.res.toState s).getMem (byteAt sp 64)=s.getReg .x22;rw [stored s sp stk];simp only [memory,slot 64 16 (by decide) (by decide),slot 64 24 (by decide) (by decide),slot 64 32 (by decide) (by decide),slot 64 40 (by decide) (by decide),slot 64 48 (by decide) (by decide),slot 64 56 (by decide) (by decide),slot 64 64 (by decide) (by decide)];first | rfl | norm_num
    · change (save.res.toState s).getMem (byteAt sp 56)=s.getReg .x23;rw [stored s sp stk];simp only [memory,slot 56 16 (by decide) (by decide),slot 56 24 (by decide) (by decide),slot 56 32 (by decide) (by decide),slot 56 40 (by decide) (by decide),slot 56 48 (by decide) (by decide),slot 56 56 (by decide) (by decide)];first | rfl | norm_num
    · change (save.res.toState s).getMem (byteAt sp 48)=s.getReg .x24;rw [stored s sp stk];simp only [memory,slot 48 16 (by decide) (by decide),slot 48 24 (by decide) (by decide),slot 48 32 (by decide) (by decide),slot 48 40 (by decide) (by decide),slot 48 48 (by decide) (by decide)];first | rfl | norm_num
    · change (save.res.toState s).getMem (byteAt sp 40)=s.getReg .x25;rw [stored s sp stk];simp only [memory,slot 40 16 (by decide) (by decide),slot 40 24 (by decide) (by decide),slot 40 32 (by decide) (by decide),slot 40 40 (by decide) (by decide)];first | rfl | norm_num
    · change (save.res.toState s).getMem (byteAt sp 32)=s.getReg .x26;rw [stored s sp stk];simp only [memory,slot 32 16 (by decide) (by decide),slot 32 24 (by decide) (by decide),slot 32 32 (by decide) (by decide)];first | rfl | norm_num
    · change (save.res.toState s).getMem (byteAt sp 24)=s.getReg .x27;rw [stored s sp stk];simp only [memory,slot 24 16 (by decide) (by decide),slot 24 24 (by decide) (by decide)];first | rfl | norm_num
  · change (save.res.toState s).getMem (byteAt sp 16)=_;rw [stored s sp stk];simp [memory]
  · intro k ne;rw [stored s sp stk];simp only [memory,if_neg (ne 16 (by decide) (by decide)),if_neg (ne 24 (by decide) (by decide)),if_neg (ne 32 (by decide) (by decide)),if_neg (ne 40 (by decide) (by decide)),if_neg (ne 48 (by decide) (by decide)),if_neg (ne 56 (by decide) (by decide)),if_neg (ne 64 (by decide) (by decide)),if_neg (ne 72 (by decide) (by decide)),if_neg (ne 80 (by decide) (by decide)),if_neg (ne 88 (by decide) (by decide)),if_neg (ne 96 (by decide) (by decide)),if_neg (ne 104 (by decide) (by decide)),if_neg (ne 112 (by decide) (by decide)),if_neg (ne 120 (by decide) (by decide))]
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignSave
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignSearchEntry
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def frame (r : Reg) := r ≠ .x14 ∧ r ≠ .x20 ∧ r ≠ .x21
def tape : List OpLine := [(8380#64,0xfb29f2e3#32),(8384#64,0x01298733#32),(8388#64,0x00170713#32),(8392#64,0x00175a1b#32),(8396#64,0x41478abb#32),(8400#64,0x080aca63#32)]
theorem located : Located signImage tape := by
  intro x hx
  simp only [tape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1071 [0xfb29f2e3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1072 [0x01298733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1073 [0x00170713#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1074 [0x00175a1b#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1075 [0x41478abb#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1076 [0x080aca63#32] (by decide) (by decide +kernel)
private theorem unpack {a : Option (Result × List Guard)} {r : Result} {g : List Guard}
    (hr : a.map Prod.fst=some r) (hg : (a.map Prod.snd).getD []=g) : a=some (r,g) := by
  cases a with
  | none => cases hr
  | some p => obtain ⟨x,y⟩:=p; simp_all
def midWord (s : MachineState) := (BinOp.w .srl).eval (s.getReg .x19+s.getReg .x18+1) 1
def diffWord (s : MachineState) := (BinOp.w .sub).eval (s.getReg .x15) (midWord s)
def advanceTape : List OpLine := [(8380#64,0xfb29f2e3#32),(8384#64,0x01298733#32),(8388#64,0x00170713#32),(8392#64,0x00175a1b#32),(8396#64,0x41478abb#32),(8400#64,0x080aca63#32)]
private theorem advanceLoc : Located signImage advanceTape := fun z hz=>located z ((show advanceTape ⊆ tape by decide) hz)
shrincs_block advanceResult := (branchRun {noAlias:=true} 8404#64 advanceTape SymState.init).map Prod.fst
wots_guards advanceGuard := ((branchRun {noAlias:=true} 8404#64 advanceTape SymState.init).map Prod.snd).getD []
theorem advance_run (s : MachineState) (p : s.pc = 8380#64)
    (lo hi : Nat) (le : lo<128) (he : hi<128)
    (left : s.getReg .x19 = BitVec.ofNat 64 lo) (right : s.getReg .x18 = BitVec.ofNat 64 hi)
    (m : Nat) (mass : s.getReg .x15=BitVec.ofNat 64 m) (maxM : m<2048) (bound : hi≤m) (ordered : lo<hi) :
    let t:=advanceResult.res.toState s
    Steps signImage s 6 6 t ∧ t.pc=8404#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x20=BitVec.ofNat 64 ((lo+hi+1)/2) ∧ t.getReg .x21=BitVec.ofNat 64 (m-(lo+hi+1)/2) := by
  have mid : midWord s=BitVec.ofNat 64 ((lo+hi+1)/2) := by
    unfold midWord; rw [left,right,half_sum _ _ le he]
  have sub : diffWord s=BitVec.ofNat 64 (m-(lo+hi+1)/2) := by
    unfold diffWord;rw [mass,mid,word_sub_small _ _ (by omega) maxM]
  have nonneg : (diffWord s).slt (0:Word)=false := by rw [sub,small_nonnegative _ (by omega)]
  have cmp : (s.getReg .x19).ult (s.getReg .x18)=true := by
    rw [left,right,word_ult_small _ _ (by omega) (by omega)];simp [show lo<hi by omega]
  have g : GuardsHold s advanceGuard.val := by
    intro x hx
    simp only [advanceGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · change (if !(s.getReg .x19).ult (s.getReg .x18) then 8288#64 else 8384#64) = 8384#64
      simp [cmp]
    · change (if (diffWord s).slt (0:Word) then 8548#64 else 8404#64) = 8404#64
      rw [nonneg];rfl
  have st:=(branchRun_sound _ _ s _ _ _ _ _ advanceLoc (unpack advanceResult advanceGuard) (fun o ho=>by change o∈[] at ho;cases ho) g).1
  change Steps signImage (SymState.init.toState s 8380#64) 6 6 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,mid,sub⟩
  intro r hr; cases r <;> simp [frame] at hr <;> rfl
def firstTape : List OpLine := [(8384#64,0x01298733#32),(8388#64,0x00170713#32),(8392#64,0x00175a1b#32),(8396#64,0x41478abb#32),(8400#64,0x080aca63#32)]
private theorem firstLoc : Located signImage firstTape := fun z hz=>located z ((show firstTape ⊆ tape by decide) hz)
shrincs_block firstResult := (branchRun {noAlias:=true} 8404#64 firstTape SymState.init).map Prod.fst
wots_guards firstGuard := ((branchRun {noAlias:=true} 8404#64 firstTape SymState.init).map Prod.snd).getD []
theorem first_run (s : MachineState) (p : s.pc = 8384#64)
    (lo hi : Nat) (le : lo<128) (he : hi<128)
    (left : s.getReg .x19 = BitVec.ofNat 64 lo) (right : s.getReg .x18 = BitVec.ofNat 64 hi)
    (m : Nat) (mass : s.getReg .x15=BitVec.ofNat 64 m) (maxM : m<2048) (bound : hi≤m) (ordered : lo<hi) :
    let t:=firstResult.res.toState s
    Steps signImage s 5 5 t ∧ t.pc=8404#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x20=BitVec.ofNat 64 ((lo+hi+1)/2) ∧ t.getReg .x21=BitVec.ofNat 64 (m-(lo+hi+1)/2) := by
  have mid : midWord s=BitVec.ofNat 64 ((lo+hi+1)/2) := by
    unfold midWord; rw [left,right,half_sum _ _ le he]
  have sub : diffWord s=BitVec.ofNat 64 (m-(lo+hi+1)/2) := by
    unfold diffWord;rw [mass,mid,word_sub_small _ _ (by omega) maxM]
  have nonneg : (diffWord s).slt (0:Word)=false := by rw [sub,small_nonnegative _ (by omega)]
  have g : GuardsHold s firstGuard.val := by
    intro x hx
    simp only [firstGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · change (if (diffWord s).slt (0:Word) then 8548#64 else 8404#64) = 8404#64
      rw [nonneg];rfl
  have st:=(branchRun_sound _ _ s _ _ _ _ _ firstLoc (unpack firstResult firstGuard) (fun o ho=>by change o∈[] at ho;cases ho) g).1
  change Steps signImage (SymState.init.toState s 8384#64) 5 5 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,mid,sub⟩
  intro r hr; cases r <;> simp [frame] at hr <;> rfl
def closedTape : List OpLine := [(8380#64,0xfb29f2e3#32)]
private theorem closedLoc : Located signImage closedTape := fun z hz=>located z ((show closedTape ⊆ tape by decide) hz)
shrincs_block closedResult := (branchRun {noAlias:=true} 8288#64 closedTape SymState.init).map Prod.fst
wots_guards closedGuard := ((branchRun {noAlias:=true} 8288#64 closedTape SymState.init).map Prod.snd).getD []
theorem closed_run (s : MachineState) (p : s.pc = 8380#64)
    (lo hi : Nat) (le : lo<128) (he : hi<128)
    (left : s.getReg .x19 = BitVec.ofNat 64 lo) (right : s.getReg .x18 = BitVec.ofNat 64 hi)
    (ordered : hi≤lo) :
    let t:=closedResult.res.toState s
    Steps signImage s 1 1 t ∧ t.pc=8288#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,t.getReg r=s.getReg r) := by
  have cmp : (s.getReg .x19).ult (s.getReg .x18)=false := by
    rw [left,right,word_ult_small _ _ (by omega) (by omega)];simp [show ¬ lo<hi by omega]
  have g : GuardsHold s closedGuard.val := by
    intro x hx
    simp only [closedGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · change (if !(s.getReg .x19).ult (s.getReg .x18) then 8288#64 else 8384#64) = 8288#64
      simp [cmp]
  have st:=(branchRun_sound _ _ s _ _ _ _ _ closedLoc (unpack closedResult closedGuard) (fun o ho=>by change o∈[] at ho;cases ho) g).1
  change Steps signImage (SymState.init.toState s 8380#64) 1 1 _ at st
  rw [←p,SymState.init_toState] at st
  exact ⟨st,rfl,fun _=>rfl,fun r=>by cases r <;> rfl⟩
#print axioms advance_run
#print axioms first_run
#print axioms closed_run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignSearchEntry
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignSearchStep
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def frame (r : Reg) := SignSearchEntry.frame r ∧ SignPrefix1.frame r ∧ SignSearchBranch.preserved r
def nextLo (m lo hi rank : Nat) (caps : List Nat) :=
  let mid:=(lo+hi+1)/2
  if weightBefore (fun i=>ways caps (m-i)) mid≤rank then mid else lo
def nextHi (m lo hi rank : Nat) (caps : List Nat) :=
  let mid:=(lo+hi+1)/2
  if weightBefore (fun i=>ways caps (m-i)) mid≤rank then hi else mid-1

theorem run (s : MachineState) (x : Desc) (m lo hi rank : Nat) (caps : List Nat)
    (pc : s.pc = 8380#64 ∨ s.pc = 8384#64) (rom : Loaded true s)
    (rid : x.id<124) (safe : SafeDesc x) (header : Header true x) (cells : Cells true x) (spec : x.t.Spec caps)
    (desc : s.getReg .x9=dataAddr true (rowAddr true x.id)) (base : s.getReg .x28=baseFor true)
    (mass : s.getReg .x15=BitVec.ofNat 64 m) (small : m<2048) (total : pairNat (s.getReg .x29) (s.getReg .x30)=x.t.total)
    (top : SignSearchBranch.top s=x.t.before (m+1)) (rr : SignSearchBranch.rank s=rank)
    (lowIn : s.getReg .x19=BitVec.ofNat 64 lo) (highIn : s.getReg .x18=BitVec.ofNat 64 hi)
    (lt : lo<hi) (cap : hi<128) (limit : hi≤m) :
    ∃ (n c : Nat) (t : MachineState), n≤101 ∧ c≤104 ∧ Steps signImage s n c t ∧ t.pc=8380#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x19=BitVec.ofNat 64 (nextLo m lo hi rank caps) ∧ t.getReg .x18=BitVec.ofNat 64 (nextHi m lo hi rank caps) := by
  let mid:=(lo+hi+1)/2
  have hm : 0<mid ∧ mid≤hi := by dsimp [mid];omega
  obtain ⟨e,u,he,a,pu,mu,ru,um,ud⟩ :
      ∃ (e : Nat) (u : MachineState), e≤6 ∧ Steps signImage s e e u ∧ u.pc=8404#64 ∧
        (∀ k,u.getMem k=s.getMem k) ∧ (∀ r,SignSearchEntry.frame r→u.getReg r=s.getReg r) ∧
        u.getReg .x20=BitVec.ofNat 64 mid ∧ u.getReg .x21=BitVec.ofNat 64 (m-mid) := by
    rcases pc with pc|pc
    · exact ⟨6,_,by decide,SignSearchEntry.advance_run s pc lo hi (by omega) cap lowIn highIn m mass small limit lt⟩
    · exact ⟨5,_,by decide,SignSearchEntry.first_run s pc lo hi (by omega) cap lowIn highIn m mass small limit lt⟩
  have tu : pairNat (u.getReg .x29) (u.getReg .x30)=x.t.total := by
    rw [ru _ (by simp [SignSearchEntry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]),ru .x30 (by simp [SignSearchEntry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])];exact total
  obtain ⟨n,c,v,bn,bc,b,pv,mv,rv,value⟩:=SignPrefix1.run u x (m-mid) caps pu (rom.mem_eq mu) rid safe header cells spec
    ((ru _ (by simp [SignSearchEntry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])).trans desc) ((ru _ (by simp [SignSearchEntry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])).trans base) ud (by omega) tu
  have stable (r : Reg) (h0 : SignSearchEntry.frame r) (h1 : SignPrefix1.frame r) : v.getReg r=s.getReg r :=
    (rv r h1).trans (ru r h0)
  have vt : SignSearchBranch.top v=x.t.before (m+1) := by
    unfold SignSearchBranch.top;rw [stable .x31 (by simp [SignSearchEntry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]) (by simp [SignSearchEntry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]),stable .x8 (by simp [SignSearchEntry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]) (by simp [SignSearchEntry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])];exact top
  have vr : SignSearchBranch.rank v=rank := by
    unfold SignSearchBranch.rank;rw [stable .x11 (by simp [SignSearchEntry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]) (by simp [SignSearchEntry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]),stable .x12 (by simp [SignSearchEntry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]) (by simp [SignSearchEntry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])];exact rr
  have val : SignSearchBranch.prefixValue v=x.t.before (m-mid+1) := value
  have vn : (v.getReg .x20).toNat=mid := by
    rw [rv _ (by simp [SignSearchEntry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]),um,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ord : SignSearchBranch.prefixValue v≤SignSearchBranch.top v := by
    rw [val,vt,spec.beforeEq,spec.beforeEq];exact monotone_prefix _ (by omega)
  obtain ⟨k,t,hk,d,pt,mt,rt,ql,qr⟩:=SignSearchBranch.run v pv ord (by omega) (by omega)
  have price : SignSearchBranch.top v-SignSearchBranch.prefixValue v=weightBefore (fun i=>ways caps (m-i)) mid := by
    rw [vt,val,spec.beforeEq,spec.beforeEq,show m-mid+1=m+1-mid by omega]
    exact reversed_left _ _ _ (by omega)
  rw [price,vr,vn,stable .x19 (by simp [SignSearchEntry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]) (by simp [SignSearchEntry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]),lowIn,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at ql
  rw [price,vr,vn,stable .x18 (by simp [SignSearchEntry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]) (by simp [SignSearchEntry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]),highIn,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at qr
  have wordEq (a : Word) (b : Nat) (h : a.toNat=b) : a=BitVec.ofNat 64 b := by
    apply BitVec.eq_of_toNat_eq;rw [←h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt a.isLt]
  refine ⟨e+n+k,e+c+k,t,by omega,by omega,(a.trans b).trans d,pt,fun j=>(mt j).trans ((mv j).trans (mu j)),?_,wordEq _ _ ql,wordEq _ _ qr⟩
  intro r hr
  exact (rt r hr.2.2).trans (stable r hr.1 hr.2.1)
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignSearchStep
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignSearchLoop
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
open SignSearchStep (nextLo nextHi)
structure ReadState (s : MachineState) (x : Desc) (m rank : Nat) : Prop where
  rom : Loaded true s
  descriptor : s.getReg .x9=dataAddr true (rowAddr true x.id)
  base : s.getReg .x28=baseFor true
  mass : s.getReg .x15=BitVec.ofNat 64 m
  total : pairNat (s.getReg .x29) (s.getReg .x30)=x.t.total
  top : SignSearchBranch.top s=x.t.before (m+1)
  input : SignSearchBranch.rank s=rank

theorem ReadState.transfer {s t : MachineState} {x : Desc} {m rank : Nat} (h : ReadState s x m rank)
    (mem : ∀ a,t.getMem a=s.getMem a) (regs : ∀ r,SignSearchStep.frame r→t.getReg r=s.getReg r) : ReadState t x m rank := by
  refine ⟨h.rom.mem_eq mem,(regs _ (by simp [SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])).trans h.descriptor,(regs _ (by simp [SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])).trans h.base,
    (regs _ (by simp [SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])).trans h.mass,?_,?_,?_⟩
  · rw [regs .x29 (by simp [SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]),regs .x30 (by simp [SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])];exact h.total
  · unfold SignSearchBranch.top;rw [regs .x31 (by simp [SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]),regs .x8 (by simp [SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])];exact h.top
  · unfold SignSearchBranch.rank;rw [regs .x11 (by simp [SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]),regs .x12 (by simp [SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])];exact h.input

abbrev ReadPC (s : MachineState) (lo hi : Nat) := s.pc = 8380#64 ∨ (s.pc = 8384#64 ∧ lo<hi)
def Finished (s : MachineState) (fuel lo hi m rank : Nat) (caps : List Nat) : Prop :=
  ∃ (n c : Nat) (t : MachineState), n≤101*fuel+1 ∧ c≤104*fuel+1 ∧ Steps signImage s n c t ∧ t.pc=8288#64 ∧
    (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,SignSearchStep.frame r→t.getReg r=s.getReg r) ∧
    t.getReg .x19=BitVec.ofNat 64 (search (weightBefore (fun i=>ways caps (m-i))) rank fuel lo hi)

private theorem closed (s : MachineState) (fuel lo hi m rank : Nat) (caps : List Nat)
    (pc : ReadPC s lo hi) (closed : ¬lo<hi) (ord : lo≤hi) (cap : hi<128)
    (l : s.getReg .x19=BitVec.ofNat 64 lo) (h : s.getReg .x18=BitVec.ofNat 64 hi) : Finished s fuel lo hi m rank caps := by
  have p := pc.elim id fun z=>False.elim (closed z.2)
  obtain ⟨st,pt,mem,regs⟩:=SignSearchEntry.closed_run s p lo hi (by omega) cap l h (by omega)
  have he : search (weightBefore (fun i=>ways caps (m-i))) rank fuel lo hi=lo := by
    cases fuel <;> simp [search,closed]
  exact ⟨1,1,_,by omega,by omega,st,pt,mem,fun r _=>regs r,((regs .x19).trans l).trans (congrArg (BitVec.ofNat 64) he.symm)⟩

/-- All input ranks, live memory and register values; once the interval is a singleton,
    the real branch exits before making another access to the count table. -/
theorem run (x : Desc) (m rank : Nat) (caps : List Nat) (rid : x.id<124) (safe : SafeDesc x)
    (header : Header true x) (cells : Cells true x) (spec : x.t.Spec caps) (small : m<2048)
    (fuel : Nat) (s : MachineState) (lo hi : Nat) (pc : ReadPC s lo hi) (state : ReadState s x m rank)
    (l : s.getReg .x19=BitVec.ofNat 64 lo) (h : s.getReg .x18=BitVec.ofNat 64 hi)
    (ord : lo≤hi) (cap : hi<128) (limit : hi≤m) (width : hi-lo<2^fuel) : Finished s fuel lo hi m rank caps := by
  induction fuel generalizing s lo hi with
  | zero =>
    apply closed s 0 lo hi m rank caps pc _ ord cap l h
    simp only [Nat.pow_zero] at width;omega
  | succ k ih =>
    by_cases openInterval : lo<hi
    · obtain ⟨n,c,u,bn,bc,a,pu,mu,ru,lu,hu⟩:=SignSearchStep.run s x m lo hi rank caps
        (pc.imp id And.left) state.rom rid safe header cells spec state.descriptor state.base
        state.mass small state.total state.top state.input l h openInterval cap limit
      let nl:=nextLo m lo hi rank caps
      let nh:=nextHi m lo hi rank caps
      have capacity : nl≤nh ∧ nh<128 ∧ nh≤m ∧ nh-nl<2^k := by
        dsimp only [nl,nh,nextLo,nextHi]
        simp only [Nat.pow_succ] at width
        split <;> omega
      obtain ⟨p,q,t,bp,bq,b,pt,mt,rt,ht⟩:=ih u nl nh (Or.inl pu) (state.transfer mu ru)
        lu hu capacity.1 capacity.2.1 capacity.2.2.1 capacity.2.2.2
      have eq : search (weightBefore (fun i=>ways caps (m-i))) rank (k+1) lo hi =
          search (weightBefore (fun i=>ways caps (m-i))) rank k nl nh := by
        simp only [search,if_pos openInterval,nl,nh,nextLo,nextHi]
        split <;> rfl
      refine ⟨n+p,c+q,t,by omega,by omega,a.trans b,pt,fun j=>(mt j).trans (mu j),
        fun r ok=>(rt r ok).trans (ru r ok),?_⟩
      rw [eq];exact ht
    · exact closed s (k+1) lo hi m rank caps pc openInterval ord cap l h
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignSearchLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignColumnEnd
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def frame (r : Reg) := SignDigitStore.frame r ∧ SignPrefix2.frame r ∧ SignRerank.frame r
theorem run (s : MachineState) (x : Desc) (m rank digit : Nat) (caps : List Nat)
    (pc : s.pc = 8288#64) (state : SignSearchLoop.ReadState s x m rank) (sm : m<2048)
    (rid : x.id<124) (safe : SafeDesc x) (header : Header true x) (cells : Cells true x) (spec : x.t.Spec caps)
    (dig : s.getReg .x19=BitVec.ofNat 64 digit) (bound : digit≤m)
    (lower : weightBefore (fun i=>ways caps (m-i)) digit ≤ rank)
    (stk : accessValid (s.getReg .x2+16) 8=true) (out : accessValid (SignDigitStore.dest s) 1=true)
    (below : (SignDigitStore.dest s).toNat<(baseFor true).toNat) :
    ∃ (n c : Nat) (t : MachineState), n≤100 ∧ c≤103 ∧ Steps signImage s n c t ∧
      t.pc=(if s.getReg .x16+1=s.getReg .x13 then 8780#64 else 8024#64) ∧
      (∀ a,a≠alignToDword (SignDigitStore.dest s)→t.getMem a=s.getMem a) ∧
      (∀ a,a≠SignDigitStore.dest s→t.getByte a=s.getByte a) ∧ t.getByte (SignDigitStore.dest s)=BitVec.ofNat 8 digit ∧
      (∀ r,frame r→t.getReg r=s.getReg r) ∧ t.getReg .x15=BitVec.ofNat 64 (m-digit) ∧
      t.getReg .x16=s.getReg .x16+1 ∧ SignRerank.input t=rank-weightBefore (fun i=>ways caps (m-i)) digit := by
  obtain ⟨u,a,pu,mu,bu,val,ru,um⟩:=SignDigitStore.run s m digit pc stk out state.mass dig bound sm
  have romU : Loaded true u := by
    intro i hi
    have ne : baseFor true+BitVec.ofNat 64 i≠SignDigitStore.dest s := by
      intro eq;have z:=congrArg BitVec.toNat eq;rw [addrValue _ _ (by omega)] at z;omega
    rw [bu _ ne];exact state.rom i hi
  have ut : pairNat (u.getReg .x29) (u.getReg .x30)=x.t.total := by
    rw [ru .x29 (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]),ru .x30 (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])];exact state.total
  obtain ⟨n,c,v,bn,bc,b,pv,mv,rv,value⟩:=SignPrefix2.run u x (m-digit) caps pu romU rid safe header cells spec
    ((ru _ (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])).trans state.descriptor) ((ru _ (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])).trans state.base) um (by omega) ut
  have stable (r : Reg) (h0 : SignDigitStore.frame r) (h1 : SignPrefix2.frame r) : v.getReg r=s.getReg r :=
    (rv r h1).trans (ru r h0)
  have vt : SignRerank.top v=x.t.before (m+1) := by
    unfold SignRerank.top;rw [stable .x31 (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]) (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]),stable .x8 (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]) (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])];exact state.top
  have vr : SignRerank.input v=rank := by
    unfold SignRerank.input;rw [stable .x11 (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]) (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]),stable .x12 (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]) (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])];exact state.input
  have vv : SignRerank.remPrefix v=x.t.before (m-digit+1) := value
  have order : SignRerank.remPrefix v≤SignRerank.top v := by
    rw [vv,vt,spec.beforeEq,spec.beforeEq];exact monotone_prefix _ (by omega)
  have price : SignRerank.top v-SignRerank.remPrefix v=weightBefore (fun i=>ways caps (m-i)) digit := by
    rw [vt,vv,spec.beforeEq,spec.beforeEq,show m-digit+1=m+1-digit by omega];exact reversed_left _ _ _ (by omega)
  have inside : SignRerank.top v-SignRerank.remPrefix v ≤ SignRerank.input v := by rw [vr,price];exact lower
  have select : (v.getReg .x16+1=s.getReg .x13) ↔ (s.getReg .x16+1=s.getReg .x13) := by
    rw [stable .x16 (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]) (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])]
  have ⟨t,d,pt,mt,rt,incr,remn⟩ :
      ∃ (t : MachineState), Steps signImage v 10 10 t ∧ t.pc=(if s.getReg .x16+1=s.getReg .x13 then 8780#64 else 8024#64) ∧
        (∀ k,t.getMem k=v.getMem k) ∧ (∀ r,SignRerank.frame r→t.getReg r=v.getReg r) ∧
        t.getReg .x16=v.getReg .x16+1 ∧ SignRerank.input t=SignRerank.input v-(SignRerank.top v-SignRerank.remPrefix v) := by
    by_cases next : s.getReg .x16+1=s.getReg .x13
    · rw [if_pos next]
      exact ⟨_,SignRerank.last_run v pv (by rw [stable .x13 (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]) (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])];exact select.mpr next) order inside⟩
    · rw [if_neg next]
      exact ⟨_,SignRerank.advance_run v pv (by rw [stable .x13 (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]) (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])];exact fun h=>next (select.mp h)) order inside⟩
  have byte (k : Word) : t.getByte k=u.getByte k := by simp only [MachineState.getByte,mt,mv]
  refine ⟨5+n+10,5+c+10,t,by omega,by omega,(a.trans b).trans d,pt,fun k ne=>(mt k).trans ((mv k).trans (mu k ne)),
    fun k ne=>(byte k).trans (bu k ne),(byte _).trans val,?_,(rt .x15 (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])).trans ((rv .x15 (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])).trans um),?_,?_⟩
  · intro r hr;exact (rt r hr.2.2).trans (stable r hr.1 hr.2.1)
  · rw [incr,stable .x16 (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]) (by simp [SignDigitStore.frame,SignRerank.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])]
  · rw [remn,vr,price]
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignColumnEnd
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignDigitSearch
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
private theorem preserve (r : Reg) (h : SignSearchStep.frame r) : SignCapLoad.frame r ∧ SignCapSelect.frame r := by
  cases r <;> simp [SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame,SignCapLoad.frame,SignCapSelect.frame] at h ⊢
theorem run (s : MachineState) (x : Desc) (m rank cap l j : Nat) (caps : List Nat) (p : s.pc = 8260#64)
    (state : SignSearchLoop.ReadState s x m rank) (layer : l<8) (column : j<23)
    (link : Linked true l j cap x) (sc : cap<128) (rid : x.id<124) (safe : SafeDesc x)
    (header : Header true x) (cells : Cells true x) (spec : x.t.Spec caps) (sm : m<2048)
    (base : s.getReg .x7=dataAddr true (SignCapLoad.capOffset l 0)) (index : s.getReg .x16=BitVec.ofNat 64 j) :
    ∃ (n c : Nat) (t : MachineState), n≤715 ∧ c≤736 ∧ Steps signImage s n c t ∧ t.pc=8288#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,SignSearchStep.frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x19=BitVec.ofNat 64 (search (weightBefore (fun i=>ways caps (m-i))) rank 7 0 (min cap m)) := by
  obtain ⟨u,a,pu,mu,ru,cval⟩:=SignCapLoad.run s x l j cap p state.rom layer column link sc base index
  obtain ⟨k,v,bk,b,pv,mv,rv,lo,hi⟩:=SignCapSelect.run u m cap pu sm sc ((ru _ (by simp [SignCapLoad.frame])).trans state.mass) cval
  have mem (j : Word) : v.getMem j=s.getMem j := (mv j).trans (mu j)
  have regs (r : Reg) (h : SignSearchStep.frame r) : v.getReg r=s.getReg r :=
    (rv r (preserve r h).2).trans (ru r (preserve r h).1)
  by_cases zero : min cap m=0
  · have ans : search (weightBefore (fun i=>ways caps (m-i))) rank 7 0 (min cap m)=0 := by
      rw [zero];rfl
    refine ⟨3+k,3+k,v,by omega,by omega,a.trans b,?_,mem,regs,?_⟩
    · simpa only [if_pos zero] using pv
    · rw [ans];exact lo
  · have openPC : SignSearchLoop.ReadPC v 0 (min cap m) := Or.inr ⟨by simpa only [if_neg zero] using pv,by omega⟩
    obtain ⟨n,c,t,bn,bc,d,pt,mt,rt,digit⟩:=SignSearchLoop.run x m rank caps rid safe header cells spec sm
      7 v 0 (min cap m) openPC (state.transfer mem regs) lo hi (Nat.zero_le _) (by omega) (by omega) (by omega)
    refine ⟨3+k+n,3+k+c,t,by omega,by omega,(a.trans b).trans d,pt,fun j=>(mt j).trans (mem j),?_,digit⟩
    exact fun r h=>(rt r h).trans (regs r h)
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignDigitSearch
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignColumnSearch
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def frame (r : Reg) := SignColumnHead.frame r ∧ SignPrefix0.frame r ∧ SignSearchStep.frame r
theorem run (s : MachineState) (m rank cap l j : Nat) (caps : List Nat) (col : LiveColumn true l j cap caps)
    (pc : s.pc = 8024#64) (rom : Loaded true s) (layer : l<8) (column : j<23)
    (sm : m<2048) (mass : s.getReg .x15=BitVec.ofNat 64 m) (rankIn : SignSearchBranch.rank s=rank)
    (linkBase : s.getReg .x10=dataAddr true (SignColumnHead.linkAddress l 0)) (index : s.getReg .x16=BitVec.ofNat 64 j)
    (dir : s.getReg .x6=dataAddr true (offsetsFor true).desc)
    (capBase : s.getReg .x7=dataAddr true (SignCapLoad.capOffset l 0)) (base : s.getReg .x28=baseFor true) :
    ∃ (n c : Nat) (t : MachineState), n≤809 ∧ c≤836 ∧ Steps signImage s n c t ∧ t.pc=8288#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      SignSearchLoop.ReadState t col.row m rank ∧
      t.getReg .x19=BitVec.ofNat 64 (search (weightBefore (fun i=>ways caps (m-i))) rank 7 0 (min cap m)) := by
  let x:=col.row
  obtain ⟨u,a,pu,mu,ru,ud,ut⟩:=SignColumnHead.run s x m l j cap pc rom layer column col.linked col.rid col.header sm mass linkBase index dir
  obtain ⟨e,f,v,be,bf,b,pv,mv,rv,value⟩:=SignPrefix0.run u x m caps pu (rom.mem_eq mu) col.rid col.safe col.header col.cells col.spec
    ud ((ru _ (by simp [SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])).trans base) ((ru _ (by simp [SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])).trans mass) sm ut
  have mem (k : Word) : v.getMem k=s.getMem k := (mv k).trans (mu k)
  have regs (r : Reg) (h0 : SignColumnHead.frame r) (h1 : SignPrefix0.frame r) : v.getReg r=s.getReg r :=
    (rv r h1).trans (ru r h0)
  have state : SignSearchLoop.ReadState v x m rank := by
    refine ⟨rom.mem_eq mem,(rv _ (by simp [SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])).trans ud,(regs _ (by simp [SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]) (by simp [SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])).trans base,(regs _ (by simp [SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]) (by simp [SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])).trans mass,?_,value,?_⟩
    · rw [rv .x29 (by simp [SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]),rv .x30 (by simp [SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])];exact ut
    · unfold SignSearchBranch.rank;rw [regs .x11 (by simp [SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]) (by simp [SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]),regs .x12 (by simp [SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]) (by simp [SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])];exact rankIn
  obtain ⟨n,c,t,bn,bc,d,pt,mt,rt,dig⟩:=SignDigitSearch.run v x m rank cap l j caps pv state layer column col.linked col.capBound
    col.rid col.safe col.header col.cells col.spec sm ((regs _ (by simp [SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]) (by simp [SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])).trans capBase) ((regs _ (by simp [SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame]) (by simp [SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame])).trans index)
  refine ⟨9+e+n,12+f+c,t,by omega,by omega,(a.trans b).trans d,pt,fun k=>(mt k).trans (mem k),?_,state.transfer mt rt,dig⟩
  exact fun r h=>(rt r h.2.2).trans (regs r h.1 h.2.1)
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignColumnSearch
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignColumnRun
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def frame (r : Reg) := SignColumnSearch.frame r ∧ SignColumnEnd.frame r
def digit (m rank cap : Nat) (tail : List Nat) := search (weightBefore (fun i=>ways tail (m-i))) rank 7 0 (min cap m)
def newRank (m rank cap : Nat) (tail : List Nat) := rank-weightBefore (fun i=>ways tail (m-i)) (digit m rank cap tail)
theorem run (s : MachineState) (m rank cap l j : Nat) (tail : List Nat) (col : LiveColumn true l j cap tail)
    (pc : s.pc = 8024#64) (rom : Loaded true s) (layer : l<8) (column : j<23)
    (sm : m<2048) (mass : s.getReg .x15=BitVec.ofNat 64 m) (rankIn : SignSearchBranch.rank s=rank)
    (linkBase : s.getReg .x10=dataAddr true (SignColumnHead.linkAddress l 0)) (index : s.getReg .x16=BitVec.ofNat 64 j)
    (dir : s.getReg .x6=dataAddr true (offsetsFor true).desc)
    (capBase : s.getReg .x7=dataAddr true (SignCapLoad.capOffset l 0)) (base : s.getReg .x28=baseFor true)
    (inside : rank<ways (cap::tail) m) (stk : accessValid (s.getReg .x2+16) 8=true)
    (out : accessValid (SignDigitStore.dest s) 1=true) (below : (SignDigitStore.dest s).toNat<(baseFor true).toNat) :
    let d:=digit m rank cap tail
    ∃ (n c : Nat) (t : MachineState), n≤909 ∧ c≤939 ∧ Steps signImage s n c t ∧
      t.pc=(if s.getReg .x16+1=s.getReg .x13 then 8780#64 else 8024#64) ∧
      (∀ a,a≠alignToDword (SignDigitStore.dest s)→t.getMem a=s.getMem a) ∧
      (∀ a,a≠SignDigitStore.dest s→t.getByte a=s.getByte a) ∧ t.getByte (SignDigitStore.dest s)=BitVec.ofNat 8 d ∧
      (∀ r,frame r→t.getReg r=s.getReg r) ∧ t.getReg .x15=BitVec.ofNat 64 (m-d) ∧ t.getReg .x16=BitVec.ofNat 64 (j+1) ∧
      SignRerank.input t=newRank m rank cap tail ∧ newRank m rank cap tail<ways tail (m-d) := by
  let d:=digit m rank cap tail
  let p:=weightBefore (fun i=>ways tail (m-i))
  have top : rank<p (min cap m+1) := inside
  have capacity:=col.capBound
  obtain ⟨_,bound,lower,upper⟩:=search_interval p rank 7 0 (min cap m) (Nat.zero_le _) (by omega) (Nat.zero_le _) top
  change d≤min cap m at bound
  change p d≤rank at lower
  change rank<p d+ways tail (m-d) at upper
  obtain ⟨n,c,u,bn,bc,a,pu,mu,ru,state,dig⟩:=SignColumnSearch.run s m rank cap l j tail col pc rom layer column sm mass rankIn linkBase index dir capBase base
  have dst : SignDigitStore.dest u=SignDigitStore.dest s := by unfold SignDigitStore.dest;rw [mu,ru .x2 (by simp [SignColumnSearch.frame,SignColumnEnd.frame,SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignDigitStore.frame,SignRerank.frame,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]),ru .x16 (by simp [SignColumnSearch.frame,SignColumnEnd.frame,SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignDigitStore.frame,SignRerank.frame,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])]
  have sp := ru .x2 (by simp [SignColumnSearch.frame,SignColumnEnd.frame,SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignDigitStore.frame,SignRerank.frame,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])
  obtain ⟨k,q,t,bk,bq,b,pt,mt,bt,value,rt,newm,incr,remn⟩:=SignColumnEnd.run u col.row m rank d tail pu state sm col.rid col.safe col.header col.cells col.spec dig
    (by omega) lower (by rw [sp];exact stk) (by rw [dst];exact out) (by rw [dst];exact below)
  rw [dst] at mt bt value
  rw [ru .x16 (by simp [SignColumnSearch.frame,SignColumnEnd.frame,SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignDigitStore.frame,SignRerank.frame,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]),ru .x13 (by simp [SignColumnSearch.frame,SignColumnEnd.frame,SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignDigitStore.frame,SignRerank.frame,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])] at pt
  have nu : (BitVec.ofNat 64 j)+(1:Word)=BitVec.ofNat 64 (j+1) := (BitVec.ofNat_add ..).symm
  have bu (h : Word) : u.getByte h=s.getByte h := by simp only [MachineState.getByte,mu]
  refine ⟨n+k,c+q,t,by omega,by omega,a.trans b,pt,fun z ne=>(mt z ne).trans (mu z),fun z ne=>(bt z ne).trans (bu z),
    value,fun r h=>(rt r h.2).trans (ru r h.1),newm,?_,remn,?_⟩
  · rw [incr,ru .x16 (by simp [SignColumnSearch.frame,SignColumnEnd.frame,SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignDigitStore.frame,SignRerank.frame,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]),index,nu]
  · change rank-p d<ways tail (m-d);omega
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignColumnRun
end
