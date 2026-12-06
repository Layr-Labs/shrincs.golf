import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.FinalByte
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.BranchTactic
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LimbFrame
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyCell0
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0Values
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.PrefixMath
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyAddress0
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignColumnLoop
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SourceRank
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LiveLayer7

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyRoute2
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
def site : List OpLine := [(0x1240#64,0x0044da83#32),(0x1244#64,0xeb57fce3#32),(0x1248#64,0x001ad913#32),(0x124c#64,0x18f96a63#32),(0x1250#64,0x00078a93#32),(0x1254#64,0x0064db03#32),(0x1258#64,0x180b0c63#32),(0x13e0#64,0xfff7c713#32),(0x13e4#64,0x00ea8ab3#32),(0x13e8#64,0x0064db03#32),(0x13ec#64,0xe60b18e3#32)]
theorem located : Located verifyImage site := by
  intro x hx; simp only [site,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 144 [0x0044da83#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 145 [0xeb57fce3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 146 [0x001ad913#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 147 [0x18f96a63#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 148 [0x00078a93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 149 [0x0064db03#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 150 [0x180b0c63#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 248 [0xfff7c713#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 249 [0x00ea8ab3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 250 [0x0064db03#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 251 [0xe60b18e3#32] (by decide) (by decide +kernel)
def saturatedTape : List OpLine := [(0x1240#64,0x0044da83#32),(0x1244#64,0xeb57fce3#32)]
private theorem saturated_loc : Located verifyImage saturatedTape := fun z hz=>located z ((show saturatedTape ⊆ site by decide) hz)
shrincs_block saturatedResult := (branchRun {noAlias:=true} 4348#64 saturatedTape SymState.init).map Prod.fst
wots_guards saturatedGuard := ((branchRun {noAlias:=true} 4348#64 saturatedTape SymState.init).map Prod.snd).getD []
theorem saturated_run (s : MachineState) (p : s.pc = 4672#64)
    (room : Within (s.getReg .x9) 8) (range : (s.getReg .x15).ult (mass s)=false) :
    let t:=saturatedResult.res.toState s
    Steps verifyImage s 2 2 t ∧ t.pc=4348#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
    t.getReg .x29=s.getReg .x29 ∧ t.getReg .x30=s.getReg .x30 := by
  have g : GuardsHold s saturatedGuard.val := by
    intro x hx
    simp only [saturatedGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · change (if !(s.getReg .x15).ult (mass s) then 4348#64 else 4680#64) = 4348#64
      simp [range]
  have ok : saturatedResult.res.obligs s := by
    simp only [Result.obligs,saturatedResult.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact room.1 | exact room.halfAccess 4 (by decide) (by decide) | exact room.halfAccess 6 (by decide) (by decide)
  have st:=(branchRun_sound _ _ s _ _ _ _ _ saturated_loc (unpack saturatedResult saturatedGuard) ((Oblig.all_iff ..).mp ok) g).1
  change Steps verifyImage (SymState.init.toState s 4672#64) 2 2 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl⟩
  intro r fr; cases r <;> simp [frame] at fr <;> rfl
def directTape : List OpLine := [(0x1240#64,0x0044da83#32),(0x1244#64,0xeb57fce3#32),(0x1248#64,0x001ad913#32),(0x124c#64,0x18f96a63#32),(0x1250#64,0x00078a93#32),(0x1254#64,0x0064db03#32),(0x1258#64,0x180b0c63#32)]
private theorem direct_loc : Located verifyImage directTape := fun z hz=>located z ((show directTape ⊆ site by decide) hz)
shrincs_block directResult := (branchRun {noAlias:=true} 4700#64 directTape SymState.init).map Prod.fst
wots_guards directGuard := ((branchRun {noAlias:=true} 4700#64 directTape SymState.init).map Prod.snd).getD []
theorem direct_run (s : MachineState) (p : s.pc = 4672#64)
    (room : Within (s.getReg .x9) 8) (range : (s.getReg .x15).ult (mass s)=true)
    (side : (halfMass s).ult (s.getReg .x15)=false) (nz : width s ≠ 0) :
    let t:=directResult.res.toState s
    Steps verifyImage s 7 7 t ∧ t.pc=4700#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
    t.getReg .x18=halfMass s ∧ t.getReg .x22=width s ∧ t.getReg .x21=s.getReg .x15 := by
  have g : GuardsHold s directGuard.val := by
    intro x hx
    simp only [directGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · change (if !(s.getReg .x15).ult (mass s) then 4348#64 else 4680#64) = 4680#64
      simp [range]
    · change (if (halfMass s).ult (s.getReg .x15) then 5088#64 else 4688#64) = 4688#64
      simp [side]
    · change (if width s == 0 then 5104#64 else 4700#64) = 4700#64
      simp [nz] <;> exact nz
  have ok : directResult.res.obligs s := by
    simp only [Result.obligs,directResult.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact room.1 | exact room.halfAccess 4 (by decide) (by decide) | exact room.halfAccess 6 (by decide) (by decide)
  have st:=(branchRun_sound _ _ s _ _ _ _ _ direct_loc (unpack directResult directGuard) ((Oblig.all_iff ..).mp ok) g).1
  change Steps verifyImage (SymState.init.toState s 4672#64) 7 7 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl,rfl⟩
  intro r fr; cases r <;> simp [frame] at fr <;> rfl
def mirrorTape : List OpLine := [(0x1240#64,0x0044da83#32),(0x1244#64,0xeb57fce3#32),(0x1248#64,0x001ad913#32),(0x124c#64,0x18f96a63#32),(0x13e0#64,0xfff7c713#32),(0x13e4#64,0x00ea8ab3#32),(0x13e8#64,0x0064db03#32),(0x13ec#64,0xe60b18e3#32)]
private theorem mirror_loc : Located verifyImage mirrorTape := fun z hz=>located z ((show mirrorTape ⊆ site by decide) hz)
shrincs_block mirrorResult := (branchRun {noAlias:=true} 4700#64 mirrorTape SymState.init).map Prod.fst
wots_guards mirrorGuard := ((branchRun {noAlias:=true} 4700#64 mirrorTape SymState.init).map Prod.snd).getD []
theorem mirror_run (s : MachineState) (p : s.pc = 4672#64)
    (room : Within (s.getReg .x9) 8) (range : (s.getReg .x15).ult (mass s)=true)
    (side : (halfMass s).ult (s.getReg .x15)=true) (nz : width s ≠ 0) :
    let t:=mirrorResult.res.toState s
    Steps verifyImage s 8 8 t ∧ t.pc=4700#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
    t.getReg .x18=halfMass s ∧ t.getReg .x22=width s ∧ t.getReg .x21=mass s + (~~~s.getReg .x15) := by
  have g : GuardsHold s mirrorGuard.val := by
    intro x hx
    simp only [mirrorGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · change (if !(s.getReg .x15).ult (mass s) then 4348#64 else 4680#64) = 4680#64
      simp [range]
    · change (if (halfMass s).ult (s.getReg .x15) then 5088#64 else 4688#64) = 5088#64
      simp [side]
    · change (if width s != 0 then 4700#64 else 5104#64) = 4700#64
      simp [nz] <;> exact nz
  have ok : mirrorResult.res.obligs s := by
    simp only [Result.obligs,mirrorResult.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' constructor
    all_goals first | exact room.1 | exact room.halfAccess 4 (by decide) (by decide) | exact room.halfAccess 6 (by decide) (by decide)
  have st:=(branchRun_sound _ _ s _ _ _ _ _ mirror_loc (unpack mirrorResult mirrorGuard) ((Oblig.all_iff ..).mp ok) g).1
  change Steps verifyImage (SymState.init.toState s 4672#64) 8 8 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,rfl,?_⟩
  intro r fr; cases r <;> simp [frame] at fr <;> rfl
  change mass s+((s.getReg .x15) ^^^ BitVec.allOnes 64)=_
  rw [BitVec.xor_allOnes]
#print axioms mirror_run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyRoute2
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyPrefix2
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def reflectFrame (r : Reg) := r≠.x14 ∧ r≠.x17 ∧ r≠.x9 ∧ r≠.x19 ∧ r≠.x29 ∧ r≠.x30
def frame (r : Reg) := VerifyRoute2.frame r ∧ VerifyCell2.frame r ∧ reflectFrame r
private theorem direct_preserves (s : MachineState) (r : Reg) (hr : reflectFrame r) :
    (VerifyReflect2.directResult.res.toState s).getReg r=s.getReg r := by
  cases r <;> simp [reflectFrame] at hr <;> rfl
private theorem reflected_preserves (s : MachineState) (r : Reg) (hr : reflectFrame r) :
    (VerifyReflect2.reflectedResult.res.toState s).getReg r=s.getReg r := by
  cases r <;> simp [reflectFrame] at hr <;> rfl

/-- Execute one entire prefix-count lookup, including descriptor loads and every variable-width table read. -/
theorem run (s : MachineState) (x : Desc) (m : Nat) (caps : List Nat)
    (pc : s.pc = 4672#64) (rom : Loaded false s)
    (rid : x.id<124) (safe : SafeDesc x) (header : Header false x) (cells : Cells false x)
    (spec : x.t.Spec caps) (desc : s.getReg .x9=dataAddr false (rowAddr false x.id))
    (base : s.getReg .x28=baseFor false) (massIn : s.getReg .x15=BitVec.ofNat 64 m)
    (m_bound : m<2048) (total : pairNat (s.getReg .x29) (s.getReg .x30)=x.t.total) :
    ∃ (n c : Nat) (t : MachineState), n≤85 ∧ c≤88 ∧ Steps verifyImage s n c t ∧ t.pc=4348#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      pairNat (t.getReg .x29) (t.getReg .x30)=readHalf x.t.raw x.t.mass x.t.total m := by
  obtain ⟨rm,ww⟩:=rom.desc_values x rid desc header
  change VerifyRoute2.mass s=BitVec.ofNat 64 x.t.mass at rm
  change VerifyRoute2.width s=BitVec.ofNat 64 x.width at ww
  have room : Within (s.getReg .x9) 8 := desc ▸ allocated false _ 8 (row_aligned false _) (by have z:=row_inside false _ rid;omega)
  have bound:=safe.2.2.2.2.1
  have halfEq : VerifyRoute2.halfMass s=BitVec.ofNat 64 (x.t.mass/2) := by
    change ((_ : BitVec 64) >>> 1)=_
    rw [rm,half_word _ bound]
  have range : (s.getReg .x15).ult (VerifyRoute2.mass s)=decide (m<x.t.mass) := by
    change (s.getReg .x15).ult _=_
    rw [massIn,rm,word_ult_small _ _ (by omega) (by omega)]
  have side : (VerifyRoute2.halfMass s).ult (s.getReg .x15)=decide (x.t.mass/2<m) := by
    rw [halfEq,massIn,word_ult_small _ _ (by omega) (by omega)]
  have nz : VerifyRoute2.width s≠0 := by
    intro h
    have ep := congrArg BitVec.toNat (ww.symm.trans h)
    have small:=safe.2.2.2.1
    have positive:=safe.2.2.1
    change x.width%(2^64)=0 at ep;omega
  by_cases inside : m<x.t.mass
  · have inrange : (s.getReg .x15).ult (VerifyRoute2.mass s)=true := range.trans (by simp [inside])
    by_cases mirrored : x.t.mass/2<m
    · have hside : (VerifyRoute2.halfMass s).ult (s.getReg .x15)=true := side.trans (by simp [mirrored])
      let u:=VerifyRoute2.mirrorResult.res.toState s
      obtain ⟨a,pcU,memU,regsU,halfU,widthU,indexU⟩:=VerifyRoute2.mirror_run s pc room inrange hside nz
      have idxU : u.getReg .x21=BitVec.ofNat 64 (x.t.mass-1-m) := by
        rw [show u.getReg .x21=_ from indexU,rm,massIn,mirrored_word _ _ bound inside]
      have left : (x.t.mass-1-m)≤x.t.mass/2 := by omega
      have proper : (x.t.mass-1-m)<x.t.mass := by omega
      have key9 : u.getReg .x9=s.getReg .x9 := regsU _ (by simp [VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])
      have key28 : u.getReg .x28=s.getReg .x28 := regsU _ (by simp [VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])
      obtain ⟨n,c,t,bn,bc,b,pcT,memT,regsT,value⟩:=VerifyCell2.run u x (x.t.mass-1-m) (rom.mem_eq memU) pcU rid safe header cells
        (key9.trans desc) (key28.trans base) idxU (widthU.trans ww) left
      have stable (r : Reg) (h0 : VerifyRoute2.frame r) (h1 : VerifyCell2.frame r) : t.getReg r=s.getReg r :=
        (regsT r h1).trans (regsU r h0)
      have tot : VerifyReflect2.rowTotal t=x.t.total := by
        change pairNat (t.getReg .x29) (t.getReg .x30)=_
        rw [stable .x29 (by simp [VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]) (by simp [VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]),stable .x30 (by simp [VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]) (by simp [VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])];exact total
      have ord : VerifyReflect2.rawValue t≤VerifyReflect2.rowTotal t := by
        rw [tot];exact Nat.le_trans (Nat.le_of_eq value) (row_raw_le_total x caps spec (x.t.mass-1-m) proper left)
      have bit : (t.getReg .x18).ult (t.getReg .x15)=true := by
        rw [regsT .x18 (by simp [VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]),halfU,stable .x15 (by simp [VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]) (by simp [VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])]
        exact hside
      obtain ⟨d,fin,mfin,res⟩:=VerifyReflect2.reflected_run t pcT bit ord
      refine ⟨8+n+8,8+c+8,_,by omega,by omega,(a.trans b).trans d,fin,?_,?_,?_⟩
      · intro addr; exact (mfin addr).trans ((memT addr).trans (memU addr))
      · intro r hr;exact (reflected_preserves t r hr.2.2).trans (stable r hr.1 hr.2.1)
      · rw [res]
        change VerifyReflect2.rowTotal t-VerifyReflect2.rawValue t=_
        simp only [readHalf,if_neg (Nat.not_le.mpr inside),if_pos mirrored]
        rw [tot]; exact congrArg (x.t.total-·) value
    · have hside : (VerifyRoute2.halfMass s).ult (s.getReg .x15)=false := side.trans (by simp [mirrored])
      let u:=VerifyRoute2.directResult.res.toState s
      obtain ⟨a,pcU,memU,regsU,halfU,widthU,indexU⟩:=VerifyRoute2.direct_run s pc room inrange hside nz
      have idxU : u.getReg .x21=BitVec.ofNat 64 m := by
        rw [show u.getReg .x21=_ from indexU,massIn]
      have left : m≤x.t.mass/2 := by omega
      have proper : m<x.t.mass := by omega
      have key9 : u.getReg .x9=s.getReg .x9 := regsU _ (by simp [VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])
      have key28 : u.getReg .x28=s.getReg .x28 := regsU _ (by simp [VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])
      obtain ⟨n,c,t,bn,bc,b,pcT,memT,regsT,value⟩:=VerifyCell2.run u x m (rom.mem_eq memU) pcU rid safe header cells
        (key9.trans desc) (key28.trans base) idxU (widthU.trans ww) left
      have stable (r : Reg) (h0 : VerifyRoute2.frame r) (h1 : VerifyCell2.frame r) : t.getReg r=s.getReg r :=
        (regsT r h1).trans (regsU r h0)
      have tot : VerifyReflect2.rowTotal t=x.t.total := by
        change pairNat (t.getReg .x29) (t.getReg .x30)=_
        rw [stable .x29 (by simp [VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]) (by simp [VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]),stable .x30 (by simp [VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]) (by simp [VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])];exact total
      have ord : VerifyReflect2.rawValue t≤VerifyReflect2.rowTotal t := by
        rw [tot];exact Nat.le_trans (Nat.le_of_eq value) (row_raw_le_total x caps spec m proper left)
      have bit : (t.getReg .x18).ult (t.getReg .x15)=false := by
        rw [regsT .x18 (by simp [VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]),halfU,stable .x15 (by simp [VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]) (by simp [VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])]
        exact hside
      obtain ⟨d,fin,mfin,res⟩:=VerifyReflect2.direct_run t pcT bit ord
      refine ⟨7+n+4,7+c+4,_,by omega,by omega,(a.trans b).trans d,fin,?_,?_,?_⟩
      · intro addr; exact (mfin addr).trans ((memT addr).trans (memU addr))
      · intro r hr;exact (direct_preserves t r hr.2.2).trans (stable r hr.1 hr.2.1)
      · rw [res]
        change VerifyReflect2.rawValue t=_
        simp only [readHalf,if_neg (Nat.not_le.mpr inside),if_neg mirrored]
        exact value
  · have out : (s.getReg .x15).ult (VerifyRoute2.mass s)=false := range.trans (by simp [inside])
    obtain ⟨a,pcT,memT,regsT,lo,hi⟩:=VerifyRoute2.saturated_run s pc room out
    refine ⟨2,2,_,by decide,by decide,a,pcT,memT,fun r h=>regsT r h.1,?_⟩
    rw [lo,hi,total,readHalf,if_pos (Nat.le_of_not_gt inside)]
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyPrefix2
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifySave
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def code : List (BitVec 32) := [0xf8010113#32,0x06113c23#32,0x06813823#32,0x06913423#32,0x07213023#32,0x05313c23#32,0x05413823#32,0x05513423#32,0x05613023#32,0x03713c23#32,0x03813823#32,0x03913423#32,0x03a13023#32,0x01b13c23#32,0x00d13823#32]
theorem located : CodeAt verifyImage 4128#64 code := ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 8 code (by decide) (by decide +kernel)
shrincs_block save := symRun {noAlias:=true} code 4128#64 16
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
theorem run (s : MachineState) (sp buf : Word) (len : Nat) (p : s.pc = 4128#64)
    (stk : s.getReg .x2=sp+128) (base : OutputBuffer false sp buf len) :
    let t:=save.res.toState s
    Steps verifyImage s 15 15 t ∧ t.pc=4188#64 ∧ t.getReg .x2=sp ∧ (∀ r,r≠.x2→t.getReg r=s.getReg r) ∧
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
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifySave
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyInitialize
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
theorem run (s : MachineState) (p : s.pc = 4128#64) (rom : Loaded false s)
    (l len m count limit : Nat) (sp buf : Word) (layer : l<8) (head : LayerHeader false l len m count limit)
    (small : len≤23) (lower : 2<len) (arg : s.getReg .x10=BitVec.ofNat 64 l)
    (buffer : s.getReg .x13=buf) (stk : s.getReg .x2=sp+128) (area : OutputBuffer false sp buf len)
    (below : sp.toNat+128≤(baseFor false).toNat) :
    ∃ t : MachineState, Steps verifyImage s 52 61 t ∧ t.pc=4388#64 ∧
      VerifyColumnLoop.Start t l 0 m (VerifySearchBranch.rank s) len sp buf ∧ Saved s t sp ∧
      t.getReg .x3=s.getReg .x3 ∧ t.getReg .x4=s.getReg .x4 ∧
      (∀ a,(∀ k,k<128→k%8=0→a≠byteAt sp k)→t.getMem a=s.getMem a) := by
  let u:=VerifySave.save.res.toState s
  obtain ⟨a,pu,spu,ru,saved,bufU,mu⟩:=VerifySave.run s sp buf len p stk area
  have romU : Loaded false u:=rom.stack_preserved sp below mu
  obtain ⟨v,b,pv,mv,rv,lenV⟩:=VerifyLayerLength.run u pu romU l len m count limit layer head ((ru _ (by decide)).trans arg)
  have oldV (r : Reg) (h1 : r≠.x2) (h2 : VerifyLayerLength.frame r) : v.getReg r=s.getReg r := (rv r h2).trans (ru r h1)
  have spV:=(rv .x2 (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame])).trans spu
  let y:=VerifyLayerPrep.prep.res.toState v
  obtain ⟨c,py,my,ry,lenY,route,localRoute,ptr,regLen⟩:=VerifyLayerPrep.run v pv l len sp layer lower small
    ((oldV _ (by decide) (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame])).trans arg) lenV spV (area.stack_at 8 (by decide) (by decide)).1
  have romY : Loaded false y := (romU.mem_eq mv).after_stack_word sp below 8 (by decide) my
  obtain ⟨z,d,pz,mz,rz,val,zero⟩:=VerifyLayerMass.run y py romY l len m count limit layer head ptr
  have before (r : Reg) (h1 : r≠.x2) (h2 : VerifyLayerLength.frame r) (h3 : VerifyLayerPrep.frame r) (h4 : VerifyLayerMass.frame r) :
      z.getReg r=s.getReg r := (rz r h4).trans ((ry r h3).trans (oldV r h1 h2))
  let t:=VerifyLayerBody.body.res.toState z
  obtain ⟨e,pt,mt,rt,dir,cap,link,stop,base⟩:=VerifyLayerBody.run z pz l len layer lower small
    ((before _ (by decide) (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame]) (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame]) (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame])).trans arg) ((rz _ (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame])).trans route) ((rz _ (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame])).trans localRoute) ((rz _ (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame])).trans regLen)
  have full (r : Reg) (h1 : r≠.x2) (h2 : VerifyLayerLength.frame r) (h3 : VerifyLayerPrep.frame r) (h4 : VerifyLayerMass.frame r) (h5 : VerifyLayerBody.frame r) :
      t.getReg r=s.getReg r := (rt r h5).trans (before r h1 h2 h3 h4)
  have fromY (k : Word) : t.getMem k=y.getMem k := (mt k).trans (mz k)
  have fromU (k : Word) (ne : k≠sp+8) : t.getMem k=u.getMem k := (fromY k).trans ((my k ne).trans (mv k))
  have spT : t.getReg .x2=sp := (rt _ (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame])).trans ((rz _ (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame])).trans ((ry _ (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame])).trans spV))
  have valid : VerifyColumnLoop.Start t l 0 m (VerifySearchBranch.rank s) len sp buf := by
    refine ⟨romY.mem_eq fromY,(rt _ (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame])).trans val,?_,link,(rt _ (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame])).trans zero,dir,cap,base,stop,spT,?_,(fromY _).trans lenY⟩
    · unfold VerifySearchBranch.rank
      rw [full .x11 (by decide) (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame]) (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame]) (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame]) (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame]),full .x12 (by decide) (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame]) (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame]) (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame]) (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame])]
    · exact (fromU _ (stackOffset_ne sp 16 8 (by decide) (by decide) (by decide))).trans (bufU.trans buffer)
  refine ⟨t,(((a.trans b).trans c).trans d).trans e,pt,valid,?_,full _ (by decide) (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame]) (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame]) (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame]) (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame]),full _ (by decide) (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame]) (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame]) (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame]) (by simp [VerifyLayerLength.frame,VerifyLayerPrep.frame,VerifyLayerMass.frame,VerifyLayerBody.frame]),?_⟩
  · intro i
    have r:=savedOffset_valid i
    have ne : savedOffset i≠8 := by have hi:=i.isLt;unfold savedOffset;omega
    exact (fromU _ (stackOffset_ne sp _ 8 (by omega) (by decide) ne)).trans (saved i)
  · intro k ne; exact (fromU k (ne 8 (by decide) (by decide))).trans (mu k ne)
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyInitialize
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifySearchEntry
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def frame (r : Reg) := r ≠ .x14 ∧ r ≠ .x20 ∧ r ≠ .x21
def tape : List OpLine := [(4744#64,0xfb29f2e3#32),(4748#64,0x01298733#32),(4752#64,0x00170713#32),(4756#64,0x00175a1b#32),(4760#64,0x41478abb#32),(4764#64,0x080aca63#32)]
theorem located : Located verifyImage tape := by
  intro x hx
  simp only [tape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 162 [0xfb29f2e3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 163 [0x01298733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 164 [0x00170713#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 165 [0x00175a1b#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 166 [0x41478abb#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 167 [0x080aca63#32] (by decide) (by decide +kernel)
private theorem unpack {a : Option (Result × List Guard)} {r : Result} {g : List Guard}
    (hr : a.map Prod.fst=some r) (hg : (a.map Prod.snd).getD []=g) : a=some (r,g) := by
  cases a with
  | none => cases hr
  | some p => obtain ⟨x,y⟩:=p; simp_all
def midWord (s : MachineState) := (BinOp.w .srl).eval (s.getReg .x19+s.getReg .x18+1) 1
def diffWord (s : MachineState) := (BinOp.w .sub).eval (s.getReg .x15) (midWord s)
def advanceTape : List OpLine := [(4744#64,0xfb29f2e3#32),(4748#64,0x01298733#32),(4752#64,0x00170713#32),(4756#64,0x00175a1b#32),(4760#64,0x41478abb#32),(4764#64,0x080aca63#32)]
private theorem advanceLoc : Located verifyImage advanceTape := fun z hz=>located z ((show advanceTape ⊆ tape by decide) hz)
shrincs_block advanceResult := (branchRun {noAlias:=true} 4768#64 advanceTape SymState.init).map Prod.fst
wots_guards advanceGuard := ((branchRun {noAlias:=true} 4768#64 advanceTape SymState.init).map Prod.snd).getD []
theorem advance_run (s : MachineState) (p : s.pc = 4744#64)
    (lo hi : Nat) (le : lo<128) (he : hi<128)
    (left : s.getReg .x19 = BitVec.ofNat 64 lo) (right : s.getReg .x18 = BitVec.ofNat 64 hi)
    (m : Nat) (mass : s.getReg .x15=BitVec.ofNat 64 m) (maxM : m<2048) (bound : hi≤m) (ordered : lo<hi) :
    let t:=advanceResult.res.toState s
    Steps verifyImage s 6 6 t ∧ t.pc=4768#64 ∧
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
    · change (if !(s.getReg .x19).ult (s.getReg .x18) then 4652#64 else 4748#64) = 4748#64
      simp [cmp]
    · change (if (diffWord s).slt (0:Word) then 4912#64 else 4768#64) = 4768#64
      rw [nonneg];rfl
  have st:=(branchRun_sound _ _ s _ _ _ _ _ advanceLoc (unpack advanceResult advanceGuard) (fun o ho=>by change o∈[] at ho;cases ho) g).1
  change Steps verifyImage (SymState.init.toState s 4744#64) 6 6 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,mid,sub⟩
  intro r hr; cases r <;> simp [frame] at hr <;> rfl
def firstTape : List OpLine := [(4748#64,0x01298733#32),(4752#64,0x00170713#32),(4756#64,0x00175a1b#32),(4760#64,0x41478abb#32),(4764#64,0x080aca63#32)]
private theorem firstLoc : Located verifyImage firstTape := fun z hz=>located z ((show firstTape ⊆ tape by decide) hz)
shrincs_block firstResult := (branchRun {noAlias:=true} 4768#64 firstTape SymState.init).map Prod.fst
wots_guards firstGuard := ((branchRun {noAlias:=true} 4768#64 firstTape SymState.init).map Prod.snd).getD []
theorem first_run (s : MachineState) (p : s.pc = 4748#64)
    (lo hi : Nat) (le : lo<128) (he : hi<128)
    (left : s.getReg .x19 = BitVec.ofNat 64 lo) (right : s.getReg .x18 = BitVec.ofNat 64 hi)
    (m : Nat) (mass : s.getReg .x15=BitVec.ofNat 64 m) (maxM : m<2048) (bound : hi≤m) (ordered : lo<hi) :
    let t:=firstResult.res.toState s
    Steps verifyImage s 5 5 t ∧ t.pc=4768#64 ∧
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
    · change (if (diffWord s).slt (0:Word) then 4912#64 else 4768#64) = 4768#64
      rw [nonneg];rfl
  have st:=(branchRun_sound _ _ s _ _ _ _ _ firstLoc (unpack firstResult firstGuard) (fun o ho=>by change o∈[] at ho;cases ho) g).1
  change Steps verifyImage (SymState.init.toState s 4748#64) 5 5 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,mid,sub⟩
  intro r hr; cases r <;> simp [frame] at hr <;> rfl
def closedTape : List OpLine := [(4744#64,0xfb29f2e3#32)]
private theorem closedLoc : Located verifyImage closedTape := fun z hz=>located z ((show closedTape ⊆ tape by decide) hz)
shrincs_block closedResult := (branchRun {noAlias:=true} 4652#64 closedTape SymState.init).map Prod.fst
wots_guards closedGuard := ((branchRun {noAlias:=true} 4652#64 closedTape SymState.init).map Prod.snd).getD []
theorem closed_run (s : MachineState) (p : s.pc = 4744#64)
    (lo hi : Nat) (le : lo<128) (he : hi<128)
    (left : s.getReg .x19 = BitVec.ofNat 64 lo) (right : s.getReg .x18 = BitVec.ofNat 64 hi)
    (ordered : hi≤lo) :
    let t:=closedResult.res.toState s
    Steps verifyImage s 1 1 t ∧ t.pc=4652#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,t.getReg r=s.getReg r) := by
  have cmp : (s.getReg .x19).ult (s.getReg .x18)=false := by
    rw [left,right,word_ult_small _ _ (by omega) (by omega)];simp [show ¬ lo<hi by omega]
  have g : GuardsHold s closedGuard.val := by
    intro x hx
    simp only [closedGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · change (if !(s.getReg .x19).ult (s.getReg .x18) then 4652#64 else 4748#64) = 4652#64
      simp [cmp]
  have st:=(branchRun_sound _ _ s _ _ _ _ _ closedLoc (unpack closedResult closedGuard) (fun o ho=>by change o∈[] at ho;cases ho) g).1
  change Steps verifyImage (SymState.init.toState s 4744#64) 1 1 _ at st
  rw [←p,SymState.init_toState] at st
  exact ⟨st,rfl,fun _=>rfl,fun r=>by cases r <;> rfl⟩
#print axioms advance_run
#print axioms first_run
#print axioms closed_run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifySearchEntry
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifySearchStep
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def frame (r : Reg) := VerifySearchEntry.frame r ∧ VerifyPrefix1.frame r ∧ VerifySearchBranch.preserved r
def nextLo (m lo hi rank : Nat) (caps : List Nat) :=
  let mid:=(lo+hi+1)/2
  if weightBefore (fun i=>ways caps (m-i)) mid≤rank then mid else lo
def nextHi (m lo hi rank : Nat) (caps : List Nat) :=
  let mid:=(lo+hi+1)/2
  if weightBefore (fun i=>ways caps (m-i)) mid≤rank then hi else mid-1

theorem run (s : MachineState) (x : Desc) (m lo hi rank : Nat) (caps : List Nat)
    (pc : s.pc = 4744#64 ∨ s.pc = 4748#64) (rom : Loaded false s)
    (rid : x.id<124) (safe : SafeDesc x) (header : Header false x) (cells : Cells false x) (spec : x.t.Spec caps)
    (desc : s.getReg .x9=dataAddr false (rowAddr false x.id)) (base : s.getReg .x28=baseFor false)
    (mass : s.getReg .x15=BitVec.ofNat 64 m) (small : m<2048) (total : pairNat (s.getReg .x29) (s.getReg .x30)=x.t.total)
    (top : VerifySearchBranch.top s=x.t.before (m+1)) (rr : VerifySearchBranch.rank s=rank)
    (lowIn : s.getReg .x19=BitVec.ofNat 64 lo) (highIn : s.getReg .x18=BitVec.ofNat 64 hi)
    (lt : lo<hi) (cap : hi<128) (limit : hi≤m) :
    ∃ (n c : Nat) (t : MachineState), n≤101 ∧ c≤104 ∧ Steps verifyImage s n c t ∧ t.pc=4744#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x19=BitVec.ofNat 64 (nextLo m lo hi rank caps) ∧ t.getReg .x18=BitVec.ofNat 64 (nextHi m lo hi rank caps) := by
  let mid:=(lo+hi+1)/2
  have hm : 0<mid ∧ mid≤hi := by dsimp [mid];omega
  obtain ⟨e,u,he,a,pu,mu,ru,um,ud⟩ :
      ∃ (e : Nat) (u : MachineState), e≤6 ∧ Steps verifyImage s e e u ∧ u.pc=4768#64 ∧
        (∀ k,u.getMem k=s.getMem k) ∧ (∀ r,VerifySearchEntry.frame r→u.getReg r=s.getReg r) ∧
        u.getReg .x20=BitVec.ofNat 64 mid ∧ u.getReg .x21=BitVec.ofNat 64 (m-mid) := by
    rcases pc with pc|pc
    · exact ⟨6,_,by decide,VerifySearchEntry.advance_run s pc lo hi (by omega) cap lowIn highIn m mass small limit lt⟩
    · exact ⟨5,_,by decide,VerifySearchEntry.first_run s pc lo hi (by omega) cap lowIn highIn m mass small limit lt⟩
  have tu : pairNat (u.getReg .x29) (u.getReg .x30)=x.t.total := by
    rw [ru _ (by simp [VerifySearchEntry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]),ru .x30 (by simp [VerifySearchEntry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])];exact total
  obtain ⟨n,c,v,bn,bc,b,pv,mv,rv,value⟩:=VerifyPrefix1.run u x (m-mid) caps pu (rom.mem_eq mu) rid safe header cells spec
    ((ru _ (by simp [VerifySearchEntry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])).trans desc) ((ru _ (by simp [VerifySearchEntry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])).trans base) ud (by omega) tu
  have stable (r : Reg) (h0 : VerifySearchEntry.frame r) (h1 : VerifyPrefix1.frame r) : v.getReg r=s.getReg r :=
    (rv r h1).trans (ru r h0)
  have vt : VerifySearchBranch.top v=x.t.before (m+1) := by
    unfold VerifySearchBranch.top;rw [stable .x31 (by simp [VerifySearchEntry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]) (by simp [VerifySearchEntry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]),stable .x8 (by simp [VerifySearchEntry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]) (by simp [VerifySearchEntry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])];exact top
  have vr : VerifySearchBranch.rank v=rank := by
    unfold VerifySearchBranch.rank;rw [stable .x11 (by simp [VerifySearchEntry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]) (by simp [VerifySearchEntry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]),stable .x12 (by simp [VerifySearchEntry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]) (by simp [VerifySearchEntry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])];exact rr
  have val : VerifySearchBranch.prefixValue v=x.t.before (m-mid+1) := value
  have vn : (v.getReg .x20).toNat=mid := by
    rw [rv _ (by simp [VerifySearchEntry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]),um,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ord : VerifySearchBranch.prefixValue v≤VerifySearchBranch.top v := by
    rw [val,vt,spec.beforeEq,spec.beforeEq];exact monotone_prefix _ (by omega)
  obtain ⟨k,t,hk,d,pt,mt,rt,ql,qr⟩:=VerifySearchBranch.run v pv ord (by omega) (by omega)
  have price : VerifySearchBranch.top v-VerifySearchBranch.prefixValue v=weightBefore (fun i=>ways caps (m-i)) mid := by
    rw [vt,val,spec.beforeEq,spec.beforeEq,show m-mid+1=m+1-mid by omega]
    exact reversed_left _ _ _ (by omega)
  rw [price,vr,vn,stable .x19 (by simp [VerifySearchEntry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]) (by simp [VerifySearchEntry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]),lowIn,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at ql
  rw [price,vr,vn,stable .x18 (by simp [VerifySearchEntry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]) (by simp [VerifySearchEntry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]),highIn,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at qr
  have wordEq (a : Word) (b : Nat) (h : a.toNat=b) : a=BitVec.ofNat 64 b := by
    apply BitVec.eq_of_toNat_eq;rw [←h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt a.isLt]
  refine ⟨e+n+k,e+c+k,t,by omega,by omega,(a.trans b).trans d,pt,fun j=>(mt j).trans ((mv j).trans (mu j)),?_,wordEq _ _ ql,wordEq _ _ qr⟩
  intro r hr
  exact (rt r hr.2.2).trans (stable r hr.1 hr.2.1)
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifySearchStep
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifySearchLoop
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
open VerifySearchStep (nextLo nextHi)
structure ReadState (s : MachineState) (x : Desc) (m rank : Nat) : Prop where
  rom : Loaded false s
  descriptor : s.getReg .x9=dataAddr false (rowAddr false x.id)
  base : s.getReg .x28=baseFor false
  mass : s.getReg .x15=BitVec.ofNat 64 m
  total : pairNat (s.getReg .x29) (s.getReg .x30)=x.t.total
  top : VerifySearchBranch.top s=x.t.before (m+1)
  input : VerifySearchBranch.rank s=rank

theorem ReadState.transfer {s t : MachineState} {x : Desc} {m rank : Nat} (h : ReadState s x m rank)
    (mem : ∀ a,t.getMem a=s.getMem a) (regs : ∀ r,VerifySearchStep.frame r→t.getReg r=s.getReg r) : ReadState t x m rank := by
  refine ⟨h.rom.mem_eq mem,(regs _ (by simp [VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])).trans h.descriptor,(regs _ (by simp [VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])).trans h.base,
    (regs _ (by simp [VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])).trans h.mass,?_,?_,?_⟩
  · rw [regs .x29 (by simp [VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]),regs .x30 (by simp [VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])];exact h.total
  · unfold VerifySearchBranch.top;rw [regs .x31 (by simp [VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]),regs .x8 (by simp [VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])];exact h.top
  · unfold VerifySearchBranch.rank;rw [regs .x11 (by simp [VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]),regs .x12 (by simp [VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])];exact h.input

abbrev ReadPC (s : MachineState) (lo hi : Nat) := s.pc = 4744#64 ∨ (s.pc = 4748#64 ∧ lo<hi)
def Finished (s : MachineState) (fuel lo hi m rank : Nat) (caps : List Nat) : Prop :=
  ∃ (n c : Nat) (t : MachineState), n≤101*fuel+1 ∧ c≤104*fuel+1 ∧ Steps verifyImage s n c t ∧ t.pc=4652#64 ∧
    (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,VerifySearchStep.frame r→t.getReg r=s.getReg r) ∧
    t.getReg .x19=BitVec.ofNat 64 (search (weightBefore (fun i=>ways caps (m-i))) rank fuel lo hi)

private theorem closed (s : MachineState) (fuel lo hi m rank : Nat) (caps : List Nat)
    (pc : ReadPC s lo hi) (closed : ¬lo<hi) (ord : lo≤hi) (cap : hi<128)
    (l : s.getReg .x19=BitVec.ofNat 64 lo) (h : s.getReg .x18=BitVec.ofNat 64 hi) : Finished s fuel lo hi m rank caps := by
  have p := pc.elim id fun z=>False.elim (closed z.2)
  obtain ⟨st,pt,mem,regs⟩:=VerifySearchEntry.closed_run s p lo hi (by omega) cap l h (by omega)
  have he : search (weightBefore (fun i=>ways caps (m-i))) rank fuel lo hi=lo := by
    cases fuel <;> simp [search,closed]
  exact ⟨1,1,_,by omega,by omega,st,pt,mem,fun r _=>regs r,((regs .x19).trans l).trans (congrArg (BitVec.ofNat 64) he.symm)⟩

/-- All input ranks, live memory and register values; once the interval is a singleton,
    the real branch exits before making another access to the count table. -/
theorem run (x : Desc) (m rank : Nat) (caps : List Nat) (rid : x.id<124) (safe : SafeDesc x)
    (header : Header false x) (cells : Cells false x) (spec : x.t.Spec caps) (small : m<2048)
    (fuel : Nat) (s : MachineState) (lo hi : Nat) (pc : ReadPC s lo hi) (state : ReadState s x m rank)
    (l : s.getReg .x19=BitVec.ofNat 64 lo) (h : s.getReg .x18=BitVec.ofNat 64 hi)
    (ord : lo≤hi) (cap : hi<128) (limit : hi≤m) (width : hi-lo<2^fuel) : Finished s fuel lo hi m rank caps := by
  induction fuel generalizing s lo hi with
  | zero =>
    apply closed s 0 lo hi m rank caps pc _ ord cap l h
    simp only [Nat.pow_zero] at width;omega
  | succ k ih =>
    by_cases openInterval : lo<hi
    · obtain ⟨n,c,u,bn,bc,a,pu,mu,ru,lu,hu⟩:=VerifySearchStep.run s x m lo hi rank caps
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
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifySearchLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyColumnEnd
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def frame (r : Reg) := VerifyDigitStore.frame r ∧ VerifyPrefix2.frame r ∧ VerifyRerank.frame r
theorem run (s : MachineState) (x : Desc) (m rank digit : Nat) (caps : List Nat)
    (pc : s.pc = 4652#64) (state : VerifySearchLoop.ReadState s x m rank) (sm : m<2048)
    (rid : x.id<124) (safe : SafeDesc x) (header : Header false x) (cells : Cells false x) (spec : x.t.Spec caps)
    (dig : s.getReg .x19=BitVec.ofNat 64 digit) (bound : digit≤m)
    (lower : weightBefore (fun i=>ways caps (m-i)) digit ≤ rank)
    (stk : accessValid (s.getReg .x2+16) 8=true) (out : accessValid (VerifyDigitStore.dest s) 1=true)
    (below : (VerifyDigitStore.dest s).toNat<(baseFor false).toNat) :
    ∃ (n c : Nat) (t : MachineState), n≤100 ∧ c≤103 ∧ Steps verifyImage s n c t ∧
      t.pc=(if s.getReg .x16+1=s.getReg .x13 then 5144#64 else 4388#64) ∧
      (∀ a,a≠alignToDword (VerifyDigitStore.dest s)→t.getMem a=s.getMem a) ∧
      (∀ a,a≠VerifyDigitStore.dest s→t.getByte a=s.getByte a) ∧ t.getByte (VerifyDigitStore.dest s)=BitVec.ofNat 8 digit ∧
      (∀ r,frame r→t.getReg r=s.getReg r) ∧ t.getReg .x15=BitVec.ofNat 64 (m-digit) ∧
      t.getReg .x16=s.getReg .x16+1 ∧ VerifyRerank.input t=rank-weightBefore (fun i=>ways caps (m-i)) digit := by
  obtain ⟨u,a,pu,mu,bu,val,ru,um⟩:=VerifyDigitStore.run s m digit pc stk out state.mass dig bound sm
  have romU : Loaded false u := by
    intro i hi
    have ne : baseFor false+BitVec.ofNat 64 i≠VerifyDigitStore.dest s := by
      intro eq;have z:=congrArg BitVec.toNat eq;rw [addrValue _ _ (by omega)] at z;omega
    rw [bu _ ne];exact state.rom i hi
  have ut : pairNat (u.getReg .x29) (u.getReg .x30)=x.t.total := by
    rw [ru .x29 (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]),ru .x30 (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])];exact state.total
  obtain ⟨n,c,v,bn,bc,b,pv,mv,rv,value⟩:=VerifyPrefix2.run u x (m-digit) caps pu romU rid safe header cells spec
    ((ru _ (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])).trans state.descriptor) ((ru _ (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])).trans state.base) um (by omega) ut
  have stable (r : Reg) (h0 : VerifyDigitStore.frame r) (h1 : VerifyPrefix2.frame r) : v.getReg r=s.getReg r :=
    (rv r h1).trans (ru r h0)
  have vt : VerifyRerank.top v=x.t.before (m+1) := by
    unfold VerifyRerank.top;rw [stable .x31 (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]) (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]),stable .x8 (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]) (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])];exact state.top
  have vr : VerifyRerank.input v=rank := by
    unfold VerifyRerank.input;rw [stable .x11 (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]) (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]),stable .x12 (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]) (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])];exact state.input
  have vv : VerifyRerank.remPrefix v=x.t.before (m-digit+1) := value
  have order : VerifyRerank.remPrefix v≤VerifyRerank.top v := by
    rw [vv,vt,spec.beforeEq,spec.beforeEq];exact monotone_prefix _ (by omega)
  have price : VerifyRerank.top v-VerifyRerank.remPrefix v=weightBefore (fun i=>ways caps (m-i)) digit := by
    rw [vt,vv,spec.beforeEq,spec.beforeEq,show m-digit+1=m+1-digit by omega];exact reversed_left _ _ _ (by omega)
  have inside : VerifyRerank.top v-VerifyRerank.remPrefix v ≤ VerifyRerank.input v := by rw [vr,price];exact lower
  have select : (v.getReg .x16+1=s.getReg .x13) ↔ (s.getReg .x16+1=s.getReg .x13) := by
    rw [stable .x16 (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]) (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])]
  have ⟨t,d,pt,mt,rt,incr,remn⟩ :
      ∃ (t : MachineState), Steps verifyImage v 10 10 t ∧ t.pc=(if s.getReg .x16+1=s.getReg .x13 then 5144#64 else 4388#64) ∧
        (∀ k,t.getMem k=v.getMem k) ∧ (∀ r,VerifyRerank.frame r→t.getReg r=v.getReg r) ∧
        t.getReg .x16=v.getReg .x16+1 ∧ VerifyRerank.input t=VerifyRerank.input v-(VerifyRerank.top v-VerifyRerank.remPrefix v) := by
    by_cases next : s.getReg .x16+1=s.getReg .x13
    · rw [if_pos next]
      exact ⟨_,VerifyRerank.last_run v pv (by rw [stable .x13 (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]) (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])];exact select.mpr next) order inside⟩
    · rw [if_neg next]
      exact ⟨_,VerifyRerank.advance_run v pv (by rw [stable .x13 (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]) (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])];exact fun h=>next (select.mp h)) order inside⟩
  have byte (k : Word) : t.getByte k=u.getByte k := by simp only [MachineState.getByte,mt,mv]
  refine ⟨5+n+10,5+c+10,t,by omega,by omega,(a.trans b).trans d,pt,fun k ne=>(mt k).trans ((mv k).trans (mu k ne)),
    fun k ne=>(byte k).trans (bu k ne),(byte _).trans val,?_,(rt .x15 (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])).trans ((rv .x15 (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])).trans um),?_,?_⟩
  · intro r hr;exact (rt r hr.2.2).trans (stable r hr.1 hr.2.1)
  · rw [incr,stable .x16 (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]) (by simp [VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])]
  · rw [remn,vr,price]
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyColumnEnd
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyDigitSearch
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
private theorem preserve (r : Reg) (h : VerifySearchStep.frame r) : VerifyCapLoad.frame r ∧ VerifyCapSelect.frame r := by
  cases r <;> simp [VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame,VerifyCapLoad.frame,VerifyCapSelect.frame] at h ⊢
theorem run (s : MachineState) (x : Desc) (m rank cap l j : Nat) (caps : List Nat) (p : s.pc = 4624#64)
    (state : VerifySearchLoop.ReadState s x m rank) (layer : l<8) (column : j<23)
    (link : Linked false l j cap x) (sc : cap<128) (rid : x.id<124) (safe : SafeDesc x)
    (header : Header false x) (cells : Cells false x) (spec : x.t.Spec caps) (sm : m<2048)
    (base : s.getReg .x7=dataAddr false (VerifyCapLoad.capOffset l 0)) (index : s.getReg .x16=BitVec.ofNat 64 j) :
    ∃ (n c : Nat) (t : MachineState), n≤715 ∧ c≤736 ∧ Steps verifyImage s n c t ∧ t.pc=4652#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,VerifySearchStep.frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x19=BitVec.ofNat 64 (search (weightBefore (fun i=>ways caps (m-i))) rank 7 0 (min cap m)) := by
  obtain ⟨u,a,pu,mu,ru,cval⟩:=VerifyCapLoad.run s x l j cap p state.rom layer column link sc base index
  obtain ⟨k,v,bk,b,pv,mv,rv,lo,hi⟩:=VerifyCapSelect.run u m cap pu sm sc ((ru _ (by simp [VerifyCapLoad.frame])).trans state.mass) cval
  have mem (j : Word) : v.getMem j=s.getMem j := (mv j).trans (mu j)
  have regs (r : Reg) (h : VerifySearchStep.frame r) : v.getReg r=s.getReg r :=
    (rv r (preserve r h).2).trans (ru r (preserve r h).1)
  by_cases zero : min cap m=0
  · have ans : search (weightBefore (fun i=>ways caps (m-i))) rank 7 0 (min cap m)=0 := by
      rw [zero];rfl
    refine ⟨3+k,3+k,v,by omega,by omega,a.trans b,?_,mem,regs,?_⟩
    · simpa only [if_pos zero] using pv
    · rw [ans];exact lo
  · have openPC : VerifySearchLoop.ReadPC v 0 (min cap m) := Or.inr ⟨by simpa only [if_neg zero] using pv,by omega⟩
    obtain ⟨n,c,t,bn,bc,d,pt,mt,rt,digit⟩:=VerifySearchLoop.run x m rank caps rid safe header cells spec sm
      7 v 0 (min cap m) openPC (state.transfer mem regs) lo hi (Nat.zero_le _) (by omega) (by omega) (by omega)
    refine ⟨3+k+n,3+k+c,t,by omega,by omega,(a.trans b).trans d,pt,fun j=>(mt j).trans (mem j),?_,digit⟩
    exact fun r h=>(rt r h).trans (regs r h)
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyDigitSearch
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyColumnSearch
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def frame (r : Reg) := VerifyColumnHead.frame r ∧ VerifyPrefix0.frame r ∧ VerifySearchStep.frame r
theorem run (s : MachineState) (m rank cap l j : Nat) (caps : List Nat) (col : LiveColumn false l j cap caps)
    (pc : s.pc = 4388#64) (rom : Loaded false s) (layer : l<8) (column : j<23)
    (sm : m<2048) (mass : s.getReg .x15=BitVec.ofNat 64 m) (rankIn : VerifySearchBranch.rank s=rank)
    (linkBase : s.getReg .x10=dataAddr false (VerifyColumnHead.linkAddress l 0)) (index : s.getReg .x16=BitVec.ofNat 64 j)
    (dir : s.getReg .x6=dataAddr false (offsetsFor false).desc)
    (capBase : s.getReg .x7=dataAddr false (VerifyCapLoad.capOffset l 0)) (base : s.getReg .x28=baseFor false) :
    ∃ (n c : Nat) (t : MachineState), n≤809 ∧ c≤836 ∧ Steps verifyImage s n c t ∧ t.pc=4652#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      VerifySearchLoop.ReadState t col.row m rank ∧
      t.getReg .x19=BitVec.ofNat 64 (search (weightBefore (fun i=>ways caps (m-i))) rank 7 0 (min cap m)) := by
  let x:=col.row
  obtain ⟨u,a,pu,mu,ru,ud,ut⟩:=VerifyColumnHead.run s x m l j cap pc rom layer column col.linked col.rid col.header sm mass linkBase index dir
  obtain ⟨e,f,v,be,bf,b,pv,mv,rv,value⟩:=VerifyPrefix0.run u x m caps pu (rom.mem_eq mu) col.rid col.safe col.header col.cells col.spec
    ud ((ru _ (by simp [VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])).trans base) ((ru _ (by simp [VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])).trans mass) sm ut
  have mem (k : Word) : v.getMem k=s.getMem k := (mv k).trans (mu k)
  have regs (r : Reg) (h0 : VerifyColumnHead.frame r) (h1 : VerifyPrefix0.frame r) : v.getReg r=s.getReg r :=
    (rv r h1).trans (ru r h0)
  have state : VerifySearchLoop.ReadState v x m rank := by
    refine ⟨rom.mem_eq mem,(rv _ (by simp [VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])).trans ud,(regs _ (by simp [VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]) (by simp [VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])).trans base,(regs _ (by simp [VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]) (by simp [VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])).trans mass,?_,value,?_⟩
    · rw [rv .x29 (by simp [VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]),rv .x30 (by simp [VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])];exact ut
    · unfold VerifySearchBranch.rank;rw [regs .x11 (by simp [VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]) (by simp [VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]),regs .x12 (by simp [VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]) (by simp [VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])];exact rankIn
  obtain ⟨n,c,t,bn,bc,d,pt,mt,rt,dig⟩:=VerifyDigitSearch.run v x m rank cap l j caps pv state layer column col.linked col.capBound
    col.rid col.safe col.header col.cells col.spec sm ((regs _ (by simp [VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]) (by simp [VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])).trans capBase) ((regs _ (by simp [VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame]) (by simp [VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame])).trans index)
  refine ⟨9+e+n,12+f+c,t,by omega,by omega,(a.trans b).trans d,pt,fun k=>(mt k).trans (mem k),?_,state.transfer mt rt,dig⟩
  exact fun r h=>(rt r h.2.2).trans (regs r h.1 h.2.1)
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyColumnSearch
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyColumnRun
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def frame (r : Reg) := VerifyColumnSearch.frame r ∧ VerifyColumnEnd.frame r
def digit (m rank cap : Nat) (tail : List Nat) := search (weightBefore (fun i=>ways tail (m-i))) rank 7 0 (min cap m)
def newRank (m rank cap : Nat) (tail : List Nat) := rank-weightBefore (fun i=>ways tail (m-i)) (digit m rank cap tail)
theorem run (s : MachineState) (m rank cap l j : Nat) (tail : List Nat) (col : LiveColumn false l j cap tail)
    (pc : s.pc = 4388#64) (rom : Loaded false s) (layer : l<8) (column : j<23)
    (sm : m<2048) (mass : s.getReg .x15=BitVec.ofNat 64 m) (rankIn : VerifySearchBranch.rank s=rank)
    (linkBase : s.getReg .x10=dataAddr false (VerifyColumnHead.linkAddress l 0)) (index : s.getReg .x16=BitVec.ofNat 64 j)
    (dir : s.getReg .x6=dataAddr false (offsetsFor false).desc)
    (capBase : s.getReg .x7=dataAddr false (VerifyCapLoad.capOffset l 0)) (base : s.getReg .x28=baseFor false)
    (inside : rank<ways (cap::tail) m) (stk : accessValid (s.getReg .x2+16) 8=true)
    (out : accessValid (VerifyDigitStore.dest s) 1=true) (below : (VerifyDigitStore.dest s).toNat<(baseFor false).toNat) :
    let d:=digit m rank cap tail
    ∃ (n c : Nat) (t : MachineState), n≤909 ∧ c≤939 ∧ Steps verifyImage s n c t ∧
      t.pc=(if s.getReg .x16+1=s.getReg .x13 then 5144#64 else 4388#64) ∧
      (∀ a,a≠alignToDword (VerifyDigitStore.dest s)→t.getMem a=s.getMem a) ∧
      (∀ a,a≠VerifyDigitStore.dest s→t.getByte a=s.getByte a) ∧ t.getByte (VerifyDigitStore.dest s)=BitVec.ofNat 8 d ∧
      (∀ r,frame r→t.getReg r=s.getReg r) ∧ t.getReg .x15=BitVec.ofNat 64 (m-d) ∧ t.getReg .x16=BitVec.ofNat 64 (j+1) ∧
      VerifyRerank.input t=newRank m rank cap tail ∧ newRank m rank cap tail<ways tail (m-d) := by
  let d:=digit m rank cap tail
  let p:=weightBefore (fun i=>ways tail (m-i))
  have top : rank<p (min cap m+1) := inside
  have capacity:=col.capBound
  obtain ⟨_,bound,lower,upper⟩:=search_interval p rank 7 0 (min cap m) (Nat.zero_le _) (by omega) (Nat.zero_le _) top
  change d≤min cap m at bound
  change p d≤rank at lower
  change rank<p d+ways tail (m-d) at upper
  obtain ⟨n,c,u,bn,bc,a,pu,mu,ru,state,dig⟩:=VerifyColumnSearch.run s m rank cap l j tail col pc rom layer column sm mass rankIn linkBase index dir capBase base
  have dst : VerifyDigitStore.dest u=VerifyDigitStore.dest s := by unfold VerifyDigitStore.dest;rw [mu,ru .x2 (by simp [VerifyColumnSearch.frame,VerifyColumnEnd.frame,VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]),ru .x16 (by simp [VerifyColumnSearch.frame,VerifyColumnEnd.frame,VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])]
  have sp := ru .x2 (by simp [VerifyColumnSearch.frame,VerifyColumnEnd.frame,VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])
  obtain ⟨k,q,t,bk,bq,b,pt,mt,bt,value,rt,newm,incr,remn⟩:=VerifyColumnEnd.run u col.row m rank d tail pu state sm col.rid col.safe col.header col.cells col.spec dig
    (by omega) lower (by rw [sp];exact stk) (by rw [dst];exact out) (by rw [dst];exact below)
  rw [dst] at mt bt value
  rw [ru .x16 (by simp [VerifyColumnSearch.frame,VerifyColumnEnd.frame,VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]),ru .x13 (by simp [VerifyColumnSearch.frame,VerifyColumnEnd.frame,VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])] at pt
  have nu : (BitVec.ofNat 64 j)+(1:Word)=BitVec.ofNat 64 (j+1) := (BitVec.ofNat_add ..).symm
  have bu (h : Word) : u.getByte h=s.getByte h := by simp only [MachineState.getByte,mu]
  refine ⟨n+k,c+q,t,by omega,by omega,a.trans b,pt,fun z ne=>(mt z ne).trans (mu z),fun z ne=>(bt z ne).trans (bu z),
    value,fun r h=>(rt r h.2).trans (ru r h.1),newm,?_,remn,?_⟩
  · rw [incr,ru .x16 (by simp [VerifyColumnSearch.frame,VerifyColumnEnd.frame,VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyDigitStore.frame,VerifyRerank.frame,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]),index,nu]
  · change rank-p d<ways tail (m-d);omega
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyColumnRun
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyColumnLoop
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def NextPc (cs : List Nat) : Word := if cs.length=1 then 5144#64 else 4388#64
def Finish (s : MachineState) (buf : Word) (j : Nat) (ds : List Nat) : Prop :=
  ∃ (n c : Nat) (t : MachineState), n≤909*ds.length ∧ c≤939*ds.length ∧ Steps verifyImage s n c t ∧ t.pc=5160#64 ∧
    (∀ a,FrameOutside alignToDword buf j ds.length a→t.getMem a=s.getMem a) ∧
    (∀ a,FrameOutside id buf j ds.length a→t.getByte a=s.getByte a) ∧
    (∀ i, i<ds.length→t.getByte (byteAt buf (j+i))=BitVec.ofNat 8 (ds.getD i 0)) ∧
    t.getReg .x2=s.getReg .x2 ∧ t.getReg .x3=s.getReg .x3 ∧ t.getReg .x4=s.getReg .x4

theorem run (l len : Nat) (sp buf : Word) (layer : l<8) (size : len≤23) (room : OutputBuffer false sp buf len)
    (cs : List Nat) (j m rank : Nat) (s : MachineState)
    (live : LiveColumns false l j cs) (nonempty : cs≠[]) (length : j+cs.length=len)
    (inside : rank<ways cs m) (small : m<2048) (pc : s.pc=NextPc cs) (h : Start s l j m rank len sp buf) :
    Finish s buf j (unrank 7 cs m rank) := by
  induction cs generalizing j m rank s with
  | nil => exact False.elim (nonempty rfl)
  | cons cap tail ih =>
    obtain ⟨⟨col⟩,rest⟩:=live
    have daddr : VerifyDigitStore.dest s=byteAt buf j := by unfold VerifyDigitStore.dest;rw [h.stack,h.target,h.index]
    have bounds : j<len ∧ j<23 := by simp only [List.length_cons] at length;omega
    have s8 : accessValid (s.getReg .x2+8) 8=true := by rw [h.stack];exact (room.stack_at 8 (by decide) (by decide)).1
    have s16 : accessValid (s.getReg .x2+16) 8=true := by rw [h.stack];exact (room.stack_at 16 (by decide) (by decide)).1
    have dst:=room.valid_byte j bounds.1
    cases tail with
    | nil =>
      have jl : j+1=len := length
      have result:=(single_digit m rank cap col.capBound inside).1
      rw [result]
      obtain ⟨t,a,pt,mt,bt,w,rt⟩:=VerifyLastStore.run s (by simpa [NextPc] using pc) buf j m (by rw [h.stack,h.target])
        (by rw [h.stack,h.length,jl]) h.mass small bounds.2 s8 s16 dst.1
      refine ⟨4,4,t,by change 4≤909;decide,by change 4≤939;decide,a,pt,?_,?_,?_,rt .x2 (by simp [VerifyColumnRun.frame,VerifyColumnSearch.frame,VerifyColumnEnd.frame,VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyDigitStore.frame,VerifyRerank.frame,VerifyLastStore.frame,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]),rt .x3 (by simp [VerifyColumnRun.frame,VerifyColumnSearch.frame,VerifyColumnEnd.frame,VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyDigitStore.frame,VerifyRerank.frame,VerifyLastStore.frame,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]),rt .x4 (by simp [VerifyColumnRun.frame,VerifyColumnSearch.frame,VerifyColumnEnd.frame,VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyDigitStore.frame,VerifyRerank.frame,VerifyLastStore.frame,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])⟩
      · intro k ne;exact mt k (ne j (by omega) (by simp))
      · intro k ne;exact bt k (ne j (by omega) (by simp))
      · intro i hi;simp only [List.length_cons,List.length_nil] at hi
        have ei : i=0 := by omega
        subst i;exact w
    | cons next tail =>
      let remaining:=next::tail
      let d:=VerifyColumnRun.digit m rank cap remaining
      let r:=VerifyColumnRun.newRank m rank cap remaining
      have ns : remaining.length>0 := by simp [remaining]
      have jl : j+1+remaining.length=len := by simpa [remaining,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using length
      obtain ⟨n,c,u,bn,bc,a,pu,mu,bu,val,ru,um,ui,ur,good⟩:=VerifyColumnRun.run s m rank cap l j remaining col
        (by simpa [NextPc] using pc) h.rom layer bounds.2 small h.mass h.rankIn h.linkBase h.index h.dir h.capBase h.base inside s16
        (by rw [daddr];exact dst.1) (by rw [daddr];exact dst.2)
      rw [daddr] at mu bu val
      have st : Start u l (j+1) (m-d) r len sp buf := by
        refine ⟨?_,um,ur,(ru _ (by simp [VerifyColumnRun.frame,VerifyColumnSearch.frame,VerifyColumnEnd.frame,VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyDigitStore.frame,VerifyRerank.frame,VerifyLastStore.frame,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])).trans h.linkBase,ui,(ru _ (by simp [VerifyColumnRun.frame,VerifyColumnSearch.frame,VerifyColumnEnd.frame,VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyDigitStore.frame,VerifyRerank.frame,VerifyLastStore.frame,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])).trans h.dir,(ru _ (by simp [VerifyColumnRun.frame,VerifyColumnSearch.frame,VerifyColumnEnd.frame,VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyDigitStore.frame,VerifyRerank.frame,VerifyLastStore.frame,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])).trans h.capBase,
          (ru _ (by simp [VerifyColumnRun.frame,VerifyColumnSearch.frame,VerifyColumnEnd.frame,VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyDigitStore.frame,VerifyRerank.frame,VerifyLastStore.frame,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])).trans h.base,(ru _ (by simp [VerifyColumnRun.frame,VerifyColumnSearch.frame,VerifyColumnEnd.frame,VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyDigitStore.frame,VerifyRerank.frame,VerifyLastStore.frame,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])).trans h.endIndex,(ru _ (by simp [VerifyColumnRun.frame,VerifyColumnSearch.frame,VerifyColumnEnd.frame,VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyDigitStore.frame,VerifyRerank.frame,VerifyLastStore.frame,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])).trans h.stack,?_,?_⟩
        · intro i hi;rw [bu]
          · exact h.rom i hi
          · intro eq;have z:=congrArg BitVec.toNat eq;rw [addrValue _ _ (by omega)] at z;omega
        · exact (mu _ ((room.stack_at 16 (by decide) (by decide)).2 j bounds.1)).trans h.target
        · exact (mu _ ((room.stack_at 8 (by decide) (by decide)).2 j bounds.1)).trans h.length
      have nextPc : u.pc=NextPc remaining := by
        rw [pu,h.index,h.endIndex,show BitVec.ofNat 64 j+(1:Word)=BitVec.ofNat 64 (j+1) from (BitVec.ofNat_add ..).symm]
        have eq : BitVec.ofNat 64 (j+1)=BitVec.ofNat 64 (len-1) ↔ remaining.length=1 := by
          constructor
          · intro e;have a:=congrArg BitVec.toNat e;change (j+1)%(2^64)=(len-1)%(2^64) at a;omega
          · intro e;have a : j+1=len-1 := by omega
            rw [a]
        simp only [eq,NextPc]
      obtain ⟨p,q,t,bp,bq,b,pt,mt,bt,w,spc,g3,g4⟩:=ih (j+1) (m-d) r u rest (by simp [remaining]) jl good (by omega) nextPc st
      let ds:=unrank 7 remaining (m-d) r
      change Finish s buf j (d::ds)
      refine ⟨n+p,c+q,t,?_,?_,a.trans b,pt,?_,?_,?_,spc.trans (ru _ (by simp [VerifyColumnRun.frame,VerifyColumnSearch.frame,VerifyColumnEnd.frame,VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyDigitStore.frame,VerifyRerank.frame,VerifyLastStore.frame,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])),g3.trans (ru _ (by simp [VerifyColumnRun.frame,VerifyColumnSearch.frame,VerifyColumnEnd.frame,VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyDigitStore.frame,VerifyRerank.frame,VerifyLastStore.frame,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame])),g4.trans (ru _ (by simp [VerifyColumnRun.frame,VerifyColumnSearch.frame,VerifyColumnEnd.frame,VerifyColumnHead.frame,VerifySearchStep.frame,VerifySearchEntry.frame,VerifySearchBranch.preserved,VerifyDigitStore.frame,VerifyRerank.frame,VerifyLastStore.frame,VerifyPrefix0.frame,VerifyPrefix0.reflectFrame,VerifyRoute0.frame,VerifyCell0.frame,VerifyCell0.addressFrame,VerifyLimbs0Entry.frame,VerifyPrefix1.frame,VerifyPrefix1.reflectFrame,VerifyRoute1.frame,VerifyCell1.frame,VerifyCell1.addressFrame,VerifyLimbs1Entry.frame,VerifyPrefix2.frame,VerifyPrefix2.reflectFrame,VerifyRoute2.frame,VerifyCell2.frame,VerifyCell2.addressFrame,VerifyLimbs2Entry.frame]))⟩
      · change p≤909*ds.length at bp; simp only [List.length_cons];omega
      · change q≤939*ds.length at bq; simp only [List.length_cons];omega
      · intro k ne
        exact (mt k (fun i l u=>ne i (by omega) (by change i<j+1+ds.length at u;change i<j+(ds.length+1);omega))).trans (mu k (ne j (by omega) (by simp)))
      · intro k ne
        exact (bt k (fun i l u=>ne i (by omega) (by change i<j+1+ds.length at u;change i<j+(ds.length+1);omega))).trans (bu k (ne j (by omega) (by simp)))
      · intro i hi
        cases i with
        | zero =>
          simp only [Nat.add_zero,List.getD_cons_zero]
          apply (bt _ _).trans val
          intro k hlo hup
          have dl : ds.length=remaining.length := by
            have cb : ∀c∈remaining, c<2^7 := by
              have general (cs : List Nat) (k : Nat) (hcols : LiveColumns false l k cs) : ∀c∈cs,c<128 := by
                induction cs generalizing k with
                | nil => simp
                | cons cap tail ih =>
                  obtain ⟨⟨col⟩,ht⟩:=hcols
                  intro c z;simp only [List.mem_cons] at z
                  exact z.elim (fun e=>e ▸ col.capBound) (ih (k+1) ht c)
              exact general remaining (j+1) rest
            exact (unrank_valid _ _ _ _ cb good).2.1
          change k<j+1+ds.length at hup
          exact room.byte_ne bounds.1 (by omega) (by omega)
        | succ k =>
          change t.getByte (byteAt buf (j+(k+1)))=BitVec.ofNat 8 (ds.getD k 0)
          rw [show j+(k+1)=j+1+k by omega]
          exact w k (by change k+1<ds.length+1 at hi;change k<ds.length;omega)
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyColumnLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyUnrank
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem run (s : MachineState) (p : s.pc = 4128#64) (rom : Loaded false s)
    (l m count limit : Nat) (caps : List Nat) (sp buf : Word) (layer : l<8)
    (header : LayerHeader false l caps.length m count limit) (live : LiveColumns false l 0 caps)
    (small : caps.length≤23) (lower : 2<caps.length) (mb : m<2048)
    (arg : s.getReg .x10=BitVec.ofNat 64 l) (buffer : s.getReg .x13=buf) (stk : s.getReg .x2=sp+128)
    (area : OutputBuffer false sp buf caps.length) (below : sp.toNat+128≤(baseFor false).toNat)
    (inside : VerifySearchBranch.rank s<ways caps m)
    (link : (s.getReg .x1 &&& ~~~1#64)=s.getReg .x1) :
    let ds:=unrank 7 caps m (VerifySearchBranch.rank s)
    ∃ (n c : Nat) (t : MachineState), n≤67+909*caps.length ∧ c≤76+939*caps.length ∧
      Steps verifyImage s n c t ∧ t.pc=s.getReg .x1 ∧
      (∀ i, i<ds.length→t.getByte (byteAt buf i)=BitVec.ofNat 8 (ds.getD i 0)) ∧
      (∀ a, (∀ k,k<128→k%8=0→a≠byteAt sp k)→FrameOutside alignToDword buf 0 ds.length a→t.getMem a=s.getMem a) ∧
      t.getReg .x2=s.getReg .x2 ∧ t.getReg .x3=s.getReg .x3 ∧ t.getReg .x4=s.getReg .x4 ∧
      (∀ i : Fin 13,t.getReg (savedReg i)=s.getReg (savedReg i)) := by
  let ds:=unrank 7 caps m (VerifySearchBranch.rank s)
  have sizeCaps (cs : List Nat) (j : Nat) (arr : LiveColumns false l j cs) : ∀ c∈cs,c<128 := by
    induction cs generalizing j with
    | nil => simp
    | cons cap tail ih =>
      obtain ⟨⟨col⟩,ht⟩:=arr
      intro c z;simp only [List.mem_cons] at z
      exact z.elim (fun e=>e ▸ col.capBound) (ih (j+1) ht c)
  have length : ds.length=caps.length := (unrank_valid 7 caps m _ (sizeCaps caps 0 live) inside).2.1
  obtain ⟨u,a,pu,state,saved,u3,u4,mu⟩:=VerifyInitialize.run s p rom l caps.length m count limit sp buf layer header small lower arg buffer stk area below
  have nextPc : u.pc=VerifyColumnLoop.NextPc caps := by rw [VerifyColumnLoop.NextPc,if_neg (by omega)];exact pu
  obtain ⟨n,c,v,bn,bc,b,pv,mv,bv,values,spv,v3,v4⟩:=VerifyColumnLoop.run l caps.length sp buf layer small area caps 0 m
    (VerifySearchBranch.rank s) u live (by intro eq;rw [eq] at lower;contradiction) (Nat.zero_add _) inside mb nextPc state
  change n≤909*ds.length at bn
  change c≤939*ds.length at bc
  have spill : Saved s v sp := by
    intro i
    have r:=savedOffset_valid i
    apply (mv _ _).trans (saved i)
    intro k _ h
    change k<0+ds.length at h
    apply (area.stack_at _ r.1 r.2).2 k (by omega)
  let t:=VerifyRestore.restore.res.toState v
  obtain ⟨d,pt,spT,mt,t3,t4,sregs⟩:=VerifyRestore.run v s sp buf caps.length pv (spv.trans state.stack) area spill link stk.symm
  have byte (k : Word) : t.getByte k=v.getByte k := by
    have hmem : ∀ a,t.getMem a=v.getMem a := mt
    simp only [MachineState.getByte,hmem]
  refine ⟨52+n+15,61+c+15,t,by omega,by omega,(a.trans b).trans d,pt,?_,?_,spT,t3.trans (v3.trans u3),t4.trans (v4.trans u4),sregs⟩
  · intro i hi;rw [byte];simpa only [Nat.zero_add] using values i hi
  · exact fun k noStack noOut=>(mt k).trans ((mv k noOut).trans (mu k noStack))
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyUnrank
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyUnrankABI
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem run (s : MachineState) (p : s.pc = 4128#64) (rom : Loaded false s)
    (short : Bool) (k : Fin 4) (sp buf : Word) (rank : Nat)
    (regRank : VerifySearchBranch.rank s=rank) (inside : rank<(params short k.val).words)
    (arg : s.getReg .x10=BitVec.ofNat 64 (LayerContract.index short k)) (buffer : s.getReg .x13=buf)
    (stk : s.getReg .x2=sp+128) (area : OutputBuffer false sp buf (params short k.val).len)
    (below : sp.toNat+128≤(baseFor false).toNat) (link : (s.getReg .x1 &&& ~~~1#64)=s.getReg .x1) :
    let z:=params short k.val
    ∃ (n c : Nat) (t : MachineState), n≤67+909*z.len ∧ c≤76+939*z.len ∧ Steps verifyImage s n c t ∧ t.pc=s.getReg .x1 ∧
      (∀ i, i<z.len→t.getByte (byteAt buf i)=BitVec.ofNat 8 (digits z rank i)) ∧
      (∀ a, (∀ j,j<128→j%8=0→a≠byteAt sp j)→FrameOutside alignToDword buf 0 z.len a→t.getMem a=s.getMem a) ∧
      t.getReg .x2=s.getReg .x2 ∧ t.getReg .x3=s.getReg .x3 ∧ t.getReg .x4=s.getReg .x4 ∧
      (∀ i : Fin 13,t.getReg (savedReg i)=s.getReg (savedReg i)) := by
  let z:=params short k.val
  obtain ⟨header,mapped,count⟩:=LayerContract.metadata false short k
  obtain ⟨layer,size,lower,small,len⟩:=LayerContract.bounds short k
  have actualLen : z.caps.length=z.len := len
  have room : OutputBuffer false sp buf z.caps.length := by rw [actualLen];exact area
  have bounded : VerifySearchBranch.rank s<ways z.caps z.weight := by rw [count,regRank];exact inside
  obtain ⟨n,c,t,sn,sc,steps,pc,bytes,mem,r2,r3,r4,saved⟩:=VerifyUnrank.run s p rom
    (LayerContract.index short k) z.weight z.words (z.words*z.divisor) z.caps sp buf layer header mapped size lower small arg buffer stk room below bounded link
  rw [regRank] at bytes mem
  have dl:=LayerContract.length short k rank inside
  rw [dl] at bytes mem
  rw [actualLen] at sn sc
  refine ⟨n,c,t,sn,sc,steps,pc,?_,mem,r2,r3,r4,saved⟩
  intro i hi
  simpa only [List.getD_eq_getElem?_getD,digits] using bytes i hi
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyUnrankABI
end
