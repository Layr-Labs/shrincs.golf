import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.BranchTactic
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.FinalByte
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Arithmetic
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Trace
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.IndexMath
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.BoundedWord

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignCompare
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def siteWords : List OpLine := [(0x219c#64,0x016fb733#32),(0x21a0#64,0x418408b3#32),(0x21a4#64,0x40e88733#32),(0x21a8#64,0x00c70863#32),(0x21ac#64,0x00e63733#32),(0x21b0#64,0x00070a63#32),(0x21b4#64,0x0140006f#32),(0x21b8#64,0x416f8733#32),(0x21bc#64,0x00e5b733#32),(0x21c0#64,0x00071463#32),(0x21c4#64,0x000a0993#32),(0x21c8#64,0xee070ae3#32),(0x21cc#64,0xfffa091b#32),(0x21d0#64,0xeedff06f#32)]
theorem locatedSite : Located signImage siteWords := by
  intro x hx
  simp only [siteWords,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1127 [0x016fb733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1128 [0x418408b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1129 [0x40e88733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1130 [0x00c70863#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1131 [0x00e63733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1132 [0x00070a63#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1133 [0x0140006f#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1134 [0x416f8733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1135 [0x00e5b733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1136 [0x00071463#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1137 [0x000a0993#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1138 [0xee070ae3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1139 [0xfffa091b#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1140 [0xeedff06f#32] (by decide) (by decide +kernel)
private theorem resultOf {a : Option (Result × List Guard)} {r : Result} {g : List Guard}
    (hr : a.map Prod.fst=some r) (hg : (a.map Prod.snd).getD []=g) : a=some (r,g) := by
  cases a with
  | none => cases hr
  | some p => obtain ⟨x,y⟩:=p; simp_all

def low (s : MachineState) := s.getReg .x31-s.getReg .x22
def high (s : MachineState) := s.getReg .x8-s.getReg .x24-(if BitVec.ult (s.getReg .x31) (s.getReg .x22) then 1 else 0)
def highLowerTape : List OpLine := [(0x219c#64,0x016fb733#32),(0x21a0#64,0x418408b3#32),(0x21a4#64,0x40e88733#32),(0x21a8#64,0x00c70863#32),(0x21ac#64,0x00e63733#32),(0x21b0#64,0x00070a63#32),(0x21c4#64,0x000a0993#32),(0x21c8#64,0xee070ae3#32)]
theorem highLowerLocated : Located signImage highLowerTape := fun z hz=>locatedSite z ((show highLowerTape ⊆ siteWords by decide) hz)
shrincs_block highLowerResult := (branchRun {noAlias:=true} 0x20bc#64 highLowerTape SymState.init).map Prod.fst
wots_guards highLowerGuard := ((branchRun {noAlias:=true} 0x20bc#64 highLowerTape SymState.init).map Prod.snd).getD []
theorem highLower_steps (s : MachineState) (p : s.pc=0x219c#64) (truth : GuardsHold s highLowerGuard.val) : Steps signImage s 8 8 (highLowerResult.res.toState s) := by
  have t:=(branchRun_sound _ _ s _ _ _ _ _ highLowerLocated (resultOf highLowerResult highLowerGuard) (fun o ho=>by change o∈[] at ho;cases ho) truth).1
  change Steps signImage (SymState.init.toState s 0x219c#64) 8 8 _ at t
  rwa [←p,SymState.init_toState] at t
theorem highLower_post (s : MachineState) :
    let t:=highLowerResult.res.toState s
    t.pc=0x20bc#64 ∧ t.getReg .x19=s.getReg .x20 ∧
      t.getReg .x18=s.getReg .x18 := by exact ⟨rfl,rfl,rfl⟩
theorem highLower_guards (s : MachineState) (hne : high s ≠ s.getReg .x12) (lt : BitVec.ult (s.getReg .x12) (high s)=false) : GuardsHold s highLowerGuard.val := by
  intro z hz
  simp only [highLowerGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · change (if high s == s.getReg .x12 then 8632#64 else 8620#64) = 8620#64
    simp [hne]
  · change (if (if (s.getReg .x12).ult (high s) then (1 : Word) else 0) == 0 then 8644#64 else 8628#64) = 8644#64
    simp [lt]
  · change (if (if (s.getReg .x12).ult (high s) then (1 : Word) else 0) == 0 then 8380#64 else 8652#64) = 8380#64
    simp [lt]
def highUpperTape : List OpLine := [(0x219c#64,0x016fb733#32),(0x21a0#64,0x418408b3#32),(0x21a4#64,0x40e88733#32),(0x21a8#64,0x00c70863#32),(0x21ac#64,0x00e63733#32),(0x21b0#64,0x00070a63#32),(0x21b4#64,0x0140006f#32),(0x21c8#64,0xee070ae3#32),(0x21cc#64,0xfffa091b#32),(0x21d0#64,0xeedff06f#32)]
theorem highUpperLocated : Located signImage highUpperTape := fun z hz=>locatedSite z ((show highUpperTape ⊆ siteWords by decide) hz)
shrincs_block highUpperResult := (branchRun {noAlias:=true} 0x20bc#64 highUpperTape SymState.init).map Prod.fst
wots_guards highUpperGuard := ((branchRun {noAlias:=true} 0x20bc#64 highUpperTape SymState.init).map Prod.snd).getD []
theorem highUpper_steps (s : MachineState) (p : s.pc=0x219c#64) (truth : GuardsHold s highUpperGuard.val) : Steps signImage s 10 10 (highUpperResult.res.toState s) := by
  have t:=(branchRun_sound _ _ s _ _ _ _ _ highUpperLocated (resultOf highUpperResult highUpperGuard) (fun o ho=>by change o∈[] at ho;cases ho) truth).1
  change Steps signImage (SymState.init.toState s 0x219c#64) 10 10 _ at t
  rwa [←p,SymState.init_toState] at t
theorem highUpper_post (s : MachineState) :
    let t:=highUpperResult.res.toState s
    t.pc=0x20bc#64 ∧ t.getReg .x19=s.getReg .x19 ∧
      t.getReg .x18=(wordResult .add ((s.getReg .x20).truncate 32) ((-1 : Word).truncate 32)).signExtend 64 := by exact ⟨rfl,rfl,rfl⟩
theorem highUpper_guards (s : MachineState) (hne : high s ≠ s.getReg .x12) (lt : BitVec.ult (s.getReg .x12) (high s)=true) : GuardsHold s highUpperGuard.val := by
  intro z hz
  simp only [highUpperGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · change (if high s == s.getReg .x12 then 8632#64 else 8620#64) = 8620#64
    simp [hne]
  · change (if (if (s.getReg .x12).ult (high s) then (1 : Word) else 0) == 0 then 8644#64 else 8628#64) = 8628#64
    simp [lt]
  · change (if (if (s.getReg .x12).ult (high s) then (1 : Word) else 0) == 0 then 8380#64 else 8652#64) = 8652#64
    simp [lt]
def lowLowerTape : List OpLine := [(0x219c#64,0x016fb733#32),(0x21a0#64,0x418408b3#32),(0x21a4#64,0x40e88733#32),(0x21a8#64,0x00c70863#32),(0x21b8#64,0x416f8733#32),(0x21bc#64,0x00e5b733#32),(0x21c0#64,0x00071463#32),(0x21c4#64,0x000a0993#32),(0x21c8#64,0xee070ae3#32)]
theorem lowLowerLocated : Located signImage lowLowerTape := fun z hz=>locatedSite z ((show lowLowerTape ⊆ siteWords by decide) hz)
shrincs_block lowLowerResult := (branchRun {noAlias:=true} 0x20bc#64 lowLowerTape SymState.init).map Prod.fst
wots_guards lowLowerGuard := ((branchRun {noAlias:=true} 0x20bc#64 lowLowerTape SymState.init).map Prod.snd).getD []
theorem lowLower_steps (s : MachineState) (p : s.pc=0x219c#64) (truth : GuardsHold s lowLowerGuard.val) : Steps signImage s 9 9 (lowLowerResult.res.toState s) := by
  have t:=(branchRun_sound _ _ s _ _ _ _ _ lowLowerLocated (resultOf lowLowerResult lowLowerGuard) (fun o ho=>by change o∈[] at ho;cases ho) truth).1
  change Steps signImage (SymState.init.toState s 0x219c#64) 9 9 _ at t
  rwa [←p,SymState.init_toState] at t
theorem lowLower_post (s : MachineState) :
    let t:=lowLowerResult.res.toState s
    t.pc=0x20bc#64 ∧ t.getReg .x19=s.getReg .x20 ∧
      t.getReg .x18=s.getReg .x18 := by exact ⟨rfl,rfl,rfl⟩
theorem lowLower_guards (s : MachineState) (he : high s=s.getReg .x12) (lt : BitVec.ult (s.getReg .x11) (low s)=false) : GuardsHold s lowLowerGuard.val := by
  intro z hz
  simp only [lowLowerGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · change (if high s == s.getReg .x12 then 8632#64 else 8620#64) = 8632#64
    simp [he]
  · change (if (if (s.getReg .x11).ult (low s) then (1 : Word) else 0) != 0 then 8648#64 else 8644#64) = 8644#64
    simp [lt]
  · change (if (if (s.getReg .x11).ult (low s) then (1 : Word) else 0) == 0 then 8380#64 else 8652#64) = 8380#64
    simp [lt]
def lowUpperTape : List OpLine := [(0x219c#64,0x016fb733#32),(0x21a0#64,0x418408b3#32),(0x21a4#64,0x40e88733#32),(0x21a8#64,0x00c70863#32),(0x21b8#64,0x416f8733#32),(0x21bc#64,0x00e5b733#32),(0x21c0#64,0x00071463#32),(0x21c8#64,0xee070ae3#32),(0x21cc#64,0xfffa091b#32),(0x21d0#64,0xeedff06f#32)]
theorem lowUpperLocated : Located signImage lowUpperTape := fun z hz=>locatedSite z ((show lowUpperTape ⊆ siteWords by decide) hz)
shrincs_block lowUpperResult := (branchRun {noAlias:=true} 0x20bc#64 lowUpperTape SymState.init).map Prod.fst
wots_guards lowUpperGuard := ((branchRun {noAlias:=true} 0x20bc#64 lowUpperTape SymState.init).map Prod.snd).getD []
theorem lowUpper_steps (s : MachineState) (p : s.pc=0x219c#64) (truth : GuardsHold s lowUpperGuard.val) : Steps signImage s 10 10 (lowUpperResult.res.toState s) := by
  have t:=(branchRun_sound _ _ s _ _ _ _ _ lowUpperLocated (resultOf lowUpperResult lowUpperGuard) (fun o ho=>by change o∈[] at ho;cases ho) truth).1
  change Steps signImage (SymState.init.toState s 0x219c#64) 10 10 _ at t
  rwa [←p,SymState.init_toState] at t
theorem lowUpper_post (s : MachineState) :
    let t:=lowUpperResult.res.toState s
    t.pc=0x20bc#64 ∧ t.getReg .x19=s.getReg .x19 ∧
      t.getReg .x18=(wordResult .add ((s.getReg .x20).truncate 32) ((-1 : Word).truncate 32)).signExtend 64 := by exact ⟨rfl,rfl,rfl⟩
theorem lowUpper_guards (s : MachineState) (he : high s=s.getReg .x12) (lt : BitVec.ult (s.getReg .x11) (low s)=true) : GuardsHold s lowUpperGuard.val := by
  intro z hz
  simp only [lowUpperGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · change (if high s == s.getReg .x12 then 8632#64 else 8620#64) = 8632#64
    simp [he]
  · change (if (if (s.getReg .x11).ult (low s) then (1 : Word) else 0) != 0 then 8648#64 else 8644#64) = 8648#64
    simp [lt]
  · change (if (if (s.getReg .x11).ult (low s) then (1 : Word) else 0) == 0 then 8380#64 else 8652#64) = 8652#64
    simp [lt]
#print axioms lowUpper_steps
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignCompare
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs0
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
def siteWords : List OpLine := [(0x1fcc#64,0x000b0713#32),(0x1fd0#64,0x43fbd293#32),(0x1fd4#64,0x0162f2b3#32),(0x1fd8#64,0x00876433#32),(0x1fdc#64,0x01f2efb3#32),(0x1fe0#64,0x02098993#32),(0x1fe4#64,0x004a0a13#32),(0x1fe8#64,0x053a8463#32),(0x1fec#64,0x000a6703#32),(0x1ff0#64,0xfc098b93#32),(0x1ff4#64,0x01371b33#32),(0x1ff8#64,0xfc0bdae3#32),(0x1ffc#64,0xfff9c293#32),(0x2000#64,0x00175713#32),(0x2004#64,0x00575733#32),(0x2008#64,0xfc9ff06f#32)]
theorem locatedSite : Located signImage siteWords := by
  intro x hx
  simp only [siteWords,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1011 [0x000b0713#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1012 [0x43fbd293#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1013 [0x0162f2b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1014 [0x00876433#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1015 [0x01f2efb3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1016 [0x02098993#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1017 [0x004a0a13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1018 [0x053a8463#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1019 [0x000a6703#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1020 [0xfc098b93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1021 [0x01371b33#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1022 [0xfc0bdae3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1023 [0xfff9c293#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1024 [0x00175713#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1025 [0x00575733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1026 [0xfc9ff06f#32] (by decide) (by decide +kernel)
def t1 : List OpLine := [(0x1fec#64,0x000a6703#32),(0x1ff0#64,0xfc098b93#32),(0x1ff4#64,0x01371b33#32),(0x1ff8#64,0xfc0bdae3#32),(0x1ffc#64,0xfff9c293#32),(0x2000#64,0x00175713#32),(0x2004#64,0x00575733#32),(0x2008#64,0xfc9ff06f#32),(0x1fd0#64,0x43fbd293#32),(0x1fd4#64,0x0162f2b3#32),(0x1fd8#64,0x00876433#32),(0x1fdc#64,0x01f2efb3#32),(0x1fe0#64,0x02098993#32),(0x1fe4#64,0x004a0a13#32),(0x1fe8#64,0x053a8463#32)]
theorem t1Located : Located signImage t1 := fun x hx=>locatedSite x ((show t1 ⊆ siteWords by decide) hx)
def i1_0 : SymState := ⟨(((((RegFile.init.set .x19 (.c 0#64)).set .x21 (.c 32#64)).set .x31 (.c 0#64)).set .x8 (.c 0#64)).set .x20 (.reg .x20)),[],[]⟩
shrincs_block v1_0 := traceRun {noAlias:=true} t1 0x1fec#64 i1_0
theorem v1_0_steps (s : MachineState) (safe : v1_0.res.obligs s) :
    Steps signImage (i1_0.toState s 0x1fec#64) 15 15 (v1_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t1Located v1_0 ((Oblig.all_iff ..).mp safe)).1
theorem v1_0_exit (s : MachineState) : (v1_0.res.toState s).pc=0x2030#64 ∧ (∀ a, (v1_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i1_4 : SymState := ⟨(((((RegFile.init.set .x19 (.c 0#64)).set .x21 (.c 32#64)).set .x31 (.c 0#64)).set .x8 (.c 0#64)).set .x20 (.bin .add (.reg .x20) (.c 4#64))),[],[]⟩
shrincs_block v1_4 := traceRun {noAlias:=true} t1 0x1fec#64 i1_4
theorem v1_4_steps (s : MachineState) (safe : v1_4.res.obligs s) :
    Steps signImage (i1_4.toState s 0x1fec#64) 15 15 (v1_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t1Located v1_4 ((Oblig.all_iff ..).mp safe)).1
theorem v1_4_exit (s : MachineState) : (v1_4.res.toState s).pc=0x2030#64 ∧ (∀ a, (v1_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def t2 : List OpLine := [(0x1fec#64,0x000a6703#32),(0x1ff0#64,0xfc098b93#32),(0x1ff4#64,0x01371b33#32),(0x1ff8#64,0xfc0bdae3#32),(0x1ffc#64,0xfff9c293#32),(0x2000#64,0x00175713#32),(0x2004#64,0x00575733#32),(0x2008#64,0xfc9ff06f#32),(0x1fd0#64,0x43fbd293#32),(0x1fd4#64,0x0162f2b3#32),(0x1fd8#64,0x00876433#32),(0x1fdc#64,0x01f2efb3#32),(0x1fe0#64,0x02098993#32),(0x1fe4#64,0x004a0a13#32),(0x1fe8#64,0x053a8463#32),(0x1fec#64,0x000a6703#32),(0x1ff0#64,0xfc098b93#32),(0x1ff4#64,0x01371b33#32),(0x1ff8#64,0xfc0bdae3#32),(0x1ffc#64,0xfff9c293#32),(0x2000#64,0x00175713#32),(0x2004#64,0x00575733#32),(0x2008#64,0xfc9ff06f#32),(0x1fd0#64,0x43fbd293#32),(0x1fd4#64,0x0162f2b3#32),(0x1fd8#64,0x00876433#32),(0x1fdc#64,0x01f2efb3#32),(0x1fe0#64,0x02098993#32),(0x1fe4#64,0x004a0a13#32),(0x1fe8#64,0x053a8463#32)]
theorem t2Located : Located signImage t2 := fun x hx=>locatedSite x ((show t2 ⊆ siteWords by decide) hx)
def i2_0 : SymState := ⟨(((((RegFile.init.set .x19 (.c 0#64)).set .x21 (.c 64#64)).set .x31 (.c 0#64)).set .x8 (.c 0#64)).set .x20 (.reg .x20)),[],[]⟩
shrincs_block v2_0 := traceRun {noAlias:=true} t2 0x1fec#64 i2_0
theorem v2_0_steps (s : MachineState) (safe : v2_0.res.obligs s) :
    Steps signImage (i2_0.toState s 0x1fec#64) 30 30 (v2_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t2Located v2_0 ((Oblig.all_iff ..).mp safe)).1
theorem v2_0_exit (s : MachineState) : (v2_0.res.toState s).pc=0x2030#64 ∧ (∀ a, (v2_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i2_4 : SymState := ⟨(((((RegFile.init.set .x19 (.c 0#64)).set .x21 (.c 64#64)).set .x31 (.c 0#64)).set .x8 (.c 0#64)).set .x20 (.bin .add (.reg .x20) (.c 4#64))),[],[]⟩
shrincs_block v2_4 := traceRun {noAlias:=true} t2 0x1fec#64 i2_4
theorem v2_4_steps (s : MachineState) (safe : v2_4.res.obligs s) :
    Steps signImage (i2_4.toState s 0x1fec#64) 30 30 (v2_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t2Located v2_4 ((Oblig.all_iff ..).mp safe)).1
theorem v2_4_exit (s : MachineState) : (v2_4.res.toState s).pc=0x2030#64 ∧ (∀ a, (v2_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def t3 : List OpLine := [(0x1fec#64,0x000a6703#32),(0x1ff0#64,0xfc098b93#32),(0x1ff4#64,0x01371b33#32),(0x1ff8#64,0xfc0bdae3#32),(0x1ffc#64,0xfff9c293#32),(0x2000#64,0x00175713#32),(0x2004#64,0x00575733#32),(0x2008#64,0xfc9ff06f#32),(0x1fd0#64,0x43fbd293#32),(0x1fd4#64,0x0162f2b3#32),(0x1fd8#64,0x00876433#32),(0x1fdc#64,0x01f2efb3#32),(0x1fe0#64,0x02098993#32),(0x1fe4#64,0x004a0a13#32),(0x1fe8#64,0x053a8463#32),(0x1fec#64,0x000a6703#32),(0x1ff0#64,0xfc098b93#32),(0x1ff4#64,0x01371b33#32),(0x1ff8#64,0xfc0bdae3#32),(0x1ffc#64,0xfff9c293#32),(0x2000#64,0x00175713#32),(0x2004#64,0x00575733#32),(0x2008#64,0xfc9ff06f#32),(0x1fd0#64,0x43fbd293#32),(0x1fd4#64,0x0162f2b3#32),(0x1fd8#64,0x00876433#32),(0x1fdc#64,0x01f2efb3#32),(0x1fe0#64,0x02098993#32),(0x1fe4#64,0x004a0a13#32),(0x1fe8#64,0x053a8463#32),(0x1fec#64,0x000a6703#32),(0x1ff0#64,0xfc098b93#32),(0x1ff4#64,0x01371b33#32),(0x1ff8#64,0xfc0bdae3#32),(0x1fcc#64,0x000b0713#32),(0x1fd0#64,0x43fbd293#32),(0x1fd4#64,0x0162f2b3#32),(0x1fd8#64,0x00876433#32),(0x1fdc#64,0x01f2efb3#32),(0x1fe0#64,0x02098993#32),(0x1fe4#64,0x004a0a13#32),(0x1fe8#64,0x053a8463#32)]
theorem t3Located : Located signImage t3 := fun x hx=>locatedSite x ((show t3 ⊆ siteWords by decide) hx)
def i3_0 : SymState := ⟨(((((RegFile.init.set .x19 (.c 0#64)).set .x21 (.c 96#64)).set .x31 (.c 0#64)).set .x8 (.c 0#64)).set .x20 (.reg .x20)),[],[]⟩
shrincs_block v3_0 := traceRun {noAlias:=true} t3 0x1fec#64 i3_0
theorem v3_0_steps (s : MachineState) (safe : v3_0.res.obligs s) :
    Steps signImage (i3_0.toState s 0x1fec#64) 42 42 (v3_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t3Located v3_0 ((Oblig.all_iff ..).mp safe)).1
theorem v3_0_exit (s : MachineState) : (v3_0.res.toState s).pc=0x2030#64 ∧ (∀ a, (v3_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i3_4 : SymState := ⟨(((((RegFile.init.set .x19 (.c 0#64)).set .x21 (.c 96#64)).set .x31 (.c 0#64)).set .x8 (.c 0#64)).set .x20 (.bin .add (.reg .x20) (.c 4#64))),[],[]⟩
shrincs_block v3_4 := traceRun {noAlias:=true} t3 0x1fec#64 i3_4
theorem v3_4_steps (s : MachineState) (safe : v3_4.res.obligs s) :
    Steps signImage (i3_4.toState s 0x1fec#64) 42 42 (v3_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t3Located v3_4 ((Oblig.all_iff ..).mp safe)).1
theorem v3_4_exit (s : MachineState) : (v3_4.res.toState s).pc=0x2030#64 ∧ (∀ a, (v3_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def t4 : List OpLine := [(0x1fec#64,0x000a6703#32),(0x1ff0#64,0xfc098b93#32),(0x1ff4#64,0x01371b33#32),(0x1ff8#64,0xfc0bdae3#32),(0x1ffc#64,0xfff9c293#32),(0x2000#64,0x00175713#32),(0x2004#64,0x00575733#32),(0x2008#64,0xfc9ff06f#32),(0x1fd0#64,0x43fbd293#32),(0x1fd4#64,0x0162f2b3#32),(0x1fd8#64,0x00876433#32),(0x1fdc#64,0x01f2efb3#32),(0x1fe0#64,0x02098993#32),(0x1fe4#64,0x004a0a13#32),(0x1fe8#64,0x053a8463#32),(0x1fec#64,0x000a6703#32),(0x1ff0#64,0xfc098b93#32),(0x1ff4#64,0x01371b33#32),(0x1ff8#64,0xfc0bdae3#32),(0x1ffc#64,0xfff9c293#32),(0x2000#64,0x00175713#32),(0x2004#64,0x00575733#32),(0x2008#64,0xfc9ff06f#32),(0x1fd0#64,0x43fbd293#32),(0x1fd4#64,0x0162f2b3#32),(0x1fd8#64,0x00876433#32),(0x1fdc#64,0x01f2efb3#32),(0x1fe0#64,0x02098993#32),(0x1fe4#64,0x004a0a13#32),(0x1fe8#64,0x053a8463#32),(0x1fec#64,0x000a6703#32),(0x1ff0#64,0xfc098b93#32),(0x1ff4#64,0x01371b33#32),(0x1ff8#64,0xfc0bdae3#32),(0x1fcc#64,0x000b0713#32),(0x1fd0#64,0x43fbd293#32),(0x1fd4#64,0x0162f2b3#32),(0x1fd8#64,0x00876433#32),(0x1fdc#64,0x01f2efb3#32),(0x1fe0#64,0x02098993#32),(0x1fe4#64,0x004a0a13#32),(0x1fe8#64,0x053a8463#32),(0x1fec#64,0x000a6703#32),(0x1ff0#64,0xfc098b93#32),(0x1ff4#64,0x01371b33#32),(0x1ff8#64,0xfc0bdae3#32),(0x1fcc#64,0x000b0713#32),(0x1fd0#64,0x43fbd293#32),(0x1fd4#64,0x0162f2b3#32),(0x1fd8#64,0x00876433#32),(0x1fdc#64,0x01f2efb3#32),(0x1fe0#64,0x02098993#32),(0x1fe4#64,0x004a0a13#32),(0x1fe8#64,0x053a8463#32)]
theorem t4Located : Located signImage t4 := fun x hx=>locatedSite x ((show t4 ⊆ siteWords by decide) hx)
def i4_0 : SymState := ⟨(((((RegFile.init.set .x19 (.c 0#64)).set .x21 (.c 128#64)).set .x31 (.c 0#64)).set .x8 (.c 0#64)).set .x20 (.reg .x20)),[],[]⟩
shrincs_block v4_0 := traceRun {noAlias:=true} t4 0x1fec#64 i4_0
theorem v4_0_steps (s : MachineState) (safe : v4_0.res.obligs s) :
    Steps signImage (i4_0.toState s 0x1fec#64) 54 54 (v4_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t4Located v4_0 ((Oblig.all_iff ..).mp safe)).1
theorem v4_0_exit (s : MachineState) : (v4_0.res.toState s).pc=0x2030#64 ∧ (∀ a, (v4_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i4_4 : SymState := ⟨(((((RegFile.init.set .x19 (.c 0#64)).set .x21 (.c 128#64)).set .x31 (.c 0#64)).set .x8 (.c 0#64)).set .x20 (.bin .add (.reg .x20) (.c 4#64))),[],[]⟩
shrincs_block v4_4 := traceRun {noAlias:=true} t4 0x1fec#64 i4_4
theorem v4_4_steps (s : MachineState) (safe : v4_4.res.obligs s) :
    Steps signImage (i4_4.toState s 0x1fec#64) 54 54 (v4_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t4Located v4_4 ((Oblig.all_iff ..).mp safe)).1
theorem v4_4_exit (s : MachineState) : (v4_4.res.toState s).pc=0x2030#64 ∧ (∀ a, (v4_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
#print axioms v4_4_steps
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs0
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs0Values
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs0
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LimbBits
set_option linter.unusedSimpArgs false
theorem value_1_0_31 (s : MachineState) : (v1_0.res.toState s).getReg .x31=((extractWord32 (s.getMem (s.getReg .x20)) 0).zeroExtend 64 ||| (0#64 <<< 32)) := by
  change (v1_0.res.st.regs.get .x31).eval s = _
  simp only [v1_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_1_0_8 (s : MachineState) : (v1_0.res.toState s).getReg .x8=(0#64 ||| (0#64 <<< 32)) := by
  change (v1_0.res.st.regs.get .x8).eval s = _
  simp only [v1_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_1_4_31 (s : MachineState) : (v1_4.res.toState s).getReg .x31=((extractWord32 (s.getMem (s.getReg .x20)) 1).zeroExtend 64 ||| (0#64 <<< 32)) := by
  change (v1_4.res.st.regs.get .x31).eval s = _
  simp only [v1_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_1_4_8 (s : MachineState) : (v1_4.res.toState s).getReg .x8=(0#64 ||| (0#64 <<< 32)) := by
  change (v1_4.res.st.regs.get .x8).eval s = _
  simp only [v1_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_2_0_31 (s : MachineState) : (v2_0.res.toState s).getReg .x31=((extractWord32 (s.getMem (s.getReg .x20)) 0).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x20)) 1).zeroExtend 64 <<< 32)) := by
  change (v2_0.res.st.regs.get .x31).eval s = _
  simp only [v2_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_2_0_8 (s : MachineState) : (v2_0.res.toState s).getReg .x8=(0#64 ||| (0#64 <<< 32)) := by
  change (v2_0.res.st.regs.get .x8).eval s = _
  simp only [v2_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_2_4_31 (s : MachineState) : (v2_4.res.toState s).getReg .x31=((extractWord32 (s.getMem (s.getReg .x20)) 1).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 0).zeroExtend 64 <<< 32)) := by
  change (v2_4.res.st.regs.get .x31).eval s = _
  simp only [v2_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_2_4_8 (s : MachineState) : (v2_4.res.toState s).getReg .x8=(0#64 ||| (0#64 <<< 32)) := by
  change (v2_4.res.st.regs.get .x8).eval s = _
  simp only [v2_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_3_0_31 (s : MachineState) : (v3_0.res.toState s).getReg .x31=((extractWord32 (s.getMem (s.getReg .x20)) 0).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x20)) 1).zeroExtend 64 <<< 32)) := by
  change (v3_0.res.st.regs.get .x31).eval s = _
  simp only [v3_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_3_0_8 (s : MachineState) : (v3_0.res.toState s).getReg .x8=((extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 0).zeroExtend 64 ||| (0#64 <<< 32)) := by
  change (v3_0.res.st.regs.get .x8).eval s = _
  simp only [v3_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_3_4_31 (s : MachineState) : (v3_4.res.toState s).getReg .x31=((extractWord32 (s.getMem (s.getReg .x20)) 1).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 0).zeroExtend 64 <<< 32)) := by
  change (v3_4.res.st.regs.get .x31).eval s = _
  simp only [v3_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_3_4_8 (s : MachineState) : (v3_4.res.toState s).getReg .x8=((extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 1).zeroExtend 64 ||| (0#64 <<< 32)) := by
  change (v3_4.res.st.regs.get .x8).eval s = _
  simp only [v3_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_4_0_31 (s : MachineState) : (v4_0.res.toState s).getReg .x31=((extractWord32 (s.getMem (s.getReg .x20)) 0).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x20)) 1).zeroExtend 64 <<< 32)) := by
  change (v4_0.res.st.regs.get .x31).eval s = _
  simp only [v4_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_4_0_8 (s : MachineState) : (v4_0.res.toState s).getReg .x8=((extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 0).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 1).zeroExtend 64 <<< 32)) := by
  change (v4_0.res.st.regs.get .x8).eval s = _
  simp only [v4_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_4_4_31 (s : MachineState) : (v4_4.res.toState s).getReg .x31=((extractWord32 (s.getMem (s.getReg .x20)) 1).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 0).zeroExtend 64 <<< 32)) := by
  change (v4_4.res.st.regs.get .x31).eval s = _
  simp only [v4_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_4_4_8 (s : MachineState) : (v4_4.res.toState s).getReg .x8=((extractWord32 (s.getMem (s.getReg .x20 + 8#64)) 1).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x20 + 16#64)) 0).zeroExtend 64 <<< 32)) := by
  change (v4_4.res.st.regs.get .x8).eval s = _
  simp only [v4_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
#print axioms value_4_4_31
#print axioms value_4_4_8
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs0Values
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs1
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
def siteWords : List OpLine := [(0x2124#64,0x00008293#32),(0x2128#64,0x43f75713#32),(0x212c#64,0x00177733#32),(0x2130#64,0x0182ec33#32),(0x2134#64,0x01676b33#32),(0x2138#64,0x020c8c93#32),(0x213c#64,0x004d0d13#32),(0x2140#64,0x059d8463#32),(0x2144#64,0x000d6283#32),(0x2148#64,0xfc0c8713#32),(0x214c#64,0x019290b3#32),(0x2150#64,0xfc075ae3#32),(0x2154#64,0xfffcc893#32),(0x2158#64,0x0012d293#32),(0x215c#64,0x0112d2b3#32),(0x2160#64,0xfc9ff06f#32)]
theorem locatedSite : Located signImage siteWords := by
  intro x hx
  simp only [siteWords,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1097 [0x00008293#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1098 [0x43f75713#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1099 [0x00177733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1100 [0x0182ec33#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1101 [0x01676b33#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1102 [0x020c8c93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1103 [0x004d0d13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1104 [0x059d8463#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1105 [0x000d6283#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1106 [0xfc0c8713#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1107 [0x019290b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1108 [0xfc075ae3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1109 [0xfffcc893#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1110 [0x0012d293#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1111 [0x0112d2b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1112 [0xfc9ff06f#32] (by decide) (by decide +kernel)
def t1 : List OpLine := [(0x2144#64,0x000d6283#32),(0x2148#64,0xfc0c8713#32),(0x214c#64,0x019290b3#32),(0x2150#64,0xfc075ae3#32),(0x2154#64,0xfffcc893#32),(0x2158#64,0x0012d293#32),(0x215c#64,0x0112d2b3#32),(0x2160#64,0xfc9ff06f#32),(0x2128#64,0x43f75713#32),(0x212c#64,0x00177733#32),(0x2130#64,0x0182ec33#32),(0x2134#64,0x01676b33#32),(0x2138#64,0x020c8c93#32),(0x213c#64,0x004d0d13#32),(0x2140#64,0x059d8463#32)]
theorem t1Located : Located signImage t1 := fun x hx=>locatedSite x ((show t1 ⊆ siteWords by decide) hx)
def i1_0 : SymState := ⟨(((((RegFile.init.set .x25 (.c 0#64)).set .x27 (.c 32#64)).set .x22 (.c 0#64)).set .x24 (.c 0#64)).set .x26 (.reg .x26)),[],[]⟩
shrincs_block v1_0 := traceRun {noAlias:=true} t1 0x2144#64 i1_0
theorem v1_0_steps (s : MachineState) (safe : v1_0.res.obligs s) :
    Steps signImage (i1_0.toState s 0x2144#64) 15 15 (v1_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t1Located v1_0 ((Oblig.all_iff ..).mp safe)).1
theorem v1_0_exit (s : MachineState) : (v1_0.res.toState s).pc=0x2188#64 ∧ (∀ a, (v1_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i1_4 : SymState := ⟨(((((RegFile.init.set .x25 (.c 0#64)).set .x27 (.c 32#64)).set .x22 (.c 0#64)).set .x24 (.c 0#64)).set .x26 (.bin .add (.reg .x26) (.c 4#64))),[],[]⟩
shrincs_block v1_4 := traceRun {noAlias:=true} t1 0x2144#64 i1_4
theorem v1_4_steps (s : MachineState) (safe : v1_4.res.obligs s) :
    Steps signImage (i1_4.toState s 0x2144#64) 15 15 (v1_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t1Located v1_4 ((Oblig.all_iff ..).mp safe)).1
theorem v1_4_exit (s : MachineState) : (v1_4.res.toState s).pc=0x2188#64 ∧ (∀ a, (v1_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def t2 : List OpLine := [(0x2144#64,0x000d6283#32),(0x2148#64,0xfc0c8713#32),(0x214c#64,0x019290b3#32),(0x2150#64,0xfc075ae3#32),(0x2154#64,0xfffcc893#32),(0x2158#64,0x0012d293#32),(0x215c#64,0x0112d2b3#32),(0x2160#64,0xfc9ff06f#32),(0x2128#64,0x43f75713#32),(0x212c#64,0x00177733#32),(0x2130#64,0x0182ec33#32),(0x2134#64,0x01676b33#32),(0x2138#64,0x020c8c93#32),(0x213c#64,0x004d0d13#32),(0x2140#64,0x059d8463#32),(0x2144#64,0x000d6283#32),(0x2148#64,0xfc0c8713#32),(0x214c#64,0x019290b3#32),(0x2150#64,0xfc075ae3#32),(0x2154#64,0xfffcc893#32),(0x2158#64,0x0012d293#32),(0x215c#64,0x0112d2b3#32),(0x2160#64,0xfc9ff06f#32),(0x2128#64,0x43f75713#32),(0x212c#64,0x00177733#32),(0x2130#64,0x0182ec33#32),(0x2134#64,0x01676b33#32),(0x2138#64,0x020c8c93#32),(0x213c#64,0x004d0d13#32),(0x2140#64,0x059d8463#32)]
theorem t2Located : Located signImage t2 := fun x hx=>locatedSite x ((show t2 ⊆ siteWords by decide) hx)
def i2_0 : SymState := ⟨(((((RegFile.init.set .x25 (.c 0#64)).set .x27 (.c 64#64)).set .x22 (.c 0#64)).set .x24 (.c 0#64)).set .x26 (.reg .x26)),[],[]⟩
shrincs_block v2_0 := traceRun {noAlias:=true} t2 0x2144#64 i2_0
theorem v2_0_steps (s : MachineState) (safe : v2_0.res.obligs s) :
    Steps signImage (i2_0.toState s 0x2144#64) 30 30 (v2_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t2Located v2_0 ((Oblig.all_iff ..).mp safe)).1
theorem v2_0_exit (s : MachineState) : (v2_0.res.toState s).pc=0x2188#64 ∧ (∀ a, (v2_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i2_4 : SymState := ⟨(((((RegFile.init.set .x25 (.c 0#64)).set .x27 (.c 64#64)).set .x22 (.c 0#64)).set .x24 (.c 0#64)).set .x26 (.bin .add (.reg .x26) (.c 4#64))),[],[]⟩
shrincs_block v2_4 := traceRun {noAlias:=true} t2 0x2144#64 i2_4
theorem v2_4_steps (s : MachineState) (safe : v2_4.res.obligs s) :
    Steps signImage (i2_4.toState s 0x2144#64) 30 30 (v2_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t2Located v2_4 ((Oblig.all_iff ..).mp safe)).1
theorem v2_4_exit (s : MachineState) : (v2_4.res.toState s).pc=0x2188#64 ∧ (∀ a, (v2_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def t3 : List OpLine := [(0x2144#64,0x000d6283#32),(0x2148#64,0xfc0c8713#32),(0x214c#64,0x019290b3#32),(0x2150#64,0xfc075ae3#32),(0x2154#64,0xfffcc893#32),(0x2158#64,0x0012d293#32),(0x215c#64,0x0112d2b3#32),(0x2160#64,0xfc9ff06f#32),(0x2128#64,0x43f75713#32),(0x212c#64,0x00177733#32),(0x2130#64,0x0182ec33#32),(0x2134#64,0x01676b33#32),(0x2138#64,0x020c8c93#32),(0x213c#64,0x004d0d13#32),(0x2140#64,0x059d8463#32),(0x2144#64,0x000d6283#32),(0x2148#64,0xfc0c8713#32),(0x214c#64,0x019290b3#32),(0x2150#64,0xfc075ae3#32),(0x2154#64,0xfffcc893#32),(0x2158#64,0x0012d293#32),(0x215c#64,0x0112d2b3#32),(0x2160#64,0xfc9ff06f#32),(0x2128#64,0x43f75713#32),(0x212c#64,0x00177733#32),(0x2130#64,0x0182ec33#32),(0x2134#64,0x01676b33#32),(0x2138#64,0x020c8c93#32),(0x213c#64,0x004d0d13#32),(0x2140#64,0x059d8463#32),(0x2144#64,0x000d6283#32),(0x2148#64,0xfc0c8713#32),(0x214c#64,0x019290b3#32),(0x2150#64,0xfc075ae3#32),(0x2124#64,0x00008293#32),(0x2128#64,0x43f75713#32),(0x212c#64,0x00177733#32),(0x2130#64,0x0182ec33#32),(0x2134#64,0x01676b33#32),(0x2138#64,0x020c8c93#32),(0x213c#64,0x004d0d13#32),(0x2140#64,0x059d8463#32)]
theorem t3Located : Located signImage t3 := fun x hx=>locatedSite x ((show t3 ⊆ siteWords by decide) hx)
def i3_0 : SymState := ⟨(((((RegFile.init.set .x25 (.c 0#64)).set .x27 (.c 96#64)).set .x22 (.c 0#64)).set .x24 (.c 0#64)).set .x26 (.reg .x26)),[],[]⟩
shrincs_block v3_0 := traceRun {noAlias:=true} t3 0x2144#64 i3_0
theorem v3_0_steps (s : MachineState) (safe : v3_0.res.obligs s) :
    Steps signImage (i3_0.toState s 0x2144#64) 42 42 (v3_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t3Located v3_0 ((Oblig.all_iff ..).mp safe)).1
theorem v3_0_exit (s : MachineState) : (v3_0.res.toState s).pc=0x2188#64 ∧ (∀ a, (v3_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i3_4 : SymState := ⟨(((((RegFile.init.set .x25 (.c 0#64)).set .x27 (.c 96#64)).set .x22 (.c 0#64)).set .x24 (.c 0#64)).set .x26 (.bin .add (.reg .x26) (.c 4#64))),[],[]⟩
shrincs_block v3_4 := traceRun {noAlias:=true} t3 0x2144#64 i3_4
theorem v3_4_steps (s : MachineState) (safe : v3_4.res.obligs s) :
    Steps signImage (i3_4.toState s 0x2144#64) 42 42 (v3_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t3Located v3_4 ((Oblig.all_iff ..).mp safe)).1
theorem v3_4_exit (s : MachineState) : (v3_4.res.toState s).pc=0x2188#64 ∧ (∀ a, (v3_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def t4 : List OpLine := [(0x2144#64,0x000d6283#32),(0x2148#64,0xfc0c8713#32),(0x214c#64,0x019290b3#32),(0x2150#64,0xfc075ae3#32),(0x2154#64,0xfffcc893#32),(0x2158#64,0x0012d293#32),(0x215c#64,0x0112d2b3#32),(0x2160#64,0xfc9ff06f#32),(0x2128#64,0x43f75713#32),(0x212c#64,0x00177733#32),(0x2130#64,0x0182ec33#32),(0x2134#64,0x01676b33#32),(0x2138#64,0x020c8c93#32),(0x213c#64,0x004d0d13#32),(0x2140#64,0x059d8463#32),(0x2144#64,0x000d6283#32),(0x2148#64,0xfc0c8713#32),(0x214c#64,0x019290b3#32),(0x2150#64,0xfc075ae3#32),(0x2154#64,0xfffcc893#32),(0x2158#64,0x0012d293#32),(0x215c#64,0x0112d2b3#32),(0x2160#64,0xfc9ff06f#32),(0x2128#64,0x43f75713#32),(0x212c#64,0x00177733#32),(0x2130#64,0x0182ec33#32),(0x2134#64,0x01676b33#32),(0x2138#64,0x020c8c93#32),(0x213c#64,0x004d0d13#32),(0x2140#64,0x059d8463#32),(0x2144#64,0x000d6283#32),(0x2148#64,0xfc0c8713#32),(0x214c#64,0x019290b3#32),(0x2150#64,0xfc075ae3#32),(0x2124#64,0x00008293#32),(0x2128#64,0x43f75713#32),(0x212c#64,0x00177733#32),(0x2130#64,0x0182ec33#32),(0x2134#64,0x01676b33#32),(0x2138#64,0x020c8c93#32),(0x213c#64,0x004d0d13#32),(0x2140#64,0x059d8463#32),(0x2144#64,0x000d6283#32),(0x2148#64,0xfc0c8713#32),(0x214c#64,0x019290b3#32),(0x2150#64,0xfc075ae3#32),(0x2124#64,0x00008293#32),(0x2128#64,0x43f75713#32),(0x212c#64,0x00177733#32),(0x2130#64,0x0182ec33#32),(0x2134#64,0x01676b33#32),(0x2138#64,0x020c8c93#32),(0x213c#64,0x004d0d13#32),(0x2140#64,0x059d8463#32)]
theorem t4Located : Located signImage t4 := fun x hx=>locatedSite x ((show t4 ⊆ siteWords by decide) hx)
def i4_0 : SymState := ⟨(((((RegFile.init.set .x25 (.c 0#64)).set .x27 (.c 128#64)).set .x22 (.c 0#64)).set .x24 (.c 0#64)).set .x26 (.reg .x26)),[],[]⟩
shrincs_block v4_0 := traceRun {noAlias:=true} t4 0x2144#64 i4_0
theorem v4_0_steps (s : MachineState) (safe : v4_0.res.obligs s) :
    Steps signImage (i4_0.toState s 0x2144#64) 54 54 (v4_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t4Located v4_0 ((Oblig.all_iff ..).mp safe)).1
theorem v4_0_exit (s : MachineState) : (v4_0.res.toState s).pc=0x2188#64 ∧ (∀ a, (v4_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i4_4 : SymState := ⟨(((((RegFile.init.set .x25 (.c 0#64)).set .x27 (.c 128#64)).set .x22 (.c 0#64)).set .x24 (.c 0#64)).set .x26 (.bin .add (.reg .x26) (.c 4#64))),[],[]⟩
shrincs_block v4_4 := traceRun {noAlias:=true} t4 0x2144#64 i4_4
theorem v4_4_steps (s : MachineState) (safe : v4_4.res.obligs s) :
    Steps signImage (i4_4.toState s 0x2144#64) 54 54 (v4_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t4Located v4_4 ((Oblig.all_iff ..).mp safe)).1
theorem v4_4_exit (s : MachineState) : (v4_4.res.toState s).pc=0x2188#64 ∧ (∀ a, (v4_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
#print axioms v4_4_steps
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs1
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs1Values
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs1
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LimbBits
set_option linter.unusedSimpArgs false
theorem value_1_0_22 (s : MachineState) : (v1_0.res.toState s).getReg .x22=((extractWord32 (s.getMem (s.getReg .x26)) 0).zeroExtend 64 ||| (0#64 <<< 32)) := by
  change (v1_0.res.st.regs.get .x22).eval s = _
  simp only [v1_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_1_0_24 (s : MachineState) : (v1_0.res.toState s).getReg .x24=(0#64 ||| (0#64 <<< 32)) := by
  change (v1_0.res.st.regs.get .x24).eval s = _
  simp only [v1_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_1_4_22 (s : MachineState) : (v1_4.res.toState s).getReg .x22=((extractWord32 (s.getMem (s.getReg .x26)) 1).zeroExtend 64 ||| (0#64 <<< 32)) := by
  change (v1_4.res.st.regs.get .x22).eval s = _
  simp only [v1_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_1_4_24 (s : MachineState) : (v1_4.res.toState s).getReg .x24=(0#64 ||| (0#64 <<< 32)) := by
  change (v1_4.res.st.regs.get .x24).eval s = _
  simp only [v1_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_2_0_22 (s : MachineState) : (v2_0.res.toState s).getReg .x22=((extractWord32 (s.getMem (s.getReg .x26)) 0).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x26)) 1).zeroExtend 64 <<< 32)) := by
  change (v2_0.res.st.regs.get .x22).eval s = _
  simp only [v2_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_2_0_24 (s : MachineState) : (v2_0.res.toState s).getReg .x24=(0#64 ||| (0#64 <<< 32)) := by
  change (v2_0.res.st.regs.get .x24).eval s = _
  simp only [v2_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_2_4_22 (s : MachineState) : (v2_4.res.toState s).getReg .x22=((extractWord32 (s.getMem (s.getReg .x26)) 1).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 0).zeroExtend 64 <<< 32)) := by
  change (v2_4.res.st.regs.get .x22).eval s = _
  simp only [v2_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_2_4_24 (s : MachineState) : (v2_4.res.toState s).getReg .x24=(0#64 ||| (0#64 <<< 32)) := by
  change (v2_4.res.st.regs.get .x24).eval s = _
  simp only [v2_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_3_0_22 (s : MachineState) : (v3_0.res.toState s).getReg .x22=((extractWord32 (s.getMem (s.getReg .x26)) 0).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x26)) 1).zeroExtend 64 <<< 32)) := by
  change (v3_0.res.st.regs.get .x22).eval s = _
  simp only [v3_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_3_0_24 (s : MachineState) : (v3_0.res.toState s).getReg .x24=((extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 0).zeroExtend 64 ||| (0#64 <<< 32)) := by
  change (v3_0.res.st.regs.get .x24).eval s = _
  simp only [v3_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_3_4_22 (s : MachineState) : (v3_4.res.toState s).getReg .x22=((extractWord32 (s.getMem (s.getReg .x26)) 1).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 0).zeroExtend 64 <<< 32)) := by
  change (v3_4.res.st.regs.get .x22).eval s = _
  simp only [v3_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_3_4_24 (s : MachineState) : (v3_4.res.toState s).getReg .x24=((extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 1).zeroExtend 64 ||| (0#64 <<< 32)) := by
  change (v3_4.res.st.regs.get .x24).eval s = _
  simp only [v3_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_4_0_22 (s : MachineState) : (v4_0.res.toState s).getReg .x22=((extractWord32 (s.getMem (s.getReg .x26)) 0).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x26)) 1).zeroExtend 64 <<< 32)) := by
  change (v4_0.res.st.regs.get .x22).eval s = _
  simp only [v4_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_4_0_24 (s : MachineState) : (v4_0.res.toState s).getReg .x24=((extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 0).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 1).zeroExtend 64 <<< 32)) := by
  change (v4_0.res.st.regs.get .x24).eval s = _
  simp only [v4_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_4_4_22 (s : MachineState) : (v4_4.res.toState s).getReg .x22=((extractWord32 (s.getMem (s.getReg .x26)) 1).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 0).zeroExtend 64 <<< 32)) := by
  change (v4_4.res.st.regs.get .x22).eval s = _
  simp only [v4_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_4_4_24 (s : MachineState) : (v4_4.res.toState s).getReg .x24=((extractWord32 (s.getMem (s.getReg .x26 + 8#64)) 1).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x26 + 16#64)) 0).zeroExtend 64 <<< 32)) := by
  change (v4_4.res.st.regs.get .x24).eval s = _
  simp only [v4_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
#print axioms value_4_4_22
#print axioms value_4_4_24
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs1Values
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs2
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
def siteWords : List OpLine := [(0x21d4#64,0x00070293#32),(0x21d8#64,0x43fbd893#32),(0x21dc#64,0x00e8f733#32),(0x21e0#64,0x0132e9b3#32),(0x21e4#64,0x009764b3#32),(0x21e8#64,0x020a0a13#32),(0x21ec#64,0x004a8a93#32),(0x21f0#64,0x034b0e63#32),(0x21f4#64,0x000ae283#32),(0x21f8#64,0xfc0a0b93#32),(0x21fc#64,0x01429733#32),(0x2200#64,0xfc0bdae3#32),(0x2204#64,0xfffa4893#32),(0x2208#64,0x0012d293#32),(0x220c#64,0x0112d2b3#32),(0x2210#64,0xfc9ff06f#32)]
theorem locatedSite : Located signImage siteWords := by
  intro x hx
  simp only [siteWords,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1141 [0x00070293#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1142 [0x43fbd893#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1143 [0x00e8f733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1144 [0x0132e9b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1145 [0x009764b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1146 [0x020a0a13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1147 [0x004a8a93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1148 [0x034b0e63#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1149 [0x000ae283#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1150 [0xfc0a0b93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1151 [0x01429733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1152 [0xfc0bdae3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1153 [0xfffa4893#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1154 [0x0012d293#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1155 [0x0112d2b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1156 [0xfc9ff06f#32] (by decide) (by decide +kernel)
def t1 : List OpLine := [(0x21f4#64,0x000ae283#32),(0x21f8#64,0xfc0a0b93#32),(0x21fc#64,0x01429733#32),(0x2200#64,0xfc0bdae3#32),(0x2204#64,0xfffa4893#32),(0x2208#64,0x0012d293#32),(0x220c#64,0x0112d2b3#32),(0x2210#64,0xfc9ff06f#32),(0x21d8#64,0x43fbd893#32),(0x21dc#64,0x00e8f733#32),(0x21e0#64,0x0132e9b3#32),(0x21e4#64,0x009764b3#32),(0x21e8#64,0x020a0a13#32),(0x21ec#64,0x004a8a93#32),(0x21f0#64,0x034b0e63#32)]
theorem t1Located : Located signImage t1 := fun x hx=>locatedSite x ((show t1 ⊆ siteWords by decide) hx)
def i1_0 : SymState := ⟨(((((RegFile.init.set .x20 (.c 0#64)).set .x22 (.c 32#64)).set .x9 (.c 0#64)).set .x19 (.c 0#64)).set .x21 (.reg .x21)),[],[]⟩
shrincs_block v1_0 := traceRun {noAlias:=true} t1 0x21f4#64 i1_0
theorem v1_0_steps (s : MachineState) (safe : v1_0.res.obligs s) :
    Steps signImage (i1_0.toState s 0x21f4#64) 15 15 (v1_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t1Located v1_0 ((Oblig.all_iff ..).mp safe)).1
theorem v1_0_exit (s : MachineState) : (v1_0.res.toState s).pc=0x222c#64 ∧ (∀ a, (v1_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i1_4 : SymState := ⟨(((((RegFile.init.set .x20 (.c 0#64)).set .x22 (.c 32#64)).set .x9 (.c 0#64)).set .x19 (.c 0#64)).set .x21 (.bin .add (.reg .x21) (.c 4#64))),[],[]⟩
shrincs_block v1_4 := traceRun {noAlias:=true} t1 0x21f4#64 i1_4
theorem v1_4_steps (s : MachineState) (safe : v1_4.res.obligs s) :
    Steps signImage (i1_4.toState s 0x21f4#64) 15 15 (v1_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t1Located v1_4 ((Oblig.all_iff ..).mp safe)).1
theorem v1_4_exit (s : MachineState) : (v1_4.res.toState s).pc=0x222c#64 ∧ (∀ a, (v1_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def t2 : List OpLine := [(0x21f4#64,0x000ae283#32),(0x21f8#64,0xfc0a0b93#32),(0x21fc#64,0x01429733#32),(0x2200#64,0xfc0bdae3#32),(0x2204#64,0xfffa4893#32),(0x2208#64,0x0012d293#32),(0x220c#64,0x0112d2b3#32),(0x2210#64,0xfc9ff06f#32),(0x21d8#64,0x43fbd893#32),(0x21dc#64,0x00e8f733#32),(0x21e0#64,0x0132e9b3#32),(0x21e4#64,0x009764b3#32),(0x21e8#64,0x020a0a13#32),(0x21ec#64,0x004a8a93#32),(0x21f0#64,0x034b0e63#32),(0x21f4#64,0x000ae283#32),(0x21f8#64,0xfc0a0b93#32),(0x21fc#64,0x01429733#32),(0x2200#64,0xfc0bdae3#32),(0x2204#64,0xfffa4893#32),(0x2208#64,0x0012d293#32),(0x220c#64,0x0112d2b3#32),(0x2210#64,0xfc9ff06f#32),(0x21d8#64,0x43fbd893#32),(0x21dc#64,0x00e8f733#32),(0x21e0#64,0x0132e9b3#32),(0x21e4#64,0x009764b3#32),(0x21e8#64,0x020a0a13#32),(0x21ec#64,0x004a8a93#32),(0x21f0#64,0x034b0e63#32)]
theorem t2Located : Located signImage t2 := fun x hx=>locatedSite x ((show t2 ⊆ siteWords by decide) hx)
def i2_0 : SymState := ⟨(((((RegFile.init.set .x20 (.c 0#64)).set .x22 (.c 64#64)).set .x9 (.c 0#64)).set .x19 (.c 0#64)).set .x21 (.reg .x21)),[],[]⟩
shrincs_block v2_0 := traceRun {noAlias:=true} t2 0x21f4#64 i2_0
theorem v2_0_steps (s : MachineState) (safe : v2_0.res.obligs s) :
    Steps signImage (i2_0.toState s 0x21f4#64) 30 30 (v2_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t2Located v2_0 ((Oblig.all_iff ..).mp safe)).1
theorem v2_0_exit (s : MachineState) : (v2_0.res.toState s).pc=0x222c#64 ∧ (∀ a, (v2_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i2_4 : SymState := ⟨(((((RegFile.init.set .x20 (.c 0#64)).set .x22 (.c 64#64)).set .x9 (.c 0#64)).set .x19 (.c 0#64)).set .x21 (.bin .add (.reg .x21) (.c 4#64))),[],[]⟩
shrincs_block v2_4 := traceRun {noAlias:=true} t2 0x21f4#64 i2_4
theorem v2_4_steps (s : MachineState) (safe : v2_4.res.obligs s) :
    Steps signImage (i2_4.toState s 0x21f4#64) 30 30 (v2_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t2Located v2_4 ((Oblig.all_iff ..).mp safe)).1
theorem v2_4_exit (s : MachineState) : (v2_4.res.toState s).pc=0x222c#64 ∧ (∀ a, (v2_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def t3 : List OpLine := [(0x21f4#64,0x000ae283#32),(0x21f8#64,0xfc0a0b93#32),(0x21fc#64,0x01429733#32),(0x2200#64,0xfc0bdae3#32),(0x2204#64,0xfffa4893#32),(0x2208#64,0x0012d293#32),(0x220c#64,0x0112d2b3#32),(0x2210#64,0xfc9ff06f#32),(0x21d8#64,0x43fbd893#32),(0x21dc#64,0x00e8f733#32),(0x21e0#64,0x0132e9b3#32),(0x21e4#64,0x009764b3#32),(0x21e8#64,0x020a0a13#32),(0x21ec#64,0x004a8a93#32),(0x21f0#64,0x034b0e63#32),(0x21f4#64,0x000ae283#32),(0x21f8#64,0xfc0a0b93#32),(0x21fc#64,0x01429733#32),(0x2200#64,0xfc0bdae3#32),(0x2204#64,0xfffa4893#32),(0x2208#64,0x0012d293#32),(0x220c#64,0x0112d2b3#32),(0x2210#64,0xfc9ff06f#32),(0x21d8#64,0x43fbd893#32),(0x21dc#64,0x00e8f733#32),(0x21e0#64,0x0132e9b3#32),(0x21e4#64,0x009764b3#32),(0x21e8#64,0x020a0a13#32),(0x21ec#64,0x004a8a93#32),(0x21f0#64,0x034b0e63#32),(0x21f4#64,0x000ae283#32),(0x21f8#64,0xfc0a0b93#32),(0x21fc#64,0x01429733#32),(0x2200#64,0xfc0bdae3#32),(0x21d4#64,0x00070293#32),(0x21d8#64,0x43fbd893#32),(0x21dc#64,0x00e8f733#32),(0x21e0#64,0x0132e9b3#32),(0x21e4#64,0x009764b3#32),(0x21e8#64,0x020a0a13#32),(0x21ec#64,0x004a8a93#32),(0x21f0#64,0x034b0e63#32)]
theorem t3Located : Located signImage t3 := fun x hx=>locatedSite x ((show t3 ⊆ siteWords by decide) hx)
def i3_0 : SymState := ⟨(((((RegFile.init.set .x20 (.c 0#64)).set .x22 (.c 96#64)).set .x9 (.c 0#64)).set .x19 (.c 0#64)).set .x21 (.reg .x21)),[],[]⟩
shrincs_block v3_0 := traceRun {noAlias:=true} t3 0x21f4#64 i3_0
theorem v3_0_steps (s : MachineState) (safe : v3_0.res.obligs s) :
    Steps signImage (i3_0.toState s 0x21f4#64) 42 42 (v3_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t3Located v3_0 ((Oblig.all_iff ..).mp safe)).1
theorem v3_0_exit (s : MachineState) : (v3_0.res.toState s).pc=0x222c#64 ∧ (∀ a, (v3_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i3_4 : SymState := ⟨(((((RegFile.init.set .x20 (.c 0#64)).set .x22 (.c 96#64)).set .x9 (.c 0#64)).set .x19 (.c 0#64)).set .x21 (.bin .add (.reg .x21) (.c 4#64))),[],[]⟩
shrincs_block v3_4 := traceRun {noAlias:=true} t3 0x21f4#64 i3_4
theorem v3_4_steps (s : MachineState) (safe : v3_4.res.obligs s) :
    Steps signImage (i3_4.toState s 0x21f4#64) 42 42 (v3_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t3Located v3_4 ((Oblig.all_iff ..).mp safe)).1
theorem v3_4_exit (s : MachineState) : (v3_4.res.toState s).pc=0x222c#64 ∧ (∀ a, (v3_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def t4 : List OpLine := [(0x21f4#64,0x000ae283#32),(0x21f8#64,0xfc0a0b93#32),(0x21fc#64,0x01429733#32),(0x2200#64,0xfc0bdae3#32),(0x2204#64,0xfffa4893#32),(0x2208#64,0x0012d293#32),(0x220c#64,0x0112d2b3#32),(0x2210#64,0xfc9ff06f#32),(0x21d8#64,0x43fbd893#32),(0x21dc#64,0x00e8f733#32),(0x21e0#64,0x0132e9b3#32),(0x21e4#64,0x009764b3#32),(0x21e8#64,0x020a0a13#32),(0x21ec#64,0x004a8a93#32),(0x21f0#64,0x034b0e63#32),(0x21f4#64,0x000ae283#32),(0x21f8#64,0xfc0a0b93#32),(0x21fc#64,0x01429733#32),(0x2200#64,0xfc0bdae3#32),(0x2204#64,0xfffa4893#32),(0x2208#64,0x0012d293#32),(0x220c#64,0x0112d2b3#32),(0x2210#64,0xfc9ff06f#32),(0x21d8#64,0x43fbd893#32),(0x21dc#64,0x00e8f733#32),(0x21e0#64,0x0132e9b3#32),(0x21e4#64,0x009764b3#32),(0x21e8#64,0x020a0a13#32),(0x21ec#64,0x004a8a93#32),(0x21f0#64,0x034b0e63#32),(0x21f4#64,0x000ae283#32),(0x21f8#64,0xfc0a0b93#32),(0x21fc#64,0x01429733#32),(0x2200#64,0xfc0bdae3#32),(0x21d4#64,0x00070293#32),(0x21d8#64,0x43fbd893#32),(0x21dc#64,0x00e8f733#32),(0x21e0#64,0x0132e9b3#32),(0x21e4#64,0x009764b3#32),(0x21e8#64,0x020a0a13#32),(0x21ec#64,0x004a8a93#32),(0x21f0#64,0x034b0e63#32),(0x21f4#64,0x000ae283#32),(0x21f8#64,0xfc0a0b93#32),(0x21fc#64,0x01429733#32),(0x2200#64,0xfc0bdae3#32),(0x21d4#64,0x00070293#32),(0x21d8#64,0x43fbd893#32),(0x21dc#64,0x00e8f733#32),(0x21e0#64,0x0132e9b3#32),(0x21e4#64,0x009764b3#32),(0x21e8#64,0x020a0a13#32),(0x21ec#64,0x004a8a93#32),(0x21f0#64,0x034b0e63#32)]
theorem t4Located : Located signImage t4 := fun x hx=>locatedSite x ((show t4 ⊆ siteWords by decide) hx)
def i4_0 : SymState := ⟨(((((RegFile.init.set .x20 (.c 0#64)).set .x22 (.c 128#64)).set .x9 (.c 0#64)).set .x19 (.c 0#64)).set .x21 (.reg .x21)),[],[]⟩
shrincs_block v4_0 := traceRun {noAlias:=true} t4 0x21f4#64 i4_0
theorem v4_0_steps (s : MachineState) (safe : v4_0.res.obligs s) :
    Steps signImage (i4_0.toState s 0x21f4#64) 54 54 (v4_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t4Located v4_0 ((Oblig.all_iff ..).mp safe)).1
theorem v4_0_exit (s : MachineState) : (v4_0.res.toState s).pc=0x222c#64 ∧ (∀ a, (v4_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i4_4 : SymState := ⟨(((((RegFile.init.set .x20 (.c 0#64)).set .x22 (.c 128#64)).set .x9 (.c 0#64)).set .x19 (.c 0#64)).set .x21 (.bin .add (.reg .x21) (.c 4#64))),[],[]⟩
shrincs_block v4_4 := traceRun {noAlias:=true} t4 0x21f4#64 i4_4
theorem v4_4_steps (s : MachineState) (safe : v4_4.res.obligs s) :
    Steps signImage (i4_4.toState s 0x21f4#64) 54 54 (v4_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t4Located v4_4 ((Oblig.all_iff ..).mp safe)).1
theorem v4_4_exit (s : MachineState) : (v4_4.res.toState s).pc=0x222c#64 ∧ (∀ a, (v4_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
#print axioms v4_4_steps
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs2
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs2Values
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs2
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LimbBits
set_option linter.unusedSimpArgs false
theorem value_1_0_9 (s : MachineState) : (v1_0.res.toState s).getReg .x9=((extractWord32 (s.getMem (s.getReg .x21)) 0).zeroExtend 64 ||| (0#64 <<< 32)) := by
  change (v1_0.res.st.regs.get .x9).eval s = _
  simp only [v1_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_1_0_19 (s : MachineState) : (v1_0.res.toState s).getReg .x19=(0#64 ||| (0#64 <<< 32)) := by
  change (v1_0.res.st.regs.get .x19).eval s = _
  simp only [v1_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_1_4_9 (s : MachineState) : (v1_4.res.toState s).getReg .x9=((extractWord32 (s.getMem (s.getReg .x21)) 1).zeroExtend 64 ||| (0#64 <<< 32)) := by
  change (v1_4.res.st.regs.get .x9).eval s = _
  simp only [v1_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_1_4_19 (s : MachineState) : (v1_4.res.toState s).getReg .x19=(0#64 ||| (0#64 <<< 32)) := by
  change (v1_4.res.st.regs.get .x19).eval s = _
  simp only [v1_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_2_0_9 (s : MachineState) : (v2_0.res.toState s).getReg .x9=((extractWord32 (s.getMem (s.getReg .x21)) 0).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x21)) 1).zeroExtend 64 <<< 32)) := by
  change (v2_0.res.st.regs.get .x9).eval s = _
  simp only [v2_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_2_0_19 (s : MachineState) : (v2_0.res.toState s).getReg .x19=(0#64 ||| (0#64 <<< 32)) := by
  change (v2_0.res.st.regs.get .x19).eval s = _
  simp only [v2_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_2_4_9 (s : MachineState) : (v2_4.res.toState s).getReg .x9=((extractWord32 (s.getMem (s.getReg .x21)) 1).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 0).zeroExtend 64 <<< 32)) := by
  change (v2_4.res.st.regs.get .x9).eval s = _
  simp only [v2_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_2_4_19 (s : MachineState) : (v2_4.res.toState s).getReg .x19=(0#64 ||| (0#64 <<< 32)) := by
  change (v2_4.res.st.regs.get .x19).eval s = _
  simp only [v2_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_3_0_9 (s : MachineState) : (v3_0.res.toState s).getReg .x9=((extractWord32 (s.getMem (s.getReg .x21)) 0).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x21)) 1).zeroExtend 64 <<< 32)) := by
  change (v3_0.res.st.regs.get .x9).eval s = _
  simp only [v3_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_3_0_19 (s : MachineState) : (v3_0.res.toState s).getReg .x19=((extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 0).zeroExtend 64 ||| (0#64 <<< 32)) := by
  change (v3_0.res.st.regs.get .x19).eval s = _
  simp only [v3_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_3_4_9 (s : MachineState) : (v3_4.res.toState s).getReg .x9=((extractWord32 (s.getMem (s.getReg .x21)) 1).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 0).zeroExtend 64 <<< 32)) := by
  change (v3_4.res.st.regs.get .x9).eval s = _
  simp only [v3_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_3_4_19 (s : MachineState) : (v3_4.res.toState s).getReg .x19=((extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 1).zeroExtend 64 ||| (0#64 <<< 32)) := by
  change (v3_4.res.st.regs.get .x19).eval s = _
  simp only [v3_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_4_0_9 (s : MachineState) : (v4_0.res.toState s).getReg .x9=((extractWord32 (s.getMem (s.getReg .x21)) 0).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x21)) 1).zeroExtend 64 <<< 32)) := by
  change (v4_0.res.st.regs.get .x9).eval s = _
  simp only [v4_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_4_0_19 (s : MachineState) : (v4_0.res.toState s).getReg .x19=((extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 0).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 1).zeroExtend 64 <<< 32)) := by
  change (v4_0.res.st.regs.get .x19).eval s = _
  simp only [v4_0.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_4_4_9 (s : MachineState) : (v4_4.res.toState s).getReg .x9=((extractWord32 (s.getMem (s.getReg .x21)) 1).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 0).zeroExtend 64 <<< 32)) := by
  change (v4_4.res.st.regs.get .x9).eval s = _
  simp only [v4_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
theorem value_4_4_19 (s : MachineState) : (v4_4.res.toState s).getReg .x19=((extractWord32 (s.getMem (s.getReg .x21 + 8#64)) 1).zeroExtend 64 ||| ((extractWord32 (s.getMem (s.getReg .x21 + 16#64)) 0).zeroExtend 64 <<< 32)) := by
  change (v4_4.res.st.regs.get .x19).eval s = _
  simp only [v4_4.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,LoadKind.fromWord]
  simp [BitVec.toNat_ofNat,clear32,clear64,mask64,BitVec.or_comm,BitVec.or_assoc]
#print axioms value_4_4_9
#print axioms value_4_4_19
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLimbs2Values
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignReflect0
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev rawValue (s : MachineState) := pairNat (s.getReg .x31) (s.getReg .x8)
abbrev rowTotal (s : MachineState) := pairNat (s.getReg .x29) (s.getReg .x30)

private theorem unpack {a : Option (Result × List Guard)} {r : Result} {g : List Guard}
    (hr : a.map Prod.fst=some r) (hg : (a.map Prod.snd).getD []=g) : a=some (r,g) := by
  cases a with
  | none => cases hr
  | some p => obtain ⟨x,y⟩:=p; simp_all

def directTape : List OpLine := [(0x2030#64,0x00f97a63#32)]
private theorem direct_located : Located signImage directTape := by
  intro x hx
  simp only [directTape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1036 [0x00f97a63#32] (by decide) (by decide +kernel)
shrincs_block directResult := (branchRun {noAlias:=true} 0x2044#64 directTape SymState.init).map Prod.fst
wots_guards directGuards := ((branchRun {noAlias:=true} 0x2044#64 directTape SymState.init).map Prod.snd).getD []
theorem direct_run (s : MachineState) (p : s.pc = 0x2030#64)
    (branch : (s.getReg .x18).ult (s.getReg .x15)=false) (order : rawValue s≤rowTotal s) :
    let t:=directResult.res.toState s
    Steps signImage s 1 1 t ∧ t.pc=0x2044#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧
    pairNat (t.getReg .x31) (t.getReg .x8)=rawValue s := by
  have guard : GuardsHold s directGuards.val := by
    intro x hx
    simp only [directGuards.val,List.mem_singleton] at hx
    subst x
    change (if !(s.getReg .x18).ult (s.getReg .x15) then 8260#64 else 8244#64) = _
    simp [branch]
  have st:=(branchRun_sound _ _ s _ _ _ _ _ direct_located (unpack directResult directGuards)
    (fun o ho=>by change o∈[] at ho;cases ho) guard).1
  change Steps signImage (SymState.init.toState s 8240#64) 1 1 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_⟩
  rfl
def reflectedTape : List OpLine := [(0x2030#64,0x00f97a63#32),(0x2034#64,0x01feb733#32),(0x2038#64,0x408f0433#32),(0x203c#64,0x40e40433#32),(0x2040#64,0x41fe8fb3#32)]
private theorem reflected_located : Located signImage reflectedTape := by
  intro x hx
  simp only [reflectedTape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1036 [0x00f97a63#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1037 [0x01feb733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1038 [0x408f0433#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1039 [0x40e40433#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1040 [0x41fe8fb3#32] (by decide) (by decide +kernel)
shrincs_block reflectedResult := (branchRun {noAlias:=true} 0x2044#64 reflectedTape SymState.init).map Prod.fst
wots_guards reflectedGuards := ((branchRun {noAlias:=true} 0x2044#64 reflectedTape SymState.init).map Prod.snd).getD []
theorem reflected_run (s : MachineState) (p : s.pc = 0x2030#64)
    (branch : (s.getReg .x18).ult (s.getReg .x15)=true) (order : rawValue s≤rowTotal s) :
    let t:=reflectedResult.res.toState s
    Steps signImage s 5 5 t ∧ t.pc=0x2044#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧
    pairNat (t.getReg .x31) (t.getReg .x8)=rowTotal s-rawValue s := by
  have guard : GuardsHold s reflectedGuards.val := by
    intro x hx
    simp only [reflectedGuards.val,List.mem_singleton] at hx
    subst x
    change (if !(s.getReg .x18).ult (s.getReg .x15) then 8260#64 else 8244#64) = _
    simp [branch]
  have st:=(branchRun_sound _ _ s _ _ _ _ _ reflected_located (unpack reflectedResult reflectedGuards)
    (fun o ho=>by change o∈[] at ho;cases ho) guard).1
  change Steps signImage (SymState.init.toState s 8240#64) 5 5 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_⟩
  have c : (if (s.getReg .x29).ult (s.getReg .x31) then (1:Word) else 0)=borrow (s.getReg .x29) (s.getReg .x31) := by simp [borrow,BitVec.ult]
  change pairNat (s.getReg .x29-s.getReg .x31) (s.getReg .x30-s.getReg .x8-(if (s.getReg .x29).ult (s.getReg .x31) then 1 else 0))=_
  rw [c];exact pair_sub _ _ _ _ order
#print axioms reflected_run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignReflect0
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignReflect1
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev rawValue (s : MachineState) := pairNat (s.getReg .x22) (s.getReg .x24)
abbrev rowTotal (s : MachineState) := pairNat (s.getReg .x29) (s.getReg .x30)

private theorem unpack {a : Option (Result × List Guard)} {r : Result} {g : List Guard}
    (hr : a.map Prod.fst=some r) (hg : (a.map Prod.snd).getD []=g) : a=some (r,g) := by
  cases a with
  | none => cases hr
  | some p => obtain ⟨x,y⟩:=p; simp_all

def directTape : List OpLine := [(0x2188#64,0x015bfa63#32)]
private theorem direct_located : Located signImage directTape := by
  intro x hx
  simp only [directTape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1122 [0x015bfa63#32] (by decide) (by decide +kernel)
shrincs_block directResult := (branchRun {noAlias:=true} 0x219c#64 directTape SymState.init).map Prod.fst
wots_guards directGuards := ((branchRun {noAlias:=true} 0x219c#64 directTape SymState.init).map Prod.snd).getD []
theorem direct_run (s : MachineState) (p : s.pc = 0x2188#64)
    (branch : (s.getReg .x23).ult (s.getReg .x21)=false) (order : rawValue s≤rowTotal s) :
    let t:=directResult.res.toState s
    Steps signImage s 1 1 t ∧ t.pc=0x219c#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧
    pairNat (t.getReg .x22) (t.getReg .x24)=rawValue s := by
  have guard : GuardsHold s directGuards.val := by
    intro x hx
    simp only [directGuards.val,List.mem_singleton] at hx
    subst x
    change (if !(s.getReg .x23).ult (s.getReg .x21) then 8604#64 else 8588#64) = _
    simp [branch]
  have st:=(branchRun_sound _ _ s _ _ _ _ _ direct_located (unpack directResult directGuards)
    (fun o ho=>by change o∈[] at ho;cases ho) guard).1
  change Steps signImage (SymState.init.toState s 8584#64) 1 1 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_⟩
  rfl
def reflectedTape : List OpLine := [(0x2188#64,0x015bfa63#32),(0x218c#64,0x016eb733#32),(0x2190#64,0x418f02b3#32),(0x2194#64,0x40e28c33#32),(0x2198#64,0x416e8b33#32)]
private theorem reflected_located : Located signImage reflectedTape := by
  intro x hx
  simp only [reflectedTape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1122 [0x015bfa63#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1123 [0x016eb733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1124 [0x418f02b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1125 [0x40e28c33#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1126 [0x416e8b33#32] (by decide) (by decide +kernel)
shrincs_block reflectedResult := (branchRun {noAlias:=true} 0x219c#64 reflectedTape SymState.init).map Prod.fst
wots_guards reflectedGuards := ((branchRun {noAlias:=true} 0x219c#64 reflectedTape SymState.init).map Prod.snd).getD []
theorem reflected_run (s : MachineState) (p : s.pc = 0x2188#64)
    (branch : (s.getReg .x23).ult (s.getReg .x21)=true) (order : rawValue s≤rowTotal s) :
    let t:=reflectedResult.res.toState s
    Steps signImage s 5 5 t ∧ t.pc=0x219c#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧
    pairNat (t.getReg .x22) (t.getReg .x24)=rowTotal s-rawValue s := by
  have guard : GuardsHold s reflectedGuards.val := by
    intro x hx
    simp only [reflectedGuards.val,List.mem_singleton] at hx
    subst x
    change (if !(s.getReg .x23).ult (s.getReg .x21) then 8604#64 else 8588#64) = _
    simp [branch]
  have st:=(branchRun_sound _ _ s _ _ _ _ _ reflected_located (unpack reflectedResult reflectedGuards)
    (fun o ho=>by change o∈[] at ho;cases ho) guard).1
  change Steps signImage (SymState.init.toState s 8584#64) 5 5 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_⟩
  have c : (if (s.getReg .x29).ult (s.getReg .x22) then (1:Word) else 0)=borrow (s.getReg .x29) (s.getReg .x22) := by simp [borrow,BitVec.ult]
  change pairNat (s.getReg .x29-s.getReg .x22) (s.getReg .x30-s.getReg .x24-(if (s.getReg .x29).ult (s.getReg .x22) then 1 else 0))=_
  rw [c];exact pair_sub _ _ _ _ order
#print axioms reflected_run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignReflect1
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignReflect2
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev rawValue (s : MachineState) := pairNat (s.getReg .x9) (s.getReg .x19)
abbrev rowTotal (s : MachineState) := pairNat (s.getReg .x29) (s.getReg .x30)

private theorem unpack {a : Option (Result × List Guard)} {r : Result} {g : List Guard}
    (hr : a.map Prod.fst=some r) (hg : (a.map Prod.snd).getD []=g) : a=some (r,g) := by
  cases a with
  | none => cases hr
  | some p => obtain ⟨x,y⟩:=p; simp_all

def directTape : List OpLine := [(0x222c#64,0x00f97a63#32),(0x2240#64,0x00048e93#32),(0x2244#64,0x00098f13#32),(0x2248#64,0xce9ff06f#32)]
private theorem direct_located : Located signImage directTape := by
  intro x hx
  simp only [directTape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1163 [0x00f97a63#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1168 [0x00048e93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1169 [0x00098f13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1170 [0xce9ff06f#32] (by decide) (by decide +kernel)
shrincs_block directResult := (branchRun {noAlias:=true} 0x1f30#64 directTape SymState.init).map Prod.fst
wots_guards directGuards := ((branchRun {noAlias:=true} 0x1f30#64 directTape SymState.init).map Prod.snd).getD []
theorem direct_run (s : MachineState) (p : s.pc = 0x222c#64)
    (branch : (s.getReg .x18).ult (s.getReg .x15)=false) (order : rawValue s≤rowTotal s) :
    let t:=directResult.res.toState s
    Steps signImage s 4 4 t ∧ t.pc=0x1f30#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧
    pairNat (t.getReg .x29) (t.getReg .x30)=rawValue s := by
  have guard : GuardsHold s directGuards.val := by
    intro x hx
    simp only [directGuards.val,List.mem_singleton] at hx
    subst x
    change (if !(s.getReg .x18).ult (s.getReg .x15) then 8768#64 else 8752#64) = _
    simp [branch]
  have st:=(branchRun_sound _ _ s _ _ _ _ _ direct_located (unpack directResult directGuards)
    (fun o ho=>by change o∈[] at ho;cases ho) guard).1
  change Steps signImage (SymState.init.toState s 8748#64) 4 4 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_⟩
  rfl
def reflectedTape : List OpLine := [(0x222c#64,0x00f97a63#32),(0x2230#64,0x009eb733#32),(0x2234#64,0x413f08b3#32),(0x2238#64,0x40e889b3#32),(0x223c#64,0x409e84b3#32),(0x2240#64,0x00048e93#32),(0x2244#64,0x00098f13#32),(0x2248#64,0xce9ff06f#32)]
private theorem reflected_located : Located signImage reflectedTape := by
  intro x hx
  simp only [reflectedTape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1163 [0x00f97a63#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1164 [0x009eb733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1165 [0x413f08b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1166 [0x40e889b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1167 [0x409e84b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1168 [0x00048e93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1169 [0x00098f13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 1170 [0xce9ff06f#32] (by decide) (by decide +kernel)
shrincs_block reflectedResult := (branchRun {noAlias:=true} 0x1f30#64 reflectedTape SymState.init).map Prod.fst
wots_guards reflectedGuards := ((branchRun {noAlias:=true} 0x1f30#64 reflectedTape SymState.init).map Prod.snd).getD []
theorem reflected_run (s : MachineState) (p : s.pc = 0x222c#64)
    (branch : (s.getReg .x18).ult (s.getReg .x15)=true) (order : rawValue s≤rowTotal s) :
    let t:=reflectedResult.res.toState s
    Steps signImage s 8 8 t ∧ t.pc=0x1f30#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧
    pairNat (t.getReg .x29) (t.getReg .x30)=rowTotal s-rawValue s := by
  have guard : GuardsHold s reflectedGuards.val := by
    intro x hx
    simp only [reflectedGuards.val,List.mem_singleton] at hx
    subst x
    change (if !(s.getReg .x18).ult (s.getReg .x15) then 8768#64 else 8752#64) = _
    simp [branch]
  have st:=(branchRun_sound _ _ s _ _ _ _ _ reflected_located (unpack reflectedResult reflectedGuards)
    (fun o ho=>by change o∈[] at ho;cases ho) guard).1
  change Steps signImage (SymState.init.toState s 8748#64) 8 8 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_⟩
  have c : (if (s.getReg .x29).ult (s.getReg .x9) then (1:Word) else 0)=borrow (s.getReg .x29) (s.getReg .x9) := by simp [borrow,BitVec.ult]
  change pairNat (s.getReg .x29-s.getReg .x9) (s.getReg .x30-s.getReg .x19-(if (s.getReg .x29).ult (s.getReg .x9) then 1 else 0))=_
  rw [c];exact pair_sub _ _ _ _ order
#print axioms reflected_run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignReflect2
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignRerank
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def frame (r : Reg) := r≠.x11 ∧ r≠.x12 ∧ r≠.x14 ∧ r≠.x16 ∧ r≠.x17
def input (s : MachineState) := pairNat (s.getReg .x11) (s.getReg .x12)
def top (s : MachineState) := pairNat (s.getReg .x31) (s.getReg .x8)
def remPrefix (s : MachineState) := pairNat (s.getReg .x29) (s.getReg .x30)
def tape : List OpLine := [(7984#64,0x01f5b733#32),(7988#64,0x40860633#32),(7992#64,0x41f588b3#32),(7996#64,0x01d885b3#32),(8000#64,0x0115b8b3#32),(8004#64,0x41e70733#32),(8008#64,0x40e60633#32),(8012#64,0x00180813#32),(8016#64,0x01160633#32),(8020#64,0x2ed80c63#32)]
theorem located : Located signImage tape := by
  intro x hx
  simp only [tape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 972 [0x01f5b733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 973 [0x40860633#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 974 [0x41f588b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 975 [0x01d885b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 976 [0x0115b8b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 977 [0x41e70733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 978 [0x40e60633#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 979 [0x00180813#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 980 [0x01160633#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Sign.Code.codeAt 981 [0x2ed80c63#32] (by decide) (by decide +kernel)
private theorem unpack {a : Option (Result × List Guard)} {r : Result} {g : List Guard}
    (hr : a.map Prod.fst=some r) (hg : (a.map Prod.snd).getD []=g) : a=some (r,g) := by
  cases a with
  | none => cases hr
  | some p => obtain ⟨x,y⟩:=p; simp_all
private theorem delta (a b : Word) : (if a.ult b then (1:Word) else 0)=borrow a b := by
  simp [borrow,BitVec.ult]
shrincs_block advanceResult := (branchRun {noAlias:=true} 8024#64 tape SymState.init).map Prod.fst
wots_guards advanceGuard := ((branchRun {noAlias:=true} 8024#64 tape SymState.init).map Prod.snd).getD []
theorem advance_run (s : MachineState) (p : s.pc = 7984#64)
    (next : s.getReg .x16+1 ≠ s.getReg .x13)
    (ord : remPrefix s≤top s) (inside : top s-remPrefix s ≤ input s) :
    let t:=advanceResult.res.toState s
    Steps signImage s 10 10 t ∧ t.pc=8024#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x16=s.getReg .x16+1 ∧ input t=input s-(top s-remPrefix s) := by
  have g : GuardsHold s advanceGuard.val := by
    intro x hx
    simp only [advanceGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    change (if (s.getReg .x16+1 == s.getReg .x13) then 8780#64 else 8024#64)=8024#64
    simp [next] <;> exact next
  have st:=(branchRun_sound _ _ s _ _ _ _ _ located (unpack advanceResult advanceGuard) (fun o ho=>by change o∈[] at ho;cases ho) g).1
  change Steps signImage (SymState.init.toState s 7984#64) 10 10 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,?_⟩
  · intro r hr;cases r <;> simp [frame] at hr <;> rfl
  · let a:=s.getReg .x11;let b:=s.getReg .x12;let c:=s.getReg .x31;let d:=s.getReg .x8;let e:=s.getReg .x29;let f:=s.getReg .x30
    change pairNat ((a-c)+e) (b-d-((if a.ult c then 1 else 0)-f)+(if ((a-c)+e).ult (a-c) then 1 else 0))=_
    rw [delta,delta];exact rerank a b c d e f ord inside
shrincs_block lastResult := (branchRun {noAlias:=true} 8780#64 tape SymState.init).map Prod.fst
wots_guards lastGuard := ((branchRun {noAlias:=true} 8780#64 tape SymState.init).map Prod.snd).getD []
theorem last_run (s : MachineState) (p : s.pc = 7984#64)
    (next : s.getReg .x16+1 = s.getReg .x13)
    (ord : remPrefix s≤top s) (inside : top s-remPrefix s ≤ input s) :
    let t:=lastResult.res.toState s
    Steps signImage s 10 10 t ∧ t.pc=8780#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x16=s.getReg .x16+1 ∧ input t=input s-(top s-remPrefix s) := by
  have g : GuardsHold s lastGuard.val := by
    intro x hx
    simp only [lastGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    change (if (s.getReg .x16+1 == s.getReg .x13) then 8780#64 else 8024#64)=8780#64
    simp [next] <;> exact next
  have st:=(branchRun_sound _ _ s _ _ _ _ _ located (unpack lastResult lastGuard) (fun o ho=>by change o∈[] at ho;cases ho) g).1
  change Steps signImage (SymState.init.toState s 7984#64) 10 10 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,?_⟩
  · intro r hr;cases r <;> simp [frame] at hr <;> rfl
  · let a:=s.getReg .x11;let b:=s.getReg .x12;let c:=s.getReg .x31;let d:=s.getReg .x8;let e:=s.getReg .x29;let f:=s.getReg .x30
    change pairNat ((a-c)+e) (b-d-((if a.ult c then 1 else 0)-f)+(if ((a-c)+e).ult (a-c) then 1 else 0))=_
    rw [delta,delta];exact rerank a b c d e f ord inside
#print axioms advance_run
#print axioms last_run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignRerank
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignSearchBranch
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignCompare
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev rank (s : MachineState) := pairNat (s.getReg .x11) (s.getReg .x12)
abbrev top (s : MachineState) := pairNat (s.getReg .x31) (s.getReg .x8)
abbrev prefixValue (s : MachineState) := pairNat (s.getReg .x22) (s.getReg .x24)
abbrev preserved (r : Reg) := r ≠ .x14 ∧ r ≠ .x17 ∧ r ≠ .x18 ∧ r ≠ .x19

theorem delta (s : MachineState) (ord : prefixValue s ≤ top s) :
    pairNat (low s) (high s)=top s-prefixValue s := by
  have carry : (if (s.getReg .x31).ult (s.getReg .x22) then (1:Word) else 0)=borrow (s.getReg .x31) (s.getReg .x22) := by
    simp [borrow,BitVec.ult]
  unfold low high
  rw [carry]
  exact pair_sub _ _ _ _ ord


theorem highLower_preserves (s : MachineState) :
    (∀ a, (highLowerResult.res.toState s).getMem a=s.getMem a) ∧
    ∀ r, preserved r → (highLowerResult.res.toState s).getReg r=s.getReg r := by
  refine ⟨fun _=>rfl,?_⟩
  intro r hr
  cases r <;> simp [preserved] at hr <;> rfl

theorem highUpper_preserves (s : MachineState) :
    (∀ a, (highUpperResult.res.toState s).getMem a=s.getMem a) ∧
    ∀ r, preserved r → (highUpperResult.res.toState s).getReg r=s.getReg r := by
  refine ⟨fun _=>rfl,?_⟩
  intro r hr
  cases r <;> simp [preserved] at hr <;> rfl

theorem lowLower_preserves (s : MachineState) :
    (∀ a, (lowLowerResult.res.toState s).getMem a=s.getMem a) ∧
    ∀ r, preserved r → (lowLowerResult.res.toState s).getReg r=s.getReg r := by
  refine ⟨fun _=>rfl,?_⟩
  intro r hr
  cases r <;> simp [preserved] at hr <;> rfl

theorem lowUpper_preserves (s : MachineState) :
    (∀ a, (lowUpperResult.res.toState s).getMem a=s.getMem a) ∧
    ∀ r, preserved r → (lowUpperResult.res.toState s).getReg r=s.getReg r := by
  refine ⟨fun _=>rfl,?_⟩
  intro r hr
  cases r <;> simp [preserved] at hr <;> rfl

/-- The selected ELF implements the integer comparison for every rank and every pair of ordered physical CDFs. -/
theorem run (s : MachineState) (pc : s.pc = 0x219c#64) (ord : prefixValue s ≤ top s)
    (midpos : 0<(s.getReg .x20).toNat) (midcap : (s.getReg .x20).toNat<128) :
    ∃ (n : Nat) (t : MachineState), n≤10 ∧ Steps signImage s n n t ∧ t.pc=0x20bc#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,preserved r→t.getReg r=s.getReg r) ∧
      (t.getReg .x19).toNat=(if top s-prefixValue s≤rank s then (s.getReg .x20).toNat else (s.getReg .x19).toNat) ∧
      (t.getReg .x18).toNat=(if top s-prefixValue s≤rank s then (s.getReg .x18).toNat else (s.getReg .x20).toNat-1) := by
  have cmp : rank s<top s-prefixValue s ↔ (s.getReg .x12).toNat<(high s).toNat ∨
      (s.getReg .x12=high s ∧ (s.getReg .x11).toNat<(low s).toNat) := by
    rw [← delta s ord];exact pair_lt _ _ _ _
  by_cases eq : high s=s.getReg .x12
  · have eqn:=congrArg BitVec.toNat eq
    by_cases small : (s.getReg .x11).toNat<(low s).toNat
    · have bit : (s.getReg .x11).ult (low s)=true := by simpa [BitVec.ult] using small
      have h := cmp.2 (Or.inr ⟨eq.symm,small⟩)
      have chosen : ¬top s-prefixValue s≤rank s := by omega
      obtain ⟨hp,hl,hr⟩:=lowUpper_post s
      refine ⟨10,_,by decide,lowUpper_steps s pc (lowUpper_guards s eq bit),hp,(lowUpper_preserves s).1,(lowUpper_preserves s).2,?_⟩
      simp only [hl,hr,if_neg chosen]
      exact ⟨True.intro,midpoint_decrement _ midpos midcap⟩
    · have bit : (s.getReg .x11).ult (low s)=false := by simpa [BitVec.ult] using small
      have ns : ¬ rank s<top s-prefixValue s := fun h=>by rcases cmp.1 h with a|⟨_,a⟩ <;> omega
      have chosen : top s-prefixValue s≤rank s := by omega
      obtain ⟨hp,hl,hr⟩:=lowLower_post s
      refine ⟨9,_,by decide,lowLower_steps s pc (lowLower_guards s eq bit),hp,(lowLower_preserves s).1,(lowLower_preserves s).2,?_⟩
      simp only [hl,hr,if_pos chosen]
      exact ⟨True.intro,True.intro⟩
  · by_cases small : (s.getReg .x12).toNat<(high s).toNat
    · have bit : (s.getReg .x12).ult (high s)=true := by simpa [BitVec.ult] using small
      have h := cmp.2 (Or.inl small)
      have chosen : ¬top s-prefixValue s≤rank s := by omega
      obtain ⟨hp,hl,hr⟩:=highUpper_post s
      refine ⟨10,_,by decide,highUpper_steps s pc (highUpper_guards s eq bit),hp,(highUpper_preserves s).1,(highUpper_preserves s).2,?_⟩
      simp only [hl,hr,if_neg chosen]
      exact ⟨True.intro,midpoint_decrement _ midpos midcap⟩
    · have bit : (s.getReg .x12).ult (high s)=false := by simpa [BitVec.ult] using small
      have ns : ¬ rank s<top s-prefixValue s := fun h=>by rcases cmp.1 h with a|⟨a,_⟩; exact small a; exact eq a.symm
      have chosen : top s-prefixValue s≤rank s := by omega
      obtain ⟨hp,hl,hr⟩:=highLower_post s
      refine ⟨8,_,by decide,highLower_steps s pc (highLower_guards s eq bit),hp,(highLower_preserves s).1,(highLower_preserves s).2,?_⟩
      simp only [hl,hr,if_pos chosen]
      exact ⟨True.intro,True.intro⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignSearchBranch
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyCompare
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def siteWords : List OpLine := [(0x1368#64,0x016fb733#32),(0x136c#64,0x418408b3#32),(0x1370#64,0x40e88733#32),(0x1374#64,0x00c70863#32),(0x1378#64,0x00e63733#32),(0x137c#64,0x00070a63#32),(0x1380#64,0x0140006f#32),(0x1384#64,0x416f8733#32),(0x1388#64,0x00e5b733#32),(0x138c#64,0x00071463#32),(0x1390#64,0x000a0993#32),(0x1394#64,0xee070ae3#32),(0x1398#64,0xfffa091b#32),(0x139c#64,0xeedff06f#32)]
theorem locatedSite : Located verifyImage siteWords := by
  intro x hx
  simp only [siteWords,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 218 [0x016fb733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 219 [0x418408b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 220 [0x40e88733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 221 [0x00c70863#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 222 [0x00e63733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 223 [0x00070a63#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 224 [0x0140006f#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 225 [0x416f8733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 226 [0x00e5b733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 227 [0x00071463#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 228 [0x000a0993#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 229 [0xee070ae3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 230 [0xfffa091b#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 231 [0xeedff06f#32] (by decide) (by decide +kernel)
private theorem resultOf {a : Option (Result × List Guard)} {r : Result} {g : List Guard}
    (hr : a.map Prod.fst=some r) (hg : (a.map Prod.snd).getD []=g) : a=some (r,g) := by
  cases a with
  | none => cases hr
  | some p => obtain ⟨x,y⟩:=p; simp_all

def low (s : MachineState) := s.getReg .x31-s.getReg .x22
def high (s : MachineState) := s.getReg .x8-s.getReg .x24-(if BitVec.ult (s.getReg .x31) (s.getReg .x22) then 1 else 0)
def highLowerTape : List OpLine := [(0x1368#64,0x016fb733#32),(0x136c#64,0x418408b3#32),(0x1370#64,0x40e88733#32),(0x1374#64,0x00c70863#32),(0x1378#64,0x00e63733#32),(0x137c#64,0x00070a63#32),(0x1390#64,0x000a0993#32),(0x1394#64,0xee070ae3#32)]
theorem highLowerLocated : Located verifyImage highLowerTape := fun z hz=>locatedSite z ((show highLowerTape ⊆ siteWords by decide) hz)
shrincs_block highLowerResult := (branchRun {noAlias:=true} 0x1288#64 highLowerTape SymState.init).map Prod.fst
wots_guards highLowerGuard := ((branchRun {noAlias:=true} 0x1288#64 highLowerTape SymState.init).map Prod.snd).getD []
theorem highLower_steps (s : MachineState) (p : s.pc=0x1368#64) (truth : GuardsHold s highLowerGuard.val) : Steps verifyImage s 8 8 (highLowerResult.res.toState s) := by
  have t:=(branchRun_sound _ _ s _ _ _ _ _ highLowerLocated (resultOf highLowerResult highLowerGuard) (fun o ho=>by change o∈[] at ho;cases ho) truth).1
  change Steps verifyImage (SymState.init.toState s 0x1368#64) 8 8 _ at t
  rwa [←p,SymState.init_toState] at t
theorem highLower_post (s : MachineState) :
    let t:=highLowerResult.res.toState s
    t.pc=0x1288#64 ∧ t.getReg .x19=s.getReg .x20 ∧
      t.getReg .x18=s.getReg .x18 := by exact ⟨rfl,rfl,rfl⟩
theorem highLower_guards (s : MachineState) (hne : high s ≠ s.getReg .x12) (lt : BitVec.ult (s.getReg .x12) (high s)=false) : GuardsHold s highLowerGuard.val := by
  intro z hz
  simp only [highLowerGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · change (if high s == s.getReg .x12 then 4996#64 else 4984#64) = 4984#64
    simp [hne]
  · change (if (if (s.getReg .x12).ult (high s) then (1 : Word) else 0) == 0 then 5008#64 else 4992#64) = 5008#64
    simp [lt]
  · change (if (if (s.getReg .x12).ult (high s) then (1 : Word) else 0) == 0 then 4744#64 else 5016#64) = 4744#64
    simp [lt]
def highUpperTape : List OpLine := [(0x1368#64,0x016fb733#32),(0x136c#64,0x418408b3#32),(0x1370#64,0x40e88733#32),(0x1374#64,0x00c70863#32),(0x1378#64,0x00e63733#32),(0x137c#64,0x00070a63#32),(0x1380#64,0x0140006f#32),(0x1394#64,0xee070ae3#32),(0x1398#64,0xfffa091b#32),(0x139c#64,0xeedff06f#32)]
theorem highUpperLocated : Located verifyImage highUpperTape := fun z hz=>locatedSite z ((show highUpperTape ⊆ siteWords by decide) hz)
shrincs_block highUpperResult := (branchRun {noAlias:=true} 0x1288#64 highUpperTape SymState.init).map Prod.fst
wots_guards highUpperGuard := ((branchRun {noAlias:=true} 0x1288#64 highUpperTape SymState.init).map Prod.snd).getD []
theorem highUpper_steps (s : MachineState) (p : s.pc=0x1368#64) (truth : GuardsHold s highUpperGuard.val) : Steps verifyImage s 10 10 (highUpperResult.res.toState s) := by
  have t:=(branchRun_sound _ _ s _ _ _ _ _ highUpperLocated (resultOf highUpperResult highUpperGuard) (fun o ho=>by change o∈[] at ho;cases ho) truth).1
  change Steps verifyImage (SymState.init.toState s 0x1368#64) 10 10 _ at t
  rwa [←p,SymState.init_toState] at t
theorem highUpper_post (s : MachineState) :
    let t:=highUpperResult.res.toState s
    t.pc=0x1288#64 ∧ t.getReg .x19=s.getReg .x19 ∧
      t.getReg .x18=(wordResult .add ((s.getReg .x20).truncate 32) ((-1 : Word).truncate 32)).signExtend 64 := by exact ⟨rfl,rfl,rfl⟩
theorem highUpper_guards (s : MachineState) (hne : high s ≠ s.getReg .x12) (lt : BitVec.ult (s.getReg .x12) (high s)=true) : GuardsHold s highUpperGuard.val := by
  intro z hz
  simp only [highUpperGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · change (if high s == s.getReg .x12 then 4996#64 else 4984#64) = 4984#64
    simp [hne]
  · change (if (if (s.getReg .x12).ult (high s) then (1 : Word) else 0) == 0 then 5008#64 else 4992#64) = 4992#64
    simp [lt]
  · change (if (if (s.getReg .x12).ult (high s) then (1 : Word) else 0) == 0 then 4744#64 else 5016#64) = 5016#64
    simp [lt]
def lowLowerTape : List OpLine := [(0x1368#64,0x016fb733#32),(0x136c#64,0x418408b3#32),(0x1370#64,0x40e88733#32),(0x1374#64,0x00c70863#32),(0x1384#64,0x416f8733#32),(0x1388#64,0x00e5b733#32),(0x138c#64,0x00071463#32),(0x1390#64,0x000a0993#32),(0x1394#64,0xee070ae3#32)]
theorem lowLowerLocated : Located verifyImage lowLowerTape := fun z hz=>locatedSite z ((show lowLowerTape ⊆ siteWords by decide) hz)
shrincs_block lowLowerResult := (branchRun {noAlias:=true} 0x1288#64 lowLowerTape SymState.init).map Prod.fst
wots_guards lowLowerGuard := ((branchRun {noAlias:=true} 0x1288#64 lowLowerTape SymState.init).map Prod.snd).getD []
theorem lowLower_steps (s : MachineState) (p : s.pc=0x1368#64) (truth : GuardsHold s lowLowerGuard.val) : Steps verifyImage s 9 9 (lowLowerResult.res.toState s) := by
  have t:=(branchRun_sound _ _ s _ _ _ _ _ lowLowerLocated (resultOf lowLowerResult lowLowerGuard) (fun o ho=>by change o∈[] at ho;cases ho) truth).1
  change Steps verifyImage (SymState.init.toState s 0x1368#64) 9 9 _ at t
  rwa [←p,SymState.init_toState] at t
theorem lowLower_post (s : MachineState) :
    let t:=lowLowerResult.res.toState s
    t.pc=0x1288#64 ∧ t.getReg .x19=s.getReg .x20 ∧
      t.getReg .x18=s.getReg .x18 := by exact ⟨rfl,rfl,rfl⟩
theorem lowLower_guards (s : MachineState) (he : high s=s.getReg .x12) (lt : BitVec.ult (s.getReg .x11) (low s)=false) : GuardsHold s lowLowerGuard.val := by
  intro z hz
  simp only [lowLowerGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · change (if high s == s.getReg .x12 then 4996#64 else 4984#64) = 4996#64
    simp [he]
  · change (if (if (s.getReg .x11).ult (low s) then (1 : Word) else 0) != 0 then 5012#64 else 5008#64) = 5008#64
    simp [lt]
  · change (if (if (s.getReg .x11).ult (low s) then (1 : Word) else 0) == 0 then 4744#64 else 5016#64) = 4744#64
    simp [lt]
def lowUpperTape : List OpLine := [(0x1368#64,0x016fb733#32),(0x136c#64,0x418408b3#32),(0x1370#64,0x40e88733#32),(0x1374#64,0x00c70863#32),(0x1384#64,0x416f8733#32),(0x1388#64,0x00e5b733#32),(0x138c#64,0x00071463#32),(0x1394#64,0xee070ae3#32),(0x1398#64,0xfffa091b#32),(0x139c#64,0xeedff06f#32)]
theorem lowUpperLocated : Located verifyImage lowUpperTape := fun z hz=>locatedSite z ((show lowUpperTape ⊆ siteWords by decide) hz)
shrincs_block lowUpperResult := (branchRun {noAlias:=true} 0x1288#64 lowUpperTape SymState.init).map Prod.fst
wots_guards lowUpperGuard := ((branchRun {noAlias:=true} 0x1288#64 lowUpperTape SymState.init).map Prod.snd).getD []
theorem lowUpper_steps (s : MachineState) (p : s.pc=0x1368#64) (truth : GuardsHold s lowUpperGuard.val) : Steps verifyImage s 10 10 (lowUpperResult.res.toState s) := by
  have t:=(branchRun_sound _ _ s _ _ _ _ _ lowUpperLocated (resultOf lowUpperResult lowUpperGuard) (fun o ho=>by change o∈[] at ho;cases ho) truth).1
  change Steps verifyImage (SymState.init.toState s 0x1368#64) 10 10 _ at t
  rwa [←p,SymState.init_toState] at t
theorem lowUpper_post (s : MachineState) :
    let t:=lowUpperResult.res.toState s
    t.pc=0x1288#64 ∧ t.getReg .x19=s.getReg .x19 ∧
      t.getReg .x18=(wordResult .add ((s.getReg .x20).truncate 32) ((-1 : Word).truncate 32)).signExtend 64 := by exact ⟨rfl,rfl,rfl⟩
theorem lowUpper_guards (s : MachineState) (he : high s=s.getReg .x12) (lt : BitVec.ult (s.getReg .x11) (low s)=true) : GuardsHold s lowUpperGuard.val := by
  intro z hz
  simp only [lowUpperGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · change (if high s == s.getReg .x12 then 4996#64 else 4984#64) = 4996#64
    simp [he]
  · change (if (if (s.getReg .x11).ult (low s) then (1 : Word) else 0) != 0 then 5012#64 else 5008#64) = 5012#64
    simp [lt]
  · change (if (if (s.getReg .x11).ult (low s) then (1 : Word) else 0) == 0 then 4744#64 else 5016#64) = 5016#64
    simp [lt]
#print axioms lowUpper_steps
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyCompare
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
def siteWords : List OpLine := [(0x1198#64,0x000b0713#32),(0x119c#64,0x43fbd293#32),(0x11a0#64,0x0162f2b3#32),(0x11a4#64,0x00876433#32),(0x11a8#64,0x01f2efb3#32),(0x11ac#64,0x02098993#32),(0x11b0#64,0x004a0a13#32),(0x11b4#64,0x053a8463#32),(0x11b8#64,0x000a6703#32),(0x11bc#64,0xfc098b93#32),(0x11c0#64,0x01371b33#32),(0x11c4#64,0xfc0bdae3#32),(0x11c8#64,0xfff9c293#32),(0x11cc#64,0x00175713#32),(0x11d0#64,0x00575733#32),(0x11d4#64,0xfc9ff06f#32)]
theorem locatedSite : Located verifyImage siteWords := by
  intro x hx
  simp only [siteWords,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 102 [0x000b0713#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 103 [0x43fbd293#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 104 [0x0162f2b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 105 [0x00876433#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 106 [0x01f2efb3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 107 [0x02098993#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 108 [0x004a0a13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 109 [0x053a8463#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 110 [0x000a6703#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 111 [0xfc098b93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 112 [0x01371b33#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 113 [0xfc0bdae3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 114 [0xfff9c293#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 115 [0x00175713#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 116 [0x00575733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 117 [0xfc9ff06f#32] (by decide) (by decide +kernel)
def t1 : List OpLine := [(0x11b8#64,0x000a6703#32),(0x11bc#64,0xfc098b93#32),(0x11c0#64,0x01371b33#32),(0x11c4#64,0xfc0bdae3#32),(0x11c8#64,0xfff9c293#32),(0x11cc#64,0x00175713#32),(0x11d0#64,0x00575733#32),(0x11d4#64,0xfc9ff06f#32),(0x119c#64,0x43fbd293#32),(0x11a0#64,0x0162f2b3#32),(0x11a4#64,0x00876433#32),(0x11a8#64,0x01f2efb3#32),(0x11ac#64,0x02098993#32),(0x11b0#64,0x004a0a13#32),(0x11b4#64,0x053a8463#32)]
theorem t1Located : Located verifyImage t1 := fun x hx=>locatedSite x ((show t1 ⊆ siteWords by decide) hx)
def i1_0 : SymState := ⟨(((((RegFile.init.set .x19 (.c 0#64)).set .x21 (.c 32#64)).set .x31 (.c 0#64)).set .x8 (.c 0#64)).set .x20 (.reg .x20)),[],[]⟩
shrincs_block v1_0 := traceRun {noAlias:=true} t1 0x11b8#64 i1_0
theorem v1_0_steps (s : MachineState) (safe : v1_0.res.obligs s) :
    Steps verifyImage (i1_0.toState s 0x11b8#64) 15 15 (v1_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t1Located v1_0 ((Oblig.all_iff ..).mp safe)).1
theorem v1_0_exit (s : MachineState) : (v1_0.res.toState s).pc=0x11fc#64 ∧ (∀ a, (v1_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i1_4 : SymState := ⟨(((((RegFile.init.set .x19 (.c 0#64)).set .x21 (.c 32#64)).set .x31 (.c 0#64)).set .x8 (.c 0#64)).set .x20 (.bin .add (.reg .x20) (.c 4#64))),[],[]⟩
shrincs_block v1_4 := traceRun {noAlias:=true} t1 0x11b8#64 i1_4
theorem v1_4_steps (s : MachineState) (safe : v1_4.res.obligs s) :
    Steps verifyImage (i1_4.toState s 0x11b8#64) 15 15 (v1_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t1Located v1_4 ((Oblig.all_iff ..).mp safe)).1
theorem v1_4_exit (s : MachineState) : (v1_4.res.toState s).pc=0x11fc#64 ∧ (∀ a, (v1_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def t2 : List OpLine := [(0x11b8#64,0x000a6703#32),(0x11bc#64,0xfc098b93#32),(0x11c0#64,0x01371b33#32),(0x11c4#64,0xfc0bdae3#32),(0x11c8#64,0xfff9c293#32),(0x11cc#64,0x00175713#32),(0x11d0#64,0x00575733#32),(0x11d4#64,0xfc9ff06f#32),(0x119c#64,0x43fbd293#32),(0x11a0#64,0x0162f2b3#32),(0x11a4#64,0x00876433#32),(0x11a8#64,0x01f2efb3#32),(0x11ac#64,0x02098993#32),(0x11b0#64,0x004a0a13#32),(0x11b4#64,0x053a8463#32),(0x11b8#64,0x000a6703#32),(0x11bc#64,0xfc098b93#32),(0x11c0#64,0x01371b33#32),(0x11c4#64,0xfc0bdae3#32),(0x11c8#64,0xfff9c293#32),(0x11cc#64,0x00175713#32),(0x11d0#64,0x00575733#32),(0x11d4#64,0xfc9ff06f#32),(0x119c#64,0x43fbd293#32),(0x11a0#64,0x0162f2b3#32),(0x11a4#64,0x00876433#32),(0x11a8#64,0x01f2efb3#32),(0x11ac#64,0x02098993#32),(0x11b0#64,0x004a0a13#32),(0x11b4#64,0x053a8463#32)]
theorem t2Located : Located verifyImage t2 := fun x hx=>locatedSite x ((show t2 ⊆ siteWords by decide) hx)
def i2_0 : SymState := ⟨(((((RegFile.init.set .x19 (.c 0#64)).set .x21 (.c 64#64)).set .x31 (.c 0#64)).set .x8 (.c 0#64)).set .x20 (.reg .x20)),[],[]⟩
shrincs_block v2_0 := traceRun {noAlias:=true} t2 0x11b8#64 i2_0
theorem v2_0_steps (s : MachineState) (safe : v2_0.res.obligs s) :
    Steps verifyImage (i2_0.toState s 0x11b8#64) 30 30 (v2_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t2Located v2_0 ((Oblig.all_iff ..).mp safe)).1
theorem v2_0_exit (s : MachineState) : (v2_0.res.toState s).pc=0x11fc#64 ∧ (∀ a, (v2_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i2_4 : SymState := ⟨(((((RegFile.init.set .x19 (.c 0#64)).set .x21 (.c 64#64)).set .x31 (.c 0#64)).set .x8 (.c 0#64)).set .x20 (.bin .add (.reg .x20) (.c 4#64))),[],[]⟩
shrincs_block v2_4 := traceRun {noAlias:=true} t2 0x11b8#64 i2_4
theorem v2_4_steps (s : MachineState) (safe : v2_4.res.obligs s) :
    Steps verifyImage (i2_4.toState s 0x11b8#64) 30 30 (v2_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t2Located v2_4 ((Oblig.all_iff ..).mp safe)).1
theorem v2_4_exit (s : MachineState) : (v2_4.res.toState s).pc=0x11fc#64 ∧ (∀ a, (v2_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def t3 : List OpLine := [(0x11b8#64,0x000a6703#32),(0x11bc#64,0xfc098b93#32),(0x11c0#64,0x01371b33#32),(0x11c4#64,0xfc0bdae3#32),(0x11c8#64,0xfff9c293#32),(0x11cc#64,0x00175713#32),(0x11d0#64,0x00575733#32),(0x11d4#64,0xfc9ff06f#32),(0x119c#64,0x43fbd293#32),(0x11a0#64,0x0162f2b3#32),(0x11a4#64,0x00876433#32),(0x11a8#64,0x01f2efb3#32),(0x11ac#64,0x02098993#32),(0x11b0#64,0x004a0a13#32),(0x11b4#64,0x053a8463#32),(0x11b8#64,0x000a6703#32),(0x11bc#64,0xfc098b93#32),(0x11c0#64,0x01371b33#32),(0x11c4#64,0xfc0bdae3#32),(0x11c8#64,0xfff9c293#32),(0x11cc#64,0x00175713#32),(0x11d0#64,0x00575733#32),(0x11d4#64,0xfc9ff06f#32),(0x119c#64,0x43fbd293#32),(0x11a0#64,0x0162f2b3#32),(0x11a4#64,0x00876433#32),(0x11a8#64,0x01f2efb3#32),(0x11ac#64,0x02098993#32),(0x11b0#64,0x004a0a13#32),(0x11b4#64,0x053a8463#32),(0x11b8#64,0x000a6703#32),(0x11bc#64,0xfc098b93#32),(0x11c0#64,0x01371b33#32),(0x11c4#64,0xfc0bdae3#32),(0x1198#64,0x000b0713#32),(0x119c#64,0x43fbd293#32),(0x11a0#64,0x0162f2b3#32),(0x11a4#64,0x00876433#32),(0x11a8#64,0x01f2efb3#32),(0x11ac#64,0x02098993#32),(0x11b0#64,0x004a0a13#32),(0x11b4#64,0x053a8463#32)]
theorem t3Located : Located verifyImage t3 := fun x hx=>locatedSite x ((show t3 ⊆ siteWords by decide) hx)
def i3_0 : SymState := ⟨(((((RegFile.init.set .x19 (.c 0#64)).set .x21 (.c 96#64)).set .x31 (.c 0#64)).set .x8 (.c 0#64)).set .x20 (.reg .x20)),[],[]⟩
shrincs_block v3_0 := traceRun {noAlias:=true} t3 0x11b8#64 i3_0
theorem v3_0_steps (s : MachineState) (safe : v3_0.res.obligs s) :
    Steps verifyImage (i3_0.toState s 0x11b8#64) 42 42 (v3_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t3Located v3_0 ((Oblig.all_iff ..).mp safe)).1
theorem v3_0_exit (s : MachineState) : (v3_0.res.toState s).pc=0x11fc#64 ∧ (∀ a, (v3_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i3_4 : SymState := ⟨(((((RegFile.init.set .x19 (.c 0#64)).set .x21 (.c 96#64)).set .x31 (.c 0#64)).set .x8 (.c 0#64)).set .x20 (.bin .add (.reg .x20) (.c 4#64))),[],[]⟩
shrincs_block v3_4 := traceRun {noAlias:=true} t3 0x11b8#64 i3_4
theorem v3_4_steps (s : MachineState) (safe : v3_4.res.obligs s) :
    Steps verifyImage (i3_4.toState s 0x11b8#64) 42 42 (v3_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t3Located v3_4 ((Oblig.all_iff ..).mp safe)).1
theorem v3_4_exit (s : MachineState) : (v3_4.res.toState s).pc=0x11fc#64 ∧ (∀ a, (v3_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def t4 : List OpLine := [(0x11b8#64,0x000a6703#32),(0x11bc#64,0xfc098b93#32),(0x11c0#64,0x01371b33#32),(0x11c4#64,0xfc0bdae3#32),(0x11c8#64,0xfff9c293#32),(0x11cc#64,0x00175713#32),(0x11d0#64,0x00575733#32),(0x11d4#64,0xfc9ff06f#32),(0x119c#64,0x43fbd293#32),(0x11a0#64,0x0162f2b3#32),(0x11a4#64,0x00876433#32),(0x11a8#64,0x01f2efb3#32),(0x11ac#64,0x02098993#32),(0x11b0#64,0x004a0a13#32),(0x11b4#64,0x053a8463#32),(0x11b8#64,0x000a6703#32),(0x11bc#64,0xfc098b93#32),(0x11c0#64,0x01371b33#32),(0x11c4#64,0xfc0bdae3#32),(0x11c8#64,0xfff9c293#32),(0x11cc#64,0x00175713#32),(0x11d0#64,0x00575733#32),(0x11d4#64,0xfc9ff06f#32),(0x119c#64,0x43fbd293#32),(0x11a0#64,0x0162f2b3#32),(0x11a4#64,0x00876433#32),(0x11a8#64,0x01f2efb3#32),(0x11ac#64,0x02098993#32),(0x11b0#64,0x004a0a13#32),(0x11b4#64,0x053a8463#32),(0x11b8#64,0x000a6703#32),(0x11bc#64,0xfc098b93#32),(0x11c0#64,0x01371b33#32),(0x11c4#64,0xfc0bdae3#32),(0x1198#64,0x000b0713#32),(0x119c#64,0x43fbd293#32),(0x11a0#64,0x0162f2b3#32),(0x11a4#64,0x00876433#32),(0x11a8#64,0x01f2efb3#32),(0x11ac#64,0x02098993#32),(0x11b0#64,0x004a0a13#32),(0x11b4#64,0x053a8463#32),(0x11b8#64,0x000a6703#32),(0x11bc#64,0xfc098b93#32),(0x11c0#64,0x01371b33#32),(0x11c4#64,0xfc0bdae3#32),(0x1198#64,0x000b0713#32),(0x119c#64,0x43fbd293#32),(0x11a0#64,0x0162f2b3#32),(0x11a4#64,0x00876433#32),(0x11a8#64,0x01f2efb3#32),(0x11ac#64,0x02098993#32),(0x11b0#64,0x004a0a13#32),(0x11b4#64,0x053a8463#32)]
theorem t4Located : Located verifyImage t4 := fun x hx=>locatedSite x ((show t4 ⊆ siteWords by decide) hx)
def i4_0 : SymState := ⟨(((((RegFile.init.set .x19 (.c 0#64)).set .x21 (.c 128#64)).set .x31 (.c 0#64)).set .x8 (.c 0#64)).set .x20 (.reg .x20)),[],[]⟩
shrincs_block v4_0 := traceRun {noAlias:=true} t4 0x11b8#64 i4_0
theorem v4_0_steps (s : MachineState) (safe : v4_0.res.obligs s) :
    Steps verifyImage (i4_0.toState s 0x11b8#64) 54 54 (v4_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t4Located v4_0 ((Oblig.all_iff ..).mp safe)).1
theorem v4_0_exit (s : MachineState) : (v4_0.res.toState s).pc=0x11fc#64 ∧ (∀ a, (v4_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i4_4 : SymState := ⟨(((((RegFile.init.set .x19 (.c 0#64)).set .x21 (.c 128#64)).set .x31 (.c 0#64)).set .x8 (.c 0#64)).set .x20 (.bin .add (.reg .x20) (.c 4#64))),[],[]⟩
shrincs_block v4_4 := traceRun {noAlias:=true} t4 0x11b8#64 i4_4
theorem v4_4_steps (s : MachineState) (safe : v4_4.res.obligs s) :
    Steps verifyImage (i4_4.toState s 0x11b8#64) 54 54 (v4_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t4Located v4_4 ((Oblig.all_iff ..).mp safe)).1
theorem v4_4_exit (s : MachineState) : (v4_4.res.toState s).pc=0x11fc#64 ∧ (∀ a, (v4_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
#print axioms v4_4_steps
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0
end
