import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignCompare
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.IndexMath
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Trace
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.FinalByte
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.BranchTactic
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Arithmetic
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.BoundedWord

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0Values
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0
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
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs0Values
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs1
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
def siteWords : List OpLine := [(0x12f0#64,0x00008293#32),(0x12f4#64,0x43f75713#32),(0x12f8#64,0x00177733#32),(0x12fc#64,0x0182ec33#32),(0x1300#64,0x01676b33#32),(0x1304#64,0x020c8c93#32),(0x1308#64,0x004d0d13#32),(0x130c#64,0x059d8463#32),(0x1310#64,0x000d6283#32),(0x1314#64,0xfc0c8713#32),(0x1318#64,0x019290b3#32),(0x131c#64,0xfc075ae3#32),(0x1320#64,0xfffcc893#32),(0x1324#64,0x0012d293#32),(0x1328#64,0x0112d2b3#32),(0x132c#64,0xfc9ff06f#32)]
theorem locatedSite : Located verifyImage siteWords := by
  intro x hx
  simp only [siteWords,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 188 [0x00008293#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 189 [0x43f75713#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 190 [0x00177733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 191 [0x0182ec33#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 192 [0x01676b33#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 193 [0x020c8c93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 194 [0x004d0d13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 195 [0x059d8463#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 196 [0x000d6283#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 197 [0xfc0c8713#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 198 [0x019290b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 199 [0xfc075ae3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 200 [0xfffcc893#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 201 [0x0012d293#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 202 [0x0112d2b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 203 [0xfc9ff06f#32] (by decide) (by decide +kernel)
def t1 : List OpLine := [(0x1310#64,0x000d6283#32),(0x1314#64,0xfc0c8713#32),(0x1318#64,0x019290b3#32),(0x131c#64,0xfc075ae3#32),(0x1320#64,0xfffcc893#32),(0x1324#64,0x0012d293#32),(0x1328#64,0x0112d2b3#32),(0x132c#64,0xfc9ff06f#32),(0x12f4#64,0x43f75713#32),(0x12f8#64,0x00177733#32),(0x12fc#64,0x0182ec33#32),(0x1300#64,0x01676b33#32),(0x1304#64,0x020c8c93#32),(0x1308#64,0x004d0d13#32),(0x130c#64,0x059d8463#32)]
theorem t1Located : Located verifyImage t1 := fun x hx=>locatedSite x ((show t1 ⊆ siteWords by decide) hx)
def i1_0 : SymState := ⟨(((((RegFile.init.set .x25 (.c 0#64)).set .x27 (.c 32#64)).set .x22 (.c 0#64)).set .x24 (.c 0#64)).set .x26 (.reg .x26)),[],[]⟩
shrincs_block v1_0 := traceRun {noAlias:=true} t1 0x1310#64 i1_0
theorem v1_0_steps (s : MachineState) (safe : v1_0.res.obligs s) :
    Steps verifyImage (i1_0.toState s 0x1310#64) 15 15 (v1_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t1Located v1_0 ((Oblig.all_iff ..).mp safe)).1
theorem v1_0_exit (s : MachineState) : (v1_0.res.toState s).pc=0x1354#64 ∧ (∀ a, (v1_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i1_4 : SymState := ⟨(((((RegFile.init.set .x25 (.c 0#64)).set .x27 (.c 32#64)).set .x22 (.c 0#64)).set .x24 (.c 0#64)).set .x26 (.bin .add (.reg .x26) (.c 4#64))),[],[]⟩
shrincs_block v1_4 := traceRun {noAlias:=true} t1 0x1310#64 i1_4
theorem v1_4_steps (s : MachineState) (safe : v1_4.res.obligs s) :
    Steps verifyImage (i1_4.toState s 0x1310#64) 15 15 (v1_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t1Located v1_4 ((Oblig.all_iff ..).mp safe)).1
theorem v1_4_exit (s : MachineState) : (v1_4.res.toState s).pc=0x1354#64 ∧ (∀ a, (v1_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def t2 : List OpLine := [(0x1310#64,0x000d6283#32),(0x1314#64,0xfc0c8713#32),(0x1318#64,0x019290b3#32),(0x131c#64,0xfc075ae3#32),(0x1320#64,0xfffcc893#32),(0x1324#64,0x0012d293#32),(0x1328#64,0x0112d2b3#32),(0x132c#64,0xfc9ff06f#32),(0x12f4#64,0x43f75713#32),(0x12f8#64,0x00177733#32),(0x12fc#64,0x0182ec33#32),(0x1300#64,0x01676b33#32),(0x1304#64,0x020c8c93#32),(0x1308#64,0x004d0d13#32),(0x130c#64,0x059d8463#32),(0x1310#64,0x000d6283#32),(0x1314#64,0xfc0c8713#32),(0x1318#64,0x019290b3#32),(0x131c#64,0xfc075ae3#32),(0x1320#64,0xfffcc893#32),(0x1324#64,0x0012d293#32),(0x1328#64,0x0112d2b3#32),(0x132c#64,0xfc9ff06f#32),(0x12f4#64,0x43f75713#32),(0x12f8#64,0x00177733#32),(0x12fc#64,0x0182ec33#32),(0x1300#64,0x01676b33#32),(0x1304#64,0x020c8c93#32),(0x1308#64,0x004d0d13#32),(0x130c#64,0x059d8463#32)]
theorem t2Located : Located verifyImage t2 := fun x hx=>locatedSite x ((show t2 ⊆ siteWords by decide) hx)
def i2_0 : SymState := ⟨(((((RegFile.init.set .x25 (.c 0#64)).set .x27 (.c 64#64)).set .x22 (.c 0#64)).set .x24 (.c 0#64)).set .x26 (.reg .x26)),[],[]⟩
shrincs_block v2_0 := traceRun {noAlias:=true} t2 0x1310#64 i2_0
theorem v2_0_steps (s : MachineState) (safe : v2_0.res.obligs s) :
    Steps verifyImage (i2_0.toState s 0x1310#64) 30 30 (v2_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t2Located v2_0 ((Oblig.all_iff ..).mp safe)).1
theorem v2_0_exit (s : MachineState) : (v2_0.res.toState s).pc=0x1354#64 ∧ (∀ a, (v2_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i2_4 : SymState := ⟨(((((RegFile.init.set .x25 (.c 0#64)).set .x27 (.c 64#64)).set .x22 (.c 0#64)).set .x24 (.c 0#64)).set .x26 (.bin .add (.reg .x26) (.c 4#64))),[],[]⟩
shrincs_block v2_4 := traceRun {noAlias:=true} t2 0x1310#64 i2_4
theorem v2_4_steps (s : MachineState) (safe : v2_4.res.obligs s) :
    Steps verifyImage (i2_4.toState s 0x1310#64) 30 30 (v2_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t2Located v2_4 ((Oblig.all_iff ..).mp safe)).1
theorem v2_4_exit (s : MachineState) : (v2_4.res.toState s).pc=0x1354#64 ∧ (∀ a, (v2_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def t3 : List OpLine := [(0x1310#64,0x000d6283#32),(0x1314#64,0xfc0c8713#32),(0x1318#64,0x019290b3#32),(0x131c#64,0xfc075ae3#32),(0x1320#64,0xfffcc893#32),(0x1324#64,0x0012d293#32),(0x1328#64,0x0112d2b3#32),(0x132c#64,0xfc9ff06f#32),(0x12f4#64,0x43f75713#32),(0x12f8#64,0x00177733#32),(0x12fc#64,0x0182ec33#32),(0x1300#64,0x01676b33#32),(0x1304#64,0x020c8c93#32),(0x1308#64,0x004d0d13#32),(0x130c#64,0x059d8463#32),(0x1310#64,0x000d6283#32),(0x1314#64,0xfc0c8713#32),(0x1318#64,0x019290b3#32),(0x131c#64,0xfc075ae3#32),(0x1320#64,0xfffcc893#32),(0x1324#64,0x0012d293#32),(0x1328#64,0x0112d2b3#32),(0x132c#64,0xfc9ff06f#32),(0x12f4#64,0x43f75713#32),(0x12f8#64,0x00177733#32),(0x12fc#64,0x0182ec33#32),(0x1300#64,0x01676b33#32),(0x1304#64,0x020c8c93#32),(0x1308#64,0x004d0d13#32),(0x130c#64,0x059d8463#32),(0x1310#64,0x000d6283#32),(0x1314#64,0xfc0c8713#32),(0x1318#64,0x019290b3#32),(0x131c#64,0xfc075ae3#32),(0x12f0#64,0x00008293#32),(0x12f4#64,0x43f75713#32),(0x12f8#64,0x00177733#32),(0x12fc#64,0x0182ec33#32),(0x1300#64,0x01676b33#32),(0x1304#64,0x020c8c93#32),(0x1308#64,0x004d0d13#32),(0x130c#64,0x059d8463#32)]
theorem t3Located : Located verifyImage t3 := fun x hx=>locatedSite x ((show t3 ⊆ siteWords by decide) hx)
def i3_0 : SymState := ⟨(((((RegFile.init.set .x25 (.c 0#64)).set .x27 (.c 96#64)).set .x22 (.c 0#64)).set .x24 (.c 0#64)).set .x26 (.reg .x26)),[],[]⟩
shrincs_block v3_0 := traceRun {noAlias:=true} t3 0x1310#64 i3_0
theorem v3_0_steps (s : MachineState) (safe : v3_0.res.obligs s) :
    Steps verifyImage (i3_0.toState s 0x1310#64) 42 42 (v3_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t3Located v3_0 ((Oblig.all_iff ..).mp safe)).1
theorem v3_0_exit (s : MachineState) : (v3_0.res.toState s).pc=0x1354#64 ∧ (∀ a, (v3_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i3_4 : SymState := ⟨(((((RegFile.init.set .x25 (.c 0#64)).set .x27 (.c 96#64)).set .x22 (.c 0#64)).set .x24 (.c 0#64)).set .x26 (.bin .add (.reg .x26) (.c 4#64))),[],[]⟩
shrincs_block v3_4 := traceRun {noAlias:=true} t3 0x1310#64 i3_4
theorem v3_4_steps (s : MachineState) (safe : v3_4.res.obligs s) :
    Steps verifyImage (i3_4.toState s 0x1310#64) 42 42 (v3_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t3Located v3_4 ((Oblig.all_iff ..).mp safe)).1
theorem v3_4_exit (s : MachineState) : (v3_4.res.toState s).pc=0x1354#64 ∧ (∀ a, (v3_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def t4 : List OpLine := [(0x1310#64,0x000d6283#32),(0x1314#64,0xfc0c8713#32),(0x1318#64,0x019290b3#32),(0x131c#64,0xfc075ae3#32),(0x1320#64,0xfffcc893#32),(0x1324#64,0x0012d293#32),(0x1328#64,0x0112d2b3#32),(0x132c#64,0xfc9ff06f#32),(0x12f4#64,0x43f75713#32),(0x12f8#64,0x00177733#32),(0x12fc#64,0x0182ec33#32),(0x1300#64,0x01676b33#32),(0x1304#64,0x020c8c93#32),(0x1308#64,0x004d0d13#32),(0x130c#64,0x059d8463#32),(0x1310#64,0x000d6283#32),(0x1314#64,0xfc0c8713#32),(0x1318#64,0x019290b3#32),(0x131c#64,0xfc075ae3#32),(0x1320#64,0xfffcc893#32),(0x1324#64,0x0012d293#32),(0x1328#64,0x0112d2b3#32),(0x132c#64,0xfc9ff06f#32),(0x12f4#64,0x43f75713#32),(0x12f8#64,0x00177733#32),(0x12fc#64,0x0182ec33#32),(0x1300#64,0x01676b33#32),(0x1304#64,0x020c8c93#32),(0x1308#64,0x004d0d13#32),(0x130c#64,0x059d8463#32),(0x1310#64,0x000d6283#32),(0x1314#64,0xfc0c8713#32),(0x1318#64,0x019290b3#32),(0x131c#64,0xfc075ae3#32),(0x12f0#64,0x00008293#32),(0x12f4#64,0x43f75713#32),(0x12f8#64,0x00177733#32),(0x12fc#64,0x0182ec33#32),(0x1300#64,0x01676b33#32),(0x1304#64,0x020c8c93#32),(0x1308#64,0x004d0d13#32),(0x130c#64,0x059d8463#32),(0x1310#64,0x000d6283#32),(0x1314#64,0xfc0c8713#32),(0x1318#64,0x019290b3#32),(0x131c#64,0xfc075ae3#32),(0x12f0#64,0x00008293#32),(0x12f4#64,0x43f75713#32),(0x12f8#64,0x00177733#32),(0x12fc#64,0x0182ec33#32),(0x1300#64,0x01676b33#32),(0x1304#64,0x020c8c93#32),(0x1308#64,0x004d0d13#32),(0x130c#64,0x059d8463#32)]
theorem t4Located : Located verifyImage t4 := fun x hx=>locatedSite x ((show t4 ⊆ siteWords by decide) hx)
def i4_0 : SymState := ⟨(((((RegFile.init.set .x25 (.c 0#64)).set .x27 (.c 128#64)).set .x22 (.c 0#64)).set .x24 (.c 0#64)).set .x26 (.reg .x26)),[],[]⟩
shrincs_block v4_0 := traceRun {noAlias:=true} t4 0x1310#64 i4_0
theorem v4_0_steps (s : MachineState) (safe : v4_0.res.obligs s) :
    Steps verifyImage (i4_0.toState s 0x1310#64) 54 54 (v4_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t4Located v4_0 ((Oblig.all_iff ..).mp safe)).1
theorem v4_0_exit (s : MachineState) : (v4_0.res.toState s).pc=0x1354#64 ∧ (∀ a, (v4_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i4_4 : SymState := ⟨(((((RegFile.init.set .x25 (.c 0#64)).set .x27 (.c 128#64)).set .x22 (.c 0#64)).set .x24 (.c 0#64)).set .x26 (.bin .add (.reg .x26) (.c 4#64))),[],[]⟩
shrincs_block v4_4 := traceRun {noAlias:=true} t4 0x1310#64 i4_4
theorem v4_4_steps (s : MachineState) (safe : v4_4.res.obligs s) :
    Steps verifyImage (i4_4.toState s 0x1310#64) 54 54 (v4_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t4Located v4_4 ((Oblig.all_iff ..).mp safe)).1
theorem v4_4_exit (s : MachineState) : (v4_4.res.toState s).pc=0x1354#64 ∧ (∀ a, (v4_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
#print axioms v4_4_steps
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs1
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs1Values
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs1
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
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs1Values
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs2
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
def siteWords : List OpLine := [(0x13a0#64,0x00070293#32),(0x13a4#64,0x43fbd893#32),(0x13a8#64,0x00e8f733#32),(0x13ac#64,0x0132e9b3#32),(0x13b0#64,0x009764b3#32),(0x13b4#64,0x020a0a13#32),(0x13b8#64,0x004a8a93#32),(0x13bc#64,0x034b0e63#32),(0x13c0#64,0x000ae283#32),(0x13c4#64,0xfc0a0b93#32),(0x13c8#64,0x01429733#32),(0x13cc#64,0xfc0bdae3#32),(0x13d0#64,0xfffa4893#32),(0x13d4#64,0x0012d293#32),(0x13d8#64,0x0112d2b3#32),(0x13dc#64,0xfc9ff06f#32)]
theorem locatedSite : Located verifyImage siteWords := by
  intro x hx
  simp only [siteWords,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 232 [0x00070293#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 233 [0x43fbd893#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 234 [0x00e8f733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 235 [0x0132e9b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 236 [0x009764b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 237 [0x020a0a13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 238 [0x004a8a93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 239 [0x034b0e63#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 240 [0x000ae283#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 241 [0xfc0a0b93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 242 [0x01429733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 243 [0xfc0bdae3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 244 [0xfffa4893#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 245 [0x0012d293#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 246 [0x0112d2b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 247 [0xfc9ff06f#32] (by decide) (by decide +kernel)
def t1 : List OpLine := [(0x13c0#64,0x000ae283#32),(0x13c4#64,0xfc0a0b93#32),(0x13c8#64,0x01429733#32),(0x13cc#64,0xfc0bdae3#32),(0x13d0#64,0xfffa4893#32),(0x13d4#64,0x0012d293#32),(0x13d8#64,0x0112d2b3#32),(0x13dc#64,0xfc9ff06f#32),(0x13a4#64,0x43fbd893#32),(0x13a8#64,0x00e8f733#32),(0x13ac#64,0x0132e9b3#32),(0x13b0#64,0x009764b3#32),(0x13b4#64,0x020a0a13#32),(0x13b8#64,0x004a8a93#32),(0x13bc#64,0x034b0e63#32)]
theorem t1Located : Located verifyImage t1 := fun x hx=>locatedSite x ((show t1 ⊆ siteWords by decide) hx)
def i1_0 : SymState := ⟨(((((RegFile.init.set .x20 (.c 0#64)).set .x22 (.c 32#64)).set .x9 (.c 0#64)).set .x19 (.c 0#64)).set .x21 (.reg .x21)),[],[]⟩
shrincs_block v1_0 := traceRun {noAlias:=true} t1 0x13c0#64 i1_0
theorem v1_0_steps (s : MachineState) (safe : v1_0.res.obligs s) :
    Steps verifyImage (i1_0.toState s 0x13c0#64) 15 15 (v1_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t1Located v1_0 ((Oblig.all_iff ..).mp safe)).1
theorem v1_0_exit (s : MachineState) : (v1_0.res.toState s).pc=0x13f8#64 ∧ (∀ a, (v1_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i1_4 : SymState := ⟨(((((RegFile.init.set .x20 (.c 0#64)).set .x22 (.c 32#64)).set .x9 (.c 0#64)).set .x19 (.c 0#64)).set .x21 (.bin .add (.reg .x21) (.c 4#64))),[],[]⟩
shrincs_block v1_4 := traceRun {noAlias:=true} t1 0x13c0#64 i1_4
theorem v1_4_steps (s : MachineState) (safe : v1_4.res.obligs s) :
    Steps verifyImage (i1_4.toState s 0x13c0#64) 15 15 (v1_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t1Located v1_4 ((Oblig.all_iff ..).mp safe)).1
theorem v1_4_exit (s : MachineState) : (v1_4.res.toState s).pc=0x13f8#64 ∧ (∀ a, (v1_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def t2 : List OpLine := [(0x13c0#64,0x000ae283#32),(0x13c4#64,0xfc0a0b93#32),(0x13c8#64,0x01429733#32),(0x13cc#64,0xfc0bdae3#32),(0x13d0#64,0xfffa4893#32),(0x13d4#64,0x0012d293#32),(0x13d8#64,0x0112d2b3#32),(0x13dc#64,0xfc9ff06f#32),(0x13a4#64,0x43fbd893#32),(0x13a8#64,0x00e8f733#32),(0x13ac#64,0x0132e9b3#32),(0x13b0#64,0x009764b3#32),(0x13b4#64,0x020a0a13#32),(0x13b8#64,0x004a8a93#32),(0x13bc#64,0x034b0e63#32),(0x13c0#64,0x000ae283#32),(0x13c4#64,0xfc0a0b93#32),(0x13c8#64,0x01429733#32),(0x13cc#64,0xfc0bdae3#32),(0x13d0#64,0xfffa4893#32),(0x13d4#64,0x0012d293#32),(0x13d8#64,0x0112d2b3#32),(0x13dc#64,0xfc9ff06f#32),(0x13a4#64,0x43fbd893#32),(0x13a8#64,0x00e8f733#32),(0x13ac#64,0x0132e9b3#32),(0x13b0#64,0x009764b3#32),(0x13b4#64,0x020a0a13#32),(0x13b8#64,0x004a8a93#32),(0x13bc#64,0x034b0e63#32)]
theorem t2Located : Located verifyImage t2 := fun x hx=>locatedSite x ((show t2 ⊆ siteWords by decide) hx)
def i2_0 : SymState := ⟨(((((RegFile.init.set .x20 (.c 0#64)).set .x22 (.c 64#64)).set .x9 (.c 0#64)).set .x19 (.c 0#64)).set .x21 (.reg .x21)),[],[]⟩
shrincs_block v2_0 := traceRun {noAlias:=true} t2 0x13c0#64 i2_0
theorem v2_0_steps (s : MachineState) (safe : v2_0.res.obligs s) :
    Steps verifyImage (i2_0.toState s 0x13c0#64) 30 30 (v2_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t2Located v2_0 ((Oblig.all_iff ..).mp safe)).1
theorem v2_0_exit (s : MachineState) : (v2_0.res.toState s).pc=0x13f8#64 ∧ (∀ a, (v2_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i2_4 : SymState := ⟨(((((RegFile.init.set .x20 (.c 0#64)).set .x22 (.c 64#64)).set .x9 (.c 0#64)).set .x19 (.c 0#64)).set .x21 (.bin .add (.reg .x21) (.c 4#64))),[],[]⟩
shrincs_block v2_4 := traceRun {noAlias:=true} t2 0x13c0#64 i2_4
theorem v2_4_steps (s : MachineState) (safe : v2_4.res.obligs s) :
    Steps verifyImage (i2_4.toState s 0x13c0#64) 30 30 (v2_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t2Located v2_4 ((Oblig.all_iff ..).mp safe)).1
theorem v2_4_exit (s : MachineState) : (v2_4.res.toState s).pc=0x13f8#64 ∧ (∀ a, (v2_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def t3 : List OpLine := [(0x13c0#64,0x000ae283#32),(0x13c4#64,0xfc0a0b93#32),(0x13c8#64,0x01429733#32),(0x13cc#64,0xfc0bdae3#32),(0x13d0#64,0xfffa4893#32),(0x13d4#64,0x0012d293#32),(0x13d8#64,0x0112d2b3#32),(0x13dc#64,0xfc9ff06f#32),(0x13a4#64,0x43fbd893#32),(0x13a8#64,0x00e8f733#32),(0x13ac#64,0x0132e9b3#32),(0x13b0#64,0x009764b3#32),(0x13b4#64,0x020a0a13#32),(0x13b8#64,0x004a8a93#32),(0x13bc#64,0x034b0e63#32),(0x13c0#64,0x000ae283#32),(0x13c4#64,0xfc0a0b93#32),(0x13c8#64,0x01429733#32),(0x13cc#64,0xfc0bdae3#32),(0x13d0#64,0xfffa4893#32),(0x13d4#64,0x0012d293#32),(0x13d8#64,0x0112d2b3#32),(0x13dc#64,0xfc9ff06f#32),(0x13a4#64,0x43fbd893#32),(0x13a8#64,0x00e8f733#32),(0x13ac#64,0x0132e9b3#32),(0x13b0#64,0x009764b3#32),(0x13b4#64,0x020a0a13#32),(0x13b8#64,0x004a8a93#32),(0x13bc#64,0x034b0e63#32),(0x13c0#64,0x000ae283#32),(0x13c4#64,0xfc0a0b93#32),(0x13c8#64,0x01429733#32),(0x13cc#64,0xfc0bdae3#32),(0x13a0#64,0x00070293#32),(0x13a4#64,0x43fbd893#32),(0x13a8#64,0x00e8f733#32),(0x13ac#64,0x0132e9b3#32),(0x13b0#64,0x009764b3#32),(0x13b4#64,0x020a0a13#32),(0x13b8#64,0x004a8a93#32),(0x13bc#64,0x034b0e63#32)]
theorem t3Located : Located verifyImage t3 := fun x hx=>locatedSite x ((show t3 ⊆ siteWords by decide) hx)
def i3_0 : SymState := ⟨(((((RegFile.init.set .x20 (.c 0#64)).set .x22 (.c 96#64)).set .x9 (.c 0#64)).set .x19 (.c 0#64)).set .x21 (.reg .x21)),[],[]⟩
shrincs_block v3_0 := traceRun {noAlias:=true} t3 0x13c0#64 i3_0
theorem v3_0_steps (s : MachineState) (safe : v3_0.res.obligs s) :
    Steps verifyImage (i3_0.toState s 0x13c0#64) 42 42 (v3_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t3Located v3_0 ((Oblig.all_iff ..).mp safe)).1
theorem v3_0_exit (s : MachineState) : (v3_0.res.toState s).pc=0x13f8#64 ∧ (∀ a, (v3_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i3_4 : SymState := ⟨(((((RegFile.init.set .x20 (.c 0#64)).set .x22 (.c 96#64)).set .x9 (.c 0#64)).set .x19 (.c 0#64)).set .x21 (.bin .add (.reg .x21) (.c 4#64))),[],[]⟩
shrincs_block v3_4 := traceRun {noAlias:=true} t3 0x13c0#64 i3_4
theorem v3_4_steps (s : MachineState) (safe : v3_4.res.obligs s) :
    Steps verifyImage (i3_4.toState s 0x13c0#64) 42 42 (v3_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t3Located v3_4 ((Oblig.all_iff ..).mp safe)).1
theorem v3_4_exit (s : MachineState) : (v3_4.res.toState s).pc=0x13f8#64 ∧ (∀ a, (v3_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def t4 : List OpLine := [(0x13c0#64,0x000ae283#32),(0x13c4#64,0xfc0a0b93#32),(0x13c8#64,0x01429733#32),(0x13cc#64,0xfc0bdae3#32),(0x13d0#64,0xfffa4893#32),(0x13d4#64,0x0012d293#32),(0x13d8#64,0x0112d2b3#32),(0x13dc#64,0xfc9ff06f#32),(0x13a4#64,0x43fbd893#32),(0x13a8#64,0x00e8f733#32),(0x13ac#64,0x0132e9b3#32),(0x13b0#64,0x009764b3#32),(0x13b4#64,0x020a0a13#32),(0x13b8#64,0x004a8a93#32),(0x13bc#64,0x034b0e63#32),(0x13c0#64,0x000ae283#32),(0x13c4#64,0xfc0a0b93#32),(0x13c8#64,0x01429733#32),(0x13cc#64,0xfc0bdae3#32),(0x13d0#64,0xfffa4893#32),(0x13d4#64,0x0012d293#32),(0x13d8#64,0x0112d2b3#32),(0x13dc#64,0xfc9ff06f#32),(0x13a4#64,0x43fbd893#32),(0x13a8#64,0x00e8f733#32),(0x13ac#64,0x0132e9b3#32),(0x13b0#64,0x009764b3#32),(0x13b4#64,0x020a0a13#32),(0x13b8#64,0x004a8a93#32),(0x13bc#64,0x034b0e63#32),(0x13c0#64,0x000ae283#32),(0x13c4#64,0xfc0a0b93#32),(0x13c8#64,0x01429733#32),(0x13cc#64,0xfc0bdae3#32),(0x13a0#64,0x00070293#32),(0x13a4#64,0x43fbd893#32),(0x13a8#64,0x00e8f733#32),(0x13ac#64,0x0132e9b3#32),(0x13b0#64,0x009764b3#32),(0x13b4#64,0x020a0a13#32),(0x13b8#64,0x004a8a93#32),(0x13bc#64,0x034b0e63#32),(0x13c0#64,0x000ae283#32),(0x13c4#64,0xfc0a0b93#32),(0x13c8#64,0x01429733#32),(0x13cc#64,0xfc0bdae3#32),(0x13a0#64,0x00070293#32),(0x13a4#64,0x43fbd893#32),(0x13a8#64,0x00e8f733#32),(0x13ac#64,0x0132e9b3#32),(0x13b0#64,0x009764b3#32),(0x13b4#64,0x020a0a13#32),(0x13b8#64,0x004a8a93#32),(0x13bc#64,0x034b0e63#32)]
theorem t4Located : Located verifyImage t4 := fun x hx=>locatedSite x ((show t4 ⊆ siteWords by decide) hx)
def i4_0 : SymState := ⟨(((((RegFile.init.set .x20 (.c 0#64)).set .x22 (.c 128#64)).set .x9 (.c 0#64)).set .x19 (.c 0#64)).set .x21 (.reg .x21)),[],[]⟩
shrincs_block v4_0 := traceRun {noAlias:=true} t4 0x13c0#64 i4_0
theorem v4_0_steps (s : MachineState) (safe : v4_0.res.obligs s) :
    Steps verifyImage (i4_0.toState s 0x13c0#64) 54 54 (v4_0.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t4Located v4_0 ((Oblig.all_iff ..).mp safe)).1
theorem v4_0_exit (s : MachineState) : (v4_0.res.toState s).pc=0x13f8#64 ∧ (∀ a, (v4_0.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
def i4_4 : SymState := ⟨(((((RegFile.init.set .x20 (.c 0#64)).set .x22 (.c 128#64)).set .x9 (.c 0#64)).set .x19 (.c 0#64)).set .x21 (.bin .add (.reg .x21) (.c 4#64))),[],[]⟩
shrincs_block v4_4 := traceRun {noAlias:=true} t4 0x13c0#64 i4_4
theorem v4_4_steps (s : MachineState) (safe : v4_4.res.obligs s) :
    Steps verifyImage (i4_4.toState s 0x13c0#64) 54 54 (v4_4.res.toState s) :=
  (traceRun_sound _ _ s _ _ _ _ t4Located v4_4 ((Oblig.all_iff ..).mp safe)).1
theorem v4_4_exit (s : MachineState) : (v4_4.res.toState s).pc=0x13f8#64 ∧ (∀ a, (v4_4.res.toState s).getMem a=s.getMem a) := ⟨rfl, fun _ => rfl⟩
#print axioms v4_4_steps
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs2
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs2Values
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs2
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
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyLimbs2Values
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyReflect0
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

def directTape : List OpLine := [(0x11fc#64,0x00f97a63#32)]
private theorem direct_located : Located verifyImage directTape := by
  intro x hx
  simp only [directTape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 127 [0x00f97a63#32] (by decide) (by decide +kernel)
shrincs_block directResult := (branchRun {noAlias:=true} 0x1210#64 directTape SymState.init).map Prod.fst
wots_guards directGuards := ((branchRun {noAlias:=true} 0x1210#64 directTape SymState.init).map Prod.snd).getD []
theorem direct_run (s : MachineState) (p : s.pc = 0x11fc#64)
    (branch : (s.getReg .x18).ult (s.getReg .x15)=false) (order : rawValue s≤rowTotal s) :
    let t:=directResult.res.toState s
    Steps verifyImage s 1 1 t ∧ t.pc=0x1210#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧
    pairNat (t.getReg .x31) (t.getReg .x8)=rawValue s := by
  have guard : GuardsHold s directGuards.val := by
    intro x hx
    simp only [directGuards.val,List.mem_singleton] at hx
    subst x
    change (if !(s.getReg .x18).ult (s.getReg .x15) then 4624#64 else 4608#64) = _
    simp [branch]
  have st:=(branchRun_sound _ _ s _ _ _ _ _ direct_located (unpack directResult directGuards)
    (fun o ho=>by change o∈[] at ho;cases ho) guard).1
  change Steps verifyImage (SymState.init.toState s 4604#64) 1 1 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_⟩
  rfl
def reflectedTape : List OpLine := [(0x11fc#64,0x00f97a63#32),(0x1200#64,0x01feb733#32),(0x1204#64,0x408f0433#32),(0x1208#64,0x40e40433#32),(0x120c#64,0x41fe8fb3#32)]
private theorem reflected_located : Located verifyImage reflectedTape := by
  intro x hx
  simp only [reflectedTape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 127 [0x00f97a63#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 128 [0x01feb733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 129 [0x408f0433#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 130 [0x40e40433#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 131 [0x41fe8fb3#32] (by decide) (by decide +kernel)
shrincs_block reflectedResult := (branchRun {noAlias:=true} 0x1210#64 reflectedTape SymState.init).map Prod.fst
wots_guards reflectedGuards := ((branchRun {noAlias:=true} 0x1210#64 reflectedTape SymState.init).map Prod.snd).getD []
theorem reflected_run (s : MachineState) (p : s.pc = 0x11fc#64)
    (branch : (s.getReg .x18).ult (s.getReg .x15)=true) (order : rawValue s≤rowTotal s) :
    let t:=reflectedResult.res.toState s
    Steps verifyImage s 5 5 t ∧ t.pc=0x1210#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧
    pairNat (t.getReg .x31) (t.getReg .x8)=rowTotal s-rawValue s := by
  have guard : GuardsHold s reflectedGuards.val := by
    intro x hx
    simp only [reflectedGuards.val,List.mem_singleton] at hx
    subst x
    change (if !(s.getReg .x18).ult (s.getReg .x15) then 4624#64 else 4608#64) = _
    simp [branch]
  have st:=(branchRun_sound _ _ s _ _ _ _ _ reflected_located (unpack reflectedResult reflectedGuards)
    (fun o ho=>by change o∈[] at ho;cases ho) guard).1
  change Steps verifyImage (SymState.init.toState s 4604#64) 5 5 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_⟩
  have c : (if (s.getReg .x29).ult (s.getReg .x31) then (1:Word) else 0)=borrow (s.getReg .x29) (s.getReg .x31) := by simp [borrow,BitVec.ult]
  change pairNat (s.getReg .x29-s.getReg .x31) (s.getReg .x30-s.getReg .x8-(if (s.getReg .x29).ult (s.getReg .x31) then 1 else 0))=_
  rw [c];exact pair_sub _ _ _ _ order
#print axioms reflected_run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyReflect0
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyReflect1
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

def directTape : List OpLine := [(0x1354#64,0x015bfa63#32)]
private theorem direct_located : Located verifyImage directTape := by
  intro x hx
  simp only [directTape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 213 [0x015bfa63#32] (by decide) (by decide +kernel)
shrincs_block directResult := (branchRun {noAlias:=true} 0x1368#64 directTape SymState.init).map Prod.fst
wots_guards directGuards := ((branchRun {noAlias:=true} 0x1368#64 directTape SymState.init).map Prod.snd).getD []
theorem direct_run (s : MachineState) (p : s.pc = 0x1354#64)
    (branch : (s.getReg .x23).ult (s.getReg .x21)=false) (order : rawValue s≤rowTotal s) :
    let t:=directResult.res.toState s
    Steps verifyImage s 1 1 t ∧ t.pc=0x1368#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧
    pairNat (t.getReg .x22) (t.getReg .x24)=rawValue s := by
  have guard : GuardsHold s directGuards.val := by
    intro x hx
    simp only [directGuards.val,List.mem_singleton] at hx
    subst x
    change (if !(s.getReg .x23).ult (s.getReg .x21) then 4968#64 else 4952#64) = _
    simp [branch]
  have st:=(branchRun_sound _ _ s _ _ _ _ _ direct_located (unpack directResult directGuards)
    (fun o ho=>by change o∈[] at ho;cases ho) guard).1
  change Steps verifyImage (SymState.init.toState s 4948#64) 1 1 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_⟩
  rfl
def reflectedTape : List OpLine := [(0x1354#64,0x015bfa63#32),(0x1358#64,0x016eb733#32),(0x135c#64,0x418f02b3#32),(0x1360#64,0x40e28c33#32),(0x1364#64,0x416e8b33#32)]
private theorem reflected_located : Located verifyImage reflectedTape := by
  intro x hx
  simp only [reflectedTape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 213 [0x015bfa63#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 214 [0x016eb733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 215 [0x418f02b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 216 [0x40e28c33#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 217 [0x416e8b33#32] (by decide) (by decide +kernel)
shrincs_block reflectedResult := (branchRun {noAlias:=true} 0x1368#64 reflectedTape SymState.init).map Prod.fst
wots_guards reflectedGuards := ((branchRun {noAlias:=true} 0x1368#64 reflectedTape SymState.init).map Prod.snd).getD []
theorem reflected_run (s : MachineState) (p : s.pc = 0x1354#64)
    (branch : (s.getReg .x23).ult (s.getReg .x21)=true) (order : rawValue s≤rowTotal s) :
    let t:=reflectedResult.res.toState s
    Steps verifyImage s 5 5 t ∧ t.pc=0x1368#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧
    pairNat (t.getReg .x22) (t.getReg .x24)=rowTotal s-rawValue s := by
  have guard : GuardsHold s reflectedGuards.val := by
    intro x hx
    simp only [reflectedGuards.val,List.mem_singleton] at hx
    subst x
    change (if !(s.getReg .x23).ult (s.getReg .x21) then 4968#64 else 4952#64) = _
    simp [branch]
  have st:=(branchRun_sound _ _ s _ _ _ _ _ reflected_located (unpack reflectedResult reflectedGuards)
    (fun o ho=>by change o∈[] at ho;cases ho) guard).1
  change Steps verifyImage (SymState.init.toState s 4948#64) 5 5 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_⟩
  have c : (if (s.getReg .x29).ult (s.getReg .x22) then (1:Word) else 0)=borrow (s.getReg .x29) (s.getReg .x22) := by simp [borrow,BitVec.ult]
  change pairNat (s.getReg .x29-s.getReg .x22) (s.getReg .x30-s.getReg .x24-(if (s.getReg .x29).ult (s.getReg .x22) then 1 else 0))=_
  rw [c];exact pair_sub _ _ _ _ order
#print axioms reflected_run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyReflect1
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyReflect2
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

def directTape : List OpLine := [(0x13f8#64,0x00f97a63#32),(0x140c#64,0x00048e93#32),(0x1410#64,0x00098f13#32),(0x1414#64,0xce9ff06f#32)]
private theorem direct_located : Located verifyImage directTape := by
  intro x hx
  simp only [directTape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 254 [0x00f97a63#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 259 [0x00048e93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 260 [0x00098f13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 261 [0xce9ff06f#32] (by decide) (by decide +kernel)
shrincs_block directResult := (branchRun {noAlias:=true} 0x10fc#64 directTape SymState.init).map Prod.fst
wots_guards directGuards := ((branchRun {noAlias:=true} 0x10fc#64 directTape SymState.init).map Prod.snd).getD []
theorem direct_run (s : MachineState) (p : s.pc = 0x13f8#64)
    (branch : (s.getReg .x18).ult (s.getReg .x15)=false) (order : rawValue s≤rowTotal s) :
    let t:=directResult.res.toState s
    Steps verifyImage s 4 4 t ∧ t.pc=0x10fc#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧
    pairNat (t.getReg .x29) (t.getReg .x30)=rawValue s := by
  have guard : GuardsHold s directGuards.val := by
    intro x hx
    simp only [directGuards.val,List.mem_singleton] at hx
    subst x
    change (if !(s.getReg .x18).ult (s.getReg .x15) then 5132#64 else 5116#64) = _
    simp [branch]
  have st:=(branchRun_sound _ _ s _ _ _ _ _ direct_located (unpack directResult directGuards)
    (fun o ho=>by change o∈[] at ho;cases ho) guard).1
  change Steps verifyImage (SymState.init.toState s 5112#64) 4 4 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_⟩
  rfl
def reflectedTape : List OpLine := [(0x13f8#64,0x00f97a63#32),(0x13fc#64,0x009eb733#32),(0x1400#64,0x413f08b3#32),(0x1404#64,0x40e889b3#32),(0x1408#64,0x409e84b3#32),(0x140c#64,0x00048e93#32),(0x1410#64,0x00098f13#32),(0x1414#64,0xce9ff06f#32)]
private theorem reflected_located : Located verifyImage reflectedTape := by
  intro x hx
  simp only [reflectedTape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 254 [0x00f97a63#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 255 [0x009eb733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 256 [0x413f08b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 257 [0x40e889b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 258 [0x409e84b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 259 [0x00048e93#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 260 [0x00098f13#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 261 [0xce9ff06f#32] (by decide) (by decide +kernel)
shrincs_block reflectedResult := (branchRun {noAlias:=true} 0x10fc#64 reflectedTape SymState.init).map Prod.fst
wots_guards reflectedGuards := ((branchRun {noAlias:=true} 0x10fc#64 reflectedTape SymState.init).map Prod.snd).getD []
theorem reflected_run (s : MachineState) (p : s.pc = 0x13f8#64)
    (branch : (s.getReg .x18).ult (s.getReg .x15)=true) (order : rawValue s≤rowTotal s) :
    let t:=reflectedResult.res.toState s
    Steps verifyImage s 8 8 t ∧ t.pc=0x10fc#64 ∧
    (∀ a, t.getMem a=s.getMem a) ∧
    pairNat (t.getReg .x29) (t.getReg .x30)=rowTotal s-rawValue s := by
  have guard : GuardsHold s reflectedGuards.val := by
    intro x hx
    simp only [reflectedGuards.val,List.mem_singleton] at hx
    subst x
    change (if !(s.getReg .x18).ult (s.getReg .x15) then 5132#64 else 5116#64) = _
    simp [branch]
  have st:=(branchRun_sound _ _ s _ _ _ _ _ reflected_located (unpack reflectedResult reflectedGuards)
    (fun o ho=>by change o∈[] at ho;cases ho) guard).1
  change Steps verifyImage (SymState.init.toState s 5112#64) 8 8 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_⟩
  have c : (if (s.getReg .x29).ult (s.getReg .x9) then (1:Word) else 0)=borrow (s.getReg .x29) (s.getReg .x9) := by simp [borrow,BitVec.ult]
  change pairNat (s.getReg .x29-s.getReg .x9) (s.getReg .x30-s.getReg .x19-(if (s.getReg .x29).ult (s.getReg .x9) then 1 else 0))=_
  rw [c];exact pair_sub _ _ _ _ order
#print axioms reflected_run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyReflect2
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyRerank
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def frame (r : Reg) := r≠.x11 ∧ r≠.x12 ∧ r≠.x14 ∧ r≠.x16 ∧ r≠.x17
def input (s : MachineState) := pairNat (s.getReg .x11) (s.getReg .x12)
def top (s : MachineState) := pairNat (s.getReg .x31) (s.getReg .x8)
def remPrefix (s : MachineState) := pairNat (s.getReg .x29) (s.getReg .x30)
def tape : List OpLine := [(4348#64,0x01f5b733#32),(4352#64,0x40860633#32),(4356#64,0x41f588b3#32),(4360#64,0x01d885b3#32),(4364#64,0x0115b8b3#32),(4368#64,0x41e70733#32),(4372#64,0x40e60633#32),(4376#64,0x00180813#32),(4380#64,0x01160633#32),(4384#64,0x2ed80c63#32)]
theorem located : Located verifyImage tape := by
  intro x hx
  simp only [tape,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 63 [0x01f5b733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 64 [0x40860633#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 65 [0x41f588b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 66 [0x01d885b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 67 [0x0115b8b3#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 68 [0x41e70733#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 69 [0x40e60633#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 70 [0x00180813#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 71 [0x01160633#32] (by decide) (by decide +kernel)
  · exact ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Verify.Code.codeAt 72 [0x2ed80c63#32] (by decide) (by decide +kernel)
private theorem unpack {a : Option (Result × List Guard)} {r : Result} {g : List Guard}
    (hr : a.map Prod.fst=some r) (hg : (a.map Prod.snd).getD []=g) : a=some (r,g) := by
  cases a with
  | none => cases hr
  | some p => obtain ⟨x,y⟩:=p; simp_all
private theorem delta (a b : Word) : (if a.ult b then (1:Word) else 0)=borrow a b := by
  simp [borrow,BitVec.ult]
shrincs_block advanceResult := (branchRun {noAlias:=true} 4388#64 tape SymState.init).map Prod.fst
wots_guards advanceGuard := ((branchRun {noAlias:=true} 4388#64 tape SymState.init).map Prod.snd).getD []
theorem advance_run (s : MachineState) (p : s.pc = 4348#64)
    (next : s.getReg .x16+1 ≠ s.getReg .x13)
    (ord : remPrefix s≤top s) (inside : top s-remPrefix s ≤ input s) :
    let t:=advanceResult.res.toState s
    Steps verifyImage s 10 10 t ∧ t.pc=4388#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x16=s.getReg .x16+1 ∧ input t=input s-(top s-remPrefix s) := by
  have g : GuardsHold s advanceGuard.val := by
    intro x hx
    simp only [advanceGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    change (if (s.getReg .x16+1 == s.getReg .x13) then 5144#64 else 4388#64)=4388#64
    simp [next] <;> exact next
  have st:=(branchRun_sound _ _ s _ _ _ _ _ located (unpack advanceResult advanceGuard) (fun o ho=>by change o∈[] at ho;cases ho) g).1
  change Steps verifyImage (SymState.init.toState s 4348#64) 10 10 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,?_⟩
  · intro r hr;cases r <;> simp [frame] at hr <;> rfl
  · let a:=s.getReg .x11;let b:=s.getReg .x12;let c:=s.getReg .x31;let d:=s.getReg .x8;let e:=s.getReg .x29;let f:=s.getReg .x30
    change pairNat ((a-c)+e) (b-d-((if a.ult c then 1 else 0)-f)+(if ((a-c)+e).ult (a-c) then 1 else 0))=_
    rw [delta,delta];exact rerank a b c d e f ord inside
shrincs_block lastResult := (branchRun {noAlias:=true} 5144#64 tape SymState.init).map Prod.fst
wots_guards lastGuard := ((branchRun {noAlias:=true} 5144#64 tape SymState.init).map Prod.snd).getD []
theorem last_run (s : MachineState) (p : s.pc = 4348#64)
    (next : s.getReg .x16+1 = s.getReg .x13)
    (ord : remPrefix s≤top s) (inside : top s-remPrefix s ≤ input s) :
    let t:=lastResult.res.toState s
    Steps verifyImage s 10 10 t ∧ t.pc=5144#64 ∧
      (∀ a,t.getMem a=s.getMem a) ∧ (∀ r,frame r→t.getReg r=s.getReg r) ∧
      t.getReg .x16=s.getReg .x16+1 ∧ input t=input s-(top s-remPrefix s) := by
  have g : GuardsHold s lastGuard.val := by
    intro x hx
    simp only [lastGuard.val,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    change (if (s.getReg .x16+1 == s.getReg .x13) then 5144#64 else 4388#64)=5144#64
    simp [next] <;> exact next
  have st:=(branchRun_sound _ _ s _ _ _ _ _ located (unpack lastResult lastGuard) (fun o ho=>by change o∈[] at ho;cases ho) g).1
  change Steps verifyImage (SymState.init.toState s 4348#64) 10 10 _ at st
  rw [←p,SymState.init_toState] at st
  refine ⟨st,rfl,fun _=>rfl,?_,rfl,?_⟩
  · intro r hr;cases r <;> simp [frame] at hr <;> rfl
  · let a:=s.getReg .x11;let b:=s.getReg .x12;let c:=s.getReg .x31;let d:=s.getReg .x8;let e:=s.getReg .x29;let f:=s.getReg .x30
    change pairNat ((a-c)+e) (b-d-((if a.ult c then 1 else 0)-f)+(if ((a-c)+e).ult (a-c) then 1 else 0))=_
    rw [delta,delta];exact rerank a b c d e f ord inside
#print axioms advance_run
#print axioms last_run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyRerank
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifySearchBranch
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyCompare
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
theorem run (s : MachineState) (pc : s.pc = 0x1368#64) (ord : prefixValue s ≤ top s)
    (midpos : 0<(s.getReg .x20).toNat) (midcap : (s.getReg .x20).toNat<128) :
    ∃ (n : Nat) (t : MachineState), n≤10 ∧ Steps verifyImage s n n t ∧ t.pc=0x1288#64 ∧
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
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifySearchBranch
end
