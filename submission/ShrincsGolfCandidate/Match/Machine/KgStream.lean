import ShrincsGolfCandidate.M167_2832.Machine.Rv
import ShrincsGolfCandidate.S2795.Machine.Base
import ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
import ShrincsGolfCandidate.Match.Machine.Img
import ShrincsGolfCandidate.Match.ProgramSearchDefs
import ShrincsGolfCandidate.Match.Machine.FoldSpec
import ShrincsGolfCandidate.Match.Machine.FoldGen
import ShrincsGolfCandidate.Match.Machine.WotsDpRows
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.S2795.Machine.RodInit
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPrf
import ShrincsGolfCandidate.Match.SkelScheme
import ShrincsGolfCandidate.Match.BudHard
import ShrincsGolfCandidate.Match.CosetNTT
import ShrincsGolfCandidate.Match.Machine.FoldRun
local macro "om" : tactic => `(tactic| omega)
local macro "dc" : tactic => `(tactic| decide)
local notation "W64" => BitVec.ofNat 64
local notation "BVE" => BitVec.eq_of_toNat_eq
local notation "BVZ" => BitVec.add_zero
local notation "BVO" => BitVec.toNat_ofNat
local notation "BVA" => BitVec.toNat_add
local notation "NML" => Nat.mod_eq_of_lt
local notation "MGR" => RiscvZkvm.Rv64.MachineState.getReg_setPC
local notation "MGM" => RiscvZkvm.Rv64.MachineState.getMem_setPC
local notation "SGR" => ShrincsGolfCandidate.M167_2832.Machine.Rv.SymState.toState_getReg
local notation "SPC" => ShrincsGolfCandidate.M167_2832.Machine.Rv.SymState.toState_pc
local notation "SGM" => ShrincsGolfCandidate.M167_2832.Machine.Rv.SymState.toState_getMem
local notation "BVN" => ShrincsGolfCandidate.S2795.Machine.Base.bv_ofNat_toNat_of_lt
set_option debug.skipKernelTC true
section
namespace ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
abbrev VM_LO:Nat:=0xf80000
abbrev VM_HI:Nat:=0xfc0000
def SafeWord (a:Word):Prop:=a.toNat < VM_LO \/ VM_HI ≤ a.toNat
def safeWordBool (a:Word):Bool:=decide (a.toNat < VM_LO) || decide (VM_HI ≤ a.toNat)
def safeAccessValid (a:Word) (w:Nat):Bool:=accessValid a w && safeWordBool a
theorem safeWordBool_iff {a:Word}:safeWordBool a=true <-> SafeWord a:=by
 simp only [safeWordBool,SafeWord,Bool.or_eq_true,decide_eq_true_eq]
theorem safeAccessValid_accessValid {a:Word} {w:Nat} (h:safeAccessValid a w=true) :
    accessValid a w=true:=by
 simp only [safeAccessValid,Bool.and_eq_true] at h;exact h.1
theorem safeAccessValid_safeWord {a:Word} {w:Nat} (h:safeAccessValid a w=true) :
    SafeWord a:=by
 simp only [safeAccessValid,safeWordBool,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
 exact h.2
theorem safeAccessValid_of_accessValid {a:Word} {w:Nat}
    (hv:accessValid a w=true) (hs:SafeWord a):safeAccessValid a w=true:=by
 simp only [safeAccessValid,safeWordBool,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
 exact ⟨hv,hs⟩
theorem safeAccessValid_of_nat (a:Word) (w:Nat) (h1:a.toNat+w ≤ MEMORY_BYTES)
    (h2:a.toNat % w=0) (hs:SafeWord a):safeAccessValid a w=true :=
 safeAccessValid_of_accessValid (accessValid_of_nat a w h1 h2) hs
theorem safeAccessValid_of_align8 {a:Nat} (h8:a % 8=0) (hhi:a+8 ≤ MEMORY_BYTES)
    (hs:a < VM_LO \/ VM_HI ≤ a):safeAccessValid (W64 a) 8=true:=by
 have hmb:MEMORY_BYTES=16777216:=rfl
 have hn:(W64 a).toNat=a:=BVN (by om)
 exact safeAccessValid_of_nat _ 8 (by om) (by om) (by unfold SafeWord;om)
def SafeInstr (s:MachineState):Instruction -> Prop
 | .base i =>
  match memAccess s i with
  | some (addr,_,_) => SafeWord addr
  | none => True
 | .word _ _ _ _ => True
 | .sraiw _ _ _ => True
def SafeHash (s:MachineState):Prop :=
 ((s.getReg .x10).toNat+(s.getReg .x11).toNat ≤ VM_LO \/ VM_HI ≤ (s.getReg .x10).toNat) /\
 ((s.getReg .x12).toNat+32 ≤ VM_LO \/ VM_HI ≤ (s.getReg .x12).toNat)
theorem SafeInstr_setPC {s:MachineState} {pc:Word} {i:Instruction} (h:SafeInstr s i) :
    SafeInstr (s.setPC pc) i:=by
 cases i with
 | base j => cases j <;> simp only [SafeInstr,memAccess,MGR] at h ⊢ <;> exact h
 | word _ _ _ _ => trivial
 | sraiw _ _ _ => trivial
def watch:Micro → Bool
 | .store .d a b o =>
   [(Reg.x2,Reg.x1,120#64),(.x2,.x1,136#64),
    (.x3,.x10,0),(.x3,.x12,16),(.x3,.x13,24),
    (.x3,.x15,32),(.x3,.x16,40),(.x5,.x28,16),
    (.x24,.x6,24),(.x24,.x6,8),(.x24,.x7,16),(.x24,.x5,24)].contains (a,b,o)
 | .store .w a .x10 o => (a == .x5 || a == .x6) && o == 0
 | _ => false

def limit (s:MachineState):Micro → Prop
 | .store _ a _ o =>
   let z := (s.getReg a + o).toNat
   if a == .x2 then (if o == 120 then 0x1060 else VM_HI) ≤ z
   else z < (if a == .x3 then 0x1060 else VM_LO)
 | _ => True

def Guard (s:MachineState) (i:Instruction):Prop :=
 match classify i with
 | some m => if watch m then limit s m else True
 | none => True

theorem guardPC {s:MachineState} {p:Word} {i:Instruction}
 (h:Guard s i):Guard (s.setPC p) i := by
 unfold Guard at *
 cases hm:classify i with
 | none => trivial
 | some m =>
   rw [hm] at h
   cases m <;> simp only [limit,MachineState.getReg_setPC] at h ⊢ <;> exact h

def Trace (s:MachineState) (cfg:Config) :
 List (BitVec 32) → Word → Nat → SymState → Prop
 | w::ws,pc,f+1,σ =>
   match decodeInstruction w with
   | some i =>
     match classify i with
     | some m =>
       let rest := match symMicro cfg pc σ m with
         | some (τ,none) => Trace s cfg ws (pc+4) f τ
         | _ => True
       if watch m then limit (σ.toState s pc) m ∧ rest else rest
     | none => True
   | none => True
 | _,_,_,_ => True

theorem splitTrace {s cfg w ws pc f σ i m}
 (hd:decodeInstruction w=some i) (hc:classify i=some m)
 (h:Trace s cfg (w::ws) pc (f+1) σ) :
 Guard (σ.toState s pc) i ∧
 (match symMicro cfg pc σ m with
  | some (τ,none) => Trace s cfg ws (pc+4) f τ
  | _ => True) := by
 simp only [Trace,hd,hc] at h
 simp only [Guard,hc]
 cases e:watch m <;> simp_all only [e,Bool.false_eq_true,↓reduceIte,true_and]
def HG (s:MachineState) := s.pc ≠ 0x1e84#64 ∧ (s.pc=0x1fdc#64 → s.getReg .x12=0x1040#64)
inductive SafeSteps (image:Image):MachineState -> Nat -> Nat -> MachineState -> Prop where
 | refl (s:MachineState):SafeSteps image s 0 0 s
 | step {s t u:MachineState} {i:Instruction} {k c:Nat}
     (hf:fetch image s=some i) (hs:ordinaryStep s i=some t)
     (hsafe:SafeInstr s i) (hg:Guard s i) (tail:SafeSteps image t k c u) :
     SafeSteps image s (k+1) (instructionCycles i+c) u
theorem SafeSteps.of_eq {image:Image} {s t:MachineState} {k c k' c':Nat}
    (h:SafeSteps image s k c t) (hk:k=k') (hc:c=c'):SafeSteps image s k' c' t:=by
 subst hk hc;exact h
theorem SafeSteps.trans {image:Image} {s t u:MachineState} {k₁ c₁ k₂ c₂:Nat}
    (h₁:SafeSteps image s k₁ c₁ t) (h₂:SafeSteps image t k₂ c₂ u) :
    SafeSteps image s (k₁+k₂) (c₁+c₂) u:=by
 induction h₁ with
 | refl => simpa using h₂
 | @step s t u i k c hf hs hsafe hg _ ih =>
  exact SafeSteps.of_eq (SafeSteps.step hf hs hsafe hg (ih h₂)) (by om) (by om)
theorem SafeSteps.toSteps {image:Image} {s t:MachineState} {k c:Nat}
    (h:SafeSteps image s k c t):Steps image s k c t:=by
 induction h with
 | refl s => exact .refl s
 | step hf hs _ _ _ ih => exact .step hf hs ih
theorem SafeSteps.execute {image:Image} {s t:MachineState} {k c:Nat}
    (h:SafeSteps image s k c t) (fuel:Nat) :
    Riscv.execute image (fuel + k) s = (fun r => r.charge c 0) <$> Riscv.execute image fuel t :=
 h.toSteps.execute fuel
theorem SafeSteps.of_ret {image:Image} {base:Word} {code:List (BitVec 32)}
    (hcode:CodeAt image base code) (idx:Nat) (hw:code[idx]?=some 0x8067#32)
    (s:MachineState) (hpc:s.pc=base+W64 (4*idx)) :
    SafeSteps image s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)):=by
 have hf:fetch image s=some (.base (.JALR .x0 .x1 0#12)):=by
  rw [CodeAt.fetch_at hcode idx _ hw s hpc,decode_ret]
 have hs:ordinaryStep s (.base (.JALR .x0 .x1 0#12)) =
     some (s.setPC (s.getReg .x1 &&& ~~~1#64)):=by
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12]
 exact SafeSteps.step hf hs trivial trivial (SafeSteps.refl _)
theorem SafeSteps.of_jal_ra {image:Image} {s:MachineState} {off:BitVec 21}
    (hf:fetch image s=some (.base (.JAL .x1 off))) :
    SafeSteps image s 1 1 ((s.setReg .x1 (s.pc+4#64)).setPC (s.pc+signExtend21 off)):=by
 have hs:ordinaryStep s (.base (.JAL .x1 off)) =
     some ((s.setReg .x1 (s.pc+4#64)).setPC (s.pc+signExtend21 off)):=by
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr]
 exact SafeSteps.step hf hs trivial trivial (SafeSteps.refl _)
end ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
def Oblig.holdsSafe (s:MachineState):Oblig -> Prop
 | .valid a w => safeAccessValid (a.eval s) w=true
 | .align8 b => (b.eval s).toNat % 8=0
 | .ne a b => a.eval s ≠ b.eval s
theorem Oblig.holdsSafe_toHolds {s:MachineState} {o:Oblig} (h:o.holdsSafe s):o.holds s:=by
 cases o with
 | valid a w => exact safeAccessValid_accessValid h
 | align8 _ => exact h
 | ne _ _ => exact h
def Oblig.allSafe (s:MachineState):List Oblig -> Prop
 | [] => True
 | [o] => o.holdsSafe s
 | o :: os => o.holdsSafe s /\ Oblig.allSafe s os
theorem Oblig.allSafe_iff (s:MachineState) (os:List Oblig) :
    Oblig.allSafe s os <-> ∀ o ∈ os,o.holdsSafe s:=by
 induction os with
 | nil => simp [Oblig.allSafe]
 | cons o os ih =>
  cases os with
  | nil => simp [Oblig.allSafe]
  | cons o' os' => simp only [Oblig.allSafe] at ih ⊢;simp [ih]
def Result.obligsSafe (r:Result) (s:MachineState):Prop:=Oblig.allSafe s r.st.obl
theorem Oblig.holdsSafe_setPC (s:MachineState) (pc:Word) (o:Oblig) :
    o.holdsSafe (s.setPC pc) <-> o.holdsSafe s:=by
 cases o <;> simp only [Oblig.holdsSafe,Addr.eval_setPC,E.eval_setPC]
theorem Oblig.allSafe_setPC (s:MachineState) (pc:Word) (os:List Oblig) :
    Oblig.allSafe (s.setPC pc) os <-> Oblig.allSafe s os:=by
 rw [Oblig.allSafe_iff,Oblig.allSafe_iff]
 exact forall_congr' fun o => forall_congr' fun _ => Oblig.holdsSafe_setPC s pc o
def Micro.safe (s:MachineState):Micro -> Prop
 | .load _ _ rs off => SafeWord (s.getReg rs+off)
 | .store _ rs1 _ off => SafeWord (s.getReg rs1+off)
 | _ => True
end ShrincsGolfCandidate.M167_2832.Machine.Rv
namespace ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxHeartbeats 1000000 in
theorem classify_safe {i:Instruction} {m:Micro} (h:classify i=some m)
    {s:MachineState} (hs:m.safe s):SafeInstr s i:=by
 cases i with
 | base i =>
  cases i <;> simp only [classify,Option.some.injEq,reduceCtorEq] at h <;> subst h <;>
   first | trivial | exact hs
 | word _ _ _ _ => trivial
 | sraiw _ _ _ => trivial
def symMicroConstSafe (σ:SymState):Micro -> Bool
 | .load _ _ rs off =>
  let a:=norm (mkAdd (σ.regs.get rs) (.c off))
  match a.base with | none => safeWordBool a.off | some _ => true
 | .store _ rs1 _ off =>
  let a:=norm (mkAdd (σ.regs.get rs1) (.c off))
  match a.base with | none => safeWordBool a.off | some _ => true
 | _ => true
def symRunConstSafe (cfg:Config):List (BitVec 32) -> Word -> Nat -> SymState -> Bool
 | [],_,_,_ => true
 | _,_,0,_ => true
 | w :: ws,pc,fuel+1,σ =>
  match decodeInstruction w with
  | none => false
  | some i =>
   if isEcall i then true
   else match classify i with
   | none => false
   | some m =>
    symMicroConstSafe σ m &&
    match symMicro cfg pc σ m with
    | none => false
    | some (σ',none) => symRunConstSafe cfg ws (pc+4) fuel σ'
    | some (_,some _) => true
theorem subKey_sub {σ σ₂:SymState} {a key:Addr} {bo:Nat}
    (h:subKey σ a=(σ₂,key,bo)):σ.obl ⊆ σ₂.obl:=by
 unfold subKey at h
 cases ha:a.base <;> simp only [ha,Prod.mk.injEq] at h
 · rw [← h.1];exact List.Subset.refl _
 · rw [← h.1];exact SymState.addObl_sub σ _
theorem checkValid_safe {σ σ₁:SymState} {a:Addr} {w:Nat} (h:checkValid σ a w=some σ₁)
    (hcs:match a.base with | none => safeWordBool a.off=true | some _ => True)
    (s:MachineState) (hobl:∀ o ∈ σ₁.obl,o.holdsSafe s) :
    SafeWord (a.eval s):=by
 unfold checkValid at h
 cases hb:a.base with
 | none =>
  simp only [hb] at h hcs
  simp only [Addr.eval,hb]
  exact safeWordBool_iff.mp hcs
 | some b =>
  simp only [hb,Option.some.injEq] at h;subst h
  exact safeAccessValid_safeWord (hobl _ (SymState.addObl_mem_obl _ _))
theorem symMicro_safe {cfg:Config} {pc:Word} {σ σ':SymState} {m:Micro} {ctl:Option E}
    (h:symMicro cfg pc σ m=some (σ',ctl)) (hcs:symMicroConstSafe σ m=true)
    (s:MachineState) (hobl:∀ o ∈ σ'.obl,o.holdsSafe s) :
    m.safe (σ.toState s pc):=by
 cases m with
 | load k rd rs off =>
  simp only [symMicro] at h
  split at h
  · cases h
  · rename_i σ₁ hcv
    have haddr:(norm (mkAdd (σ.regs.get rs) (.c off))).eval s=(σ.toState s pc).getReg rs+off:=by
     rw [norm_eval,mkAdd_eval];simp [E.eval]
    have hcs':match (norm (mkAdd (σ.regs.get rs) (.c off))).base with
        | none => safeWordBool (norm (mkAdd (σ.regs.get rs) (.c off))).off=true
        | some _ => True:=by
     simp only [symMicroConstSafe] at hcs
     cases hb:(norm (mkAdd (σ.regs.get rs) (.c off))).base <;> simp [hb] at hcs ⊢
     exact hcs
    simp only [Micro.safe,← haddr]
    split at h
    · split at h
      · cases h
      · rename_i v os hr;simp only [Option.some.injEq,Prod.mk.injEq] at h;obtain ⟨rfl,rfl⟩:=h
        exact checkValid_safe hcv hcs' s (fun o ho => hobl o (SymState.addObls_sub σ₁ os ho))
    · generalize hsk:subKey σ₁ (norm (mkAdd (σ.regs.get rs) (E.c off)))=p at h
      obtain ⟨σ₂,key,bo⟩:=p;simp only at h
      split at h
      · cases h
      · rename_i w os hr;simp only [Option.some.injEq,Prod.mk.injEq] at h;obtain ⟨rfl,rfl⟩:=h
        exact checkValid_safe hcv hcs' s (fun o ho => hobl o (SymState.addObls_sub σ₂ os (subKey_sub hsk ho)))
 | store k rs1 rs2 off =>
  simp only [symMicro] at h
  split at h
  · cases h
  · rename_i σ₁ hcv
    have haddr:(norm (mkAdd (σ.regs.get rs1) (.c off))).eval s=(σ.toState s pc).getReg rs1+off:=by
     rw [norm_eval,mkAdd_eval];simp [E.eval]
    have hcs':match (norm (mkAdd (σ.regs.get rs1) (.c off))).base with
        | none => safeWordBool (norm (mkAdd (σ.regs.get rs1) (.c off))).off=true
        | some _ => True:=by
     simp only [symMicroConstSafe] at hcs
     cases hb:(norm (mkAdd (σ.regs.get rs1) (.c off))).base <;> simp [hb] at hcs ⊢
     exact hcs
    simp only [Micro.safe,← haddr]
    split at h
    · simp only [Option.some.injEq,Prod.mk.injEq] at h;obtain ⟨rfl,rfl⟩:=h
      exact checkValid_safe hcv hcs' s hobl
    · generalize hsk:subKey σ₁ (norm (mkAdd (σ.regs.get rs1) (E.c off)))=p at h
      obtain ⟨σ₂,key,bo⟩:=p;simp only at h
      split at h
      · cases h
      · rename_i old os hr;simp only [Option.some.injEq,Prod.mk.injEq] at h;obtain ⟨rfl,rfl⟩:=h
        exact checkValid_safe hcv hcs' s (fun o ho => hobl o (SymState.addObls_sub σ₂ os (subKey_sub hsk ho)))
 | _ => trivial
theorem symRunAux_safe_sound (cfg:Config) (image:Image) (s:MachineState) :
    ∀ (code:List (BitVec 32)) (pc:Word) (fuel:Nat) (σ:SymState) (r:Result),
     symRunAux cfg code pc fuel σ=some r ->
     symRunConstSafe cfg code pc fuel σ=true ->
     Trace s cfg code pc fuel σ -> CodeAt image pc code ->
     (∀ o ∈ r.st.obl,o.holdsSafe s) ->
     SafeSteps image (σ.toState s pc) r.steps r.cycles (r.toState s) /\ σ.obl ⊆ r.st.obl /\
      (r.stop=.ecall -> fetch image (r.toState s)=some (.base .ECALL)):=by
 intro code
 induction code with
 | nil =>
  intro pc fuel σ r h _ _ _ _
  cases fuel <;> simp only [symRunAux,Option.some.injEq] at h <;> subst h <;>
   exact ⟨SafeSteps.refl _,List.Subset.refl _,by simp⟩
 | cons w ws ih =>
  intro pc fuel σ r h hcs ht hcode hobl
  cases fuel with
  | zero =>
   simp only [symRunAux,Option.some.injEq] at h;subst h
   exact ⟨SafeSteps.refl _,List.Subset.refl _,by simp⟩
  | succ f =>
   simp only [symRunAux] at h
   simp only [symRunConstSafe] at hcs
   split at h
   · cases h
   · rename_i i hdec
     simp only [hdec] at hcs
     split at h
     · rename_i he
       simp only [Option.some.injEq] at h;subst h
       refine ⟨SafeSteps.refl _,List.Subset.refl _,fun _ => ?_⟩
       rw [hcode.fetch _ rfl,hdec,isEcall_eq he]
     · rename_i hne
       simp only [hne] at hcs
       split at h
       · cases h
       · rename_i m hcl
         obtain ⟨hg,htail⟩:=splitTrace hdec hcl ht
         simp only [hcl] at hcs
         have ⟨hcs_m,hcs_rest⟩:symMicroConstSafe σ m=true /\
             (match symMicro cfg pc σ m with | none => false | some (σ',none) => symRunConstSafe cfg ws (pc+4) f σ' | some (_,some _) => true)=true:=by
          cases hmcs:symMicroConstSafe σ m
          · simp [hmcs] at hcs
          · simp only [hmcs,Bool.true_and] at hcs;exact ⟨rfl,hcs⟩
         split at h
         · cases h
         · rename_i σ' hm
           simp only [hm] at hcs_rest
           split at h
           · cases h
           · rename_i r' hr'
             simp only [Option.some.injEq] at h;subst h
             obtain ⟨hsteps,hsub,hec⟩:=ih (pc+4) f σ' r' hr' hcs_rest (by rw [hm] at htail;exact htail) hcode.tail hobl
             obtain ⟨hsub',hexec⟩:=symMicro_sound hm s (fun o ho => Oblig.holdsSafe_toHolds (hobl o (hsub ho)))
             have hsafe:=symMicro_safe hm hcs_m s (fun o ho => hobl o (hsub ho))
             refine ⟨?_,List.Subset.trans hsub' hsub,hec⟩
             refine SafeSteps.step ((hcode.fetch (σ.toState s pc) rfl).trans hdec) ?_ (classify_safe hcl hsafe) hg hsteps
             rw [classify_sound hcl,hexec];rfl
         · rename_i σ' t hm
           simp only [Option.some.injEq] at h;subst h
           obtain ⟨hsub',hexec⟩:=symMicro_sound hm s (fun o ho => Oblig.holdsSafe_toHolds (hobl o ho))
           have hsafe:=symMicro_safe hm hcs_m s hobl
           refine ⟨?_,hsub',?_⟩
           · refine SafeSteps.step (i:=i) ((hcode.fetch (σ.toState s pc) rfl).trans hdec) ?_ (classify_safe hcl hsafe) hg (SafeSteps.refl _)
             rw [classify_sound hcl,hexec];rfl
           · intro hst;cases m <;> cases hst
theorem symRun_safe_sound {cfg:Config} {image:Image} {code:List (BitVec 32)} {pc:Word}
    {fuel:Nat} {r:Result} (hrun:symRun cfg code pc fuel=some r)
    (hcode:CodeAt image pc code) (s:MachineState) (hpc:s.pc=pc) (hobl:r.obligsSafe s)
    (hcs:symRunConstSafe cfg code pc fuel SymState.init=true:=by decide)
    (ht:Trace s cfg code pc fuel SymState.init:=by exact True.intro) :
    SafeSteps image s r.steps r.cycles (r.toState s):=by
 have:=(symRunAux_safe_sound cfg image s code pc fuel _ r hrun hcs ht hcode
  ((Oblig.allSafe_iff s _).mp hobl)).1
 rwa [← hpc,SymState.init_toState] at this
theorem SafeSteps.relocate {image:Image} {sub:List (BitVec 32)} {pc:Word}
    (hcode:CodeAt image pc sub) (hindep:allPcIndep sub=true)
    {s t:MachineState} {k cyc:Nat}
    (h:SafeSteps ⟨sub,[]⟩ s k cyc t) :
    SafeSteps image (s.setPC (s.pc+(pc - 0x1000#64))) k cyc (t.setPC (t.pc+(pc - 0x1000#64))):=by
 induction h with
 | refl u => exact SafeSteps.refl _
 | @step u v w i k c hf hs hsafe hg _ ih =>
  unfold Riscv.fetch at hf
  split_ifs at hf with hpc
  cases hget:sub[(u.pc.toNat - 0x1000) / 4]? with
  | none => rw [hget] at hf;cases hf
  | some word =>
   rw [hget] at hf;dsimp only at hf
   have hmem:word ∈ sub:=List.mem_of_getElem? hget
   have hind:pcIndep i=true:=by
    have hall:=List.all_eq_true.mp hindep word hmem
    simpa [hf] using hall
   set idx:=(u.pc.toNat - 0x1000) / 4
   have hupc:u.pc.toNat=0x1000+4*idx:=by om
   have hidx_lt:idx < sub.length:=by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hget;cases hget
   have hpc_eq:u.pc+(pc - 0x1000#64)=pc+W64 (4*idx):=by
    have hb1:=hcode.1;have hb3:=hcode.2.2.1
    have hsub_toNat:(pc - 0x1000#64).toNat=pc.toNat - 0x1000:=by
     rw [BitVec.toNat_sub]
     have h1000:(0x1000#64).toNat=0x1000:=rfl
     have hblt:=pc.isLt;rw [h1000];om
    have h4i:4*idx < 2 ^ 64:=by om
    apply BVE
    rw [BVA,hsub_toNat,hupc,BVA,BVO,
     NML h4i]
    have heq:0x1000+4*idx+(pc.toNat - 0x1000)=pc.toNat+4*idx:=by om
    rw [heq]
   have hf':fetch image (u.setPC (u.pc+(pc - 0x1000#64)))=some i:=by
    rw [CodeAt.fetch_at hcode idx word hget _ hpc_eq,hf]
   exact SafeSteps.step hf' (ordinaryStep_reloc (pc - 0x1000#64) hind hs) (SafeInstr_setPC hsafe) (guardPC hg) ih
theorem symRun_safe_reloc {cfg:Config} {image:Image} {sub:List (BitVec 32)} {pc:Word}
    {fuel:Nat} {r:Result}
    (hrun:symRun cfg sub 0x1000#64 fuel=some r)
    (hindep:allPcIndep sub=true)
    (hcode:CodeAt image pc sub)
    (s:MachineState) (hpc:s.pc=pc) (hobl:r.obligsSafe s)
    (hcs:symRunConstSafe cfg sub 0x1000#64 fuel SymState.init=true:=by decide)
    (ht:Trace (s.setPC 0x1000#64) cfg sub 0x1000#64 fuel SymState.init:=by exact True.intro) :
    SafeSteps image s r.steps r.cycles (r.st.toState s (r.pc.eval s+(pc - 0x1000#64))):=by
 have hcode0:CodeAt ⟨sub,[]⟩ 0x1000#64 sub:=by
  refine ⟨by dc,by dc,?_,by simp⟩
  have h1:=hcode.1;have h3:=hcode.2.2.1;have h4:(0x1000#64:Word).toNat=0x1000:=rfl;om
 have hsteps:=symRun_safe_sound hrun hcode0 (s.setPC 0x1000#64) rfl
  ((Oblig.allSafe_setPC s 0x1000#64 r.st.obl).mpr hobl) hcs ht
 have hrel:=SafeSteps.relocate hcode hindep hsteps
 have hstart:(s.setPC 0x1000#64).setPC ((s.setPC 0x1000#64).pc+(pc - 0x1000#64))=s:=by
  change s.setPC (0x1000#64+(pc - 0x1000#64))=s
  rw [show (0x1000#64+(pc - 0x1000#64))=pc by rw [BitVec.add_comm,BitVec.sub_add_cancel],← hpc]
  cases s;rfl
 have hend:(r.toState (s.setPC 0x1000#64)).setPC
     ((r.toState (s.setPC 0x1000#64)).pc+(pc - 0x1000#64)) =
     r.st.toState s (r.pc.eval s+(pc - 0x1000#64)):=by
  simp only [Result.toState,SymState.toState_setPC,SPC,E.eval_setPC,
   SymState.toState_setPC_base]
 rw [hstart,hend] at hrel
 exact hrel
def headQBase {β:Type}:OracleComp HashSpec β -> Option (Query × (BitVec 256 -> OracleComp HashSpec β))
 | .pure _ => none
 | .liftBind q c => some (q,c)
theorem headQBase_query {β:Type} (q:Query) (g:BitVec 256 -> OracleComp HashSpec β) :
    headQBase ((HashSpec.query q:OracleComp HashSpec (BitVec 256)) >>= g)=some (q,g):=rfl
theorem execSim_ghost_base {α γ β:Type} (g0:γ) (cont:α × γ -> OracleComp HashSpec β) (y:OracleComp HashSpec (α × γ)) :
    ∀ (R:Execution -> β -> Nat -> Nat -> Prop) (E:OracleComp HashSpec Execution),
     (∀ g,ExecSim R E ((Prod.fst <$> y) >>= fun a => cont (a,g))) → ExecSim R E (y >>= cont) := by
 have hinv:∀ {β':Type} {R':Execution -> β' -> Nat -> Nat -> Prop} {E':OracleComp HashSpec Execution}
     {q:Query} {g:BitVec 256 -> OracleComp HashSpec β'},
     ExecSim R' E' ((HashSpec.query q:OracleComp HashSpec (BitVec 256)) >>= g) ->
     ∃ f,E'=((HashSpec.query q:OracleComp HashSpec (BitVec 256)) >>= f) /\
      ∀ a,ExecSim (fun e b blks calls => R' e b (q.blocks+blks) (1+calls)) (f a) (g a):=by
  intro β' R' E' q g h
  generalize hp:((HashSpec.query q:OracleComp HashSpec (BitVec 256)) >>= g)=p at h
  cases h with
  | pure _ => have:=congrArg headQBase hp;rw [headQBase_query] at this;exact absurd this (by intro h;cases h)
  | @query_bind _ q' f g' h' =>
   have e:=congrArg headQBase hp
   rw [headQBase_query,headQBase_query,Option.some.injEq,Prod.mk.injEq] at e
   obtain ⟨rfl,rfl⟩:=e;exact ⟨f,rfl,h'⟩
 have hinj:∀ {β':Type} {q:Query} {f g:BitVec 256 -> OracleComp HashSpec β'},
     ((HashSpec.query q:OracleComp HashSpec (BitVec 256)) >>= f) =
     ((HashSpec.query q:OracleComp HashSpec (BitVec 256)) >>= g) -> f=g:=by
  intro β' q f g h
  have e:=congrArg headQBase h
  rw [headQBase_query,headQBase_query,Option.some.injEq,Prod.mk.injEq] at e;exact e.2
 induction y using OracleComp.inductionOn with
 | pure x => intro R E h;simpa using h x.2
 | query_bind q k ih =>
  intro R E h
  have h' : ∀ g,ExecSim R E ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= fun v => (Prod.fst <$> k v) >>= fun a => cont (a,g)) := fun g => by
   have:=h g;rwa [map_bind,bind_assoc] at this
  obtain ⟨f,hE,_⟩:=hinv (h' g0)
  subst hE
  rw [bind_assoc]
  refine ExecSim.query_bind fun a => ih a _ _ fun g => ?_
  obtain ⟨f',hE,h2⟩:=hinv (h' g)
  have:f=f':=hinj hE
  subst this
  exact h2 a
inductive SafeSimRun0 (image:Image):MachineState -> {α:Type} -> OracleComp HashSpec α ->
    Nat -> (MachineState -> α -> ExecCost -> Prop) -> Prop where
 | of_steps_val {s t:MachineState} {k cyc:Nat} {α:Type}
     (val:α) (h:SafeSteps image s k cyc t) :
     SafeSimRun0 image s (pure val) k (fun t' a c => t'=t /\ a=val /\ c=⟨k,cyc,0,0⟩)
 | of_hash {s:MachineState} {q:Query}
     (hf:fetch image s=some (.base .ECALL)) (ht0:s.getReg .x5=0#64)
     (hv:hashArgumentsValid s=true) (hsafe:SafeHash s) (hq:hashInput s=q) (hg:HG s) :
     SafeSimRun0 image s (hQuery q) 1
      (fun t a c => t=writeHash s a /\ c=⟨1,ORACLE_QUERY_RISCV_CYCLES*q.blocks,q.blocks,1⟩)
 | bind_var {s:MachineState} {α β:Type}
     {ideal₁:OracleComp HashSpec α} {ideal₂:α -> OracleComp HashSpec β}
     {m₁ M:Nat} {m₂:MachineState -> α -> ExecCost -> Nat}
     {P₁:MachineState -> α -> ExecCost -> Prop}
     {P₂:MachineState -> α -> ExecCost -> MachineState -> β -> ExecCost -> Prop}
     (h₁:SafeSimRun0 image s ideal₁ m₁ P₁) (hm:m₁ ≤ M)
     (hbound:∀ t a c₁,P₁ t a c₁ -> c₁.steps ≤ m₁ -> c₁.steps+m₂ t a c₁ ≤ M)
     (h₂:∀ t a c₁,P₁ t a c₁ -> c₁.steps ≤ m₁ ->
      SafeSimRun0 image t (ideal₂ a) (m₂ t a c₁) (P₂ t a c₁)) :
     SafeSimRun0 image s (ideal₁ >>= ideal₂) M
      (fun u b c => ∃ t a c₁ c₂,P₁ t a c₁ /\ c₁.steps ≤ m₁ /\
       P₂ t a c₁ u b c₂ /\ c₂.steps ≤ m₂ t a c₁ /\ c=c₁.add c₂)
 | ghost {s:MachineState} {α γ:Type} (g0:γ) {y:OracleComp HashSpec (α × γ)} {m:Nat}
     {P:MachineState -> α -> ExecCost -> Prop}
     (h : SafeSimRun0 image s (Prod.fst <$> y) m (fun t a c => P t a c ∧ Out (Prod.fst <$> y) a)) :
     SafeSimRun0 image s y m (fun t x c => P t x.1 c /\ Out y x)
 | conseq {s:MachineState} {α:Type}
     {ideal:OracleComp HashSpec α} {m₁ m₂:Nat}
     {P₁ P₂:MachineState -> α -> ExecCost -> Prop}
     (h:SafeSimRun0 image s ideal m₁ P₁) (hm:m₁ ≤ m₂)
     (himp:∀ t a c,P₁ t a c -> c.steps ≤ m₁ -> P₂ t a c) :
     SafeSimRun0 image s ideal m₂ P₂
theorem SafeSimRun0.bind {image:Image} {s:MachineState} {α β:Type}
    {ideal₁:OracleComp HashSpec α} {ideal₂:α -> OracleComp HashSpec β}
    {m₁ m₂:Nat}
    {P₁:MachineState -> α -> ExecCost -> Prop}
    {P₂:MachineState -> α -> ExecCost -> MachineState -> β -> ExecCost -> Prop}
    (h₁:SafeSimRun0 image s ideal₁ m₁ P₁)
    (h₂:∀ t a c₁,P₁ t a c₁ -> c₁.steps ≤ m₁ ->
     SafeSimRun0 image t (ideal₂ a) m₂ (P₂ t a c₁)) :
    SafeSimRun0 image s (ideal₁ >>= ideal₂) (m₁+m₂)
     (fun u b c => ∃ t a c₁ c₂,P₁ t a c₁ /\ c₁.steps ≤ m₁ /\
      P₂ t a c₁ u b c₂ /\ c₂.steps ≤ m₂ /\ c=c₁.add c₂) :=
 SafeSimRun0.bind_var (m₂:=fun _ _ _ => m₂) h₁ (Nat.le_add_right m₁ m₂)
  (fun _ _ _ _ hst => Nat.add_le_add_right hst m₂) h₂
theorem SafeSimRun0.of_steps {image:Image} {s t:MachineState} {k cyc:Nat}
    (h:SafeSteps image s k cyc t) :
    SafeSimRun0 image s (pure ()) k (fun t' _ c => t'=t /\ c=⟨k,cyc,0,0⟩) :=
 (SafeSimRun0.of_steps_val () h).conseq le_rfl (fun _ _ _ ⟨h1,_,h3⟩ _ => ⟨h1,h3⟩)
theorem SafeSimRun0.steps_then {image:Image} {s t:MachineState} {k cyc:Nat}
    {α:Type} {ideal:OracleComp HashSpec α} {m:Nat}
    {P:MachineState -> α -> ExecCost -> Prop}
    (hs:SafeSteps image s k cyc t) (hr:SafeSimRun0 image t ideal m P) :
    SafeSimRun0 image s ideal (k+m)
     (fun u a c => ∃ c',P u a c' /\ c'.steps ≤ m /\ c=(ExecCost.mk k cyc 0 0).add c'):=by
 have hb:=SafeSimRun0.bind (P₂:=fun _ _ _ u a c' => P u a c') (SafeSimRun0.of_steps hs)
  (fun t' _ _ hp _ => hp.1.symm ▸ hr)
 rw [pure_bind] at hb
 exact hb.conseq le_rfl (fun u a c ⟨_,_,c₁,c₂,⟨_,hc₁⟩,_,hp₂,hst₂,hc⟩ _ =>
  ⟨c₂,hp₂,hst₂,hc₁ ▸ hc⟩)
theorem SafeSimRun0.then_steps_var {image:Image} {s:MachineState}
    {α:Type} {ideal:OracleComp HashSpec α} {m M:Nat}
    {P Q:MachineState -> α -> ExecCost -> Prop}
    (hr:SafeSimRun0 image s ideal m P)
    (hs:∀ t a c,P t a c -> c.steps ≤ m ->
     ∃ k cyc u,k ≤ M /\ SafeSteps image t k cyc u /\ Q u a (c.add ⟨k,cyc,0,0⟩)) :
    SafeSimRun0 image s ideal (m+M) Q:=by
 have hb:=SafeSimRun0.bind (P₂:=fun _ a c₁ u a' c₂ => a'=a /\ Q u a (c₁.add c₂)) hr
  (fun t a c₁ hp hst => by
   obtain ⟨k,cyc,u,hk,hsteps,hq⟩:=hs t a c₁ hp hst
   exact (SafeSimRun0.of_steps_val a hsteps).conseq hk
    (fun u' a' c₂ ⟨hu',ha',hc₂⟩ _ => ⟨ha',hu' ▸ hc₂ ▸ hq⟩))
 rw [bind_pure] at hb
 exact hb.conseq le_rfl (fun u a c ⟨_,a',c₁,c₂,_,_,⟨ha',hq⟩,_,hc⟩ _ =>
  hc ▸ ha' ▸ hq)
theorem SafeSimRun0.then_steps {image:Image} {s:MachineState}
    {α:Type} {ideal:OracleComp HashSpec α} {m k cyc:Nat}
    {P:MachineState -> α -> ExecCost -> Prop}
    {f:MachineState -> MachineState}
    (hr:SafeSimRun0 image s ideal m P)
    (hs:∀ t a c,P t a c -> c.steps ≤ m -> SafeSteps image t k cyc (f t)) :
    SafeSimRun0 image s ideal (m+k)
     (fun u a c => ∃ t c',P t a c' /\ c'.steps ≤ m /\ u=f t /\ c=c'.add ⟨k,cyc,0,0⟩) :=
 hr.then_steps_var (M:=k) (fun t a c hp hst => ⟨k,cyc,f t,le_rfl,hs t a c hp hst,⟨t,c,hp,hst,rfl,rfl⟩⟩)
theorem SafeSimRun0.map {image:Image} {s:MachineState} {α β:Type}
    {ideal:OracleComp HashSpec α} {m:Nat}
    {P:MachineState -> α -> ExecCost -> Prop}
    (hr:SafeSimRun0 image s ideal m P) (f:α -> β) :
    SafeSimRun0 image s (f <$> ideal) m (fun t b c => ∃ a,P t a c ∧ b = f a) := by
 rw [map_eq_bind_pure_comp]
 have hb:=SafeSimRun0.bind (P₂:=fun t a _ u b c₂ => u=t /\ b=f a /\ c₂=⟨0,0,0,0⟩) hr
  (fun t a _ _ _ => SafeSimRun0.of_steps_val (f a) (SafeSteps.refl t))
 exact hb.conseq (by om) (fun u b c ⟨t,a,c₁,c₂,hp,_,⟨hu,hb',hc₂⟩,_,hc⟩ _ =>
  ⟨a,hu ▸ (by simpa [ExecCost.add,hc₂] using hc) ▸ hp,hb'⟩)
def SafeSimRun (image:Image) (s:MachineState) {α:Type} (ideal:OracleComp HashSpec α) (maxSteps:Nat)
    (Post:MachineState -> α -> ExecCost -> Prop):Prop :=
 SafeSimRun0 image s ideal maxSteps (fun t a c => Post t a c /\ Out ideal a)
theorem SafeSimRun.conseq {image:Image} {s:MachineState} {α:Type}
    {ideal:OracleComp HashSpec α} {m₁ m₂:Nat}
    {P₁ P₂:MachineState -> α -> ExecCost -> Prop}
    (h:SafeSimRun image s ideal m₁ P₁) (hm:m₁ ≤ m₂)
    (himp:∀ t a c,P₁ t a c -> c.steps ≤ m₁ -> P₂ t a c) :
    SafeSimRun image s ideal m₂ P₂ :=
 SafeSimRun0.conseq h hm fun t a c ⟨hp,ho⟩ hs => ⟨himp t a c hp hs,ho⟩
theorem SafeSimRun.inv {image:Image} {s:MachineState} {α:Type} {ideal:OracleComp HashSpec α} {m:Nat}
    {P:MachineState -> α -> ExecCost -> Prop} {Q:α -> Prop}
    (h:SafeSimRun image s ideal m P) (hQ:PathInv Q ideal) :
    SafeSimRun image s ideal m (fun t a c => P t a c /\ Q a) :=
 SafeSimRun0.conseq h le_rfl fun _ _ _ hp _ => ⟨⟨hp.1,hp.2 Q hQ⟩,hp.2⟩
theorem SafeSimRun.of_steps_val {image:Image} {s t:MachineState} {k cyc:Nat} {α:Type}
    (val:α) (h:SafeSteps image s k cyc t) :
    SafeSimRun image s (pure val) k (fun t' a c => t'=t /\ a=val /\ c=⟨k,cyc,0,0⟩) :=
 (SafeSimRun0.of_steps_val val h).conseq le_rfl fun _ _ _ hp _ => ⟨hp,hp.2.1 ▸ Out.pure val⟩
theorem SafeSimRun.of_hash {image:Image} {s:MachineState} {q:Query}
    (hf:fetch image s=some (.base .ECALL)) (ht0:s.getReg .x5=0#64)
    (hv:hashArgumentsValid s=true) (hsafe:SafeHash s) (hq:hashInput s=q) (hg:HG s) :
    SafeSimRun image s (hQuery q) 1
     (fun t a c => t=writeHash s a /\ c=⟨1,ORACLE_QUERY_RISCV_CYCLES*q.blocks,q.blocks,1⟩) :=
 (SafeSimRun0.of_hash hf ht0 hv hsafe hq hg).conseq le_rfl fun _ a _ hp _ => ⟨hp,fun _ hQ => hQ a⟩
theorem SafeSimRun.steps_then {image:Image} {s t:MachineState} {k cyc:Nat}
    {α:Type} {ideal:OracleComp HashSpec α} {m:Nat}
    {P:MachineState -> α -> ExecCost -> Prop}
    (hs:SafeSteps image s k cyc t) (hr:SafeSimRun image t ideal m P) :
    SafeSimRun image s ideal (k+m)
     (fun u a c => ∃ c',P u a c' /\ c'.steps ≤ m /\ c=(ExecCost.mk k cyc 0 0).add c') :=
 (SafeSimRun0.steps_then hs hr).conseq le_rfl fun _ _ _ ⟨c',⟨hp,ho⟩,h1,h2⟩ _ => ⟨⟨c',hp,h1,h2⟩,ho⟩
theorem SafeSimRun.then_steps_var {image:Image} {s:MachineState}
    {α:Type} {ideal:OracleComp HashSpec α} {m M:Nat}
    {P Q:MachineState -> α -> ExecCost -> Prop}
    (hr:SafeSimRun image s ideal m P)
    (hs:∀ t a c,P t a c -> c.steps ≤ m ->
     ∃ k cyc u,k ≤ M /\ SafeSteps image t k cyc u /\ Q u a (c.add ⟨k,cyc,0,0⟩)) :
    SafeSimRun image s ideal (m+M) Q :=
 SafeSimRun0.then_steps_var hr fun t a c ⟨hp,ho⟩ hst =>
  let ⟨k,cyc,u,hk,hs',hq⟩:=hs t a c hp hst
  ⟨k,cyc,u,hk,hs',hq,ho⟩
theorem SafeSimRun.then_steps {image:Image} {s:MachineState}
    {α:Type} {ideal:OracleComp HashSpec α} {m k cyc:Nat}
    {P:MachineState -> α -> ExecCost -> Prop} {f:MachineState -> MachineState}
    (hr:SafeSimRun image s ideal m P)
    (hs:∀ t a c,P t a c -> c.steps ≤ m -> SafeSteps image t k cyc (f t)) :
    SafeSimRun image s ideal (m+k)
     (fun u a c => ∃ t c',P t a c' /\ c'.steps ≤ m /\ u=f t /\ c=c'.add ⟨k,cyc,0,0⟩) :=
 (SafeSimRun0.then_steps hr fun t a c hp hst => hs t a c hp.1 hst).conseq le_rfl
  fun _ _ _ ⟨t,c',⟨hp,ho⟩,h1,h2,h3⟩ _ => ⟨⟨t,c',hp,h1,h2,h3⟩,ho⟩
theorem SafeSimRun.bind {image:Image} {s:MachineState} {α β:Type}
    {ideal₁:OracleComp HashSpec α} {ideal₂:α -> OracleComp HashSpec β}
    {m₁ m₂:Nat}
    {P₁:MachineState -> α -> ExecCost -> Prop}
    {P₂:MachineState -> α -> ExecCost -> MachineState -> β -> ExecCost -> Prop}
    (h₁:SafeSimRun image s ideal₁ m₁ P₁)
    (h₂:∀ t a c₁,P₁ t a c₁ -> c₁.steps ≤ m₁ ->
     SafeSimRun image t (ideal₂ a) m₂ (P₂ t a c₁)) :
    SafeSimRun image s (ideal₁ >>= ideal₂) (m₁+m₂)
     (fun u b c => ∃ t a c₁ c₂,P₁ t a c₁ /\ c₁.steps ≤ m₁ /\
      P₂ t a c₁ u b c₂ /\ c₂.steps ≤ m₂ /\ c=c₁.add c₂) :=
 (SafeSimRun0.bind h₁ fun t a c₁ hp hst => h₂ t a c₁ hp.1 hst).conseq le_rfl
  fun _ _ _ ⟨t,a,c₁,c₂,⟨hp₁,ho₁⟩,hs₁,⟨hp₂,ho₂⟩,hs₂,hc⟩ _ =>
   ⟨⟨t,a,c₁,c₂,hp₁,hs₁,hp₂,hs₂,hc⟩,ho₁.bind ho₂⟩
theorem SafeSimRun.bind_flat {image:Image} {s:MachineState} {α β:Type}
    {ideal₁:OracleComp HashSpec α} {ideal₂:α -> OracleComp HashSpec β}
    {m₁ m₂:Nat}
    {P₁:MachineState -> α -> ExecCost -> Prop} {Q:MachineState -> β -> ExecCost -> Prop}
    (h₁:SafeSimRun image s ideal₁ m₁ P₁)
    (h₂:∀ t a c₁,P₁ t a c₁ -> c₁.steps ≤ m₁ ->
     SafeSimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SafeSimRun image s (ideal₁ >>= ideal₂) (m₁+m₂) Q :=
 (h₁.bind h₂).conseq le_rfl fun _ _ _ ⟨_,_,_,_,_,_,hq,_,hc⟩ _ => hc ▸ hq
theorem SafeSimRun.map {image:Image} {s:MachineState} {α β:Type}
    {ideal:OracleComp HashSpec α} {m:Nat}
    {P:MachineState -> α -> ExecCost -> Prop}
    (hr:SafeSimRun image s ideal m P) (f:α -> β) :
    SafeSimRun image s (f <$> ideal) m (fun t b c => ∃ a,P t a c ∧ b = f a) :=
 (SafeSimRun0.map hr f).conseq le_rfl fun _ _ _ ⟨a,⟨hp,ho⟩,hf⟩ _ =>
  ⟨⟨a,hp,hf⟩,by rw [map_eq_bind_pure_comp];exact hf ▸ Out.bind ho (Out.pure (f a))⟩
theorem SafeSimRun.steps_run {image:Image} {s t:MachineState} {k cyc m M:Nat}
    {α:Type} {ideal:OracleComp HashSpec α} {P:MachineState -> α -> ExecCost -> Prop}
    (hs:SafeSteps image s k cyc t)
    (hr:SafeSimRun image t ideal m (fun u a c => P u a ((ExecCost.mk k cyc 0 0).add c)))
    (hM:k+m ≤ M):SafeSimRun image s ideal M P :=
 (hr.steps_then hs).conseq hM fun _ _ _ ⟨_,hp,_,hc⟩ _ => hc ▸ hp
end ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
end
section
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
abbrev KG_SP69:Nat:=0xfffd30
def CODE_boot_fg:List (BitVec 32):=[
 0x4537#32,0x90050513#32,0x2a00613#32,0x700693#32,0x8f37#32,0x4800f93#32,0x900713#32,0x15283#32,
 0x210113#32,0x52023#32,0x450513#32,0x3337#32,0x5c030313#32,0x60393#32,0xe13#32,0x2de7e33#32,
 0x1e0e13#32,0xf2fe93#32,0x1de0e33#32,0xfe7e13#32,0x42d293#32,0x1cf1eb3#32,0x1d36333#32,0x3fe0eb3#32,
 0x6e8eb3#32,0x1d52023#32,0x450513#32,0xfff38393#32,0xfc0396e3#32,0xfff70713#32,0xfa0712e3#32,0x52023#32
]
def CODE_boot_ms_row:List (BitVec 32):=[
 0xd6610393#32,0x19c00293#32,0x53b023#32,0x500293#32,0x53b423#32,0x4038393#32,0x11b7#32,0x3000413#32,
 0x190fb7#32,0x5b8e37#32,0x700036b7#32,0x20068693#32,0x100000b7#32,0x10eb7#32,0x100593#32,0xa00493#32,
 0x100f13#32,0x15303#32,0x210113#32,0x63b823#32,0x2830333#32,0x63b423#32,0xb31333#32,0x406f82b3#32,
 0x53b023#32,0x6f8fb3#32,0x1015503#32,0x1f57293#32,0x328313#32,0x263b423#32,0x5f12b3#32,0x555793#32,
 0x78663#32,0x24f1293#32,0x2428293#32,0x53bc23#32,0xb30533#32,0xaf1533#32,0x40ae02b3#32,0x253b023#32,
 0x1e58663#32,0xe0293#32,0xae0e33#32,0x253bc23#32,0xae0e33#32,0xbe92b3#32,0x405682b3#32,0x253b823#32,
 0x401686b3#32,0x4038393#32,0x158593#32,0xf695ece3#32,0xd8038113#32,0x28c0006f#32,0xbe92b3#32,0x405682b3#32,
 0x253b823#32,0x401686b3#32,0x4038393#32,0x158593#32,0xf695ece3#32,0xd8038113#32,0x2680006f#32
]
def CODE_mulmod43:List (BitVec 32):=[
 0x2d502b3#32,0x2d53333#32,0x2d583b3#32,0x2d5be33#32,0x2d60f33#32,0x1ee0e33#32,0xe282b3#32,0xe2bf33#32,
 0x1e30333#32,0x730333#32,0x733f33#32,0x1ee0e33#32,0xf30333#32,0xf33f33#32,0x1ee0e33#32,0x10e0e33#32,
 0x7e1e13#32,0x3935393#32,0x7e6e33#32,0x8700f13#32,0x3ee58b3#32,0x3ee7e33#32,0x1589513#32,0x41150533#32,
 0xa28533#32,0x5532b3#32,0x407e03b3#32,0x3939393#32,0x7305b3#32,0x5585b3#32,0x55b2b3#32,0x7e5613#32,
 0x560633#32,0x2060a63#32,0x200f37#32,0xffff0f13#32,0x1e502b3#32,0x1e2b333#32,0x658333#32,0x3935313#32,
 0x700f13#32,0x1e31a63#32,0x188893#32,0x28513#32,0x593#32,0x613#32,0x8067#32
]
def CODE_mulmod129:List (BitVec 32):=[
 0xfd010113#32,0x2113423#32,0xa13023#32,0xb13423#32,0xc13823#32,0x1571293#32,0x152d293#32,0x513c23#32,
 0x2b75293#32,0x1579313#32,0x62e2b3#32,0x1529293#32,0x152d293#32,0x2513023#32,0x167d693#32,0x2a81313#32,
 0x66e6b3#32,0x713#32,0x793#32,0x813#32,0xef5ff0ef#32,0x100693#32,0x2b69693#32,0x713#32,
 0x793#32,0x813#32,0xeddff0ef#32,0x50713#32,0x58793#32,0x60813#32,0x13503#32,0x813583#32,
 0x1013603#32,0x2013683#32,0xebdff0ef#32,0x100693#32,0x2b69693#32,0x713#32,0x793#32,0x813#32,
 0xea5ff0ef#32,0x50713#32,0x58793#32,0x60813#32,0x13503#32,0x813583#32,0x1013603#32,0x1813683#32,
 0xe85ff0ef#32,0x2813083#32,0x3010113#32,0x8067#32
]
def CODE_addmod129:List (BitVec 32):=[
 0xe50533#32,0xe532b3#32,0xf585b3#32,0xf5b333#32,0x5585b3#32,0x55b2b3#32,0x530333#32,0x1060633#32,
 0x660633#32,0xffe002b7#32,0x128293#32,0x700313#32,0x3931313#32,0xfff30313#32,0x5533b3#32,0x40550e33#32,
 0x40658f33#32,0x65b733#32,0x7f37b3#32,0x407f0f33#32,0xf763b3#32,0x100713#32,0x770733#32,0xe66863#32,
 0xe0513#32,0xf0593#32,0x40e60633#32,0x8067#32
]
def CODE_submod129:List (BitVec 32):=[
 0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,
 0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,
 0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,
 0x8067#32,0x8067#32
]
def CODE_ht_tree:List (BitVec 32):=[
 0x3337#32,0x130313#32,0x1b423#32,0x1003383#32,0x71b823#32,0x1803383#32,0x71bc23#32,0x4937#32,
 0x54b7#32,0x4c048493#32,0x90613#32,0x18513#32,0x4000593#32,0x293#32,0x103b7#32,0x61b023#32,
 0x73#32,0x730333#32,0x2060613#32,0xfe9668e3#32,0x69b7#32,0x9a37#32,0x920a0a13#32,0x513#32,
 0x593#32,0x613#32,0x100693#32,0x2069693#32,0x793#32,0x813#32,0xffc48a93#32,0xae703#32,
 0xd1dff0ef#32,0x11aa023#32,0xffca8a93#32,0xff2af8e3#32,0xa9b023#32,0xb9b423#32,0xc9b823#32,0x2098993#32,
 0xfb49eee3#32,0x6937#32,0x99b7#32,0x92098993#32,0x10a37#32,0x454b7#32,0x1c048493#32,0x413#32,
 0x20000b13#32,0x100b93#32,0x8b9bb3#32,0xc13#32,0xc93#32,0x140413#32,0x98a93#32,0x513#32,
 0x593#32,0x613#32,0xb8713#32,0xc0793#32,0xc8813#32,0xd65ff0ef#32,0xfe0a8a93#32,0xab703#32,
 0x8ab783#32,0x10ab803#32,0xe21ff0ef#32,0xfd596ee3#32,0xaa3023#32,0xba3423#32,0xca3823#32,0x18a0a13#32,
 0x1e9a7463#32,0xb8513#32,0xc0593#32,0xc8613#32,0x2c013703#32,0x2c813783#32,0x813#32,0xd1dff0ef#32,
 0x50b93#32,0x58c13#32,0x60c93#32,0xfffb0b13#32,0xf80b14e3#32,0xf6dff06f#32,0xf69ff06f#32,0xf65ff06f#32,
 0xf61ff06f#32,0xf5dff06f#32,0xf59ff06f#32,0xf55ff06f#32,0xf51ff06f#32,0xf4dff06f#32,0xf49ff06f#32,0xf45ff06f#32,
 0xf41ff06f#32,0xf3dff06f#32,0xf39ff06f#32,0xf35ff06f#32,0xf31ff06f#32,0xf2dff06f#32,0xf29ff06f#32,0xf25ff06f#32,
 0xf21ff06f#32,0xf1dff06f#32,0xf19ff06f#32,0xf15ff06f#32,0xf11ff06f#32,0xf0dff06f#32,0xf09ff06f#32,0xf05ff06f#32,
 0xf01ff06f#32,0xefdff06f#32,0xef9ff06f#32,0xef5ff06f#32,0xef1ff06f#32,0xeedff06f#32,0xee9ff06f#32,0xee5ff06f#32,
 0xee1ff06f#32,0xeddff06f#32,0xed9ff06f#32,0xed5ff06f#32,0xed1ff06f#32,0xecdff06f#32,0xec9ff06f#32,0xec5ff06f#32,
 0xec1ff06f#32,0xebdff06f#32,0xeb9ff06f#32,0xeb5ff06f#32,0xeb1ff06f#32,0xeadff06f#32,0xea9ff06f#32,0xea5ff06f#32,
 0xea1ff06f#32,0xe9dff06f#32,0xe99ff06f#32,0xe95ff06f#32,0xe91ff06f#32,0xe8dff06f#32,0xe89ff06f#32,0xe85ff06f#32,
 0xe81ff06f#32,0xe7dff06f#32,0xe79ff06f#32,0xe75ff06f#32,0xe71ff06f#32,0xe6dff06f#32,0xe69ff06f#32,0xe65ff06f#32,
 0xe61ff06f#32,0xe5dff06f#32,0xe59ff06f#32,0xe55ff06f#32,0xe51ff06f#32,0xe4dff06f#32,0xe49ff06f#32,0xe45ff06f#32,
 0xe41ff06f#32,0xe3dff06f#32,0xe39ff06f#32,0xe35ff06f#32,0xe31ff06f#32,0xe2dff06f#32,0xe29ff06f#32,0xe25ff06f#32,
 0xe21ff06f#32,0xe1dff06f#32,0xe19ff06f#32,0xe15ff06f#32,0xe11ff06f#32,0xe0dff06f#32,0xe09ff06f#32,0xe05ff06f#32,
 0xe01ff06f#32,0xdfdff06f#32,0xdf9ff06f#32,0xdf5ff06f#32,0xdf1ff06f#32,0xdedff06f#32,0xde9ff06f#32,0xde5ff06f#32,
 0xde1ff06f#32,0xdddff06f#32,0xdd9ff06f#32,0xdd5ff06f#32,0xdd1ff06f#32,0xdcdff06f#32,0xdc9ff06f#32,0xdc5ff06f#32,
 0xdc1ff06f#32,0xdbdff06f#32,0xb93#32,0x10cb7#32,0xc13#32,0x6e01b023#32,0x6e01b423#32,0xd93#32,
 0x3ab7#32,0x10b9293#32,0x5aeab3#32,0xcb503#32,0x8cb583#32,0x10cb603#32,0x18c8c93#32,0x1cd9693#32,
 0x156e6b3#32,0x74000ef#32,0x4d9293#32,0x518333#32,0x60a33823#32,0x60b33c23#32,0x1b612b3#32,0x5c6c33#32,
 0x1d8d93#32,0x1600293#32,0xfc5de2e3#32,0x13c5c13#32,0x73018513#32,0x100a8313#32,0x28c1393#32,0x736333#32,
 0x7b9593#32,0x70637#32,0xc585b3#32,0x465b023#32,0x3058613#32,0x1053283#32,0x55b823#32,0x850513#32,
 0x858593#32,0xfec5e8e3#32,0x1b8b93#32,0x19c00293#32,0xf65be0e3#32,0x15c0006f#32
]
def CODE_run_fold_chain:List (BitVec 32):=[
 0x1c6d293#32,0xd00393#32,0xa72ec63#32,0x729e63#32,0x18e13#32,0x33b7#32,0x60038393#32,0xc0f13#32,
 0x700e93#32,0x400006f#32,0x1100393#32,0x729e63#32,0xd018e13#32,0x33b7#32,0x7f838393#32,0xdc5f13#32,
 0x200e93#32,0x200006f#32,0x1300393#32,0x4729c63#32,0x11018e13#32,0x43b7#32,0x88838393#32,0x11c5f13#32,
 0x100e93#32,0x3f7f93#32,0x29f9f93#32,0x1f3b023#32,0x610e3f83#32,0x3f3b423#32,0x618e3f83#32,0x3f3b823#32,
 0x620e3f83#32,0x3f3bc23#32,0x628e3f83#32,0x5f3b023#32,0x2f5f13#32,0x20e0e13#32,0x4838393#32,0xfffe8e93#32,
 0xfc0e92e3#32,0xff328293#32,0xac00393#32,0x27282b3#32,0x48b7#32,0x9a888893#32,0x5888b3#32,0x80006f#32,
 0x893#32,0x50e13#32,0x58e93#32,0x60f13#32,0x2a00813#32,0x293#32,0x4000593#32,0x4018613#32,
 0x8700713#32,0x1b59393#32,0x18513#32,0x88663#32,0x8d503#32,0xffc88893#32,0xff853303#32,0x28f1f93#32,
 0x1f36333#32,0xd36333#32,0x653023#32,0x1c53823#32,0x1d53c23#32,0x73#32,0x63e03#32,0x863e83#32,
 0x1063f03#32,0x2ef7f33#32,0x7e9e93#32,0x7ede93#32,0x39f1313#32,0x6eeeb3#32,0x7f5f13#32,0x7686b3#32,
 0xfff80813#32,0xfa0812e3#32,0xe0513#32,0xe8593#32,0xf0613#32,0x8067#32
]
def CODE_ms_search:List (BitVec 32):=[
 0x10493#32,0xf7010113#32,0x1800913#32,0x509b7#32,0x4ba03#32,0x84ba83#32,0x1a5b93#32,0x110b37#32,
 0x100413#32,0x20b0c13#32,0x1c0006f#32,0x541293#32,0x5b0c33#32,0xc3c83#32,0x5447063#32,0x55c000ef#32,
 0xe5cfe63#32,0x18c3383#32,0x39e63#32,0x8c3283#32,0x12f293#32,0x141413#32,0x540433#32,0x4048493#32,
 0xfcdff06f#32,0xb1000ef#32,0x100313#32,0x2640263#32,0xcd000ef#32,0xc0006f#32,0xd5cf263#32,0x5e4000ef#32,
 0x674000ef#32,0xfffc8513#32,0xf5000ef#32,0xfb9ff06f#32,0x4a9bc23#32,0x6b9bc23#32,0x200413#32,0x200d93#32,
 0x1b41663#32,0x1d9d93#32,0x4048493#32,0x541293#32,0x5b02b3#32,0x2bc83#32,0x724000ef#32,0x8089063#32,
 0x140413#32,0x1a1293#32,0xfc546ce3#32,0x9010493#32,0x200413#32,0x200d93#32,0x1b41663#32,0x1d9d93#32,
 0x4048493#32,0x510000ef#32,0x541293#32,0x598fb3#32,0x18fb383#32,0x3238e33#32,0x1c68e33#32,0xe3703#32,
 0x8e3783#32,0xefb023#32,0xffb423#32,0xfb823#32,0x1447e63#32,0x641293#32,0x5982b3#32,0x10e5303#32,
 0x62bc23#32,0x12e5303#32,0x262bc23#32,0x140413#32,0x1a1293#32,0xfa5462e3#32,0x3240006f#32,0x9010493#32,
 0x100413#32,0x1447863#32,0x141413#32,0x4048493#32,0xff5ff06f#32,0x541293#32,0x5b0c33#32,0xc3c83#32,
 0x15cf863#32,0x4fc000ef#32,0x58c000ef#32,0xff5ff06f#32,0x19c3423#32,0x1302b7#32,0xd13#32,0x1a2b023#32,
 0x828293#32,0x1d0d13#32,0xff9d6ae3#32,0x1d80006f#32,0x541293#32,0x5b0c33#32,0xc3c83#32,0x3fc000ef#32,
 0x65cf663#32,0x18c3383#32,0x4039a63#32,0x8c3283#32,0x641313#32,0x6b0333#32,0x833383#32,0x2833e03#32,
 0x1c38eb3#32,0x5d2f463#32,0x12d513#32,0x12f313#32,0x30463#32,0xe0393#32,0x756863#32,0x128293#32,
 0x5c3423#32,0xfadff06f#32,0x141413#32,0x640433#32,0x4048493#32,0x788000ef#32,0xf99ff06f#32,0x718000ef#32,
 0x73c000ef#32,0x4f0000ef#32,0xf89ff06f#32,0x19c3423#32,0x641293#32,0x5b02b3#32,0x2b283#32,0x118337#32,
 0x329293#32,0x5302b3#32,0x33023#32,0x830313#32,0xfe536ce3#32,0x3c0000ef#32,0xc8293#32,0x32c8333#32,
 0x668333#32,0x118fb7#32,0x172f37#32,0x3c9393#32,0x7f0f33#32,0x2028663#32,0xfe830313#32,0xff8f0f13#32,
 0x1035e03#32,0x3e1e13#32,0x1cf8e33#32,0xe3e83#32,0x1df3023#32,0x5e3023#32,0xfff28293#32,0xfd9ff06f#32,
 0xd13#32,0x141e13#32,0x358000ef#32,0x2ed83#32,0xc0d8a63#32,0x100713#32,0x4e4000ef#32,0xfffd8513#32,
 0x368000ef#32,0xf93#32,0x141293#32,0x172f463#32,0x584bf83#32,0x50293#32,0x2f0003ef#32,0x141e13#32,
 0x1e0e13#32,0x31c000ef#32,0x1e282b3#32,0x2e283#32,0x6513823#32,0x7013383#32,0x6038663#32,0x2bc000ef#32,
 0x65d0263#32,0xfffd8513#32,0xfff38593#32,0x1059313#32,0x656333#32,0x8613023#32,0x359293#32,0x124337#32,
 0x5302b3#32,0x2b283#32,0x300000ef#32,0x165d303#32,0x6613823#32,0xfff28313#32,0x29a63#32,0x318000ef#32,
 0x8013603#32,0x3d0000ef#32,0xfffc8313#32,0x1302b7#32,0x3d1393#32,0x7282b3#32,0x62b023#32,0x1d0d13#32,
 0xf95ff06f#32,0x713#32,0x434000ef#32,0x24c000ef#32,0x5d0a63#32,0xfffd8513#32,0x2b0000ef#32,0x1655d83#32,
 0xf31ff06f#32,0x478000ef#32,0x28c000ef#32,0xf93#32,0x393#32,0x147e13#32,0xe0a63#32,0x1747863#32,
 0x184bf83#32,0x184e383#32,0xfff38393#32,0x284b303#32,0x6412b3#32,0x384b783#32,0xf282b3#32,0x339313#32,
 0x628333#32,0x2b023#32,0x828293#32,0xfe537ce3#32,0x3000713#32,0x1305b7#32,0x3d1613#32,0xc58633#32,
 0x2c5f263#32,0x5b503#32,0x858593#32,0x32502b3#32,0x5682b3#32,0x162d283#32,0xfe0294e3#32,0x348000ef#32,
 0xfe1ff06f#32,0x147293#32,0x140413#32,0xd4028ce3#32,0xfff40413#32,0x145413#32,0xfc048493#32,0x100293#32,
 0xd85418e3#32,0x200e13#32,0x1d8000ef#32,0x2ed83#32,0x40d8663#32,0xfffd8513#32,0x1f0000ef#32,0x53f03#32,
 0x584bf83#32,0xffff8f93#32,0x1ff7f33#32,0x3f1f13#32,0x300e13#32,0x1ac000ef#32,0x1e282b3#32,0x2e283#32,
 0xfff28593#32,0x6b9bc23#32,0xfffd8313#32,0x469bc23#32,0x1655d83#32,0xfa028ee3#32,0xc75ff06f#32
]
def CODE_kg_finish:List (BitVec 32):=[
 0x409b603#32,0x489b683#32,0x609b783#32,0x689b803#32,0x40002537#32,0x90050513#32,0x151513#32,0x250000ef#32,
 0x1053703#32,0x1375713#32,0x137d793#32,0x356f6b3#32,0x3587833#32,0xf70733#32,0x10686b3#32,0x169693#32,
 0xd70733#32,0x3577a33#32,0x53303#32,0x11d393#32,0x730333#32,0x653023#32,0x63383#32,0x753823#32,
 0x863383#32,0x753c23#32,0x1063383#32,0x2753023#32,0x1863383#32,0x2753423#32,0x73#32,0x1b59393#32,
 0x730333#32,0x653023#32,0x63383#32,0x753823#32,0x863383#32,0x753c23#32,0x1063383#32,0x2753023#32,
 0x1863383#32,0x2753423#32,0x73#32,0x63683#32,0x863703#32,0x1063803#32,0x1863883#32,0x10686b3#32,
 0x106b333#32,0x1170733#32,0x11737b3#32,0x670733#32,0x673333#32,0x6787b3#32,0x35787b3#32,0x356b333#32,
 0x35686b3#32,0x35733b3#32,0x3570733#32,0x7787b3#32,0x670733#32,0x673333#32,0x6787b3#32,0x14787b3#32,
 0xf686b3#32,0xf6b333#32,0x670733#32,0x673333#32,0x6686b3#32,0xe6f333#32,0x130313#32,0x31663#32,
 0x693#32,0x713#32,0x2d03023#32,0x2e03423#32,0x100293#32,0x513#32,0x73#32
]
def CODE_ms_fix_cap:List (BitVec 32):=[
 0xd00293#32,0x1747463#32,0x104b283#32,0x8067#32
]
def CODE_ms_res:List (BitVec 32):=[
 0xf13#32,0x20f8863#32,0x20f9e93#32,0x20ede93#32,0x20fde13#32,0x2bf03#32,0x82b303#32,0x3d37333#32,
 0x3c30333#32,0x3df7f33#32,0x6f0f33#32,0x3df7f33#32,0x3f1f13#32,0x38067#32
]
def CODE_ms_ub_head:List (BitVec 32):=[
 0x684b303#32,0x784b383#32,0x6e12b3#32,0x7282b3#32,0x8067#32
]
def CODE_ms_base:List (BitVec 32):=[
 0x84b283#32,0x28282b3#32,0x4b303#32,0x6286b3#32,0x8067#32
]
def CODE_ms_kids:List (BitVec 32):=[
 0x484be03#32,0x141e93#32,0x3ce8eb3#32,0x404b303#32,0x6e8eb3#32,0x3250533#32,0xae8533#32,0x32585b3#32,
 0xbe85b3#32,0x1c585b3#32,0x8067#32
]
def CODE_ms_hjoin:List (BitVec 32):=[
 0x6113c23#32,0x53603#32,0x853683#32,0x5b783#32,0x85b803#32,0x1041513#32,0x304b283#32,0x550533#32,
 0x74000ef#32,0x7813083#32,0x400006f#32
]
def CODE_ms_htip:List (BitVec 32):=[
 0xe0040513#32,0x20000593#32,0xb47463#32,0xf9c40513#32,0x751513#32,0x705b7#32,0xb50533#32,0x4053303#32,
 0x21c9593#32,0xb36333#32,0x653023#32,0x293#32,0x4000593#32,0x4018613#32,0x73#32
]
def CODE_hout_nodem:List (BitVec 32):=[
 0x8700393#32,0x63503#32,0x863583#32,0x1063303#32,0x2737333#32,0x859593#32,0x85d593#32,0x3831313#32,
 0x65e5b3#32,0x613#32,0x8067#32
]
def CODE_hash_merge_m:List (BitVec 32):=[
 0xa1b023#32,0xc1b823#32,0xd1bc23#32,0x2f1b023#32,0x301b423#32,0x293#32,0x18513#32,0x4000593#32,
 0x4018613#32,0x73#32,0x8067#32
]
def CODE_ms_append:List (BitVec 32):=[
 0x84b283#32,0x28282b3#32,0x4b303#32,0x6286b3#32,0x32c82b3#32,0x5682b3#32,0xa2b023#32,0xb2b423#32,
 0xc2b823#32,0x1c8c93#32,0x19c3023#32,0x8067#32
]
def CODE_ms_link:List (BitVec 32):=[
 0x32502b3#32,0x5682b3#32,0xe7dff3ef#32,0x284b303#32,0x641333#32,0xf30333#32,0x1e30333#32,0x150513#32,
 0x430293#32,0x2ee03#32,0xa2a023#32,0xe1663#32,0xa32023#32,0x8067#32,0xfffe0e13#32,0x32e02b3#32,
 0x5682b3#32,0xe51533#32,0x102be03#32,0xae6e33#32,0x1c2b823#32,0x8067#32
]
def CODE_ms_mark:List (BitVec 32):=[
 0x6113c23#32,0xe75ff0ef#32,0x7813083#32,0x1182b7#32,0x3d9313#32,0x6282b3#32,0xff82b283#32,0x124fb7#32,
 0x40e00733#32,0x2028c63#32,0xfff28313#32,0x32303b3#32,0x7683b3#32,0x123de03#32,0x3e1e13#32,0x1cf8e33#32,
 0xe2feb3#32,0x1de3023#32,0x1722b7#32,0x331313#32,0x6282b3#32,0x2b283#32,0xfcdff06f#32,0x8067#32
]
def CODE_ms_twins:List (BitVec 32):=[
 0x6113c23#32,0xe15ff0ef#32,0x7813083#32,0x893#32,0x146537#32,0x58c5b7#32,0x3c9613#32,0x10060c63#32,
 0x50293#32,0xc50333#32,0xd2b023#32,0x1868693#32,0x828293#32,0xfe62eae3#32,0x800713#32,0x8c77e63#32,
 0x293#32,0xe287b3#32,0xc7e463#32,0x60793#32,0xe78833#32,0xc86463#32,0x60813#32,0x550333#32,
 0x558e33#32,0x80293#32,0x10586b3#32,0xf503b3#32,0x38793#32,0x1050833#32,0x33e83#32,0x3bf03#32,
 0x2f37863#32,0x303f063#32,0xeb883#32,0xf3f83#32,0x1f8ea63#32,0x1f89e63#32,0x8eb883#32,0x8f3f83#32,
 0x11fe863#32,0x1de3023#32,0x830313#32,0xc0006f#32,0x1ee3023#32,0x838393#32,0x8e0e13#32,0xfade6ee3#32,
 0xf8c2e2e3#32,0x50293#32,0x58513#32,0x28593#32,0x171713#32,0xf69ff06f#32,0x893#32,0xc50633#32,
 0xff860613#32,0x100f93#32,0x30f9f93#32,0x4c57463#32,0x53e83#32,0x853f03#32,0x850513#32,0xeb283#32,
 0xf3303#32,0xfe6294e3#32,0x8eb283#32,0x8f3303#32,0xfc629ee3#32,0x100893#32,0x10eb283#32,0x1f2e2b3#32,
 0x5eb823#32,0x10f3283#32,0x1f2e2b3#32,0x5f3823#32,0xfbdff06f#32,0x8067#32
]
def CODE_ms_pair:List (BitVec 32):=[
 0x10c3503#32,0x18c3583#32,0xfff58593#32,0x8c3283#32,0x12f293#32,0x29863#32,0x50313#32,0x58513#32,
 0x30593#32,0x8067#32
]
def CODE_ms_next_pair:List (BitVec 32):=[
 0x8113423#32,0x1059313#32,0x656333#32,0x8613023#32,0xcbdff0ef#32,0x8c3283#32,0x12f293#32,0x58313#32,
 0x29463#32,0x50313#32,0x1435303#32,0x6c3c23#32,0xcc9ff0ef#32,0x8013603#32,0x8813083#32,0x8067#32
]
def CODE_ms_read:List (BitVec 32):=[
 0x8113423#32,0x6a13823#32,0xc71ff0ef#32,0xf93#32,0x1747463#32,0x184bf83#32,0x2000713#32,0x204b783#32,
 0xd89ff0ef#32,0x147313#32,0x140293#32,0x30463#32,0xfff40293#32,0x284b303#32,0x6292b3#32,0xf282b3#32,
 0x1e282b3#32,0x2e283#32,0x7013383#32,0x145413#32,0xfc048493#32,0x541313#32,0x6b0c33#32,0x8c3303#32,
 0x130313#32,0x6c3423#32,0x7c3823#32,0x5c3c23#32,0xc3c83#32,0x8813083#32,0x8067#32
]
def s54KgCode:List (BitVec 32) :=
 CODE_boot_fg ++ CODE_boot_ms_row ++ CODE_mulmod43 ++ CODE_mulmod129 ++ CODE_addmod129 ++ CODE_submod129 ++ CODE_ht_tree ++ CODE_run_fold_chain ++ CODE_ms_search ++ CODE_kg_finish ++ CODE_ms_fix_cap ++ CODE_ms_res ++ CODE_ms_ub_head ++ CODE_ms_base ++ CODE_ms_kids ++ CODE_ms_hjoin ++ CODE_ms_htip ++ CODE_hout_nodem ++ CODE_hash_merge_m ++ CODE_ms_append ++ CODE_ms_link ++ CODE_ms_mark ++ CODE_ms_twins ++ CODE_ms_pair ++ CODE_ms_next_pair ++ CODE_ms_read
def s54KgData:List Byte:=[
 0#8,0#8,2#8,0#8,4#8,0#8,5#8,0#8,119#8,15#8,88#8,2#8,73#8,231#8,89#8,37#8,
 73#8,71#8,92#8,28#8,221#8,5#8,34#8,2#8,218#8,0#8,160#8,0#8,121#8,0#8,140#8,0#8,
 13#8,0#8,5#8,0#8,19#8,0#8,8#8,0#8,7#8,0#8,38#8,0#8,5#8,0#8,4#8,0#8,
 5#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,170#8,104#8,166#8,223#8,241#8,129#8,245#8,210#8,
 96#8,123#8,148#8,161#8,202#8,68#8,202#8,57#8
]
def s54KgImage:Image:=⟨s54KgCode,s54KgData⟩
theorem s54Kg_codeLen:s54KgCode.length=1210:=by decide +kernel
theorem s54Kg_dataLen:s54KgData.length=72:=by decide +kernel
def natKgInit (sk:SecretKey):MachineState :=
 ((initialMachine.writeBytesAsWords 0xffffb8#64 s54KgImage.data).writeBytesAsWords
  (W64 0) (bytes sk)).setReg .x2 0xffffb8#64
abbrev S54_PC_boot_fg:BitVec 64:=0x1000#64
theorem codeAt_boot_fg:CodeAt s54KgImage S54_PC_boot_fg CODE_boot_fg:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 0).take 32=CODE_boot_fg:=by decide +kernel
 exact h ▸ List.take_prefix 32 (s54KgImage.code.drop 0)
abbrev S54_PC_boot_ms_row:BitVec 64:=0x1080#64
theorem codeAt_boot_ms_row:CodeAt s54KgImage S54_PC_boot_ms_row CODE_boot_ms_row:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 32).take 63=CODE_boot_ms_row:=by decide +kernel
 exact h ▸ List.take_prefix 63 (s54KgImage.code.drop 32)
abbrev S54_PC_mulmod43:BitVec 64:=0x117c#64
theorem codeAt_mulmod43:CodeAt s54KgImage S54_PC_mulmod43 CODE_mulmod43:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 95).take 47=CODE_mulmod43:=by decide +kernel
 exact h ▸ List.take_prefix 47 (s54KgImage.code.drop 95)
abbrev S54_PC_mulmod129:BitVec 64:=0x1238#64
theorem codeAt_mulmod129:CodeAt s54KgImage S54_PC_mulmod129 CODE_mulmod129:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 142).take 52=CODE_mulmod129:=by decide +kernel
 exact h ▸ List.take_prefix 52 (s54KgImage.code.drop 142)
abbrev S54_PC_addmod129:BitVec 64:=0x1308#64
theorem codeAt_addmod129:CodeAt s54KgImage S54_PC_addmod129 CODE_addmod129:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 194).take 28=CODE_addmod129:=by decide +kernel
 exact h ▸ List.take_prefix 28 (s54KgImage.code.drop 194)
abbrev S54_PC_submod129:BitVec 64:=0x1378#64
theorem codeAt_submod129:CodeAt s54KgImage S54_PC_submod129 CODE_submod129:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 222).take 26=CODE_submod129:=by decide +kernel
 exact h ▸ List.take_prefix 26 (s54KgImage.code.drop 222)
abbrev S54_PC_ht_tree:BitVec 64:=0x13e0#64
theorem codeAt_ht_tree:CodeAt s54KgImage S54_PC_ht_tree CODE_ht_tree:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 248).take 238=CODE_ht_tree:=by decide +kernel
 exact h ▸ List.take_prefix 238 (s54KgImage.code.drop 248)
abbrev S54_PC_run_fold_chain:BitVec 64:=0x1798#64
theorem codeAt_run_fold_chain:CodeAt s54KgImage S54_PC_run_fold_chain CODE_run_fold_chain:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 486).take 86=CODE_run_fold_chain:=by decide +kernel
 exact h ▸ List.take_prefix 86 (s54KgImage.code.drop 486)
abbrev S54_PC_ms_search:BitVec 64:=0x18f0#64
theorem codeAt_ms_search:CodeAt s54KgImage S54_PC_ms_search CODE_ms_search:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 572).take 279=CODE_ms_search:=by decide +kernel
 exact h ▸ List.take_prefix 279 (s54KgImage.code.drop 572)
abbrev S54_PC_kg_finish:BitVec 64:=0x1d4c#64
theorem codeAt_kg_finish:CodeAt s54KgImage S54_PC_kg_finish CODE_kg_finish:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 851).take 79=CODE_kg_finish:=by decide +kernel
 exact h ▸ List.take_prefix 79 (s54KgImage.code.drop 851)
abbrev S54_PC_ms_fix_cap:BitVec 64:=0x1e88#64
theorem codeAt_ms_fix_cap:CodeAt s54KgImage S54_PC_ms_fix_cap CODE_ms_fix_cap:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 930).take 4=CODE_ms_fix_cap:=by decide +kernel
 exact h ▸ List.take_prefix 4 (s54KgImage.code.drop 930)
abbrev S54_PC_ms_res:BitVec 64:=0x1e98#64
theorem codeAt_ms_res:CodeAt s54KgImage S54_PC_ms_res CODE_ms_res:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 934).take 14=CODE_ms_res:=by decide +kernel
 exact h ▸ List.take_prefix 14 (s54KgImage.code.drop 934)
abbrev S54_PC_ms_ub_head:BitVec 64:=0x1ed0#64
theorem codeAt_ms_ub_head:CodeAt s54KgImage S54_PC_ms_ub_head CODE_ms_ub_head:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 948).take 5=CODE_ms_ub_head:=by decide +kernel
 exact h ▸ List.take_prefix 5 (s54KgImage.code.drop 948)
abbrev S54_PC_ms_base:BitVec 64:=0x1ee4#64
theorem codeAt_ms_base:CodeAt s54KgImage S54_PC_ms_base CODE_ms_base:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 953).take 5=CODE_ms_base:=by decide +kernel
 exact h ▸ List.take_prefix 5 (s54KgImage.code.drop 953)
abbrev S54_PC_ms_kids:BitVec 64:=0x1ef8#64
theorem codeAt_ms_kids:CodeAt s54KgImage S54_PC_ms_kids CODE_ms_kids:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 958).take 11=CODE_ms_kids:=by decide +kernel
 exact h ▸ List.take_prefix 11 (s54KgImage.code.drop 958)
abbrev S54_PC_ms_hjoin:BitVec 64:=0x1f24#64
theorem codeAt_ms_hjoin:CodeAt s54KgImage S54_PC_ms_hjoin CODE_ms_hjoin:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 969).take 11=CODE_ms_hjoin:=by decide +kernel
 exact h ▸ List.take_prefix 11 (s54KgImage.code.drop 969)
abbrev S54_PC_ms_htip:BitVec 64:=0x1f50#64
theorem codeAt_ms_htip:CodeAt s54KgImage S54_PC_ms_htip CODE_ms_htip:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 980).take 15=CODE_ms_htip:=by decide +kernel
 exact h ▸ List.take_prefix 15 (s54KgImage.code.drop 980)
abbrev S54_PC_hout_nodem:BitVec 64:=0x1f8c#64
theorem codeAt_hout_nodem:CodeAt s54KgImage S54_PC_hout_nodem CODE_hout_nodem:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 995).take 11=CODE_hout_nodem:=by decide +kernel
 exact h ▸ List.take_prefix 11 (s54KgImage.code.drop 995)
abbrev S54_PC_hash_merge_m:BitVec 64:=0x1fb8#64
theorem codeAt_hash_merge_m:CodeAt s54KgImage S54_PC_hash_merge_m CODE_hash_merge_m:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 1006).take 11=CODE_hash_merge_m:=by decide +kernel
 exact h ▸ List.take_prefix 11 (s54KgImage.code.drop 1006)
abbrev S54_PC_ms_append:BitVec 64:=0x1fe4#64
theorem codeAt_ms_append:CodeAt s54KgImage S54_PC_ms_append CODE_ms_append:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 1017).take 12=CODE_ms_append:=by decide +kernel
 exact h ▸ List.take_prefix 12 (s54KgImage.code.drop 1017)
abbrev S54_PC_ms_link:BitVec 64:=0x2014#64
theorem codeAt_ms_link:CodeAt s54KgImage S54_PC_ms_link CODE_ms_link:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 1029).take 22=CODE_ms_link:=by decide +kernel
 exact h ▸ List.take_prefix 22 (s54KgImage.code.drop 1029)
abbrev S54_PC_ms_mark:BitVec 64:=0x206c#64
theorem codeAt_ms_mark:CodeAt s54KgImage S54_PC_ms_mark CODE_ms_mark:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 1051).take 24=CODE_ms_mark:=by decide +kernel
 exact h ▸ List.take_prefix 24 (s54KgImage.code.drop 1051)
abbrev S54_PC_ms_twins:BitVec 64:=0x20cc#64
theorem codeAt_ms_twins:CodeAt s54KgImage S54_PC_ms_twins CODE_ms_twins:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 1075).take 78=CODE_ms_twins:=by decide +kernel
 exact h ▸ List.take_prefix 78 (s54KgImage.code.drop 1075)
abbrev S54_PC_ms_pair:BitVec 64:=0x2204#64
theorem codeAt_ms_pair:CodeAt s54KgImage S54_PC_ms_pair CODE_ms_pair:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 1153).take 10=CODE_ms_pair:=by decide +kernel
 exact h ▸ List.take_prefix 10 (s54KgImage.code.drop 1153)
abbrev S54_PC_ms_next_pair:BitVec 64:=0x222c#64
theorem codeAt_ms_next_pair:CodeAt s54KgImage S54_PC_ms_next_pair CODE_ms_next_pair:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 1163).take 16=CODE_ms_next_pair:=by decide +kernel
 exact h ▸ List.take_prefix 16 (s54KgImage.code.drop 1163)
abbrev S54_PC_ms_read:BitVec 64:=0x226c#64
theorem codeAt_ms_read:CodeAt s54KgImage S54_PC_ms_read CODE_ms_read:=by
 refine ⟨by dc,by dc,by decide +kernel,?_⟩
 have h:(s54KgImage.code.drop 1179).take 31=CODE_ms_read:=by decide +kernel
 exact h ▸ List.take_prefix 31 (s54KgImage.code.drop 1179)
end ShrincsGolfCandidate.S2769.Machine.S54Kg
end
section
set_option compiler.extract_closed false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
section
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
-- Rebase the Huffman cursor by -175 so the 16-byte data shift leaves
-- ordinal register slots, copy masks and biases unchanged.
def vmKgCode:List (BitVec 32):=[
 0xf80437#32,0xa816483#32,0xac10913#32,0x12947e63#32,0x10513#32,0x104000ef#32,0x11868c03#32,0x40c5463#32,
 0xfc7513#32,0xdc000ef#32,0x359593#32,0x30c7393#32,0x1f39393#32,0x40c7313#32,0x1931333#32,0x63e3b3#32,
 0xdcfcb3#32,0x40b402b3#32,0xff82b303#32,0x730333#32,0x643023#32,0x840413#32,0xfffc8c93#32,0xfe0c94e3#32,
 0x740006f#32,0x1940023#32,0x20c7293#32,0x28663#32,0xa4000ef#32,0xe400a3#32,0x3ec1293#32,0x2c663#32,
 0x28663#32,0x90000ef#32,0xe40123#32,0x40c7293#32,0x28663#32,0x80000ef#32,0xe401a3#32,0x1cc7c13#32,
 0x20c0863#32,0x4f10513#32,0x70000ef#32,0xcda63#32,0x41900533#32,0x4c000ef#32,0x1959533#32,0x41955cb3#32,
 0x2030c337#32,0x18352b3#32,0x5c9533#32,0xa42223#32,0x840413#32,0xf39ffaef#32,0xa1863#32,0x94983#32,
 0x190913#32,0x800a13#32,0x19f293#32,0x19d993#32,0xfffa0a13#32,0x159593#32,0x55e5b3#32,0xe0067#32,
 0x593#32,0xfd5ffe6f#32,0xfff50513#32,0xfe051ce3#32,0x8067#32,0x4710513#32,0x593#32,0xf5150693#32,
 0xfb9ffe6f#32,0x54303#32,0x6686b3#32,0x406585b3#32,0x150513#32,0xfed5e6e3#32,0xb686b3#32,0xb768c83#32,
 0x369713#32,0x8067#32,0xf7e437#32,0x924bc23#32,0x13023#32,0x810113#32,0xff216ce3#32,0x1937#32,
 0x191293#32,0x5402b3#32,0x2c303#32,0x12ce03#32,0x22ce83#32,0x32cf03#32,0x42af83#32,0x1d48eb3#32,
 0xeb503#32,0x137293#32,0xf8593#32,0x29663#32,0x1e48f33#32,0xf3583#32,0x490913#32,0x1f503b3#32,
 0x6a82b3#32,0xd028067#32,0x90513#32,0x2937#32,0x1f90933#32,0xfa0e06e3#32,0x1c48e33#32,0xae3023#32,
 0xfa1ff06f#32,0xb50533#32,0xfedff06f#32,0xfeb512e3#32,0xfeb560e3#32,0x40b50533#32,0xfddff06f#32,0x3b503#32,
 0xb51533#32,0xfd1ff06f#32,0x3e503#32,0xb55533#32,0xfc5ff06f#32,0x3d503#32,0xb56533#32,0xfb9ff06f#32,
 0xfab578e3#32,0xfab506e3#32,0xb57533#32,0xfa9ff06f#32,0xc04b283#32,0xe84b603#32,0x73#32,0x2b53533#32,
 0xf95ff06f#32,0x2b55533#32,0xf8dff06f#32,0x2b57533#32,0xf85ff06f#32,0xb3b023#32,0xb3a023#32,0xb53533#32,
 0xf75ff06f#32,0xffe3f913#32,0x2b50533#32,0xf69ff06f#32
]
def vmKgData:List Byte:=[
 0#8,0#8,1#8,1#8,12#8,17#8,12#8,20#8,1#8,28#8,1#8,29#8,29#8,52#8,57#8,8#8,
 29#8,52#8,29#8,29#8,29#8,140#8,2#8,57#8,21#8,2#8,5#8,40#8,69#8,148#8,140#8,28#8,
 88#8,29#8,36#8,29#8,0#8,92#8,80#8,69#8,13#8,76#8,3#8,160#8,1#8,160#8,3#8,36#8,
 44#8,56#8,132#8,97#8,5#8,26#8,11#8,156#8,5#8,2#8,1#8,116#8,132#8,6#8,44#8,96#8,
 92#8,144#8,104#8,108#8,64#8,80#8,124#8,0#8,1#8,1#8,3#8,10#8,2#8,12#8,0#8,0#8,
 1#8,2#8,4#8,6#8,3#8,2#8,0#8,249#8,1#8,246#8,2#8,3#8,4#8,255#8,5#8,6#8,
 7#8,8#8,16#8,15#8,9#8,245#8,64#8,242#8,236#8,135#8,98#8,137#8,36#8,33#8,33#8,37#8,
 28#8,32#8,53#8,44#8,54#8,38#8,85#8,137#8,38#8,209#8,134#8,209#8,93#8,38#8,97#8,65#8,
 97#8,93#8,37#8,29#8,53#8,60#8,29#8,98#8,37#8,197#8,37#8,137#8,97#8,167#8,98#8,133#8,
 93#8,97#8,97#8,98#8,37#8,134#8,129#8,132#8,1#8,225#8,146#8,147#8,97#8,97#8,145#8,98#8,
 97#8,85#8,65#8,65#8,129#8,53#8,97#8,97#8,208#8,37#8,248#8,0#8,206#8,203#8,187#8,39#8,
 224#8,5#8,21#8,95#8,203#8,245#8,61#8,230#8,250#8,240#8,241#8,108#8,244#8,107#8,225#8,23#8,
 95#8,94#8,131#8,151#8,179#8,244#8,102#8,58#8,68#8,43#8,38#8,174#8,177#8,66#8,232#8,6#8,
 93#8,34#8,110#8,130#8,91#8,169#8,46#8,244#8,88#8,140#8,29#8,57#8,8#8,251#8,114#8,24#8,
 248#8,208#8,250#8,208#8,56#8,133#8,209#8,135#8,193#8,130#8,65#8,237#8,237#8,247#8,214#8,140#8,
 99#8,115#8,26#8,131#8,107#8,100#8,189#8,109#8,247#8,21#8,159#8,24#8,220#8,178#8,9#8,110#8,
 255#8,208#8,14#8,199#8,223#8,1#8,128#8,199#8,204#8,231#8,238#8,127#8,4#8,0#8,112#8,253#8,
 240#8,16#8,255#8,128#8,226#8,174#8,188#8,140#8,166#8,56#8,104#8,50#8,8#8,23#8,41#8,206#8,
 44#8,49#8,168#8,180#8,180#8,71#8,236#8,149#8,125#8,35#8,163#8,181#8,113#8,193#8,169#8,52#8,
 102#8,133#8,194#8,145#8,4#8,144#8,68#8,35#8,169#8,197#8,69#8,222#8,214#8,238#8,217#8,159#8,
 225#8,18#8,108#8,218#8,138#8,198#8,2#8,16#8,246#8,51#8,153#8,61#8,252#8,61#8,223#8,161#8,
 70#8,176#8,140#8,15#8,221#8,241#8,103#8,190#8,65#8,155#8,162#8,163#8,184#8,37#8,180#8,201#8,
 220#8,173#8,236#8,47#8,158#8,29#8,201#8,151#8,136#8,124#8,72#8,153#8,34#8,65#8,93#8,107#8,
 137#8,92#8,173#8,156#8,26#8,65#8,68#8,27#8,218#8,181#8,98#8,19#8,34#8,74#8,202#8,90#8,
 41#8,112#8,46#8,136#8,187#8,9#8,255#8,159#8,248#8,107#8,194#8,21#8,19#8,234#8,217#8,153#8,
 228#8,171#8,198#8,215#8,89#8,73#8,169#8,112#8,82#8,136#8,130#8,154#8,160#8,74#8,139#8,18#8,
 115#8,2#8,227#8,120#8,5#8,16#8,232#8,199#8,85#8,129#8,147#8,9#8,62#8,45#8,42#8,76#8,
 9#8,151#8,9#8,147#8,30#8,238#8,254#8,199#8,43#8,254#8,24#8,205#8,207#8,51#8,153#8,245#8,
 173#8,128#8,26#8,127#8,100#8,181#8,80#8,175#8,241#8,178#8,200#8,209#8,231#8,174#8,216#8,208#8,
 84#8,22#8,170#8,37#8,99#8,100#8,182#8,41#8,211#8,253#8,141#8,62#8,207#8,74#8,51#8,106#8,
 163#8,35#8,21#8,114#8,177#8,67#8,148#8,36#8,253#8,87#8,40#8,60#8,202#8,217#8,251#8,45#8,
 0#8,254#8,216#8,255#8,230#8,67#8,73#8,72#8,81#8,108#8,52#8,18#8,146#8,132#8,40#8,29#8,
 72#8,57#8,28#8,64#8,191#8,16#8,215#8,66#8,57#8,168#8,3#8,115#8,222#8,190#8,206#8,57#8,
 84#8,43#8,84#8,175#8,12#8,190#8,203#8,18#8,151#8,72#8,171#8,76#8,74#8,225#8,91#8,4#8,
 239#8,73#8,200#8,223#8,113#8,36#8,52#8,241#8,91#8,101#8,85#8,35#8,126#8,21#8,79#8,186#8,
 179#8,28#8,99#8,108#8,152#8,12#8,145#8,78#8,225#8,95#8,30#8,159#8,193#8,141#8,211#8,124#8,
 215#8,183#8,7#8,173#8,225#8,83#8,149#8,169#8,241#8,118#8,99#8,186#8,254#8,248#8,238#8,73#8,
 140#8,39#8,66#8,48#8,72#8,51#8,130#8,132#8,126#8,111#8,141#8,207#8,175#8,172#8,161#8,249#8,
 101#8,51#8,24#8,159#8,206#8,78#8,222#8,205#8,240#8,76#8,198#8,143#8,42#8,71#8,103#8,231#8,
 254#8,51#8,87#8,192#8,117#8,24#8,209#8,241#8,9#8,14#8,243#8,24#8,47#8,245#8,227#8,232#8,
 242#8,226#8,97#8,154#8,57#8,195#8,67#8,194#8,250#8,241#8,139#8,245#8,90#8,63#8,161#8,115#8,
 226#8,77#8,156#8,55#8,62#8,114#8,89#8,161#8,48#8,221#8,223#8,12#8,149#8,127#8,227#8,118#8,
 252#8,126#8,100#8,55#8,158#8,198#8,83#8,248#8,107#8,29#8,17#8,176#8,235#8,103#8,52#8,10#8,
 70#8,32#8,138#8,151#8,139#8,22#8,226#8,76#8,225#8,210#8,135#8,11#8,195#8,169#8,190#8,165#8,
 248#8,97#8,14#8,55#8,143#8,217#8,241#8,91#8,205#8,206#8,51#8,76#8,113#8,164#8,58#8,143#8,
 179#8,156#8,72#8,159#8,133#8,130#8,159#8,169#8,86#8,129#8,179#8,172#8,115#8,186#8,191#8,61#8,
 83#8,148#8,34#8,190#8,17#8,55#8,67#8,153#8,11#8,42#8,203#8,38#8,20#8,113#8,160#8,149#8,
 5#8,14#8,43#8,109#8,200#8,163#8,127#8,205#8,217#8,56#8,78#8,4#8,169#8,80#8,44#8,26#8,
 138#8,99#8,185#8,48#8,14#8,68#8,68#8,180#8,71#8,49#8,237#8,242#8,136#8,172#8,240#8,46#8,
 143#8,74#8,196#8,59#8,28#8,98#8,7#8,203#8,3#8,234#8,218#8,168#8,173#8,108#8,193#8,225#8,
 128#8,45#8,13#8,180#8,39#8,99#8,10#8,125#8,161#8,242#8,152#8,1#8,209#8,55#8,111#8,75#8,
 95#8,14#8,68#8,192#8,71#8,125#8,97#8,1#8,238#8,49#8,255#8,171#8,190#8,193#8,242#8,22#8,
 122#8,113#8,32#8,159#8,12#8,168#8,163#8,190#8,136#8,28#8,229#8,241#8,136#8,171#8,190#8,33#8,
 242#8,166#8,155#8,209#8,51#8,29#8,40#8,27#8,134#8,29#8,50#8,67#8,145#8,49#8,222#8,86#8,
 61#8,188#8,202#8,243#8,176#8,143#8,67#8,227#8,16#8,140#8,51#8,199#8,212#8,28#8,12#8,208#8,
 60#8,158#8,149#8,12#8,45#8,99#8,162#8,185#8,232#8,33#8,148#8,248#8,5#8,149#8,129#8,69#8,
 31#8,211#8,119#8,243#8,108#8,194#8,213#8,63#8,96#8,179#8,56#8,179#8,197#8,198#8,173#8,177#8,
 16#8,118#8,120#8,79#8,200#8,45#8,90#8,141#8,43#8,122#8,139#8,12#8,75#8,36#8,91#8,42#8,
 20#8,94#8,53#8,114#8,218#8,87#8,213#8,151#8,114#8,225#8,92#8,186#8,87#8,90#8,180#8,254#8,
 204#8,213#8,112#8,97#8,33#8,188#8,137#8,232#8,66#8,98#8,117#8,69#8,249#8,249#8,31#8,59#8,
 254#8,134#8,225#8,62#8,70#8,65#8,222#8,74#8,97#8,117#8,189#8,201#8,253#8,45#8,2#8,162#8,
 99#8,255#8,151#8,158#8,138#8,54#8,218#8,254#8,71#8,206#8,222#8,181#8,219#8,157#8,78#8,95#8,
 212#8,77#8,240#8,89#8,122#8,14#8,76#8,171#8,174#8,27#8,164#8,180#8,137#8,26#8,190#8,108#8,
 205#8,105#8,58#8,77#8,32#8,71#8,159#8,141#8,154#8,78#8,19#8,173#8,163#8,155#8,119#8,12#8,
 211#8,73#8,101#8,74#8,60#8,195#8,236#8,211#8,105#8,178#8,53#8,219#8,248#8,17#8,232#8,248#8,
 137#8,139#8,53#8,127#8,198#8,169#8,61#8,35#8,125#8,10#8,36#8,240#8,137#8,191#8,156#8,76#8,
 39#8,230#8,1#8,248#8,161#8,73#8,249#8,77#8,101#8,115#8,174#8,99#8,249#8,65#8,186#8,101#8,
 167#8,228#8,59#8,129#8,35#8,62#8,86#8,228#8,206#8,244#8,38#8,203#8,73#8,225#8,134#8,149#8,
 137#8,212#8,232#8,218#8,109#8,42#8,218#8,4#8,106#8,63#8,136#8,120#8,110#8,134#8,65#8,194#8,
 47#8,183#8,202#8,230#8,44#8,180#8,153#8,0#8,27#8,241#8,174#8,221#8,18#8,30#8,176#8,52#8,
 159#8,45#8,201#8,110#8,222#8,51#8,63#8,1#8,139#8,125#8,202#8,201#8,50#8,152#8,71#8,163#8,
 135#8,151#8,88#8,251#8,242#8,49#8,249#8,104#8,227#8,122#8,116#8,168#8,119#8,19#8,88#8,168#8,
 15#8,64#8,65#8,29#8,50#8,4#8,172#8,33#8,235#8,140#8,22#8,243#8,78#8,64#8,92#8,77#8,
 9#8,189#8,25#8,9#8,243#8,114#8,90#8,6#8,41#8,118#8,73#8,179#8,218#8,50#8,65#8,75#8,
 51#8,197#8,20#8,99#8,200#8,52#8,67#8,200#8,114#8,93#8,10#8,135#8,197#8,72#8,149#8,36#8,
 26#8,170#8,71#8,37#8,226#8,139#8,178#8,240#8,185#8,99#8,190#8,41#8,3#8,164#8,27#8,214#8,
 73#8,105#8,38#8,13#8,205#8,14#8,202#8,103#8,190#8,126#8,244#8,141#8,242#8,201#8,5#8,105#8,
 106#8,134#8,53#8,242#8,224#8,93#8,115#8,69#8,80#8,209#8,52#8,157#8,190#8,229#8,247#8,69#8,
 155#8,95#8,88#8,184#8,105#8,58#8,97#8,247#8,122#8,245#8,41#8,249#8,62#8,227#8,64#8,116#8,
 92#8,101#8,189#8,128#8,22#8,216#8,62#8,6#8,72#8,64#8,192#8,17#8,227#8,23#8,90#8,252#8,
 1#8,206#8,218#8,15#8,220#8,108#8,176#8,144#8,255#8,124#8,0#8,6#8,196#8,62#8,172#8,43#8,
 143#8,179#8,184#8,226#8,207#8,143#8,34#8,210#8,185#8,37#8,33#8,92#8,14#8,192#8,220#8,16#8,
 208#8,128#8,239#8,25#8,125#8,24#8,53#8,157#8,36#8,247#8,36#8,196#8,215#8,4#8,91#8,101#8,
 143#8,36#8,89#8,35#8,176#8,213#8,76#8,140#8,65#8,13#8,246#8,231#8,131#8,200#8,219#8,205#8,
 203#8,160#8,105#8,210#8,76#8,21#8,50#8,198#8,141#8,110#8,104#8,154#8,169#8,174#8,93#8,211#8,
 122#8,201#8,95#8,149#8,12#8,234#8,118#8,149#8,113#8,161#8,173#8,199#8,196#8,70#8,118#8,75#8,
 175#8,19#8,124#8,121#8,199#8,224#8,194#8,50#8,64#8,216#8,94#8,44#8,186#8,184#8,108#8,57#8,
 195#8,135#8,48#8,38#8,242#8,6#8,160#8,13#8,240#8,156#8,210#8,208#8,220#8,193#8,14#8,77#8,
 51#8,94#8,149#8,165#8,170#8,154#8,124#8,225#8,193#8,209#8,137#8,230#8,141#8,57#8,145#8,208#8,
 159#8,95#8,144#8,242#8,94#8,98#8,104#8,99#8,245#8,49#8,240#8,116#8,36#8,39#8,183#8,180#8,
 251#8,160#8,51#8,215#8,192#8,48#8,119#8,240#8,204#8,176#8,211#8,30#8,199#8,166#8,207#8,46#8,
 216#8,253#8,1#8,83#8,112#8,252#8,5#8,0#8,200#8,227#8,9#8,82#8,52#8,157#8,236#8,88#8,
 223#8,106#8,65#8,102#8,35#8,175#8,249#8,126#8,61#8,238#8,180#8,212#8,234#8,200#8,202#8,164#8,
 246#8,176#8,5#8,136#8,148#8,175#8,236#8,43#8,116#8,27#8,151#8,180#8,20#8,221#8,226#8,45#8,
 43#8,170#8,44#8,96#8,223#8,183#8,244#8,100#8,73#8,42#8,216#8,157#8,146#8,92#8,181#8,92#8,
 173#8,109#8,234#8,108#8,155#8,76#8,181#8,76#8,148#8,117#8,200#8,247#8,23#8,221#8,253#8,224#8,
 247#8,23#8,238#8,118#8,176#8,59#8,101#8,142#8,2#8,134#8,92#8,200#8,81#8,146#8,127#8,96#8,
 10#8,104#8,32#8,140#8,140#8,197#8,170#8,202#8,112#8,100#8,28#8,98#8,182#8,171#8,107#8,87#8,
 89#8,74#8,60#8,156#8,102#8,204#8,14#8,90#8,201#8,17#8,84#8,66#8,176#8,50#8,71#8,32#8,
 7#8,22#8,116#8,69#8,7#8,236#8,58#8,68#8,3#8,0#8,177#8,2#8,118#8,191#8,183#8,42#8,
 247#8,2#8,78#8,8#8,16#8,75#8,209#8,129#8,38#8,85#8,218#8,140#8,30#8,146#8,245#8,242#8,
 48#8,203#8,187#8,140#8,91#8,202#8,134#8,57#8,41#8,121#8,136#8,55#8,69#8,166#8,112#8,160#8,
 226#8,239#8,188#8,50#8,89#8,65#8,238#8,40#8,40#8,181#8,99#8,41#8,147#8,16#8,110#8,246#8,
 252#8,93#8,125#8,71#8,53#8,2#8,35#8,245#8,235#8,26#8,234#8,213#8,124#8,78#8,170#8,197#8,
 254#8,183#8,30#8,178#8,203#8,183#8,210#8,68#8,152#8,108#8,221#8,30#8,70#8,128#8,29#8,73#8,
 152#8,38#8,219#8,83#8,118#8,197#8,86#8,33#8,28#8,75#8,96#8,12#8,150#8,230#8,75#8,252#8,
 166#8,200#8,196#8,239#8,174#8,140#8,129#8,93#8,62#8,150#8,219#8,63#8,49#8,219#8,224#8,153#8,
 136#8,69#8,152#8,106#8,250#8,132#8,59#8,199#8,89#8,156#8,196#8,5#8,19#8,74#8,54#8,128#8,
 236#8,177#8,250#8,21#8,237#8,139#8,57#8,40#8,190#8,108#8,2#8,219#8,155#8,250#8,14#8,123#8,
 3#8,119#8,177#8,217#8,173#8,136#8,197#8,4#8,122#8,66#8,145#8,5#8,69#8,138#8,85#8,80#8,
 122#8,37#8,33#8,43#8,58#8,75#8,118#8,222#8,213#8,102#8,129#8,61#8,198#8,13#8,64#8,74#8,
 73#8,194#8,63#8,180#8,213#8,32#8,86#8,79#8,97#8,73#8,12#8,41#8,52#8,39#8,56#8,143#8,
 221#8,224#8,194#8,138#8,185#8,245#8,67#8,99#8,88#8,203#8,89#8,70#8,84#8,16#8,24#8,54#8,
 100#8,159#8,211#8,163#8,18#8,231#8,195#8,247#8,238#8,182#8,144#8,153#8,209#8,50#8,118#8,137#8,
 36#8,16#8,60#8,165#8,73#8,194#8,212#8,166#8,17#8,109#8,94#8,67#8,12#8,99#8,46#8,137#8,
 16#8,47#8,88#8,18#8,108#8,100#8,167#8,75#8,47#8,208#8,29#8,151#8,37#8,205#8,217#8,230#8,
 210#8,102#8,157#8,108#8,206#8,167#8,217#8,138#8,38#8,187#8,79#8,210#8,209#8,228#8,238#8,145#8,
 207#8,42#8,243#8,193#8,174#8,28#8,98#8,0#8,133#8,136#8,37#8,22#8,233#8,150#8,166#8,105#8,
 128#8,214#8,123#8,231#8,166#8,212#8,48#8,116#8,225#8,16#8,101#8,143#8,130#8,15#8,73#8,245#8,
 245#8,57#8,77#8,241#8,124#8,234#8,52#8,197#8,141#8,163#8,103#8,47#8,178#8,216#8,21#8,107#8,
 4#8,208#8,26#8,105#8,118#8,200#8,2#8,94#8,96#8,99#8,44#8,93#8,55#8,160#8,129#8,20#8,
 72#8,40#8,68#8,0#8,228#8,190#8,190#8,157#8,194#8,202#8,228#8,52#8,144#8,3#8,18#8,178#8,
 13#8,130#8,18#8,59#8,153#8,76#8,222#8,143#8,115#8,62#8,254#8,38#8,184#8,100#8,24#8,243#8,
 205#8,6#8,243#8,142#8,192#8,238#8,82#8,172#8,61#8,107#8,215#8,171#8,105#8,70#8,189#8,90#8,
 223#8,195#8,47#8,200#8,137#8,157#8,52#8,96#8,187#8,147#8,46#8,170#8,183#8,65#8,253#8,15#8,
 79#8,242#8,63#8,3#8,62#8,6#8,185#8,7#8,0#8,0#8,2#8,0#8,4#8,0#8,5#8,0#8,
 119#8,15#8,88#8,2#8,73#8,231#8,89#8,37#8,73#8,71#8,92#8,28#8,221#8,5#8,34#8,2#8,
 218#8,0#8,160#8,0#8,121#8,0#8,140#8,0#8,13#8,0#8,5#8,0#8,19#8,0#8,8#8,0#8,
 7#8,0#8,38#8,0#8,5#8,0#8,4#8,0#8,5#8,0#8,0#8,0#8,0#8,0#8,0#8,0#8,
 170#8,104#8,166#8,223#8,241#8,129#8,245#8,210#8,96#8,123#8,148#8,161#8,202#8,68#8,202#8,57#8
]
def emuKeygenImage:Image:=⟨vmKgCode,vmKgData⟩
theorem emuKeygen_byteSize:emuKeygenImage.byteSize=2672:=by decide +kernel
theorem emuKeygen_codeLen:vmKgCode.length=148:=by decide +kernel
theorem emuKeygen_dataLen:vmKgData.length=2080:=by decide +kernel
theorem emuKeygen_dataBase:dataBase emuKeygenImage=0xfff7e0:=by decide +kernel
theorem vmKgData_tail (s:MachineState) :
    s.writeBytesAsWords 0xffffb8#64 (vmKgData.drop 2008) =
     s.writeBytesAsWords 0xffffb8#64 s54KgData:=by
 have h:vmKgData.drop 2008=s54KgData:=by decide +kernel
 rw [h]
abbrev PV (i:Nat):Word:=0x1000#64+W64 (4*i)
abbrev PC_BOOT_LOOP:Word:=PV 3
abbrev PC_LZ_CP:Word:=PV 17
abbrev PC_BOOT_LIT:Word:=PV 25
abbrev PC_L_RS1_CHK:Word:=PV 32
abbrev PC_L_RS1_ST:Word:=PV 34
abbrev PC_L_RS2:Word:=PV 35
abbrev PC_L_IMM:Word:=PV 39
abbrev PC_L_SCALE:Word:=PV 48
abbrev PC_L_NEXT:Word:=PV 52
abbrev PC_READ_BIT:Word:=PV 54
abbrev PC_RBIT_OK:Word:=PV 58
abbrev PC_READ_BITS:Word:=PV 64
abbrev PC_RB_LP:Word:=PV 65
abbrev PC_HUFF_REG:Word:=PV 69
abbrev PC_HUFF_DEC:Word:=PV 70
abbrev PC_HD_LP:Word:=PV 72
abbrev PC_HD_HIT:Word:=PV 78
abbrev PC_BOOT_DONE:Word:=PV 82
abbrev PC_ZERO_BLOB:Word:=PV 84
abbrev PC_VM_FETCH:Word:=PV 88
abbrev PC_DECODE_LINK:Word:=PV 54
abbrev PC_HANDLERS_BASE:Word:=PV 106
abbrev PC_VM_BR_TAKEN:Word:=PV 108
abbrev PC_VM_WB:Word:=PV 109
abbrev MAX_HLEN:Nat:=8
abbrev VM_DATA_BASE:Nat:=0xfff7e0
abbrev OFF_T_TAG:Nat:=0
abbrev OFF_T_REG:Nat:=71
abbrev OFF_T_IMM:Nat:=79
abbrev OFF_TAG_INFO:Nat:=105
abbrev OFF_BS:Nat:=172
abbrev N_UOPS:Nat:=1210
abbrev KG_BLOB_PAD:Nat:=2008
abbrev KG_BLOB_DWORDS:Nat:=251
def s54KgUops64:List (BitVec 64):=[
 70368744232989#64,18446736377142368285#64,180388689949#64,30064781341#64,
 140737488359453#64,309237706781#64,38654711837#64,10012748#64,
 8599935005#64,14155920#64,17194080285#64,52776558186525#64,
 6322205544477#64,16255005#64,57373#64,685826180#64,
 4309704733#64,64437665889#64,3770728476#64,64437149793#64,
 17193027653#64,3759194168#64,3234910288#64,3773874336#64,
 3502293020#64,3235381392#64,17194080285#64,18446744069415110685#64,
 18446743833191907364#64,18446744069416163357#64,18446743661394264100#64,14155920#64,
 18446741213271347229#64,1769526575133#64,3234857100#64,21474887709#64,
 37728813196#64,274891591709#64,17592186081309#64,206158438429#64,
 7036874417776669#64,25754960369037341#64,8070503308806111261#64,2199035899933#64,
 1152921504606871581#64,281474976714781#64,4295024669#64,42949707805#64,
 4295022621#64,10012748#64,8599935005#64,72088551564#64,
 550029472#64,37728813196#64,3771254840#64,3358113836#64,
 3234857100#64,3358074908#64,68729489484#64,133157142625#64,
 12897486877#64,171946541196#64,3235430456#64,21487994949#64,
 34372845660#64,154633027641#64,154631454749#64,106314072204#64,
 3758622748#64,148424760#64,3358638124#64,140673810572#64,
 37998297180#64,3194909#64,3358601244#64,243753025676#64,
 3358601244#64,3759194168#64,3237003308#64,209393287308#64,
 1626402860#64,274891591709#64,4309704733#64,18446743474710511656#64,
 18446741324944152605#64,2783138807816#64,3759194168#64,3237003308#64,
 209393287308#64,1626402860#64,274891591709#64,4309704733#64,
 18446743474710511656#64,18446741324944152605#64,2628519985160#64,3639617696#64,
 3639662708#64,3773874336#64,4041269364#64,4041795744#64,
 3907051548#64,3358074908#64,3358115988#64,3369654300#64,
 3235432476#64,3234381972#64,3770728476#64,818470940#64,
 820037780#64,3368075292#64,4173381660#64,30077403193#64,
 244827867205#64,3368075344#64,579820640285#64,3636469884#64,
 3636521092#64,90196459577#64,549509164#64,685299740#64,
 685293716#64,3370698796#64,244826294329#64,3370180636#64,
 3235962908#64,3235954836#64,30080034885#64,3236489244#64,
 206173634652#64,9007199254790173#64,18446744069427216413#64,3235432476#64,
 3234381972#64,3770728476#64,244825768005#64,30064781341#64,
 71943323684#64,4297072669#64,13162525#64,57373#64,
 59421#64,6291612#64,18446743867561121821#64,175029878924#64,
 3633840268#64,38127796364#64,72621752460#64,90196983865#64,
 90206945349#64,106310402188#64,184686225477#64,90197508153#64,
 3223857232#64,90196983865#64,90206945349#64,140670140556#64,
 94492475461#64,180401795129#64,3237015632#64,51229#64,
 12317#64,63517#64,18446728113611104256#64,4295028765#64,
 184699383865#64,51229#64,12317#64,63517#64,
 18446728113611104256#64,14207005#64,14692381#64,15267869#64,
 10016820#64,34369757236#64,68729497652#64,137448976436#64,
 18446728113611104256#64,4295028765#64,184699383865#64,51229#64,
 12317#64,63517#64,18446728113611104256#64,14207005#64,
 14692381#64,15267869#64,10016820#64,34369757236#64,
 68729497652#64,103089238068#64,18446728113611104256#64,171808716852#64,
 206168430621#64,16253084#64,685299740#64,685293716#64,
 820043804#64,820037780#64,3235962908#64,3235954836#64,
 3368075292#64,954787868#64,3236489244#64,18437736874454859805#64,
 4307560477#64,30064822301#64,244826294329#64,18446744069427742749#64,
 685293716#64,685256748#64,3370184748#64,3370174612#64,
 3236964500#64,3237003308#64,3358074960#64,4295018525#64,
 684247068#64,54910255144#64,3201053#64,12640285#64,
 3370706988#64,6291612#64,6291612#64,6291612#64,
 6291612#64,6291612#64,6291612#64,6291612#64,
 6291612#64,6291612#64,6291612#64,6291612#64,
 6291612#64,6291612#64,6291612#64,6291612#64,
 6291612#64,6291612#64,6291612#64,6291612#64,
 6291612#64,6291612#64,6291612#64,6291612#64,
 6291612#64,6291612#64,6291612#64,6291612#64,
 52776558182429#64,4307560477#64,34369175692#64,68719527988#64,
 72084357260#64,103079266356#64,106444095628#64,70368744194077#64,
 87960930271261#64,5222692816925#64,4253725#64,9492509#64,
 274877964317#64,49181#64,281474976716829#64,680525964#64,
 3772252264#64,405284892#64,137454217245#64,18446743987959627816#64,
 105553116272669#64,158329674403869#64,18446736514568163357#64,55325#64,
 57373#64,59421#64,4295028765#64,137454743609#64,
 12317#64,63517#64,18446744056530259997#64,13682752#64,
 18446728113611104256#64,550502544#64,18446744056543367197#64,18446743988897579096#64,
 3625451660#64,38119407756#64,72613363852#64,137440532509#64,
 18446743764741914664#64,105553116307485#64,158329674403869#64,18446736514568163357#64,
 281474976716829#64,1213860837113885#64,1924157960221#64,26653#64,
 2199023274013#64,4295016477#64,1757444152#64,2077#64,
 16413#64,4301809693#64,1101853#64,55325#64,
 57373#64,59421#64,7874589#64,536605#64,
 4245533#64,18446728921064980480#64,18446743936284282909#64,13641780#64,
 34373382196#64,68733122612#64,18446729814418153472#64,18446743905411006504#64,
 3625451660#64,38119407756#64,72613363852#64,103080794141#64,
 2080644792408#64,7919645#64,581661#64,4253725#64,
 3023666948148#64,3058026688564#64,51229#64,18446728921064980480#64,
 14186525#64,14682141#64,15220765#64,18446744069419321373#64,
 18446743541138325540#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,18446731566764785664#64,
 18446731566764785664#64,18446731566764785664#64,14365#64,281474976718877#64,
 12317#64,7559151878284#64,7593511616652#64,63517#64,
 52776558182429#64,68723163193#64,3225436240#64,2152500#64,
 34361892916#64,68721633332#64,103081320477#64,120275347513#64,
 1076373584#64,18446734830939955200#64,17196171321#64,2428551196#64,
 6669425705100#64,6703919661196#64,4173905976#64,3224383568#64,
 4311283741#64,94489329693#64,18446743802069123112#64,81607575621#64,
 7902749317149#64,1099515828253#64,171811850297#64,415811664#64,
 30068490297#64,1970324837031965#64,3770728476#64,278245933196#64,
 206171064349#64,68733642804#64,69403148428#64,34373949469#64,
 34372370461#64,18446743991178231848#64,4298651677#64,1769526575133#64,
 18446743372559810600#64,1477468749832#64,120261759045#64,55834624029#64,
 776328970280#64,106314072100#64,9488413#64,52776558182429#64,
 6597082398749#64,3149853#64,30064773149#64,257698037768#64,
 73014493213#64,106314072100#64,893362685981#64,52776558182429#64,
 8761745915933#64,55837724741#64,8589936669#64,120259084296#64,
 81604427805#64,364012109860#64,1168240592925#64,70368744226845#64,
 18446735861744713757#64,73017593925#64,4294969373#64,12885956705#64,
 176095238201#64,415236236#64,6665802356788#64,172213928076#64,
 6700162095156#64,206573666444#64,6734521833524#64,240933404812#64,
 6768881571892#64,275293143180#64,8590987333#64,137452111901#64,
 309250277405#64,18446744069415110685#64,18446743798832168996#64,18446744017888661533#64,
 738734424093#64,3234910368#64,70368744226845#64,18446737098695295005#64,
 3234910236#64,17179869192#64,53277#64,14157853#64,
 14684189#64,15255581#64,180388644893#64,49181#64,
 274877964317#64,274887403549#64,579820646429#64,115978838073#64,
 9492509#64,34373369948#64,13686860#64,18446744056543367197#64,
 18446744039363975220#64,171811850297#64,415811664#64,684247120#64,
 3369599116#64,68867850380#64,103361806476#64,3772252264#64,
 15206452#64,34374946868#64,68734687284#64,4028156036#64,
 30065823801#64,30065823813#64,244826298425#64,3624931408#64,
 30077929541#64,2686986268#64,18446744069419321373#64,18446743661397409828#64,
 579613#64,1105949#64,13158429#64,6291612#64,
 10024989#64,18446743455244261405#64,103079247901#64,1407374883588125#64,
 16275508#64,34376015924#64,4300755013#64,4785074604122141#64,
 4294969373#64,137449443357#64,103079215112#64,21475409977#64,
 3231715356#64,1056820#64,259174957144#64,18446742458801864704#64,
 1068375212120#64,103080312884#64,103091798052#64,34360838196#64,
 4308123745#64,4295493689#64,3221751836#64,274894223389#64,
 18446743833191383048#64,2216203141120#64,4295016477#64,140660703324#64,
 2388001832960#64,34359738376#64,826246430808#64,18446743317795323904#64,
 18446743953450526720#64,18446744069416689693#64,2662879739904#64,18446743747292037128#64,
 381321478284#64,519163084940#64,8589936669#64,8589963293#64,
 36239310884#64,4302336057#64,274894223389#64,21475409977#64,
 2696986652#64,12591156#64,876173344768#64,532588527652#64,
 4295493661#64,4300789817#64,18446743888355393576#64,618485315613#64,
 8589936669#64,8589963293#64,36239310884#64,4302336057#64,
 274894223389#64,18446742853938898944#64,21475409977#64,2294333468#64,
 103091849268#64,2160644256#64,4040216604#64,13641780#64,
 34373382196#64,683671692#64,35177627788#64,68732059788#64,
 104556134488#64,25770377273#64,2294333468#64,68733163596#64,
 106715676812#64,77323049036#64,240933404812#64,4295493661#64,
 4300789817#64,18446743665017094184#64,3435973836808#64,618485315613#64,
 4294969373#64,53016526936#64,4295493689#64,274894223389#64,
 18446744004990074888#64,21475409977#64,3231715356#64,1056820#64,
 53152317528#64,18446743317795323904#64,18446743953450526720#64,18446744004990074888#64,
 34897657996#64,5348024557553693#64,26653#64,1757937804#64,
 34372896797#64,4301809693#64,18446744005533761576#64,2010044694536#64,
 21475409977#64,3231715356#64,1056820#64,18446742458801864704#64,
 449899921496#64,103080312884#64,343609966628#64,34360838196#64,
 25770377273#64,2696986652#64,34372374580#64,171811330100#64,
 3637559324#64,295292108888#64,4308082757#64,4308123745#64,
 17192452188#64,14209053#64,55031365672#64,4308125725#64,
 37716230284#64,18446743695752429576#64,4295493689#64,3221751836#64,
 274894223389#64,2662879739904#64,18446743609853083656#64,2216203141120#64,
 2388001832960#64,18446743953450526720#64,18446743541133606920#64,34897657996#64,
 25770377273#64,2696986652#64,12634164#64,4925812092485661#64,
 12898060345#64,3234383900#64,12583052#64,34372370461#64,
 18446744025537970216#64,18446742853938898944#64,2152477#64,2149630112#64,
 3237015580#64,4925812092485661#64,6509108836440093#64,12887050297#64,
 3357022236#64,171812847708#64,18446743970646126621#64,18446744039351392285#64,
 68735256652#64,12898060345#64,3234383900#64,13160500#64,
 3491233932#64,3636985996#64,18446744069428795421#64,18446743884730990600#64,
 26653#64,4295540793#64,18446742768039510016#64,12613696#64,
 893361061980#64,4295020573#64,463856484352#64,18446744069422499869#64,
 18446742939838244864#64,55325#64,4295540793#64,18534629464#64,
 377973430324#64,13680669#64,18446742527521341440#64,4295540793#64,
 4307599389#64,18446742768039510016#64,415285276#64,12632128#64,
 484267524236#64,481046351924#64,446690230364#64,18446742458801864704#64,
 415544901724#64,18446744069422499869#64,18446744069428273181#64,68734212153#64,
 3369654352#64,553389654156#64,12899631161#64,5136918325024797#64,
 3636510748#64,12589108#64,18446742939838244864#64,94504009804#64,
 484267524236#64,18446744069416206365#64,68721049636#64,18446743128816762880#64,
 549765828660#64,18446743953450526720#64,18446744069416730653#64,5348024557553693#64,
 12891770937#64,3502819356#64,3234332812#64,4301809693#64,
 18446743592673214472#64,53277#64,463856484352#64,18446742458801864704#64,
 71947518044#64,18446744069422499869#64,18446742939838244864#64,94502942796#64,
 18446743163176484872#64,876173344768#64,18446742853938898944#64,55325#64,
 51229#64,4295540833#64,68732059740#64,52882309208#64,
 103095523380#64,103095519296#64,18446744069427742749#64,171814955060#64,
 671662136#64,240534433844#64,817938460#64,12898060345#64,
 3234383900#64,12583052#64,34372370461#64,18446744025404276824#64,
 206158434333#64,5348024557559837#64,12891770937#64,3771746332#64,
 138661593176#64,14688308#64,34374475805#64,2149630112#64,
 4039163932#64,94501912652#64,18446743953463050276#64,85899405312#64,
 18446743919090728968#64,4295540833#64,4295493661#64,18446741135964504156#64,
 18446744069415110685#64,4295493701#64,18446743798847961117#64,4295016477#64,
 18446741376616890404#64,8589983773#64,18446742768039510016#64,12613696#64,
 309245509724#64,18446744069422499869#64,18446742939838244864#64,13680692#64,
 377973430324#64,18446744069428795421#64,3636467808#64,12886480953#64,
 12884951069#64,18446742768039510016#64,415285276#64,12632128#64,
 18446744069427224605#64,519163084940#64,18446744069422499869#64,381321478284#64,
 94502942796#64,18446743764484489308#64,18446740156699377672#64,274886879284#64,
 309246619700#64,412325785652#64,446685526068#64,4611721202799525917#64,
 18446736377140789277#64,4307599417#64,18446743764471922688#64,68733642804#64,
 81607010373#64,81607575621#64,1626402948#64,1614297220#64,
 3358074908#64,4030253084#64,4308127801#64,684734492#64,
 1614297220#64,14207028#64,4304457797#64,3502819356#64,
 3369599116#64,15257652#64,72223293580#64,34374996020#64,
 106583031948#64,68734734388#64,140942770316#64,103094472756#64,
 175302508684#64,3772252264#64,115978850361#64,3502819356#64,
 3369599116#64,15257652#64,72223293580#64,34374996020#64,
 106583031948#64,68734734388#64,140942770316#64,103094472756#64,
 175302508684#64,3772252264#64,15259700#64,34374991924#64,
 68734732340#64,103094431796#64,3369654300#64,3369650324#64,
 3224424476#64,818999444#64,3369127964#64,3369126036#64,
 3371233308#64,1626402976#64,3630221428#64,1624823968#64,
 3496001652#64,1624297632#64,3237015580#64,3369127964#64,
 3369126036#64,3371233308#64,4030253084#64,3369654300#64,
 3369650324#64,3369127964#64,3369126036#64,3637037084#64,
 3369123936#64,4307599389#64,34372321316#64,51229#64,
 53277#64,140794396812#64,175288352908#64,4295016477#64,
 55325#64,3772252264#64,55834624029#64,18522570840#64,
 68735778868#64,4194460#64,6173#64,188992716892#64,
 137453160505#64,137452111941#64,137453162565#64,12589108#64,
 34372370484#64,3368075396#64,3502293152#64,3357022340#64,
 3222804508#64,3357022340#64,12886480953#64,4194460#64,
 446692907060#64,515412379700#64,3636510776#64,3368075292#64,
 4194460#64,34376040500#64,146849952#64,16304180#64,
 3368087580#64,15204508#64,309253953588#64,4295540793#64,
 3636523168#64,274894209076#64,3237015580#64,2160644256#64,
 4040216604#64,2162221216#64,4041269276#64,3638616092#64,
 15204508#64,516479778956#64,13690932#64,34373431348#64,
 14692404#64,34374432820#64,68720052281#64,206174732340#64,
 3368075292#64,18446743764471922688#64,515406053428#64,257698037768#64,
 18446741874686871581#64,2199023304733#64,20401619032#64,18446743644213397533#64,
 30077929529#64,1970324837031965#64,3370178588#64,274892073012#64,
 141736069177#64,684247120#64,3369599116#64,49181#64,
 274877964317#64,274887403549#64,3772252264#64,579820646429#64,
 15259700#64,34374991924#64,68734687284#64,4028156036#64,
 34372370489#64,34372370501#64,240531333177#64,3235962960#64,
 53277#64,4194460#64,3230662796#64,72621228172#64,
 107115184268#64,138253697164#64,172747653260#64,49181#64,
 9492509#64,274877964317#64,274887403549#64,3772252264#64,
 4194460#64,34376040500#64,146849952#64,16304180#64,
 3368087580#64,2149630112#64,4039163932#64,3636461708#64,
 38130417804#64,72221720716#64,4297072669#64,537919628#64,
 15204508#64,2149630112#64,4039163932#64,18446742527521341440#64,
 171814955060#64,671662136#64,3224424476#64,416337948#64,
 4297072669#64,17193549853#64,12634176#64,549453968#64,
 34372845604#64,550502544#64,15204508#64,18446744069427744797#64,
 2161164448#64,4039163932#64,270585912#64,68732110900#64,
 3369128016#64,72221720716#64,15204508#64,516479778956#64,
 18446742853938898944#64,515406053428#64,4925812092485661#64,12892817465#64,
 3368075292#64,18446744039362447412#64,5136918325024797#64,3489673260#64,
 223351406684#64,18446744069427744797#64,2161164448#64,4039163932#64,
 77322043468#64,12897534009#64,3636510748#64,3358640224#64,
 3368026252#64,6509108836440093#64,12898582585#64,415285276#64,
 12634164#64,18446743833191383048#64,4194460#64,516479778956#64,
 18446742853938898944#64,515406053428#64,49181#64,5735052650536989#64,
 24980904183080989#64,12887050297#64,1185424080988#64,14729245#64,
 3370178588#64,4039114892#64,103095005213#64,34372370461#64,
 18446744008626536488#64,34359750685#64,656193618008#64,6173#64,
 806928412#64,20547895336#64,13156381#64,3224424476#64,
 20548943912#64,13160477#64,3759728668#64,405336092#64,
 13637661#64,684734492#64,3770728476#64,12613661#64,
 3771746332#64,15259700#64,12587060#64,191007031384#64,
 121479626840#64,14209076#64,1056820#64,69269979176#64,
 103629717540#64,34373947444#64,34360795188#64,55031365672#64,
 3639607436#64,34375002141#64,34359738376#64,284164236#64,
 34372370461#64,34375528477#64,18446743765427159080#64,18446743527310753832#64,
 14729245#64,2678813#64,12593181#64,4298125369#64,
 18446743403694653448#64,49181#64,3370178588#64,18446744039364024349#64,
 4295020573#64,206172115001#64,295696334936#64,14684212#64,
 34374424628#64,34374475805#64,1099828#64,1581108#64,
 18446743956808007716#64,34360838196#64,34361319476#64,18446743905268400164#64,
 4295016477#64,68720576564#64,3502819408#64,72075968652#64,
 68721100852#64,3502819408#64,72076492940#64,18446743764471906312#64,
 4194460#64,68720576564#64,103080316980#64,18446744069428273181#64,
 34360836148#64,4307599457#64,51552190500#64,13156381#64,
 14731293#64,12640285#64,4194460#64,585199255692#64,
 68734212153#64,3369654352#64,553389654156#64,18446742939838244864#64,
 34360836148#64,4307599457#64,14731293#64,17192452132#64,
 13682717#64,85912502348#64,106301489292#64,18446743128816762880#64,
 549765828660#64,584125530164#64,4194460#64,585199255692#64,
 481583169676#64,18446742853938898944#64,55325#64,18522570840#64,
 103095523380#64,137438957597#64,137455218740#64,85899405312#64,
 4295540833#64,4295542813#64,17192452188#64,18446744069415159837#64,
 171815000116#64,3637035064#64,817938460#64,415285276#64,
 12632128#64,481046351924#64,4295493701#64,18446743798847961117#64,
 21475364921#64,2685407260#64,34360838196#64,4308125725#64,
 37716230284#64,72210186380#64,106301489292#64,1056820#64,
 584125530164#64,4194460#64
]
structure BitSt where
 pos:Nat
 bytes:List Byte
 buf:Nat
 rem:Nat
 deriving DecidableEq,Repr
def readBit (st:BitSt):Option (Nat × BitSt) :=
 if st.rem=0 then
  match st.bytes with
  | [] => none
  | b :: bs =>
   let v:=b.toNat
   some (v % 2,⟨st.pos+1,bs,v / 2,7⟩)
 else
  some (st.buf % 2,⟨st.pos,st.bytes,st.buf / 2,st.rem - 1⟩)
def readBitsAux:Nat -> Nat -> BitSt -> Option (Nat × BitSt)
 | 0,acc,st => some (acc,st)
 | k+1,acc,st => do
  let (b,st') ← readBit st
  readBitsAux k (acc*2+b) st'
def readBits (k:Nat) (st:BitSt):Option (Nat × BitSt):=readBitsAux k 0 st
def huffDecAux (ordOnly:Bool) (syms:List Byte) :
    List Byte -> Nat -> Nat -> BitSt -> Option (Nat × BitSt)
 | [],_,_,_ => none
 | c :: cs,code,idx,st => do
  let (b,st') ← readBit st
  let code':=code*2+b
  let cnt:=c.toNat
  if code' < cnt then
   let ord:=idx+code'
   if ordOnly then some (ord,st')
   else do
    let sym ← syms[ord]?
    some (sym.toNat,st')
  else
   huffDecAux ordOnly syms cs (code' - cnt) (idx+cnt) st'
def huffLevels (ordOnly:Bool):Nat:=if ordOnly then 8 else 7
def huffDecMode (ordOnly:Bool) (tbl:List Byte) (st:BitSt):Option (Nat × BitSt) :=
 huffDecAux ordOnly (tbl.drop 8) (tbl.take (huffLevels ordOnly)) 0 0 st
def huffDec (tbl:List Byte) (st:BitSt):Option (Nat × BitSt) :=
 huffDecMode false tbl st
def sextNat (v bits:Nat):Word :=
 let sh:Nat:=(64 - bits) % 64
 (W64 v <<< sh).sshiftRight sh
def packUop (op rd8 rs1_8 rs2_8:Nat) (imm:Word):Word :=
 let b0:=W64 (op % 256)
 let b1:=W64 (rd8 % 256) <<< 8
 let b2:=W64 (rs1_8 % 256) <<< 16
 let b3:=W64 (rs2_8 % 256) <<< 24
 let hi:=(imm.truncate 32).zeroExtend 64 <<< 32
 b0 ||| b1 ||| b2 ||| b3 ||| hi
def vmImmediate (tImm:List Byte) (st:BitSt):Option (Word × BitSt):=do
 let (sym,st') ← huffDec tImm st
 if 128 ≤ sym then
  let w:=256 - sym
  if w=0 \/ 21 ≤ w then none
  else do
   let (raw,st'') ← readBits w st'
   some (sextNat raw w,st'')
 else
  some ((BitVec.ofNat 8 sym).signExtend 64,st')
def lzLen (op tag:Nat):Nat :=
 ((BitVec.ofNat 8 op).signExtend 64 &&& W64 (VM_DATA_BASE - 175+tag)).toNat
def lzBias (op fl:Nat):Word :=
 let f:=(BitVec.ofNat 8 fl).signExtend 64
 ((f &&& 48#64) <<< ((31#64:Word).toNat % 64)) |||
 ((f &&& 64#64) <<< (((BitVec.ofNat 8 op).signExtend 64).toNat % 64))
def lzCopyAux (bias:Word) (dist:Nat):Nat -> List Word -> Option (List Word)
 | 0,acc => some acc
 | k+1,acc => do
  let w ← acc[dist - 1]?
  lzCopyAux bias dist k ((w+bias) :: acc)
def immShiftAmt (fl:Nat):Nat :=
 (0x2030c000 >>> (fl &&& 28)) % 64
def regOffset (ord:Nat):Word:=W64 (VM_DATA_BASE - 175+OFF_T_REG+ord) <<< 3
def vmRegDecode (t:List Byte) (st:BitSt):Option (Nat × BitSt):=do
 let (idx,st') ← huffDecMode true t st
 return ((regOffset idx).truncate 8 |>.toNat,st')
def vmDecodeAux (tTag tReg tImm tagInfo:List Byte) :
    Nat -> Nat -> BitSt -> List Word -> Option (List Word)
 | _,0,st,acc => if st.pos=KG_BLOB_PAD then some acc.reverse else none
 | 0,_+1,_,_ => none
 | fuel+1,rem+1,st,acc => do
  let (tag,st1) ← huffDecMode true tTag st
  let opB ← tagInfo[2*tag]?
  let flB ← tagInfo[2*tag+1]?
  let op:=opB.toNat
  let fl:=flB.toNat
  if fl &&& 128 != 0 then
   let db:=fl &&& 15
   let ln:=lzLen op tag
   if db == 0 \/ ln == 0 \/ ln > rem+1 then none
   else do
    let (d0,st2) ← readBits db st1
    let dist:=d0+1
    let acc' ← lzCopyAux (lzBias op fl) dist ln acc
    vmDecodeAux tTag tReg tImm tagInfo fuel (rem+1 - ln) st2 acc'
  else
   let (rd8,st2) ← if fl &&& 32 != 0 then vmRegDecode tReg st1 else some (0,st1)
   let (rs1_8,st3) ←
    if fl &&& 32 != 0 && fl &&& 2 != 0 then some (rd8,st2)
    else if fl &&& 1 != 0 then vmRegDecode tReg st2
    else some (0,st2)
   let (rs2_8,st4) ← if fl &&& 64 != 0 then vmRegDecode tReg st3 else some (0,st3)
   let (immW,st8) ←
    if fl &&& 28 == 0 then some (0#64,st4)
    else do
     let (w0,st7) ← vmImmediate tImm st4
     some (w0 <<< immShiftAmt fl,st7)
   let u:=packUop op rd8 rs1_8 rs2_8 immW
   vmDecodeAux tTag tReg tImm tagInfo fuel rem st8 (u :: acc)
def vmTTag:List Byte:=(vmKgData.drop OFF_T_TAG).take MAX_HLEN
def vmTReg:List Byte:=(vmKgData.drop OFF_T_REG).take MAX_HLEN
def vmTImm:List Byte:=(vmKgData.drop OFF_T_IMM).take 26
def vmTagInfo:List Byte:=(List.range 63).flatMap fun i =>
 [vmKgData.getD (8+i) 0#8,vmKgData.getD (OFF_TAG_INFO+i) 0#8]
theorem tagColumnLength:vmTagInfo.length=126:=by decide +kernel
theorem tagColumns:∀ i:Fin 63,
    vmTagInfo[2*i.val]?=vmKgData[8+i.val]? /\
    vmTagInfo[2*i.val+1]?=vmKgData[OFF_TAG_INFO+i.val]?:=by decide +kernel
def vmDecodeKg:Option (List Word) :=
 vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo N_UOPS N_UOPS
  ⟨OFF_BS,vmKgData.drop OFF_BS,0,0⟩ []
private theorem kgDecodePart0 (fuel:Nat) :
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo (fuel+140) 1210 ⟨172,vmKgData.drop 172,0,0⟩ [] =
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel 1061 ⟨451,vmKgData.drop 451,1,4⟩ (s54KgUops64.take 149).reverse:=by
 exact (Eq.refl _)
private theorem kgDecodePart1 (fuel:Nat) :
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo (fuel+140) 1061 ⟨451,vmKgData.drop 451,1,4⟩ (s54KgUops64.take 149).reverse =
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel 765 ⟨710,vmKgData.drop 710,0,0⟩ (s54KgUops64.take 445).reverse:=by
 exact (Eq.refl _)
private theorem kgDecodePart2 (fuel:Nat) :
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo (fuel+140) 765 ⟨710,vmKgData.drop 710,0,0⟩ (s54KgUops64.take 445).reverse =
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel 619 ⟨999,vmKgData.drop 999,0,1⟩ (s54KgUops64.take 591).reverse:=by
 exact (Eq.refl _)
private theorem kgDecodePart3 (fuel:Nat) :
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo (fuel+140) 619 ⟨999,vmKgData.drop 999,0,1⟩ (s54KgUops64.take 591).reverse =
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel 464 ⟨1270,vmKgData.drop 1270,3,2⟩ (s54KgUops64.take 746).reverse:=by
 exact (Eq.refl _)
private theorem kgDecodePart4 (fuel:Nat) :
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo (fuel+140) 464 ⟨1270,vmKgData.drop 1270,3,2⟩ (s54KgUops64.take 746).reverse =
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel 302 ⟨1537,vmKgData.drop 1537,1,1⟩ (s54KgUops64.take 908).reverse:=by
 exact (Eq.refl _)
private theorem kgDecodePart5 (fuel:Nat) :
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo (fuel+140) 302 ⟨1537,vmKgData.drop 1537,1,1⟩ (s54KgUops64.take 908).reverse =
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel 140 ⟨1784,vmKgData.drop 1784,2,3⟩ (s54KgUops64.take 1070).reverse:=by
 exact (Eq.refl _)
private theorem kgDecodeLast :
    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo 370 140 ⟨1784,vmKgData.drop 1784,2,3⟩ (s54KgUops64.take 1070).reverse=some s54KgUops64:=by decide +kernel
theorem vmDecodeKg_eq:vmDecodeKg=some s54KgUops64 :=
 (kgDecodePart0 1070).trans <|
 (kgDecodePart1 930).trans <|
 (kgDecodePart2 790).trans <|
 (kgDecodePart3 650).trans <|
 (kgDecodePart4 510).trans <|
 (kgDecodePart5 370).trans <|

 kgDecodeLast
def uopOp (u:BitVec 64):Nat:=(u.extractLsb' 0 8).toNat
def uopBase (u:BitVec 64):Nat:=uopOp u - uopOp u % 2
def uopUseImm (u:BitVec 64):Bool:=decide (uopOp u % 2=1)
def uopRd8 (u:BitVec 64):Nat:=(u.extractLsb' 8 8).toNat
def uopRs1_8 (u:BitVec 64):Nat:=(u.extractLsb' 16 8).toNat
def uopRs2_8 (u:BitVec 64):Nat:=(u.extractLsb' 24 8).toNat
def uopImm (u:BitVec 64):Word:=(u.extractLsb' 32 32).signExtend 64
def uopBinOp:Nat -> Option BinOp
 | 28 => some .add | 44 => some .sub | 56 => some .sll | 68 => some .srl
 | 80 => some .or | 96 => some .and | 148 => some .sltu | 160 => some .mul
 | 116 => some .mulhu | 124 => some .divu | 132 => some .remu
 | _ => none
def uopLoadKind:Nat -> Option LoadKind
 | 52 => some .d | 64 => some .wu | 76 => some .hu | _ => none
def uopStoreKind:Nat -> Option StoreKind
 | 140 => some .d | 144 => some .w | _ => none
def uopCmpOp:Nat -> Option CmpOp
 | 88 => some .geu | 92 => some .eq | 36 => some .ne | 40 => some .ltu | _ => none
def uopCommutative:BinOp -> Bool
 | .add | .or | .and | .xor | .mul | .mulhu => true
 | _ => false
def guestPC (idx:Nat):Word:=W64 (4096+4*idx)
abbrev jumpOrigin:Word:=0x2000#64
def vmSlot:Reg -> Nat
 | .x0 => 0
 | .x1 => 12
 | .x2 => 19
 | .x3 => 15
 | .x4 => 23
 | .x5 => 24
 | .x6 => 25
 | .x7 => 26
 | .x8 => 4
 | .x9 => 17
 | .x10 => 27
 | .x11 => 28
 | .x12 => 29
 | .x13 => 30
 | .x14 => 5
 | .x15 => 6
 | .x16 => 7
 | .x17 => 8
 | .x18 => 16
 | .x19 => 13
 | .x20 => 22
 | .x21 => 18
 | .x22 => 10
 | .x23 => 14
 | .x24 => 9
 | .x25 => 11
 | .x26 => 21
 | .x27 => 20
 | .x28 => 1
 | .x29 => 2
 | .x30 => 3
 | .x31 => 31
def uopMatchesMicro (idx:Nat) (u:BitVec 64) (m:Micro):Bool :=
 let base:=uopBase u
 let useImm:=uopUseImm u
 let rd8:=uopRd8 u
 let rs1_8:=uopRs1_8 u
 let rs2_8:=uopRs2_8 u
 let imm:=uopImm u
 match m with
 | .alu rd op (.reg a) (.reg b) =>
  uopBinOp base == some op && !useImm && rd8 == 8*vmSlot rd &&
   ((rs1_8 == 8*vmSlot a && rs2_8 == 8*vmSlot b) ||
    (uopCommutative op && rs1_8 == 8*vmSlot b && rs2_8 == 8*vmSlot a))
 | .alu rd op (.reg a) (.imm v) =>
  uopBinOp base == some op && useImm && rd8 == 8*vmSlot rd &&
   rs1_8 == 8*vmSlot a && rs2_8 == 0 && imm == v
 | .alu rd .add (.imm v) (.imm v0) =>
  v0 == 0#64 && base == 28 && useImm && rd8 == 8*vmSlot rd &&
   rs1_8 == 0 && rs2_8 == 0 && imm == v
 | .load k rd rs off =>
  uopLoadKind base == some k && !useImm && rd8 == 8*vmSlot rd &&
   rs1_8 == 8*vmSlot rs && rs2_8 == 0 && imm == off
 | .store k rs1 rs2 off =>
  uopStoreKind base == some k && !useImm && rd8 == 0 &&
   rs1_8 == 8*vmSlot rs1 && rs2_8 == 8*vmSlot rs2 && imm == off
 | .branch op rs1 rs2 off =>
  uopCmpOp base == some op && !useImm && rd8 == 0 &&
   rs1_8 == 8*vmSlot rs1 && rs2_8 == 8*vmSlot rs2 && imm+4#64 == off
 | .jal rd off =>
   !useImm && rd8 == 8*vmSlot rd && rs1_8 == 0 && rs2_8 == 0 &&
    ((base == 8 && rd == .x0 && imm+4#64 == off) ||
     (base == 0 && jumpOrigin+imm == guestPC idx+off))
 | .jalr rd rs off =>
  rd == .x0 && base == 156 && !useImm && rd8 == 8*vmSlot rd &&
   rs1_8 == 8*vmSlot rs && rs2_8 == 0 && imm == off
 | _ => false
def uopOk (idx:Nat) (u:BitVec 64) (w:BitVec 32):Bool :=
 match decodeInstruction w with
 | some (.base .ECALL) =>
  uopOp u == 104 && uopRd8 u == 0 && uopRs1_8 u == 8*vmSlot .x10 && uopRs2_8 u == 8*vmSlot .x11 && uopImm u == 0#64
 | some i =>
  match classify i with
  | some m => uopMatchesMicro idx u m
  | none => false
 | none => false
section
open ShrincsGolfCandidate.S2795.Machine.Base OracleComp OracleSpec
set_option maxRecDepth 16000
namespace Cert
local notation "St" => MachineState
inductive F where
 | reg (r:Reg) (v:Word)
 | mem (o v:Word)
 deriving DecidableEq

def lo (o:Word) := if o == 40 then 0 else if o == 120 then 0x1060 else VM_HI

def Holds (s:St):F → Prop
 | .reg r v => s.getReg r = v
 | .mem o v => lo o ≤ (s.getReg .x2+o).toNat ∧ s.getMem (s.getReg .x2+o)=v

def All (s:St) (l:List F) := ∀ z ∈ l, Holds s z

def okReg (l:List F) (d:Reg) (value:Word → Bool):F → Bool
 | .reg r v => if d == r then d != .x0 && value v else l.contains (.reg r v)
 | .mem o v => d != .x2 && l.contains (.mem o v)

theorem regRule {s:St} {l k:List F} {d:Reg} {value:Word → Bool}
 (h:All s l) (a:k.all (okReg l d value)=true)
 (x p:Word) (hx:∀ v, value v=true → x=v) :
 All ((s.setReg d x).setPC p) k := by
 intro z hz
 have t:=List.all_eq_true.mp a z hz
 cases z with
 | reg r v =>
   simp only [okReg,beq_iff_eq,Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem] at t
   simp only [Holds,MachineState.getReg_setPC]
   split at t <;> simp only [Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem] at t
   · subst r
     rw [MachineState.getReg_setReg_eq t.1,hx _ t.2]
   · rw [MachineState.getReg_setReg_ne _ _ _ _ ‹d ≠ r›]
     exact h _ t
 | mem o v =>
   simp only [okReg,Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem] at t
   simp only [Holds,MachineState.getReg_setPC,MachineState.getMem_setPC,
    MachineState.getMem_setReg,MachineState.getReg_setReg_ne _ _ _ _ t.1]
   exact h _ t.2

def okStore (l:List F) (k:StoreKind) (a b:Reg) (i:Word):F → Bool
 | .reg r v => l.contains (.reg r v)
 | .mem o v =>
   if a == .x2 then
    k == .d && (if i == o then
      (o == 40 || watch (.store k a b i)) && l.contains (.reg b v)
     else l.contains (.mem o v))
   else watch (.store k a b i) &&
     decide ((if a == .x3 then 0x1060 else VM_LO) ≤ lo o) && l.contains (.mem o v)

theorem storeRule {s:St} {l t:List F} {k:StoreKind} {a b:Reg} {i:Word}
 (h:All s l) (g:watch (.store k a b i)=true → limit s (.store k a b i))
 (c:t.all (okStore l k a b i)=true) (p:Word) :
 All ((k.write s (s.getReg a+i) (s.getReg b)).setPC p) t := by
 intro z hz
 have e:=List.all_eq_true.mp c z hz
 have eq:∀ r, (k.write s (s.getReg a+i) (s.getReg b)).getReg r=s.getReg r := by
  intro r;cases k <;> rfl
 cases z with
 | reg r v =>
   simp only [okStore,List.contains_iff_mem] at e
   simp only [Holds,MachineState.getReg_setPC,eq]
   exact h _ e
 | mem o v =>
   simp only [okStore,beq_iff_eq,Bool.and_eq_true,Bool.or_eq_true,
    List.contains_iff_mem,decide_eq_true_eq] at e
   simp only [Holds,MachineState.getReg_setPC,eq,MachineState.getMem_setPC]
   split at e <;> simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,decide_eq_true_eq] at e
   · subst a
     obtain ⟨rfl,e⟩:=e
     simp only [StoreKind.write]
     split at e <;> simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at e
     · subst i
       refine ⟨?_,MachineState.getMem_setMem_eq.trans (h _ e.2)⟩
       rcases e.1 with rfl|hc
       · exact Nat.zero_le _
       have lim:=g hc
       simp only [limit,beq_self_eq_true,↓reduceIte] at lim
       unfold lo
       split
       · exact Nat.zero_le _
       · exact lim
     · have ne:s.getReg .x2 + o ≠ s.getReg .x2 + i := by
        intro he
        exact ‹i ≠ o› (add_left_cancel he.symm)
       rw [MachineState.getMem_setMem_ne ne]
       exact h _ e
   · have lim:=g e.1.1
     simp only [limit,beq_iff_eq,if_neg ‹a ≠ .x2›] at lim
     have old:=h _ e.2
     simp only [Holds] at old
     have lt:=(lim.trans_le e.1.2).trans_le old.1
     have ne:s.getReg .x2+o ≠ s.getReg a+i := by
       intro he;rw [he] at lt;exact Nat.lt_irrefl _ lt
     have na:s.getReg .x2+o ≠ alignToDword (s.getReg a+i) := by
       intro he;rw [he] at lt
       exact Nat.not_lt_of_ge (by simp only [alignToDword,BitVec.toNat_and];exact Nat.and_le_left) lt
     refine ⟨old.1,?_⟩
     cases k <;> simp only [StoreKind.write,MachineState.setWord32,MachineState.setHalfword,
       MachineState.setByte,MachineState.getMem_setMem_ne ne,MachineState.getMem_setMem_ne na,old.2]

def okHash (p:Word):F → Bool
 | .reg .. => true
 | .mem o _ => p == 0x1fdc#64 && decide (0x1060 ≤ lo o)

theorem hashRule {s:St} {l:List F} (g:HG s)
 (e:l.all (okHash s.pc)=true) (h:All s l) (v:BitVec 256) :
 All (writeHash s v) l := by
 intro z hz
 have u:=List.all_eq_true.mp e z hz
 have b:=h z hz
 cases z with
 | reg => exact b
 | mem o x =>
  simp only [okHash,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at u
  simp only [Holds] at b
  let a:=s.getReg .x2+o
  have ne:∀ y:Word, y.toNat < 0x1060 → a ≠ y := by
    intro y hy he
    have hl:0x1060 ≤ a.toNat := u.2.trans b.1
    exact Nat.not_le_of_lt hy (he ▸ hl)
  refine ⟨b.1,?_⟩
  change (writeHash s v).getMem a=x
  unfold writeHash
  rw [g.2 u.1]
  simp only [MachineState.getMem_setPC,MachineState.writeWords]
  repeat rw [MachineState.getMem_setMem_ne (ne _ (by decide))]
  exact b.2

def pc (i:Nat) := BitVec.ofNat 64 (4096+4*i)

def frame (i j:Nat):F :=
 if 144 ≤ i && i ≤ 191 then .mem 40 (pc j)
 else if (970 ≤ i && i ≤ 978) || (1052 ≤ i && i ≤ 1053) ||
         (1076 ≤ i && i ≤ 1077) then .mem 120 (pc j)
 else if (1164 ≤ i && i ≤ 1177) || (1180 ≤ i && i ≤ 1208) then .mem 136 (pc j)
 else .reg (if 934 ≤ i && i ≤ 947 then .x7 else .x1) (pc j)

def facts:Nat → Nat → List F
 | 0,_ => []
 | n+1,k => if k < 2048 then [] else frame (k%2048) (k/2048%2048) :: facts n (k/2048)

def fs (k:Nat) := facts 3 k
def loc (k:Nat) := pc (k%2048)
def target (p:Word) := (p.toNat-4096)/4
def old (l:List F) := fun z => l.contains z

def stepOK (k:Nat) (next:Nat → Bool) (m:Micro) :=
 let l:=fs k
 let p:=loc k
 let jump := fun (q:Word) (stack:Nat) (ok:F → Bool) =>
   let j:=2048*stack+target q
   loc j == q && (fs j).all ok && next j
 match m with
 | .alu d .. => jump (p+4) (k/2048) (okReg l d (fun _ => false))
 | .load kind d a o => jump (p+4) (k/2048)
     (okReg l d (fun v => kind == LoadKind.d && a == Reg.x2 && l.contains (.mem o v)))
 | .store kind a b o => jump (p+4) (k/2048) (okStore l kind a b o)
 | .branch _ _ _ o => jump (p+o) (k/2048) (old l) && jump (p+4) (k/2048) (old l)
 | .jal d o => jump (p+o) (if d == Reg.x0 then k/2048 else k+1) (okReg l d (fun v => p+4 == v))
 | .jalr d a o =>
    d == Reg.x0 && o == 0 && l.contains (.reg a (loc (k/2048))) &&
    (loc (k/2048) &&& ~~~1#64) == loc (k/2048) &&
    (fs (k/2048)).all (old l) && next (k/2048)

theorem ctrl {s t:St} {k:Nat} {m:Micro} {next}
 (hp:s.pc=loc k) (h:All s (fs k)) (e:stepOK k next m=true)
 (g:watch m=true → limit s m) (b:m.exec s=some t) :
 ∃ j,next j=true ∧ t.pc=loc j ∧ All t (fs j) := by
 have copy:∀ {q j}, (fs j).all (old (fs k))=true → All (s.setPC q) (fs j) := by
   intro q j a z hz
   have b:=h z (List.contains_iff_mem.mp (List.all_eq_true.mp a z hz))
   cases z <;> exact b
 cases m <;> simp only [stepOK,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at e <;>
   simp only [Micro.exec,hp] at b
 · cases b
   exact ⟨_,e.2,e.1.1.symm,regRule h e.1.2 _ _ (by simp)⟩
 · split at b <;> cases b
   refine ⟨_,e.2,e.1.1.symm,regRule h e.1.2 _ _ ?_⟩
   intro v r
   simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at r
   obtain ⟨⟨rfl,rfl⟩,r⟩:=r
   exact (show _ ∧ _ from h _ r).2
 · split at b <;> cases b
   exact ⟨_,e.2,e.1.1.symm,storeRule h g e.1.2 _⟩
 · cases b
   split
   · exact ⟨_,e.1.2,e.1.1.1.symm,copy e.1.1.2⟩
   · exact ⟨_,e.2.2,e.2.1.1.symm,copy e.2.1.2⟩
 · cases b
   exact ⟨_,e.2,e.1.1.symm,regRule h e.1.2 _ _ (fun _ a => eq_of_beq a)⟩
 · obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,ha⟩,he⟩,hf⟩,hn⟩:=e
   cases b
   have z:s.getReg _ = _ := h _ ha
   rw [z,add_zero,he]
   exact ⟨_,hn,rfl,copy hf⟩

abbrev Map := List (Reg × Reg)

def atR (l:Map) (a b:Reg) := l.contains (a,b)

def put (l:Map) (a b:Reg) :=
 if a == .x0 then l else (a,b)::l.filter (fun z => a != z.1 && b != z.2)

def src (l:Map):Src → Src → Bool
 | .reg a,.reg b => atR l a b
 | .imm a,.imm b => a == b
 | _,_ => false

def pairOK (l:Map) (f:Map → Bool):Micro → Micro → Bool
 | .alu d o a b,.alu p z x y =>
   o == z && ((d == Reg.x0) == (p == Reg.x0)) &&
   ((src l a x && src l b y) || (uopCommutative o && src l a y && src l b x)) && f (put l d p)
 | .load k d r i,.load t p q j =>
   k == t && i == j && ((d == Reg.x0) == (p == Reg.x0)) && atR l r q && f (put l d p)
 | .store k a b i,.store t x y j =>
   k == t && i == j && atR l a x && atR l b y && f l
 | .branch o a b i,.branch z x y j =>
   o == z && i == j && ((atR l a x && atR l b y) ||
     (o == CmpOp.ne && atR l a y && atR l b x)) && f l
 | .jal d i,.jal p j => i == j && ((d == Reg.x0) == (p == Reg.x0)) && f (put l d p)
 | .jalr d a i,.jalr p x j =>
   i == j && ((d == Reg.x0) == (p == Reg.x0)) && atR l a x && f (put l d p)
 | _,_ => false
local notation "MapR" => Reg → Reg → Prop

def EqR (L:MapR) (s u:St) :=
 u.pc=s.pc ∧
 u.mem=s.mem ∧
 ∀ r p,L r p → u.getReg p=s.getReg r

def Pass (L K:MapR) (d p:Reg) :=
 ∀ r q,K r q →
  (d≠r ∧ p≠q ∧ L r q) ∨
  (r=d ∧ q=p ∧ d≠.x0 ∧ p≠.x0) ∨ (d=.x0 ∧ p=.x0 ∧ L r q)
variable {s u t:St} {L K:MapR}

theorem wr (e:EqR L s u) {d p}
 (h:Pass L K d p) (v pc:Word) :
 EqR K ((s.setReg d v).setPC pc)
       ((u.setReg p v).setPC pc) := by
 refine ⟨rfl,?_,?_⟩
 · funext a
   change ((u.setReg p v).getMem a)=
          ((s.setReg d v).getMem a)
   simp [MachineState.getMem_setReg]
   exact congrFun e.2.1 a
 intro r q hq
 rw [MachineState.getReg_setPC,
     MachineState.getReg_setPC]
 rcases h r q hq with
  ⟨a,b,c⟩ | ⟨rfl,rfl,a,b⟩ | ⟨rfl,rfl,c⟩
 · rw [MachineState.getReg_setReg_ne _ _ _ _ b,
       MachineState.getReg_setReg_ne _ _ _ _ a]
   exact e.2.2 _ _ c
 · rw [MachineState.getReg_setReg_eq b,
       MachineState.getReg_setReg_eq a]
 · exact e.2.2 _ _ c
def Pair (L K:MapR) (s u:St) :
 Micro → Micro → Prop
 | .alu d o a b,.alu p z x y =>
  Pass L K d p ∧
  z.eval (x.eval u) (y.eval u)=
  o.eval (a.eval s) (b.eval s)
 | .load k d r i,.load l p q j =>
  Pass L K d p ∧ l=k ∧
  u.getReg q+j=s.getReg r+i
 | .store k a b i,.store l x y j =>
  K=L ∧ l=k ∧
  u.getReg x+j=s.getReg a+i ∧
  u.getReg y=s.getReg b
 | .branch o a b i,.branch z x y j =>
  K=L ∧ j=i ∧
  z.eval (u.getReg x) (u.getReg y)=
  o.eval (s.getReg a) (s.getReg b)
 | .jal d i,.jal p j =>
  Pass L K d p ∧ j=i
 | .jalr d r i,.jalr p q j =>
  Pass L K d p ∧
  u.getReg q+j=s.getReg r+i
 | _,_ => False
theorem step_sim (e:EqR L s u) {a b:Micro}
 (h:Pair L K s u a b)
 (f:a.exec s=some t) (z:a.safe s) :
 b.safe u ∧ ∃ v,b.exec u=some v ∧ EqR K t v := by
 have pc:=e.1
 have mem:=e.2.1
 cases a <;> cases b <;>
  simp only [Pair] at h <;> try contradiction
 · rw [Micro.exec,Option.some.injEq] at f
   subst t
   rw [Micro.exec,h.2,pc]
   exact ⟨trivial,_,rfl,wr e h.1 _ _⟩
 · obtain ⟨d,rfl,y⟩:=h
   simp only [Micro.exec,Micro.safe,y,pc] at f z ⊢
   split at f <;>
    simp_all only [↓reduceIte,Option.some.injEq,
     reduceCtorEq]
   have rd:∀ (k:LoadKind) a,
       k.read u a=k.read s a := by
    intro k a
    cases u;cases s
    simp only at mem
    subst mem
    cases k <;> rfl
   subst t
   rw [rd]
   exact ⟨trivial,_,rfl,wr e d _ _⟩
 · obtain ⟨rfl,rfl,y,w⟩:=h
   simp only [Micro.exec,Micro.safe,y,w,pc] at f z ⊢
   split at f <;>
    simp_all only [↓reduceIte,Option.some.injEq,
     reduceCtorEq]
   subst t
   refine ⟨trivial,_,rfl,rfl,?_,?_⟩
   · cases u;cases s
     simp only at mem
     subst mem
     cases ‹StoreKind› <;> rfl
   · intro r q hq
     cases ‹StoreKind› <;> exact e.2.2 r q hq
 · obtain ⟨rfl,rfl,y⟩:=h
   rw [Micro.exec,Option.some.injEq] at f
   subst t
   rw [Micro.exec,y,pc]
   exact ⟨trivial,_,rfl,rfl,mem,e.2.2⟩
 all_goals
   rw [Micro.exec,Option.some.injEq] at f
   subst t
   rw [Micro.exec,h.2,pc]
   exact ⟨trivial,_,rfl,wr e h.1 _ _⟩

theorem ecall_sim
 {s u:MachineState} {L:Reg → Reg → Prop}
 (h:EqR L s u)
 (a:L .x5 .x5)
 (b:L .x10 .x10)
 (c:L .x11 .x11)
 (d:L .x12 .x12) :
 u.getReg .x5=s.getReg .x5 ∧
 u.getReg .x10=s.getReg .x10 ∧
 hashArgumentsValid u=hashArgumentsValid s ∧
 (SafeHash u ↔ SafeHash s) ∧
 hashInput u=hashInput s ∧
 ∀ y,EqR L (writeHash s y) (writeHash u y) := by
 have x:=h.2.2 _ _ b
 have z:=h.2.2 _ _ c
 have w:=h.2.2 _ _ d
 have m:=h.2.1
 refine ⟨h.2.2 _ _ a,x,?_,?_,?_,?_⟩
 · simp only [hashArgumentsValid,x,z,w]
 · simp only [SafeHash,x,z,w]
 · unfold hashInput
   rw [z,x]
   have hm:∀ a,u.getMem a=s.getMem a :=
    congrFun m
   simp only [readBuffer,MachineState.getByte,hm]
 intro y
 unfold writeHash
 rw [w,h.1]
 refine ⟨rfl,?_,h.2.2⟩
 simp only [MachineState.setPC,MachineState.writeWords,
  MachineState.setMem,m]
theorem step_instr
 {s u t:MachineState}
 {L K:Reg → Reg → Prop}
 {i j:Instruction} {a b:Micro}
 (e:EqR L s u)
 (h:Pair L K s u a b)
 (ha:classify i=some a)
 (hb:classify j=some b)
 (cy:instructionCycles j=instructionCycles i)
 (f:ordinaryStep s i=some t)
 (z:SafeInstr s i) :
 ∃ v,ordinaryStep u j=some v ∧
  SafeInstr u j ∧
  instructionCycles j=instructionCycles i ∧
  EqR K t v := by
 have sa:a.safe s := by
  cases i with
  | base l =>
   cases l <;>
    simp only [classify,Option.some.injEq,
     reduceCtorEq] at ha <;>
    subst ha <;> trivial
  | word _ _ _ _ =>
   simp only [classify,Option.some.injEq] at ha
   subst ha
   trivial
  | sraiw _ _ _ =>
   simp only [classify,Option.some.injEq] at ha
   subst ha
   trivial
 rw [classify_sound ha] at f
 obtain ⟨sb,v,g,r⟩:=step_sim e h f sa
 exact ⟨v,(classify_sound hb u).trans g,
  classify_safe hb sb,cy,r⟩
def rel (l:Map):Reg → Reg → Prop := fun a b => (a,b) ∈ l

theorem pass {l:Map} {a b:Reg} (h:(a == Reg.x0) = (b == Reg.x0)) :
 Pass (rel l) (rel (put l a b)) a b := by
 by_cases z:a=.x0
 · subst a
   have y:b=.x0 := eq_of_beq h.symm
   subst b
   exact fun _ _ e => Or.inr (Or.inr ⟨rfl,rfl,e⟩)
 have y:b ≠ .x0 := by intro e;subst b;exact z (eq_of_beq h)
 intro r q t
 simp only [rel,put,beq_iff_eq,if_neg z,List.mem_cons,List.mem_filter,
  Bool.and_eq_true,bne_iff_ne,Prod.mk.injEq] at t
 rcases t with ⟨rfl,rfl⟩|⟨e,x,w⟩
 · exact Or.inr (Or.inl ⟨rfl,rfl,z,y⟩)
 · exact Or.inl ⟨x,w,e⟩

theorem srcEq {l:Map} {s u:St} (e:EqR (rel l) s u)
 {a b:Src} (h:src l a b=true):b.eval u=a.eval s := by
 cases a <;> cases b <;> simp only [src,atR,List.contains_iff_mem,beq_iff_eq,Src.eval] at h ⊢ <;>
   first | contradiction | exact e.2.2 _ _ h | exact h.symm

theorem commute {o:BinOp} (h:uopCommutative o=true) (x y:Word) :
 o.eval x y=o.eval y x := by
 cases o <;> simp [uopCommutative] at h <;>
  simp [BinOp.eval,rv64_mulhu,BitVec.add_comm,BitVec.and_comm,BitVec.or_comm,BitVec.xor_comm,BitVec.mul_comm]

theorem pairRule {l:Map} {s u:St} (e:EqR (rel l) s u)
 {m n:Micro} {f} (h:pairOK l f m n=true) :
 ∃ t, f t=true ∧ Pair (rel l) (rel t) s u m n := by
 cases m <;> cases n <;> simp only [pairOK,Bool.and_eq_true,Bool.or_eq_true,
   beq_iff_eq,atR,List.contains_iff_mem] at h <;> try contradiction
 · obtain ⟨⟨⟨rfl,d⟩,a⟩,t⟩:=h
   refine ⟨_,t,pass d,?_⟩
   rcases a with ⟨x,y⟩|⟨⟨c,y⟩,x⟩
   · rw [srcEq e x,srcEq e y]
   · rw [srcEq e x,srcEq e y,commute c]
 · obtain ⟨⟨⟨⟨rfl,rfl⟩,d⟩,a⟩,t⟩:=h
   exact ⟨_,t,pass d,rfl,congrArg (· + _) (e.2.2 _ _ a)⟩
 · obtain ⟨⟨⟨⟨rfl,rfl⟩,a⟩,b⟩,t⟩:=h
   exact ⟨_,t,rfl,rfl,congrArg (· + _) (e.2.2 _ _ a),e.2.2 _ _ b⟩
 · obtain ⟨⟨⟨rfl,rfl⟩,a⟩,t⟩:=h
   refine ⟨_,t,rfl,rfl,?_⟩
   rcases a with ⟨x,y⟩|⟨⟨rfl,y⟩,x⟩
   · rw [e.2.2 _ _ x,e.2.2 _ _ y]
   · rw [e.2.2 _ _ x,e.2.2 _ _ y];simp [CmpOp.eval,bne_comm]
 · obtain ⟨⟨rfl,d⟩,t⟩:=h
   exact ⟨_,t,pass d,rfl⟩
 · obtain ⟨⟨⟨rfl,d⟩,a⟩,t⟩:=h
   exact ⟨_,t,pass d,congrArg (· + _) (e.2.2 _ _ a)⟩
variable {A B:Image} {R:St → St → Prop}

def OrdinarySim (A B:Image) (R:St → St → Prop) :=
 ∀ {s t u:St} {i},
 R s u →
 fetch A s=some i →
 ordinaryStep s i=some t →
 SafeInstr s i → Guard s i →
 ∃ j v,
  fetch B u=some j ∧
  ordinaryStep u j=some v ∧
  SafeInstr u j ∧ Guard u j ∧
  instructionCycles j=instructionCycles i ∧
  R t v

def HashSim (A B:Image) (R:St → St → Prop) :=
 ∀ {s u:St},
 R s u →
 fetch A s=some (.base .ECALL) →
 s.getReg .x5=0#64 →
 hashArgumentsValid s=true →
 SafeHash s → HG s →
 fetch B u=some (.base .ECALL) ∧
 u.getReg .x5=0#64 ∧
 hashArgumentsValid u=true ∧
 SafeHash u ∧ HG u ∧
 hashInput u=hashInput s ∧
 ∀ a,R (writeHash s a) (writeHash u a)
theorem steps_sim
 (f:OrdinarySim A B R)
 {s t:St} {k c}
 (h:SafeSteps A s k c t) :
 ∀ {u},R s u →
  ∃ v,SafeSteps B u k c v ∧ R t v := by
 induction h with
 | refl =>
  exact fun r => ⟨_,.refl _,r⟩
 | step hf hs hz hg _ ih =>
  intro u r
  obtain ⟨j,v,a,b,d,y,e,r'⟩:=f r hf hs hz hg
  obtain ⟨w,g,z⟩:=ih r'
  rw [← e]
  exact ⟨w,.step a b d y g,z⟩
theorem runs_sim
 (f:OrdinarySim A B R)
 (g:HashSim A B R)
 {s:St} {α:Type}
 {x:OracleComp HashSpec α}
 {m} {P:St → α → ExecCost → Prop}
 (h:SafeSimRun0 A s x m P) :
 ∀ {u},R s u →
 SafeSimRun0 B u x m
  (fun v a c => ∃ t,R t v ∧ P t a c) := by
 induction h with
 | of_steps_val a h =>
  intro u r
  obtain ⟨v,l,z⟩:=steps_sim f h r
  exact (SafeSimRun0.of_steps_val a l).conseq le_rfl
   fun _ _ _ ⟨e,p⟩ _ => ⟨_,e.symm ▸ z,rfl,p⟩
 | of_hash hf h5 hv hz hq hg =>
  intro u r
  obtain ⟨a,b,c,d,w,e,l⟩:=g r hf h5 hv hz hg
  exact (SafeSimRun0.of_hash a b c d (e.trans hq) w).conseq
   le_rfl fun _ y _ ⟨z,p⟩ _ =>
    ⟨_,z.symm ▸ l y,rfl,p⟩
 | @bind_var s α β x y n M m P Q _ hn hb _ ih ik =>
  intro u r
  refine SafeSimRun0.conseq
   (SafeSimRun0.bind_var
    (m₂:=fun _ _ c => M-c.steps)
    (P₂:=fun v a c w b d =>
     ∃ t z,R t v ∧ P t a c ∧
      R z w ∧ Q t a c z b d ∧
      d.steps ≤ m t a c)
    (ih r) hn (by intros;omega) ?_)
   le_rfl ?_
  · rintro v a c ⟨t,rt,p⟩ hc
    exact (ik t a c p hc rt).conseq
     (by have := hb t a c p hc;omega)
     fun _ _ _ ⟨z,rz,q⟩ hd =>
      ⟨t,z,rt,p,rz,q,hd⟩
  · rintro w b e
     ⟨v,a,c,d,_,hc,⟨t,z,_,p,rz,q,hd⟩,_,he⟩ _
    exact ⟨z,rz,t,a,c,d,p,hc,q,hd,he⟩
 | @ghost s α γ g0 y n P _ ih =>
  intro u r
  apply SafeSimRun0.conseq
   (SafeSimRun0.ghost
    (P:=fun v a c => ∃ t,R t v ∧ P t a c)
    g0
    ((ih r).conseq le_rfl
     fun _ _ _ ⟨t,z,p,o⟩ _ =>
      ⟨⟨t,z,p⟩,o⟩))
   le_rfl
  exact fun _ _ _ ⟨⟨t,z,p⟩,o⟩ _ =>
   ⟨t,z,p,o⟩
 | conseq _ hn hp ih =>
  intro u r
  exact (ih r).conseq hn
   fun _ _ _ ⟨t,z,p⟩ hc =>
    ⟨t,z,hp _ _ _ p hc⟩

def jt:Nat:=0x11200200401000040029002049420000010000000000000000001000000000800202000000000000000000800010010102080202080000202010002004080040001081028800024809010002000000000110080800080000000200000081000000000000000000000000000000000044100008080800000000020000000000000000000200000000000000008080002000000008081
def roots:List Nat:=[0x27300000000000,0x3fe188a3f17bfdee7300000000007,0x3fe1883c28fc5eff7bd073ac66730000000000f,0xf947b10826f7b9c8c484d69f29cd8c00000000031,0xf947b10826f7b9c8c484d6b21c61f29cd8c00000000043,0xf947b10826f7b9cde6312135ac61f29cd8c0000000004b,0x25ab09a3821043fcc6f7bbde737b885f29cd8c0000008c88d,0x5a12173d4996ac368a14ef79cdee2e235f29cd8c0004d85188d,0x5a12173d4996ac368a14ef79cdee2e235f29cd8c0004d85488d,0x5a12173d4996ac368a14ef79cdee2e235f29cd8c0004d85888d,0x5a12173d4996ac368a14ef79cdee2e235f29cd8c0004d85b88d,0x5a12173d4996ac368a14ef79cdee2e235f29cd8c0004d85f88d,0x526c368a14ef79cdee2e235f29cd8c0005205188d,0x526c368a14ef79cdee2e235f29cd8c0005205488d,0x526c368a14ef79cdee2e235f29cd8c0005205888d,0x526c368a14ef79cdee2e235f29cd8c0005205b88d,0x526c368a14ef79cdee2e235f29cd8c0005205f88d,0x5a12173d4996ac368a14ef79cdee2e235f29cd8c0000009d8dd,0x823bde737b88743c97187ca7300000000107,0xb09a3822217ca730000000010f,0x25ab09a3820ff31bdeef79cdee217ca7300000000117,0x2c368a148b88d7ca7300000000128,0x168485cf526c368a148b88d7ca730000000012e,0x168485cf5265ab0da2853bde737b8b88d7ca7300000000132,0x591c77ca73000000001bc,0x29f5912671e487ca73000000001c3,0x16471fb9e637b7ca73000000001dd,0x6210439a7d64499c7923c5ef79cdef58c69f29cd8c000000e51ff,0x29f5912671e48f17bde737bc69f29cd8c000000e520f,0x29f5912671e4846bc5ef79cdedf29cd8c000000e5217,0x7910821a7d64499c79211a3a4bef17bde7354c61f29cd8c000000e5220,0x1e4420869f5912671e48468e92fbc5ef79cdef54c61f29cd8c000000e5224,0x5912272954932cb6c6108fc817ca730000000024d,0x164489ca5524cb2db1843bae737b8fc817ca730000000025c,0x28e72954932cb6c6108fc817ca7300000000264,0x28e72954932cb6c6108fc817ca7300000000267,0x932cb6c6107ca730000000026f,0xa3a4cb2db18423f205f200000000272,0xa3a4cb2db18423f205f200000000275,0xa3a4cb2db18423f205f200000000287,0x72954932cb6c6107ca730000000028b,0x72954932cb6c6108fc817ca730000000028d,0x5912272954932cb6c6108fc817ca7300000000294,0x2ad591ca5524cb2db18423f207197ca730000000029b,0x1ca5524cb2db18439c8fc817ca73000000002a0,0x489ca5524cb2db18439cd923f2075ace3197ca73000000002b2,0x164489ca5524cb2db18439c8fc817ca73000000002bf,0x164489ca5524cb2db18439c8fc81ce3197ca73000000002c6,0x3f818d64489ca5524cb2db18439c8fc81cfb1b7ca73000000002d1,0x28fab564489ca5524cb2db18439c8fc817ca73000000002e0,0x3fba3ead5912272954932cb6c610e737a8fc817ca73000000002e9,0x28fab564489ca5524cb2db18439c8fc817ca73000000002f1,0xa3ead5912272954932cb6c610e723f207387ca7300000000307,0x28fab564489ca5524cb2db18439c8fc817ca730000000030d,0xab56472954932cb6c6108fc817ca7300000000315,0xfeead72954932cb6c610f7a3f207597ca730000000031f,0xfeead72954932cb6c61031bde8fc81ce7187ca7300000000325,0xfedca5524cb2db1840c628bdeea79c8fc817ca730000000032c,0xfedca5524cb2db1840c628bdeea79c8fc817ca7300000000334,0xa3e4cb2db18439c8fc817ca7300000000340,0x24c6c5f200000000353,0x2ebd9ef79c0000000039d,0x5912272954932cb6c6108fc81c61f29cd88000001263a5,0x164489ca5524cb2db18439c8fc81c61f29cd88000001523a5,0xa3ead5912272954932cb6c610e723f2075ac61f29cd880000017a3a5,0x28fab564489ca5524cb2db18439c8fc81c61f29cd88000001883a5,0x6372954932cb6c610318a2f7b648fc81d21f29cd9d4bf292043b3,0x18dca5524cb2db1840c628bdee73648fc81d21f29cd9d575292043b3,0x63a3ead5912272954932cb6c610e723f207487ca7300000175bb3,0xfec6372954932cb6c610318a2f7ba9e73648fc81d21f29cd9d000cd2043b3,0x5912272954932cb6c610de63f205f29cd880000012e3d8,0x5912272954932cb6c610de63f205f29cd880000014b3d8,0xfee8fab564489ca5524cb2db1840a6f7b9c8fc81c65f29cd8800000171c24,0xfee8fab564489ca5524cb2db1840a6f7b9c8fc81c65f29cd8800000187c24,0xa39ca5524cb2db1843deee785df23f2073bc61f29cd8800000135c3d,0xab5ca5524cb2db1843deee785df23f2073bc61f29cd880000018b43d,0xa39ca5524cb2db1840a6ee785df23f205f29cd8800000135c42,0xab5ca5524cb2db1840a6ee785df23f205f29cd880000018b442,0x28e72954932cb6c61029bb9e177c8fc81c0df29cd8800000135c44,0x2ad72954932cb6c61029bb9e177c8fc81c0df29cd880000018b444,0xa39ca5524cb2db1840d829bb9e177c8fc81c0df29cd8800000135c47,0xab5ca5524cb2db1840d829bb9e177c8fc81c0df29cd880000018b447,0x28e72954932cb6c6103e8d829bb9e177c8fc81c0df29cd8800000135c4a,0x2ad72954932cb6c6103e8d829bb9e177c8fc81c0df29cd880000018b44a,0x3ea39ca5524cb2db1840e933ca6f1fb9e177c8fc81d633dc0df29cd8800000135c51,0x3eab5ca5524cb2db1840e933ca6f1fb9e177c8fc81d633dc0df29cd880000018b451,0x16c3ea39ca5524cb2db1840e933ca6f1fb9e177c8fc81d633dc0df29cd8800000135c5c,0x16c3eab5ca5524cb2db1840e933ca6f1fb9e177c8fc81d633dc0df29cd880000018b45c,0x1883ea39ca5524cb2db1840e933ca6f1fb9e177c8fc81d633dc0df29cd8800000135c5f,0x1883eab5ca5524cb2db1840e933ca6f1fb9e177c8fc81d633dc0df29cd880000018b45f,0x3ea39ca5524cb2db1840e933ca6f1fb9e177c8fc81d633dc0df29cd8800000135c61,0x3eab5ca5524cb2db1840e933ca6f1fb9e177c8fc81d633dc0df29cd880000018b461,0xfea8e72954932cb6c610463bbdf23f205f29cd8800000135c6e,0x3faab5ca5524cb2db1843bbdf23f205f29cd880000018b46e,0x28e72954932cb6c6104623f205f29cd8800000135c80,0xab5ca5524cb2db18423f205f29cd880000018b480,0x164489ca5524cb2db18439cde63f205f29cd880000012b48a,0x164489ca5524cb2db18439cde63f205f29cd880000015e48a,0x164489ca5524cb2db18439cdea3f207397ca730000012cc95,0x164489ca5524cb2db18439cdea3f207397ca730000015ec95,0x3fb72954932cb6c610f7b648fc817ca730000012fca1,0xfedca5524cb2db1843dee73648fc817ca730000015d4a1,0x18dca5524cb2db1840c68fc817ca730000012fca4,0x6372954932cb6c61031b9c8fc817ca730000015d4a4,0x6372954932cb6c61031a3f207197ca730000012fca8,0x18dca5524cb2db1840c6e723f207197ca730000015d4a8]
def packed:Nat:=0x806708813083000c3c83005c3c23007c3823006c342300130313008c3303006b0c3300541313fc04849300145413070133830002e28301e282b300f282b3006292b30284b303fff40293000304630014029300147313d89ff0ef0204b783020007130184bf830174746300000f93c71ff0ef06a1382308113423000080670881308308013603cc9ff0ef006c3c23014353030005031300029463000583130012f293008c3283cbdff0ef0861302300656333010593130811342300008067000305930005851300050313000298630012f293008c3283fff58593018c3583010c350300008067fbdff06f005f382301f2e2b3010f3283005eb82301f2e2b3010eb28300100893fc629ee3008f3303008eb283fe6294e3000f3303000eb2830085051300853f0300053e8304c57463030f9f9300100f93ff86061300c5063300000893f69ff06f00171713000285930005851300050293f8c2e2e3fade6ee3008e0e130083839301ee302300c0006f0083031301de3023011fe863008f3f83008eb88301f89e6301f8ea63000f3f83000eb8830303f06302f378630003bf0300033e83010508330003879300f503b3010586b30008029300558e33005503330006081300c8646300e788330006079300c7e46300e287b30000029308c77e6300800713fe62eae3008282930186869300d2b02300c503330005029310060c63003c96130058c5b7001465370000089307813083e15ff0ef06113c2300008067fcdff06f0002b283006282b300331313001722b701de302300e2feb301cf8e33003e1e130123de03007683b3032303b3fff2831302028c6340e0073300124fb7ff82b283006282b3003d9313001182b707813083e75ff0ef06113c230000806701c2b82300ae6e330102be0300e51533005682b3032e02b3fffe0e130000806700a32023000e166300a2a0230002ee03004302930015051301e3033300f30333006413330284b303e7dff3ef005682b3032502b300008067019c3023001c8c9300c2b82300b2b42300a2b023005682b3032c82b3006286b30004b303028282b30084b2830000806700000073040186130400059300018513000002930301b42302f1b02300d1bc2300c1b82300a1b02300008067000006130065e5b3038313130085d593008595930273733301063303008635830006350308700393000000730401861304000593000002930065302300b36333021c95930405330300b50533000705b700751513f9c4051300b4746320000593e00405130400006f07813083074000ef005505330304b283010415130085b8030005b783008536830005360306113c230000806701c585b300be85b3032585b300ae853303250533006e8eb30404b30303ce8eb300141e930484be0300008067006286b30004b303028282b30084b28300008067007282b3006e12b30784b3830684b30300038067003f1f1303df7f33006f0f3303df7f3303c3033303d373330082b3030002bf03020fde13020ede93020f9e93020f886300000f13000080670104b2830174746300d0029300000073000005130010029302e0342302d030230000071300000693000316630013031300e6f333006686b3006733330067073300f6b33300f686b3014787b3006787b30067333300670733007787b303570733035733b3035686b30356b333035787b3006787b30067333300670733011737b3011707330106b333010686b301863883010638030086370300063683000000730275342301863383027530230106338300753c23008633830075382300063383006530230073033301b59393000000730275342301863383027530230106338300753c2300863383007538230006338300653023007303330011d3930005330303577a3300d7073300169693010686b300f70733035878330356f6b30137d7930137571301053703250000ef0015151390050513400025370689b8030609b7830489b6830409b603c75ff06ffa028ee301655d830469bc23fffd831306b9bc23fff285930002e28301e282b31ac000ef00300e13003f1f1301ff7f33ffff8f930584bf8300053f031f0000effffd8513040d86630002ed831d8000ef00200e13d85418e300100293fc04849300145413fff40413d4028ce30014041300147293fe1ff06f348000effe0294e30162d283005682b3032502b3008585930005b50302c5f26300c58633003d1613001305b703000713fe537ce3008282930002b023006283330033931300f282b30384b783006412b30284b303fff383930184e3830184bf8301747863000e0a6300147e130000039300000f9328c000ef478000eff31ff06f01655d832b0000effffd8513005d0a6324c000ef434000ef00000713f95ff06f001d0d130062b023007282b3003d1393001302b7fffc83133d0000ef08013603318000ef00029a63fff28313066138230165d303300000ef0002b283005302b30012433700359293086130230065633301059313fff38593fffd8513065d02632bc000ef0603866307013383065138230002e28301e282b331c000ef001e0e1300141e132f0003ef000502930584bf830172f4630014129300000f93368000effffd85134e4000ef001007130c0d8a630002ed83358000ef00141e1300000d13fd9ff06ffff28293005e302301df3023000e3e8301cf8e33003e1e1301035e03ff8f0f13fe83031302028663007f0f33003c939300172f3700118fb700668333032c8333000c82933c0000effe536ce30083031300033023005302b300329293001183370002b283005b02b300641293019c3423f89ff06f4f0000ef73c000ef718000eff99ff06f788000ef040484930064043300141413fadff06f005c34230012829300756863000e0393000304630012f3130012d51305d2f46301c38eb302833e0300833383006b033300641313008c328304039a63018c3383065cf6633fc000ef000c3c83005b0c33005412931d80006fff9d6ae3001d0d130082829301a2b02300000d13001302b7019c3423ff5ff06f58c000ef4fc000ef015cf863000c3c83005b0c3300541293ff5ff06f04048493001414130144786300100413090104933240006ffa5462e3001a1293001404130262bc23012e53030062bc23010e5303005982b30064129301447e63000fb82300ffb42300efb023008e3783000e370301c68e3303238e33018fb38300598fb300541293510000ef04048493001d9d9301b4166300200d930020041309010493fc546ce3001a12930014041308089063724000ef0002bc83005b02b30054129304048493001d9d9301b4166300200d930020041306b9bc2304a9bc23fb9ff06f0f5000effffc8513674000ef5e4000ef0d5cf26300c0006f0cd000ef02640263001003130b1000effcdff06f0404849300540433001414130012f293008c328300039e63018c33830e5cfe6355c000ef05447063000c3c83005b0c330054129301c0006f020b0c130010041300110b37001a5b930084ba830004ba03000509b701800913f70101130001049300008067000f0613000e8593000e0513fa0812e3fff80813007686b3007f5f13006eeeb3039f1313007ede93007e9e9302ef7f3301063f0300863e8300063e030000007301d53c2301c538230065302300d3633301f36333028f1f93ff853303ffc888930008d503000886630001851301b593930870071304018613040005930000029302a0081300060f1300058e9300050e13000008930080006f005888b39a888893000048b7027282b30ac00393ff328293fc0e92e3fffe8e9304838393020e0e13002f5f1305f3b023628e3f8303f3bc23620e3f8303f3b823618e3f8303f3b423610e3f8301f3b023029f9f93003f7f9300100e93011c5f1388838393000043b711018e1304729c63013003930200006f00200e9300dc5f137f838393000033b70d018e1300729e63011003930400006f00700e93000c0f1360038393000033b700018e1300729e630a72ec6300d0039301c6d29315c0006ff65be0e319c00293001b8b93fec5e8e300858593008505130055b82301053283030586130465b02300c585b300070637007b959300736333028c1393100a831373018513013c5c13fc5de2e301600293001d8d93005c6c3301b612b360b33c2360a3382300518333004d9293074000ef0156e6b301cd9693018c8c93010cb603008cb583000cb503005aeab3010b929300003ab700000d936e01b4236e01b02300000c1300010cb700000b93dbdff06fdc1ff06fdc5ff06fdc9ff06fdcdff06fdd1ff06fdd5ff06fdd9ff06fdddff06fde1ff06fde5ff06fde9ff06fdedff06fdf1ff06fdf5ff06fdf9ff06fdfdff06fe01ff06fe05ff06fe09ff06fe0dff06fe11ff06fe15ff06fe19ff06fe1dff06fe21ff06fe25ff06fe29ff06fe2dff06fe31ff06fe35ff06fe39ff06fe3dff06fe41ff06fe45ff06fe49ff06fe4dff06fe51ff06fe55ff06fe59ff06fe5dff06fe61ff06fe65ff06fe69ff06fe6dff06fe71ff06fe75ff06fe79ff06fe7dff06fe81ff06fe85ff06fe89ff06fe8dff06fe91ff06fe95ff06fe99ff06fe9dff06fea1ff06fea5ff06fea9ff06feadff06feb1ff06feb5ff06feb9ff06febdff06fec1ff06fec5ff06fec9ff06fecdff06fed1ff06fed5ff06fed9ff06feddff06fee1ff06fee5ff06fee9ff06feedff06fef1ff06fef5ff06fef9ff06fefdff06ff01ff06ff05ff06ff09ff06ff0dff06ff11ff06ff15ff06ff19ff06ff1dff06ff21ff06ff25ff06ff29ff06ff2dff06ff31ff06ff35ff06ff39ff06ff3dff06ff41ff06ff45ff06ff49ff06ff4dff06ff51ff06ff55ff06ff59ff06ff5dff06ff61ff06ff65ff06ff69ff06ff6dff06ff80b14e3fffb0b1300060c9300058c1300050b93d1dff0ef000008132c8137832c013703000c8613000c0593000b85131e9a7463018a0a1300ca382300ba342300aa3023fd596ee3e21ff0ef010ab803008ab783000ab703fe0a8a93d65ff0ef000c8813000c0793000b871300000613000005930000051300098a930014041300000c9300000c13008b9bb300100b9320000b13000004131c048493000454b700010a3792098993000099b700006937fb49eee30209899300c9b82300b9b42300a9b023ff2af8e3ffca8a93011aa023d1dff0ef000ae703ffc48a9300000813000007930206969300100693000006130000059300000513920a0a1300009a37000069b7fe9668e30206061300730333000000730061b023000103b7000002930400059300018513000906134c048493000054b7000049370071bc23018033830071b823010033830001b423001303130000333700008067000080670000806700008067000080670000806700008067000080670000806700008067000080670000806700008067000080670000806700008067000080670000806700008067000080670000806700008067000080670000806700008067000080670000806740e60633000f0593000e051300e66863007707330010071300f763b3407f0f33007f37b30065b73340658f3340550e33005533b3fff30313039313130070031300128293ffe002b70066063301060633005303330055b2b3005585b300f5b33300f585b300e532b300e50533000080670301011302813083e85ff0ef01813683010136030081358300013503000608130005879300050713ea5ff0ef00000813000007930000071302b6969300100693ebdff0ef02013683010136030081358300013503000608130005879300050713eddff0ef00000813000007930000071302b6969300100693ef5ff0ef0000081300000793000007130066e6b302a813130167d693025130230152d293015292930062e2b30157931302b7529300513c230152d2930157129300c1382300b1342300a1302302113423fd010113000080670000061300000593000285130018889301e31a6300700f13039353130065833301e2b33301e502b3ffff0f1300200f3702060a6300560633007e56130055b2b3005585b3007305b303939393407e03b3005532b300a28533411505330158951303ee7e3303ee58b308700f13007e6e3303935393007e1e13010e0e3301ee0e3300f33f3300f3033301ee0e3300733f330073033301e3033300e2bf3300e282b301ee0e3302d60f3302d5be3302d583b302d5333302d502b32680006fd8038113f695ece30015859304038393401686b30253b823405682b300be92b328c0006fd8038113f695ece30015859304038393401686b30253b823405682b300be92b300ae0e330253bc2300ae0e33000e029301e586630253b02340ae02b300af153300b305330053bc2302428293024f12930007866300555793005f12b30263b4230032831301f5729301015503006f8fb30053b023406f82b300b313330063b423028303330063b823002101130001530300100f1300a004930010059300010eb7100000b720068693700036b7005b8e3700190fb703000413000011b7040383930053b423005002930053b02319c00293d661039300052023fa0712e3fff70713fc0396e3fff383930045051301d52023006e8eb303fe0eb301d3633301cf1eb30042d29300fe7e1301de0e3300f2fe93001e0e1302de7e3300000e13000603935c03031300003337004505130005202300210113000152830090071304800f9300008f370070069302a006139005051300004537
def alloc:Nat:=0x8806708813883000eb403005ebc23007eb823006eb42300130313008eb30301be8eb3005e1e93fc0f8f93001e5e13070133830002e28301e282b300f282b300a312b3028fb503fffe031300028463001e0313001e7293d89ff66f020fb78302000e93018fb503016e746300000513c71ff66f0681382309113423000880670881388308013383cc9ff8ef005ebc23014352830003831300029463000583130012f293008eb283cbdff66f08a1302300656533010595130911342300088067000285930005831300030293000298630012f293008eb283fff38593018eb383010eb30300088067fbdff06f006f382300736333010f3303006eb82300736333010eb30300100293fc641ee3008f3403008eb303fe6414e3000f3403000eb303008585930085bf030005be8304a5f4630303939300100393ff8505130065853300000293f69ff06f00179793000287130007059300058293f86f62e3fb06eee3008686930082829301d6b02300c0006f0086061300a6b02300746863008eb4030085338300839e630083ea63000eb403000533830382f063023678630002be830006350300b38c330002819300b282b300e3883300038f1301e706b300bf0633000303930063e463005783b3000302930062e46300ff02b300000f130867fe6300800793fea2eae3008282930186869300d2b023006585330005829310030c63003413130058c737001465b70000029307813883e15ff66f07113c2300088067fcdff06f0002b30301e282b30033929300172f370062b0230067f33300a282b3003292930122d28300d282b3032382b3fff3039302030c63407007b300124537ff82b303006282b300319313001182b707813883e75ff66f07113c23000600670072b8230063e3b30102b30301d413b300d282b3032382b3fff30393000600670083a023000316630082a0230002e303004382930014041301e383b3005783b300ee12b3028fb703e7dff8ef00d282b3032402b300060067008eb023001404130072b82300b2b42300a2b02300d282b3032402b3006286b3000fb30303c282b3008fb2830008806700000073040a861304000593000a851300000293030ab42302fab02300dabc2300cab823005ab02300088067000003930055e5b3038315930082d2930082929302df733301063f0300863283000635030870069300000073040a861304000593000002930065302300e36333021413130405370300658533000705b700731313f9ce0313005e746320000293e00e03130400006f07813883074008ef006282b3030fb283010e13130085b8030005b7830083b6830003b60307113c230006006700a585b300d585b3032585b300d383b3032303b3005686b3040fb28302a286b3001e1293048fb50300060067006286b3000fb30303c282b3008fb28300088067006282b300a292b3078fb303068fb50300088067003f1f13026f7f33005f0f33026f7f33027282b30262f2b30082b2830002bf030205539302035313020513130205086300000f1300088067010fb283016e746300d002930000007300000513001002930270342302603023000003930000031300029663001282930063f2b300a303330063b333006383b3006533330065053300d80333006686b30063b333006383b3005686b3021383b30270b2b30215053302a0b333021686b3006686b30063b333006383b300f3b6b3005783b3006533330065053301863783010633030086328300063503000000730275342301863383027530230106338300753c23008633830075382300063383006530230073033301b59393000000730275342301863383027530230106338300753c230086338300753823000633830065302300730333001ad393000533030218783300e388330013139300d8033300670733021878330216f6b30137d3130137571301053703250008ef0012929390028293400022b70684b8030604b7830484b6830404b603c75ff06ffa028ee30163d1830464bc23fff1831306b4bc23fff285930002e28301e282b31ac008ef00300293003f1f1300a2ff33fff50513058fb5030003b2831f00066ffff18313040186630002e1831d8008ef00200293d9c298e300100293fc0f8f93001e5e13fffe0e13d4028ce3001e0e13001e7293fe1ff06f3480066ffe0294e30162d28300d282b3032402b3008585930005b4030385f26300b38c3300399393001305b703000e93fe537ce3008282930002b023005303330033131300f282b3038fb78300ee12b3028fb703fff30313018fe303018fb503016e786300028a63001e7293000003130000051328c0066f478008eff31ff06f0163d1832b00066ffff1831300598a6324c008ef434008ef00000393f95ff06f0019899300533023007303330039939300130337fff402933d00066f08013383318008ef000f1a63ffff0293065138230165d2833000066f0002bf0300a282b3001245370035929308a130230065653301059513fff38593fff18313065982632bc008ef0603866307013383065138230002e28301e282b331c008ef00128293001e12932f0008ef00038293058fb5030162f463001e1293000005133680066ffff183134e4008ef001003930c018a630002e183358008ef001e129300000993fd9ff06ffff5051300a33023007f30230003338300530333003313130106d303ff8f0f13fe86869302050663006f0f330034131300172f37001182b7005686b3032402b3000405133c00066ffe62ece3008282930002b0230053033300331313001182b70002b30301b282b3006e1293008eb423f89ff06f4f00066f73c008ef718008eff99ff06f788008ef040f8f93005e0e33001e1e13fadff06f006eb4230013031300746863000503930002846300137293001354130453746300a382b30282b5030082b38301b282b3006e1293008eb30304029a63018eb283065476633fc008ef000eb403005d8eb3005e12931d80006ffe89eae30019899300830313013330230000099300130337008eb423ff5ff06f58c0066f4fc008ef00147863000eb403005d8eb3005e1293ff5ff06f040f8f93001e1e13019e786300100e1309010f933240006ffaae62e3001c9513001e0e1303e2bc230123df0300a2bc230103d503009282b3006e1293019e7e630002b82300f2b42300e2b0230083b7830003b70300d383b3032303b30182b303009282b3005e12935100066f040f8f93001b9b93017e166300200b9300200e1309010f93fcae6ce3001c9513001e0e1308029063724008ef0002b40301b282b3005e1293040f8f93001b9b93017e166300200b9300200e1306b4bc230464bc23fb9ff06f0f5008effff404136740066f5e4008ef0c14726300c0006f0cd008ef025e0263001002930b1008effcdff06f040f8f93005e0e33001e1e1300137293008eb30300029e63018eb2830e547e6355c008ef059e7063000eb403005d8eb3005e129301c0006f020d8e9300100e1300110db7001cdb13008fb083000fbc83000504b701800913f701011300010f930000806700030313000e8593000e0513fa0c12e3fffc0c1301b707330073531300aeeeb303931513007ede93007e9e9302df733301063f0300863e8300063e030000007301d53c2301c538230065302300e3633301e3633302831313ff853f03ffc383930003d50300038663000a851301b59d9308700693040a8613040005930000029302a00c130006031300058e9300050e13000003930080006f005383b39a828293000042b7025383b30ac00293ff338393fc0e12e3fffe0e130482829302030313002ede9305e2b02362833f0303e2bc2362033f0303e2b82361833f0303e2b42361033f0301e2b023029f1f13003eff1300100e130117de9388828293000042b7110a831304539c63013002930200006f00200e1300d7de937f828293000032b70d0a831300539e63011002930400006f00700e1300078e9360028293000032b7000a831300539e630a53ec6300d0029301c7539315c0006ff65860e319c0029300180813fe62e8e3008282930085051300e2b82301053703030283130462b02300b282b3000705b70078129301e363330283131310088f13730a85130137d313fc5fe2e301600293001f8f930057e7b301f312b360b2bc2360a2b823015282b3004f9293074000ef0117673301cf9713018404130104360300843583000435030058e8b301081893000032b700000f936e0ab4236e0ab023000007930001043700000813dbdff06fdc1ff06fdc5ff06fdc9ff06fdcdff06fdd1ff06fdd5ff06fdd9ff06fdddff06fde1ff06fde5ff06fde9ff06fdedff06fdf1ff06fdf5ff06fdf9ff06fdfdff06fe01ff06fe05ff06fe09ff06fe0dff06fe11ff06fe15ff06fe19ff06fe1dff06fe21ff06fe25ff06fe29ff06fe2dff06fe31ff06fe35ff06fe39ff06fe3dff06fe41ff06fe45ff06fe49ff06fe4dff06fe51ff06fe55ff06fe59ff06fe5dff06fe61ff06fe65ff06fe69ff06fe6dff06fe71ff06fe75ff06fe79ff06fe7dff06fe81ff06fe85ff06fe89ff06fe8dff06fe91ff06fe95ff06fe99ff06fe9dff06fea1ff06fea5ff06fea9ff06feadff06feb1ff06feb5ff06feb9ff06febdff06fec1ff06fec5ff06fec9ff06fecdff06fed1ff06fed5ff06fed9ff06feddff06fee1ff06fee5ff06fee9ff06feedff06fef1ff06fef5ff06fef9ff06fefdff06ff01ff06ff05ff06ff09ff06ff0dff06ff11ff06ff15ff06ff19ff06ff1dff06ff21ff06ff25ff06ff29ff06ff2dff06ff31ff06ff35ff06ff39ff06ff3dff06ff41ff06ff45ff06ff49ff06ff4dff06ff51ff06ff55ff06ff59ff06ff5dff06ff61ff06ff65ff06ff69ff06ff6dff06ff80c14e3fffc0c130006089300058e1300050193d1dff2ef000003132c8137832c01370300088613000e0593000185131f7f7463018f0f1300cf382300bf342300af3023fc7deee3e21ff0ef0103b8030083b7830003b703fe038393d65ff2ef00088313000e079300018713000006130000059300000513000e8393001989930000089300000e13013291b30010029320000c13000009931c028b93000452b700010f37920e8e9300009eb700006db7fbdf6ee3020f0f1300cf382300bf342300af3023ff13f8e3ffc383930083a023d1dff0ef0003e303ffce039300000f93000007930206969300100693000006130000059300000513920e8e9300009eb700006f37ffc668e30206061301e707330000007300eab02300010f370000029304000593000a8513000886134c028e13000052b7000048b7006abc2301803303006ab82301003303000ab42300128713000032b70000806700008067000080670000806700008067000080670000806700008067000080670000806700008067000080670000806700008067000080670000806700008067000080670000806700008067000080670000806700008067000080670000806700008067000080674066063300028593000785130066686300e303330010031300676733405682b30056b7330065b333406586b340e507b300e532b3fff30313039313130070031300128713ffe002b70056063301060633006282b30055b2b3005585b300f5b33300f585b300e532b300e50533000f80670301011302813f83e85ff0ef0181368301013603008135830001350300060f930005879300050313ea5ff0ef00000f93000007930000031302b6969300100693ebdff0ef0201368301013603008135830001350300060f930005879300050313eddff0ef00000f93000007930000031302b6969300100693ef5ff0ef00000f9300000793000003130056e6b302a316930167d293025130230152d29301571293005767330157929302b7571300513c230152d2930157129300c1382300b1342300a1302302513423fd010113000080670000061300000593000305130014041300571a63007007130392d29300b282b3005332b300550333fff28293002002b702060a6300560633007656130055b2b3005585b3006585b3039313134066033300e532b300e50533408285330154129302a2f63302a2d433087005130062e2b30395d3130072929301f282b3006282b300f5b33300f305b300b282b3005332b30055033300650533006733330067073300c585b302d6063302d5b5b302b682b302a6b53302a687332680006fd8038113f695ece30015859304038393401686b30253b823405682b300be92b328c0006fd8038113f695ece30015859304038393401686b30253b823405682b300be92b3006787b30253bc23006787b30007829300a586630253b023406782b301c5133300be0e330053bc2302428293024512930003066300535313005512b303c3b42300328e1301f3729301015303006707330053b023406702b300b313330063b423028303330063b82300210113000153030010051300a004930010059300010eb7100000b720028693700032b7005b87b7001907370300041300001ab7040383930063b423005003130053b02319c00293d661039300052023fa0f12e3ffff0f13fc0e16e3fffe0e130045051300552023007282b302b682b30053e3b300be92b30043531300f2f59300b282b300f372930015859302e5f5b300000593000f8e135c038393000033b70045051300052023002101130001530300900f130480069300008eb70070071302a00f939005051300004537
def reg:Nat → Reg
 | 0 => .x0
 | 1 => .x28
 | 2 => .x29
 | 3 => .x30
 | 4 => .x8
 | 5 => .x14
 | 6 => .x15
 | 7 => .x16
 | 8 => .x17
 | 9 => .x24
 | 10 => .x22
 | 11 => .x25
 | 12 => .x1
 | 13 => .x19
 | 14 => .x23
 | 15 => .x3
 | 16 => .x18
 | 17 => .x9
 | 18 => .x21
 | 19 => .x2
 | 20 => .x27
 | 21 => .x26
 | 22 => .x20
 | 23 => .x4
 | 24 => .x5
 | 25 => .x6
 | 26 => .x7
 | 27 => .x10
 | 28 => .x11
 | 29 => .x12
 | 30 => .x13
 | 31 => .x31
 | _ => .x0
def code (xs i:Nat) := BitVec.ofNat 32 (xs >>> (32*i))

def abi (l:Map) :=
 atR l .x5 .x5 && atR l .x10 .x10 && atR l .x11 .x11 && atR l .x12 .x12

def chk (next:Nat → Map → Bool) (k:Nat) (l:Map) :=
 let i:=k%2048
 decide (i < 1210) &&
 match decodeInstruction (code packed i),decodeInstruction (code alloc i) with
 | some a,some b =>
   if isEcall a then
    isEcall b &&
    abi l && (fs k).all (okHash (loc k)) &&
    (i == 929 || (loc (k+1) == loc k+4 && fs (k+1) == fs k && next (k+1) l))
   else match classify a,classify b with
    | some m,some u => !watch u && instructionCycles a == instructionCycles b &&
      pairOK l (fun t => stepOK k (fun j => next j t) m) m u
    | _,_ => false
 | _,_ => false

def root (x:Nat) := x%17592186044416

def unpack:Nat → Nat → Map
 | 0,_ => [(.x0,.x0)]
 | n+1,v => if v == 0 then [(.x0,.x0)] else
     (reg (v/32%32),reg (v%32)) :: unpack n (v/1024)

def live (x:Nat) := unpack 31 (x/17592186044416)

def cut (k:Nat) (l:Map) :=
 roots.any fun x => root x == k && (live x).all (fun z => l.contains z)

def go:Nat → Nat → Map → Bool
 | 0,_,_ => false
 | n+1,k,m => if jt.testBit (k%2048) then cut k m else chk (go n) k m

def verify := cut 0 [(.x0,.x0),(.x2,.x2)] && roots.all fun x => chk (go 85) (root x) (live x)

set_option maxHeartbeats 0
set_option Elab.async false

theorem checked:verify=true := by decide +kernel

def image (w:Nat):Image := ⟨(List.range 1210).map (code w),s54KgData⟩

theorem refImage:s54KgImage=image packed := by
 have h:s54KgCode=(List.range 1210).map (code packed) := by decide +kernel
 unfold s54KgImage image
 rw [h]

theorem atPC {w k:Nat} {s:St} (hp:s.pc=loc k) (hi:k%2048<1210) :
 fetch (image w) s=decodeInstruction (code w (k%2048)) := by
 have h:s.pc.toNat=4096+4*(k%2048) := by
  rw [hp];unfold loc pc;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
 unfold fetch
 rw [h,if_pos (by omega),show (4096+4*(k%2048)-4096)/4=k%2048 by omega]
 simp [image,hi]

def Rn (s u:St) := ∃ k l n, s.pc=loc k ∧ All s (fs k) ∧ EqR (rel l) s u ∧ chk (go n) k l=true

theorem resume {s u:St} {k l n} (p:s.pc=loc k) (a:All s (fs k))
 (r:EqR (rel l) s u) (e:go n k l=true):Rn s u := by
 cases n with
 | zero => exact Bool.noConfusion e
 | succ n =>
  rw [go] at e
  split at e
  · obtain ⟨x,hx,t⟩:=List.any_eq_true.mp e
    simp only [Bool.and_eq_true,beq_iff_eq] at t
    have b:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 x hx
    rw [t.1] at b
    exact ⟨k,live x,85,p,a,⟨r.1,r.2.1,fun i j h =>
      r.2.2 i j (List.contains_iff_mem.mp (List.all_eq_true.mp t.2 (i,j) h))⟩,b⟩
  · exact ⟨k,l,n,p,a,r,e⟩

theorem init (sk:SecretKey):Rn (natKgInit sk) (natKgInit sk) := by
 apply resume (k:=0) (l:=[(.x0,.x0),(.x2,.x2)]) (n:=1) (by simp only [natKgInit,MachineState.pc_setReg,MachineState.pc_writeBytesAsWords];rfl)
 · intro z h;exact False.elim (List.not_mem_nil h)
 · refine ⟨rfl,rfl,?_⟩
   intro i j h
   simp [rel] at h
   rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
 · exact (Bool.and_eq_true_iff.mp checked).1

theorem ordinary:OrdinarySim s54KgImage (image alloc) Rn := by
 rintro s t u i ⟨k,l,n,p,h,r,e⟩ hf hs hz hg
 unfold chk at e
 obtain ⟨hi,e⟩:=Bool.and_eq_true_iff.mp e
 have hi' := of_decide_eq_true hi
 rw [refImage,atPC p hi'] at hf
 rw [hf] at e
 cases hb:decodeInstruction (code alloc (k%2048)) with
 | none => rw [hb] at e;exact Bool.noConfusion e
 | some j =>
  have hn:isEcall i ≠ true := fun w => ordinaryStep_ne_ecall hs (isEcall_eq w)
  simp only [hb,if_neg hn] at e
  cases ha:classify i with
  | none => rw [ha] at e;exact Bool.noConfusion e
  | some m =>
   cases hc:classify j with
   | none => rw [ha,hc] at e;exact Bool.noConfusion e
   | some y =>
    simp only [ha,hc,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at e
    obtain ⟨l',ok,q⟩:=pairRule r e.2
    obtain ⟨v,b,z,c,d⟩:=step_instr r q ha hc e.1.2.symm hs hz
    have guard:Guard u j := by simp [Guard,hc,e.1.1]
    have g:watch m=true → limit s m := by
      intro w;simpa only [Guard,ha,w,↓reduceIte] using hg
    rw [classify_sound ha] at hs
    obtain ⟨a,go',pc',all'⟩:=ctrl p h ok g hs
    exact ⟨j,v,(atPC (r.1.trans p) hi').trans hb,b,z,guard,c,resume pc' all' d go'⟩

theorem ec {s u:St} (r:Rn s u) (hf:fetch s54KgImage s=some (.base .ECALL)) :
 fetch (image alloc) u=some (.base .ECALL) ∧
 u.getReg .x5=s.getReg .x5 ∧ u.getReg .x10=s.getReg .x10 ∧
 u.mem=s.mem ∧ (HG s → HG u ∧ hashArgumentsValid u=hashArgumentsValid s ∧
 (SafeHash u ↔ SafeHash s) ∧ hashInput u=hashInput s ∧
 ∀ v,Rn (writeHash s v) (writeHash u v)) := by
 obtain ⟨k,l,n,p,h,r,e⟩:=r
 unfold chk at e
 obtain ⟨hi,e⟩:=Bool.and_eq_true_iff.mp e
 have hi' := of_decide_eq_true hi
 rw [refImage,atPC p hi'] at hf
 rw [hf] at e
 cases hb:decodeInstruction (code alloc (k%2048)) with
 | none => rw [hb] at e;exact Bool.noConfusion e
 | some j =>
   simp only [hb,show isEcall (.base .ECALL)=true from rfl,↓reduceIte,abi,atR,
     List.contains_iff_mem,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at e
   obtain ⟨⟨⟨ej,⟨⟨⟨a,b⟩,c⟩,d⟩⟩,oh⟩,ng⟩:=e
   obtain ⟨x,y,z,w,q,eq⟩:=ecall_sim r a b c d
   refine ⟨(atPC (r.1.trans p) hi').trans (hb.trans (congrArg some (isEcall_eq ej))),
     x,y,r.2.1,fun g => ⟨?_,z,w,q,?_⟩⟩
   · unfold HG;rw [r.1,r.2.2 _ _ d];exact g
   intro v
   rcases ng with ht | ⟨⟨hp,he⟩,gn⟩
   · exfalso;apply g.1;rw [p];unfold loc;rw [ht];rfl
   · refine resume ?_ ?_ (eq v) gn
     · exact (congrArg (· + 4) p).trans hp.symm
     · rw [he]
       exact hashRule g (p.symm ▸ oh) h v

theorem hash:HashSim s54KgImage (image alloc) Rn := by
 intro s u r hf h5 hv hz hg
 obtain ⟨f,a,_,_,b⟩:=ec r hf
 obtain ⟨gu,z,w,q,t⟩:=b hg
 exact ⟨f,a.trans h5,z.trans hv,w.mpr hz,gu,q,t⟩

theorem transfer {sk:SecretKey} {α:Type} {m:Nat}
 {oa:OracleComp HashSpec α} {P:St → α → ExecCost → Prop}
 (h:SafeSimRun0 s54KgImage (natKgInit sk) oa m P) :
 SafeSimRun0 (image alloc) (natKgInit sk) oa m
  (fun u a c => ∃ s, Rn s u ∧ P s a c) :=
 runs_sim ordinary hash h (init sk)

theorem finish {s u:St} {pk:PublicKey} (r:Rn s u)
 (hf:fetch s54KgImage s=some (.base .ECALL))
 (a:s.getReg .x5=1#64) (b:s.getReg .x10=0#64)
 (z:readBuffer s 32 16=pk) :
 fetch (image alloc) u=some (.base .ECALL) ∧
 u.getReg .x5=1#64 ∧ u.getReg .x10=0#64 ∧ readBuffer u 32 16=pk := by
 obtain ⟨f,x,y,m,_⟩:=ec r hf
 refine ⟨f,x.trans a,y.trans b,?_⟩
 have h:∀ i,u.getMem i=s.getMem i := congrFun m
 rw [← z];simp only [readBuffer,MachineState.getByte,h]
end Cert
end
abbrev allocatedImage:=Cert.image Cert.alloc
abbrev allocatedCode:=allocatedImage.code
theorem kgUops_len:s54KgUops64.length=allocatedCode.length:=by decide +kernel
private theorem kgAllSplit {α:Type} (xs:List α) (p:α -> Bool) (n:Nat)
    (left:(xs.take n).all p=true) (right:(xs.drop n).all p=true):xs.all p=true:=by
 have h:(xs.take n ++ xs.drop n).all p=true:=by rw [List.all_append,left,right];rfl
 rwa [List.take_append_drop] at h
private def kgPairs:=(List.zip (List.range allocatedCode.length) (List.zip s54KgUops64 allocatedCode))
private theorem kgValid0:(kgPairs.take 250).all (fun p => uopOk p.1 p.2.1 p.2.2)=true:=by decide +kernel
private theorem kgValid1:((kgPairs.drop 250).take 250).all (fun p => uopOk p.1 p.2.1 p.2.2)=true:=by decide +kernel
private theorem kgValid2:(((kgPairs.drop 250).drop 250).take 250).all (fun p => uopOk p.1 p.2.1 p.2.2)=true:=by decide +kernel
private theorem kgValid3:((((kgPairs.drop 250).drop 250).drop 250).take 250).all (fun p => uopOk p.1 p.2.1 p.2.2)=true:=by decide +kernel
private theorem kgValid4:((((kgPairs.drop 250).drop 250).drop 250).drop 250).all (fun p => uopOk p.1 p.2.1 p.2.2)=true:=by decide +kernel
theorem kgUops_ok:(List.zip (List.range allocatedCode.length) (List.zip s54KgUops64 allocatedCode)).all (fun p => uopOk p.1 p.2.1 p.2.2)=true :=
 kgAllSplit kgPairs _ 250 kgValid0 <|
  kgAllSplit _ _ 250 kgValid1 <|
   kgAllSplit _ _ 250 kgValid2 <|
    kgAllSplit _ _ 250 kgValid3 kgValid4
theorem kgUops_ok_get (idx:Nat) (h:idx < allocatedCode.length) :
    uopOk idx (s54KgUops64[idx]'(by rw [kgUops_len];exact h)) (allocatedCode[idx]'h)=true:=by
 have hall:=List.all_eq_true.mp kgUops_ok
 have hmem:(idx,s54KgUops64[idx]'(by rw [kgUops_len];exact h),allocatedCode[idx]'h) ∈
     List.zip (List.range allocatedCode.length) (List.zip s54KgUops64 allocatedCode):=by
  rw [List.mem_iff_getElem]
  refine ⟨idx,by simp [kgUops_len,h],by simp⟩
 exact hall _ hmem
end ShrincsGolfCandidate.S2769.Machine.S54Kg
end
end
