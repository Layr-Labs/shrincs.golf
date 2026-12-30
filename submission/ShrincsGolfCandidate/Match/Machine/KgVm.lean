import ShrincsGolfCandidate.M167_2832.Machine.Rv
import ShrincsGolfCandidate.S2795.Machine.Base
import ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
import ShrincsGolfCandidate.Match.Machine.Img
import ShrincsGolfCandidate.Match.ProgramSearchDefs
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
def HG (s:MachineState) := s.pc ≠ 0x1e4c#64 ∧ (s.pc=0x1fdc#64 → s.getReg .x12=0x1040#64)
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
theorem SafeSteps.execute {image : Image} {s t : MachineState} {k c : Nat}
    (h : SafeSteps image s k c t) (fuel : Nat) :
    Riscv.execute image (fuel + k) s =
      (fun r => r.charge c 0) <$> Riscv.execute image fuel t := by
  induction h with
  | refl => simp
  | @step s t u i k c hf hs _ _ _ ih =>
      rw [← Nat.add_assoc, execute_ordinary _ hf hs, ih, Functor.map_map]
      simp [Nat.add_comm]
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
 | .pin .. => False
 | .valid a w => safeAccessValid (a.eval s) w=true
 | .align8 b => (b.eval s).toNat % 8=0
 | .ne a b => a.eval s ≠ b.eval s
theorem Oblig.holdsSafe_toHolds {s:MachineState} {o:Oblig} (h:o.holdsSafe s):o.holds s:=by
 cases o with
 | pin _ _ _ _ _ => exact False.elim h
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
     rawRunAux cfg code pc fuel σ=some r ->
     symRunConstSafe cfg code pc fuel σ=true ->
     Trace s cfg code pc fuel σ -> CodeAt image pc code ->
     (∀ o ∈ r.st.obl,o.holdsSafe s) ->
     SafeSteps image (σ.toState s pc) r.steps r.cycles (r.toState s) /\ σ.obl ⊆ r.st.obl /\
      (r.stop=.ecall -> fetch image (r.toState s)=some (.base .ECALL)):=by
 intro code
 induction code with
 | nil =>
  intro pc fuel σ r h _ _ _ _
  cases fuel <;> simp only [rawRunAux,Option.some.injEq] at h <;> subst h <;>
   exact ⟨SafeSteps.refl _,List.Subset.refl _,by simp⟩
 | cons w ws ih =>
  intro pc fuel σ r h hcs ht hcode hobl
  cases fuel with
  | zero =>
   simp only [rawRunAux,Option.some.injEq] at h;subst h
   exact ⟨SafeSteps.refl _,List.Subset.refl _,by simp⟩
  | succ f =>
   simp only [rawRunAux] at h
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
    {fuel:Nat} {r:Result} (hrun:rawRun cfg code pc fuel=some r)
    (hcode:CodeAt image pc code) (s:MachineState) (hpc:s.pc=pc) (hobl:r.obligsSafe s)
    (hcs:symRunConstSafe cfg code pc fuel SymState.init=true:=by decide)
    (ht:Trace s cfg code pc fuel SymState.init:=by exact True.intro) :
    SafeSteps image s r.steps r.cycles (r.toState s):=by
 have:=(symRunAux_safe_sound cfg image s code pc fuel _ r hrun hcs ht hcode
  ((Oblig.allSafe_iff s _).mp hobl)).1
 rwa [← hpc,SymState.init_toState] at this
def rawIndependent (code : List (BitVec 32)) : Bool :=
  code.all fun w => match decodeInstruction w with
    | some i => pcIndep i
    | none => false
theorem SafeSteps.relocate {image:Image} {sub:List (BitVec 32)} {pc:Word}
    (hcode:CodeAt image pc sub) (hindep:rawIndependent sub=true)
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
    (hrun:rawRun cfg sub 0x1000#64 fuel=some r)
    (hindep:rawIndependent sub=true)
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
 0xd6610393#32,0x19c00293#32,0x53b023#32,0x500293#32,0x53b423#32,0x11b7#32,0x3000413#32,0x190fb7#32,
 0x5b8e37#32,0x2216683#32,0x1019093#32,0x10eb7#32,0x100593#32,0x100f13#32,0x4038393#32,0x900493#32,
 0x15303#32,0x210113#32,0x63b823#32,0x2830333#32,0x63b423#32,0xb31333#32,0x406f82b3#32,0x53b023#32,
 0x6f8fb3#32,0x1015503#32,0xaf12b3#32,0x855313#32,0xfd130313#32,0x263b423#32,0x931463#32,0x2428293#32,
 0x53bc23#32,0xb30533#32,0xaf1533#32,0x40ae02b3#32,0x253b023#32,0x1e58663#32,0xe0293#32,0xae0e33#32,
 0x253bc23#32,0xae0e33#32,0xbe92b3#32,0x405682b3#32,0x253b823#32,0x401686b3#32,0x158593#32,0xf6b4fee3#32,
 0xdc038113#32,0x29c0006f#32,0x2980006f#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,
 0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32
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
 0x100693#32,0xe71ff06f#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,
 0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,
 0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,
 0x8067#32,0x8067#32,0x8067#32,0x8067#32
]
def CODE_submod129:List (BitVec 32):=[
 0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,
 0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,
 0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,
 0x8067#32,0x8067#32
]
def CODE_ht_tree:List (BitVec 32):=[
 0x3337#32,0x130313#32,0x1b423#32,0x1003383#32,0x71b823#32,0x1803383#32,0x71bc23#32,0x54b7#32,
 0x4937#32,0x4c048493#32,0x90613#32,0x103b7#32,0x293#32,0x4000593#32,0x18513#32,0x61b023#32,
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
 0xdc1ff06f#32,0xdbdff06f#32,0xb93#32,0x10cb7#32,0x3ab7#32,0x6e01b023#32,0x6e01b423#32,0x10b9293#32,
 0xd93#32,0xc13#32,0x5aeab3#32,0xcb503#32,0x8cb583#32,0x10cb603#32,0x18c8c93#32,0x1cd9693#32,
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
 0x409b603#32,0x489b683#32,0x609b783#32,0x689b803#32,0x400537#32,0x1950513#32,0x951513#32,0x250000ef#32,
 0x1053703#32,0x3587833#32,0x1375713#32,0x137d793#32,0x356f6b3#32,0xf70733#32,0x10686b3#32,0x169693#32,
 0xd70733#32,0x11d393#32,0x53303#32,0x3577a33#32,0x730333#32,0x653023#32,0x63383#32,0x753823#32,
 0x863383#32,0x753c23#32,0x1063383#32,0x2753023#32,0x1863383#32,0x2753423#32,0x73#32,0x1b59393#32,
 0x730333#32,0x653023#32,0x63383#32,0x753823#32,0x863383#32,0x753c23#32,0x1063383#32,0x2753023#32,
 0x1863383#32,0x2753423#32,0x73#32,0x1400393#32,0x33f313#32,0x331313#32,0xc30333#32,0x33303#32,
 0x1430333#32,0x1433a33#32,0x5a0a33#32,0x5a32b3#32,0x6282b3#32,0xfff38393#32,0xfc039ce3#32,0x5a7333#32,
 0x130313#32,0x31663#32,0xa13#32,0x293#32,0x3403023#32,0x2503423#32,0x100293#32,0x513#32,
 0x73#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,
 0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32,0x8067#32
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
 13#8,0#8,5#8,0#8,19#8,69#8,8#8,58#8,7#8,57#8,36#8,56#8,5#8,55#8,4#8,54#8,
 5#8,55#8,0#8,50#8,0#8,50#8,0#8,112#8,170#8,104#8,166#8,223#8,241#8,129#8,245#8,210#8,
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
