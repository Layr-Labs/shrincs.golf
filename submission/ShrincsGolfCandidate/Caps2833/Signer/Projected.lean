import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafSpills
import ShrincsGolfCandidate.Caps2833.Signer.RankArithmetic
import ShrincsGolfCandidate.Caps2833.Signer.DigestBranch

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Digest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The subtract-one idiom in the physical loop equals the logical rank interval, even below zero. -/
theorem difference (raw : BitVec 256) (bl bh : Word) :
    RankArithmetic.value (addLow raw (~~~bl)) (addHigh raw (~~~bl) (~~~bh)) =
    (Logical.project 112 raw + 2^128 - (RankArithmetic.value bl bh+1)) % 2^128 := by
  rw [←packed_value]
  exact RankArithmetic.subParts _ _ _ _

#print axioms packed_value
#print axioms difference
end ShrincsGolfCandidate.Caps2833.Signer.Digest
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Digest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000

private theorem numeric_lt (s : MachineState) : selected s ↔
    RankArithmetic.value (s.getReg .x11) (s.getReg .x12)<RankArithmetic.value (s.getReg .x15) (s.getReg .x14) :=
  (RankArithmetic.lex ..).symm

theorem select (s : MachineState) (p : Logical.Position) (l : Fin 4) (a : Nat) (raw : Dig)
    (sp : s.getReg .x2=stack) (divisor : s.getReg .x24=36079#64) (mul : s.getReg .x25=22193#64)
    (bl bh : Word) (hlo : s.getReg .x17= ~~~bl) (hhi : s.getReg .x16= ~~~bh)
    (bb : RankArithmetic.value bl bh=a%(params (route p) l).divisor*(params (route p) l).words)
    (ww : RankArithmetic.value (s.getReg .x15) (s.getReg .x14)=(params (route p) l).words) :
    let t:=afterOutput (writeHash (ready s) raw)
    let target:=a%(params (route p) l).divisor
    (selected t ↔ ∃ k,readRank (params (route p) l) (project 112 raw)=some (target,k)) ∧
    (selected t → readRank (params (route p) l) (project 112 raw)=
      some (target,RankArithmetic.value (t.getReg .x11) (t.getReg .x12))) := by
  dsimp only
  let t:=afterOutput (writeHash (ready s) raw)
  have pair:=(finish s raw sp divisor mul).2.2
  change (t.getReg .x11,t.getReg .x12)=_ at pair
  have low:=congrArg Prod.fst pair
  have high:=congrArg Prod.snd pair
  dsimp only at low high
  have regs : RankArithmetic.value (t.getReg .x11) (t.getReg .x12)=
    (project 112 raw+2^128-(a%(params (route p) l).divisor*(params (route p) l).words+1))%2^128 := by
    rw [low,high,hlo,hhi,difference,bb]
  have w : RankArithmetic.value (t.getReg .x15) (t.getReg .x14)=(params (route p) l).words := ww
  change (selected t ↔ _) ∧ (selected t → readRank _ _=some (_, RankArithmetic.value (t.getReg .x11) (t.getReg .x12)))
  simp only [numeric_lt,regs,w]
  exact RankArithmetic.accepts l (route p) a (project 112 raw) (project_lt ..)

/-- One complete digest trial returns to either the hit path or the next counter. No candidate
or table entry constrains the 256-bit oracle answer used to decide that branch. -/
theorem trial (s : MachineState) (pc : s.pc=0x1c18) (p : Logical.Position) (l : Fin 4)
    (ctr a : Nat) (child : Dig) (arg : args s l (leafId p l) (treeId p l) ctr child)
    (sp : s.getReg .x2=stack) (divisor : s.getReg .x24=36079#64) (mul : s.getReg .x25=22193#64)
    (bl bh : Word) (hlo : s.getReg .x17= ~~~bl) (hhi : s.getReg .x16= ~~~bh)
    (bb : RankArithmetic.value bl bh=a%(params (route p) l).divisor*(params (route p) l).words)
    (ww : RankArithmetic.value (s.getReg .x15) (s.getReg .x14)=(params (route p) l).words) :
    SimRun signImage s (qQuery (digestQuery l (leafId p l) (treeId p l) ctr child)) 38
    (fun t ans z=>
      (t.pc=0x1ce8 → readRank (params (route p) l) (project 112 ans)=some
         (a%(params (route p) l).divisor,RankArithmetic.value (t.getReg .x11) (t.getReg .x12))) ∧
      (t.pc=0x1cb8 → ¬∃k,readRank (params (route p) l) (project 112 ans)=some (a%(params (route p) l).divisor,k)) ∧
      (t.pc=0x1ce8 ∨ t.pc=0x1cb8) ∧ z.cycles≤49+ORACLE_QUERY_RISCV_CYCLES ∧ z.calls=1 ∧ z.blocks=1) := by
  have frame:=digest_query s pc sp l (leafId p l) (treeId p l) ctr child arg
  apply frame.then_steps_var (M:=21)
  rintro t ans z ⟨rfl,rfl⟩ _
  let u:=afterOutput (writeHash (ready s) ans)
  obtain ⟨tail,pc',_⟩:=finish s ans sp divisor mul
  obtain ⟨steps,hn,branchRun⟩:=branch u pc'
  obtain ⟨hit,value⟩:=select s p l a ans sp divisor mul bl bh hlo hhi bb ww
  refine ⟨17+steps,29+steps,_,by omega,tail.trans branchRun,?_⟩
  by_cases ch : selected u
  · simp only [if_pos ch] at *
    exact ⟨fun _=>value ch,fun h=>False.elim ((by decide : 0x1ce8#64≠0x1cb8#64) h),Or.inl rfl,by dsimp [ExecCost.add];omega,rfl,rfl⟩
  · simp only [if_neg ch] at *
    exact ⟨fun h=>False.elim ((by decide : 0x1cb8#64≠0x1ce8#64) h),fun _ e=>ch (hit.mpr e),Or.inr rfl,by dsimp [ExecCost.add];omega,rfl,rfl⟩

#print axioms select
#print axioms trial
end ShrincsGolfCandidate.Caps2833.Signer.Digest
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Digest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def done (s : MachineState) (a : Dig) : MachineState :=
  let v:=afterOutput (writeHash (ready s) a)
  compared v (decide (selected v)) (if selected v then 0x1ce8 else 0x1cb8)
def temp : List Reg := [.x5,.x10,.x11,.x12]

private theorem front (s : MachineState) : RegsPreserved temp s (ready s) :=
  SymState.regsPreserved (st:=inputBlock.res.st) (by decide +kernel) _ _
private theorem back (s : MachineState) : RegsPreserved temp s (afterOutput s) :=
  SymState.regsPreserved (st:=outputBlock.res.st) (by decide +kernel) _ _
private theorem choose (t : MachineState) (b : Bool) (p : Word) : RegsPreserved temp t (compared t b p) := by
  intro r hr
  exact (setPC_regsPreserved temp _ p r hr).trans (setReg_regsPreserved (clob:=temp) (rd:=.x10) (by decide) _ _ r hr)

theorem done_regs (s : MachineState) (a : Dig) : RegsPreserved temp s (done s a) := by
  intro r hr
  exact (choose _ _ _ r hr).trans ((back _ r hr).trans ((writeHash_regsPreserved temp _ _ r hr).trans (front _ r hr)))

private theorem front_mem (s : MachineState) (sp : s.getReg .x2=stack) (x : Word)
    (out : x.toNat<(stack+200).toNat ∨ (stack+296).toNat≤x.toNat) :
    (ready s).getMem x=s.getMem x := by
  change memEval s inputBlock.res.st.mem x=_
  apply memEval_eq_of_ne
  intro e he
  simp only [inputBlock.res,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [Addr.eval,E.eval,sp]
    intro h
    rw [h] at out
    exact absurd out (by decide)

theorem done_mem (s : MachineState) (a : Dig) (sp : s.getReg .x2=stack) (x : Word)
    (out : x.toNat<(stack+200).toNat ∨ (stack+296).toNat≤x.toNat) : (done s a).getMem x=s.getMem x := by
  have zero (u : MachineState) : (afterOutput u).getMem x=u.getMem x := rfl
  have no (u : MachineState) (b : Bool) (p : Word) : (compared u b p).getMem x=u.getMem x:=rfl
  have dest : (ready s).getReg .x12=destination:=by change s.getReg .x2+200#64=destination;rw [sp];rfl
  unfold done
  rw [no,zero]
  apply Eq.trans (writeHash_getMem_ne _ _ _ ?_ ?_ ?_ ?_) (front_mem s sp x out)
  all_goals rw [dest];rintro rfl;exact absurd out (by decide)

theorem done_args (s : MachineState) (a : Dig) (sp : s.getReg .x2=stack) (l lf tree c : Nat) (child : Dig)
    (arg : args s l lf tree c child) : args (done s a) l lf tree c child := by
  obtain ⟨ta,si,w0,w1,w2,w3⟩:=arg
  exact ⟨(done_regs _ _ _ (by decide)).trans ta,(done_regs _ _ _ (by decide)).trans si,
    (done_mem _ _ sp _ (by decide)).trans w0,(done_mem _ _ sp _ (by decide)).trans w1,
    (done_mem _ _ sp _ (by decide)).trans w2,(done_mem _ _ sp _ (by decide)).trans w3⟩

theorem concrete (s : MachineState) (pc : s.pc=0x1c18) (p : Logical.Position) (l : Fin 4)
    (ctr a : Nat) (child : Dig) (arg : args s l (leafId p l) (treeId p l) ctr child)
    (sp : s.getReg .x2=stack) (divisor : s.getReg .x24=36079#64) (mul : s.getReg .x25=22193#64)
    (bl bh : Word) (hlo : s.getReg .x17= ~~~bl) (hhi : s.getReg .x16= ~~~bh)
    (bb : RankArithmetic.value bl bh=a%(params (route p) l).divisor*(params (route p) l).words)
    (ww : RankArithmetic.value (s.getReg .x15) (s.getReg .x14)=(params (route p) l).words) :
    SimRun signImage s (qQuery (digestQuery l (leafId p l) (treeId p l) ctr child)) 38
      (fun t ans z=>t=done s ans ∧
        (t.pc=0x1ce8 → readRank (params (route p) l) (project 112 ans)=some
          (a%(params (route p) l).divisor,RankArithmetic.value (t.getReg .x11) (t.getReg .x12))) ∧
        (t.pc=0x1cb8 → ¬∃k,readRank (params (route p) l) (project 112 ans)=some (a%(params (route p) l).divisor,k)) ∧
        (t.pc=0x1ce8 ∨ t.pc=0x1cb8) ∧ z.cycles≤49+ORACLE_QUERY_RISCV_CYCLES ∧ z.calls=1 ∧ z.blocks=1) := by
  apply (digest_query s pc sp l (leafId p l) (treeId p l) ctr child arg).then_steps_var (M:=21)
  rintro t ans z ⟨rfl,rfl⟩ _
  let u:=afterOutput (writeHash (ready s) ans)
  obtain ⟨tail,pc',_⟩:=finish s ans sp divisor mul
  obtain ⟨steps,hn,branchRun⟩:=branch u pc'
  obtain ⟨hit,value⟩:=select s p l a ans sp divisor mul bl bh hlo hhi bb ww
  refine ⟨17+steps,29+steps,_,by omega,tail.trans branchRun,rfl,?_⟩
  by_cases ch : selected u
  · simp only [if_pos ch] at *
    exact ⟨fun _=>value ch,fun h=>False.elim ((by decide : 0x1ce8#64≠0x1cb8#64) h),Or.inl rfl,by dsimp [ExecCost.add];omega,rfl,rfl⟩
  · simp only [if_neg ch] at *
    exact ⟨fun h=>False.elim ((by decide : 0x1cb8#64≠0x1ce8#64) h),fun _ e=>ch (hit.mpr e),Or.inr rfl,by dsimp [ExecCost.add];omega,rfl,rfl⟩

#print axioms concrete
#print axioms done_mem
#print axioms done_args
end ShrincsGolfCandidate.Caps2833.Signer.Digest
end
