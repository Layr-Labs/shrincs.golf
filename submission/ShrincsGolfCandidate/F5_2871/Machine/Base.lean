import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.F5_2871.Machine.Images
import ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
import ShrincsGolfCandidate.F5_2871.Wire

/-!
# F5_2871 RV64IM Verification Framework and Core Leaf Subroutine Library (`Base.lean`)

Provides:
1. `qBlocks`, `ExecCost`, `ExecSim`, `SimRun` exact query-for-query lockstep bisimulation
   (including `ExecSim.allQueriesBounded`, `ExecSim.hashCalls_eq`, `SimRun.halt`, `SimRun.then_steps_var`).
2. PC-independent code relocation (`CodeAt`, `pcIndep`, `symRun_reloc`, `pathRun_reloc`,
   `Steps.of_ret`, `Steps.of_jal_ra`, direct sub-word steppers).
3. Frame predicates (`RegsPreserved`, `MemEqOutside`), `writeHash` frame, `readBuffer` ↔ `Requests.packWords`
   ↔ `qBlock1`/`qBlock6`, and `writeBytesAsWords` ↔ `initialState` loading bridges.
4. `RodataAt` / `RodataAtS` (verify / sign) invariants for the 848-byte read-only table at `DATA_BASE = 0xfffcb0` (`HT_PARAMS`,
   `BGS_CONSTS`, `SHAPE_META`, `SW_BASE`).
5. Core shared leaf subroutine specifications (proved once via `CodeAt` and reused across
   `keygenImage`, `signImage`, and `verifyImage`):
   - `houtNodeC_spec`, `houtNodeM_spec`
   - `hashMergeC_spec`, `hashMergeM_spec`
   - `runChainC_spec` (unified for `bgsGuardChainF`, `bgsEdgeChainF`, `wotsChainF`)
   - `loadLeBytes_spec`, `storeLeBytes_spec`.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 1: Hash Counting, Exact Lockstep Simulation, and `SimRun`
    ============================================================================ -/

abbrev qQuery (q : Query) : OracleComp HashSpec (BitVec 256) := HashSpec.query q

def qBlocks {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => q.blocks + next (h q)) p

@[simp] theorem qBlocks_pure {α : Type} (h : Hash) (a : α) : qBlocks h (pure a) = 0 := rfl

theorem qBlocks_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) :
    qBlocks h (p >>= k) = qBlocks h p + qBlocks h (k (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [qBlocks]
  | query_bind q f ih =>
    rw [bind_assoc, evalWithAnswerFn_bind]
    change q.blocks + qBlocks h (f (h q) >>= k) =
      (q.blocks + qBlocks h (f (h q))) + qBlocks h (k (evalWithAnswerFn h (f (h q))))
    rw [ih, Nat.add_assoc]

@[simp] theorem hashCalls_pure {α : Type} (h : Hash) (a : α) :
    Spec.hashCalls h (pure a) = 0 := rfl

theorem hashCalls_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) :
    Spec.hashCalls h (p >>= k) = Spec.hashCalls h p + Spec.hashCalls h (k (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [Spec.hashCalls]
  | query_bind q f ih =>
    rw [bind_assoc, evalWithAnswerFn_bind]
    change 1 + Spec.hashCalls h (f (h q) >>= k) =
      (1 + Spec.hashCalls h (f (h q))) + Spec.hashCalls h (k (evalWithAnswerFn h (f (h q))))
    rw [ih, Nat.add_assoc]

@[simp] theorem hashCalls_qQuery (h : Hash) (q : Query) : Spec.hashCalls h (qQuery q) = 1 := rfl
@[simp] theorem qBlocks_qQuery (h : Hash) (q : Query) : qBlocks h (qQuery q) = q.blocks := rfl

@[simp] theorem hashCalls_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    Spec.hashCalls h (f <$> p) = Spec.hashCalls h p := by
  rw [map_eq_bind_pure_comp, hashCalls_bind]; simp

@[simp] theorem qBlocks_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    qBlocks h (f <$> p) = qBlocks h p := by
  rw [map_eq_bind_pure_comp, qBlocks_bind]; simp

structure ExecCost where
  steps  : Nat
  cycles : Nat
  blocks : Nat
  calls  : Nat
  deriving DecidableEq, Repr

def ExecCost.zero : ExecCost := ⟨0, 0, 0, 0⟩

def ExecCost.add (a b : ExecCost) : ExecCost :=
  ⟨a.steps + b.steps, a.cycles + b.cycles, a.blocks + b.blocks, a.calls + b.calls⟩

@[simp] theorem ExecCost.add_zero (a : ExecCost) : a.add .zero = a := by
  cases a; simp [ExecCost.add, ExecCost.zero]

@[simp] theorem ExecCost.zero_add (a : ExecCost) : ExecCost.zero.add a = a := by
  cases a; simp [ExecCost.add, ExecCost.zero]

theorem ExecCost.add_assoc (a b c : ExecCost) : (a.add b).add c = a.add (b.add c) := by
  cases a; cases b; cases c; simp [ExecCost.add, Nat.add_assoc]

inductive ExecSim {β : Type} :
    (Execution → β → Nat → Nat → Prop) →
    OracleComp HashSpec Execution → OracleComp HashSpec β → Prop where
  | pure {R} {e : Execution} {b : β} (h : R e b 0 0) :
      ExecSim R (pure e) (pure b)
  | query_bind {R} {q : Query}
      {f : BitVec 256 → OracleComp HashSpec Execution}
      {g : BitVec 256 → OracleComp HashSpec β}
      (h : ∀ a, ExecSim (fun e b blks calls => R e b (q.blocks + blks) (1 + calls)) (f a) (g a)) :
      ExecSim R (HashSpec.query q >>= f) (HashSpec.query q >>= g)

theorem ExecSim.conseq {β : Type} {R R' : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (h : ExecSim R exec ideal)
    (himp : ∀ e b blks calls, R e b blks calls → R' e b blks calls) :
    ExecSim R' exec ideal := by
  induction h generalizing R' with
  | pure hab => exact .pure (himp _ _ _ _ hab)
  | query_bind _ ih =>
    exact .query_bind fun a => ih a (fun e b blks calls hr => himp e b _ _ hr)

theorem ExecSim.map_left {β : Type} {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (f : Execution → Execution)
    (h : ExecSim (fun e b blks calls => R (f e) b blks calls) exec ideal) :
    ExecSim R (f <$> exec) ideal := by
  have aux : ∀ {S : Execution → β → Nat → Nat → Prop} {p₁ p₂},
      ExecSim S p₁ p₂ →
      ∀ (R' : Execution → β → Nat → Nat → Prop),
        (∀ e b blks calls, S e b blks calls → R' (f e) b blks calls) →
        ExecSim R' (f <$> p₁) p₂ := by
    intro S p₁ p₂ hsim
    induction hsim with
    | pure hab =>
      intro R' himp
      simpa [map_pure] using ExecSim.pure (himp _ _ _ _ hab)
    | @query_bind S' q k₁ k₂ _ ih =>
      intro R' himp
      rw [map_bind]
      exact .query_bind fun a => ih a _ (fun e b blks calls hr => himp e b _ _ hr)
  exact aux h R (fun _ _ _ _ hr => hr)

theorem ExecSim.eval {β : Type} {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (hsim : ExecSim R exec ideal) (h : Hash) :
    R (evalWithAnswerFn h exec) (evalWithAnswerFn h ideal)
      (qBlocks h ideal) (Spec.hashCalls h ideal) := by
  induction hsim with
  | pure hab => simpa [qBlocks, Spec.hashCalls] using hab
  | @query_bind R' q f g _ ih =>
    have hq := ih (h q)
    simp only [evalWithAnswerFn_bind]
    have hb : qBlocks h (HashSpec.query q >>= g) = q.blocks + qBlocks h (g (h q)) := rfl
    have hc : Spec.hashCalls h (HashSpec.query q >>= g) = 1 + Spec.hashCalls h (g (h q)) := rfl
    rw [hb, hc]
    exact hq

theorem ExecSim.qBlocks_eq {β : Type} {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (hsim : ExecSim R exec ideal) (h : Hash) :
    qBlocks h exec = qBlocks h ideal := by
  induction hsim with
  | pure _ => rfl
  | @query_bind R' q f g _ ih =>
    change q.blocks + qBlocks h (f (h q)) = q.blocks + qBlocks h (g (h q))
    rw [ih (h q)]

theorem ExecSim.hashCalls_eq {β : Type} {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (hsim : ExecSim R exec ideal) (h : Hash) :
    Spec.hashCalls h exec = Spec.hashCalls h ideal := by
  induction hsim with
  | pure _ => rfl
  | @query_bind R' q f g _ ih =>
    change 1 + Spec.hashCalls h (f (h q)) = 1 + Spec.hashCalls h (g (h q))
    rw [ih (h q)]

theorem ExecSim.allQueriesBounded {β : Type} {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (hsim : ExecSim R exec ideal) (hb : AllQueriesBounded ideal) :
    AllQueriesBounded exec := by
  induction hsim with
  | pure _ => exact trivial
  | @query_bind _ q _ _ _ ih => exact ⟨hb.1, fun v => ih v (hb.2 v)⟩

theorem execute_halt {image : Image} {s : MachineState} (fuel : Nat)
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 1#64) :
    Riscv.execute image (fuel + 1) s =
      pure { exit := if s.getReg .x10 = 0 then .success else .failure,
             state := s, cycles := 1, compressions := 0 } := by
  simp [Riscv.execute, hf, ht0]

def SimRun (image : Image) (s : MachineState) {α : Type} (ideal : OracleComp HashSpec α)
    (maxSteps : Nat) (Post : MachineState → α → ExecCost → Prop) : Prop :=
  ∀ (fuel : Nat), maxSteps ≤ fuel →
    ∀ {β : Type} (cont : α → OracleComp HashSpec β) (R : Execution → β → Nat → Nat → Prop),
      (∀ t a c, Post t a c → c.steps ≤ maxSteps →
        ExecSim (fun e b tailBlks tailCalls =>
          R (e.charge c.cycles c.blocks) b (c.blocks + tailBlks) (c.calls + tailCalls))
          (Riscv.execute image (fuel - c.steps) t) (cont a)) →
      ExecSim R (Riscv.execute image fuel s) (ideal >>= cont)

theorem SimRun.conseq {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m₁ m₂ : Nat}
    {P₁ P₂ : MachineState → α → ExecCost → Prop}
    (h : SimRun image s ideal m₁ P₁) (hm : m₁ ≤ m₂)
    (himp : ∀ t a c, P₁ t a c → c.steps ≤ m₁ → P₂ t a c) :
    SimRun image s ideal m₂ P₂ := by
  intro fuel hfuel β cont R hcont
  apply h fuel (Nat.le_trans hm hfuel) cont R
  intro t a c hp hst
  exact hcont t a c (himp t a c hp hst) (Nat.le_trans hst hm)

theorem SimRun.of_steps {image : Image} {s t : MachineState} {k cyc : Nat}
    (h : Steps image s k cyc t) :
    SimRun image s (pure ()) k (fun t' _ c => t' = t ∧ c = ⟨k, cyc, 0, 0⟩) := by
  intro fuel hfuel β cont R hcont
  have hfk : fuel - k + k = fuel := Nat.sub_add_cancel hfuel
  rw [← hfk, h.execute (fuel - k), pure_bind]
  apply ExecSim.map_left (fun r => r.charge cyc 0)
  have hc := hcont t () ⟨k, cyc, 0, 0⟩ ⟨rfl, rfl⟩ le_rfl
  simpa using hc

theorem SimRun.of_steps_val {image : Image} {s t : MachineState} {k cyc : Nat} {α : Type}
    (val : α) (h : Steps image s k cyc t) :
    SimRun image s (pure val) k (fun t' a c => t' = t ∧ a = val ∧ c = ⟨k, cyc, 0, 0⟩) := by
  intro fuel hfuel β cont R hcont
  have hfk : fuel - k + k = fuel := Nat.sub_add_cancel hfuel
  rw [← hfk, h.execute (fuel - k), pure_bind]
  apply ExecSim.map_left (fun r => r.charge cyc 0)
  have hc := hcont t val ⟨k, cyc, 0, 0⟩ ⟨rfl, rfl, rfl⟩ le_rfl
  simpa using hc

theorem SimRun.of_hash {image : Image} {s : MachineState} {q : Query}
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0#64)
    (hv : hashArgumentsValid s = true) (hq : hashInput s = q) :
    SimRun image s (qQuery q) 1
      (fun t a c => t = writeHash s a ∧ c = ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩) := by
  intro fuel hfuel β cont R hcont
  have hfk : fuel - 1 + 1 = fuel := Nat.sub_add_cancel hfuel
  rw [← hfk, execute_hash (fuel - 1) hf ht0 hv, hq]
  apply ExecSim.query_bind
  intro a
  apply ExecSim.map_left (fun r => r.charge (ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks)
  exact hcont (writeHash s a) a ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩
    ⟨rfl, rfl⟩ le_rfl

theorem SimRun.bind {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (P₂ t a c₁)) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂)
      (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ ∧ c = c₁.add c₂) := by
  intro fuel hfuel γ cont R hcont
  rw [bind_assoc]
  apply h₁ fuel (by omega) (fun a => ideal₂ a >>= cont) R
  intro t a c₁ hp₁ hst₁
  apply h₂ t a c₁ hp₁ hst₁ (fuel - c₁.steps) (by omega) cont
    (fun e b tailBlks tailCalls =>
      R (e.charge c₁.cycles c₁.blocks) b (c₁.blocks + tailBlks) (c₁.calls + tailCalls))
  intro u b c₂ hp₂ hst₂
  have hc := hcont u b (c₁.add c₂) ⟨t, a, c₁, c₂, hp₁, hst₁, hp₂, hst₂, rfl⟩
    (by simp [ExecCost.add]; omega)
  rw [Nat.sub_sub]
  refine hc.conseq ?_
  intro e g tailBlks tailCalls hr
  simpa [ExecCost.add, charge_charge, Nat.add_assoc] using hr

theorem SimRun.steps_then {image : Image} {s t : MachineState} {k cyc : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hs : Steps image s k cyc t) (hr : SimRun image t ideal m P) :
    SimRun image s ideal (k + m)
      (fun u a c => ∃ c', P u a c' ∧ c'.steps ≤ m ∧ c = (ExecCost.mk k cyc 0 0).add c') := by
  intro fuel hfuel β cont R hcont
  have hfk : (fuel - k) + k = fuel := by omega
  rw [← hfk, hs.execute (fuel - k)]
  apply ExecSim.map_left (fun r => r.charge cyc 0)
  apply hr (fuel - k) (by omega) cont (fun e b blks calls => R (e.charge cyc 0) b blks calls)
  intro u a c' hp' hst'
  have hc := hcont u a ((ExecCost.mk k cyc 0 0).add c') ⟨c', hp', hst', rfl⟩
    (by simp [ExecCost.add]; omega)
  rw [Nat.sub_sub]
  refine hc.conseq ?_
  intro e b tailBlks tailCalls h
  simpa [ExecCost.add, charge_charge, Nat.zero_add] using h

theorem SimRun.then_steps {image : Image} {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m k cyc : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {f : MachineState → MachineState}
    (hr : SimRun image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m → Steps image t k cyc (f t)) :
    SimRun image s ideal (m + k)
      (fun u a c => ∃ t c', P t a c' ∧ c'.steps ≤ m ∧ u = f t ∧ c = c'.add ⟨k, cyc, 0, 0⟩) := by
  intro fuel hfuel β cont R hcont
  apply hr fuel (by omega) cont R
  intro t a c₁ hp₁ hst₁
  have hst := hs t a c₁ hp₁ hst₁
  have hfk : (fuel - c₁.steps) - k + k = fuel - c₁.steps := by omega
  rw [← hfk, hst.execute ((fuel - c₁.steps) - k)]
  apply ExecSim.map_left (fun r => r.charge cyc 0)
  have hc := hcont (f t) a (c₁.add ⟨k, cyc, 0, 0⟩) ⟨t, c₁, hp₁, hst₁, rfl, rfl⟩
    (by simp [ExecCost.add]; omega)
  rw [Nat.sub_sub]
  refine hc.conseq ?_
  intro e b tailBlks tailCalls h
  simpa [ExecCost.add, charge_charge, Nat.add_assoc] using h

theorem SimRun.then_steps_var {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m M : Nat}
    {P Q : MachineState → α → ExecCost → Prop}
    (hr : SimRun image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m →
      ∃ k cyc u, k ≤ M ∧ Steps image t k cyc u ∧ Q u a (c.add ⟨k, cyc, 0, 0⟩)) :
    SimRun image s ideal (m + M) Q := by
  intro fuel hfuel β cont R hcont
  apply hr fuel (by omega) cont R
  intro t a c₁ hp₁ hst₁
  obtain ⟨k, cyc, u, hk, hst, hq⟩ := hs t a c₁ hp₁ hst₁
  have hfk : (fuel - c₁.steps) - k + k = fuel - c₁.steps := by omega
  rw [← hfk, hst.execute ((fuel - c₁.steps) - k)]
  apply ExecSim.map_left (fun r => r.charge cyc 0)
  have hc := hcont u a (c₁.add ⟨k, cyc, 0, 0⟩) hq (by simp [ExecCost.add]; omega)
  rw [Nat.sub_sub]
  refine hc.conseq ?_
  intro e b tailBlks tailCalls h
  simpa [ExecCost.add, charge_charge, Nat.add_assoc] using h

theorem SimRun.map {image : Image} {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (f : α → β) (h : SimRun image s ideal m P) :
    SimRun image s (f <$> ideal) m (fun t b c => ∃ a, P t a c ∧ b = f a) := by
  intro fuel hfuel γ cont R hcont
  rw [map_eq_bind_pure_comp, bind_assoc]
  apply h fuel hfuel (fun a => cont (f a)) R
  intro t a c hp hst
  exact hcont t (f a) c ⟨a, hp, rfl⟩ hst

theorem SimRun.halt {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m fuel : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {R : Execution → α → Nat → Nat → Prop}
    (hrun : SimRun image s ideal m P) (hfuel : m + 1 ≤ fuel)
    (hhalt : ∀ t a c, P t a c → c.steps ≤ m →
      fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
      R { exit := if t.getReg .x10 = 0 then .success else .failure,
          state := t,
          cycles := c.cycles + 1,
          compressions := c.blocks } a c.blocks c.calls) :
    ExecSim R (Riscv.execute image fuel s) ideal := by
  have hb : ideal >>= pure = ideal := bind_pure ideal
  rw [← hb]
  apply hrun fuel (by omega) pure R
  intro t a c hp hst
  obtain ⟨hf, ht0, hr⟩ := hhalt t a c hp hst
  have hfk : (fuel - c.steps - 1) + 1 = fuel - c.steps := by omega
  rw [← hfk, execute_halt (fuel - c.steps - 1) hf ht0]
  apply ExecSim.pure
  simpa [Execution.charge, Nat.add_zero] using hr

/-! ============================================================================
    SECTION 2: PC-Independent Relocation and Single-Instruction Steppers
    ============================================================================ -/

theorem CodeAt.of_take {image : Image} {pc : Word} {code : List (BitVec 32)}
    (h1 : 0x1000 ≤ pc.toNat) (h2 : pc.toNat % 4 = 0)
    (h3 : pc.toNat + 4 * code.length < 2 ^ 64)
    (h4 : (image.code.drop ((pc.toNat - 0x1000) / 4)).take code.length = code) :
    CodeAt image pc code :=
  ⟨h1, h2, h3, h4 ▸ List.take_prefix _ _⟩

theorem CodeAt.self (code : List (BitVec 32)) (h : 0x1000 + 4 * code.length < 2 ^ 64) :
    CodeAt ⟨code, []⟩ 0x1000#64 code :=
  ⟨by decide, by decide, by simpa using h, by simp⟩

theorem CodeAt.sub {image : Image} {base : Word} {code : List (BitVec 32)}
    (h : CodeAt image base code) (idx len : Nat) (hlen : idx + len ≤ code.length) :
    CodeAt image (base + BitVec.ofNat 64 (4 * idx)) ((code.drop idx).take len) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hsubLen : ((code.drop idx).take len).length = len := by
    simp [List.length_take, List.length_drop]; omega
  have hpc : (base + BitVec.ofNat 64 (4 * idx)).toNat = base.toNat + 4 * idx := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h4i : 4 * idx < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h4i]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by omega, by omega, by rw [hsubLen]; omega, ?_⟩
  rw [hpc, show (base.toNat + 4 * idx - 0x1000) / 4 = (base.toNat - 0x1000) / 4 + idx by omega,
    ← List.drop_drop]
  obtain ⟨tail, htail⟩ := h4
  rw [← htail, List.drop_append_of_le_length (by omega)]
  exact (List.take_prefix len (code.drop idx)).trans (List.prefix_append _ _)

theorem CodeAt.fetch_at {image : Image} {base : Word} {code : List (BitVec 32)}
    (h : CodeAt image base code) (idx : Nat) (w : BitVec 32)
    (hw : code[idx]? = some w) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    fetch image s = decodeInstruction w := by
  have hidx : idx < code.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hw
    cases hw
  have hsub := CodeAt.sub h idx 1 (by omega)
  have htake : (code.drop idx).take 1 = [w] := by
    have hget : code[idx] = w := by
      rw [List.getElem?_eq_getElem hidx] at hw; exact Option.some.inj hw
    rw [List.take_one_drop_eq_of_lt_length hidx]
    simpa using hget
  rw [htake] at hsub
  exact CodeAt.fetch hsub s hpc

private theorem bv_add_right_comm (a b c : Word) : a + b + c = a + c + b := by
  rw [BitVec.add_assoc, BitVec.add_comm b c, ← BitVec.add_assoc]

def pcIndep : Instruction → Bool
  | .base (.AUIPC ..) => false
  | .base (.JAL rd _) => rd == .x0
  | .base (.JALR ..) => false
  | .base .ECALL | .base .EBREAK | .base (.CSRS _ _) => false
  | .base (.LI _ _) | .base (.MV _ _) | .base .NOP => false
  | _ => true

def allPcIndep (code : List (BitVec 32)) : Bool :=
  code.all fun w => match decodeInstruction w with
    | some i => pcIndep i
    | none => false

private theorem setPC_setReg (s : MachineState) (r : Reg) (v pc : Word) :
    (s.setPC pc).setReg r v = (s.setReg r v).setPC pc := by cases r <;> rfl
private theorem setPC_setMem (s : MachineState) (a v pc : Word) :
    (s.setPC pc).setMem a v = (s.setMem a v).setPC pc := rfl
private theorem setPC_setByte (s : MachineState) (a : Word) (b : BitVec 8) (pc : Word) :
    (s.setPC pc).setByte a b = (s.setByte a b).setPC pc := rfl
private theorem setPC_setHalfword (s : MachineState) (a : Word) (h : BitVec 16) (pc : Word) :
    (s.setPC pc).setHalfword a h = (s.setHalfword a h).setPC pc := rfl
private theorem setPC_setWord32 (s : MachineState) (a : Word) (w : BitVec 32) (pc : Word) :
    (s.setPC pc).setWord32 a w = (s.setWord32 a w).setPC pc := rfl
private theorem setPC_setPC (s : MachineState) (p1 p2 : Word) :
    (s.setPC p1).setPC p2 = s.setPC p2 := rfl
private theorem pc_setPC (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl
private theorem memoryArgumentsValid_setPC (s : MachineState) (i : Instr) (pc : Word) :
    memoryArgumentsValid (s.setPC pc) i = memoryArgumentsValid s i := by cases i <;> rfl

private theorem execInstrBr_reloc (s : MachineState) (i : Instr) (δ : Word)
    (hi : pcIndep (.base i) = true) :
    execInstrBr (s.setPC (s.pc + δ)) i =
      (execInstrBr s i).setPC ((execInstrBr s i).pc + δ) := by
  cases i <;> simp only [pcIndep] at hi
  case JAL rd off =>
    have hrd : rd = .x0 := eq_of_beq hi
    subst hrd
    simp [execInstrBr, MachineState.setReg, setPC_setPC, pc_setPC, bv_add_right_comm]
  all_goals
    first
      | exact absurd hi (by decide)
      | (simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getMem_setPC,
          MachineState.getByte, MachineState.getHalfword, MachineState.getWord32,
          setPC_setReg, setPC_setMem, setPC_setByte, setPC_setHalfword, setPC_setWord32,
          setPC_setPC, pc_setPC]
         try split_ifs <;> simp [setPC_setPC, pc_setPC, bv_add_right_comm]
         try simp [bv_add_right_comm])

theorem ordinaryStep_reloc {s t : MachineState} {i : Instruction} (δ : Word)
    (hi : pcIndep i = true) (hs : ordinaryStep s i = some t) :
    ordinaryStep (s.setPC (s.pc + δ)) i = some (t.setPC (t.pc + δ)) := by
  cases i with
  | base i =>
    cases i <;> simp only [pcIndep] at hi
    case JAL rd off =>
      have hrd : rd = .x0 := eq_of_beq hi
      subst hrd
      simp only [ordinaryStep, memoryArgumentsValid_setPC] at hs ⊢
      split_ifs at hs ⊢ with h
      injection hs with ht; subst ht
      congr 1; exact execInstrBr_reloc s (.JAL .x0 off) δ (by rfl)
    all_goals
      first
        | exact absurd hi (by decide)
        | (simp only [ordinaryStep, memoryArgumentsValid_setPC] at hs ⊢
           split_ifs at hs ⊢ with h
           injection hs with ht; subst ht
           congr 1; exact execInstrBr_reloc s _ δ rfl)
  | word op rd rs1 rs2 =>
    simp only [ordinaryStep, Option.some.injEq] at hs ⊢
    subst hs
    simp [MachineState.getReg_setPC, setPC_setReg, setPC_setPC, pc_setPC, bv_add_right_comm]
  | sraiw rd rs sh =>
    simp only [ordinaryStep, Option.some.injEq] at hs ⊢
    subst hs
    simp [MachineState.getReg_setPC, setPC_setReg, setPC_setPC, pc_setPC, bv_add_right_comm]

theorem Steps.relocate {code : List (BitVec 32)} {image : Image} {base : Word}
    (hcode : CodeAt image base code) (hindep : allPcIndep code = true)
    {s t : MachineState} {k c : Nat}
    (h : Steps ⟨code, []⟩ s k c t) :
    Steps image (s.setPC (s.pc + (base - 0x1000#64))) k c
      (t.setPC (t.pc + (base - 0x1000#64))) := by
  induction h with
  | refl u => exact Steps.refl _
  | @step u v w i k c hf hs _ ih =>
    unfold Riscv.fetch at hf
    split_ifs at hf with hpc
    cases hget : code[(u.pc.toNat - 0x1000) / 4]? with
    | none => rw [hget] at hf; cases hf
    | some word =>
      rw [hget] at hf; dsimp only at hf
      have hmem : word ∈ code := List.mem_of_getElem? hget
      have hind : pcIndep i = true := by
        have hall := List.all_eq_true.mp hindep word hmem
        simpa [hf] using hall
      set idx := (u.pc.toNat - 0x1000) / 4
      have hupc : u.pc.toNat = 0x1000 + 4 * idx := by omega
      have hidx_lt : idx < code.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hget; cases hget
      have hpc_eq : u.pc + (base - 0x1000#64) = base + BitVec.ofNat 64 (4 * idx) := by
        have hb1 := hcode.1; have hb3 := hcode.2.2.1
        have hsub_toNat : (base - 0x1000#64).toNat = base.toNat - 0x1000 := by
          rw [BitVec.toNat_sub]
          have h1000 : (0x1000#64).toNat = 0x1000 := rfl
          have hblt := base.isLt; rw [h1000]; omega
        have h4i : 4 * idx < 2 ^ 64 := by omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hsub_toNat, hupc, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt h4i]
        have heq : 0x1000 + 4 * idx + (base.toNat - 0x1000) = base.toNat + 4 * idx := by omega
        rw [heq]
      have hf' : fetch image (u.setPC (u.pc + (base - 0x1000#64))) = some i := by
        rw [CodeAt.fetch_at hcode idx word hget _ hpc_eq, hf]
      exact Steps.step hf' (ordinaryStep_reloc (base - 0x1000#64) hind hs) ih

theorem E.eval_setPC (s : MachineState) (pc : Word) (e : E) :
    e.eval (s.setPC pc) = e.eval s := by
  induction e with
  | c _ => rfl
  | reg r => exact MachineState.getReg_setPC
  | ld a ih => simp [E.eval, ih]
  | un _ a ih => simp [E.eval, ih]
  | bin _ a b iha ihb => simp [E.eval, iha, ihb]
  | ite _ x y a b ihx ihy iha ihb => simp [E.eval, ihx, ihy, iha, ihb]

theorem Addr.eval_setPC (s : MachineState) (pc : Word) (a : Addr) :
    a.eval (s.setPC pc) = a.eval s := by
  rcases a with ⟨_ | b, off⟩
  · rfl
  · simp [Addr.eval, E.eval_setPC]

theorem memEval_setPC (s : MachineState) (pc : Word) (ws : SymMem) (a : Word) :
    memEval (s.setPC pc) ws a = memEval s ws a := by
  induction ws with
  | nil => rfl
  | cons p ws ih => rcases p with ⟨k, v⟩; simp [memEval, Addr.eval_setPC, E.eval_setPC, ih]

theorem Oblig.holds_setPC (s : MachineState) (pc : Word) (o : Oblig) :
    o.holds (s.setPC pc) ↔ o.holds s := by
  cases o <;> simp [Oblig.holds, Addr.eval_setPC, E.eval_setPC]

theorem Oblig.all_setPC (s : MachineState) (pc : Word) (os : List Oblig) :
    Oblig.all (s.setPC pc) os ↔ Oblig.all s os := by
  simp [Oblig.all_iff, Oblig.holds_setPC]

theorem SymState.toState_setPC_base (σ : SymState) (s : MachineState) (pc₀ pc₁ : Word) :
    σ.toState (s.setPC pc₀) pc₁ = σ.toState s pc₁ := by
  apply MachineState.ext' <;> try rfl
  · funext r; simp only [SymState.toState, E.eval_setPC]; split_ifs <;> rfl
  · funext a; exact memEval_setPC s pc₀ σ.mem a

theorem symRun_reloc {cfg : Config} {image : Image} {sub : List (BitVec 32)} {pc : Word}
    {fuel : Nat} {r : Result}
    (hrun : symRun cfg sub 0x1000#64 fuel = some r)
    (hindep : allPcIndep sub = true)
    (hcode : CodeAt image pc sub)
    (s : MachineState) (hpc : s.pc = pc) (hobl : r.obligs s) :
    Steps image s r.steps r.cycles (r.st.toState s (r.pc.eval s + (pc - 0x1000#64))) := by
  have hbound : 0x1000 + 4 * sub.length < 2 ^ 64 := by
    have := hcode.1; have := hcode.2.2.1; omega
  have hsteps := symRun_sound hrun (CodeAt.self sub hbound) (s.setPC 0x1000#64) rfl
    ((Oblig.all_setPC s 0x1000#64 r.st.obl).mpr hobl)
  have hrel := Steps.relocate hcode hindep hsteps
  have hstart : (s.setPC 0x1000#64).setPC ((s.setPC 0x1000#64).pc + (pc - 0x1000#64)) = s := by
    change s.setPC (0x1000#64 + (pc - 0x1000#64)) = s
    rw [show (0x1000#64 + (pc - 0x1000#64)) = pc by rw [BitVec.add_comm, BitVec.sub_add_cancel], ← hpc]
    cases s; rfl
  have hend : (r.toState (s.setPC 0x1000#64)).setPC
      ((r.toState (s.setPC 0x1000#64)).pc + (pc - 0x1000#64)) =
      r.st.toState s (r.pc.eval s + (pc - 0x1000#64)) := by
    simp only [Result.toState, SymState.toState_setPC, SymState.toState_pc, E.eval_setPC,
      SymState.toState_setPC_base]
  rw [hstart, hend] at hrel
  exact hrel

theorem pathRun_reloc {cfg : Config} {image : Image} {sub : List (BitVec 32)} {pc stop : Word}
    {fuel : Nat} {r : Result}
    (hrun : pathRun cfg ⟨sub, []⟩ stop fuel 0x1000#64 SymState.init = some r)
    (hindep : allPcIndep sub = true)
    (hcode : CodeAt image pc sub)
    (s : MachineState) (hpc : s.pc = pc) (hobl : r.obligs s) :
    Steps image s r.steps r.cycles (r.st.toState s (r.pc.eval s + (pc - 0x1000#64))) := by
  have hsteps := (pathRun_sound cfg ⟨sub, []⟩ stop (s.setPC 0x1000#64) fuel 0x1000#64
    SymState.init r hrun ((Oblig.all_iff _ _).mp ((Oblig.all_setPC s 0x1000#64 r.st.obl).mpr hobl))).1
  have hinit : SymState.init.toState (s.setPC 0x1000#64) 0x1000#64 = s.setPC 0x1000#64 :=
    SymState.init_toState (s.setPC 0x1000#64)
  rw [hinit] at hsteps
  have hrel := Steps.relocate hcode hindep hsteps
  have hstart : (s.setPC 0x1000#64).setPC ((s.setPC 0x1000#64).pc + (pc - 0x1000#64)) = s := by
    change s.setPC (0x1000#64 + (pc - 0x1000#64)) = s
    rw [show (0x1000#64 + (pc - 0x1000#64)) = pc by rw [BitVec.add_comm, BitVec.sub_add_cancel], ← hpc]
    cases s; rfl
  have hend : (r.toState (s.setPC 0x1000#64)).setPC
      ((r.toState (s.setPC 0x1000#64)).pc + (pc - 0x1000#64)) =
      r.st.toState s (r.pc.eval s + (pc - 0x1000#64)) := by
    simp only [Result.toState, SymState.toState_setPC, SymState.toState_pc, E.eval_setPC,
      SymState.toState_setPC_base]
  rw [hstart, hend] at hrel
  exact hrel

/-! ### Global base register `gp` (`x3 = GP`)

`rodec` sets `gp` once (`Rodec.sign_rodec` / `Rodec.verify_rodec`); no other instruction writes `x3`, and `x3`
is in no clobber list, so `s.getReg .x3 = GP` flows through every `RegsPreserved` chain (`gp3` below).
Blocks addressing through `gp` run from `SymState.initGp`, where `x3` is the constant `GP`, so
`addi rd, gp, off` folds to the same constant `E` as the former `lui`/`addi` pair; at the end `x3` is put back
to `.reg .x3` (`SymState.unGp`), so results look exactly like `symRun` results (`regFilePreserved` etc.). -/

/-- Value of the global base register `gp` (`x3`). -/
abbrev GP : Word := 0x17ff#64

/-- Initial symbolic state with `x3` pinned to the constant `GP`. -/
def SymState.initGp : SymState := ⟨RegFile.init.set .x3 (.c GP), [], []⟩

/-- Put `x3 = .c GP` back to `.reg .x3` (sound given `s.getReg .x3 = GP`). -/
def SymState.unGp (σ : SymState) : SymState :=
  if E.beq (σ.regs.get .x3) (.c GP) then { σ with regs := σ.regs.set .x3 (.reg .x3) } else σ

/-- `symRun` from `SymState.initGp`, with `x3` put back by `SymState.unGp`. -/
def symRunGp (cfg : Config) (code : List (BitVec 32)) (pc : Word) (fuel : Nat) : Option Result :=
  (symRunAux cfg code pc fuel SymState.initGp).map fun r => { r with st := SymState.unGp r.st }

theorem SymState.initGp_toState (s : MachineState) (h3 : s.getReg .x3 = GP) :
    SymState.initGp.toState s s.pc = s := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  case x3 => exact h3.symm
  all_goals rfl

theorem SymState.unGp_obl (σ : SymState) : (SymState.unGp σ).obl = σ.obl := by
  unfold SymState.unGp; split <;> rfl

theorem SymState.unGp_toState (σ : SymState) (s : MachineState) (pc : Word) (h3 : s.getReg .x3 = GP) :
    (SymState.unGp σ).toState s pc = σ.toState s pc := by
  unfold SymState.unGp
  split
  · rename_i hb
    have hx3 : σ.regs.get .x3 = .c GP := E.beq_eq hb
    apply MachineState.ext' <;> try rfl
    funext r
    by_cases hr : r = .x3
    · subst hr
      change (((σ.regs.set .x3 (.reg .x3)).get .x3).eval s) = (σ.regs.get .x3).eval s
      rw [RegFile.get_set_self _ _ (by decide), hx3]; exact h3
    · change (if r = .x0 then s.regs .x0 else ((σ.regs.set .x3 (.reg .x3)).get r).eval s) =
        (if r = .x0 then s.regs .x0 else (σ.regs.get r).eval s)
      rw [RegFile.get_set_ne _ _ hr]
  · rfl

private theorem reloc_start (s : MachineState) (pc : Word) (hpc : s.pc = pc) :
    (s.setPC 0x1000#64).setPC ((s.setPC 0x1000#64).pc + (pc - 0x1000#64)) = s := by
  change s.setPC (0x1000#64 + (pc - 0x1000#64)) = s
  rw [show (0x1000#64 + (pc - 0x1000#64)) = pc by rw [BitVec.add_comm, BitVec.sub_add_cancel], ← hpc]
  cases s; rfl

private theorem reloc_end (r : Result) (s : MachineState) (pc : Word) :
    (r.toState (s.setPC 0x1000#64)).setPC
      ((r.toState (s.setPC 0x1000#64)).pc + (pc - 0x1000#64)) =
      r.st.toState s (r.pc.eval s + (pc - 0x1000#64)) := by
  simp only [Result.toState, SymState.toState_setPC, SymState.toState_pc, E.eval_setPC,
    SymState.toState_setPC_base]

/-- `symRun_reloc` for a block run by `symRunGp`, given `x3 = GP` at entry. -/
theorem symRunGp_reloc {cfg : Config} {image : Image} {sub : List (BitVec 32)} {pc : Word}
    {fuel : Nat} {r : Result}
    (hrun : symRunGp cfg sub 0x1000#64 fuel = some r)
    (hindep : allPcIndep sub = true)
    (hcode : CodeAt image pc sub)
    (s : MachineState) (hpc : s.pc = pc) (hobl : r.obligs s) (h3 : s.getReg .x3 = GP) :
    Steps image s r.steps r.cycles (r.st.toState s (r.pc.eval s + (pc - 0x1000#64))) := by
  unfold symRunGp at hrun
  obtain ⟨r0, hrun0, rfl⟩ := Option.map_eq_some_iff.mp hrun
  have hobl0 : Oblig.all s r0.st.obl := by rw [← SymState.unGp_obl]; exact hobl
  have hbound : 0x1000 + 4 * sub.length < 2 ^ 64 := by
    have := hcode.1; have := hcode.2.2.1; omega
  have hsteps := (symRunAux_sound cfg ⟨sub, []⟩ (s.setPC 0x1000#64) sub 0x1000#64 fuel
    SymState.initGp r0 hrun0 (CodeAt.self sub hbound)
    ((Oblig.all_iff _ _).mp ((Oblig.all_setPC s 0x1000#64 r0.st.obl).mpr hobl0))).1
  have hinit : SymState.initGp.toState (s.setPC 0x1000#64) 0x1000#64 = s.setPC 0x1000#64 :=
    SymState.initGp_toState (s.setPC 0x1000#64) (by rw [MachineState.getReg_setPC]; exact h3)
  rw [hinit] at hsteps
  have hrel := Steps.relocate hcode hindep hsteps
  rw [reloc_start s pc hpc, reloc_end r0 s pc] at hrel
  change Steps image s r0.steps r0.cycles ((SymState.unGp r0.st).toState s (r0.pc.eval s + (pc - 0x1000#64)))
  rw [SymState.unGp_toState _ _ _ h3]
  exact hrel

/-- `pathRun_reloc` for a path run from `SymState.initGp`, given `x3 = GP` at entry. -/
theorem pathRunGp_reloc {cfg : Config} {image : Image} {sub : List (BitVec 32)} {pc stop : Word}
    {fuel : Nat} {r : Result}
    (hrun : pathRun cfg ⟨sub, []⟩ stop fuel 0x1000#64 SymState.initGp = some r)
    (hindep : allPcIndep sub = true)
    (hcode : CodeAt image pc sub)
    (s : MachineState) (hpc : s.pc = pc) (hobl : r.obligs s) (h3 : s.getReg .x3 = GP) :
    Steps image s r.steps r.cycles (r.st.toState s (r.pc.eval s + (pc - 0x1000#64))) := by
  have hsteps := (pathRun_sound cfg ⟨sub, []⟩ stop (s.setPC 0x1000#64) fuel 0x1000#64
    SymState.initGp r hrun ((Oblig.all_iff _ _).mp ((Oblig.all_setPC s 0x1000#64 r.st.obl).mpr hobl))).1
  have hinit : SymState.initGp.toState (s.setPC 0x1000#64) 0x1000#64 = s.setPC 0x1000#64 :=
    SymState.initGp_toState (s.setPC 0x1000#64) (by rw [MachineState.getReg_setPC]; exact h3)
  rw [hinit] at hsteps
  have hrel := Steps.relocate hcode hindep hsteps
  rw [reloc_start s pc hpc, reloc_end r s pc] at hrel
  exact hrel

theorem decode_ret : decodeInstruction 0x00008067#32 = some (.base (.JALR .x0 .x1 0#12)) := rfl
theorem decode_ecall : decodeInstruction 0x00000073#32 = some (.base .ECALL) := rfl

theorem Steps.of_ret {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x00008067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc, decode_ret]
  have hs : ordinaryStep s (.base (.JALR .x0 .x1 0#12)) =
      some (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_jal_ra {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x1 off))) :
    Steps image s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x1 off)) =
      some ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem accessValid_of_nat (a : Word) (w : Nat) (h1 : a.toNat + w ≤ MEMORY_BYTES)
    (h2 : a.toNat % w = 0) : accessValid a w = true := by
  unfold accessValid rangeValid; simp [h1, h2]

theorem Steps.of_lbu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LBU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LBU rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_sb {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SB rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setByte (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 8)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SB rs1 rs2 off)) =
      some ((s.setByte (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 8)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

/-! ============================================================================
    SECTION 3: Frame, BitVec, Memory, `writeHash`, `readBuffer`, `initialState`
    ============================================================================ -/

theorem nat_lor_eq_add_of_shift {a b k : Nat} (ha : a < 2 ^ k) :
    (a ||| (b <<< k)) = a + b * 2 ^ k := by
  rw [Nat.shiftLeft_eq]
  have h1 : ∀ n, Nat.testBit (a ||| b * 2 ^ k) n = Nat.testBit (a + b * 2 ^ k) n := by
    intro n; rw [Nat.testBit_or]
    by_cases hn : n < k
    · have hpow : 2 ^ k = 2 ^ (k - n) * 2 ^ n := by rw [← pow_add, show k - n + n = k by omega]
      obtain ⟨q, hq⟩ : 2 ∣ 2 ^ (k - n) := dvd_pow_self 2 (by omega)
      have hbmul : Nat.testBit (b * 2 ^ k) n = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow, ← Nat.mul_assoc,
          Nat.mul_div_cancel _ (by positivity), hq, Nat.one_and_eq_mod_two,
          show b * (2 * q) = 2 * (b * q) by ring, Nat.mul_mod_right]; rfl
      have hadd : Nat.testBit (a + b * 2 ^ k) n = Nat.testBit a n := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity), hq,
          Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two,
          show b * (2 * q) = 2 * (b * q) by ring, Nat.add_mul_mod_self_left]
      rw [hbmul, Bool.or_false, hadd]
    · have ha0 : Nat.testBit a n = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
      have hadd : Nat.testBit (a + b * 2 ^ k) n = Nat.testBit (b * 2 ^ k) n := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, show k + (n - k) = n by omega]
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ha, Nat.zero_add,
          Nat.mul_div_cancel _ (by positivity)]
      rw [ha0, Bool.false_or, hadd]
  exact Nat.eq_of_testBit_eq h1

theorem bv_or_shift_eq_add {a b k : Nat} (ha : a < 2 ^ k) (hk : k ≤ 64)
    (hb : b * 2 ^ k < 2 ^ 64) :
    (BitVec.ofNat 64 a) ||| ((BitVec.ofNat 64 b) <<< k) = BitVec.ofNat 64 (a + b * 2 ^ k) := by
  have halt : a < 2 ^ 64 := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hk)
  have hblt : b < 2 ^ 64 := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right b (by omega)) hb
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt halt, Nat.mod_eq_of_lt hblt,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb, ← Nat.shiftLeft_eq, nat_lor_eq_add_of_shift ha]
  have hsum : a + b * 2 ^ k < 2 ^ 64 := by
    obtain ⟨q, hq⟩ : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hk
    rw [hq] at hb ⊢
    have : b < q := by nlinarith [Nat.one_le_pow k 2 (by decide)]
    nlinarith [Nat.one_le_pow k 2 (by decide)]
  rw [Nat.shiftLeft_eq]
  exact (Nat.mod_eq_of_lt hsum).symm

theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]

theorem bv_ofNat_sub {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  have h1 : 2 ^ 64 - b + a = (a - b) + 2 ^ 64 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem bv_add_neg_one {n : Nat} (hn : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := by
  have hneg : (0xffffffffffffffff#64 : Word) = -BitVec.ofNat 64 1 := rfl
  rw [hneg, ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) hn]
  simp

theorem bv_ofNat_toNat_of_lt {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem bv_shl_shr_toNat (x : Word) (k : Nat) (hk : k < 64) :
    ((x <<< k) >>> k).toNat = x.toNat % 2 ^ (64 - k) := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h64 : (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
  rw [h64, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (by positivity)]

theorem bv_shl_shr_eq_zext {k : Nat} (hk : k < 64) (x : Word) :
    (x <<< k) >>> k = (x.extractLsb' 0 (64 - k)).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_shl_shr_toNat x k hk, BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem bv_reloc_pc (base off₁ off₂ : Word) :
    (0x1000#64 + off₂) + ((base + off₁) - 0x1000#64) = base + (off₁ + off₂) := by
  rw [BitVec.add_comm 0x1000#64 off₂, BitVec.add_assoc, BitVec.add_comm 0x1000#64,
    BitVec.sub_add_cancel, BitVec.add_comm off₂, BitVec.add_assoc]

theorem bv_reloc_pc0 (base off₂ : Word) :
    (0x1000#64 + off₂) + (base - 0x1000#64) = base + off₂ := by
  simpa using bv_reloc_pc base 0#64 off₂

theorem bv_reloc_eq (base x d : Word) (h : x = 0x1000#64 + d) :
    x + (base - 0x1000#64) = base + d := by
  rw [h]; exact bv_reloc_pc0 base d

theorem bv_reloc_off (base off₁ x d : Word) (h : off₁ + (x - 0x1000#64) = d) :
    x + ((base + off₁) - 0x1000#64) = base + d := by
  have hx : x = 0x1000#64 + (x - 0x1000#64) := by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  conv_lhs => rw [hx]
  rw [bv_reloc_pc base off₁ (x - 0x1000#64), h]

theorem rv64_remu_5_toNat (w : Word) : (rv64_remu w 5#64).toNat = w.toNat % 5 := by
  unfold rv64_remu
  have hne : (5#64 == 0#64) = false := by decide
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_umod]; rfl

theorem quintOf_rv64 (a : BitVec 256) :
    rv64_remu (rv64_remu (a.extractLsb' 128 64) 5#64 + rv64_remu (a.extractLsb' 192 64) 5#64) 5#64 =
      quint64 (quintOf a) := by
  apply BitVec.eq_of_toNat_eq
  rw [rv64_remu_5_toNat, BitVec.toNat_add, rv64_remu_5_toNat, rv64_remu_5_toNat, quint64_toNat]
  have h1 : (a.extractLsb' 128 64).toNat % 5 < 5 := Nat.mod_lt _ (by decide)
  have h2 : (a.extractLsb' 192 64).toNat % 5 < 5 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (by omega : (a.extractLsb' 128 64).toNat % 5 + (a.extractLsb' 192 64).toNat % 5 < 2 ^ 64)]
  rfl

theorem rv64_remu_const_toNat (w : Word) (n : Nat) (hn0 : 0 < n) (hn : n < 2 ^ 64) :
    (rv64_remu w (BitVec.ofNat 64 n)).toNat = w.toNat % n := by
  unfold rv64_remu
  have hne : (BitVec.ofNat 64 n == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h; have := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hn] at this; simp at this; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_umod, bv_ofNat_toNat_of_lt hn]

theorem rv64_divu_const_toNat (w : Word) (n : Nat) (hn0 : 0 < n) (hn : n < 2 ^ 64) :
    (rv64_divu w (BitVec.ofNat 64 n)).toNat = w.toNat / n := by
  unfold rv64_divu
  have hne : (BitVec.ofNat 64 n == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h; have := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hn] at this; simp at this; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_udiv, bv_ofNat_toNat_of_lt hn]

/-- Radix-155 node-map word: `((w1 << (64-k)) >> (64-k)) | ((w2 %u 155) /u 5) << k`, i.e.
    `(w1 mod 2^k) + 2^k * ((w2 % 155) / 5)` for `k ≥ 5`. -/
theorem node155_hi_toNat (w1 w2 : Word) (k : Nat) (hk3 : 5 ≤ k) (hk : k ≤ 59) :
    (((w1 <<< (64 - k)) >>> (64 - k)) |||
      (rv64_divu (rv64_remu w2 (BitVec.ofNat 64 155)) (BitVec.ofNat 64 5) <<< k)).toNat =
      w1.toNat % 2 ^ k + 2 ^ k * (w2.toNat % 155 / 5) := by
  rw [BitVec.toNat_or, bv_shl_shr_toNat w1 (64 - k) (by omega), show 64 - (64 - k) = k by omega,
    BitVec.toNat_shiftLeft, rv64_divu_const_toNat _ 5 (by decide) (by decide),
    rv64_remu_const_toNat _ 155 (by decide) (by decide)]
  have ht : w2.toNat % 155 / 5 < 32 := by omega
  have h8 : w2.toNat % 155 / 5 * 2 ^ k < 2 ^ 64 := by
    have h3 : 2 ^ k ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) (by omega)
    calc w2.toNat % 155 / 5 * 2 ^ k < 32 * 2 ^ k := by
          exact Nat.mul_lt_mul_of_pos_right ht (by positivity)
      _ ≤ 32 * 2 ^ 59 := Nat.mul_le_mul_left _ h3
      _ = 2 ^ 64 := by norm_num
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt h8, ← Nat.shiftLeft_eq,
    nat_lor_eq_add_of_shift (Nat.mod_lt _ (by positivity))]
  ring

theorem loNodeC_hi_rv64 (a : BitVec 256) :
    (((a.extractLsb' 64 64) <<< 7) >>> 7) |||
      (rv64_divu (rv64_remu (a.extractLsb' 128 64) (BitVec.ofNat 64 155)) (BitVec.ofNat 64 5) <<< 57) =
      (loNodeC a).2.1.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have hn := node155_hi_toNat (a.extractLsb' 64 64) (a.extractLsb' 128 64) 57 (by decide) (by decide)
  simp only [Nat.reduceSub] at hn
  rw [hn]
  have ht : top155Of a / 5 < 32 := by have := top155Of_lt a; omega
  have hlo : (a.extractLsb' 64 57).toNat < 2 ^ 57 := (a.extractLsb' 64 57).isLt
  have hsum : (a.extractLsb' 64 57).toNat + 2 ^ 57 * (top155Of a / 5) < 2 ^ 62 := by omega
  simp only [loNodeC, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hsum, Nat.mod_eq_of_lt (lt_trans hsum (by decide) : _ < 2 ^ 64)]
  simp only [top155Of, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 57 ≤ 64))]

theorem loNodeM_hi_rv64 (a : BitVec 256) :
    (((a.extractLsb' 64 64) <<< 8) >>> 8) |||
      (rv64_divu (rv64_remu (a.extractLsb' 128 64) (BitVec.ofNat 64 155)) (BitVec.ofNat 64 5) <<< 56) =
      (loNodeM a).2.1.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have hn := node155_hi_toNat (a.extractLsb' 64 64) (a.extractLsb' 128 64) 56 (by decide) (by decide)
  simp only [Nat.reduceSub] at hn
  rw [hn]
  have ht : top155Of a / 5 < 32 := by have := top155Of_lt a; omega
  have hlo : (a.extractLsb' 64 56).toNat < 2 ^ 56 := (a.extractLsb' 64 56).isLt
  have hsum : (a.extractLsb' 64 56).toNat + 2 ^ 56 * (top155Of a / 5) < 2 ^ 61 := by omega
  simp only [loNodeM, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hsum, Nat.mod_eq_of_lt (lt_trans hsum (by decide) : _ < 2 ^ 64)]
  simp only [top155Of, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 56 ≤ 64))]

/-- Radix-155 quint: `(w2 %u 155) %u 5 = top155Of a % 5`. -/
theorem top155_quint_rv64 (a : BitVec 256) :
    rv64_remu (rv64_remu (a.extractLsb' 128 64) (BitVec.ofNat 64 155)) (BitVec.ofNat 64 5) =
      quint64 (loNodeC a).2.2 := by
  apply BitVec.eq_of_toNat_eq
  rw [rv64_remu_const_toNat _ 5 (by decide) (by decide),
    rv64_remu_const_toNat _ 155 (by decide) (by decide), quint64_toNat]
  rfl

theorem top155_quintM_rv64 (a : BitVec 256) :
    rv64_remu (rv64_remu (a.extractLsb' 128 64) (BitVec.ofNat 64 155)) (BitVec.ofNat 64 5) =
      quint64 (loNodeM a).2.2 := top155_quint_rv64 a

/-- WOTS digest parse (old Merkle map, `digestNodeM`): `(w1 << 3) >> 3 = w1 mod 2^61`. -/
theorem digestNodeM_hi_rv64 (a : BitVec 256) :
    ((a.extractLsb' 64 64) <<< 3) >>> 3 = (digestNodeM a).2.1.zeroExtend 64 := by
  rw [bv_shl_shr_eq_zext (by decide)]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [digestNodeM, BitVec.getLsbD_extractLsb', hi, show i < 64 by omega]

theorem extractByte_getLsbD (w : Word) (pos i : Nat) :
    (extractByte w pos).getLsbD i = (decide (i < 8) && w.getLsbD (pos * 8 + i)) := by
  unfold extractByte
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    Nat.add_comm]

private theorem getLsbD_mask8 (j : Nat) (hj : j < 64) : (0xFF#64).getLsbD j = decide (j < 8) := by
  have : 0xFF#64 = BitVec.ofNat 64 (2 ^ 8 - 1) := rfl
  rw [this, BitVec.getLsbD_ofNat]; simp only [hj, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]

theorem replaceByte_getLsbD (w : Word) (pos : Nat) (b : BitVec 8) (hpos : pos < 8)
    (j : Nat) (hj : j < 64) :
    (replaceByte w pos b).getLsbD j =
      if pos * 8 ≤ j ∧ j < pos * 8 + 8 then b.getLsbD (j - pos * 8) else w.getLsbD j := by
  unfold replaceByte
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hj,
    decide_true, Bool.true_and]
  by_cases h1 : pos * 8 ≤ j
  · have hsublt : j - pos * 8 < 64 := by omega
    have hnotlt : ¬ (j < pos * 8) := by omega
    rw [getLsbD_mask8 (j - pos * 8) hsublt]
    by_cases h2 : j < pos * 8 + 8
    · simp [h1, h2, hnotlt, hsublt, show j - pos * 8 < 8 by omega]
    · have hb0 : b.getLsbD (j - pos * 8) = false := BitVec.getLsbD_of_ge b _ (by omega)
      simp [h1, h2, hnotlt, show ¬ (j - pos * 8 < 8) by omega, hb0]
  · simp [h1, show j < pos * 8 by omega]

theorem extractByte_replaceByte_eq (w : Word) (pos : Nat) (b : BitVec 8) (hpos : pos < 8) :
    extractByte (replaceByte w pos b) pos = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractByte_getLsbD, replaceByte_getLsbD w pos b hpos (pos * 8 + i) (by omega)]; simp [hi]

theorem extractByte_replaceByte_ne (w : Word) (pos₁ pos₂ : Nat) (b : BitVec 8)
    (h1 : pos₁ < 8) (h2 : pos₂ < 8) (hne : pos₁ ≠ pos₂) :
    extractByte (replaceByte w pos₁ b) pos₂ = extractByte w pos₂ := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractByte_getLsbD, extractByte_getLsbD, replaceByte_getLsbD w pos₁ b h1 (pos₂ * 8 + i) (by omega)]
  have hnot : ¬ (pos₁ * 8 ≤ pos₂ * 8 + i ∧ pos₂ * 8 + i < pos₁ * 8 + 8) := by omega
  simp [hi, hnot]

theorem byteOffset_lt_8 (a : Word) : byteOffset a < 8 := by
  rw [byteOffset_eq]; exact Nat.mod_lt _ (by decide)

theorem alignToDword_add_byteOffset (a : Word) :
    (alignToDword a).toNat + byteOffset a = a.toNat := by
  rw [alignToDword_toNat, byteOffset_eq]; omega

theorem getByte_setByte_eq (s : MachineState) (a : Word) (b : BitVec 8) :
    (s.setByte a b).getByte a = b := by
  simp only [MachineState.getByte, MachineState.setByte, MachineState.getMem_setMem_eq]
  exact extractByte_replaceByte_eq _ _ _ (byteOffset_lt_8 a)

theorem getByte_setByte_ne (s : MachineState) (a a' : Word) (b : BitVec 8) (hne : a' ≠ a) :
    (s.setByte a b).getByte a' = s.getByte a' := by
  simp only [MachineState.getByte, MachineState.setByte]
  by_cases hal : alignToDword a' = alignToDword a
  · rw [hal, MachineState.getMem_setMem_eq]
    have hbo : byteOffset a ≠ byteOffset a' := by
      intro hbo; apply hne; apply BitVec.eq_of_toNat_eq
      have h1 := alignToDword_add_byteOffset a; have h2 := alignToDword_add_byteOffset a'
      rw [hal] at h2; omega
    rw [extractByte_replaceByte_ne _ _ _ _ (byteOffset_lt_8 a) (byteOffset_lt_8 a') hbo]
  · rw [MachineState.getMem_setMem_ne hal]

theorem getMem_setByte_ne (s : MachineState) (a : Word) (b : BitVec 8) (wa : Word)
    (hne : wa ≠ alignToDword a) : (s.setByte a b).getMem wa = s.getMem wa := by
  simp [MachineState.setByte, MachineState.getMem_setMem_ne hne]

/-! ### `RegsPreserved` and `MemEqOutside` -/

def RegsPreserved (clobbered : List Reg) (s t : MachineState) : Prop :=
  ∀ r : Reg, r ∉ clobbered → t.getReg r = s.getReg r

theorem RegsPreserved.refl (clob : List Reg) (s : MachineState) : RegsPreserved clob s s := fun _ _ => rfl

theorem RegsPreserved.trans {c₁ c₂ c : List Reg} {s t u : MachineState}
    (h₁ : RegsPreserved c₁ s t) (h₂ : RegsPreserved c₂ t u)
    (hc₁ : ∀ r ∈ c₁, r ∈ c) (hc₂ : ∀ r ∈ c₂, r ∈ c) : RegsPreserved c s u := fun r hr =>
  (h₂ r (fun hm => hr (hc₂ r hm))).trans (h₁ r (fun hm => hr (hc₁ r hm)))

theorem RegsPreserved.mono {c₁ c₂ : List Reg} {s t : MachineState}
    (h : RegsPreserved c₁ s t) (hsub : ∀ r ∈ c₁, r ∈ c₂) : RegsPreserved c₂ s t :=
  fun r hr => h r (fun hm => hr (hsub r hm))

private def allNonZeroRegs : List Reg :=
  [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15,
   .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

private theorem mem_allNonZeroRegs {r : Reg} (h : r ≠ .x0) : r ∈ allNonZeroRegs := by
  cases r <;> first | exact absurd rfl h | decide

def regFilePreserved (clob : List Reg) (rf : RegFile) : Bool :=
  allNonZeroRegs.all fun r => decide (r ∈ clob) || E.beq (rf.get r) (.reg r)

theorem SymState.regsPreserved {clob : List Reg} {st : SymState}
    (h : regFilePreserved clob st.regs = true) (s : MachineState) (pc : Word) :
    RegsPreserved clob s (st.toState s pc) := by
  intro r hr
  by_cases h0 : r = .x0
  · subst h0; simp [MachineState.getReg]
  · have hall := (List.all_eq_true.mp h) r (mem_allNonZeroRegs h0)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
    rcases hall with hin | heq
    · exact absurd hin hr
    · rw [SymState.toState_getReg, E.beq_eq heq]; rfl

/-- `x3 = GP` carried along `RegsPreserved` (no clobber list contains `x3`). -/
theorem RegsPreserved.gp {clob : List Reg} {s t : MachineState} (h : RegsPreserved clob s t)
    (h3 : s.getReg .x3 = GP) (hc : Reg.x3 ∉ clob := by decide) : t.getReg .x3 = GP :=
  (h .x3 hc).trans h3

/-! `gp3`: closes `t.getReg .x3 = GP` from the context by chaining `RegsPreserved` facts, `setPC`, `setReg`
(of another register) and `writeHash` back to a hypothesis `s.getReg .x3 = GP`. -/
theorem gp3_regs {clob : List Reg} {s t : MachineState} (h : RegsPreserved clob s t)
    (hc : clob.contains .x3 = false) (h3 : s.getReg .x3 = GP) : t.getReg .x3 = GP :=
  (h .x3 (fun hm => by simp at hc; exact hc hm)).trans h3
theorem gp3_setPC {s : MachineState} {p : Word} (h3 : s.getReg .x3 = GP) :
    (s.setPC p).getReg .x3 = GP := by rw [MachineState.getReg_setPC]; exact h3
theorem gp3_setReg {s : MachineState} {rd : Reg} {v : Word} (hrd : (rd == .x3) = false)
    (h3 : s.getReg .x3 = GP) : (s.setReg rd v).getReg .x3 = GP := by
  rw [MachineState.getReg_setReg_ne s rd .x3 v (fun h => by simp [h] at hrd)]; exact h3

theorem setPC_regsPreserved (clob : List Reg) (s : MachineState) (p : Word) :
    RegsPreserved clob s (s.setPC p) := fun _ _ => MachineState.getReg_setPC

theorem writeHash_regsPreserved (clob : List Reg) (s : MachineState) (a : BitVec 256) :
    RegsPreserved clob s (writeHash s a) := fun r _ => by cases r <;> rfl

theorem gp3_writeHash {s : MachineState} {a : BitVec 256} (h3 : s.getReg .x3 = GP) :
    (writeHash s a).getReg .x3 = GP :=
  (writeHash_regsPreserved [] s a .x3 (by simp)).trans h3

theorem gp3_toState {σ : SymState} {s : MachineState} {pc : Word}
    (hσ : E.beq (σ.regs.get .x3) (.reg .x3) = true) (h3 : s.getReg .x3 = GP) :
    (σ.toState s pc).getReg .x3 = GP := by
  rw [SymState.toState_getReg, E.beq_eq hσ]; exact h3

/-- Close `t.getReg .x3 = GP`: a hypothesis; else step back along a `RegsPreserved _ u t` hypothesis
(clobber list checked by `decide`); else peel `setPC`, `setReg` of another register, `writeHash`, or a
`SymState.toState` leaving `x3` alone.  Matching is reducible-only, so no machine state gets unfolded. -/
syntax "gp3" : tactic
macro_rules
  | `(tactic| gp3) => `(tactic| first
      | with_reducible assumption
      | with_reducible exact gp3_regs (by assumption) (by decide) (by gp3)
      | with_reducible exact gp3_setPC (by gp3)
      | with_reducible exact gp3_writeHash (by gp3)
      | with_reducible exact gp3_setReg (by decide) (by gp3)
      | with_reducible exact gp3_toState (by decide) (by gp3))

theorem setReg_regsPreserved {clob : List Reg} {rd : Reg} (hrd : rd ∈ clob)
    (s : MachineState) (v : Word) : RegsPreserved clob s (s.setReg rd v) := fun r hr => by
  rw [MachineState.getReg_setReg_ne s rd r v (fun h => hr (h ▸ hrd))]

def MemEqOutside (ranges : List (Nat × Nat)) (s t : MachineState) : Prop :=
  ∀ a : Word, (∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → t.getMem a = s.getMem a

theorem MemEqOutside.refl (ranges : List (Nat × Nat)) (s : MachineState) :
    MemEqOutside ranges s s := fun _ _ => rfl

theorem MemEqOutside.trans {ranges : List (Nat × Nat)} {s t u : MachineState}
    (h₁ : MemEqOutside ranges s t) (h₂ : MemEqOutside ranges t u) :
    MemEqOutside ranges s u := fun a ha => (h₂ a ha).trans (h₁ a ha)

theorem MemEqOutside.mono {r₁ r₂ : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r₁ s t)
    (hsub : ∀ a : Word, (∀ rng ∈ r₂, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) →
      ∀ rng ∈ r₁, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) :
    MemEqOutside r₂ s t := fun a ha => h a (hsub a ha)

theorem memEval_eq_of_ne (s : MachineState) (ws : SymMem) (a : Word)
    (h : ∀ kv ∈ ws, a ≠ kv.1.eval s) : memEval s ws a = s.getMem a := by
  induction ws with
  | nil => rfl
  | cons kv ws ih =>
    simp only [memEval]
    rw [if_neg (h kv (by simp))]
    exact ih (fun kv' hkv' => h kv' (by simp [hkv']))

theorem SymState.memEqOutside {ranges : List (Nat × Nat)} {st : SymState}
    (s : MachineState) (pc : Word)
    (h : ∀ kv ∈ st.mem, ∀ a : Word,
      (∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → a ≠ kv.1.eval s) :
    MemEqOutside ranges s (st.toState s pc) := fun a ha => by
  rw [SymState.toState_getMem]
  exact memEval_eq_of_ne s st.mem a (fun kv hkv => h kv hkv a ha)

theorem SymState.memEq_of_nil {st : SymState} (h : st.mem = []) (s : MachineState) (pc : Word) :
    ∀ a, (st.toState s pc).getMem a = s.getMem a := fun a => by
  rw [SymState.toState_getMem, h]; rfl

theorem MemEqOutside.getByte {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ranges s t) (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (a : Word) (ha : ∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte
  rw [h (alignToDword a)]
  intro rng hrng
  have h1 := ha rng hrng; have h2 := hal rng hrng
  rw [alignToDword_toNat]; omega

/-! ### `writeHash`, `readBuffer`, `hashInput`, and `initialState` bridges -/

@[simp] theorem writeHash_pc (s : MachineState) (ans : BitVec 256) :
    (writeHash s ans).pc = s.pc + 4#64 := rfl

@[simp] theorem writeHash_getReg (s : MachineState) (ans : BitVec 256) (r : Reg) :
    (writeHash s ans).getReg r = s.getReg r := by cases r <;> rfl

theorem getMem_writeWords_ne (s : MachineState) (base : Word) (ws : List Word) (a : Word)
    (h : ∀ i < ws.length, a ≠ base + BitVec.ofNat 64 (8 * i)) :
    (s.writeWords base ws).getMem a = s.getMem a := by
  induction ws generalizing s base with
  | nil => rfl
  | cons w ws ih =>
    simp only [MachineState.writeWords]
    rw [ih]
    · exact MachineState.getMem_setMem_ne (by simpa using h 0 (by simp))
    · intro i hi
      have hne := h (i + 1) (by simp; omega)
      intro heq; apply hne
      rw [heq, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h8 : (8 : Word).toNat = 8 := rfl; rw [h8]; omega

theorem writeHash_getMem_ne (s : MachineState) (ans : BitVec 256) (a : Word)
    (h0 : a ≠ s.getReg .x12) (h1 : a ≠ s.getReg .x12 + 8#64)
    (h2 : a ≠ s.getReg .x12 + 16#64) (h3 : a ≠ s.getReg .x12 + 24#64) :
    (writeHash s ans).getMem a = s.getMem a := by
  unfold writeHash; rw [MachineState.getMem_setPC]
  apply getMem_writeWords_ne; intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · simpa using h0
  · exact h1
  · exact h2
  · exact h3

theorem writeHash_getMem_words (s : MachineState) (ans : BitVec 256) :
    (writeHash s ans).getMem (s.getReg .x12) = ans.extractLsb' 0 64 ∧
    (writeHash s ans).getMem (s.getReg .x12 + 8#64) = ans.extractLsb' 64 64 ∧
    (writeHash s ans).getMem (s.getReg .x12 + 16#64) = ans.extractLsb' 128 64 ∧
    (writeHash s ans).getMem (s.getReg .x12 + 24#64) = ans.extractLsb' 192 64 := by
  unfold writeHash
  simp only [MachineState.getMem_setPC, MachineState.writeWords]
  generalize s.getReg .x12 = d
  have hne8  : d ≠ d + 8#64  := by intro h; have := congrArg (· - d) h; simp at this
  have hne16 : d ≠ d + 16#64 := by intro h; have := congrArg (· - d) h; simp at this
  have hne24 : d ≠ d + 24#64 := by intro h; have := congrArg (· - d) h; simp at this
  have hne8_16 : d + 8#64 ≠ d + 16#64 := by intro h; have := congrArg (· - d) h; simp at this
  have hne8_24 : d + 8#64 ≠ d + 24#64 := by intro h; have := congrArg (· - d) h; simp at this
  have hne16_24 : d + 16#64 ≠ d + 24#64 := by intro h; have := congrArg (· - d) h; simp at this
  have h8 : (d + 8 : Word) = d + 8#64 := rfl
  have ha1 : d + 8#64 + 8 = d + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : d + 16#64 + 8 = d + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [h8, ha1, ha2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne hne24, MachineState.getMem_setMem_ne hne16,
      MachineState.getMem_setMem_ne hne8, MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne hne8_24, MachineState.getMem_setMem_ne hne8_16,
      MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne hne16_24, MachineState.getMem_setMem_eq]
  · exact MachineState.getMem_setMem_eq

private theorem byte_sum_lt (n : Nat) (f : Nat → BitVec 8) :
    (∑ i ∈ Finset.range n, (f i).toNat * 2 ^ (8 * i)) < 2 ^ (8 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_succ, pow_add]
    have hf : (f n).toNat + 1 ≤ 2 ^ 8 := (f n).isLt
    calc
      (∑ i ∈ Finset.range n, (f i).toNat * 2 ^ (8 * i)) + (f n).toNat * 2 ^ (8 * n)
        < 2 ^ (8 * n) + (f n).toNat * 2 ^ (8 * n) := Nat.add_lt_add_right ih _
      _ = ((f n).toNat + 1) * 2 ^ (8 * n) := by ring
      _ ≤ 2 ^ 8 * 2 ^ (8 * n) := Nat.mul_le_mul_right _ hf
      _ = 2 ^ (8 * n) * 2 ^ 8 := Nat.mul_comm _ _

theorem readBuffer_toNat (s : MachineState) (base n : Nat) :
    (readBuffer s base n).toNat =
      ∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (base + i))).toNat * 2 ^ (8 * i) := by
  unfold readBuffer; rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (byte_sum_lt n _)

theorem readBuffer_extractByte (s : MachineState) (base n j : Nat) (hj : j < n) :
    (readBuffer s base n).extractLsb' (8 * j) 8 = s.getByte (BitVec.ofNat 64 (base + j)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, readBuffer_toNat, Nat.shiftRight_eq_div_pow]
  set f : Nat → BitVec 8 := fun i => s.getByte (BitVec.ofNat 64 (base + i))
  have hsplit : (∑ i ∈ Finset.range n, (f i).toNat * 2 ^ (8 * i)) =
      (∑ i ∈ Finset.range j, (f i).toNat * 2 ^ (8 * i)) +
      (f j).toNat * 2 ^ (8 * j) +
      (∑ i ∈ Finset.range (n - (j + 1)), (f (j + 1 + i)).toNat * 2 ^ (8 * (j + 1 + i))) := by
    have h1 : n = (j + 1) + (n - (j + 1)) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
  rw [hsplit]
  have hlo : (∑ i ∈ Finset.range j, (f i).toNat * 2 ^ (8 * i)) < 2 ^ (8 * j) := byte_sum_lt j f
  have hhi : ∃ q, (∑ i ∈ Finset.range (n - (j + 1)), (f (j + 1 + i)).toNat * 2 ^ (8 * (j + 1 + i))) =
      q * 2 ^ 8 * 2 ^ (8 * j) := by
    refine ⟨∑ i ∈ Finset.range (n - (j + 1)), (f (j + 1 + i)).toNat * 2 ^ (8 * i), ?_⟩
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [show 8 * (j + 1 + i) = 8 * i + 8 + 8 * j by omega, pow_add, pow_add]; ring
  rcases hhi with ⟨q, hq⟩; rw [hq]
  have hcomb : (∑ i ∈ Finset.range j, (f i).toNat * 2 ^ (8 * i)) +
      (f j).toNat * 2 ^ (8 * j) + q * 2 ^ 8 * 2 ^ (8 * j) =
      (∑ i ∈ Finset.range j, (f i).toNat * 2 ^ (8 * i)) +
      ((f j).toNat + q * 2 ^ 8) * 2 ^ (8 * j) := by ring
  rw [hcomb, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ (8 * j)),
    Nat.div_eq_of_lt hlo, Nat.zero_add, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (f j).isLt

theorem readBuffer_getLsbD (s : MachineState) (base n i : Nat) (hi : i < 8 * n) :
    (readBuffer s base n).getLsbD i =
      (s.getByte (BitVec.ofNat 64 (base + i / 8))).getLsbD (i % 8) := by
  have hbyte := readBuffer_extractByte s base n (i / 8) (by omega)
  have hbit := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) hbyte
  have hlt8 : i % 8 < 8 := Nat.mod_lt i (by decide)
  have hdivmod : 8 * (i / 8) + i % 8 = i := by omega
  simpa [BitVec.getLsbD_extractLsb', hlt8, hdivmod] using hbit

theorem getByte_aligned_eq (s : MachineState) (src : Word) (hal : src.toNat % 8 = 0)
    (m b : Nat) (hb : b < 8) (hbound : src.toNat + 8 * m + b < 2 ^ 64) :
    s.getByte (BitVec.ofNat 64 (src.toNat + (8 * m + b))) =
      extractByte (s.getMem (src + BitVec.ofNat 64 (8 * m))) b := by
  have haddr : BitVec.ofNat 64 (src.toNat + (8 * m + b)) = src + BitVec.ofNat 64 (8 * m + b) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [haddr]; unfold MachineState.getByte
  obtain ⟨h1, h2⟩ := aligned_add src (BitVec.ofNat 64 (8 * m + b)) hal
  rw [h1, h2, byteOffset_eq]
  have hlt : (BitVec.ofNat 64 (8 * m + b)).toNat = 8 * m + b := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  congr 2
  · congr 1; apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hlt, BitVec.toNat_ofNat]; omega
  · rw [hlt]; omega

theorem readBuffer_eq_packWords (s : MachineState) (src : Word) (k : Nat)
    (hal : src.toNat % 8 = 0) (hbound : src.toNat + 8 * k < 2 ^ 64) :
    readBuffer s src.toNat (8 * k) =
      Requests.packWords k (fun j : Fin k => s.getMem (src + BitVec.ofNat 64 (8 * j.val))) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD s src.toNat (8 * k) i hi]
  set wIdx := i / 64
  set bIdx := (i / 8) % 8
  set bitIdx := i % 8
  have hwIdx : wIdx < k := by omega
  have hbIdx : bIdx < 8 := Nat.mod_lt _ (by decide)
  have hbitIdx : bitIdx < 8 := Nat.mod_lt _ (by decide)
  have hdiv : i / 8 = 8 * wIdx + bIdx := by omega
  rw [hdiv, getByte_aligned_eq s src hal wIdx bIdx hbIdx (by omega), extractByte_getLsbD]
  simp only [hbitIdx, decide_true, Bool.true_and]
  have hunp := Requests.unpackWord_packWords
    (fun j : Fin k => s.getMem (src + BitVec.ofNat 64 (8 * j.val))) ⟨wIdx, hwIdx⟩
  have hbit := congrArg (fun w : Word => w.getLsbD (bIdx * 8 + bitIdx)) hunp
  have hlt64 : bIdx * 8 + bitIdx < 64 := by omega
  have heq_i : 64 * wIdx + (bIdx * 8 + bitIdx) = i := by omega
  rw [← hbit]
  simp [Requests.unpackWord, hlt64, heq_i]

theorem hashArgumentsValid_of (s : MachineState) (src dst : Word) (b : Nat)
    (h10 : s.getReg .x10 = src) (h11 : s.getReg .x11 = BitVec.ofNat 64 (64 * b))
    (h12 : s.getReg .x12 = dst) (hb : 1 ≤ b)
    (hsrc_al : src.toNat % 8 = 0) (hsrc_rng : src.toNat + 64 * b ≤ MEMORY_BYTES)
    (hdst_al : dst.toNat % 8 = 0) (hdst_rng : dst.toNat + 32 ≤ MEMORY_BYTES) :
    hashArgumentsValid s = true := by
  unfold hashArgumentsValid rangeValid
  have h64b : 64 * b < 2 ^ 64 := lt_of_le_of_lt (by omega : 64 * b ≤ MEMORY_BYTES) (by decide)
  rw [h10, h11, h12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64b]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨hsrc_al, by omega, by omega⟩, hsrc_rng⟩, hdst_al⟩, hdst_rng⟩

theorem hashInput_eq_qBlock1 (s : MachineState) (src : Word)
    (h10 : s.getReg .x10 = src) (h11 : s.getReg .x11 = 64#64)
    (hal : src.toNat % 8 = 0) (hbound : src.toNat + 64 < 2 ^ 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 : Word)
    (m0 : s.getMem src = w0) (m1 : s.getMem (src + 8#64) = w1)
    (m2 : s.getMem (src + 16#64) = w2) (m3 : s.getMem (src + 24#64) = w3)
    (m4 : s.getMem (src + 32#64) = w4) (m5 : s.getMem (src + 40#64) = w5)
    (m6 : s.getMem (src + 48#64) = w6) (m7 : s.getMem (src + 56#64) = w7) :
    hashInput s = qBlock1 w0 w1 w2 w3 w4 w5 w6 w7 := by
  unfold hashInput qBlock1
  have hn : (s.getReg .x11).toNat / 64 - 1 = 0 := by rw [h11]; decide
  dsimp only
  rw [h10]
  generalize (s.getReg .x11).toNat / 64 - 1 = N at hn ⊢
  subst hn
  refine Sigma.ext rfl (heq_of_eq ?_)
  have hrb := readBuffer_eq_packWords s src 8 hal (by omega)
  change readBuffer s src.toNat (8 * 8) = _
  rw [hrb]
  congr 1; funext j; fin_cases j
  · simpa using m0
  · exact m1
  · exact m2
  · exact m3
  · exact m4
  · exact m5
  · exact m6
  · exact m7

theorem hashInput_eq_qBlock6 (s : MachineState) (src : Word) (l : Nat) (hl : l ≤ 23)
    (w0 : Word) (ends : Fin l → NodeC)
    (h10 : s.getReg .x10 = src) (h11 : s.getReg .x11 = 384#64)
    (hal : src.toNat % 8 = 0) (hbound : src.toNat + 384 < 2 ^ 64)
    (hm : ∀ i : Fin 48, s.getMem (src + BitVec.ofNat 64 (8 * i.val)) =
      if _h0 : i.val = 0 then w0
      else if h : i.val < 1 + 2 * l then
        let c : Fin l := ⟨(i.val - 1) / 2, by omega⟩
        let sw := wotsSlotWords (ends c)
        if (i.val - 1) % 2 = 0 then sw.1 else sw.2
      else if i.val = 47 then wotsOverflowMask ends
      else 0#64) :
    hashInput s = qBlock6 l hl w0 ends := by
  unfold hashInput qBlock6
  have hn : (s.getReg .x11).toNat / 64 - 1 = 5 := by rw [h11]; decide
  dsimp only
  rw [h10]
  generalize (s.getReg .x11).toNat / 64 - 1 = N at hn ⊢
  subst hn
  refine Sigma.ext rfl (heq_of_eq ?_)
  have hrb := readBuffer_eq_packWords s src 48 hal (by omega)
  change readBuffer s src.toNat (8 * 48) = _
  rw [hrb]
  congr 1; funext i; exact hm i

theorem extractByte_bytesToWordLE (bs : List (BitVec 8)) (j : Nat) (hj : j < 8) :
    extractByte (bytesToWordLE bs) j = bs[j]?.getD 0 := by
  unfold bytesToWordLE
  have hsh_lt : ∀ (b : BitVec 8) (c : Word) (k : Nat), c.toNat < 64 → k < 64 →
      ((b.zeroExtend 64) <<< c).getLsbD k =
        if c.toNat ≤ k ∧ k < c.toNat + 8 then b.getLsbD (k - c.toNat) else false := by
    intro b c k hc hk
    simp only [BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
    by_cases h1 : c.toNat ≤ k
    · by_cases h2 : k < c.toNat + 8
      · simp [h1, h2, show ¬ (k < c.toNat) by omega, show k - c.toNat < 64 by omega]
      · simp [h1, h2, show ¬ (k < c.toNat) by omega, BitVec.getLsbD_of_ge b (k - c.toNat) (by omega)]
    · simp [h1, show k < c.toNat by omega]
  have h0 : ∀ (b : BitVec 8) (k : Nat), k < 64 →
      (b.zeroExtend 64).getLsbD k = if k < 8 then b.getLsbD k else false := by
    intro b k hk
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
    by_cases h : k < 8
    · simp [h]
    · simp [h, BitVec.getLsbD_of_ge b k (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractByte_getLsbD]; simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_or]
  have hk : j * 8 + i < 64 := by omega
  rw [h0 _ _ hk, hsh_lt _ (8 : Word) _ (by decide) hk, hsh_lt _ (16 : Word) _ (by decide) hk,
    hsh_lt _ (24 : Word) _ (by decide) hk, hsh_lt _ (32 : Word) _ (by decide) hk,
    hsh_lt _ (40 : Word) _ (by decide) hk, hsh_lt _ (48 : Word) _ (by decide) hk,
    hsh_lt _ (56 : Word) _ (by decide) hk]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [show (8 : Word).toNat = 8 from rfl, show (16 : Word).toNat = 16 from rfl,
      show (24 : Word).toNat = 24 from rfl, show (32 : Word).toNat = 32 from rfl,
      show (40 : Word).toNat = 40 from rfl, show (48 : Word).toNat = 48 from rfl,
      show (56 : Word).toNat = 56 from rfl]; interval_cases i <;> simp)

theorem getMem_writeBytesAsWords_ne (s : MachineState) (base : Word) (bs : List (BitVec 8)) (a : Word)
    (h : ∀ k, 8 * k < bs.length → a ≠ base + BitVec.ofNat 64 (8 * k)) :
    (s.writeBytesAsWords base bs).getMem a = s.getMem a := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]
      · exact MachineState.getMem_setMem_ne (by simpa using h 0 (by simp))
      · intro k hk; simp only [List.length_drop, List.length_cons] at hk
        have hne := h (k + 1) (by simp; omega)
        intro heq; apply hne; rw [heq, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have h8 : (8 : Word).toNat = 8 := rfl; rw [h8]; omega

theorem getByte_writeBytesAsWords_eq (s : MachineState) (base : Word) (bs : List (BitVec 8))
    (hal : base.toNat % 8 = 0) (hbound : base.toNat + bs.length + 8 < 2 ^ 64)
    (i : Nat) (hi : i < bs.length) :
    (s.writeBytesAsWords base bs).getByte (base + BitVec.ofNat 64 i) = bs[i] := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base i with
  | h bs ih =>
    cases bs with
    | nil => cases hi
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      by_cases hi8 : i < 8
      · have haddr : base + BitVec.ofNat 64 i = BitVec.ofNat 64 (base.toNat + (8 * 0 + i)) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
        rw [haddr, getByte_aligned_eq _ base hal 0 i hi8 (by omega),
          show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
        rw [getMem_writeBytesAsWords_ne]
        · rw [MachineState.getMem_setMem_eq, extractByte_bytesToWordLE _ i hi8]
          cases i with
          | zero => rfl
          | succ i' =>
            simp only [List.length_cons] at hi
            simp [List.getElem?_take_of_lt (by omega : i' < 7),
              List.getElem?_eq_getElem (by omega : i' < bs'.length)]
        · intro k hk; simp only [List.length_drop, List.length_cons] at hk hbound
          intro heq; have h1 := congrArg BitVec.toNat heq
          rw [BitVec.add_assoc, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
            show (8 : Word).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 + 8 * k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega)] at h1; omega
      · simp only [List.length_cons] at hbound hi
        have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
        have hbase8 : (base + 8).toNat = base.toNat + 8 := by
          rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
        have haddr : base + BitVec.ofNat 64 i = (base + 8) + BitVec.ofNat 64 (i - 8) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            show (8 : Word).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i - 8 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 + (i - 8) < 2 ^ 64)]; omega
        rw [haddr, ih _ hlen _ (base + 8) (by rw [hbase8]; omega)
          (by rw [hbase8]; simp only [List.length_drop, List.length_cons]; omega) (i - 8) (by simp; omega)]
        cases i with
        | zero => omega
        | succ i' => simp only [List.drop_succ_cons, List.getElem_drop, List.getElem_cons_succ]; congr 1; omega

theorem getByte_writeBytesAsWords_bytes {n : Nat} (s : MachineState) (base : Word) (v : Bytes n)
    (hal : base.toNat % 8 = 0) (hbound : base.toNat + n + 8 < 2 ^ 64)
    (i : Nat) (hi : i < n) :
    (s.writeBytesAsWords base (bytes v)).getByte (base + BitVec.ofNat 64 i) =
      v.extractLsb' (8 * i) 8 := by
  have hlen : (bytes v).length = n := by simp [bytes]
  simpa [bytes] using getByte_writeBytesAsWords_eq s base (bytes v) hal (by omega) i (by omega)

theorem getMem_of_getByte {n : Nat} (s : MachineState) (base : Word) (v : Bytes n)
    (hal : base.toNat % 8 = 0) (hbound : base.toNat + n < 2 ^ 64)
    (hbytes : ∀ i < n, s.getByte (base + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8)
    (k : Nat) (hk : 8 * k + 8 ≤ n) :
    s.getMem (base + BitVec.ofNat 64 (8 * k)) = v.extractLsb' (64 * k) 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  set b := j / 8; set r := j % 8
  have hb : b < 8 := by omega
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have h1 := getByte_aligned_eq s base hal k b hb (by omega)
  have haddr : BitVec.ofNat 64 (base.toNat + (8 * k + b)) = base + BitVec.ofNat 64 (8 * k + b) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [haddr, hbytes (8 * k + b) (by omega)] at h1
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD r) h1
  rw [extractByte_getLsbD] at hbit
  simp only [hr, decide_true, Bool.true_and, BitVec.getLsbD_extractLsb',
    show b * 8 + r = j by omega, show 8 * (8 * k + b) + r = 64 * k + j by omega, hj] at hbit ⊢
  exact hbit.symm

/-! ============================================================================
    SECTION 4: `RodataAt` (848-byte static data table at `DATA_BASE = 0xfffcb0`)

    Sign's `rodec` expands `lebBytes`, the whole table (`RodataAtS`). Verify's expands its own shorter
    stream `lebBytesV`, which carries the sign-only `HT_PARAMS` fields (`roSignOnlyField`) as `0`; every
    routine outside the sign path sees only `RodataAt`, the table without those dwords.
    ============================================================================ -/

abbrev RODATA_LO : Nat := 0xfffcb0

theorem DATA_BASE_toNat : DATA_BASE.toNat = RODATA_LO := rfl

/-- `HT_PARAMS` fields (of every layer) that only sign reads: `htN` (1), `htLimLo` (6), `htLimHiC` (7),
`htCtrCap` (13). Verify's `wots_eval_digest` gets `W ^ LLo` and `W ^ LHiC` from its digit loop instead. -/
def roSignOnlyField (f : Nat) : Bool := f == 1 || f == 6 || f == 7 || f == 13

/-- Dword `k` of the table is a sign-only field `k % 16` of `HT_PARAMS[k / 16]`. -/
def roSignOnly (k : Nat) : Bool := decide (k < 64) && roSignOnlyField (k % 16)

theorem roSignOnly_of_ge {k : Nat} (hk : 64 ≤ k) : roSignOnly k = false := by
  simp only [roSignOnly, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

/-- The table outside the sign-only dwords (both images, after `rodec`). -/
def RodataAt (s : MachineState) : Prop :=
  ∀ i < 848, roSignOnly (i / 8) = false → s.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataBytes.getD i 0#8

/-- The whole table (sign, after `rodec`). -/
def RodataAtS (s : MachineState) : Prop :=
  ∀ i < 848, s.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataBytes.getD i 0#8

theorem RodataAtS.weak {s : MachineState} (h : RodataAtS s) : RodataAt s := fun i hi _ => h i hi

theorem rodata_addr_toNat (i : Nat) (hi : i < 848) :
    (DATA_BASE + BitVec.ofNat 64 i).toNat = RODATA_LO + i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega

theorem RodataAtS.of_writeBytesAsWords (s : MachineState) :
    RodataAtS (s.writeBytesAsWords DATA_BASE rodataBytes) := by
  intro i hi
  have hlen := rodataBytes_length
  rw [getByte_writeBytesAsWords_eq s DATA_BASE rodataBytes (by rw [DATA_BASE_toNat]; decide)
    (by rw [DATA_BASE_toNat, hlen]; decide) i (by omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem RodataAt.of_writeBytesAsWords (s : MachineState) :
    RodataAt (s.writeBytesAsWords DATA_BASE rodataBytes) :=
  (RodataAtS.of_writeBytesAsWords s).weak

theorem RodataAt.of_getMem_eq {s t : MachineState} (h : RodataAt s)
    (heq : ∀ a : Word, RODATA_LO ≤ a.toNat → t.getMem a = s.getMem a) : RodataAt t := by
  intro i hi hk
  rw [← h i hi hk]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, rodata_addr_toNat i hi, RODATA_LO]; omega

theorem RodataAtS.of_getMem_eq {s t : MachineState} (h : RodataAtS s)
    (heq : ∀ a : Word, RODATA_LO ≤ a.toNat → t.getMem a = s.getMem a) : RodataAtS t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, rodata_addr_toNat i hi, RODATA_LO]; omega

theorem RodataAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : RodataAt s) (hm : MemEqOutside ranges s t) (hr : ∀ rng ∈ ranges, rng.2 ≤ RODATA_LO) :
    RodataAt t :=
  h.of_getMem_eq fun a ha => hm a fun rng hrng => Or.inr (by have := hr rng hrng; omega)

theorem RodataAtS.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : RodataAtS s) (hm : MemEqOutside ranges s t) (hr : ∀ rng ∈ ranges, rng.2 ≤ RODATA_LO) :
    RodataAtS t :=
  h.of_getMem_eq fun a ha => hm a fun rng hrng => Or.inr (by have := hr rng hrng; omega)

theorem RodataAt.setReg {s : MachineState} (h : RodataAt s) (r : Reg) (v : Word) :
    RodataAt (s.setReg r v) := h.of_getMem_eq fun _ _ => MachineState.getMem_setReg

theorem RodataAtS.setReg {s : MachineState} (h : RodataAtS s) (r : Reg) (v : Word) :
    RodataAtS (s.setReg r v) := h.of_getMem_eq fun _ _ => MachineState.getMem_setReg

theorem RodataAt.setPC {s : MachineState} (h : RodataAt s) (p : Word) :
    RodataAt (s.setPC p) := h.of_getMem_eq fun _ _ => MachineState.getMem_setPC

theorem RodataAtS.setPC {s : MachineState} (h : RodataAtS s) (p : Word) :
    RodataAtS (s.setPC p) := h.of_getMem_eq fun _ _ => MachineState.getMem_setPC

private theorem writeBytesAsWords_below_getMem {s : MachineState} (base : Word) (bs : List (BitVec 8))
    (hb : base.toNat + bs.length ≤ RODATA_LO) (a : Word) (ha : RODATA_LO ≤ a.toNat) :
    (s.writeBytesAsWords base bs).getMem a = s.getMem a := by
  refine getMem_writeBytesAsWords_ne s base bs a fun k hk heq => ?_
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by unfold RODATA_LO at hb; omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by unfold RODATA_LO at hb; omega)] at h1; omega

theorem RodataAt.writeBytesAsWords_below {s : MachineState} (h : RodataAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ RODATA_LO) :
    RodataAt (s.writeBytesAsWords base bs) :=
  h.of_getMem_eq (writeBytesAsWords_below_getMem base bs hb)

theorem RodataAtS.writeBytesAsWords_below {s : MachineState} (h : RodataAtS s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ RODATA_LO) :
    RodataAtS (s.writeBytesAsWords base bs) :=
  h.of_getMem_eq (writeBytesAsWords_below_getMem base bs hb)

/-- Helper: reconstruct an aligned 64-bit word from 8 consecutive bytes in `rodataBytes`. -/
def rodataWord (k : Nat) : Word :=
  bytesToWordLE ((rodataBytes.drop (8 * k)).take 8)

/-- Dword `k` from its 8 bytes. -/
private theorem getMem_word_of_bytes {s : MachineState} (k : Nat) (hk : 8 * k + 8 ≤ 848)
    (h : ∀ b < 8, s.getByte (DATA_BASE + BitVec.ofNat 64 (8 * k + b)) = rodataBytes.getD (8 * k + b) 0#8) :
    s.getMem (DATA_BASE + BitVec.ofNat 64 (8 * k)) = rodataWord k := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  set b := j / 8; set r := j % 8
  have hb : b < 8 := by omega
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have h1 := getByte_aligned_eq s DATA_BASE (by rw [DATA_BASE_toNat]; decide) k b hb
    (by rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
  have haddr : BitVec.ofNat 64 (DATA_BASE.toNat + (8 * k + b)) = DATA_BASE + BitVec.ofNat 64 (8 * k + b) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [haddr, h b hb] at h1
  have h2 := extractByte_bytesToWordLE ((rodataBytes.drop (8 * k)).take 8) b hb
  have hlen := rodataBytes_length
  have hget : ((rodataBytes.drop (8 * k)).take 8)[b]?.getD 0 = rodataBytes.getD (8 * k + b) 0#8 := by
    rw [List.getElem?_take_of_lt hb, List.getElem?_drop, List.getD_eq_getElem?_getD]; rfl
  rw [hget] at h2
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD r) (h1.symm.trans h2.symm)
  rw [extractByte_getLsbD, extractByte_getLsbD] at hbit
  simp only [hr, decide_true, Bool.true_and, show b * 8 + r = j by omega] at hbit
  exact hbit

theorem RodataAtS.getMem_word {s : MachineState} (h : RodataAtS s) (k : Nat) (hk : 8 * k + 8 ≤ 848) :
    s.getMem (DATA_BASE + BitVec.ofNat 64 (8 * k)) = rodataWord k :=
  getMem_word_of_bytes k hk fun b hb => h (8 * k + b) (by omega)

theorem RodataAt.getMem_word {s : MachineState} (h : RodataAt s) (k : Nat) (hk : 8 * k + 8 ≤ 848)
    (hs : roSignOnly k = false := by decide) :
    s.getMem (DATA_BASE + BitVec.ofNat 64 (8 * k)) = rodataWord k :=
  getMem_word_of_bytes k hk fun b hb => h (8 * k + b) (by omega) (by rw [show (8 * k + b) / 8 = k by omega]; exact hs)

theorem RodataAt.bgsConsts {s : MachineState} (h : RodataAt s) :
    s.getMem (DATA_BASE + 512#64) = BitVec.ofNat 64 BGS_LIM2 ∧
    s.getMem (DATA_BASE + 520#64) = BitVec.ofNat 64 BGS_M2 ∧
    s.getMem (DATA_BASE + 528#64) = BitVec.ofNat 64 BGS_LIM3 ∧
    s.getMem (DATA_BASE + 536#64) = BitVec.ofNat 64 BGS_M3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [show rodataWord 64 = BitVec.ofNat 64 BGS_LIM2 by decide +kernel] using h.getMem_word 64 (by decide)
  · simpa only [show rodataWord 65 = BitVec.ofNat 64 BGS_M2 by decide +kernel] using h.getMem_word 65 (by decide)
  · simpa only [show rodataWord 66 = BitVec.ofNat 64 BGS_LIM3 by decide +kernel] using h.getMem_word 66 (by decide)
  · simpa only [show rodataWord 67 = BitVec.ofNat 64 BGS_M3 by decide +kernel] using h.getMem_word 67 (by decide)

/-! ============================================================================
    SECTION 5: Core Shared Leaf Subroutine Specifications
    ============================================================================ -/

/-- `hash_merge_m`'s 6-word packing prefix in the sign/verify images (falls through into `hash_merge_c`). -/
def HMM_PREFIX : List (BitVec 32) :=
  [0x03d71393#32, 0x0076e6b3#32, 0x03d89393#32, 0x00786833#32, 0x00000713#32, 0x00000893#32]

/-- `run_chain_c` words 0..17 and 19..23 (word 18 is `jal ra, hout_nodec`, image-dependent offset). -/
def RC_HEAD : List (BitVec 32) :=
  [0x04088e63#32, 0x00008f13#32, 0x00001fb7#32, 0x00efb423#32, 0x020fb023#32, 0x020fb423#32,
   0x020fbc23#32, 0x00f81333#32, 0x00d36333#32, 0x006fb023#32, 0x00afb823#32, 0x00bfbc23#32,
   0x02cfb823#32, 0x00000293#32, 0x000f8513#32, 0x04000593#32, 0x040f8613#32, 0x00000073#32]
def RC_TAIL : List (BitVec 32) :=
  [0x00180813#32, 0xfff88893#32, 0xfc0894e3#32, 0x000f0067#32, 0x00008067#32]

/-- Clearing bit 0 of an even word is the identity (return addresses of 4-aligned call sites). -/
theorem bv_and_not1_of_even (x : Word) (h : x.toNat % 2 = 0) : x &&& ~~~1#64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  rcases i with _ | i
  · have h0 : x.getLsbD 0 = false := by
      rw [BitVec.getLsbD, Nat.testBit_zero]; simp [h]
    simpa using h0
  · have h1 : (1#64).getLsbD (i + 1) = false := by
      rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_succ]
    simp [h1, hi]

/-- Return address of a call at word `idx` of 4-aligned code at `base`. -/
theorem bv_ret_addr_aligned {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hidx : idx ≤ code.length) :
    (base + BitVec.ofNat 64 (4 * idx)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * idx) := by
  apply bv_and_not1_of_even
  obtain ⟨_, h4, hlen, _⟩ := hcode
  have h1 : (BitVec.ofNat 64 (4 * idx)).toNat = 4 * idx := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (base + BitVec.ofNat 64 (4 * idx)).toNat = base.toNat + 4 * idx := by
    rw [BitVec.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [h2]; omega

/-- `jalr x0, 0(t5)` (`jr t5`). -/
theorem decode_jr_t5 : decodeInstruction 0x000f0067#32 = some (.base (.JALR .x0 .x30 0#12)) := rfl

theorem Steps.of_jr_t5 {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x000f0067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC (s.getReg .x30 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x30 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc, decode_jr_t5]
  have hs : ordinaryStep s (.base (.JALR .x0 .x30 0#12)) =
      some (s.setPC (s.getReg .x30 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

/-! ### 5.1 `hout_nodec` (14 insns: 13-insn radix-155 parse + `ret`; words 10..13 shared with `hout_nodem`) -/

private def hncBlk : List (BitVec 32) := CODE_hout_nodec.take 13
shrincs_block hncSym := symRun {} hncBlk 0x1000#64 20
private theorem hncIndep : allPcIndep hncBlk = true := rfl
def houtNodeClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12]
private theorem hncPres : regFilePreserved houtNodeClob hncSym.res.st.regs = true := rfl
private theorem hncMemNil : hncSym.res.st.mem = [] := rfl

theorem houtNodeC_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_nodec) (s : MachineState) (hpc : s.pc = base)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hm24 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64) :
    ∃ t : MachineState,
      Steps image s 14 23 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (loNodeC ans).1 ∧
      t.getReg .x11 = (loNodeC ans).2.1.zeroExtend 64 ∧
      t.getReg .x12 = quint64 (loNodeC ans).2.2 ∧
      RegsPreserved houtNodeClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image base hncBlk := by
    simpa [hncBlk] using CodeAt.sub hcode 0 13 (by decide)
  have hobl : hncSym.res.obligs s := by simp [Result.obligs, hncSym.res, Oblig.all]
  have hst := symRun_reloc hncSym hncIndep hsub s hpc hobl
  set u := hncSym.res.st.toState s (hncSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 13) := by
    simp only [hu, SymState.toState_pc, hncSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hret := Steps.of_ret hcode 13 rfl u hupc
  have hregs : RegsPreserved houtNodeClob s u := SymState.regsPreserved hncPres s _
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp [hu, hncSym.res, RegFile.get, E.eval, ADDR_HOUT, hm0, loNodeC]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hncSym.res, RegFile.get,
      E.eval, BinOp.eval]
    change ((s.getMem (ADDR_HOUT + 8#64) <<< 7) >>> 7) |||
      (rv64_divu (rv64_remu (s.getMem (ADDR_HOUT + 16#64)) (BitVec.ofNat 64 155)) (BitVec.ofNat 64 5) <<< 57) = _
    rw [hm8, hm16, loNodeC_hi_rv64]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hncSym.res, RegFile.get,
      E.eval, BinOp.eval]
    change rv64_remu (rv64_remu (s.getMem (ADDR_HOUT + 16#64)) (BitVec.ofNat 64 155)) (BitVec.ofNat 64 5) = _
    rw [hm16, top155_quint_rv64]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hncMemNil s _ a

/-! ### 5.2 `hout_nodem` (11 insns: the 2^56 variant of words 0..9, then `j` into `hout_nodec` word 10) -/

private def hnmBlk : List (BitVec 32) := CODE_hout_nodem
shrincs_block hnmSym := symRun {} hnmBlk 0x1000#64 16
private theorem hnmIndep : allPcIndep hnmBlk = true := rfl
private theorem hnmPres : regFilePreserved houtNodeClob hnmSym.res.st.regs = true := rfl
private theorem hnmMemNil : hnmSym.res.st.mem = [] := rfl
private def hbBlk : List (BitVec 32) := (CODE_hout_nodec.drop 10).take 3
shrincs_block hbSym := symRun {} hbBlk 0x1000#64 6
private theorem hbIndep : allPcIndep hbBlk = true := rfl
private theorem hbPres : regFilePreserved houtNodeClob hbSym.res.st.regs = true := rfl
private theorem hbMemNil : hbSym.res.st.mem = [] := rfl

/-- `hout_nodem` entry at `base`, `hout_nodec` (whose tail it jumps into) right after it. -/
def HoutMAt (image : Image) (base : Word) : Prop :=
  ∃ nb : Word, CodeAt image base CODE_hout_nodem ∧ CodeAt image nb CODE_hout_nodec ∧ nb = base + 44#64

theorem houtNodeM_spec {image : Image} {base : Word}
    (hat : HoutMAt image base) (s : MachineState) (hpc : s.pc = base)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hm24 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64) :
    ∃ t : MachineState,
      Steps image s 15 24 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (loNodeM ans).1 ∧
      t.getReg .x11 = (loNodeM ans).2.1.zeroExtend 64 ∧
      t.getReg .x12 = quint64 (loNodeM ans).2.2 ∧
      RegsPreserved houtNodeClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨_, hcode, hbody, rfl⟩ := hat
  have hobl : hnmSym.res.obligs s := by simp [Result.obligs, hnmSym.res, Oblig.all]
  have hst := symRun_reloc hnmSym hnmIndep hcode s hpc hobl
  set u := hnmSym.res.st.toState s (hnmSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = (base + 44#64) + BitVec.ofNat 64 (4 * 10) := by
    simp only [hu, SymState.toState_pc, hnmSym.res, E.eval]
    rw [BitVec.add_assoc]; exact bv_reloc_eq base _ _ rfl
  have hregs1 : RegsPreserved houtNodeClob s u := SymState.regsPreserved hnmPres s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil hnmMemNil s _
  have hu5 : u.getReg .x5 = 0x1000#64 := by simp [hu, hnmSym.res, RegFile.get, E.eval]
  have hu6 : u.getReg .x6 = rv64_remu (s.getMem (ADDR_HOUT + 16#64)) (BitVec.ofNat 64 155) := by
    simp only [hu, SymState.toState_getReg, hnmSym.res, RegFile.get, E.eval, BinOp.eval]; rfl
  have hu7 : u.getReg .x7 =
      rv64_divu (rv64_remu (s.getMem (ADDR_HOUT + 16#64)) (BitVec.ofNat 64 155)) (BitVec.ofNat 64 5) <<< 56 := by
    simp only [hu, SymState.toState_getReg, hnmSym.res, RegFile.get, E.eval, BinOp.eval]; rfl
  have hu11 : u.getReg .x11 = (s.getMem (ADDR_HOUT + 8#64) <<< 8) >>> 8 := by
    simp only [hu, SymState.toState_getReg, hnmSym.res, RegFile.get, E.eval, BinOp.eval]; rfl
  have hu12 : u.getReg .x12 = BitVec.ofNat 64 5 := by simp [hu, hnmSym.res, RegFile.get, E.eval]
  have hsubB : CodeAt image ((base + 44#64) + BitVec.ofNat 64 (4 * 10)) hbBlk := by
    simpa [hbBlk] using CodeAt.sub hbody 10 3 (by decide)
  have hoblB : hbSym.res.obligs u := by
    simp [Result.obligs, hbSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu5] <;> decide
  have hstB := symRun_reloc hbSym hbIndep hsubB u hupc hoblB
  set v := hbSym.res.st.toState u (hbSym.res.pc.eval u + (((base + 44#64) + BitVec.ofNat 64 (4 * 10)) - 0x1000#64)) with hv
  have hvpc : v.pc = (base + 44#64) + BitVec.ofNat 64 (4 * 13) := by
    simp only [hv, SymState.toState_pc, hbSym.res, E.eval]
    exact bv_reloc_off (base + 44#64) _ _ _ rfl
  have hret := Steps.of_ret hbody 13 rfl v hvpc
  have hregs2 : RegsPreserved houtNodeClob u v := SymState.regsPreserved hbPres u _
  have hmem2 : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil hbMemNil u _
  refine ⟨_, Steps.of_eq (hst.trans (hstB.trans hret)) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change v.getReg .x1 &&& ~~~1#64 = _; rw [hregs2 .x1 (by decide), hregs1 .x1 (by decide)]
  · rw [MachineState.getReg_setPC]
    simp only [hv, SymState.toState_getReg, hbSym.res, RegFile.get, E.eval, BinOp.eval, hu5, hmem1]
    rw [show (0x1000#64 : Word) + BitVec.ofNat 64 64 = ADDR_HOUT from rfl, hm0]; rfl
  · simp only [MachineState.getReg_setPC, hv, SymState.toState_getReg, hbSym.res, RegFile.get,
      E.eval, BinOp.eval, hu11, hu7]
    rw [hm8, hm16, loNodeM_hi_rv64]
  · simp only [MachineState.getReg_setPC, hv, SymState.toState_getReg, hbSym.res, RegFile.get,
      E.eval, BinOp.eval, hu6, hu12]
    rw [hm16, top155_quintM_rv64]
  · intro r hr; rw [MachineState.getReg_setPC, hregs2 r hr, hregs1 r hr]
  · intro a; rw [MachineState.getMem_setPC, hmem2 a, hmem1 a]

/-! ### 5.2b gp-based `hout_nodec` / `hout_nodem` (sign and verify images)

`hout_nodec` = `li t0,-7` + a 12-insn body that loads through `gp` and replaces the top `k` bits of
`w1` by `q` with `srl/xor/sll/xor` by `t0` (`-k mod 64 = 64 - k`); `hout_nodem` = `li t0,-8; j body`.
Costs are those of the immediate-shift versions above (14/23 and 15/24). -/

theorem xor_hi_swap (w q : Word) (k n : Nat) (hkn : k + n = 64) :
    w ^^^ ((q ^^^ (w >>> n)) <<< n) = ((w <<< k) >>> k) ||| (q <<< n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h : i < n
  · simp [h, hi, show k + i < 64 by omega, show ¬ (k + i < k) by omega]
  · have h2 : ¬ (k + i < 64) := by omega
    simp only [h, hi, h2, decide_false, Bool.false_and, Bool.false_or, show n + (i - n) = i by omega]
    cases w.getLsbD i <;> cases q.getLsbD (i - n) <;> simp

private def hgcBlk : List (BitVec 32) := CODE_hout_gnodec.take 13
shrincs_block hgcSym := symRunGp {} hgcBlk 0x1000#64 20
private theorem hgcIndep : allPcIndep hgcBlk = true := rfl
private theorem hgcPres : regFilePreserved houtNodeClob hgcSym.res.st.regs = true := rfl
private theorem hgcMemNil : hgcSym.res.st.mem = [] := rfl

theorem houtNodeCg_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hout_gnodec) (s : MachineState) (hpc : s.pc = base) (h3 : s.getReg .x3 = GP)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hm24 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64) :
    ∃ t : MachineState,
      Steps image s 14 23 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (loNodeC ans).1 ∧
      t.getReg .x11 = (loNodeC ans).2.1.zeroExtend 64 ∧
      t.getReg .x12 = quint64 (loNodeC ans).2.2 ∧
      RegsPreserved houtNodeClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image base hgcBlk := by
    simpa [hgcBlk] using CodeAt.sub hcode 0 13 (by decide)
  have hobl : hgcSym.res.obligs s := by
    simp [Result.obligs, hgcSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] <;> decide
  have hst := symRunGp_reloc hgcSym hgcIndep hsub s hpc hobl h3
  set u := hgcSym.res.st.toState s (hgcSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 13) := by
    simp only [hu, SymState.toState_pc, hgcSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hret := Steps.of_ret hcode 13 rfl u hupc
  have hregs : RegsPreserved houtNodeClob s u := SymState.regsPreserved hgcPres s _
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hgcSym.res, RegFile.get,
      E.eval, BinOp.eval]
    change s.getMem ADDR_HOUT = _
    rw [hm0]; rfl
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hgcSym.res, RegFile.get,
      E.eval, BinOp.eval]
    change s.getMem (ADDR_HOUT + 8#64) ^^^
      ((rv64_divu (rv64_remu (s.getMem (ADDR_HOUT + 16#64)) (BitVec.ofNat 64 155)) (BitVec.ofNat 64 5) ^^^
        (s.getMem (ADDR_HOUT + 8#64) >>> 57)) <<< 57) = _
    rw [xor_hi_swap _ _ 7 57 rfl, hm8, hm16, loNodeC_hi_rv64]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hgcSym.res, RegFile.get,
      E.eval, BinOp.eval]
    change rv64_remu (rv64_remu (s.getMem (ADDR_HOUT + 16#64)) (BitVec.ofNat 64 155)) (BitVec.ofNat 64 5) = _
    rw [hm16, top155_quint_rv64]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hgcMemNil s _ a

private def hgmBlk : List (BitVec 32) := CODE_hout_gnodem
shrincs_block hgmSym := symRun {} hgmBlk 0x1000#64 4
private theorem hgmIndep : allPcIndep hgmBlk = true := rfl
private theorem hgmPres : regFilePreserved houtNodeClob hgmSym.res.st.regs = true := rfl
private theorem hgmMemNil : hgmSym.res.st.mem = [] := rfl
private def hgbBlk : List (BitVec 32) := (CODE_hout_gnodec.drop 1).take 12
shrincs_block hgbSym := symRunGp {} hgbBlk 0x1000#64 16
private theorem hgbIndep : allPcIndep hgbBlk = true := rfl
private theorem hgbPres : regFilePreserved houtNodeClob hgbSym.res.st.regs = true := rfl
private theorem hgbMemNil : hgbSym.res.st.mem = [] := rfl

/-- gp-based `hout_nodem` at `base`, gp-based `hout_nodec` (whose body it jumps into) right after it. -/
def HoutGMAt (image : Image) (base : Word) : Prop :=
  ∃ nb : Word, CodeAt image base CODE_hout_gnodem ∧ CodeAt image nb CODE_hout_gnodec ∧ nb = base + 8#64

theorem houtNodeMg_spec {image : Image} {base : Word}
    (hat : HoutGMAt image base) (s : MachineState) (hpc : s.pc = base) (h3 : s.getReg .x3 = GP)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hm24 : s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64) :
    ∃ t : MachineState,
      Steps image s 15 24 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (loNodeM ans).1 ∧
      t.getReg .x11 = (loNodeM ans).2.1.zeroExtend 64 ∧
      t.getReg .x12 = quint64 (loNodeM ans).2.2 ∧
      RegsPreserved houtNodeClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨_, hcode, hbody, rfl⟩ := hat
  have hobl : hgmSym.res.obligs s := by simp [Result.obligs, hgmSym.res, Oblig.all]
  have hst := symRun_reloc hgmSym hgmIndep hcode s hpc hobl
  set u := hgmSym.res.st.toState s (hgmSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = (base + 8#64) + BitVec.ofNat 64 (4 * 1) := by
    simp only [hu, SymState.toState_pc, hgmSym.res, E.eval]
    rw [BitVec.add_assoc]; exact bv_reloc_eq base _ _ rfl
  have hregs1 : RegsPreserved houtNodeClob s u := SymState.regsPreserved hgmPres s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil hgmMemNil s _
  have hu5 : u.getReg .x5 = 0xfffffffffffffff8#64 := by simp [hu, hgmSym.res, RegFile.get, E.eval]
  have hu3 : u.getReg .x3 = GP := by rw [hregs1 .x3 (by decide), h3]
  have hsubB : CodeAt image ((base + 8#64) + BitVec.ofNat 64 (4 * 1)) hgbBlk := by
    simpa [hgbBlk] using CodeAt.sub hbody 1 12 (by decide)
  have hoblB : hgbSym.res.obligs u := by
    simp [Result.obligs, hgbSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] <;> decide
  have hstB := symRunGp_reloc hgbSym hgbIndep hsubB u hupc hoblB hu3
  set v := hgbSym.res.st.toState u (hgbSym.res.pc.eval u + (((base + 8#64) + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hv
  have hvpc : v.pc = (base + 8#64) + BitVec.ofNat 64 (4 * 13) := by
    simp only [hv, SymState.toState_pc, hgbSym.res, E.eval]
    exact bv_reloc_off (base + 8#64) _ _ _ rfl
  have hret := Steps.of_ret hbody 13 rfl v hvpc
  have hregs2 : RegsPreserved houtNodeClob u v := SymState.regsPreserved hgbPres u _
  have hmem2 : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil hgbMemNil u _
  refine ⟨_, Steps.of_eq (hst.trans (hstB.trans hret)) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change v.getReg .x1 &&& ~~~1#64 = _; rw [hregs2 .x1 (by decide), hregs1 .x1 (by decide)]
  · rw [MachineState.getReg_setPC]
    simp only [hv, SymState.toState_getReg, hgbSym.res, RegFile.get, E.eval, BinOp.eval, hmem1]
    change s.getMem ADDR_HOUT = _
    rw [hm0]; rfl
  · simp only [MachineState.getReg_setPC, hv, SymState.toState_getReg, hgbSym.res, RegFile.get,
      E.eval, BinOp.eval, hu5, hmem1]
    change s.getMem (ADDR_HOUT + 8#64) ^^^
      ((rv64_divu (rv64_remu (s.getMem (ADDR_HOUT + 16#64)) (BitVec.ofNat 64 155)) (BitVec.ofNat 64 5) ^^^
        (s.getMem (ADDR_HOUT + 8#64) >>> 56)) <<< 56) = _
    rw [xor_hi_swap _ _ 8 56 rfl, hm8, hm16, loNodeM_hi_rv64]
  · simp only [MachineState.getReg_setPC, hv, SymState.toState_getReg, hgbSym.res, RegFile.get,
      E.eval, BinOp.eval, hmem1]
    change rv64_remu (rv64_remu (s.getMem (ADDR_HOUT + 16#64)) (BitVec.ofNat 64 155)) (BitVec.ofNat 64 5) = _
    rw [hm16, top155_quintM_rv64]
  · intro r hr; rw [MachineState.getReg_setPC, hregs2 r hr, hregs1 r hr]
  · intro a; rw [MachineState.getMem_setPC, hmem2 a, hmem1 a]

/-! ### 5.3 `hash_merge_c` (15 insns: 13 setup + 1 `ecall` + 1 `ret`) -/

private def hmcBlk : List (BitVec 32) := CODE_hash_merge_c.take 13
shrincs_block hmcSym := symRun {} hmcBlk 0x1000#64 16
private theorem hmcIndep : allPcIndep hmcBlk = true := rfl
def hashMergeCClob : List Reg := [.x5, .x6, .x10, .x11, .x12]
private theorem hmcPres : regFilePreserved hashMergeCClob hmcSym.res.st.regs = true := rfl
def hashBufRange : List (Nat × Nat) := [(0x1000, 0x1060)]

/-- `hash_merge_c` on raw argument words: hashes `[a0, a1, a2, a3, a5, a6, a4, a7]`. -/
theorem hashMergeRaw_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hash_merge_c) (s : MachineState) (hpc : s.pc = base) :
    let q := qBlock1 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13)
      (s.getReg .x15) (s.getReg .x16) (s.getReg .x14) (s.getReg .x17)
    SimRun image s (qQuery q) 15
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hashMergeCClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨15, 14 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  intro q
  have hsub : CodeAt image base hmcBlk := by
    simpa [hmcBlk] using CodeAt.sub hcode 0 13 (by decide)
  have hobl : hmcSym.res.obligs s := by simp [Result.obligs, hmcSym.res, Oblig.all]
  have hst1 := symRun_reloc hmcSym hmcIndep hsub s hpc hobl
  set u := hmcSym.res.st.toState s (hmcSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 13) := by
    simp only [hu, SymState.toState_pc, hmcSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregs1 : RegsPreserved hashMergeCClob s u := SymState.regsPreserved hmcPres s _
  have hmem1 : MemEqOutside hashBufRange s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [hmcSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 13 0x00000073#32 rfl u hupc, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := by simp [hu, hmcSym.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, hmcSym.res, RegFile.get, E.eval, ADDR_HBUF]
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, hmcSym.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by
    simp [hu, hmcSym.res, RegFile.get, E.eval, BinOp.eval, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = q := by
    apply hashInput_eq_qBlock1 u ADDR_HBUF hu10 hu11 (by decide) (by decide) <;>
      simp [hu, SymState.toState_getMem, hmcSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  have hhash := SimRun.of_hash hf_ec hu5 hv hq
  have hcomb := (SimRun.steps_then hst1 hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 14) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hcode 14 rfl (writeHash u ans) hpc2)
  refine hcomb.conseq (by decide) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [hu12] at hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _
    rw [writeHash_getReg, hregs1 .x1 (by decide)]
  · rw [MachineState.getMem_setPC]; exact hw.1
  · rw [MachineState.getMem_setPC]; exact hw.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.2
  · intro reg hreg
    rw [MachineState.getReg_setPC, writeHash_getReg]; exact hregs1 reg hreg
  · intro a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
    · exact hmem1 a ha
    all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  · simp [ExecCost.add, q, qBlock1, Query.blocks]; decide

theorem hashMergeC_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hash_merge_c) (s : MachineState) (hpc : s.pc = base)
    (w0 tree : Word) (l r : NodeC)
    (ha0 : s.getReg .x10 = w0) (ha1 : s.getReg .x11 = tree)
    (ha2 : s.getReg .x12 = l.1) (ha3 : s.getReg .x13 = l.2.1.zeroExtend 64)
    (ha4 : s.getReg .x14 = quint64 l.2.2)
    (ha5 : s.getReg .x15 = r.1) (ha6 : s.getReg .x16 = r.2.1.zeroExtend 64)
    (ha7 : s.getReg .x17 = quint64 r.2.2) :
    let q := qBlock1 w0 tree l.1 (l.2.1.zeroExtend 64) r.1 (r.2.1.zeroExtend 64) (quint64 l.2.2) (quint64 r.2.2)
    SimRun image s (qQuery q) 15
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hashMergeCClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨15, 14 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  intro q
  have h := hashMergeRaw_spec hcode s hpc
  simp only [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7] at h
  exact h

/-! ### 5.4 `hash_merge_m`
Sign/verify: 6-insn packing prefix falling through into `hash_merge_c` (21 steps).
Keygen: a standalone 19-insn routine (17 setup + `ecall` + `ret`). -/

/-- Sign/verify `hash_merge_m` at `base`, `hash_merge_c` right after its 6 words. -/
def HmmAt (image : Image) (base : Word) : Prop :=
  ∃ cb : Word, CodeAt image base HMM_PREFIX ∧ CodeAt image cb CODE_hash_merge_c ∧ cb = base + 24#64

private def hmmBlk : List (BitVec 32) := HMM_PREFIX
shrincs_block hmmSym := symRun {} hmmBlk 0x1000#64 8
private theorem hmmIndep : allPcIndep hmmBlk = true := rfl
def hashMergeMClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x16, .x17]
private theorem hmmPres : regFilePreserved hashMergeMClob hmmSym.res.st.regs = true := rfl
private theorem hmmMemNil : hmmSym.res.st.mem = [] := rfl

theorem hashMergeM_spec {image : Image} {base : Word}
    (hat : HmmAt image base) (s : MachineState) (hpc : s.pc = base)
    (w0 tree : Word) (l r : NodeM)
    (ha0 : s.getReg .x10 = w0) (ha1 : s.getReg .x11 = tree)
    (ha2 : s.getReg .x12 = l.1) (ha3 : s.getReg .x13 = l.2.1.zeroExtend 64)
    (ha4 : s.getReg .x14 = quint64 l.2.2)
    (ha5 : s.getReg .x15 = r.1) (ha6 : s.getReg .x16 = r.2.1.zeroExtend 64)
    (ha7 : s.getReg .x17 = quint64 r.2.2) :
    let q := qBlock1 w0 tree (packNodeM l).1 (packNodeM l).2 (packNodeM r).1 (packNodeM r).2 0#64 0#64
    SimRun image s (qQuery q) 21
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hashMergeMClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨21, 20 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  intro q
  obtain ⟨_, hcode, hc, rfl⟩ := hat
  have hobl : hmmSym.res.obligs s := by simp [Result.obligs, hmmSym.res, Oblig.all]
  have hst1 := symRun_reloc hmmSym hmmIndep hcode s hpc hobl
  set u := hmmSym.res.st.toState s (hmmSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + 24#64 := by
    simp only [hu, SymState.toState_pc, hmmSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregs1 : RegsPreserved hashMergeMClob s u := SymState.regsPreserved hmmPres s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil hmmMemNil s _
  have hraw := hashMergeRaw_spec hc u hupc
  have hq : qBlock1 (u.getReg .x10) (u.getReg .x11) (u.getReg .x12) (u.getReg .x13)
      (u.getReg .x15) (u.getReg .x16) (u.getReg .x14) (u.getReg .x17) = q := by
    simp [hu, hmmSym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7,
      q, packNodeM, quint64]
  rw [hq] at hraw
  refine ((SimRun.steps_then hst1 hraw).conseq (by decide) ?_)
  rintro t ans c ⟨c', ⟨hpc', h0, h8, h16, h24, hreg2, hmem2, rfl⟩, _, rfl⟩ _
  refine ⟨?_, h0, h8, h16, h24, ?_, ?_, ?_⟩
  · rw [hpc', hregs1 .x1 (by decide)]
  · exact hregs1.trans hreg2 (fun _ h => h) (fun _ h => by
      simp only [hashMergeCClob, hashMergeMClob, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
  · intro a ha; rw [hmem2 a ha, hmem1 a]
  · simp [ExecCost.add, hmmSym.res]; omega

private def hmkBlk : List (BitVec 32) := KG_CODE_hash_merge_m.take 16
shrincs_block hmkSym := symRun {} hmkBlk 0x1000#64 20
private theorem hmkIndep : allPcIndep hmkBlk = true := rfl
def hashMergeMKClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x28]
private theorem hmkPres : regFilePreserved hashMergeMKClob hmkSym.res.st.regs = true := rfl

/-- Keygen's `hash_merge_m` (16 straight-line insns, `ecall`, `ret`): right node in `a0..a2`, left
node in `a3..a5`, `w0` in `a6`, buffer base `s4 = 0x1000`; hashes `[w0, 0, l, r, 0, 0]`. -/
theorem hashMergeMK_spec {image : Image} {base : Word}
    (hcode : CodeAt image base KG_CODE_hash_merge_m) (s : MachineState) (hpc : s.pc = base)
    (w0 : Word) (l r : NodeM) (hs4 : s.getReg .x20 = 0x1000#64)
    (ha0 : s.getReg .x10 = r.1) (ha1 : s.getReg .x11 = r.2.1.zeroExtend 64)
    (ha2 : s.getReg .x12 = quint64 r.2.2)
    (ha3 : s.getReg .x13 = l.1) (ha4 : s.getReg .x14 = l.2.1.zeroExtend 64)
    (ha5 : s.getReg .x15 = quint64 l.2.2) (ha6 : s.getReg .x16 = w0) :
    let q := qBlock1 w0 0#64 (packNodeM l).1 (packNodeM l).2 (packNodeM r).1 (packNodeM r).2 0#64 0#64
    SimRun image s (qQuery q) 18
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hashMergeMKClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨18, 17 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  intro q
  have hsub : CodeAt image base hmkBlk := by
    simpa [hmkBlk] using CodeAt.sub hcode 0 16 (by decide)
  have hobl : hmkSym.res.obligs s := by
    (simp only [Result.obligs, hmkSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs4, BitVec.reduceAdd]); decide
  have hst1 := symRun_reloc hmkSym hmkIndep hsub s hpc hobl
  set u := hmkSym.res.st.toState s (hmkSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 16) := by
    simp only [hu, SymState.toState_pc, hmkSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregs1 : RegsPreserved hashMergeMKClob s u := SymState.regsPreserved hmkPres s _
  have hmem1 : MemEqOutside hashBufRange s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [hmkSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero, hs4, BitVec.reduceAdd] at heq
       have := congrArg BitVec.toNat heq; simp at h0 this; omega)
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 16 0x00000073#32 rfl u hupc, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := by simp [hu, hmkSym.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, hmkSym.res, RegFile.get, E.eval, ADDR_HBUF]
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, hmkSym.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by
    simp [hu, hmkSym.res, RegFile.get, E.eval, BinOp.eval, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = q := by
    apply hashInput_eq_qBlock1 u ADDR_HBUF hu10 hu11 (by decide) (by decide) <;>
      simp [hu, SymState.toState_getMem, hmkSym.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF,
        hs4, ha0, ha1, ha2, ha3, ha4, ha5, ha6, packNodeM, quint64]
  have hhash := SimRun.of_hash hf_ec hu5 hv hq
  have hcomb := (SimRun.steps_then hst1 hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 17) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hcode 17 rfl (writeHash u ans) hpc2)
  refine hcomb.conseq (by decide) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [hu12] at hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _
    rw [writeHash_getReg, hregs1 .x1 (by decide)]
  · rw [MachineState.getMem_setPC]; exact hw.1
  · rw [MachineState.getMem_setPC]; exact hw.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.2
  · intro reg hreg; rw [MachineState.getReg_setPC, writeHash_getReg]; exact hregs1 reg hreg
  · intro a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
    · exact hmem1 a ha
    all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  · simp [ExecCost.add, q, qBlock1, Query.blocks]; decide

/-! ### 5.4b Shared `hash64` tail (6 insns: `li t0,0; lui a0,0x1; li a1,64; addi a2,a0,64; ecall; ret`)
It ends `hash_merge_c` (word 9) and keygen's `hash_merge_m` (word 12); single-block hash sites
call it with `jal ra, hash64`. `hash64Pre s` is the caller state `s` (at the `jal`) with the
`jal`/setup register writes applied; the call returns in `writeHash (hash64Pre s) ans`. -/

def HASH64_TAIL : List (BitVec 32) :=
  [0x00000293#32, 0x00001537#32, 0x04000593#32, 0x04050613#32, 0x00000073#32, 0x00008067#32]

theorem hmc_hash64 {image : Image} {base : Word} (hcode : CodeAt image base CODE_hash_merge_c) :
    CodeAt image (base + BitVec.ofNat 64 (4 * 9)) HASH64_TAIL := by
  have h := CodeAt.sub hcode 9 6 (by decide)
  have he : (CODE_hash_merge_c.drop 9).take 6 = HASH64_TAIL := rfl
  rwa [he] at h

theorem hmk_hash64 {image : Image} {base : Word} (hcode : CodeAt image base KG_CODE_hash_merge_m) :
    CodeAt image (base + BitVec.ofNat 64 (4 * 12)) HASH64_TAIL := by
  have h := CodeAt.sub hcode 12 6 (by decide)
  have he : (KG_CODE_hash_merge_m.drop 12).take 6 = HASH64_TAIL := rfl
  rwa [he] at h

def hash64Clob : List Reg := [.x1, .x5, .x10, .x11, .x12]

def hash64Pre (s : MachineState) : MachineState :=
  ((((s.setReg .x1 (s.pc + 4#64)).setReg .x5 0#64).setReg .x10 ADDR_HBUF).setReg .x11 64#64).setReg
    .x12 ADDR_HOUT

@[simp] theorem hash64Pre_pc (s : MachineState) : (hash64Pre s).pc = s.pc := rfl
@[simp] theorem hash64Pre_getMem (s : MachineState) (a : Word) : (hash64Pre s).getMem a = s.getMem a := rfl
@[simp] theorem hash64Pre_x1 (s : MachineState) : (hash64Pre s).getReg .x1 = s.pc + 4#64 := rfl
@[simp] theorem hash64Pre_x5 (s : MachineState) : (hash64Pre s).getReg .x5 = 0#64 := rfl
@[simp] theorem hash64Pre_x10 (s : MachineState) : (hash64Pre s).getReg .x10 = ADDR_HBUF := rfl
@[simp] theorem hash64Pre_x11 (s : MachineState) : (hash64Pre s).getReg .x11 = 64#64 := rfl
@[simp] theorem hash64Pre_x12 (s : MachineState) : (hash64Pre s).getReg .x12 = ADDR_HOUT := rfl

theorem hash64Pre_regsPreserved (s : MachineState) : RegsPreserved hash64Clob s (hash64Pre s) := by
  intro r hr
  have h1 : r ≠ .x1 := fun h => hr (by subst h; simp [hash64Clob])
  have h5 : r ≠ .x5 := fun h => hr (by subst h; simp [hash64Clob])
  have h10 : r ≠ .x10 := fun h => hr (by subst h; simp [hash64Clob])
  have h11 : r ≠ .x11 := fun h => hr (by subst h; simp [hash64Clob])
  have h12 : r ≠ .x12 := fun h => hr (by subst h; simp [hash64Clob])
  unfold hash64Pre
  rw [MachineState.getReg_setReg_ne _ _ _ _ h12.symm, MachineState.getReg_setReg_ne _ _ _ _ h11.symm,
    MachineState.getReg_setReg_ne _ _ _ _ h10.symm, MachineState.getReg_setReg_ne _ _ _ _ h5.symm,
    MachineState.getReg_setReg_ne _ _ _ _ h1.symm]

theorem hash64Pre_getReg (s : MachineState) {r : Reg} (hr : r ∉ hash64Clob) :
    (hash64Pre s).getReg r = s.getReg r := hash64Pre_regsPreserved s r hr

/-- `RegsPreserved` through a block and then `hash64Pre`: the clobber list must cover `hash64Clob`. -/
theorem RegsPreserved.hash64Pre {c c' : List Reg} {s t : MachineState} (h : RegsPreserved c s t)
    (hc : ∀ r ∈ c, r ∈ c') (hh : ∀ r ∈ hash64Clob, r ∈ c') :
    RegsPreserved c' s (Base.hash64Pre t) :=
  h.trans (hash64Pre_regsPreserved t) hc hh

theorem MemEqOutside.hash64Pre {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ranges s t) : MemEqOutside ranges s (Base.hash64Pre t) := fun a ha =>
  (hash64Pre_getMem t a).trans (h a ha)

theorem hashInput_hash64Pre (s : MachineState) (w0 w1 w2 w3 w4 w5 w6 w7 : Word)
    (m0 : s.getMem ADDR_HBUF = w0) (m1 : s.getMem (ADDR_HBUF + 8#64) = w1)
    (m2 : s.getMem (ADDR_HBUF + 16#64) = w2) (m3 : s.getMem (ADDR_HBUF + 24#64) = w3)
    (m4 : s.getMem (ADDR_HBUF + 32#64) = w4) (m5 : s.getMem (ADDR_HBUF + 40#64) = w5)
    (m6 : s.getMem (ADDR_HBUF + 48#64) = w6) (m7 : s.getMem (ADDR_HBUF + 56#64) = w7) :
    hashInput (hash64Pre s) = qBlock1 w0 w1 w2 w3 w4 w5 w6 w7 :=
  hashInput_eq_qBlock1 (hash64Pre s) ADDR_HBUF rfl rfl (by decide) (by decide) w0 w1 w2 w3 w4 w5 w6 w7
    m0 m1 m2 m3 m4 m5 m6 m7

private theorem hashInput_setPC (s : MachineState) (p : Word) : hashInput (s.setPC p) = hashInput s := rfl

private theorem Steps.of_addi' {image : Image} {s : MachineState} {rd rs1 : Reg} {imm : BitVec 12}
    {v p : Word} (hf : fetch image s = some (.base (.ADDI rd rs1 imm)))
    (hv : s.getReg rs1 + signExtend12 imm = v) (hp : s.pc + 4#64 = p) :
    Steps image s 1 1 ((s.setReg rd v).setPC p) := by
  have hs : ordinaryStep s (.base (.ADDI rd rs1 imm)) = some ((s.setReg rd v).setPC p) := by
    subst hv hp; simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem Steps.of_lui' {image : Image} {s : MachineState} {rd : Reg} {imm : BitVec 20}
    {v p : Word} (hf : fetch image s = some (.base (.LUI rd imm)))
    (hv : ((imm.zeroExtend 32 : BitVec 32) <<< 12).signExtend 64 = v) (hp : s.pc + 4#64 = p) :
    Steps image s 1 1 ((s.setReg rd v).setPC p) := by
  have hs : ordinaryStep s (.base (.LUI rd imm)) = some ((s.setReg rd v).setPC p) := by
    subst hv hp; simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private def h64X1 (s : MachineState) (hb : Word) : MachineState :=
  (s.setReg .x1 (s.pc + 4#64)).setPC hb
private def h64X2 (s : MachineState) (hb : Word) : MachineState :=
  ((h64X1 s hb).setReg .x5 0#64).setPC (hb + BitVec.ofNat 64 (4 * 1))
private def h64X3 (s : MachineState) (hb : Word) : MachineState :=
  ((h64X2 s hb).setReg .x10 ADDR_HBUF).setPC (hb + BitVec.ofNat 64 (4 * 2))
private def h64X4 (s : MachineState) (hb : Word) : MachineState :=
  ((h64X3 s hb).setReg .x11 64#64).setPC (hb + BitVec.ofNat 64 (4 * 3))
private def h64X5 (s : MachineState) (hb : Word) : MachineState :=
  ((h64X4 s hb).setReg .x12 ADDR_HOUT).setPC (hb + BitVec.ofNat 64 (4 * 4))

private theorem h64X5_eq (s : MachineState) (hb : Word) :
    h64X5 s hb = (hash64Pre s).setPC (hb + BitVec.ofNat 64 (4 * 4)) := rfl

private theorem h64_pc_succ (hb : Word) (k : Nat) :
    hb + BitVec.ofNat 64 (4 * k) + 4#64 = hb + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

/-- `jal ra, hash64` from `s`: one `HASH` query on the 64 bytes at `ADDR_HBUF`, returning to
`s.pc + 4` in the state `writeHash (hash64Pre s) ans` (7 steps). -/
theorem SimRun.of_hash64 {image : Image} {hb : Word} (hcode : CodeAt image hb HASH64_TAIL)
    {s : MachineState} {off : BitVec 21} {q : Query}
    (hf : fetch image s = some (.base (.JAL .x1 off)))
    (ht : s.pc + signExtend21 off = hb)
    (hP : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (hq : hashInput (hash64Pre s) = q) :
    SimRun image s (qQuery q) 7
      (fun t a c => t = writeHash (hash64Pre s) a ∧
        c = ⟨7, 6 + ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩) := by
  have h0 : Steps image s 1 1 (h64X1 s hb) := by
    have h := Steps.of_jal_ra hf; rw [ht] at h; exact h
  have hp1 : (h64X1 s hb).pc = hb + BitVec.ofNat 64 (4 * 0) := (BitVec.add_zero hb).symm
  have h1 : Steps image (h64X1 s hb) 1 1 (h64X2 s hb) :=
    Steps.of_addi' (rd := .x5) (rs1 := .x0) (imm := 0#12) (by rw [CodeAt.fetch_at hcode 0 0x00000293#32 rfl _ hp1]; rfl)
      (show (0#64 : Word) + signExtend12 0#12 = 0#64 by decide) (by rw [hp1]; exact h64_pc_succ hb 0)
  have hp2 : (h64X2 s hb).pc = hb + BitVec.ofNat 64 (4 * 1) := rfl
  have h2 : Steps image (h64X2 s hb) 1 1 (h64X3 s hb) :=
    Steps.of_lui' (rd := .x10) (imm := 1#20) (by rw [CodeAt.fetch_at hcode 1 0x00001537#32 rfl _ hp2]; rfl)
      (show (((1#20 : BitVec 20).zeroExtend 32 : BitVec 32) <<< 12).signExtend 64 = ADDR_HBUF by decide)
      (by rw [hp2]; exact h64_pc_succ hb 1)
  have hp3 : (h64X3 s hb).pc = hb + BitVec.ofNat 64 (4 * 2) := rfl
  have h3 : Steps image (h64X3 s hb) 1 1 (h64X4 s hb) :=
    Steps.of_addi' (rd := .x11) (rs1 := .x0) (imm := 64#12) (by rw [CodeAt.fetch_at hcode 2 0x04000593#32 rfl _ hp3]; rfl)
      (show (0#64 : Word) + signExtend12 64#12 = 64#64 by decide) (by rw [hp3]; exact h64_pc_succ hb 2)
  have hp4 : (h64X4 s hb).pc = hb + BitVec.ofNat 64 (4 * 3) := rfl
  have h4 : Steps image (h64X4 s hb) 1 1 (h64X5 s hb) :=
    Steps.of_addi' (rd := .x12) (rs1 := .x10) (imm := 64#12) (by rw [CodeAt.fetch_at hcode 3 0x04050613#32 rfl _ hp4]; rfl)
      (show ADDR_HBUF + signExtend12 64#12 = ADDR_HOUT by decide) (by rw [hp4]; exact h64_pc_succ hb 3)
  have hp5 : (h64X5 s hb).pc = hb + BitVec.ofNat 64 (4 * 4) := rfl
  have hpre : Steps image s 5 5 (h64X5 s hb) := h0.trans (h1.trans (h2.trans (h3.trans h4)))
  have hfE : fetch image (h64X5 s hb) = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 4 0x00000073#32 rfl _ hp5, decode_ecall]
  have ht0 : (h64X5 s hb).getReg .x5 = 0#64 := rfl
  have hv : hashArgumentsValid (h64X5 s hb) = true :=
    hashArgumentsValid_of (h64X5 s hb) ADDR_HBUF ADDR_HOUT 1 rfl rfl rfl le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hq5 : hashInput (h64X5 s hb) = q := by rw [h64X5_eq, hashInput_setPC]; exact hq
  have hcomb := (SimRun.steps_then hpre (SimRun.of_hash hfE ht0 hv hq5)).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP' _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP'
      have hpc6 : (writeHash (h64X5 s hb) ans).pc = hb + BitVec.ofNat 64 (4 * 5) := by
        rw [writeHash_pc, hp5]; exact h64_pc_succ hb 4
      exact Steps.of_ret hcode 5 rfl (writeHash (h64X5 s hb) ans) hpc6)
  refine hcomb.conseq (by decide) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  refine ⟨?_, ?_⟩
  · show (writeHash (h64X5 s hb) ans).setPC ((writeHash (h64X5 s hb) ans).getReg .x1 &&& ~~~1#64) =
      writeHash (hash64Pre s) ans
    have hx : (writeHash (h64X5 s hb) ans).getReg .x1 &&& ~~~1#64 = s.pc + 4#64 := hP
    rw [hx]; rfl
  · unfold ExecCost.add
    congr 1 <;> simp only [] <;> omega

/-! ### 5.5 `run_chain_c` (24 insns): unified Fermat-5 `NodeC` chain runner
Each step hashes, then calls `hout_nodec` (`jal ra` at word 18, image-dependent offset); `ra` is
parked in `t5` and the routine returns with `jr t5` (word 22). Word 23 is the `steps = 0` `ret`. -/

/-- Generic monadic `NodeC` chain matching `bgsGuardChainF`, `bgsEdgeChainF`, and `wotsChainF`. -/
def chainIdealC (w0Base tree : Word) (sh : Nat) : Nat → NodeC → Nat → OracleComp HashSpec NodeC
  | _, node, 0 => pure node
  | start, node, steps + 1 => do
    let w0 := w0Base ||| (BitVec.ofNat 64 start <<< sh)
    let ans ← qQuery (qBlock1 w0 tree node.1 (node.2.1.zeroExtend 64) 0#64 0#64 (quint64 node.2.2) 0#64)
    chainIdealC w0Base tree sh (start + 1) (loNodeC ans) steps

theorem chainIdealC_bounded (w0Base tree : Word) (sh start steps : Nat) (node : NodeC) :
    AllQueriesBounded (chainIdealC w0Base tree sh start node steps) := by
  induction steps generalizing start node with
  | zero => exact trivial
  | succ k ih => exact ⟨by simp [qBlock1, Query.blocks], fun ans => ih (start + 1) (loNodeC ans)⟩

/-- A `hout_nodec` at `hb` meeting the 14-step contract; with `g`, entry may assume `x3 = GP`. -/
def HoutCOk (image : Image) (hb : Word) (g : Bool) : Prop :=
  ∀ s : MachineState, s.pc = hb → (g = true → s.getReg .x3 = GP) → ∀ ans : BitVec 256,
    s.getMem ADDR_HOUT = ans.extractLsb' 0 64 →
    s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 →
    s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 →
    s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 →
    ∃ t : MachineState,
      Steps image s 14 23 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (loNodeC ans).1 ∧
      t.getReg .x11 = (loNodeC ans).2.1.zeroExtend 64 ∧
      t.getReg .x12 = quint64 (loNodeC ans).2.2 ∧
      RegsPreserved houtNodeClob s t ∧
      (∀ a, t.getMem a = s.getMem a)

theorem houtCOk_of_code {image : Image} {hb : Word} (h : CodeAt image hb CODE_hout_nodec) (g : Bool) :
    HoutCOk image hb g :=
  fun s hpc _ ans hm0 hm8 hm16 hm24 => houtNodeC_spec h s hpc ans hm0 hm8 hm16 hm24

theorem houtCOk_of_gcode {image : Image} {hb : Word} (h : CodeAt image hb CODE_hout_gnodec) :
    HoutCOk image hb true :=
  fun s hpc h3 ans hm0 hm8 hm16 hm24 => houtNodeCg_spec h s hpc (h3 rfl) ans hm0 hm8 hm16 hm24

/-- `run_chain_c` at `base`: `RC_HEAD`, `jal ra, hout_nodec` (word `w`), `RC_TAIL`; `hout_nodec` at `hb`. -/
def RcAt (image : Image) (base : Word) (g : Bool) : Prop :=
  ∃ (w : BitVec 32) (off : BitVec 21) (hb : Word),
    CodeAt image base (RC_HEAD ++ w :: RC_TAIL) ∧
    decodeInstruction w = some (.base (.JAL .x1 off)) ∧
    HoutCOk image hb g ∧
    base + BitVec.ofNat 64 (4 * 18) + signExtend21 off = hb

private theorem rc_len (w : BitVec 32) : (RC_HEAD ++ w :: RC_TAIL).length = 24 := by
  simp [RC_HEAD, RC_TAIL]

private theorem rc_sub {image : Image} {base : Word} {w : BitVec 32}
    (hcode : CodeAt image base (RC_HEAD ++ w :: RC_TAIL)) (idx len : Nat) (blk : List (BitVec 32))
    (hlen : idx + len ≤ 24) (hblk : ((RC_HEAD ++ w :: RC_TAIL).drop idx).take len = blk) :
    CodeAt image (base + BitVec.ofNat 64 (4 * idx)) blk := by
  have h := CodeAt.sub hcode idx len (by rw [rc_len]; exact hlen)
  rwa [hblk] at h

private def rcBlk0 : List (BitVec 32) := RC_HEAD.take 1
private def rcBlkSetup : List (BitVec 32) := (RC_HEAD.drop 1).take 6
private def rcBlkPre : List (BitVec 32) := (RC_HEAD.drop 7).take 10
private def rcBlkPost : List (BitVec 32) := RC_TAIL.take 3

shrincs_block rcSym0 := symRun {} rcBlk0 0x1000#64 4
shrincs_block rcSymSetup := symRun {} rcBlkSetup 0x1000#64 10
shrincs_block rcSymPre := symRun {} rcBlkPre 0x1000#64 14
shrincs_block rcSymPost := symRun {} rcBlkPost 0x1000#64 7

private theorem rcIndep0 : allPcIndep rcBlk0 = true := rfl
private theorem rcIndepSetup : allPcIndep rcBlkSetup = true := rfl
private theorem rcIndepPre : allPcIndep rcBlkPre = true := rfl
private theorem rcIndepPost : allPcIndep rcBlkPost = true := rfl

def runChainCClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x16, .x17, .x30, .x31]
/-- Registers written between the loop head and the `bnez` block (pre block, `jal`, `hout_nodec`). -/
private def rcClobBody : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12]
private theorem rcPres0 : regFilePreserved runChainCClob rcSym0.res.st.regs = true := rfl
private theorem rcPresSetup : regFilePreserved runChainCClob rcSymSetup.res.st.regs = true := rfl
private theorem rcPresPre : regFilePreserved rcClobBody rcSymPre.res.st.regs = true := rfl
private theorem rcPresPost : regFilePreserved [.x16, .x17] rcSymPost.res.st.regs = true := rfl
private theorem rcMemNil0 : rcSym0.res.st.mem = [] := rfl
private theorem rcMemNilPost : rcSymPost.res.st.mem = [] := rfl

/-- One loop iteration (loop head, word 7, to just after `bnez`, word 22 or back to word 7). -/
private theorem runChainC_iter {image : Image} {base : Word} {w : BitVec 32} {off : BitVec 21} {hb : Word}
    (hcode : CodeAt image base (RC_HEAD ++ w :: RC_TAIL))
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    {g : Bool} (hhout : HoutCOk image hb g)
    (hjt : base + BitVec.ofNat 64 (4 * 18) + signExtend21 off = hb)
    (w0Base tree : Word) (sh : Nat) (hsh : sh < 64) (start n : Nat) (hn : n + 1 < 2 ^ 64)
    (node : NodeC) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 7)) (h3 : g = true → s.getReg .x3 = GP)
    (h10 : s.getReg .x10 = node.1) (h11 : s.getReg .x11 = node.2.1.zeroExtend 64)
    (h12 : s.getReg .x12 = quint64 node.2.2) (h31 : s.getReg .x31 = ADDR_HBUF)
    (h13 : s.getReg .x13 = w0Base) (h15 : s.getReg .x15 = BitVec.ofNat 64 sh)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 start) (h17 : s.getReg .x17 = BitVec.ofNat 64 (n + 1))
    (hm8 : s.getMem (ADDR_HBUF + 8#64) = tree) (hm32 : s.getMem (ADDR_HBUF + 32#64) = 0#64)
    (hm40 : s.getMem (ADDR_HBUF + 40#64) = 0#64) (hm56 : s.getMem (ADDR_HBUF + 56#64) = 0#64) :
    SimRun image s (qQuery (qBlock1 (w0Base ||| (BitVec.ofNat 64 start <<< sh)) tree
        node.1 (node.2.1.zeroExtend 64) 0#64 0#64 (quint64 node.2.2) 0#64)) 29
      (fun v ans c =>
        v.pc = (if n = 0 then base + BitVec.ofNat 64 (4 * 22) else base + BitVec.ofNat 64 (4 * 7)) ∧
        v.getReg .x10 = (loNodeC ans).1 ∧ v.getReg .x11 = (loNodeC ans).2.1.zeroExtend 64 ∧
        v.getReg .x12 = quint64 (loNodeC ans).2.2 ∧ v.getReg .x31 = ADDR_HBUF ∧
        v.getReg .x13 = w0Base ∧ v.getReg .x15 = BitVec.ofNat 64 sh ∧
        v.getReg .x16 = BitVec.ofNat 64 (start + 1) ∧ v.getReg .x17 = BitVec.ofNat 64 n ∧
        v.getReg .x30 = s.getReg .x30 ∧
        v.getMem (ADDR_HBUF + 8#64) = tree ∧ v.getMem (ADDR_HBUF + 32#64) = 0#64 ∧
        v.getMem (ADDR_HBUF + 40#64) = 0#64 ∧ v.getMem (ADDR_HBUF + 56#64) = 0#64 ∧
        RegsPreserved runChainCClob s v ∧ MemEqOutside hashBufRange s v ∧
        c = ⟨29, 37 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  -- 1. words 7..16: build the hash block, set up `ecall` arguments
  have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) rcBlkPre :=
    rc_sub hcode 7 10 rcBlkPre (by decide) (by simp [rcBlkPre, RC_HEAD, RC_TAIL])
  have hoblPre : rcSymPre.res.obligs s := by
    simp [Result.obligs, rcSymPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h31, ADDR_HBUF]; decide
  have hst1 := symRun_reloc rcSymPre rcIndepPre hsubPre s hpc hoblPre
  set u := rcSymPre.res.st.toState s (rcSymPre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 7)) - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 17) := by
    simp only [hu, SymState.toState_pc, rcSymPre.res, E.eval]
    exact bv_reloc_off base _ _ _ rfl
  have hregs1 : RegsPreserved rcClobBody s u := SymState.regsPreserved rcPresPre s _
  have hmem1 : MemEqOutside hashBufRange s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [rcSymPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, h31, ADDR_HBUF] at this; omega)
  -- 2. word 17: `ecall`
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 17 0x00000073#32 (by simp [RC_HEAD, RC_TAIL]) u hupc, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := by simp [hu, rcSymPre.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, rcSymPre.res, RegFile.get, E.eval, h31]
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, rcSymPre.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by
    simp [hu, rcSymPre.res, RegFile.get, E.eval, BinOp.eval, h31, ADDR_HBUF, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hsh_mod : (BitVec.ofNat 64 sh).toNat % 64 = sh := by
    rw [bv_ofNat_toNat_of_lt (lt_trans hsh (by decide)), Nat.mod_eq_of_lt hsh]
  have hm8u : u.getMem (ADDR_HBUF + 8#64) = tree := by
    simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, ADDR_HBUF]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact hm8
  have hm32u : u.getMem (ADDR_HBUF + 32#64) = 0#64 := by
    simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, ADDR_HBUF]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact hm32
  have hm40u : u.getMem (ADDR_HBUF + 40#64) = 0#64 := by
    simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, ADDR_HBUF]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact hm40
  have hm56u : u.getMem (ADDR_HBUF + 56#64) = 0#64 := by
    simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, ADDR_HBUF]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact hm56
  have hq : hashInput u = qBlock1 (w0Base ||| (BitVec.ofNat 64 start <<< sh)) tree
      node.1 (node.2.1.zeroExtend 64) 0#64 0#64 (quint64 node.2.2) 0#64 := by
    apply hashInput_eq_qBlock1 u ADDR_HBUF hu10 hu11 (by decide) (by decide)
    · simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h31, h13, h15, h16, hsh_mod, ADDR_HBUF]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), BitVec.or_comm]
    · exact hm8u
    · simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, h10, ADDR_HBUF]
      rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    · simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, h11, ADDR_HBUF]
      rw [if_neg (by decide), if_pos (by decide)]
    · exact hm32u
    · exact hm40u
    · simp only [hu, SymState.toState_getMem, rcSymPre.res, memEval, Addr.eval, E.eval, h31, h12, ADDR_HBUF]
      rw [if_pos (by decide)]
    · exact hm56u
  have hhash := SimRun.of_hash hf_ec hu5 hv hq
  refine ((SimRun.steps_then hst1 hhash).then_steps_var (M := 18) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro t ans c ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
  -- 3. word 18: `jal ra, hout_nodec`
  have hpcJ : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 18) := by
    rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
  have hfJ : fetch image (writeHash u ans) = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hcode 18 w (by simp [RC_HEAD, RC_TAIL]) _ hpcJ, hdec]
  have hstJ := Steps.of_jal_ra hfJ
  set s2 := ((writeHash u ans).setReg .x1 ((writeHash u ans).pc + 4#64)).setPC
    ((writeHash u ans).pc + signExtend21 off) with hs2
  have hs2pc : s2.pc = hb := by rw [hs2, pc_setPC, hpcJ]; exact hjt
  have hs2x1 : s2.getReg .x1 = base + BitVec.ofNat 64 (4 * 19) := by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x1) (by decide), hpcJ,
      BitVec.add_assoc]; rfl
  have hjalP : RegsPreserved [.x1] (writeHash u ans) s2 := fun r hr => by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 r _ (fun h => hr (by subst h; simp))]
  have hs2mem : ∀ a, s2.getMem a = (writeHash u ans).getMem a := fun a => by
    rw [hs2, MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- 4. `hout_nodec`, returning to word 19
  have hw := writeHash_getMem_words u ans
  rw [hu12] at hw
  obtain ⟨s3, hstH, hs3pc, hs3_10, hs3_11, hs3_12, hregH, hmemH⟩ :=
    hhout s2 hs2pc (fun hg => by have h3' := h3 hg; gp3) ans (by rw [hs2mem]; exact hw.1) (by rw [hs2mem]; exact hw.2.1)
      (by rw [hs2mem]; exact hw.2.2.1) (by rw [hs2mem]; exact hw.2.2.2)
  have hs3pc' : s3.pc = base + BitVec.ofNat 64 (4 * 19) := by
    rw [hs3pc, hs2x1]; exact bv_ret_addr_aligned hcode 19 (by simp [RC_HEAD, RC_TAIL])
  have hwhP : RegsPreserved [] u (writeHash u ans) := fun r _ => writeHash_getReg u ans r
  have hbody : RegsPreserved rcClobBody s s3 :=
    ((hregs1.trans hwhP (fun _ h => h) (by decide)).trans hjalP (fun _ h => h) (by decide)).trans
      hregH (fun _ h => h) (by decide)
  -- 5. words 19..21: `addi a6`, `addi a7`, `bnez a7, loop`
  have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) rcBlkPost :=
    rc_sub hcode 19 3 rcBlkPost (by decide) (by simp [rcBlkPost, RC_HEAD, RC_TAIL])
  have hoblPost : rcSymPost.res.obligs s3 := by simp [Result.obligs, rcSymPost.res, Oblig.all]
  have hst2 := symRun_reloc rcSymPost rcIndepPost hsubPost s3 hs3pc' hoblPost
  set s4 := rcSymPost.res.st.toState s3
    (rcSymPost.res.pc.eval s3 + ((base + BitVec.ofNat 64 (4 * 19)) - 0x1000#64)) with hs4
  have hregP : RegsPreserved [.x16, .x17] s3 s4 := SymState.regsPreserved rcPresPost s3 _
  have hmemP : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil rcMemNilPost s3 _
  have h16s3 : s3.getReg .x16 = BitVec.ofNat 64 start := by rw [hbody .x16 (by decide), h16]
  have h17s3 : s3.getReg .x17 = BitVec.ofNat 64 (n + 1) := by rw [hbody .x17 (by decide), h17]
  have hsub1 : BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := bv_add_neg_one hn
  have hs4pc : s4.pc = (if n = 0 then base + BitVec.ofNat 64 (4 * 22) else base + BitVec.ofNat 64 (4 * 7)) := by
    by_cases hn0 : n = 0
    · subst hn0
      have hz : (BitVec.ofNat 64 0 != 0#64) = false := by decide
      rw [if_pos rfl]
      simp only [hs4, SymState.toState_pc, rcSymPost.res, E.eval, BinOp.eval, CmpOp.eval, h17s3, hsub1, hz,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    · have hne0 : (BitVec.ofNat 64 n != 0#64) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact hn0 (by simpa using this)
      rw [if_neg hn0]
      simp only [hs4, SymState.toState_pc, rcSymPost.res, E.eval, BinOp.eval, CmpOp.eval, h17s3, hsub1, hne0,
        ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
  refine ⟨18, 27, s4, le_rfl, Steps.of_eq (hstJ.trans (hstH.trans hst2)) rfl rfl, hs4pc,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hregP .x10 (by decide), hs3_10]
  · rw [hregP .x11 (by decide), hs3_11]
  · rw [hregP .x12 (by decide), hs3_12]
  · rw [hregP .x31 (by decide), hbody .x31 (by decide), h31]
  · rw [hregP .x13 (by decide), hbody .x13 (by decide), h13]
  · rw [hregP .x15 (by decide), hbody .x15 (by decide), h15]
  · simp only [hs4, SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, BinOp.eval, h16s3]
    exact bv_ofNat_add start 1
  · simp only [hs4, SymState.toState_getReg, rcSymPost.res, RegFile.get, E.eval, BinOp.eval, h17s3, hsub1]
  · rw [hregP .x30 (by decide), hbody .x30 (by decide)]
  · rw [hmemP, hmemH, hs2mem, writeHash_getMem_ne u ans _]
    · exact hm8u
    all_goals (rw [hu12]; decide)
  · rw [hmemP, hmemH, hs2mem, writeHash_getMem_ne u ans _]
    · exact hm32u
    all_goals (rw [hu12]; decide)
  · rw [hmemP, hmemH, hs2mem, writeHash_getMem_ne u ans _]
    · exact hm40u
    all_goals (rw [hu12]; decide)
  · rw [hmemP, hmemH, hs2mem, writeHash_getMem_ne u ans _]
    · exact hm56u
    all_goals (rw [hu12]; decide)
  · exact hbody.trans hregP (by decide) (by decide)
  · intro a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    rw [hmemP a, hmemH a, hs2mem a, writeHash_getMem_ne u ans a]
    · exact hmem1 a ha
    all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  · simp [ExecCost.add, qBlock1, Query.blocks] <;> decide

private theorem runChainC_loop {image : Image} {base : Word} {w : BitVec 32} {off : BitVec 21} {hb : Word}
    (hcode : CodeAt image base (RC_HEAD ++ w :: RC_TAIL))
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    {g : Bool} (hhout : HoutCOk image hb g)
    (hjt : base + BitVec.ofNat 64 (4 * 18) + signExtend21 off = hb)
    (w0Base tree : Word) (sh : Nat) (hsh : sh < 64) :
    ∀ (steps : Nat) (start : Nat) (hbound : start + (steps + 1) < 2 ^ 64) (node : NodeC) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 7) →
      (g = true → s.getReg .x3 = GP) →
      s.getReg .x10 = node.1 →
      s.getReg .x11 = node.2.1.zeroExtend 64 →
      s.getReg .x12 = quint64 node.2.2 →
      s.getReg .x31 = ADDR_HBUF →
      s.getReg .x13 = w0Base →
      s.getReg .x15 = BitVec.ofNat 64 sh →
      s.getReg .x16 = BitVec.ofNat 64 start →
      s.getReg .x17 = BitVec.ofNat 64 (steps + 1) →
      s.getMem (ADDR_HBUF + 8#64) = tree →
      s.getMem (ADDR_HBUF + 32#64) = 0#64 →
      s.getMem (ADDR_HBUF + 40#64) = 0#64 →
      s.getMem (ADDR_HBUF + 56#64) = 0#64 →
      SimRun image s (chainIdealC w0Base tree sh start node (steps + 1)) (29 * (steps + 1))
        (fun t res c =>
          t.pc = base + BitVec.ofNat 64 (4 * 22) ∧
          t.getReg .x10 = res.1 ∧
          t.getReg .x11 = res.2.1.zeroExtend 64 ∧
          t.getReg .x12 = quint64 res.2.2 ∧
          t.getReg .x30 = s.getReg .x30 ∧
          RegsPreserved runChainCClob s t ∧
          MemEqOutside hashBufRange s t ∧
          c = ⟨29 * (steps + 1), (37 + ORACLE_QUERY_RISCV_CYCLES) * (steps + 1), steps + 1, steps + 1⟩) := by
  intro steps
  induction steps with
  | zero =>
    intro start hbound node s hpc h3 h10 h11 h12 h31 h13 h15 h16 h17 hm8 hm32 hm40 hm56
    have hit := runChainC_iter hcode hdec hhout hjt w0Base tree sh hsh start 0 (by omega) node s hpc h3
      h10 h11 h12 h31 h13 h15 h16 h17 hm8 hm32 hm40 hm56
    have hstep := hit.bind (m₂ := 0) (ideal₂ := fun ans => pure (loNodeC ans))
      (P₂ := fun v ans _ t res c2 => t = v ∧ res = loNodeC ans ∧ c2 = ⟨0, 0, 0, 0⟩)
      (fun v ans _ _ _ => SimRun.of_steps_val (loNodeC ans) (Steps.refl v))
    refine hstep.conseq (by decide) ?_
    rintro t res c ⟨v, ans, c1, c2, ⟨hpc', h10', h11', h12', _, _, _, _, _, h30', _, _, _, _, hreg, hmem, rfl⟩,
      _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
    refine ⟨by rw [hpc', if_pos rfl], h10', h11', h12', h30', hreg, hmem, ?_⟩
    simp [ExecCost.add]
  | succ k ih =>
    intro start hbound node s hpc h3 h10 h11 h12 h31 h13 h15 h16 h17 hm8 hm32 hm40 hm56
    have hit := runChainC_iter hcode hdec hhout hjt w0Base tree sh hsh start (k + 1) (by omega) node s hpc h3
      h10 h11 h12 h31 h13 h15 h16 h17 hm8 hm32 hm40 hm56
    have hcomb := hit.bind (fun v ans _ hP _ => by
      obtain ⟨vpc, v10, v11, v12, v31, v13, v15, v16, v17, _, vm8, vm32, vm40, vm56, vreg, _, _⟩ := hP
      rw [if_neg (Nat.succ_ne_zero k)] at vpc
      exact ih (start + 1) (by omega) (loNodeC ans) v vpc
        (fun hg => (vreg .x3 (by decide)).trans (h3 hg)) v10 v11 v12 v31 v13 v15 v16 v17 vm8 vm32 vm40 vm56)
    refine hcomb.conseq (by omega) ?_
    rintro t res c ⟨v, ans, c1, c2, hP1, _, hP2, _, rfl⟩ _
    obtain ⟨_, _, _, _, _, _, _, _, _, hv30, _, _, _, _, hreg1, hmem1, rfl⟩ := hP1
    obtain ⟨hpc2, h10', h11', h12', h30', hreg2, hmem2, rfl⟩ := hP2
    refine ⟨hpc2, h10', h11', h12', h30'.trans hv30,
      hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), hmem1.trans hmem2, ?_⟩
    simp only [ExecCost.add]; congr 1 <;> ring

/-- Full specification of `run_chain_c` (24 insns), valid for ALL `steps` (`0` or `> 0`).
`ra` is clobbered (by the inner `jal`); the routine returns through the copy parked in `t5`. -/
theorem runChainC_spec {image : Image} {base : Word}
    {g : Bool} (hat : RcAt image base g) (s : MachineState) (hpc : s.pc = base)
    (h3 : g = true → s.getReg .x3 = GP)
    (w0Base tree : Word) (sh start steps : Nat) (hsh : sh < 64)
    (hbound : start + steps < 2 ^ 64) (node : NodeC)
    (ha0 : s.getReg .x10 = node.1) (ha1 : s.getReg .x11 = node.2.1.zeroExtend 64)
    (ha2 : s.getReg .x12 = quint64 node.2.2) (ha3 : s.getReg .x13 = w0Base)
    (ha4 : s.getReg .x14 = tree) (ha5 : s.getReg .x15 = BitVec.ofNat 64 sh)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 start) (ha7 : s.getReg .x17 = BitVec.ofNat 64 steps) :
    SimRun image s (chainIdealC w0Base tree sh start node steps) (8 + 29 * steps)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = res.1 ∧
        t.getReg .x11 = res.2.1.zeroExtend 64 ∧
        t.getReg .x12 = quint64 res.2.2 ∧
        RegsPreserved runChainCClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c.steps ≤ 8 + 29 * steps ∧
        c.cycles ≤ 8 + (37 + ORACLE_QUERY_RISCV_CYCLES) * steps ∧
        c.blocks = steps ∧ c.calls = steps) := by
  obtain ⟨w, off, hb, hcode, hdec, hhout, hjt⟩ := hat
  have hsub0 : CodeAt image base rcBlk0 := by
    simpa using rc_sub hcode 0 1 rcBlk0 (by decide) (by simp [rcBlk0, RC_HEAD, RC_TAIL])
  have hobl0 : rcSym0.res.obligs s := by simp [Result.obligs, rcSym0.res, Oblig.all]
  have hst0 := symRun_reloc rcSym0 rcIndep0 hsub0 s hpc hobl0
  set s0 := rcSym0.res.st.toState s (rcSym0.res.pc.eval s + (base - 0x1000#64)) with hs0
  have hreg0 : RegsPreserved runChainCClob s s0 := SymState.regsPreserved rcPres0 s _
  have hmem0 : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil rcMemNil0 s _
  have hs0_get : ∀ r : Reg, s0.getReg r = s.getReg r := fun r => by
    simp only [hs0, SymState.toState_getReg, rcSym0.res]; cases r <;> rfl
  cases steps with
  | zero =>
    have hpc0 : s0.pc = base + BitVec.ofNat 64 (4 * 23) := by
      simp only [hs0, SymState.toState_pc, rcSym0.res, E.eval, CmpOp.eval, ha7]
      exact bv_reloc_eq base _ _ rfl
    have hret := Steps.of_ret hcode 23 (by simp [RC_HEAD, RC_TAIL]) s0 hpc0
    refine (SimRun.of_steps_val node (hst0.trans hret)).conseq (by decide) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, rfl, rfl⟩
    · change s0.getReg .x1 &&& ~~~1#64 = _; rw [hs0_get .x1]
    · rw [MachineState.getReg_setPC, hs0_get, ha0]
    · rw [MachineState.getReg_setPC, hs0_get, ha1]
    · rw [MachineState.getReg_setPC, hs0_get, ha2]
    · intro r hr; rw [MachineState.getReg_setPC]; exact hreg0 r hr
    · intro a _; rw [MachineState.getMem_setPC]; exact hmem0 a
  | succ k =>
    have hne0 : (BitVec.ofNat 64 (k + 1) == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    have hpc0 : s0.pc = base + BitVec.ofNat 64 (4 * 1) := by
      simp only [hs0, SymState.toState_pc, rcSym0.res, E.eval, CmpOp.eval, ha7, hne0, Bool.false_eq_true,
        ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hsubS : CodeAt image (base + BitVec.ofNat 64 (4 * 1)) rcBlkSetup :=
      rc_sub hcode 1 6 rcBlkSetup (by decide) (by simp [rcBlkSetup, RC_HEAD, RC_TAIL])
    have hoblS : rcSymSetup.res.obligs s0 := by
      simp [Result.obligs, rcSymSetup.res, Oblig.all]
    have hstS := symRun_reloc rcSymSetup rcIndepSetup hsubS s0 hpc0 hoblS
    set s1 := rcSymSetup.res.st.toState s0
      (rcSymSetup.res.pc.eval s0 + ((base + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hs1
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 7) := by
      simp only [hs1, SymState.toState_pc, rcSymSetup.res, E.eval]
      exact bv_reloc_off base _ _ _ rfl
    have hregS : RegsPreserved runChainCClob s0 s1 := SymState.regsPreserved rcPresSetup s0 _
    have hmemS : MemEqOutside hashBufRange s0 s1 := by
      apply SymState.memEqOutside s0 _
      intro kv hkv a ha
      have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
      simp only [rcSymSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
    have hs1_30 : s1.getReg .x30 = s.getReg .x1 := by
      simp [hs1, rcSymSetup.res, RegFile.get, E.eval, BinOp.eval, hs0_get]
    have hloop := runChainC_loop hcode hdec hhout hjt w0Base tree sh hsh k start hbound node s1 hpc1
      (fun hg => by rw [hregS .x3 (by decide), hreg0 .x3 (by decide)]; exact h3 hg)
      (by simp [hs1, rcSymSetup.res, RegFile.get, E.eval, hs0_get, ha0])
      (by simp [hs1, rcSymSetup.res, RegFile.get, E.eval, hs0_get, ha1])
      (by simp [hs1, rcSymSetup.res, RegFile.get, E.eval, hs0_get, ha2])
      (by simp [hs1, rcSymSetup.res, RegFile.get, E.eval, ADDR_HBUF])
      (by simp [hs1, rcSymSetup.res, RegFile.get, E.eval, hs0_get, ha3])
      (by simp [hs1, rcSymSetup.res, RegFile.get, E.eval, hs0_get, ha5])
      (by simp [hs1, rcSymSetup.res, RegFile.get, E.eval, hs0_get, ha6])
      (by simp [hs1, rcSymSetup.res, RegFile.get, E.eval, hs0_get, ha7])
      (by simp [hs1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, hs0_get, ha4, ADDR_HBUF])
      (by simp [hs1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
      (by simp [hs1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
      (by simp [hs1, SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF])
    have hrun := (SimRun.steps_then (hst0.trans hstS) hloop).then_steps_var (M := 1)
      (Q := fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = res.1 ∧
        t.getReg .x11 = res.2.1.zeroExtend 64 ∧
        t.getReg .x12 = quint64 res.2.2 ∧
        RegsPreserved runChainCClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c.steps ≤ 8 + 29 * (k + 1) ∧
        c.cycles ≤ 8 + (37 + ORACLE_QUERY_RISCV_CYCLES) * (k + 1) ∧
        c.blocks = k + 1 ∧ c.calls = k + 1) (fun t res c hP _ => by
      obtain ⟨c', ⟨hpc', h10', h11', h12', h30', hregL, hmemL, rfl⟩, _, rfl⟩ := hP
      have hjr := Steps.of_jr_t5 hcode 22 (by simp [RC_HEAD, RC_TAIL]) t hpc'
      refine ⟨1, 1, _, le_rfl, hjr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change t.getReg .x30 &&& ~~~1#64 = _
        rw [h30', hs1_30]
      · rw [MachineState.getReg_setPC, h10']
      · rw [MachineState.getReg_setPC, h11']
      · rw [MachineState.getReg_setPC, h12']
      · intro r hr
        rw [MachineState.getReg_setPC, hregL r hr, hregS r hr, hreg0 r hr]
      · intro a ha
        rw [MachineState.getMem_setPC, hmemL a ha, hmemS a ha, hmem0 a]
      · simp only [ExecCost.add, rcSym0.res, rcSymSetup.res]; omega
      · simp only [ExecCost.add, rcSym0.res, rcSymSetup.res]; omega
      · simp [ExecCost.add]
      · simp [ExecCost.add])
    exact hrun.conseq (by simp only [rcSym0.res, rcSymSetup.res]; omega) (fun _ _ _ h _ => h)

/-! ### 5.5b `copy_hout` (9 insns: 4 × `ld t2, 0x1040+8k-GP(gp)`, `sd t2, 0x1080+8k-GP(gp)`; `ret`)
Copies the 32-byte digest at `ADDR_HOUT` to `ADDR_CLAIM` (needs `gp = GP`); clobbers at most `t0`, `t2`. -/

private def cphBlk : List (BitVec 32) := CODE_copy_hout.take 8
shrincs_block cphSym := symRunGp {} cphBlk 0x1000#64 12
private theorem cphIndep : allPcIndep cphBlk = true := rfl
def copyHoutClob : List Reg := [.x5, .x7]
private theorem cphPres : regFilePreserved copyHoutClob cphSym.res.st.regs = true := rfl

theorem copyHout_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_copy_hout) (s : MachineState) (hpc : s.pc = base)
    (h3 : s.getReg .x3 = GP) :
    ∃ t : MachineState,
      Steps image s 9 9 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getMem ADDR_CLAIM = s.getMem ADDR_HOUT ∧
      t.getMem (ADDR_CLAIM + 8#64) = s.getMem (ADDR_HOUT + 8#64) ∧
      t.getMem (ADDR_CLAIM + 16#64) = s.getMem (ADDR_HOUT + 16#64) ∧
      t.getMem (ADDR_CLAIM + 24#64) = s.getMem (ADDR_HOUT + 24#64) ∧
      RegsPreserved copyHoutClob s t ∧
      MemEqOutside [(ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32)] s t := by
  have hsub : CodeAt image base cphBlk := by
    simpa [cphBlk] using CodeAt.sub hcode 0 8 (by decide)
  have hobl : cphSym.res.obligs s := by
    simp [Result.obligs, cphSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hst := symRunGp_reloc cphSym cphIndep hsub s hpc hobl h3
  set u := cphSym.res.st.toState s (cphSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 8) := by
    simp only [hu, SymState.toState_pc, cphSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hret := Steps.of_ret hcode 8 rfl u hupc
  have hregs : RegsPreserved copyHoutClob s u := SymState.regsPreserved cphPres s _
  have hmem : MemEqOutside [(ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32)] s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32) (by simp)
    simp only [cphSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, ADDR_CLAIM] at this h0; omega)
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · rw [MachineState.getMem_setPC, hu, SymState.toState_getMem]
    simp [cphSym.res, memEval, Addr.eval, E.eval, ADDR_CLAIM, ADDR_HOUT]
  · rw [MachineState.getMem_setPC, hu, SymState.toState_getMem]
    simp [cphSym.res, memEval, Addr.eval, E.eval, ADDR_CLAIM, ADDR_HOUT]
  · rw [MachineState.getMem_setPC, hu, SymState.toState_getMem]
    simp [cphSym.res, memEval, Addr.eval, E.eval, ADDR_CLAIM, ADDR_HOUT]
  · rw [MachineState.getMem_setPC, hu, SymState.toState_getMem]
    simp [cphSym.res, memEval, Addr.eval, E.eval, ADDR_CLAIM, ADDR_HOUT]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a ha; rw [MachineState.getMem_setPC]; exact hmem a ha

/-- A call `jal ra, copy_hout` at `s` (10 steps, `gp = GP`): back at `s.pc + 4` with `ADDR_CLAIM[0..32)`
holding `ADDR_HOUT[0..32)`, only `ra`, `t0`, `t2` and the claim slot written. -/
theorem copyHout_call {image : Image} {cb : Word} (hcode : CodeAt image cb CODE_copy_hout)
    (s : MachineState) {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x1 off))) (htgt : s.pc + signExtend21 off = cb)
    (h3 : s.getReg .x3 = GP) :
    ∃ t : MachineState,
      Steps image s 10 10 t ∧
      t.pc = (s.pc + 4#64) &&& ~~~1#64 ∧
      t.getMem ADDR_CLAIM = s.getMem ADDR_HOUT ∧
      t.getMem (ADDR_CLAIM + 8#64) = s.getMem (ADDR_HOUT + 8#64) ∧
      t.getMem (ADDR_CLAIM + 16#64) = s.getMem (ADDR_HOUT + 16#64) ∧
      t.getMem (ADDR_CLAIM + 24#64) = s.getMem (ADDR_HOUT + 24#64) ∧
      RegsPreserved [.x1, .x5, .x7] s t ∧
      MemEqOutside [(ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32)] s t := by
  have hj := Steps.of_jal_ra hf
  set u := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) with hu
  have hum : ∀ a, u.getMem a = s.getMem a := fun a => by
    rw [hu, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hu3 : u.getReg .x3 = GP := by
    rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 .x3 _ (by decide)]; exact h3
  obtain ⟨t, hst, hpc, h0, h8, h16, h24, hreg, hmem⟩ := copyHout_spec hcode u htgt hu3
  refine ⟨t, Steps.of_eq (hj.trans hst) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc, hu, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  · rw [h0, hum]
  · rw [h8, hum]
  · rw [h16, hum]
  · rw [h24, hum]
  · intro r hr
    have h1 : r ≠ .x1 := fun h => hr (by simp [h])
    rw [hreg r (fun hm => hr (by simp [copyHoutClob] at hm; rcases hm with rfl | rfl <;> simp)), hu,
      MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 r _ (Ne.symm h1)]
  · intro a ha; rw [hmem a ha, hum]

/-! ### 5.6 Per-image placement facts for the shared helpers -/

/-- `CodeAt` of a slice, with the slice's PC and words given up to evaluation. -/
theorem CodeAt.sub' {image : Image} {base : Word} {code : List (BitVec 32)}
    (h : CodeAt image base code) (idx len : Nat) {pc : Word} {sub : List (BitVec 32)}
    (hlen : idx + len ≤ code.length) (hpc : base + BitVec.ofNat 64 (4 * idx) = pc)
    (hsub : (code.drop idx).take len = sub) : CodeAt image pc sub := by
  subst hpc; subst hsub; exact CodeAt.sub h idx len hlen

theorem houtMAt_KG : HoutMAt keygenImage KG_PC_hout_nodem :=
  ⟨KG_PC_hout_nodec, codeAt_KG_hout_nodem, codeAt_KG_hout_nodec, by decide⟩
theorem houtMAt_SG : HoutGMAt signImage SG_PC_hout_nodem :=
  ⟨SG_PC_hout_nodec, codeAt_SG_hout_nodem, codeAt_SG_hout_nodec, by decide⟩
theorem houtMAt_VF : HoutGMAt verifyImage VF_PC_hout_nodem :=
  ⟨VF_PC_hout_nodec, codeAt_VF_hout_nodem, codeAt_VF_hout_nodec, by decide⟩

theorem hmmAt_SG : HmmAt signImage SG_PC_hash_merge_m := by
  refine ⟨SG_PC_hash_merge_c, ?_, codeAt_SG_hash_merge_c, by decide⟩
  rw [show HMM_PREFIX = SG_CODE_hash_merge_m by decide]; exact codeAt_SG_hash_merge_m
theorem hmmAt_VF : HmmAt verifyImage VF_PC_hash_merge_m := by
  refine ⟨VF_PC_hash_merge_c, ?_, codeAt_VF_hash_merge_c, by decide⟩
  rw [show HMM_PREFIX = VF_CODE_hash_merge_m by decide]; exact codeAt_VF_hash_merge_m

theorem rcAt_KG : RcAt keygenImage KG_PC_run_chain_c false := by
  refine ⟨KG_CODE_run_chain_c[18]!, _, KG_PC_hout_nodec, ?_, rfl, houtCOk_of_code codeAt_KG_hout_nodec false, by decide⟩
  rw [show RC_HEAD ++ KG_CODE_run_chain_c[18]! :: RC_TAIL = KG_CODE_run_chain_c by decide]
  exact codeAt_KG_run_chain_c
theorem rcAt_SG : RcAt signImage SG_PC_run_chain_c true := by
  refine ⟨SG_CODE_run_chain_c[18]!, _, SG_PC_hout_nodec, ?_, rfl, houtCOk_of_gcode codeAt_SG_hout_nodec, by decide⟩
  rw [show RC_HEAD ++ SG_CODE_run_chain_c[18]! :: RC_TAIL = SG_CODE_run_chain_c by decide]
  exact codeAt_SG_run_chain_c
theorem rcAt_VF : RcAt verifyImage VF_PC_run_chain_c true := by
  refine ⟨VF_CODE_run_chain_c[18]!, _, VF_PC_hout_nodec, ?_, rfl, houtCOk_of_gcode codeAt_VF_hout_nodec, by decide⟩
  rw [show RC_HEAD ++ VF_CODE_run_chain_c[18]! :: RC_TAIL = VF_CODE_run_chain_c by decide]
  exact codeAt_VF_run_chain_c

/-! ============================================================================
    SECTION 6: `evalWithAnswerFn` Bridges, `chainIdealC` Specializations,
    `RodataAt` Table Getters, and `ADDR_NARR` Node Array Predicates
    ============================================================================ -/

@[simp] theorem evalWithAnswerFn_qQuery (h : Hash) (q : Query) :
    evalWithAnswerFn h (qQuery q) = h q := by
  simp [qQuery, evalWithAnswerFn]

theorem evalWithAnswerFn_chainIdealC_wots (h : Hash) (layer : Fin 4) (lf ch : Nat)
    (ta : Word) (start steps : Nat) (hst : start + steps ≤ 256) (node : NodeC) :
    evalWithAnswerFn h (chainIdealC (w0WotsStep layer.val lf ch 0) ta 32 start node steps) =
      wotsChainF h layer lf ch ta start node steps := by
  induction steps generalizing start node with
  | zero => simp [chainIdealC, wotsChainF]
  | succ k ih =>
    simp only [chainIdealC, wotsChainF, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
    have hw0 : w0WotsStep layer.val lf ch 0 ||| (BitVec.ofNat 64 start <<< 32) =
        w0WotsStep layer.val lf ch start := by
      unfold w0WotsStep
      have h1 : 24 + 2 ^ 8 * (layer.val % 16) + 2 ^ 12 * (lf % 4096) + 2 ^ 24 * (ch % 256) +
          2 ^ 32 * (0 % 256) < 2 ^ 32 := by omega
      rw [bv_or_shift_eq_add h1 (by decide) (by omega)]
      congr 1; rw [Nat.mod_eq_of_lt (by omega : start < 256)]; ring
    rw [hw0]
    exact ih (start + 1) (by omega) _

theorem evalWithAnswerFn_chainIdealC_bgsGuard (h : Hash) (ri ow lf : Nat)
    (tIdx : Word) (start steps : Nat) (hst : start + steps ≤ 32) (node : NodeC) :
    evalWithAnswerFn h (chainIdealC (w0BgsGuard ri ow lf 0) tIdx 24 start node steps) =
      bgsGuardChainF h ri ow lf tIdx start node steps := by
  induction steps generalizing start node with
  | zero => simp [chainIdealC, bgsGuardChainF]
  | succ k ih =>
    simp only [chainIdealC, bgsGuardChainF, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
    have hw0 : w0BgsGuard ri ow lf 0 ||| (BitVec.ofNat 64 start <<< 24) =
        w0BgsGuard ri ow lf start := by
      unfold w0BgsGuard
      have h1 : 4 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (lf % 16) +
          2 ^ 24 * (0 % 32) < 2 ^ 24 := by omega
      rw [bv_or_shift_eq_add h1 (by decide) (by omega)]
      congr 1; rw [Nat.mod_eq_of_lt (by omega : start < 32)]; ring
    rw [hw0]
    exact ih (start + 1) (by omega) _

theorem evalWithAnswerFn_chainIdealC_bgsEdge (h : Hash) (ri ow d idx : Nat)
    (tIdx : Word) (start steps : Nat) (hst : start + steps ≤ 32) (node : NodeC) :
    evalWithAnswerFn h (chainIdealC (w0BgsEdge ri ow d idx 0) tIdx 28 start node steps) =
      bgsEdgeChainF h ri ow d idx tIdx start node steps := by
  induction steps generalizing start node with
  | zero => simp [chainIdealC, bgsEdgeChainF]
  | succ k ih =>
    simp only [chainIdealC, bgsEdgeChainF, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
    have hw0 : w0BgsEdge ri ow d idx 0 ||| (BitVec.ofNat 64 start <<< 28) =
        w0BgsEdge ri ow d idx start := by
      unfold w0BgsEdge
      have h1 : 12 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 256) + 2 ^ 20 * (d % 8) +
          2 ^ 23 * (idx % 32) + 2 ^ 28 * (0 % 32) < 2 ^ 28 := by omega
      rw [bv_or_shift_eq_add h1 (by decide) (by omega)]
      congr 1; rw [Nat.mod_eq_of_lt (by omega : start < 32)]; ring
    rw [hw0]
    exact ih (start + 1) (by omega) _

/-- `HT_WOTS_BASE[l]`: starting chain-node index in `ADDR_NARR` for layer `l`'s WOTS chains. -/
def htWotsBase : Fin 4 → Nat
  | ⟨0, _⟩ => 49
  | ⟨1, _⟩ => 71
  | ⟨2, _⟩ => 93
  | ⟨3, _⟩ => 114

/-- `HT_AUTH_BASE[l]`: starting node index in `ADDR_NARR` (`135 + merkleIdx`) for layer `l`'s auth path. -/
def htAuthBase : Fin 4 → Nat
  | ⟨0, _⟩ => 140
  | ⟨1, _⟩ => 150
  | ⟨2, _⟩ => 160
  | ⟨3, _⟩ => 169

/-- All 16 u64 fields of `HT_PARAMS[l]` stored at `DATA_BASE + 128 * l`. -/
def htParamField (l : Fin 4) (f : Fin 16) : Nat :=
  match f.val with
  | 0 => htH l
  | 1 => htN l
  | 2 => htL l
  | 3 => htW l
  | 4 => htLLo l
  | 5 => htLHiC l
  | 6 => htLimLo l
  | 7 => htLimHiC l
  | 8 => htR l
  | 9 => htQ1 l
  | 10 => htTargetSum l
  | 11 => htP l
  | 12 => htShift l
  | 13 => htCtrCap l
  | 14 => htWotsBase l
  | _ => htAuthBase l

private theorem checkHtParams :
    (List.finRange 4).all (fun l =>
      (List.finRange 16).all (fun f =>
        rodataWord (16 * l.val + f.val) == BitVec.ofNat 64 (htParamField l f))) = true := by
  decide +kernel

theorem rodataWord_htParam (l : Fin 4) (f : Fin 16) :
    rodataWord (16 * l.val + f.val) = BitVec.ofNat 64 (htParamField l f) := by
  have h1 := List.all_eq_true.mp checkHtParams l (List.mem_finRange l)
  have h2 := List.all_eq_true.mp h1 f (List.mem_finRange f)
  exact eq_of_beq h2

theorem RodataAtS.htParam {s : MachineState} (h : RodataAtS s) (l : Fin 4) (f : Fin 16) :
    s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * f.val)) =
      BitVec.ofNat 64 (htParamField l f) := by
  have hk : 8 * (16 * l.val + f.val) + 8 ≤ 848 := by have := l.isLt; have := f.isLt; omega
  have h1 := h.getMem_word (16 * l.val + f.val) hk
  rw [rodataWord_htParam l f] at h1
  simpa only [show 8 * (16 * l.val + f.val) = 128 * l.val + 8 * f.val by omega] using h1

/-- Fields outside `roSignOnlyField` from the verify-visible table. -/
theorem RodataAt.htParam {s : MachineState} (h : RodataAt s) (l : Fin 4) (f : Fin 16)
    (hf : roSignOnlyField f.val = false := by decide) :
    s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * f.val)) =
      BitVec.ofNat 64 (htParamField l f) := by
  have hk : 8 * (16 * l.val + f.val) + 8 ≤ 848 := by have := l.isLt; have := f.isLt; omega
  have hs : roSignOnly (16 * l.val + f.val) = false := by
    have := l.isLt; have := f.isLt
    simp only [roSignOnly, show (16 * l.val + f.val) % 16 = f.val by omega, hf, Bool.and_false]
  have h1 := h.getMem_word (16 * l.val + f.val) hk hs
  rw [rodataWord_htParam l f] at h1
  simpa only [show 8 * (16 * l.val + f.val) = 128 * l.val + 8 * f.val by omega] using h1

/-- Expected bytes of `SHAPE_META[sh]` (`sh ∈ Fin 4`, 8 bytes each at `DATA_BASE + 544 + 8 * sh`). -/
def shapeCapByte (sh : Fin 4) (j : Fin 5) : Nat :=
  match sh.val with
  | 0 => if h : j.val < 4 then r0Caps ⟨j.val, h⟩ else 0
  | 1 => if h : j.val < 4 then rglCaps ⟨j.val, h⟩ else 0
  | 2 => rgCaps j
  | _ => if h : j.val < 4 then rlCaps ⟨j.val, h⟩ else 0

def shapeLen : Fin 4 → Nat
  | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 4

def shapeSum : Fin 4 → Nat
  | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 9 | ⟨2, _⟩ => 11 | ⟨3, _⟩ => 14

def shapeSwRow : Fin 4 → Nat
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 8 | ⟨3, _⟩ => 13

def shapeSwFn (sh : Fin 4) : Nat → Nat → Nat :=
  match sh.val with
  | 0 => suffixWays0
  | 1 => suffixWaysGL
  | 2 => suffixWaysG
  | _ => suffixWaysL

private theorem checkShapeCaps :
    (List.finRange 4).all (fun sh =>
      (List.finRange 5).all (fun j =>
        rodataBytes.getD (544 + 8 * sh.val + j.val) 0#8 ==
          BitVec.ofNat 8 (shapeCapByte sh j))) = true := by
  decide +kernel

theorem RodataAt.shapeCap {s : MachineState} (h : RodataAt s) (sh : Fin 4) (j : Fin 5) :
    s.getByte (DATA_BASE + BitVec.ofNat 64 (544 + 8 * sh.val + j.val)) =
      BitVec.ofNat 8 (shapeCapByte sh j) := by
  rw [h (544 + 8 * sh.val + j.val) (by have := sh.isLt; have := j.isLt; omega)
    (roSignOnly_of_ge (by have := sh.isLt; have := j.isLt; omega))]
  have h1 := List.all_eq_true.mp checkShapeCaps sh (List.mem_finRange sh)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  exact eq_of_beq h2

private theorem checkShapeMeta :
    (List.finRange 4).all (fun sh =>
      (rodataBytes.getD (544 + 8 * sh.val + 5) 0#8 == BitVec.ofNat 8 (shapeLen sh)) &&
      (rodataBytes.getD (544 + 8 * sh.val + 6) 0#8 == BitVec.ofNat 8 (shapeSum sh)) &&
      (rodataBytes.getD (544 + 8 * sh.val + 7) 0#8 == BitVec.ofNat 8 (shapeSwRow sh))) = true := by
  decide +kernel

theorem RodataAt.shapeMeta {s : MachineState} (h : RodataAt s) (sh : Fin 4) :
    s.getByte (DATA_BASE + BitVec.ofNat 64 (544 + 8 * sh.val + 5)) = BitVec.ofNat 8 (shapeLen sh) ∧
    s.getByte (DATA_BASE + BitVec.ofNat 64 (544 + 8 * sh.val + 6)) = BitVec.ofNat 8 (shapeSum sh) ∧
    s.getByte (DATA_BASE + BitVec.ofNat 64 (544 + 8 * sh.val + 7)) = BitVec.ofNat 8 (shapeSwRow sh) := by
  have hm := List.all_eq_true.mp checkShapeMeta sh (List.mem_finRange sh)
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  refine ⟨?_, ?_, ?_⟩
  · rw [h _ (by have := sh.isLt; omega) (roSignOnly_of_ge (by have := sh.isLt; omega))]; exact hm.1.1
  · rw [h _ (by have := sh.isLt; omega) (roSignOnly_of_ge (by have := sh.isLt; omega))]; exact hm.1.2
  · rw [h _ (by have := sh.isLt; omega) (roSignOnly_of_ge (by have := sh.isLt; omega))]; exact hm.2

private theorem checkSwBytes :
    (List.finRange 4).all (fun sh =>
      (List.range (shapeLen sh)).all (fun k =>
        (List.range (shapeSum sh + 1)).all (fun rem =>
          rodataBytes.getD (576 + 16 * (shapeSwRow sh + k) + rem) 0#8 ==
            BitVec.ofNat 8 (shapeSwFn sh (k + 1) rem)))) = true := by
  decide +kernel

theorem RodataAt.swByte {s : MachineState} (h : RodataAt s) (sh : Fin 4)
    (k : Nat) (hk : k < shapeLen sh) (rem : Nat) (hrem : rem ≤ shapeSum sh) :
    s.getByte (DATA_BASE + BitVec.ofNat 64 (576 + 16 * (shapeSwRow sh + k) + rem)) =
      BitVec.ofNat 8 (shapeSwFn sh (k + 1) rem) := by
  have hlt : 576 + 16 * (shapeSwRow sh + k) + rem < 848 := by
    fin_cases sh <;> simp [shapeLen, shapeSum, shapeSwRow] at hk hrem ⊢ <;> omega
  rw [h _ hlt (roSignOnly_of_ge (by omega))]
  have h1 := List.all_eq_true.mp checkSwBytes sh (List.mem_finRange sh)
  have h2 := List.all_eq_true.mp h1 k (List.mem_range.mpr hk)
  have h3 := List.all_eq_true.mp h2 rem (List.mem_range.mpr (by omega))
  exact eq_of_beq h3

/-- Node entry predicates in `ADDR_NARR` (stride 32 bytes: `+0 = lo`, `+8 = hi`, `+16 = q`). -/
def NarrNodeC (s : MachineState) (idx : Nat) (n : NodeC) : Prop :=
  s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx)) = n.1 ∧
  s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + 8)) = n.2.1.zeroExtend 64 ∧
  s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + 16)) = quint64 n.2.2

def NarrNodeM (s : MachineState) (idx : Nat) (n : NodeM) : Prop :=
  s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx)) = n.1 ∧
  s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + 8)) = n.2.1.zeroExtend 64 ∧
  s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + 16)) = quint64 n.2.2

/-- Full unpacked signature state in `ADDR_NARR`, `ADDR_SALT`, `ADDR_CTRS`. -/
def SigInMem (s : MachineState) (sig : Sig) : Prop :=
  (∀ i : Fin N_CHAIN, NarrNodeC s i.val (sigChainNode sig i)) ∧
  (∀ j : Fin N_MERKLE, NarrNodeM s (N_CHAIN + j.val) (sigMerkleNode sig j)) ∧
  s.getMem ADDR_SALT = saltLo sig.salt ∧
  s.getMem (ADDR_SALT + 8#64) = saltHi sig.salt ∧
  s.getMem (ADDR_SALT + 16#64) = BitVec.ofNat 64 (saltTop1 sig.salt) ∧
  (∀ l : Fin 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = (sig.ht l).ctr.zeroExtend 64)

end ShrincsGolfCandidate.F5_2871.Machine.Base
