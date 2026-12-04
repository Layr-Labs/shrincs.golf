import ShrincsGolfCandidate.Bgs4.Machine.RvTactic
import ShrincsGolfCandidate.Bgs4.Machine.Images
import ShrincsGolfCandidate.Bgs4.Wire

/-!
# Bgs4-S1 RV64IM Verification Framework and Core Subroutine Library (`Base.lean`)

Zero dependency on `Codebook` or `Scheme` — compiles immediately on top of `Params`/`Wire`/`Images`:
1. `hashCalls`, `ExecCost`, `ExecSim`, `SimRun`: exact query-lockstep simulation.
2. PC-independent relocation (`Steps.relocate`, `symRun_reloc`, `pathRun_reloc`, `Steps.of_ret`, `Steps.of_jal_ra`).
3. Code slices & `CodeAt` witnesses for ALL shared subroutines (`init_tables`, `bgs_build_dp`,
   `bgs_unrank`, `bgs_check_hmsg`, `bgs_extract_ranks`, `decode_wots`, `run_chain`,
   `write_sig_node`, `read_sig_node`, `bgs_edge_guard`, `pack_ctrs`, `unpack_ctrs`).
4. Memory-frame, sub-word, `writeHash`, `readBuffer` ↔ `Wire.packWords`/`Wire.mkQuery`,
   `writeBytesAsWords`, `SigNodeAt`, and direct sub-word steppers.
5. Verified specs for `run_chain` (unified for BOTH HT chains and BGS guard chains),
   `write_sig_node` (`16` insns, `OFF_HI = 2960`), and `read_sig_node` (`13` insns, `OFF_HI = 2960`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images

/-! ============================================================================
    SECTION 1: Hash Call Counting, Exact Lockstep Simulation, and `SimRun`
    ============================================================================ -/

/-- Direct alias for `HashSpec.query q` (definitionally equal to `Scheme.qQuery q`). -/
abbrev qQuery (q : Query) : OracleComp HashSpec (BitVec 256) := HashSpec.query q

/-- Exact total 64-byte compressions (blocks) spent along a fixed-hash execution
    (definitionally equal to `Scheme.qBlocks`). -/
def qBlocks {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => q.blocks + next (h q)) p

@[simp] theorem qBlocks_pure {α : Type} (h : Hash) (a : α) :
    qBlocks h (pure a) = 0 := rfl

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

/-- Exact number of oracle queries made along a fixed-hash execution. -/
def hashCalls {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => 1 + next (h q)) p

@[simp] theorem hashCalls_pure {α : Type} (h : Hash) (a : α) :
    hashCalls h (pure a) = 0 := rfl

theorem hashCalls_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) :
    hashCalls h (p >>= k) = hashCalls h p + hashCalls h (k (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [hashCalls]
  | query_bind q f ih =>
    rw [bind_assoc, evalWithAnswerFn_bind]
    change 1 + hashCalls h (f (h q) >>= k) =
      (1 + hashCalls h (f (h q))) + hashCalls h (k (evalWithAnswerFn h (f (h q))))
    rw [ih, Nat.add_assoc]

@[simp] theorem hashCalls_qQuery (h : Hash) (q : Query) :
    hashCalls h (qQuery q) = 1 := rfl

@[simp] theorem hashCalls_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    hashCalls h (f <$> p) = hashCalls h p := by
  rw [map_eq_bind_pure_comp, hashCalls_bind]
  simp

@[simp] theorem qBlocks_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    qBlocks h (f <$> p) = qBlocks h p := by
  rw [map_eq_bind_pure_comp, qBlocks_bind]
  simp

/-- Accumulated execution costs for a simulated RV64IM fragment. -/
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

/-- Exact query-for-query lockstep bisimulation between `exec : OracleComp HashSpec Execution`
    and an ideal `OracleComp HashSpec β`, tracking total compression blocks and hash calls
    along every oracle-answer branch. -/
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
      (qBlocks h ideal) (hashCalls h ideal) := by
  induction hsim with
  | pure hab => simpa [qBlocks, hashCalls] using hab
  | @query_bind R' q f g _ ih =>
    have hq := ih (h q)
    simp only [evalWithAnswerFn_bind]
    have hb : qBlocks h (HashSpec.query q >>= g) = q.blocks + qBlocks h (g (h q)) := rfl
    have hc : hashCalls h (HashSpec.query q >>= g) = 1 + hashCalls h (g (h q)) := rfl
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
    hashCalls h exec = hashCalls h ideal := by
  induction hsim with
  | pure _ => rfl
  | @query_bind R' q f g _ ih =>
    change 1 + hashCalls h (f (h q)) = 1 + hashCalls h (g (h q))
    rw [ih (h q)]

theorem ExecSim.simulateQ_map {β γ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (hsim : ExecSim R exec ideal) (impl : QueryImpl HashSpec m)
    (f : Execution → γ) (g : β → γ)
    (hfg : ∀ e b blks calls, R e b blks calls → f e = g b) :
    f <$> simulateQ impl exec = g <$> simulateQ impl ideal := by
  induction hsim with
  | pure hab =>
    simp [hfg _ _ _ _ hab]
  | @query_bind R' q k₁ k₂ _ ih =>
    simp only [simulateQ_bind, simulateQ_query, map_bind]
    congr 1
    funext a
    exact ih a (fun e b blks calls hr => hfg e b _ _ hr)

theorem ExecSim.withRandomOracle_map {β γ : Type}
    {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (hsim : ExecSim R exec ideal) (f : Execution → γ) (g : β → γ)
    (hfg : ∀ e b blks calls, R e b blks calls → f e = g b) :
    f <$> withRandomOracle exec = g <$> withRandomOracle ideal := by
  unfold withRandomOracle
  have hsim' := hsim.simulateQ_map HashSpec.randomOracle f g hfg
  have hrun := congrArg (fun x => StateT.run' x (∅ : QueryCache HashSpec)) hsim'
  have hrun_map : ∀ {α₁ α₂ : Type} (fn : α₁ → α₂)
      (m : StateT (QueryCache HashSpec) ProbComp α₁) (st : QueryCache HashSpec),
      StateT.run' (fn <$> m) st = fn <$> StateT.run' m st := by
    intro α₁ α₂ fn m st
    change Prod.fst <$> (do let (a, s') ← m st; Pure.pure (fn a, s')) =
           fn <$> (Prod.fst <$> m st)
    simp [map_eq_bind_pure_comp, bind_assoc]
  rwa [hrun_map, hrun_map] at hrun

/-- Execute a HALT `ecall` (`t0 = x5 = 1`). -/
theorem execute_halt {image : Image} {s : MachineState} (fuel : Nat)
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 1#64) :
    Riscv.execute image (fuel + 1) s =
      pure { exit := if s.getReg .x10 = 0 then .success else .failure,
             state := s, cycles := 1, compressions := 0 } := by
  simp [Riscv.execute, hf, ht0]

/-- Continuation-passing lockstep simulation of an RV64IM fragment `s` against `ideal`. -/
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

/-- Complete a `SimRun` at a HALT `ecall` (`x5 = 1`) into a full `ExecSim` theorem! -/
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
    SECTION 2: PC-Independent Relocation and Code Slicing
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

/-- Instructions whose behavior commutes with shifting `pc` by a constant offset `δ`. -/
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
    (s.setPC pc).setReg r v = (s.setReg r v).setPC pc := by
  cases r <;> rfl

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
    memoryArgumentsValid (s.setPC pc) i = memoryArgumentsValid s i := by
  cases i <;> rfl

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
      rw [hget] at hf
      dsimp only at hf
      have hmem : word ∈ code := List.mem_of_getElem? hget
      have hind : pcIndep i = true := by
        have hall := List.all_eq_true.mp hindep word hmem
        simpa [hf] using hall
      set idx := (u.pc.toNat - 0x1000) / 4
      have hupc : u.pc.toNat = 0x1000 + 4 * idx := by omega
      have hidx_lt : idx < code.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hget
        cases hget
      have hpc_eq : u.pc + (base - 0x1000#64) = base + BitVec.ofNat 64 (4 * idx) := by
        have hb1 := hcode.1
        have hb3 := hcode.2.2.1
        have hsub_toNat : (base - 0x1000#64).toNat = base.toNat - 0x1000 := by
          rw [BitVec.toNat_sub]
          have h1000 : (0x1000#64).toNat = 0x1000 := rfl
          have hblt := base.isLt
          rw [h1000]; omega
        have h4i : 4 * idx < 2 ^ 64 := by omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hsub_toNat, hupc, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt h4i]
        have heq : 0x1000 + 4 * idx + (base.toNat - 0x1000) = base.toNat + 4 * idx := by omega
        rw [heq]
      have hf' : fetch image (u.setPC (u.pc + (base - 0x1000#64))) = some i := by
        rw [CodeAt.fetch_at hcode idx word hget _ hpc_eq, hf]
      have hs' := ordinaryStep_reloc (base - 0x1000#64) hind hs
      exact Steps.step hf' hs' ih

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
  | cons p ws ih =>
    rcases p with ⟨k, v⟩
    simp [memEval, Addr.eval_setPC, E.eval_setPC, ih]

theorem Oblig.holds_setPC (s : MachineState) (pc : Word) (o : Oblig) :
    o.holds (s.setPC pc) ↔ o.holds s := by
  cases o <;> simp [Oblig.holds, Addr.eval_setPC, E.eval_setPC]

theorem Oblig.all_setPC (s : MachineState) (pc : Word) (os : List Oblig) :
    Oblig.all (s.setPC pc) os ↔ Oblig.all s os := by
  simp [Oblig.all_iff, Oblig.holds_setPC]

theorem SymState.toState_setPC_base (σ : SymState) (s : MachineState) (pc₀ pc₁ : Word) :
    σ.toState (s.setPC pc₀) pc₁ = σ.toState s pc₁ := by
  apply MachineState.ext' <;> try rfl
  · funext r
    simp only [SymState.toState, E.eval_setPC]
    split_ifs <;> rfl
  · funext a
    exact memEval_setPC s pc₀ σ.mem a

/-- One-line relocated symbolic basic-block execution: run `symRun` once at `0x1000#64`
    and apply it at ANY base address `pc` in ANY `image` with `CodeAt image pc sub`! -/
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
    rw [show (0x1000#64 + (pc - 0x1000#64)) = pc by
      rw [BitVec.add_comm, BitVec.sub_add_cancel], ← hpc]
    cases s; rfl
  have hend : (r.toState (s.setPC 0x1000#64)).setPC
      ((r.toState (s.setPC 0x1000#64)).pc + (pc - 0x1000#64)) =
      r.st.toState s (r.pc.eval s + (pc - 0x1000#64)) := by
    simp only [Result.toState, SymState.toState_setPC, SymState.toState_pc, E.eval_setPC,
      SymState.toState_setPC_base]
  rw [hstart, hend] at hrel
  exact hrel

/-- One-line relocated `pathRun` execution. -/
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
    rw [show (0x1000#64 + (pc - 0x1000#64)) = pc by
      rw [BitVec.add_comm, BitVec.sub_add_cancel], ← hpc]
    cases s; rfl
  have hend : (r.toState (s.setPC 0x1000#64)).setPC
      ((r.toState (s.setPC 0x1000#64)).pc + (pc - 0x1000#64)) =
      r.st.toState s (r.pc.eval s + (pc - 0x1000#64)) := by
    simp only [Result.toState, SymState.toState_setPC, SymState.toState_pc, E.eval_setPC,
      SymState.toState_setPC_base]
  rw [hstart, hend] at hrel
  exact hrel

theorem decode_ret : decodeInstruction 0x00008067#32 = some (.base (.JALR .x0 .x1 0#12)) := rfl

theorem decode_ecall : decodeInstruction 0x00000073#32 = some (.base .ECALL) := rfl

/-- Single step for `ret` (`jalr x0, ra, 0 = 0x00008067`). -/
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

/-- Single step for `jal ra, off` (`call target`). -/
theorem Steps.of_jal_ra {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x1 off))) :
    Steps image s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x1 off)) =
      some ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)


/-! ### Shared Subroutine Code Slices and `CodeAt` Witnesses -/

def initTablesCode       : List (BitVec 32) := (signCode.drop 245).take 179
def bgsBuildDpCode       : List (BitVec 32) := (signCode.drop 424).take 41
def bgsUnrankCode        : List (BitVec 32) := (signCode.drop 465).take 31
def bgsCheckHMsgCode     : List (BitVec 32) := (signCode.drop 496).take 37
def bgsExtractRanksCode  : List (BitVec 32) := (signCode.drop 533).take 46
def decodeWotsCode       : List (BitVec 32) := (signCode.drop 579).take 41
def runChainCode         : List (BitVec 32) := (keygenCode.drop 13).take 32
def writeSigNodeCode     : List (BitVec 32) := (keygenCode.drop 45).take 16
def bgsEdgeGuardCode     : List (BitVec 32) := (signCode.drop 668).take 28
/-- The original byte-loop `pack_ctrs` (no longer in `signImage`; kept for the generic `packCtrs_spec`). -/
def packCtrsCode         : List (BitVec 32) := [
  0x000012b7#32, 0x35028293#32, 0x00000313#32, 0x00000393#32, 0x0002be03#32, 0x01c36333#32,
  0x0082be03#32, 0x01ae1e93#32, 0x01d36333#32, 0x0102be03#32, 0x031e1e93#32, 0x01d36333#32,
  0x00fe5e93#32, 0x01d3e3b3#32, 0x0182be03#32, 0x008e1e93#32, 0x01d3e3b3#32, 0x0202be03#32,
  0x020e1e93#32, 0x01d3e3b3#32, 0x000012b7#32, 0xbf728293#32, 0x00800e13#32, 0x00628023#32,
  0x00835313#32, 0x00128293#32, 0xfffe0e13#32, 0xfe0e18e3#32, 0x00700e13#32, 0x00728023#32,
  0x0083d393#32, 0x00128293#32, 0xfffe0e13#32, 0xfe0e18e3#32, 0x00008067#32
]
def readSigNodeCode      : List (BitVec 32) := (verifyCode.drop 728).take 13
/-- The original byte-loop `unpack_ctrs` (no longer in `verifyImage`; kept for the generic `unpackCtrs_spec`). -/
def unpackCtrsCode       : List (BitVec 32) := [
  0x000012b7#32, 0xbf728293#32, 0x00000313#32, 0x00000e13#32, 0x04000e93#32, 0x0002cf03#32,
  0x01cf1f33#32, 0x01e36333#32, 0x00128293#32, 0x008e0e13#32, 0xffde46e3#32, 0x00000393#32,
  0x00000e13#32, 0x03800e93#32, 0x0002cf03#32, 0x01cf1f33#32, 0x01e3e3b3#32, 0x00128293#32,
  0x008e0e13#32, 0xffde46e3#32, 0x000012b7#32, 0x35028293#32, 0x02631e13#32, 0x026e5e13#32,
  0x01c2b023#32, 0x00f31e13#32, 0x029e5e13#32, 0x01c2b423#32, 0x03135e13#32, 0x03839e93#32,
  0x038ede93#32, 0x00fe9e93#32, 0x01de6e33#32, 0x01c2b823#32, 0x02039e13#32, 0x028e5e13#32,
  0x01c2bc23#32, 0x00839e13#32, 0x028e5e13#32, 0x03c2b023#32, 0x00008067#32
]

set_option maxRecDepth 8000 in
theorem codeAt_initTables_sign : CodeAt signImage SG_PC_init_tables initTablesCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 8000 in
theorem codeAt_initTables_verify : CodeAt verifyImage VR_PC_init_tables initTablesCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 8000 in
theorem codeAt_bgsBuildDp_sign : CodeAt signImage SG_PC_bgs_build_dp bgsBuildDpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 8000 in
theorem codeAt_bgsBuildDp_verify : CodeAt verifyImage VR_PC_bgs_build_dp bgsBuildDpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 8000 in
theorem codeAt_bgsUnrank_sign : CodeAt signImage SG_PC_bgs_unrank bgsUnrankCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 8000 in
theorem codeAt_bgsUnrank_verify : CodeAt verifyImage VR_PC_bgs_unrank bgsUnrankCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 8000 in
theorem codeAt_bgsCheckHMsg_sign : CodeAt signImage SG_PC_bgs_check_hmsg bgsCheckHMsgCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 8000 in
theorem codeAt_bgsCheckHMsg_verify : CodeAt verifyImage VR_PC_bgs_check_hmsg bgsCheckHMsgCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 8000 in
theorem codeAt_bgsExtractRanks_sign : CodeAt signImage SG_PC_bgs_extract_ranks bgsExtractRanksCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 8000 in
theorem codeAt_bgsExtractRanks_verify : CodeAt verifyImage VR_PC_bgs_extract_ranks bgsExtractRanksCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 8000 in
theorem codeAt_decodeWots_sign : CodeAt signImage SG_PC_decode_wots decodeWotsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 8000 in
theorem codeAt_decodeWots_verify : CodeAt verifyImage VR_PC_decode_wots decodeWotsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_runChain_keygen : CodeAt keygenImage KG_PC_run_chain runChainCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 8000 in
theorem codeAt_runChain_sign : CodeAt signImage SG_PC_run_chain runChainCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 8000 in
theorem codeAt_runChain_verify : CodeAt verifyImage VR_PC_run_chain runChainCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem codeAt_writeSigNode_keygen : CodeAt keygenImage KG_PC_write_sig_node writeSigNodeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 8000 in
theorem codeAt_writeSigNode_sign : CodeAt signImage SG_PC_write_sig_node writeSigNodeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 8000 in
theorem codeAt_bgsEdgeGuard_sign : CodeAt signImage SG_PC_bgs_edge_guard bgsEdgeGuardCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 8000 in
theorem codeAt_readSigNode_verify : CodeAt verifyImage VR_PC_read_sig_node readSigNodeCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-! ### Bitwise OR of disjoint fields equals addition -/

theorem nat_lor_eq_add_of_shift {a b k : Nat} (ha : a < 2 ^ k) :
    (a ||| (b <<< k)) = a + b * 2 ^ k := by
  rw [Nat.shiftLeft_eq]
  have h1 : ∀ n, Nat.testBit (a ||| b * 2 ^ k) n = Nat.testBit (a + b * 2 ^ k) n := by
    intro n
    rw [Nat.testBit_or]
    by_cases hn : n < k
    · have hpow : 2 ^ k = 2 ^ (k - n) * 2 ^ n := by
        rw [← pow_add, show k - n + n = k by omega]
      obtain ⟨q, hq⟩ : 2 ∣ 2 ^ (k - n) := dvd_pow_self 2 (by omega)
      have hbmul : Nat.testBit (b * 2 ^ k) n = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow, ← Nat.mul_assoc,
          Nat.mul_div_cancel _ (by positivity), hq, Nat.one_and_eq_mod_two,
          show b * (2 * q) = 2 * (b * q) by ring, Nat.mul_mod_right]
        rfl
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
        have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
          rw [← pow_add, show k + (n - k) = n by omega]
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
    have hdvd : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hk
    obtain ⟨q, hq⟩ := hdvd
    rw [hq] at hb ⊢
    have : b < q := by nlinarith [Nat.one_le_pow k 2 (by decide)]
    nlinarith [Nat.one_le_pow k 2 (by decide)]
  rw [Nat.shiftLeft_eq]
  exact (Nat.mod_eq_of_lt hsum).symm

theorem bv_or_eq_add_of_disjoint {w₁ w₂ : Word}
    (hdisj : ∀ i < 64, w₁.getLsbD i = true → w₂.getLsbD i = false) :
    w₁ ||| w₂ = w₁ + w₂ := by
  have hand : (w₁ &&& w₂) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases h1 : w₁.getLsbD i
    · simp
    · simp [hdisj i hi h1]
  exact (BitVec.add_eq_or_of_and_eq_zero w₁ w₂ hand).symm

/-! ### Sub-word extraction and replacement lemmas -/

theorem extractByte_getLsbD (w : Word) (pos i : Nat) :
    (extractByte w pos).getLsbD i = (decide (i < 8) && w.getLsbD (pos * 8 + i)) := by
  unfold extractByte
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    Nat.add_comm]

theorem extractHalfword_getLsbD (w : Word) (pos i : Nat) :
    (extractHalfword w pos).getLsbD i = (decide (i < 16) && w.getLsbD (pos * 16 + i)) := by
  unfold extractHalfword
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    Nat.add_comm]

theorem extractWord32_getLsbD (w : Word) (pos i : Nat) :
    (extractWord32 w pos).getLsbD i = (decide (i < 32) && w.getLsbD (pos * 32 + i)) := by
  unfold extractWord32
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    Nat.add_comm]

private theorem getLsbD_mask8 (j : Nat) (hj : j < 64) :
    (0xFF#64).getLsbD j = decide (j < 8) := by
  have : 0xFF#64 = BitVec.ofNat 64 (2 ^ 8 - 1) := rfl
  rw [this, BitVec.getLsbD_ofNat]
  simp only [hj, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]

private theorem getLsbD_mask16 (j : Nat) (hj : j < 64) :
    (0xFFFF#64).getLsbD j = decide (j < 16) := by
  have : 0xFFFF#64 = BitVec.ofNat 64 (2 ^ 16 - 1) := rfl
  rw [this, BitVec.getLsbD_ofNat]
  simp only [hj, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]

private theorem getLsbD_mask32 (j : Nat) (hj : j < 64) :
    (0xFFFFFFFF#64).getLsbD j = decide (j < 32) := by
  have : 0xFFFFFFFF#64 = BitVec.ofNat 64 (2 ^ 32 - 1) := rfl
  rw [this, BitVec.getLsbD_ofNat]
  simp only [hj, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]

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
    · have hlt8 : j - pos * 8 < 8 := by omega
      simp [h1, h2, hnotlt, hsublt, hlt8]
    · have hge8 : 8 ≤ j - pos * 8 := by omega
      have hb0 : b.getLsbD (j - pos * 8) = false := BitVec.getLsbD_of_ge b (j - pos * 8) hge8
      simp [h1, h2, hnotlt, show ¬ (j - pos * 8 < 8) by omega, hb0]
  · have hlt : j < pos * 8 := by omega
    simp [h1, hlt]

theorem replaceHalfword_getLsbD (w : Word) (pos : Nat) (h : BitVec 16) (hpos : pos < 4)
    (j : Nat) (hj : j < 64) :
    (replaceHalfword w pos h).getLsbD j =
      if pos * 16 ≤ j ∧ j < pos * 16 + 16 then h.getLsbD (j - pos * 16) else w.getLsbD j := by
  unfold replaceHalfword
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hj,
    decide_true, Bool.true_and]
  by_cases h1 : pos * 16 ≤ j
  · have hsublt : j - pos * 16 < 64 := by omega
    have hnotlt : ¬ (j < pos * 16) := by omega
    rw [getLsbD_mask16 (j - pos * 16) hsublt]
    by_cases h2 : j < pos * 16 + 16
    · have hlt16 : j - pos * 16 < 16 := by omega
      simp [h1, h2, hnotlt, hsublt, hlt16]
    · have hge16 : 16 ≤ j - pos * 16 := by omega
      have hh0 : h.getLsbD (j - pos * 16) = false := BitVec.getLsbD_of_ge h (j - pos * 16) hge16
      simp [h1, h2, hnotlt, show ¬ (j - pos * 16 < 16) by omega, hh0]
  · have hlt : j < pos * 16 := by omega
    simp [h1, hlt]

theorem replaceWord32_getLsbD (w : Word) (pos : Nat) (v : BitVec 32) (hpos : pos < 2)
    (j : Nat) (hj : j < 64) :
    (replaceWord32 w pos v).getLsbD j =
      if pos * 32 ≤ j ∧ j < pos * 32 + 32 then v.getLsbD (j - pos * 32) else w.getLsbD j := by
  unfold replaceWord32
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hj,
    decide_true, Bool.true_and]
  by_cases h1 : pos * 32 ≤ j
  · have hsublt : j - pos * 32 < 64 := by omega
    have hnotlt : ¬ (j < pos * 32) := by omega
    rw [getLsbD_mask32 (j - pos * 32) hsublt]
    by_cases h2 : j < pos * 32 + 32
    · have hlt32 : j - pos * 32 < 32 := by omega
      simp [h1, h2, hnotlt, hsublt, hlt32]
    · have hge32 : 32 ≤ j - pos * 32 := by omega
      have hv0 : v.getLsbD (j - pos * 32) = false := BitVec.getLsbD_of_ge v (j - pos * 32) hge32
      simp [h1, h2, hnotlt, show ¬ (j - pos * 32 < 32) by omega, hv0]
  · have hlt : j < pos * 32 := by omega
    simp [h1, hlt]

theorem extractByte_replaceByte_eq (w : Word) (pos : Nat) (b : BitVec 8) (hpos : pos < 8) :
    extractByte (replaceByte w pos b) pos = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractByte_getLsbD, replaceByte_getLsbD w pos b hpos (pos * 8 + i) (by omega)]
  simp [hi]

theorem extractByte_replaceByte_ne (w : Word) (pos₁ pos₂ : Nat) (b : BitVec 8)
    (h1 : pos₁ < 8) (h2 : pos₂ < 8) (hne : pos₁ ≠ pos₂) :
    extractByte (replaceByte w pos₁ b) pos₂ = extractByte w pos₂ := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractByte_getLsbD, extractByte_getLsbD,
    replaceByte_getLsbD w pos₁ b h1 (pos₂ * 8 + i) (by omega)]
  have hnot : ¬ (pos₁ * 8 ≤ pos₂ * 8 + i ∧ pos₂ * 8 + i < pos₁ * 8 + 8) := by omega
  simp [hi, hnot]

theorem extractHalfword_replaceHalfword_eq (w : Word) (pos : Nat) (h : BitVec 16) (hpos : pos < 4) :
    extractHalfword (replaceHalfword w pos h) pos = h := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractHalfword_getLsbD, replaceHalfword_getLsbD w pos h hpos (pos * 16 + i) (by omega)]
  simp [hi]

theorem extractHalfword_replaceHalfword_ne (w : Word) (pos₁ pos₂ : Nat) (h : BitVec 16)
    (h1 : pos₁ < 4) (h2 : pos₂ < 4) (hne : pos₁ ≠ pos₂) :
    extractHalfword (replaceHalfword w pos₁ h) pos₂ = extractHalfword w pos₂ := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractHalfword_getLsbD, extractHalfword_getLsbD,
    replaceHalfword_getLsbD w pos₁ h h1 (pos₂ * 16 + i) (by omega)]
  have hnot : ¬ (pos₁ * 16 ≤ pos₂ * 16 + i ∧ pos₂ * 16 + i < pos₁ * 16 + 16) := by omega
  simp [hi, hnot]

theorem extractWord32_replaceWord32_eq (w : Word) (pos : Nat) (v : BitVec 32) (hpos : pos < 2) :
    extractWord32 (replaceWord32 w pos v) pos = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractWord32_getLsbD, replaceWord32_getLsbD w pos v hpos (pos * 32 + i) (by omega)]
  simp [hi]

theorem extractWord32_replaceWord32_ne (w : Word) (pos₁ pos₂ : Nat) (v : BitVec 32)
    (h1 : pos₁ < 2) (h2 : pos₂ < 2) (hne : pos₁ ≠ pos₂) :
    extractWord32 (replaceWord32 w pos₁ v) pos₂ = extractWord32 w pos₂ := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractWord32_getLsbD, extractWord32_getLsbD,
    replaceWord32_getLsbD w pos₁ v h1 (pos₂ * 32 + i) (by omega)]
  have hnot : ¬ (pos₁ * 32 ≤ pos₂ * 32 + i ∧ pos₂ * 32 + i < pos₁ * 32 + 32) := by omega
  simp [hi, hnot]

theorem byteOffset_lt_8 (a : Word) : byteOffset a < 8 := by
  rw [byteOffset_eq]; exact Nat.mod_lt _ (by decide)

theorem alignToDword_add_byteOffset (a : Word) :
    (alignToDword a).toNat + byteOffset a = a.toNat := by
  rw [alignToDword_toNat, byteOffset_eq]; omega

theorem alignToDword_of_aligned (a : Word) (h : a.toNat % 8 = 0) :
    alignToDword a = a := by
  apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat]; omega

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
      intro hbo
      apply hne
      apply BitVec.eq_of_toNat_eq
      have h1 := alignToDword_add_byteOffset a
      have h2 := alignToDword_add_byteOffset a'
      rw [hal] at h2; omega
    rw [extractByte_replaceByte_ne _ _ _ _ (byteOffset_lt_8 a) (byteOffset_lt_8 a') hbo]
  · rw [MachineState.getMem_setMem_ne hal]

theorem getHalfword_setHalfword_eq (s : MachineState) (a : Word) (h : BitVec 16) :
    (s.setHalfword a h).getHalfword a = h := by
  simp only [MachineState.getHalfword, MachineState.setHalfword, MachineState.getMem_setMem_eq]
  exact extractHalfword_replaceHalfword_eq _ _ _ (by have := byteOffset_lt_8 a; omega)

theorem getHalfword_setHalfword_ne (s : MachineState) (a a' : Word) (h : BitVec 16)
    (ha : a.toNat % 2 = 0) (ha' : a'.toNat % 2 = 0) (hne : a' ≠ a) :
    (s.setHalfword a h).getHalfword a' = s.getHalfword a' := by
  simp only [MachineState.getHalfword, MachineState.setHalfword]
  by_cases hal : alignToDword a' = alignToDword a
  · rw [hal, MachineState.getMem_setMem_eq]
    have hbo : byteOffset a / 2 ≠ byteOffset a' / 2 := by
      intro hdiv
      apply hne
      apply BitVec.eq_of_toNat_eq
      have h1 := alignToDword_add_byteOffset a
      have h2 := alignToDword_add_byteOffset a'
      have hb1 : byteOffset a % 2 = 0 := by rw [byteOffset_eq]; omega
      have hb2 : byteOffset a' % 2 = 0 := by rw [byteOffset_eq]; omega
      rw [hal] at h2; omega
    exact extractHalfword_replaceHalfword_ne _ _ _ _
      (by have := byteOffset_lt_8 a; omega) (by have := byteOffset_lt_8 a'; omega) hbo
  · rw [MachineState.getMem_setMem_ne hal]

theorem getByte_setMem_ne (s : MachineState) (wa v a : Word) (hne : alignToDword a ≠ wa) :
    (s.setMem wa v).getByte a = s.getByte a := by
  simp [MachineState.getByte, MachineState.getMem_setMem_ne hne]

theorem getHalfword_setMem_ne (s : MachineState) (wa v a : Word) (hne : alignToDword a ≠ wa) :
    (s.setHalfword a 0).getMem wa = s.getMem wa → (s.setMem wa v).getHalfword a = s.getHalfword a := by
  intro _
  simp [MachineState.getHalfword, MachineState.getMem_setMem_ne hne]

theorem getHalfword_setMem_ne' (s : MachineState) (wa v a : Word) (hne : alignToDword a ≠ wa) :
    (s.setMem wa v).getHalfword a = s.getHalfword a := by
  simp [MachineState.getHalfword, MachineState.getMem_setMem_ne hne]

theorem getMem_setByte_ne (s : MachineState) (a : Word) (b : BitVec 8) (wa : Word)
    (hne : wa ≠ alignToDword a) :
    (s.setByte a b).getMem wa = s.getMem wa := by
  simp [MachineState.setByte, MachineState.getMem_setMem_ne hne]

theorem getMem_setHalfword_ne (s : MachineState) (a : Word) (h : BitVec 16) (wa : Word)
    (hne : wa ≠ alignToDword a) :
    (s.setHalfword a h).getMem wa = s.getMem wa := by
  simp [MachineState.setHalfword, MachineState.getMem_setMem_ne hne]

theorem getByte_memEval_frame (s : MachineState) (ws : SymMem) (a : Word)
    (h : ∀ p ∈ ws, alignToDword a ≠ p.1.eval s) :
    extractByte (memEval s ws (alignToDword a)) (byteOffset a) = s.getByte a := by
  rw [memEval_frame s ws (alignToDword a) h]; rfl

/-! ### `writeHash` frame and output lemmas -/

@[simp] theorem writeHash_pc (s : MachineState) (ans : BitVec 256) :
    (writeHash s ans).pc = s.pc + 4#64 := rfl

@[simp] theorem writeHash_getReg (s : MachineState) (ans : BitVec 256) (r : Reg) :
    (writeHash s ans).getReg r = s.getReg r := by
  cases r <;> rfl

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
      intro heq
      apply hne
      rw [heq, BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h8 : (8 : Word).toNat = 8 := rfl
      rw [h8]; omega

theorem writeHash_getMem_ne (s : MachineState) (ans : BitVec 256) (a : Word)
    (h0 : a ≠ s.getReg .x12)
    (h1 : a ≠ s.getReg .x12 + 8#64)
    (h2 : a ≠ s.getReg .x12 + 16#64)
    (h3 : a ≠ s.getReg .x12 + 24#64) :
    (writeHash s ans).getMem a = s.getMem a := by
  unfold writeHash
  rw [MachineState.getMem_setPC]
  apply getMem_writeWords_ne
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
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

theorem writeHash_getByte_ne (s : MachineState) (ans : BitVec 256) (a : Word)
    (h0 : alignToDword a ≠ s.getReg .x12)
    (h1 : alignToDword a ≠ s.getReg .x12 + 8#64)
    (h2 : alignToDword a ≠ s.getReg .x12 + 16#64)
    (h3 : alignToDword a ≠ s.getReg .x12 + 24#64) :
    (writeHash s ans).getByte a = s.getByte a := by
  unfold MachineState.getByte
  rw [writeHash_getMem_ne s ans (alignToDword a) h0 h1 h2 h3]

/-! ### `readBuffer`, `hashInput`, and `Wire.packWords` / `Wire.mkQuery` bridges -/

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
  unfold readBuffer
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (byte_sum_lt n (fun i => s.getByte (BitVec.ofNat 64 (base + i))))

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
  rcases hhi with ⟨q, hq⟩
  rw [hq]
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

theorem readBuffer_eq_of_getByte (s₁ s₂ : MachineState) (base n : Nat)
    (h : ∀ j < n, s₁.getByte (BitVec.ofNat 64 (base + j)) =
                  s₂.getByte (BitVec.ofNat 64 (base + j))) :
    readBuffer s₁ base n = readBuffer s₂ base n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD s₁ base n i hi, readBuffer_getLsbD s₂ base n i hi, h (i / 8) (by omega)]

theorem getByte_aligned_eq (s : MachineState) (src : Word) (hal : src.toNat % 8 = 0)
    (m b : Nat) (hb : b < 8) (hbound : src.toNat + 8 * m + b < 2 ^ 64) :
    s.getByte (BitVec.ofNat 64 (src.toNat + (8 * m + b))) =
      extractByte (s.getMem (src + BitVec.ofNat 64 (8 * m))) b := by
  have haddr : BitVec.ofNat 64 (src.toNat + (8 * m + b)) = src + BitVec.ofNat 64 (8 * m + b) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [haddr]
  unfold MachineState.getByte
  obtain ⟨h1, h2⟩ := aligned_add src (BitVec.ofNat 64 (8 * m + b)) hal
  rw [h1, h2, byteOffset_eq]
  have hlt : (BitVec.ofNat 64 (8 * m + b)).toNat = 8 * m + b := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  congr 2
  · congr 1
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, hlt, BitVec.toNat_ofNat]
    omega
  · rw [hlt]; omega

theorem readBuffer_eq_packWords (s : MachineState) (src : Word) (k : Nat)
    (hal : src.toNat % 8 = 0) (hbound : src.toNat + 8 * k < 2 ^ 64) :
    readBuffer s src.toNat (8 * k) =
      BitVec.cast (by ring) (Wire.packWords k (fun j => s.getMem (src + BitVec.ofNat 64 (8 * j)))) := by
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
  have hunp := Wire.unpackWord_packWords k (fun j => s.getMem (src + BitVec.ofNat 64 (8 * j))) hwIdx
  have hbit := congrArg (fun w : Word => w.getLsbD (bIdx * 8 + bitIdx)) hunp
  have hlt64 : bIdx * 8 + bitIdx < 64 := by omega
  have heq_i : 64 * wIdx + (bIdx * 8 + bitIdx) = i := by omega
  rw [← hbit]
  simp [Wire.unpackWord, BitVec.getLsbD_cast, hlt64, heq_i]

theorem hashInput_eq_mkQuery (s : MachineState) (src : Word) (b : Nat) (hb : 1 ≤ b)
    (h10 : s.getReg .x10 = src) (h11 : s.getReg .x11 = BitVec.ofNat 64 (64 * b))
    (hal : src.toNat % 8 = 0) (hbound : src.toNat + 64 * b < 2 ^ 64) :
    hashInput s = Wire.mkQuery b hb (fun j => s.getMem (src + BitVec.ofNat 64 (8 * j))) := by
  unfold hashInput Wire.mkQuery
  have h64b : 64 * b < 2 ^ 64 := by omega
  have hn : (s.getReg .x11).toNat / 64 - 1 = b - 1 := by
    rw [h11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64b]; omega
  dsimp only
  rw [h10]
  generalize (s.getReg .x11).toNat / 64 - 1 = N at hn ⊢
  subst hn
  have hrb := readBuffer_eq_packWords s src (8 * b) hal (by omega)
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi_eq : 8 * (64 * (b - 1 + 1)) = 8 * (8 * (8 * b)) := by omega
  have hi' : i < 8 * (8 * (8 * b)) := hi_eq ▸ hi
  have hbit := congrArg (fun v : Bytes (8 * (8 * b)) => v.getLsbD i) hrb
  have hrb_cast : (readBuffer s src.toNat (64 * (b - 1 + 1))).getLsbD i =
      (readBuffer s src.toNat (8 * (8 * b))).getLsbD i := by
    rw [readBuffer_getLsbD s src.toNat _ i hi, readBuffer_getLsbD s src.toNat _ i hi']
  rw [hrb_cast, hbit]
  simp [BitVec.getLsbD_cast]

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

/-! ### `writeBytesAsWords` and `initialState` loading bridges -/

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
      · have hge : 8 ≤ k - c.toNat := by omega
        simp [h1, h2, show ¬ (k < c.toNat) by omega, BitVec.getLsbD_of_ge b (k - c.toNat) hge]
    · simp [h1, show k < c.toNat by omega]
  have h0 : ∀ (b : BitVec 8) (k : Nat), k < 64 →
      (b.zeroExtend 64).getLsbD k = if k < 8 then b.getLsbD k else false := by
    intro b k hk
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
    by_cases h : k < 8
    · simp [h]
    · simp [h, BitVec.getLsbD_of_ge b k (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractByte_getLsbD]
  simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_or]
  have hk : j * 8 + i < 64 := by omega
  rw [h0 _ _ hk,
    hsh_lt _ (8 : Word) _ (by decide) hk, hsh_lt _ (16 : Word) _ (by decide) hk,
    hsh_lt _ (24 : Word) _ (by decide) hk, hsh_lt _ (32 : Word) _ (by decide) hk,
    hsh_lt _ (40 : Word) _ (by decide) hk, hsh_lt _ (48 : Word) _ (by decide) hk,
    hsh_lt _ (56 : Word) _ (by decide) hk]
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [show (8 : Word).toNat = 8 from rfl, show (16 : Word).toNat = 16 from rfl,
      show (24 : Word).toNat = 24 from rfl, show (32 : Word).toNat = 32 from rfl,
      show (40 : Word).toNat = 40 from rfl, show (48 : Word).toNat = 48 from rfl,
      show (56 : Word).toNat = 56 from rfl]
     interval_cases i <;> simp)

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
      · intro k hk
        simp only [List.length_drop, List.length_cons] at hk
        have hne := h (k + 1) (by simp; omega)
        intro heq; apply hne
        rw [heq, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have h8 : (8 : Word).toNat = 8 := rfl
        rw [h8]; omega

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
        rw [haddr, getByte_aligned_eq _ base hal 0 i hi8 (by omega)]
        rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
        rw [getMem_writeBytesAsWords_ne]
        · rw [MachineState.getMem_setMem_eq, extractByte_bytesToWordLE _ i hi8]
          cases i with
          | zero => rfl
          | succ i' =>
            simp only [List.length_cons] at hi
            simp [List.getElem?_take_of_lt (by omega : i' < 7),
              List.getElem?_eq_getElem (by omega : i' < bs'.length)]
        · intro k hk
          simp only [List.length_drop, List.length_cons] at hk hbound
          intro heq
          have h1 := congrArg BitVec.toNat heq
          have hklt : 8 + 8 * k < bs'.length + 1 + 8 := by omega
          have hsum : base.toNat + 8 + 8 * k < 2 ^ 64 := by omega
          rw [BitVec.add_assoc, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
            show (8 : Word).toNat = 8 from rfl] at h1
          have h8k : 8 * k < 2 ^ 64 := by omega
          rw [Nat.mod_eq_of_lt h8k, Nat.mod_eq_of_lt (by omega : 8 + 8 * k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega)] at h1
          omega
      · simp only [List.length_cons] at hbound hi
        have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
        have hbase8 : (base + 8).toNat = base.toNat + 8 := by
          rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
        have hal8 : (base + 8).toNat % 8 = 0 := by rw [hbase8]; omega
        have hb8 : (base + 8).toNat + ((b :: bs').drop 8).length + 8 < 2 ^ 64 := by
          rw [hbase8]; simp only [List.length_drop, List.length_cons]; omega
        have hi' : i - 8 < ((b :: bs').drop 8).length := by simp; omega
        have haddr : base + BitVec.ofNat 64 i = (base + 8) + BitVec.ofNat 64 (i - 8) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            show (8 : Word).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i - 8 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 + (i - 8) < 2 ^ 64)]
          omega
        rw [haddr, ih _ hlen _ (base + 8) hal8 hb8 (i - 8) hi']
        cases i with
        | zero => omega
        | succ i' =>
          simp only [List.drop_succ_cons, List.getElem_drop, List.getElem_cons_succ]
          congr 1; omega

theorem getByte_writeBytesAsWords_bytes {n : Nat} (s : MachineState) (base : Word) (v : Bytes n)
    (hal : base.toNat % 8 = 0) (hbound : base.toNat + n + 8 < 2 ^ 64)
    (i : Nat) (hi : i < n) :
    (s.writeBytesAsWords base (bytes v)).getByte (base + BitVec.ofNat 64 i) =
      v.extractLsb' (8 * i) 8 := by
  have hlen : (bytes v).length = n := by simp [bytes]
  have h := getByte_writeBytesAsWords_eq s base (bytes v) hal (by omega) i (by omega)
  simpa [bytes] using h

theorem getMem_of_getByte {n : Nat} (s : MachineState) (base : Word) (v : Bytes n)
    (hal : base.toNat % 8 = 0) (hbound : base.toNat + n < 2 ^ 64)
    (hbytes : ∀ i < n, s.getByte (base + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8)
    (k : Nat) (hk : 8 * k + 8 ≤ n) :
    s.getMem (base + BitVec.ofNat 64 (8 * k)) = v.extractLsb' (64 * k) 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  set b := j / 8
  set r := j % 8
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

theorem getWord32_of_getByte {n : Nat} (s : MachineState) (base : Word) (v : Bytes n)
    (hal : base.toNat % 8 = 0) (hbound : base.toNat + n < 2 ^ 64)
    (hbytes : ∀ i < n, s.getByte (base + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8)
    (k : Nat) (hk : 4 * k + 4 ≤ n) :
    s.getWord32 (base + BitVec.ofNat 64 (4 * k)) = v.extractLsb' (32 * k) 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  set b := j / 8
  set r := j % 8
  have hb : b < 4 := by omega
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have h1 := getByte_aligned_eq s base hal (k / 2) (4 * (k % 2) + b) (by omega) (by omega)
  have haddr : BitVec.ofNat 64 (base.toNat + (8 * (k / 2) + (4 * (k % 2) + b))) =
      base + BitVec.ofNat 64 (4 * k + b) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; congr 1; omega
  rw [haddr, hbytes (4 * k + b) (by omega)] at h1
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD r) h1
  rw [extractByte_getLsbD] at hbit
  unfold MachineState.getWord32
  obtain ⟨ha1, ha2⟩ := aligned_add base (BitVec.ofNat 64 (4 * k)) hal
  rw [ha1, ha2, extractWord32_getLsbD]
  have h4klt : (BitVec.ofNat 64 (4 * k)).toNat = 4 * k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hal4 : alignToDword (BitVec.ofNat 64 (4 * k)) = BitVec.ofNat 64 (8 * (k / 2)) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, h4klt, BitVec.toNat_ofNat]; omega
  have hbo4 : byteOffset (BitVec.ofNat 64 (4 * k)) / 4 = k % 2 := by
    rw [byteOffset_eq, h4klt]; omega
  rw [hal4, hbo4]
  simp only [hr, hj, decide_true, Bool.true_and, BitVec.getLsbD_extractLsb',
    show (k % 2) * 32 + j = (4 * (k % 2) + b) * 8 + r by omega,
    show 8 * (4 * k + b) + r = 32 * k + j by omega] at hbit ⊢
  exact hbit.symm


/-- Node `idx` (`0 ≤ idx < 184`) is stored in signature memory at `LAYOUT_SIG`. -/
def SigNodeAt (s : MachineState) (idx : Nat) (nd : Node) : Prop :=
  s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx)) = nodeLo0 nd ∧
  s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx + 8)) = nodeLo1 nd ∧
  (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD (idx % 8) = nodeHi nd

/-! ### Frame Predicates and Direct Sub-Word Instruction Steppers -/

/-- All registers outside `clobbered` are preserved from `s` to `t`. -/
def RegsPreserved (clobbered : List Reg) (s t : MachineState) : Prop :=
  ∀ r : Reg, r ∉ clobbered → t.getReg r = s.getReg r

theorem RegsPreserved.refl (clob : List Reg) (s : MachineState) :
    RegsPreserved clob s s := fun _ _ => rfl

theorem RegsPreserved.trans {c₁ c₂ c : List Reg} {s t u : MachineState}
    (h₁ : RegsPreserved c₁ s t) (h₂ : RegsPreserved c₂ t u)
    (hc₁ : ∀ r ∈ c₁, r ∈ c) (hc₂ : ∀ r ∈ c₂, r ∈ c) :
    RegsPreserved c s u := fun r hr =>
  (h₂ r (fun hm => hr (hc₂ r hm))).trans (h₁ r (fun hm => hr (hc₁ r hm)))

theorem RegsPreserved.mono {c₁ c₂ : List Reg} {s t : MachineState}
    (h : RegsPreserved c₁ s t) (hsub : ∀ r ∈ c₁, r ∈ c₂) :
    RegsPreserved c₂ s t := fun r hr => h r (fun hm => hr (hsub r hm))

private def allNonZeroRegs : List Reg :=
  [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15,
   .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

private theorem mem_allNonZeroRegs {r : Reg} (h : r ≠ .x0) : r ∈ allNonZeroRegs := by
  cases r <;> first | exact absurd rfl h | decide

/-- Fast syntactic check that `rf` leaves every register outside `clob` unchanged. -/
def regFilePreserved (clob : List Reg) (rf : RegFile) : Bool :=
  allNonZeroRegs.all fun r => decide (r ∈ clob) || E.beq (rf.get r) (.reg r)

theorem SymState.regsPreserved {clob : List Reg} {st : SymState}
    (h : regFilePreserved clob st.regs = true) (s : MachineState) (pc : Word) :
    RegsPreserved clob s (st.toState s pc) := by
  intro r hr
  by_cases h0 : r = .x0
  · subst h0
    simp [MachineState.getReg]
  · have hall := (List.all_eq_true.mp h) r (mem_allNonZeroRegs h0)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
    rcases hall with hin | heq
    · exact absurd hin hr
    · rw [SymState.toState_getReg, E.beq_eq heq]; rfl

theorem setPC_regsPreserved (clob : List Reg) (s : MachineState) (p : Word) :
    RegsPreserved clob s (s.setPC p) := fun _ _ => MachineState.getReg_setPC

theorem writeHash_regsPreserved (clob : List Reg) (s : MachineState) (a : BitVec 256) :
    RegsPreserved clob s (writeHash s a) := fun r _ => writeHash_getReg s a r

theorem setReg_regsPreserved {clob : List Reg} {rd : Reg} (hrd : rd ∈ clob)
    (s : MachineState) (v : Word) : RegsPreserved clob s (s.setReg rd v) := fun r hr => by
  rw [MachineState.getReg_setReg_ne s rd r v (fun h => hr (h ▸ hrd))]

theorem setByte_regsPreserved (clob : List Reg) (s : MachineState) (a : Word) (b : BitVec 8) :
    RegsPreserved clob s (s.setByte a b) := fun _ _ => rfl

theorem setHalfword_regsPreserved (clob : List Reg) (s : MachineState) (a : Word) (h : BitVec 16) :
    RegsPreserved clob s (s.setHalfword a h) := fun _ _ => rfl

theorem setWord32_regsPreserved (clob : List Reg) (s : MachineState) (a : Word) (w : BitVec 32) :
    RegsPreserved clob s (s.setWord32 a w) := fun _ _ => rfl

/-- All 64-bit memory words at addresses outside the listed `[lo, hi)` byte intervals are unchanged. -/
def MemEqOutside (ranges : List (Nat × Nat)) (s t : MachineState) : Prop :=
  ∀ a : Word, (∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → t.getMem a = s.getMem a

theorem MemEqOutside.refl (ranges : List (Nat × Nat)) (s : MachineState) :
    MemEqOutside ranges s s := fun _ _ => rfl

theorem MemEqOutside.trans {ranges : List (Nat × Nat)} {s t u : MachineState}
    (h₁ : MemEqOutside ranges s t) (h₂ : MemEqOutside ranges t u) :
    MemEqOutside ranges s u := fun a ha => (h₂ a ha).trans (h₁ a ha)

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

theorem setPC_memEqOutside (ranges : List (Nat × Nat)) (s : MachineState) (p : Word) :
    MemEqOutside ranges s (s.setPC p) := fun _ _ => MachineState.getMem_setPC

theorem setReg_memEqOutside (ranges : List (Nat × Nat)) (s : MachineState) (rd : Reg) (v : Word) :
    MemEqOutside ranges s (s.setReg rd v) := fun _ _ => MachineState.getMem_setReg

theorem writeHash_memEqOutside {ranges : List (Nat × Nat)} (s : MachineState) (a : BitVec 256)
    (h : ∀ k ∈ ([0#64, 8#64, 16#64, 24#64] : List Word),
      ∀ addr : Word, (∀ rng ∈ ranges, addr.toNat < rng.1 ∨ rng.2 ≤ addr.toNat) →
        addr ≠ s.getReg .x12 + k) :
    MemEqOutside ranges s (writeHash s a) := fun addr haddr =>
  writeHash_getMem_ne s a addr
    (by simpa using h 0#64 (by simp) addr haddr)
    (h 8#64 (by simp) addr haddr)
    (h 16#64 (by simp) addr haddr)
    (h 24#64 (by simp) addr haddr)

theorem setByte_memEqOutside {ranges : List (Nat × Nat)} (s : MachineState) (a : Word) (b : BitVec 8)
    (h : ∀ addr : Word, (∀ rng ∈ ranges, addr.toNat < rng.1 ∨ rng.2 ≤ addr.toNat) →
      addr ≠ alignToDword a) :
    MemEqOutside ranges s (s.setByte a b) := fun addr haddr =>
  getMem_setByte_ne s a b addr (h addr haddr)

theorem setHalfword_memEqOutside {ranges : List (Nat × Nat)} (s : MachineState) (a : Word) (v : BitVec 16)
    (h : ∀ addr : Word, (∀ rng ∈ ranges, addr.toNat < rng.1 ∨ rng.2 ≤ addr.toNat) →
      addr ≠ alignToDword a) :
    MemEqOutside ranges s (s.setHalfword a v) := fun addr haddr =>
  getMem_setHalfword_ne s a v addr (h addr haddr)

theorem MemEqOutside.getByte {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ranges s t) (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (a : Word) (ha : ∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte
  rw [h (alignToDword a)]
  intro rng hrng
  have h1 := ha rng hrng
  have h2 := hal rng hrng
  rw [alignToDword_toNat]
  omega

theorem MemEqOutside.getHalfword {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ranges s t) (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (a : Word) (ha : ∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) :
    t.getHalfword a = s.getHalfword a := by
  unfold MachineState.getHalfword
  rw [h (alignToDword a)]
  intro rng hrng
  have h1 := ha rng hrng
  have h2 := hal rng hrng
  rw [alignToDword_toNat]
  omega

theorem MemEqOutside.getWord32 {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ranges s t) (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (a : Word) (ha : ∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) :
    t.getWord32 a = s.getWord32 a := by
  unfold MachineState.getWord32
  rw [h (alignToDword a)]
  intro rng hrng
  have h1 := ha rng hrng
  have h2 := hal rng hrng
  rw [alignToDword_toNat]
  omega

theorem accessValid_of_nat (a : Word) (w : Nat) (h1 : a.toNat + w ≤ MEMORY_BYTES)
    (h2 : a.toNat % w = 0) : accessValid a w = true := by
  unfold accessValid rangeValid
  simp [h1, h2]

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

theorem Steps.of_lhu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LHU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 2 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getHalfword (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LHU rd rs1 off)) =
      some ((s.setReg rd ((s.getHalfword (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_sh {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SH rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 2 = true) :
    Steps image s 1 1
      ((s.setHalfword (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 16)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SH rs1 rs2 off)) =
      some ((s.setHalfword (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 16)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_lwu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LWU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 4 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getWord32 (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LWU rd rs1 off)) =
      some ((s.setReg rd ((s.getWord32 (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_sw {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SW rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 4 = true) :
    Steps image s 1 1
      ((s.setWord32 (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 32)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SW rs1 rs2 off)) =
      some ((s.setWord32 (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 32)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)


/-! ============================================================================
    SECTION 4: Verified Specs for `run_chain`, `write_sig_node`, `read_sig_node`
    ============================================================================ -/

/-! ### 4.1 Generic `chainWireM` & `run_chain` (unified for HT chains & BGS guard chains) -/

/-- Generic 1-block circuit hash chain over uniform `packHdr0` (`KIND_F_HT` or `KIND_BGS_GUARD`). -/
def chainWireM (kind layer word1 idx1 idx2 : Nat) : Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, n + 1, nd => do
    let a ← qQuery (wireCircuit 1 (by decide) kind layer word1 idx1 idx2 start [nd])
    chainWireM kind layer word1 idx1 idx2 (start + 1) n (ansNode a)

private def rcBlk0 : List (BitVec 32) := (runChainCode.drop 0).take 1
private def rcBlkSetup : List (BitVec 32) := (runChainCode.drop 1).take 12
private def rcBlkPreHash : List (BitVec 32) := (runChainCode.drop 13).take 10
private def rcBlkPostHash : List (BitVec 32) := (runChainCode.drop 24).take 7

shrincs_block rcSym0 := symRun {} rcBlk0 0x1000#64 8
shrincs_block rcSymSetup := symRun {} rcBlkSetup 0x1000#64 16
shrincs_block rcSymPreHash := symRun {} rcBlkPreHash 0x1000#64 16
shrincs_block rcSymPostHash := symRun {} rcBlkPostHash 0x1000#64 16

private theorem rcIndep0 : allPcIndep rcBlk0 = true := rfl
private theorem rcIndepSetup : allPcIndep rcBlkSetup = true := rfl
private theorem rcIndepPreHash : allPcIndep rcBlkPreHash = true := rfl
private theorem rcIndepPostHash : allPcIndep rcBlkPostHash = true := rfl

/-- Registers clobbered by `run_chain`. -/
def runChainClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31]

/-- Memory ranges touched by `run_chain`: `HBUF[0..64)` and `HOUT[0..32)`. -/
def runChainMem : List (Nat × Nat) := [(0x1000, 0x1040), (0x1200, 0x1220)]

theorem nodeHiBit_eq_and1 (a : BitVec 256) :
    (a.extractLsb' 128 64 &&& 1#64) = BitVec.ofNat 64 (nodeHiBit (ansNode a)) := by
  rw [nodeHiBit, nodeHi_ansNode]
  have h1 : (a.extractLsb' 128 64 &&& 1#64) = 0#64 ∨ (a.extractLsb' 128 64 &&& 1#64) = 1#64 := by
    cases hb : a.getLsbD 128
    · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simpa using hb
      · simp [BitVec.getLsbD_and, BitVec.getLsbD_one, hi0]
    · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simpa using hb
      · simp [BitVec.getLsbD_and, BitVec.getLsbD_one, hi0]
  have h1eq : (1 : Word) = 1#64 := rfl
  rcases h1 with h0 | h1
  · rw [h1eq, h0]; rfl
  · rw [h1eq, h1]; rfl

theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

theorem bv_ofNat_sub {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  have h1 : 2 ^ 64 - b + a = (a - b) + 2 ^ 64 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem bv_ofNat_add_neg_nat {a k : Nat} (hka : k ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 (2 ^ 64 - k) = BitVec.ofNat 64 (a - k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : 2 ^ 64 - k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a - k < 2 ^ 64)]
    have h1 : a + (2 ^ 64 - k) = (a - k) + 2 ^ 64 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem bv_ofNat_add_neg1 {n : Nat} (hn : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n :=
  bv_ofNat_add_neg_nat (a := n + 1) (k := 1) (by omega) hn

theorem bv_ofNat_add_neg8 {n : Nat} (hn : 8 ≤ n) (hhi : n < 2 ^ 64) :
    BitVec.ofNat 64 n + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (n - 8) :=
  bv_ofNat_add_neg_nat (a := n) (k := 8) hn hhi

theorem bv_ofNat_shl (a k : Nat) :
    BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod]

theorem bv_ofNat_shr {a k : Nat} (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self a _) ha)]

theorem bv_ofNat_toInt {a : Nat} (ha : a < 2 ^ 63) :
    (BitVec.ofNat 64 a).toInt = (a : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
  rw [if_pos (by omega)]

theorem bv_ofNat_slt {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.slt_eq_decide, bv_ofNat_toInt ha, bv_ofNat_toInt hb]
  simp

theorem bv_ofNat_toNat_of_lt {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem bv_zeroExtend16_toNat (x : BitVec 16) : (x.zeroExtend 64).toNat = x.toNat := by
  change (BitVec.setWidth 64 x).toNat = x.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans x.isLt (by decide))]

theorem bv_zeroExtend8_toNat (x : BitVec 8) : (x.zeroExtend 64).toNat = x.toNat := by
  change (BitVec.setWidth 64 x).toNat = x.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans x.isLt (by decide))]

theorem bv_truncate16_ofNat_toNat {n : Nat} (hn : n < 2 ^ 16) :
    ((BitVec.ofNat 64 n).truncate 16).toNat = n := by
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]

theorem bv_truncate8_ofNat_toNat {n : Nat} (hn : n < 2 ^ 8) :
    ((BitVec.ofNat 64 n).truncate 8).toNat = n := by
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]

theorem bv_reloc_pc (base off₁ off₂ : Word) :
    (0x1000#64 + off₂) + ((base + off₁) - 0x1000#64) = base + (off₁ + off₂) := by
  rw [BitVec.add_comm 0x1000#64 off₂, BitVec.add_assoc, BitVec.add_comm 0x1000#64,
    BitVec.sub_add_cancel, BitVec.add_comm off₂, BitVec.add_assoc]

theorem bv_reloc_pc0 (base off₂ : Word) :
    (0x1000#64 + off₂) + (base - 0x1000#64) = base + off₂ := by
  simpa using bv_reloc_pc base 0#64 off₂

theorem mkQuery_congr {b : Nat} {hb : 1 ≤ b} {w₁ w₂ : Nat → BitVec 64}
    (h : ∀ j < 8 * b, w₁ j = w₂ j) :
    Wire.mkQuery b hb w₁ = Wire.mkQuery b hb w₂ := by
  unfold Wire.mkQuery Wire.packWords
  congr 3
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem packHdr0_step_hi_or (kind layer idx1 idx2 step : Nat) (nd : Node)
    (hk : kind < 16) (hl : layer < 16) (hi1 : idx1 < 4096) (hi2 : idx2 < 32) (hst : step < 128) :
    ((packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0) |||
      (BitVec.ofNat 64 step <<< 33)) ||| (BitVec.ofNat 64 (nodeHiBit nd) <<< 40) =
    packHdr0 TAG_CIRCUIT kind layer idx1 idx2 step (hiMaskOf [nd]) := by
  have hbase_lt : (TAG_CIRCUIT % 256) + (kind % 16) * 2 ^ 8 +
      (layer % 16) * 2 ^ 12 + (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 < 2 ^ 33 := by
    have : (TAG_CIRCUIT % 256) + (kind % 16) * 2 ^ 8 +
        (layer % 16) * 2 ^ 12 + (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 ≤
        0 + 15 * 2 ^ 8 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 31 * 2 ^ 28 := by
      simp only [TAG_CIRCUIT, Nat.zero_mod, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl,
        Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2]
      omega
    exact lt_of_le_of_lt this (by norm_num)
  have hbase_eq : packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0 =
      BitVec.ofNat 64 ((TAG_CIRCUIT % 256) + (kind % 16) * 2 ^ 8 +
        (layer % 16) * 2 ^ 12 + (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28) := by
    simp [packHdr0]
  rw [hbase_eq, bv_or_shift_eq_add hbase_lt (by decide) (by omega)]
  have hmid_lt : (TAG_CIRCUIT % 256) + (kind % 16) * 2 ^ 8 +
      (layer % 16) * 2 ^ 12 + (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 + step * 2 ^ 33 < 2 ^ 40 := by
    omega
  have hhi_lt : nodeHiBit nd < 2 := by unfold nodeHiBit; split <;> decide
  rw [bv_or_shift_eq_add hmid_lt (by decide) (by omega)]
  have hmask : hiMaskOf [nd] = nodeHiBit nd := by simp [hiMaskOf]
  rw [hmask]
  unfold packHdr0
  rw [Nat.mod_eq_of_lt hst, Nat.mod_eq_of_lt (lt_trans hhi_lt (by decide : 2 < 2 ^ 24))]

private theorem rcPres0 : regFilePreserved [] rcSym0.res.st.regs = true := rfl
private theorem rcMemNil0 : rcSym0.res.st.mem = [] := rfl
private theorem rcPresSetup : regFilePreserved runChainClob rcSymSetup.res.st.regs = true := rfl
private theorem rcPresPre : regFilePreserved [.x5, .x10, .x12, .x31] rcSymPreHash.res.st.regs = true := rfl
private theorem rcPresPost : regFilePreserved [.x14, .x15, .x16, .x29, .x30] rcSymPostHash.res.st.regs = true := rfl
private theorem rcMemNilPost : rcSymPostHash.res.st.mem = [] := rfl

private theorem rcBlk0_spec {image : Image} {base : Word}
    (hsub : CodeAt image base rcBlk0) (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState,
      Steps image s 1 1 t ∧
      t.pc = (if s.getReg .x13 = 0#64 then base + BitVec.ofNat 64 (4 * 31) else base + 4#64) ∧
      RegsPreserved [] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst := symRun_reloc rcSym0 rcIndep0 hsub s hpc trivial
  refine ⟨_, hst, ?_, SymState.regsPreserved rcPres0 s _, SymState.memEq_of_nil rcMemNil0 s _⟩
  simp only [SymState.toState_pc, rcSym0.res, E.eval, CmpOp.eval]
  by_cases h0 : s.getReg .x13 = 0#64
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    exact bv_reloc_pc0 base 0x7c#64
  · have hbeq : (s.getReg .x13 == 0#64) = false := beq_false_of_ne h0
    simp only [h0, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc0 base 4#64

private theorem rcBlkSetup_spec {image : Image} {base : Word}
    (hsub : CodeAt image (base + 4#64) rcBlkSetup) (s : MachineState) (hpc : s.pc = base + 4#64) :
    ∃ t : MachineState,
      Steps image s 12 12 t ∧
      t.pc = base + 0x34#64 ∧
      t.getReg .x6 = ADDR_HBUF ∧
      t.getReg .x7 = ADDR_HOUT ∧
      t.getReg .x11 = 64#64 ∧
      t.getReg .x28 = s.getReg .x10 ∧
      t.getReg .x29 = s.getReg .x12 ∧
      t.getReg .x30 = s.getReg .x13 ∧
      t.getReg .x14 = s.getReg .x14 ∧
      t.getReg .x15 = s.getReg .x15 ∧
      t.getReg .x16 = s.getReg .x16 ∧
      t.getMem (ADDR_HBUF + 8#64) = s.getReg .x11 ∧
      t.getMem (ADDR_HBUF + 32#64) = 0#64 ∧
      t.getMem (ADDR_HBUF + 40#64) = 0#64 ∧
      t.getMem (ADDR_HBUF + 48#64) = 0#64 ∧
      t.getMem (ADDR_HBUF + 56#64) = 0#64 ∧
      RegsPreserved runChainClob s t ∧
      MemEqOutside runChainMem s t := by
  have hst := symRun_reloc rcSymSetup rcIndepSetup hsub s hpc trivial
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    SymState.regsPreserved rcPresSetup s _, ?_⟩
  · simp only [SymState.toState_pc, rcSymSetup.res, E.eval]; exact bv_reloc_pc base 4#64 0x30#64
  · simp [rcSymSetup.res, RegFile.get, E.eval, ADDR_HBUF]
  · simp [rcSymSetup.res, RegFile.get, E.eval, ADDR_HOUT]
  · simp [rcSymSetup.res, RegFile.get, E.eval]
  · simp [rcSymSetup.res, RegFile.get, E.eval]
  · simp [rcSymSetup.res, RegFile.get, E.eval]
  · simp [rcSymSetup.res, RegFile.get, E.eval]
  · simp [rcSymSetup.res, RegFile.get, E.eval]
  · simp [rcSymSetup.res, RegFile.get, E.eval]
  · simp [rcSymSetup.res, RegFile.get, E.eval]
  · simp [rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  · simp [rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  · simp [rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  · simp [rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  · simp [rcSymSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  · intro addr haddr
    have h1 := haddr (0x1000, 0x1040) (by simp [runChainMem])
    simp only [SymState.toState_getMem, rcSymSetup.res, memEval, Addr.eval, E.eval]
    have hne : ∀ k ∈ ([8#64, 32#64, 40#64, 48#64, 56#64] : List Word), addr ≠ 0x1000#64 + k := by
      intro k hk heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> (rw [heq] at h1; simp at h1)
    have h8 : addr ≠ 0x1008#64 := hne 8#64 (by simp)
    have h32 : addr ≠ 0x1020#64 := hne 32#64 (by simp)
    have h40 : addr ≠ 0x1028#64 := hne 40#64 (by simp)
    have h48 : addr ≠ 0x1030#64 := hne 48#64 (by simp)
    have h56 : addr ≠ 0x1038#64 := hne 56#64 (by simp)
    simp [h8, h32, h40, h48, h56]

private theorem rcBlkPreHash_spec {image : Image} {base : Word}
    (hsub : CodeAt image (base + 0x34#64) rcBlkPreHash)
    (u : MachineState) (hupc : u.pc = base + 0x34#64)
    (hu6 : u.getReg .x6 = ADDR_HBUF) (hu7 : u.getReg .x7 = ADDR_HOUT) :
    ∃ uPre : MachineState,
      Steps image u 10 10 uPre ∧
      uPre.pc = base + BitVec.ofNat 64 (4 * 23) ∧
      uPre.getReg .x5 = 0#64 ∧
      uPre.getReg .x10 = ADDR_HBUF ∧
      uPre.getReg .x12 = ADDR_HOUT ∧
      RegsPreserved [.x5, .x10, .x12, .x31] u uPre ∧
      uPre.getMem ADDR_HBUF = ((u.getReg .x28 ||| (u.getReg .x29 <<< 33)) ||| (u.getReg .x16 <<< 40)) ∧
      uPre.getMem (ADDR_HBUF + 16#64) = u.getReg .x14 ∧
      uPre.getMem (ADDR_HBUF + 24#64) = u.getReg .x15 ∧
      (∀ a : Word, a ≠ ADDR_HBUF → a ≠ ADDR_HBUF + 16#64 → a ≠ ADDR_HBUF + 24#64 →
        uPre.getMem a = u.getMem a) := by
  have hobl : rcSymPreHash.res.obligs u := by
    simp [Result.obligs, rcSymPreHash.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu6, ADDR_HBUF]
    decide
  have hst := symRun_reloc rcSymPreHash rcIndepPreHash hsub u hupc hobl
  refine ⟨_, hst, ?_, ?_, ?_, ?_, SymState.regsPreserved rcPresPre u _, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, rcSymPreHash.res, E.eval]; exact bv_reloc_pc base 0x34#64 0x28#64
  · simp [rcSymPreHash.res, RegFile.get, E.eval]
  · simp [rcSymPreHash.res, RegFile.get, E.eval, hu6]
  · simp [rcSymPreHash.res, RegFile.get, E.eval, hu7]
  · simp only [SymState.toState_getMem, rcSymPreHash.res, memEval, Addr.eval, E.eval, BinOp.eval, hu6]
    have hne1 : ADDR_HBUF ≠ ADDR_HBUF + 24#64 := by decide
    have hne2 : ADDR_HBUF ≠ ADDR_HBUF + 16#64 := by decide
    simp [hne1, hne2]
  · simp only [SymState.toState_getMem, rcSymPreHash.res, memEval, Addr.eval, E.eval, hu6]
    have hne1 : ADDR_HBUF + 16#64 ≠ ADDR_HBUF + 24#64 := by decide
    simp [hne1]
  · simp [SymState.toState_getMem, rcSymPreHash.res, memEval, Addr.eval, E.eval, hu6]
  · intro a h0 h16 h24
    simp only [SymState.toState_getMem, rcSymPreHash.res, memEval, Addr.eval, E.eval, hu6]
    simp [h0, h16, h24]

private theorem rcBlkPostHash_spec {image : Image} {base : Word}
    (hsub : CodeAt image (base + 0x60#64) rcBlkPostHash)
    (v : MachineState) (hvpc : v.pc = base + 0x60#64) (hv7 : v.getReg .x7 = ADDR_HOUT) :
    ∃ vNext : MachineState,
      Steps image v 7 7 vNext ∧
      vNext.pc = (if v.getReg .x30 + 0xffffffffffffffff#64 = 0#64
        then base + BitVec.ofNat 64 (4 * 31) else base + 0x34#64) ∧
      vNext.getReg .x14 = v.getMem ADDR_HOUT ∧
      vNext.getReg .x15 = v.getMem (ADDR_HOUT + 8#64) ∧
      vNext.getReg .x16 = (v.getMem (ADDR_HOUT + 16#64) &&& 1#64) ∧
      vNext.getReg .x29 = v.getReg .x29 + 1#64 ∧
      vNext.getReg .x30 = v.getReg .x30 + 0xffffffffffffffff#64 ∧
      RegsPreserved [.x14, .x15, .x16, .x29, .x30] v vNext ∧
      (∀ addr, vNext.getMem addr = v.getMem addr) := by
  have hobl : rcSymPostHash.res.obligs v := by
    simp [Result.obligs, rcSymPostHash.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hv7, ADDR_HOUT]
    decide
  have hst := symRun_reloc rcSymPostHash rcIndepPostHash hsub v hvpc hobl
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved rcPresPost v _,
    SymState.memEq_of_nil rcMemNilPost v _⟩
  · simp only [SymState.toState_pc, rcSymPostHash.res, E.eval, CmpOp.eval, BinOp.eval]
    by_cases h0 : v.getReg .x30 + 0xffffffffffffffff#64 = 0#64
    · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base 0x60#64 0x1c#64
    · have hbne : (v.getReg .x30 + 0xffffffffffffffff#64 != 0#64) = true := bne_iff_ne.mpr h0
      simp only [h0, hbne, ↓reduceIte]
      simpa using bv_reloc_pc base 0x60#64 (0xffffffffffffffd4#64)
  · simp [rcSymPostHash.res, RegFile.get, E.eval, hv7]
  · simp [rcSymPostHash.res, RegFile.get, E.eval, BinOp.eval, hv7]
  · simp [rcSymPostHash.res, RegFile.get, E.eval, BinOp.eval, hv7]
  · simp [rcSymPostHash.res, RegFile.get, E.eval, BinOp.eval]
  · simp [rcSymPostHash.res, RegFile.get, E.eval, BinOp.eval]

private theorem runChain_iter {image : Image} {base : Word}
    (hcode : CodeAt image base runChainCode)
    (hsubPre : CodeAt image (base + 0x34#64) rcBlkPreHash)
    (hsubPost : CodeAt image (base + 0x60#64) rcBlkPostHash)
    (hecall_code : runChainCode[23]? = some 0x00000073#32)
    (kind layer word1 idx1 idx2 curStep rem' : Nat) (curNd : Node)
    (hk : kind < 16) (hl : layer < 16) (hi1 : idx1 < 4096) (hi2 : idx2 < 32)
    (hcs : curStep + (rem' + 1) ≤ 128)
    (u : MachineState) (hupc : u.pc = base + 0x34#64)
    (hu6 : u.getReg .x6 = ADDR_HBUF) (hu7 : u.getReg .x7 = ADDR_HOUT)
    (hu11 : u.getReg .x11 = 64#64)
    (hu28 : u.getReg .x28 = packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0)
    (hu29 : u.getReg .x29 = BitVec.ofNat 64 curStep)
    (hu30 : u.getReg .x30 = BitVec.ofNat 64 (rem' + 1))
    (hu14 : u.getReg .x14 = nodeLo0 curNd) (hu15 : u.getReg .x15 = nodeLo1 curNd)
    (hu16 : u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit curNd))
    (hm8 : u.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1)
    (hm32 : u.getMem (ADDR_HBUF + 32#64) = 0#64)
    (hm40 : u.getMem (ADDR_HBUF + 40#64) = 0#64)
    (hm48 : u.getMem (ADDR_HBUF + 48#64) = 0#64)
    (hm56 : u.getMem (ADDR_HBUF + 56#64) = 0#64) :
    SimRun image u (qQuery (wireCircuit 1 (by decide) kind layer word1 idx1 idx2 curStep [curNd])) 18
      (fun uNext a cost =>
        uNext.pc = (if rem' = 0 then base + BitVec.ofNat 64 (4 * 31) else base + 0x34#64) ∧
        uNext.getReg .x6 = ADDR_HBUF ∧
        uNext.getReg .x7 = ADDR_HOUT ∧
        uNext.getReg .x11 = 64#64 ∧
        uNext.getReg .x28 = packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0 ∧
        uNext.getReg .x29 = BitVec.ofNat 64 (curStep + 1) ∧
        uNext.getReg .x30 = BitVec.ofNat 64 rem' ∧
        uNext.getReg .x14 = nodeLo0 (ansNode a) ∧
        uNext.getReg .x15 = nodeLo1 (ansNode a) ∧
        uNext.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode a)) ∧
        uNext.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 ∧
        uNext.getMem (ADDR_HBUF + 32#64) = 0#64 ∧
        uNext.getMem (ADDR_HBUF + 40#64) = 0#64 ∧
        uNext.getMem (ADDR_HBUF + 48#64) = 0#64 ∧
        uNext.getMem (ADDR_HBUF + 56#64) = 0#64 ∧
        RegsPreserved runChainClob u uNext ∧
        MemEqOutside runChainMem u uNext ∧
        cost = ⟨18, 147, 1, 1⟩) := by
  obtain ⟨uPre, hstPre, huPre_pc, huPre_x5, huPre_x10, huPre_x12, hregsPre,
    huPre_mem0, huPre_mem16, huPre_mem24, huPre_mem_ne⟩ :=
    rcBlkPreHash_spec hsubPre u hupc hu6 hu7
  have hfEcall : fetch image uPre = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 23 _ hecall_code uPre huPre_pc, decode_ecall]
  have huPre_x11 : uPre.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by
    rw [hregsPre .x11 (by decide), hu11]
  have hvalid : hashArgumentsValid uPre = true :=
    hashArgumentsValid_of uPre ADDR_HBUF ADDR_HOUT 1 huPre_x10 huPre_x11 huPre_x12
      le_rfl (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput uPre = wireCircuit 1 (by decide) kind layer word1 idx1 idx2 curStep [curNd] := by
    rw [hashInput_eq_mkQuery uPre ADDR_HBUF 1 le_rfl huPre_x10 huPre_x11 (by decide) (by decide)]
    unfold wireCircuit
    apply mkQuery_congr
    intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = ADDR_HBUF by decide, huPre_mem0, hu28, hu29, hu16]
      exact packHdr0_step_hi_or kind layer idx1 idx2 curStep curNd hk hl hi1 hi2 (by omega)
    · rw [huPre_mem_ne _ (by decide) (by decide) (by decide), hm8]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = ADDR_HBUF + 16#64 by decide, huPre_mem16, hu14]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = ADDR_HBUF + 24#64 by decide, huPre_mem24, hu15]; rfl
    · rw [huPre_mem_ne _ (by decide) (by decide) (by decide), hm32]; rfl
    · rw [huPre_mem_ne _ (by decide) (by decide) (by decide), hm40]; rfl
    · rw [huPre_mem_ne _ (by decide) (by decide) (by decide), hm48]; rfl
    · rw [huPre_mem_ne _ (by decide) (by decide) (by decide), hm56]; rfl
  have hPreHash := SimRun.steps_then hstPre (SimRun.of_hash hfEcall huPre_x5 hvalid hquery)
  rw [← bind_pure (qQuery (wireCircuit 1 (by decide) kind layer word1 idx1 idx2 curStep [curNd]))]
  refine (SimRun.bind
    (ideal₂ := fun a => pure a)
    (m₂ := 7)
    (P₂ := fun _ a _ uNext a' c₂ =>
      a' = a ∧
      uNext.pc = (if rem' = 0 then base + BitVec.ofNat 64 (4 * 31) else base + 0x34#64) ∧
      uNext.getReg .x6 = ADDR_HBUF ∧
      uNext.getReg .x7 = ADDR_HOUT ∧
      uNext.getReg .x11 = 64#64 ∧
      uNext.getReg .x28 = packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0 ∧
      uNext.getReg .x29 = BitVec.ofNat 64 (curStep + 1) ∧
      uNext.getReg .x30 = BitVec.ofNat 64 rem' ∧
      uNext.getReg .x14 = nodeLo0 (ansNode a) ∧
      uNext.getReg .x15 = nodeLo1 (ansNode a) ∧
      uNext.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode a)) ∧
      uNext.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 ∧
      uNext.getMem (ADDR_HBUF + 32#64) = 0#64 ∧
      uNext.getMem (ADDR_HBUF + 40#64) = 0#64 ∧
      uNext.getMem (ADDR_HBUF + 48#64) = 0#64 ∧
      uNext.getMem (ADDR_HBUF + 56#64) = 0#64 ∧
      RegsPreserved runChainClob u uNext ∧
      MemEqOutside runChainMem u uNext ∧
      c₂ = ⟨7, 7, 0, 0⟩)
    hPreHash (fun uHash a c₁ ⟨_, ⟨huHash_eq, _⟩, _, _⟩ _ => by
      subst huHash_eq
      have hvpc : (writeHash uPre a).pc = base + 0x60#64 := by
        rw [writeHash_pc, huPre_pc, BitVec.add_assoc]; rfl
      have hv7 : (writeHash uPre a).getReg .x7 = ADDR_HOUT := by
        rw [writeHash_getReg, hregsPre .x7 (by decide), hu7]
      obtain ⟨vNext, hstPost, hvN_pc, hvN_14, hvN_15, hvN_16, hvN_29, hvN_30, hregsPost, hmemPost⟩ :=
        rcBlkPostHash_spec hsubPost (writeHash uPre a) hvpc hv7
      have hwWords := writeHash_getMem_words uPre a
      rw [huPre_x12] at hwWords
      have hrem_eq : (writeHash uPre a).getReg .x30 + 0xffffffffffffffff#64 = BitVec.ofNat 64 rem' := by
        rw [writeHash_getReg, hregsPre .x30 (by decide), hu30]
        exact bv_ofNat_add_neg1 (by omega)
      have hpc_eq : vNext.pc = (if rem' = 0 then base + BitVec.ofNat 64 (4 * 31) else base + 0x34#64) := by
        rw [hvN_pc, hrem_eq]
        cases rem' with
        | zero => simp
        | succ rem'' =>
          have hne : BitVec.ofNat 64 (rem'' + 1) ≠ 0#64 := by
            intro h; have := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem'' + 1 < 2 ^ 64)] at this; simp at this
          simp [hne]
      have hHbuf_keep : ∀ off : Word, off ∈ ([8#64, 32#64, 40#64, 48#64, 56#64] : List Word) →
          vNext.getMem (ADDR_HBUF + off) = u.getMem (ADDR_HBUF + off) := by
        intro off hoff
        rw [hmemPost (ADDR_HBUF + off)]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl | rfl | rfl <;>
          (rw [writeHash_getMem_ne uPre a _ (by rw [huPre_x12]; decide) (by rw [huPre_x12]; decide)
             (by rw [huPre_x12]; decide) (by rw [huPre_x12]; decide)]
           exact huPre_mem_ne _ (by decide) (by decide) (by decide))
      refine (SimRun.of_steps_val a hstPost).conseq le_rfl ?_
      rintro t _ c₂ ⟨rfl, ha', rfl⟩ _
      refine ⟨ha', hpc_eq,
        by rw [hregsPost .x6 (by decide), writeHash_getReg, hregsPre .x6 (by decide), hu6],
        by rw [hregsPost .x7 (by decide), hv7],
        by rw [hregsPost .x11 (by decide), writeHash_getReg, hregsPre .x11 (by decide), hu11],
        by rw [hregsPost .x28 (by decide), writeHash_getReg, hregsPre .x28 (by decide), hu28],
        by rw [hvN_29, writeHash_getReg, hregsPre .x29 (by decide), hu29]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat],
        by rw [hvN_30, hrem_eq],
        by rw [hvN_14, hwWords.1, nodeLo0_ansNode],
        by rw [hvN_15, hwWords.2.1, nodeLo1_ansNode],
        by rw [hvN_16, hwWords.2.2.1, nodeHiBit_eq_and1],
        by rw [hHbuf_keep 8#64 (by simp), hm8],
        by rw [hHbuf_keep 32#64 (by simp), hm32],
        by rw [hHbuf_keep 40#64 (by simp), hm40],
        by rw [hHbuf_keep 48#64 (by simp), hm48],
        by rw [hHbuf_keep 56#64 (by simp), hm56],
        (hregsPre.trans (writeHash_regsPreserved [] uPre a) (fun _ h => h) (by simp)).trans
          hregsPost (by decide) (by decide),
        ?_, rfl⟩
      intro addr haddr
      have h1 := haddr (0x1000, 0x1040) (by simp [runChainMem])
      have h2 := haddr (0x1200, 0x1220) (by simp [runChainMem])
      rw [hmemPost addr, writeHash_getMem_ne uPre a addr
        (by rw [huPre_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
        (by rw [huPre_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
        (by rw [huPre_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
        (by rw [huPre_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)]
      exact huPre_mem_ne addr
        (by intro h; rw [h] at h1; simp [ADDR_HBUF] at h1)
        (by intro h; rw [h] at h1; simp [ADDR_HBUF] at h1)
        (by intro h; rw [h] at h1; simp [ADDR_HBUF] at h1))).conseq (m₂ := 18) (by omega) ?_
  rintro uNext a cost ⟨uHash, a0, c₁, c₂, ⟨cHash, ⟨rfl, rfl⟩, _, rfl⟩, _,
    ⟨rfl, hpcN, h6, h7, h11, h28, h29, h30, h14, h15, h16, hm8', hm32', hm40', hm48', hm56', hregs, hmem, rfl⟩, _, rfl⟩ _
  exact ⟨hpcN, h6, h7, h11, h28, h29, h30, h14, h15, h16, hm8', hm32', hm40', hm48', hm56', hregs, hmem,
    by simp [ExecCost.add, wireCircuit, mkQuery_blocks, ORACLE_QUERY_RISCV_CYCLES]⟩

private theorem runChain_loop {image : Image} {base : Word}
    (hcode : CodeAt image base runChainCode)
    (hsubPre : CodeAt image (base + 0x34#64) rcBlkPreHash)
    (hsubPost : CodeAt image (base + 0x60#64) rcBlkPostHash)
    (hecall_code : runChainCode[23]? = some 0x00000073#32)
    (kind layer word1 idx1 idx2 : Nat)
    (hk : kind < 16) (hl : layer < 16) (hi1 : idx1 < 4096) (hi2 : idx2 < 32) :
    ∀ (rem : Nat) (curStep : Nat) (curNd : Node) (u : MachineState),
      1 ≤ rem → curStep + rem ≤ 128 →
      u.pc = base + 0x34#64 →
      u.getReg .x6 = ADDR_HBUF →
      u.getReg .x7 = ADDR_HOUT →
      u.getReg .x11 = 64#64 →
      u.getReg .x28 = packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0 →
      u.getReg .x29 = BitVec.ofNat 64 curStep →
      u.getReg .x30 = BitVec.ofNat 64 rem →
      u.getReg .x14 = nodeLo0 curNd →
      u.getReg .x15 = nodeLo1 curNd →
      u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit curNd) →
      u.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 →
      u.getMem (ADDR_HBUF + 32#64) = 0#64 →
      u.getMem (ADDR_HBUF + 40#64) = 0#64 →
      u.getMem (ADDR_HBUF + 48#64) = 0#64 →
      u.getMem (ADDR_HBUF + 56#64) = 0#64 →
      SimRun image u (chainWireM kind layer word1 idx1 idx2 curStep rem curNd) (18 * rem)
        (fun t res cost =>
          t.pc = base + BitVec.ofNat 64 (4 * 31) ∧
          t.getReg .x14 = nodeLo0 res ∧
          t.getReg .x15 = nodeLo1 res ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved runChainClob u t ∧
          MemEqOutside runChainMem u t ∧
          cost = ⟨18 * rem, 147 * rem, rem, rem⟩) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro curStep curNd u _ hcs hupc hu6 hu7 hu11 hu28 hu29 hu30 hu14 hu15 hu16
      hm8 hm32 hm40 hm48 hm56
    have hiter := runChain_iter hcode hsubPre hsubPost hecall_code kind layer word1 idx1 idx2
      curStep rem' curNd hk hl hi1 hi2 hcs u hupc hu6 hu7 hu11 hu28 hu29 hu30 hu14 hu15 hu16
      hm8 hm32 hm40 hm48 hm56
    unfold chainWireM
    cases rem' with
    | zero =>
      simp only [chainWireM]
      refine (SimRun.bind
        (ideal₂ := fun a => pure (ansNode a))
        (m₂ := 0)
        (P₂ := fun uNext a _ t res c₂ => t = uNext ∧ res = ansNode a ∧ c₂ = ⟨0, 0, 0, 0⟩)
        hiter (fun uNext a _ _ _ => SimRun.of_steps_val (ansNode a) (Steps.refl uNext))).conseq
        (m₂ := 18 * 1) (by omega) ?_
      rintro t res cost ⟨uNext, a, c₁, c₂, ⟨hpcN, _, _, _, _, _, _, h14, h15, h16, _, _, _, _, _, hregs, hmem, rfl⟩,
        _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
      exact ⟨by simpa using hpcN, h14, h15, h16, hregs, hmem, rfl⟩
    | succ rem'' =>
      have hcomb := SimRun.bind
        (ideal₂ := fun a => chainWireM kind layer word1 idx1 idx2 (curStep + 1) (rem'' + 1) (ansNode a))
        (m₂ := 18 * (rem'' + 1))
        (P₂ := fun uNext _ _ t res c₂ =>
          t.pc = base + BitVec.ofNat 64 (4 * 31) ∧
          t.getReg .x14 = nodeLo0 res ∧
          t.getReg .x15 = nodeLo1 res ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved runChainClob uNext t ∧
          MemEqOutside runChainMem uNext t ∧
          c₂ = ⟨18 * (rem'' + 1), 147 * (rem'' + 1), rem'' + 1, rem'' + 1⟩)
        hiter (fun uNext a _ hpost _ => by
          rcases hpost with ⟨hpcN, h6, h7, h11, h28, h29, h30, h14, h15, h16,
            hm8', hm32', hm40', hm48', hm56', _, _, _⟩
          have hpc' : uNext.pc = base + 0x34#64 := by simpa using hpcN
          exact ih (curStep + 1) (ansNode a) uNext (by omega) (by omega) hpc'
            h6 h7 h11 h28 h29 h30 h14 h15 h16 hm8' hm32' hm40' hm48' hm56')
      refine hcomb.conseq (m₂ := 18 * (rem'' + 1 + 1)) (by omega) ?_
      rintro t res cost ⟨uNext, a, c₁, c₂, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hregs1, hmem1, rfl⟩,
        _, ⟨htpc, h14, h15, h16, hregs2, hmem2, rfl⟩, _, rfl⟩ _
      refine ⟨htpc, h14, h15, h16, hregs1.trans hregs2 (fun _ h => h) (fun _ h => h),
        hmem1.trans hmem2, ?_⟩
      simp only [ExecCost.add]; congr 1 <;> omega

theorem runChain_spec {image : Image} {base : Word}
    (hcode : CodeAt image base runChainCode)
    (kind layer word1 idx1 idx2 start n : Nat) (nd : Node)
    (hk : kind < 16) (hl : layer < 16) (hi1 : idx1 < 4096) (hi2 : idx2 < 32)
    (hsteps : start + n ≤ 128)
    (s : MachineState) (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 start)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 n)
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) :
    SimRun image s (chainWireM kind layer word1 idx1 idx2 start n nd) (14 + 18 * n)
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res ∧
        t.getReg .x15 = nodeLo1 res ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved runChainClob s t ∧
        MemEqOutside runChainMem s t ∧
        cost = if n = 0 then ⟨2, 2, 0, 0⟩ else ⟨14 + 18 * n, 14 + 147 * n, n, n⟩) := by
  have hret_code : runChainCode[31]? = some 0x00008067#32 := rfl
  have hecall_code : runChainCode[23]? = some 0x00000073#32 := rfl
  have hsub0 : CodeAt image base rcBlk0 := by
    have := CodeAt.sub hcode 0 1 (by decide)
    simpa [rcBlk0] using this
  have hsubSetup : CodeAt image (base + 4#64) rcBlkSetup := CodeAt.sub hcode 1 12 (by decide)
  have hsubPre : CodeAt image (base + 0x34#64) rcBlkPreHash := CodeAt.sub hcode 13 10 (by decide)
  have hsubPost : CodeAt image (base + 0x60#64) rcBlkPostHash := CodeAt.sub hcode 24 7 (by decide)
  obtain ⟨s1, hst0, hpc1, hregs0, hmem0⟩ := rcBlk0_spec hsub0 s hpc
  cases n with
  | zero =>
    simp only [chainWireM]
    have hpc0 : s1.pc = base + BitVec.ofNat 64 (4 * 31) := by simpa [ha3] using hpc1
    have hstRet := Steps.of_ret hcode 31 hret_code s1 hpc0
    have htot : Steps image s 2 2 (s1.setPC (s1.getReg .x1 &&& ~~~1#64)) :=
      Steps.of_eq (hst0.trans hstRet) (by rfl) (by rfl)
    refine (SimRun.of_steps_val nd htot).conseq (m₂ := 14 + 18 * 0) (by omega) ?_
    rintro t _ cost ⟨rfl, rfl, rfl⟩ _
    have hregs_fin : RegsPreserved [] s (s1.setPC (s1.getReg .x1 &&& ~~~1#64)) :=
      hregs0.trans (setPC_regsPreserved [] s1 _) (fun _ h => h) (fun _ h => h)
    refine ⟨?_, ?_, ?_, ?_, hregs_fin.mono (by simp), ?_, rfl⟩
    · change s1.getReg .x1 &&& ~~~1#64 = _; rw [hregs0 .x1 (by simp)]
    · rw [hregs_fin .x14 (by simp), ha4]
    · rw [hregs_fin .x15 (by simp), ha5]
    · rw [hregs_fin .x16 (by simp), ha6]
    · intro a _; rw [MachineState.getMem_setPC, hmem0 a]
  | succ m =>
    have hm1_ne : BitVec.ofNat 64 (m + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m + 1 < 2 ^ 64)] at this
      simp at this
    have hpc0 : s1.pc = base + 4#64 := by simpa [ha3, hm1_ne] using hpc1
    obtain ⟨sLoop, hstSetup, hpcLoop, h6, h7, h11, h28, h29, h30, h14, h15, h16,
      hm8, hm32, hm40, hm48, hm56, hregsSetup, hmemSetup⟩ := rcBlkSetup_spec hsubSetup s1 hpc0
    have hInitSteps : Steps image s 13 13 sLoop :=
      Steps.of_eq (hst0.trans hstSetup) (by rfl) (by rfl)
    have hregs_init : RegsPreserved runChainClob s sLoop :=
      hregs0.trans hregsSetup (by simp) (fun _ h => h)
    have hmem_init : MemEqOutside runChainMem s sLoop :=
      fun addr haddr => (hmemSetup addr haddr).trans (hmem0 addr)
    have hloop_call := runChain_loop hcode hsubPre hsubPost hecall_code kind layer word1 idx1 idx2
      hk hl hi1 hi2 (m + 1) start nd sLoop (by omega) hsteps hpcLoop
      h6 h7 h11
      (by rw [h28, hregs0 .x10 (by simp), ha0])
      (by rw [h29, hregs0 .x12 (by simp), ha2])
      (by rw [h30, hregs0 .x13 (by simp), ha3])
      (by rw [h14, hregs0 .x14 (by simp), ha4])
      (by rw [h15, hregs0 .x15 (by simp), ha5])
      (by rw [h16, hregs0 .x16 (by simp), ha6])
      (by rw [hm8, hregs0 .x11 (by simp), ha1])
      hm32 hm40 hm48 hm56
    have hInitLoop := SimRun.steps_then hInitSteps hloop_call
    have hFinal := SimRun.then_steps hInitLoop (fun t res cost ⟨c', ⟨htpc, _⟩, _, _⟩ _ =>
      Steps.of_ret hcode 31 hret_code t htpc)
    refine hFinal.conseq (m₂ := 14 + 18 * (m + 1)) (by omega) ?_
    rintro u res cost ⟨t, c₁, ⟨c', ⟨htpc, h14', h15', h16', hregs_l, hmem_l, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
    have hra : t.getReg .x1 = s.getReg .x1 := (hregs_init.trans hregs_l (fun _ h => h) (fun _ h => h)) .x1 (by decide)
    refine ⟨by rw [hra]; rfl, by simpa using h14', by simpa using h15', by simpa using h16', ?_, ?_, ?_⟩
    · intro r hr
      rw [MachineState.getReg_setPC]
      exact (hregs_init.trans hregs_l (fun _ h => h) (fun _ h => h)) r hr
    · intro a ha
      rw [MachineState.getMem_setPC]
      exact (hmem_init.trans hmem_l) a ha
    · simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, ExecCost.add]
      congr 1 <;> omega

/-! ### 4.2 `write_sig_node` (`16` insns, `OFF_HI = 2960`, shared across `keygen` and `sign`) -/

private def wsnBlk0 : List (BitVec 32) := (writeSigNodeCode.drop 0).take 5
private def wsnBlk1 : List (BitVec 32) := (writeSigNodeCode.drop 5).take 4
private def wsnBlk2 : List (BitVec 32) := (writeSigNodeCode.drop 10).take 4

shrincs_block wsnSym0 := symRun {} wsnBlk0 0x1000#64 16
shrincs_block wsnSym1 := symRun {} wsnBlk1 0x1000#64 16
shrincs_block wsnSym2 := symRun {} wsnBlk2 0x1000#64 16

private theorem wsnIndep0 : allPcIndep wsnBlk0 = true := rfl
private theorem wsnIndep1 : allPcIndep wsnBlk1 = true := rfl
private theorem wsnIndep2 : allPcIndep wsnBlk2 = true := rfl

/-- Registers clobbered by `write_sig_node`. -/
def writeSigNodeClob : List Reg := [.x5, .x6, .x7, .x28]

private theorem wsnPres0 : regFilePreserved [.x5] wsnSym0.res.st.regs = true := rfl
private theorem wsnPres1 : regFilePreserved [.x5, .x6] wsnSym1.res.st.regs = true := rfl
private theorem wsnPres2 : regFilePreserved [.x6, .x7, .x28] wsnSym2.res.st.regs = true := rfl
private theorem wsnMemNil1 : wsnSym1.res.st.mem = [] := rfl
private theorem wsnMemNil2 : wsnSym2.res.st.mem = [] := rfl

private theorem decode_lbu_x7_x5_0 :
    decodeInstruction 0x0002c383#32 = some (.base (.LBU .x7 .x5 0#12)) := rfl

private theorem decode_sb_x5_x7_0 :
    decodeInstruction 0x00728023#32 = some (.base (.SB .x5 .x7 0#12)) := rfl

private theorem wsnBlk0_spec {image : Image} {base : Word}
    (hsub : CodeAt image base wsnBlk0) (idx : Nat) (hidx : idx < TOTAL_NODES)
    (s : MachineState) (hpc : s.pc = base) (ha0 : s.getReg .x10 = BitVec.ofNat 64 idx) :
    ∃ t : MachineState,
      Steps image s 5 5 t ∧
      t.pc = (if s.getReg .x16 = 0#64 then base + BitVec.ofNat 64 (4 * 15) else base + BitVec.ofNat 64 (4 * 5)) ∧
      RegsPreserved [.x5] s t ∧
      t.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx)) = s.getReg .x14 ∧
      t.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx + 8)) = s.getReg .x15 ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx) →
        a ≠ BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx + 8) → t.getMem a = s.getMem a) := by
  have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
  have haddr0 : BitVec.ofNat 64 idx <<< 4 + 96#64 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx) := by
    rw [bv_ofNat_shl, show (96#64 : Word) = BitVec.ofNat 64 96 by rfl, bv_ofNat_add]
    congr 1; simp [LAYOUT_SIG, OFF_NODES]; omega
  have haddr8 : BitVec.ofNat 64 idx <<< 4 + 104#64 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx + 8) := by
    rw [bv_ofNat_shl, show (104#64 : Word) = BitVec.ofNat 64 104 by rfl, bv_ofNat_add]
    congr 1; simp [LAYOUT_SIG, OFF_NODES]; omega
  have hobl : wsnSym0.res.obligs s := by
    simp only [Result.obligs, wsnSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      ha0, hsh4, haddr0, haddr8]
    have h1 : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx)).toNat = LAYOUT_SIG + OFF_NODES + 16 * idx := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega
    have h2 : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx + 8)).toNat = LAYOUT_SIG + OFF_NODES + 16 * idx + 8 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega
    refine ⟨accessValid_of_nat _ 8 (by rw [h2]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES, MEMORY_BYTES] at *; omega)
              (by rw [h2]; simp [LAYOUT_SIG, OFF_NODES]; omega),
            accessValid_of_nat _ 8 (by rw [h1]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES, MEMORY_BYTES] at *; omega)
              (by rw [h1]; simp [LAYOUT_SIG, OFF_NODES]; omega)⟩
  have hst := symRun_reloc wsnSym0 wsnIndep0 hsub s hpc hobl
  refine ⟨_, hst, ?_, SymState.regsPreserved wsnPres0 s _, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, wsnSym0.res, E.eval, CmpOp.eval]
    by_cases h0 : s.getReg .x16 = 0#64
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base 0x3c#64
    · have hbeq : (s.getReg .x16 == 0#64) = false := beq_false_of_ne h0
      simp only [h0, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base 0x14#64
  · simp only [SymState.toState_getMem, wsnSym0.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ha0, hsh4, haddr0, haddr8]
    have hne : BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx) ≠
        BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx + 8) := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega),
          Nat.mod_eq_of_lt (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)] at this
      omega
    simp [hne]
  · simp only [SymState.toState_getMem, wsnSym0.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ha0, hsh4, haddr8, ↓reduceIte]
  · intro a hne0 hne8
    simp only [SymState.toState_getMem, wsnSym0.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ha0, hsh4, haddr0, haddr8]
    simp [hne0, hne8]

private theorem wsnBlk1_spec {image : Image} {base : Word}
    (hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) wsnBlk1) (idx : Nat) (hidx : idx < TOTAL_NODES)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 5))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 idx) :
    ∃ t : MachineState,
      Steps image s 4 4 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 9) ∧
      t.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8) ∧
      RegsPreserved [.x5, .x6] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have hst := symRun_reloc wsnSym1 wsnIndep1 hsub s hpc trivial
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved wsnPres1 s _, SymState.memEq_of_nil wsnMemNil1 s _⟩
  · simp only [SymState.toState_pc, wsnSym1.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 5)) 0x10#64
  · simp only [SymState.toState_getReg, wsnSym1.res, RegFile.get, E.eval, BinOp.eval, ha0, hsh3]
    rw [bv_ofNat_shr (by simp [TOTAL_NODES] at *; omega),
        show (0xbe0#64 : Word) = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI) by decide,
        bv_ofNat_add, Nat.add_comm]
    rfl

private theorem wsnBlk2_spec {image : Image} {base : Word}
    (hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) wsnBlk2) (idx : Nat)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 10))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 idx) :
    ∃ t : MachineState,
      Steps image s 4 4 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 14) ∧
      t.getReg .x7 = (s.getReg .x7 ||| (1#64 <<< (idx % 8))) ∧
      RegsPreserved [.x6, .x7, .x28] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst := symRun_reloc wsnSym2 wsnIndep2 hsub s hpc trivial
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved wsnPres2 s _, SymState.memEq_of_nil wsnMemNil2 s _⟩
  · simp only [SymState.toState_pc, wsnSym2.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 10)) 0x10#64
  · simp only [SymState.toState_getReg, wsnSym2.res, RegFile.get, E.eval, BinOp.eval, ha0]
    have hmod : ((BitVec.ofNat 64 idx &&& 7#64).toNat % 64) = idx % 8 := by
      have hand : (BitVec.ofNat 64 idx &&& 7#64).toNat = idx % 8 := by
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (7#64 : Word).toNat = 2 ^ 3 - 1 by decide,
            Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_mod_of_dvd idx (Nat.pow_dvd_pow 2 (by decide))
      rw [hand, Nat.mod_eq_of_lt (by omega : idx % 8 < 64)]
    rw [hmod]

private theorem truncate8_or_bit (b : BitVec 8) (bit : Nat) (hbit : bit < 8) (k : Nat) (hk : k < 8) :
    ((b.zeroExtend 64 ||| (1#64 <<< bit)).truncate 8).getLsbD k = (b.getLsbD k || decide (k = bit)) := by
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, hk, show k < 64 by omega, decide_true, Bool.true_and]
  by_cases hkb : k = bit
  · subst hkb; simp
  · by_cases hlt : k < bit
    · simp [hlt, hkb]
    · simp [hlt, hkb, show k - bit ≠ 0 by omega]

theorem writeSigNode_spec {image : Image} {base : Word}
    (hcode : CodeAt image base writeSigNodeCode)
    (idx : Nat) (hidx : idx < TOTAL_NODES) (nd : Node)
    (s : MachineState) (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 idx)
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) :
    ∃ t : MachineState,
      Steps image s (if nodeHi nd then 16 else 6) (if nodeHi nd then 16 else 6) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved writeSigNodeClob s t ∧
      t.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx)) = nodeLo0 nd ∧
      t.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx + 8)) = nodeLo1 nd ∧
      (∀ k < 8, (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD k =
        if k = idx % 8 then (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD k || nodeHi nd
        else (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD k) ∧
      (∀ a : Word,
        (a.toNat < LAYOUT_SIG + OFF_NODES + 16 * idx ∨ LAYOUT_SIG + OFF_NODES + 16 * idx + 16 ≤ a.toNat) →
        a ≠ BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8) →
        t.getByte a = s.getByte a) := by
  have hret_code : writeSigNodeCode[15]? = some 0x00008067#32 := rfl
  have hlbu_code : writeSigNodeCode[9]? = some 0x0002c383#32 := rfl
  have hsb_code : writeSigNodeCode[14]? = some 0x00728023#32 := rfl
  have hsub0 : CodeAt image base wsnBlk0 := by simpa [wsnBlk0] using CodeAt.sub hcode 0 5 (by decide)
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) wsnBlk1 := CodeAt.sub hcode 5 4 (by decide)
  have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) wsnBlk2 := CodeAt.sub hcode 10 4 (by decide)
  obtain ⟨s1, hst0, hpc1, hregs0, hm0, hm8, hmne0⟩ := wsnBlk0_spec hsub0 idx hidx s hpc ha0
  have hs1_byte : ∀ a : Word,
      (a.toNat < LAYOUT_SIG + OFF_NODES + 16 * idx ∨ LAYOUT_SIG + OFF_NODES + 16 * idx + 16 ≤ a.toNat) →
      s1.getByte a = s.getByte a := by
    intro a ha
    have hmod8 := Nat.mod_lt a.toNat (by decide : 0 < 8)
    have hlt0 : LAYOUT_SIG + OFF_NODES + 16 * idx < 2 ^ 64 := by
      simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega
    have hlt8 : LAYOUT_SIG + OFF_NODES + 16 * idx + 8 < 2 ^ 64 := by
      simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega
    unfold MachineState.getByte
    rw [hmne0 (alignToDword a)]
    · intro heq; have := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt0] at this
      simp [LAYOUT_SIG, OFF_NODES] at ha this; omega
    · intro heq; have := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt8] at this
      simp [LAYOUT_SIG, OFF_NODES] at ha this; omega
  have hhi_out : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)).toNat < LAYOUT_SIG + OFF_NODES + 16 * idx ∨
      LAYOUT_SIG + OFF_NODES + 16 * idx + 16 ≤ (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)).toNat := by
    right; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega)]
    simp [LAYOUT_SIG, OFF_NODES, OFF_HI, TOTAL_NODES] at *; omega
  cases hhi : nodeHi nd with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ha6_0 : s.getReg .x16 = 0#64 := by rw [ha6, nodeHiBit, hhi]; rfl
    have hpc1' : s1.pc = base + BitVec.ofNat 64 (4 * 15) := by simpa [ha6_0] using hpc1
    have hstRet := Steps.of_ret hcode 15 hret_code s1 hpc1'
    refine ⟨_, Steps.of_eq (hst0.trans hstRet) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change s1.getReg .x1 &&& ~~~1#64 = _; rw [hregs0 .x1 (by decide)]
    · exact (hregs0.trans (setPC_regsPreserved [] s1 _) (by decide) (by simp))
    · rw [MachineState.getMem_setPC, hm0, ha4]
    · rw [MachineState.getMem_setPC, hm8, ha5]
    · intro k _
      have hb := hs1_byte _ hhi_out
      have hget : (s1.setPC (s1.getReg .x1 &&& ~~~1#64)).getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)) =
          s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)) := by
        unfold MachineState.getByte; rw [MachineState.getMem_setPC]; exact hb
      rw [hget]; split_ifs <;> simp
    · intro a ha _
      unfold MachineState.getByte; rw [MachineState.getMem_setPC]; exact hs1_byte a ha
  | true =>
    simp only [↓reduceIte]
    have ha6_1 : s.getReg .x16 ≠ 0#64 := by rw [ha6, nodeHiBit, hhi]; decide
    have hpc1' : s1.pc = base + BitVec.ofNat 64 (4 * 5) := by simpa [ha6_1] using hpc1
    have hs1_a0 : s1.getReg .x10 = BitVec.ofNat 64 idx := by rw [hregs0 .x10 (by decide), ha0]
    obtain ⟨s2, hst1, hpc2, hs2_x5, hregs1, hmem1⟩ := wsnBlk1_spec hsub1 idx hidx s1 hpc1' hs1_a0
    have hflbu : fetch image s2 = some (.base (.LBU .x7 .x5 0#12)) := by
      rw [CodeAt.fetch_at hcode 9 _ hlbu_code s2 hpc2, decode_lbu_x7_x5_0]
    have haddr_hi : s2.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8) := by
      rw [hs2_x5]; simp [signExtend12]
    have hv_hi : accessValid (s2.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [haddr_hi]
      exact accessValid_of_nat _ 1 (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega)]
        simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES, MEMORY_BYTES] at *; omega) (by omega)
    have hstLbu := Steps.of_lbu hflbu hv_hi
    set s3 := (s2.setReg .x7 ((s2.getByte (s2.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s2.pc + 4#64)
    have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 10) := by
      change s2.pc + 4#64 = _; rw [hpc2, BitVec.add_assoc]; rfl
    have hs3_a0 : s3.getReg .x10 = BitVec.ofNat 64 idx := by
      dsimp only [s3]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s2 .x7 .x10 _ (by decide),
        hregs1 .x10 (by decide), hs1_a0]
    have hs3_x5 : s3.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8) := by
      dsimp only [s3]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s2 .x7 .x5 _ (by decide), hs2_x5]
    have hs3_x7 : s3.getReg .x7 = (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).zeroExtend 64 := by
      dsimp only [s3]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr_hi]
      have hget2 : s2.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)) =
          s1.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)) := by
        unfold MachineState.getByte; rw [hmem1]
      rw [hget2, hs1_byte _ hhi_out]
    obtain ⟨s4, hst2, hpc4, hs4_x7, hregs2, hmem2⟩ := wsnBlk2_spec hsub2 idx s3 hpc3 hs3_a0
    have hs4_x5 : s4.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8) := by
      rw [hregs2 .x5 (by decide), hs3_x5]
    have hfsb : fetch image s4 = some (.base (.SB .x5 .x7 0#12)) := by
      rw [CodeAt.fetch_at hcode 14 _ hsb_code s4 hpc4, decode_sb_x5_x7_0]
    have haddr_hi4 : s4.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8) := by
      rw [hs4_x5]; simp [signExtend12]
    have hv_hi4 : accessValid (s4.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [haddr_hi4]; simpa [haddr_hi] using hv_hi
    have hstSb := Steps.of_sb hfsb hv_hi4
    set s5 := (s4.setByte (s4.getReg .x5 + signExtend12 0#12) ((s4.getReg .x7).truncate 8)).setPC (s4.pc + 4#64)
    have hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 15) := by
      change s4.pc + 4#64 = _; rw [hpc4, BitVec.add_assoc]; rfl
    have hstRet := Steps.of_ret hcode 15 hret_code s5 hpc5
    have hsteps_all : Steps image s 16 16 (s5.setPC (s5.getReg .x1 &&& ~~~1#64)) :=
      Steps.of_eq (((((hst0.trans hst1).trans hstLbu).trans hst2).trans hstSb).trans hstRet) rfl rfl
    have hregs3 : RegsPreserved writeSigNodeClob s2 s3 :=
      (setReg_regsPreserved (by decide) s2 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have hregs5 : RegsPreserved writeSigNodeClob s4 s5 :=
      (setByte_regsPreserved writeSigNodeClob s4 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have hregs_s5 : RegsPreserved writeSigNodeClob s s5 :=
      (((hregs0.trans hregs1 (by decide) (by decide)).trans hregs3 (fun _ h => h) (fun _ h => h)).trans
        hregs2 (fun _ h => h) (by decide)).trans hregs5 (fun _ h => h) (fun _ h => h)
    have hmem_s4 : ∀ a, s4.getMem a = s1.getMem a := fun a => by
      rw [hmem2 a]
      have hs3m : s3.getMem a = s2.getMem a := by
        dsimp only [s3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
      rw [hs3m, hmem1 a]
    refine ⟨_, hsteps_all, ?_, hregs_s5.trans (setPC_regsPreserved [] s5 _) (fun _ h => h) (by simp), ?_, ?_, ?_, ?_⟩
    · change s5.getReg .x1 &&& ~~~1#64 = _; rw [hregs_s5 .x1 (by decide)]
    · rw [MachineState.getMem_setPC]
      change (s4.setByte _ _).getMem _ = _
      rw [getMem_setByte_ne, hmem_s4, hm0, ha4]
      rw [haddr_hi4]; intro heq; have := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega),
          Nat.mod_eq_of_lt (by simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega)] at this
      simp [LAYOUT_SIG, OFF_NODES, OFF_HI, TOTAL_NODES] at *; omega
    · rw [MachineState.getMem_setPC]
      change (s4.setByte _ _).getMem _ = _
      rw [getMem_setByte_ne, hmem_s4, hm8, ha5]
      rw [haddr_hi4]; intro heq; have := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega),
          Nat.mod_eq_of_lt (by simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega)] at this
      simp [LAYOUT_SIG, OFF_NODES, OFF_HI, TOTAL_NODES] at *; omega
    · intro k hk
      have hget : (s5.setPC (s5.getReg .x1 &&& ~~~1#64)).getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)) =
          (s4.getReg .x7).truncate 8 := by
        have h1 : (s5.setPC (s5.getReg .x1 &&& ~~~1#64)).getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)) =
            (s4.setByte (s4.getReg .x5 + signExtend12 0#12) ((s4.getReg .x7).truncate 8)).getByte
              (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)) := by
          unfold MachineState.getByte
          simp only [s5, MachineState.getMem_setPC]
        rw [h1, haddr_hi4, getByte_setByte_eq]
      rw [hget, hs4_x7, hs3_x7, truncate8_or_bit _ (idx % 8) (Nat.mod_lt _ (by decide)) k hk]
      split_ifs with heq <;> simp [heq]
    · intro a ha hne
      have hget : (s5.setPC (s5.getReg .x1 &&& ~~~1#64)).getByte a = s4.getByte a := by
        have h1 : (s5.setPC (s5.getReg .x1 &&& ~~~1#64)).getByte a =
            (s4.setByte (s4.getReg .x5 + signExtend12 0#12) ((s4.getReg .x7).truncate 8)).getByte a := by
          unfold MachineState.getByte
          simp only [s5, MachineState.getMem_setPC]
        rw [h1, haddr_hi4, getByte_setByte_ne _ _ _ _ hne]
      rw [hget]
      have hget4 : s4.getByte a = s1.getByte a := by unfold MachineState.getByte; rw [hmem_s4]
      rw [hget4, hs1_byte a ha]

/-! ### 4.3 `read_sig_node` (`13` insns, `OFF_HI = 2960`, in `verify`) -/

private def rsnBlk0 : List (BitVec 32) := (readSigNodeCode.drop 0).take 8
private def rsnBlk1 : List (BitVec 32) := (readSigNodeCode.drop 9).take 3

set_option maxRecDepth 4000 in
shrincs_block rsnSym0 := symRun {} rsnBlk0 0x1000#64 16
set_option maxRecDepth 4000 in
shrincs_block rsnSym1 := symRun {} rsnBlk1 0x1000#64 16

set_option maxRecDepth 4000 in
private theorem rsnIndep0 : allPcIndep rsnBlk0 = true := rfl
set_option maxRecDepth 4000 in
private theorem rsnIndep1 : allPcIndep rsnBlk1 = true := rfl

/-- Registers clobbered by `read_sig_node`. -/
def readSigNodeClob : List Reg := [.x5, .x6, .x7, .x14, .x15, .x16]

private theorem rsnPres0 : regFilePreserved [.x5, .x6, .x14, .x15] rsnSym0.res.st.regs = true := rfl
private theorem rsnPres1 : regFilePreserved [.x6, .x16] rsnSym1.res.st.regs = true := rfl
private theorem rsnMemNil0 : rsnSym0.res.st.mem = [] := rfl
private theorem rsnMemNil1 : rsnSym1.res.st.mem = [] := rfl

private theorem rsnBlk0_spec {image : Image} {base : Word}
    (hsub : CodeAt image base rsnBlk0) (idx : Nat) (hidx : idx < TOTAL_NODES)
    (s : MachineState) (hpc : s.pc = base) (ha0 : s.getReg .x10 = BitVec.ofNat 64 idx) :
    ∃ t : MachineState,
      Steps image s 8 8 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 8) ∧
      t.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8) ∧
      t.getReg .x14 = s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx)) ∧
      t.getReg .x15 = s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx + 8)) ∧
      RegsPreserved [.x5, .x6, .x14, .x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
  have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have haddr0 : BitVec.ofNat 64 idx <<< 4 + 96#64 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx) := by
    rw [bv_ofNat_shl, show (96#64 : Word) = BitVec.ofNat 64 96 by rfl, bv_ofNat_add]
    congr 1; simp [LAYOUT_SIG, OFF_NODES]; omega
  have haddr8 : BitVec.ofNat 64 idx <<< 4 + 104#64 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx + 8) := by
    rw [bv_ofNat_shl, show (104#64 : Word) = BitVec.ofNat 64 104 by rfl, bv_ofNat_add]
    congr 1; simp [LAYOUT_SIG, OFF_NODES]; omega
  have hobl : rsnSym0.res.obligs s := by
    simp only [Result.obligs, rsnSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      ha0, hsh4, haddr0, haddr8]
    have h1 : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx)).toNat = LAYOUT_SIG + OFF_NODES + 16 * idx := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega
    have h2 : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx + 8)).toNat = LAYOUT_SIG + OFF_NODES + 16 * idx + 8 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega
    refine ⟨accessValid_of_nat _ 8 (by rw [h2]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES, MEMORY_BYTES] at *; omega)
              (by rw [h2]; simp [LAYOUT_SIG, OFF_NODES]; omega),
            accessValid_of_nat _ 8 (by rw [h1]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES, MEMORY_BYTES] at *; omega)
              (by rw [h1]; simp [LAYOUT_SIG, OFF_NODES]; omega)⟩
  have hst := symRun_reloc rsnSym0 rsnIndep0 hsub s hpc hobl
  refine ⟨_, hst, ?_, ?_, ?_, ?_, SymState.regsPreserved rsnPres0 s _, SymState.memEq_of_nil rsnMemNil0 s _⟩
  · simp only [SymState.toState_pc, rsnSym0.res, E.eval]; exact bv_reloc_pc0 base 0x20#64
  · simp only [SymState.toState_getReg, rsnSym0.res, RegFile.get, E.eval, BinOp.eval, ha0, hsh3]
    rw [bv_ofNat_shr (by simp [TOTAL_NODES] at *; omega),
        show (0xbe0#64 : Word) = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI) by decide,
        bv_ofNat_add, Nat.add_comm]
    rfl
  · simp only [SymState.toState_getReg, rsnSym0.res, RegFile.get, E.eval, BinOp.eval, ha0, hsh4, haddr0]
  · simp only [SymState.toState_getReg, rsnSym0.res, RegFile.get, E.eval, BinOp.eval, ha0, hsh4, haddr8]

private theorem rsnBlk1_spec {image : Image} {base : Word}
    (hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) rsnBlk1) (idx : Nat)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 9))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 idx) :
    ∃ t : MachineState,
      Steps image s 3 3 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 12) ∧
      t.getReg .x16 = ((s.getReg .x7 >>> (idx % 8)) &&& 1#64) ∧
      RegsPreserved [.x6, .x16] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst := symRun_reloc rsnSym1 rsnIndep1 hsub s hpc trivial
  refine ⟨_, hst, ?_, ?_, SymState.regsPreserved rsnPres1 s _, SymState.memEq_of_nil rsnMemNil1 s _⟩
  · simp only [SymState.toState_pc, rsnSym1.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) 0xc#64
  · simp only [SymState.toState_getReg, rsnSym1.res, RegFile.get, E.eval, BinOp.eval, ha0]
    have hmod : ((BitVec.ofNat 64 idx &&& 7#64).toNat % 64) = idx % 8 := by
      have hand : (BitVec.ofNat 64 idx &&& 7#64).toNat = idx % 8 := by
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (7#64 : Word).toNat = 2 ^ 3 - 1 by decide,
            Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_mod_of_dvd idx (Nat.pow_dvd_pow 2 (by decide))
      rw [hand, Nat.mod_eq_of_lt (by omega : idx % 8 < 64)]
    rw [hmod]

private theorem byte_shr_and1_eq (b : BitVec 8) (bit : Nat) (hbit : bit < 8) :
    ((b.zeroExtend 64 >>> bit) &&& 1#64) = BitVec.ofNat 64 (if b.getLsbD bit then 1 else 0) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_one]
  by_cases hi0 : i = 0
  · subst hi0; cases hb : b.getLsbD bit <;> simp [show bit < 64 by omega]
  · cases b.getLsbD bit <;> simp [hi0, hi]

set_option maxRecDepth 4000 in
theorem readSigNode_spec {image : Image} {base : Word}
    (hcode : CodeAt image base readSigNodeCode)
    (idx : Nat) (hidx : idx < TOTAL_NODES)
    (s : MachineState) (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 idx) :
    ∃ t : MachineState,
      Steps image s 13 13 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x14 = s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx)) ∧
      t.getReg .x15 = s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx + 8)) ∧
      t.getReg .x16 = BitVec.ofNat 64 (if (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD (idx % 8) then 1 else 0) ∧
      RegsPreserved readSigNodeClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hret_code : readSigNodeCode[12]? = some 0x00008067#32 := rfl
  have hlbu_code : readSigNodeCode[8]? = some 0x0002c383#32 := rfl
  have hsub0 : CodeAt image base rsnBlk0 := by simpa [rsnBlk0] using CodeAt.sub hcode 0 8 (by decide)
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) rsnBlk1 := CodeAt.sub hcode 9 3 (by decide)
  obtain ⟨s1, hst0, hpc1, hs1_x5, hs1_14, hs1_15, hregs0, hmem0⟩ := rsnBlk0_spec hsub0 idx hidx s hpc ha0
  have hflbu : fetch image s1 = some (.base (.LBU .x7 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcode 8 _ hlbu_code s1 hpc1, decode_lbu_x7_x5_0]
  have haddr_hi : s1.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8) := by
    rw [hs1_x5]; simp [signExtend12]
  have hv_hi : accessValid (s1.getReg .x5 + signExtend12 0#12) 1 = true := by
    rw [haddr_hi]
    exact accessValid_of_nat _ 1 (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega)]
      simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES, MEMORY_BYTES] at *; omega) (by omega)
  have hstLbu := Steps.of_lbu hflbu hv_hi
  set s2 := (s1.setReg .x7 ((s1.getByte (s1.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 9) := by
    change s1.pc + 4#64 = _; rw [hpc1, BitVec.add_assoc]; rfl
  have hs2_a0 : s2.getReg .x10 = BitVec.ofNat 64 idx := by
    dsimp only [s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x7 .x10 _ (by decide),
      hregs0 .x10 (by decide), ha0]
  have hs2_x7 : s2.getReg .x7 = (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).zeroExtend 64 := by
    dsimp only [s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr_hi]
    have hget1 : s1.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)) =
        s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)) := by
      unfold MachineState.getByte; rw [hmem0]
    rw [hget1]
  obtain ⟨s3, hst1, hpc3, hs3_16, hregs1, hmem1⟩ := rsnBlk1_spec hsub1 idx s2 hpc2 hs2_a0
  have hstRet := Steps.of_ret hcode 12 hret_code s3 hpc3
  have hregs2 : RegsPreserved [.x7] s1 s2 :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hregs_s3 : RegsPreserved readSigNodeClob s s3 :=
    (hregs0.trans hregs2 (by decide) (by decide)).trans hregs1 (fun _ h => h) (by decide)
  have hmem_s3 : ∀ a, s3.getMem a = s.getMem a := fun a => by
    rw [hmem1 a]
    have hs2m : s2.getMem a = s1.getMem a := by
      dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    rw [hs2m, hmem0 a]
  refine ⟨_, Steps.of_eq (((hst0.trans hstLbu).trans hst1).trans hstRet) rfl rfl, ?_, ?_, ?_, ?_,
    hregs_s3.trans (setPC_regsPreserved [] s3 _) (fun _ h => h) (by simp),
    fun a => by rw [MachineState.getMem_setPC, hmem_s3 a]⟩
  · change s3.getReg .x1 &&& ~~~1#64 = _; rw [hregs_s3 .x1 (by decide)]
  · rw [MachineState.getReg_setPC, hregs1 .x14 (by decide)]
    dsimp only [s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x7 .x14 _ (by decide), hs1_14]
  · rw [MachineState.getReg_setPC, hregs1 .x15 (by decide)]
    dsimp only [s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x7 .x15 _ (by decide), hs1_15]
  · rw [MachineState.getReg_setPC, hs3_16, hs2_x7]
    exact byte_shr_and1_eq _ (idx % 8) (Nat.mod_lt _ (by decide))

/-- Corollary: `read_sig_node` on a state satisfying `SigNodeAt s idx nd` returns `(nodeLo0 nd, nodeLo1 nd, nodeHiBit nd)`. -/
theorem readSigNode_spec_at {image : Image} {base : Word}
    (hcode : CodeAt image base readSigNodeCode)
    (idx : Nat) (hidx : idx < TOTAL_NODES) (nd : Node)
    (s : MachineState) (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 idx) (hnd : SigNodeAt s idx nd) :
    ∃ t : MachineState,
      Steps image s 13 13 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x14 = nodeLo0 nd ∧
      t.getReg .x15 = nodeLo1 nd ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      RegsPreserved readSigNodeClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨t, hst, hpc', h14, h15, h16, hregs, hmem⟩ := readSigNode_spec hcode idx hidx s hpc ha0
  refine ⟨t, hst, hpc', ?_, ?_, ?_, hregs, hmem⟩
  · rw [h14, hnd.1]
  · rw [h15, hnd.2.1]
  · rw [h16, hnd.2.2]; rfl

end ShrincsGolfCandidate.Bgs4.Machine.Base
