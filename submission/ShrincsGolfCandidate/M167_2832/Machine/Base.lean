import ShrincsGolfCandidate.M167_2832.Machine.RvTactic
import ShrincsGolfCandidate.M167_2832.Machine.Images
import ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
import ShrincsGolfCandidate.M167_2832.Wire
import ShrincsGolfCandidate.M167_2832.Scheme

/-!
# `M167_2832` RV64IM Verification Framework (`Base.lean`)

Provides:
1. `hashCalls`, `AllQueriesBounded`, `ExecCost`, `ExecSim`, and `SimRun` lockstep bisimulation.
2. PC-independent code relocation (`CodeAt`, `pcIndep`, `symRun_reloc`, `pathRun_reloc`,
   `Steps.of_ret`, `Steps.of_jal_ra`, `Steps.of_lbu`, `Steps.of_sb`).
3. BitVec, byte, and `Node` (`chainNodeOf`, `step1NodeOf`, `merkleNodeOf`) arithmetic helpers.
4. Frame predicates (`RegsPreserved`, `MemEqOutside`) and `writeHash` / `readBuffer` /
   `hashInput` ↔ `Wire.mkQuery` / `initialState` loading bridges.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 1: Hash Counting, `AllQueriesBounded`, `ExecCost`, `ExecSim`, `SimRun`
    ============================================================================ -/

/-- Number of oracle queries (calls, regardless of block length) made under deterministic `h`. -/
def hashCalls (h : Hash) : {α : Type} → OracleComp HashSpec α → Nat
  | _, oa => OracleComp.construct (fun _ => 0) (fun q _ k => 1 + k (h q)) oa

@[simp] theorem hashCalls_pure {α : Type} (h : Hash) (a : α) :
    hashCalls h (pure a : OracleComp HashSpec α) = 0 := rfl

@[simp] theorem hashCalls_hQuery (h : Hash) (q : Query) : hashCalls h (hQuery q) = 1 := rfl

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

@[simp] theorem hashCalls_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    hashCalls h (f <$> p) = hashCalls h p := by
  rw [map_eq_bind_pure_comp, hashCalls_bind]; simp

@[simp] theorem compBlocks_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    compBlocks h (f <$> p) = compBlocks h p := by
  rw [map_eq_bind_pure_comp, compBlocks_bind]; simp

/-- Every query along every execution branch fits in `MEMORY_BYTES / 64` blocks. -/
def AllQueriesBounded {α : Type} : OracleComp HashSpec α → Prop :=
  OracleComp.construct (fun _ => True)
    (fun q _ k => q.blocks ≤ MEMORY_BYTES / 64 ∧ ∀ v, k v)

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
      (compBlocks h ideal) (hashCalls h ideal) := by
  induction hsim with
  | pure hab => simpa [compBlocks, hashCalls] using hab
  | @query_bind R' q f g _ ih =>
    have hq := ih (h q)
    simp only [evalWithAnswerFn_bind]
    have hb : compBlocks h (HashSpec.query q >>= g) = q.blocks + compBlocks h (g (h q)) := rfl
    have hc : hashCalls h (HashSpec.query q >>= g) = 1 + hashCalls h (g (h q)) := rfl
    rw [hb, hc]
    exact hq

theorem ExecSim.compBlocks_eq {β : Type} {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (hsim : ExecSim R exec ideal) (h : Hash) :
    compBlocks h exec = compBlocks h ideal := by
  induction hsim with
  | pure _ => rfl
  | @query_bind R' q f g _ ih =>
    change q.blocks + compBlocks h (f (h q)) = q.blocks + compBlocks h (g (h q))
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
    SimRun image s (hQuery q) 1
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
    SECTION 3: BitVec, Byte, and `Node` Arithmetic Helpers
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

theorem rv64_remu_toNat (w d : Word) (hd : d ≠ 0#64) :
    (rv64_remu w d).toNat = w.toNat % d.toNat := by
  unfold rv64_remu
  have hne : (d == 0#64) = false := beq_false_of_ne hd
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_umod]

theorem rv64_divu_toNat (w d : Word) (hd : d ≠ 0#64) :
    (rv64_divu w d).toNat = w.toNat / d.toNat := by
  unfold rv64_divu
  have hne : (d == 0#64) = false := beq_false_of_ne hd
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_udiv]

/-- Helper: split `n % (2^a * 2^b) = n % 2^a + (n / 2^a % 2^b) * 2^a`. -/
private theorem nat_mod_pow_add (n a b : Nat) :
    n % 2 ^ (a + b) = n % 2 ^ a + (n / 2 ^ a % 2 ^ b) * 2 ^ a := by
  rw [pow_add, Nat.mod_mul, Nat.mul_comm]

/-- Generic 121-bit + top-radix (`H ∈ {132, 134}`) node decomposition matching `hout_node_c1`. -/
theorem node_c1_parts (ans : BitVec 256) (H : Nat) (hH0 : 0 < H) (hH256 : H < 256) :
    let nd : Node := BitVec.ofNat 129
      ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % H) * 2 ^ 121)
    let q : Word := rv64_remu (ans.extractLsb' 128 64) (BitVec.ofNat 64 H)
    nodeLo0 nd = ans.extractLsb' 0 64 ∧
    nodeLo1 nd = (((ans.extractLsb' 64 64) <<< 7) >>> 7) ||| (q <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit nd) = q >>> 7 := by
  intro nd q
  have hH64 : (BitVec.ofNat 64 H).toNat = H := bv_ofNat_toNat_of_lt (by omega)
  have hHne : BitVec.ofNat 64 H ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [hH64] at this; simp at this; omega
  have hq : q.toNat = (ans.extractLsb' 128 64).toNat % H := by
    simpa [q, hH64] using rv64_remu_toNat (ans.extractLsb' 128 64) (BitVec.ofNat 64 H) hHne
  have hq_lt : q.toNat < 256 := by rw [hq]; exact lt_trans (Nat.mod_lt _ hH0) hH256
  have hnd_lt : (ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % H) * 2 ^ 121 < 2 ^ 129 := by
    have h1 := (ans.extractLsb' 0 121).isLt
    have h2 : (ans.extractLsb' 128 64).toNat % H + 1 ≤ 256 := lt_trans (Nat.mod_lt _ hH0) hH256
    have h3 : ((ans.extractLsb' 128 64).toNat % H + 1) * 2 ^ 121 ≤ 256 * 2 ^ 121 :=
      Nat.mul_le_mul_right _ h2
    have h4 : 256 * 2 ^ 121 = 2 ^ 129 := by rw [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_add]
    linarith
  have hnd_toNat : nd.toNat = (ans.extractLsb' 0 121).toNat + q.toNat * 2 ^ 121 := by
    simp only [nd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnd_lt, hq]
  have h121 : (ans.extractLsb' 0 121).toNat =
      (ans.extractLsb' 0 64).toNat + ((ans.extractLsb' 64 64).toNat % 2 ^ 57) * 2 ^ 64 := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow,
      pow_zero, Nat.div_one]
    have h2 : (ans.toNat / 2 ^ 64 % 2 ^ 64) % 2 ^ 57 = (ans.toNat / 2 ^ 64) % 2 ^ 57 :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
    rw [h2]; exact nat_mod_pow_add ans.toNat 64 57
  have h121_mul : (2 : Nat) ^ 121 = 2 ^ 57 * 2 ^ 64 := by rw [← pow_add]
  have h64_mul : (2 : Nat) ^ 64 = 128 * 2 ^ 57 := by rw [show (128 : Nat) = 2 ^ 7 by rfl, ← pow_add]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hnd_toNat, h121]
    have hmul : ((ans.extractLsb' 64 64).toNat % 2 ^ 57) * 2 ^ 64 + q.toNat * 2 ^ 121 =
        ((ans.extractLsb' 64 64).toNat % 2 ^ 57 + q.toNat * 2 ^ 57) * 2 ^ 64 := by
      rw [h121_mul]; ring
    rw [Nat.add_assoc, hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ans.extractLsb' 0 64).isLt]
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hnd_toNat, h121]
    have hmul : ((ans.extractLsb' 64 64).toNat % 2 ^ 57) * 2 ^ 64 + q.toNat * 2 ^ 121 =
        ((ans.extractLsb' 64 64).toNat % 2 ^ 57 + q.toNat * 2 ^ 57) * 2 ^ 64 := by
      rw [h121_mul]; ring
    rw [Nat.add_assoc, hmul, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt (ans.extractLsb' 0 64).isLt, Nat.zero_add]
    rw [BitVec.toNat_or, bv_shl_shr_toNat _ 7 (by decide), BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq]
    have hq_mod : q.toNat * 2 ^ 57 % 2 ^ 64 = (q.toNat % 128) * 2 ^ 57 := by
      rw [h64_mul, Nat.mul_mod_mul_right]
    rw [show (64 - 7 : Nat) = 57 by rfl, hq_mod]
    have hlor : ((ans.extractLsb' 64 64).toNat % 2 ^ 57) ||| ((q.toNat % 128) * 2 ^ 57) =
        (ans.extractLsb' 64 64).toNat % 2 ^ 57 + (q.toNat % 128) * 2 ^ 57 := by
      simpa only [Nat.shiftLeft_eq] using
        nat_lor_eq_add_of_shift (b := q.toNat % 128) (Nat.mod_lt (ans.extractLsb' 64 64).toNat (by positivity : 0 < 2 ^ 57))
    rw [hlor]
    have hq_split : q.toNat = q.toNat % 128 + 128 * (q.toNat / 128) := (Nat.mod_add_div _ 128).symm
    conv_lhs => rw [hq_split]
    have hrew : (ans.extractLsb' 64 64).toNat % 2 ^ 57 + (q.toNat % 128 + 128 * (q.toNat / 128)) * 2 ^ 57 =
        ((ans.extractLsb' 64 64).toNat % 2 ^ 57 + (q.toNat % 128) * 2 ^ 57) + (q.toNat / 128) * 2 ^ 64 := by
      rw [h64_mul]; ring
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
    have hlt1 : (ans.extractLsb' 64 64).toNat % 2 ^ 57 < 2 ^ 57 := Nat.mod_lt _ (by positivity)
    have hlt2 : q.toNat % 128 + 1 ≤ 128 := Nat.mod_lt _ (by decide)
    have hlt3 : (q.toNat % 128 + 1) * 2 ^ 57 ≤ 128 * 2 ^ 57 := Nat.mul_le_mul_right _ hlt2
    linarith
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 7 = 128 by rfl]
    unfold nodeHiBit
    have hbit : nd.getLsbD 128 = decide (q.toNat / 128 = 1) := by
      rw [BitVec.getLsbD, hnd_toNat]
      have hdiv : ((ans.extractLsb' 0 121).toNat + q.toNat * 2 ^ 121) / 2 ^ 128 = q.toNat / 128 := by
        have h128 : (2 : Nat) ^ 128 = 2 ^ 121 * 128 := by
          change 2 ^ (121 + 7) = 2 ^ 121 * 2 ^ 7; exact pow_add 2 121 7
        rw [h128, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt (ans.extractLsb' 0 121).isLt, Nat.zero_add]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.one_and_eq_mod_two]
      have hq2 : q.toNat / 128 < 2 := by omega
      cases hqcase : q.toNat / 128 with
      | zero => rfl
      | succ k =>
        have hk0 : k = 0 := by omega
        subst hk0; rfl
    rw [hbit]
    have hq2 : q.toNat / 128 < 2 := by omega
    by_cases h1 : q.toNat / 128 = 1
    · simp [h1]
    · have h0 : q.toNat / 128 = 0 := by omega
      simp [h0]

theorem chainNodeOf_parts (ans : BitVec 256) :
    let q : Word := rv64_remu (ans.extractLsb' 128 64) 134#64
    nodeLo0 (chainNodeOf ans) = ans.extractLsb' 0 64 ∧
    nodeLo1 (chainNodeOf ans) = (((ans.extractLsb' 64 64) <<< 7) >>> 7) ||| (q <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) = q >>> 7 :=
  node_c1_parts ans HI_A (by decide) (by decide)

theorem step1NodeOf_parts (ans : BitVec 256) :
    let q : Word := rv64_remu (ans.extractLsb' 128 64) 141#64
    nodeLo0 (step1NodeOf ans) = ans.extractLsb' 0 64 ∧
    nodeLo1 (step1NodeOf ans) = (((ans.extractLsb' 64 64) <<< 7) >>> 7) ||| (q <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit (step1NodeOf ans)) = q >>> 7 :=
  node_c1_parts ans HI_1 (by decide) (by decide)

theorem merkleNodeOf_parts (e : Nat) (ans : BitVec 256) :
    let q : Word := rv64_remu (ans.extractLsb' 128 64) (BitVec.ofNat 64 (mHi e))
    nodeLo0 (merkleNodeOf e ans) = ans.extractLsb' 0 64 ∧
    nodeLo1 (merkleNodeOf e ans) = (((ans.extractLsb' 64 64) <<< 8) >>> 8) ||| (q <<< 56) ∧
    BitVec.ofNat 64 (nodeHiBit (merkleNodeOf e ans)) = 0#64 := by
  intro q
  have hq : q.toNat = (ans.extractLsb' 128 64).toNat % mHi e := by
    have hm : (BitVec.ofNat 64 (mHi e)).toNat = mHi e := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt (mHi_le e) (by decide))
    have h := rv64_remu_toNat (ans.extractLsb' 128 64) (BitVec.ofNat 64 (mHi e)) (by
      intro h0; have := congrArg BitVec.toNat h0; rw [hm] at this; have := mHi_pos e; simp at *; omega)
    rwa [hm] at h
  have hq_lt : q.toNat < 256 := by
    have h1 := Nat.mod_lt (ans.extractLsb' 128 64).toNat (mHi_pos e)
    have h2 : mHi e ≤ 134 := mHi_le e
    omega
  have hnd_toNat : (merkleNodeOf e ans).toNat = (ans.extractLsb' 0 120).toNat + q.toNat * 2 ^ 120 := by
    rw [merkleNodeOf_toNat, hq]
  have h120 : (ans.extractLsb' 0 120).toNat =
      (ans.extractLsb' 0 64).toNat + ((ans.extractLsb' 64 64).toNat % 2 ^ 56) * 2 ^ 64 := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow,
      pow_zero, Nat.div_one]
    have h2 : (ans.toNat / 2 ^ 64 % 2 ^ 64) % 2 ^ 56 = (ans.toNat / 2 ^ 64) % 2 ^ 56 :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
    rw [h2]; exact nat_mod_pow_add ans.toNat 64 56
  have h120_mul : (2 : Nat) ^ 120 = 2 ^ 56 * 2 ^ 64 := by rw [← pow_add]
  have h64_mul : (2 : Nat) ^ 64 = 256 * 2 ^ 56 := by rw [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_add]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hnd_toNat, h120]
    have hmul : ((ans.extractLsb' 64 64).toNat % 2 ^ 56) * 2 ^ 64 + q.toNat * 2 ^ 120 =
        ((ans.extractLsb' 64 64).toNat % 2 ^ 56 + q.toNat * 2 ^ 56) * 2 ^ 64 := by
      rw [h120_mul]; ring
    rw [Nat.add_assoc, hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ans.extractLsb' 0 64).isLt]
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hnd_toNat, h120]
    have hmul : ((ans.extractLsb' 64 64).toNat % 2 ^ 56) * 2 ^ 64 + q.toNat * 2 ^ 120 =
        ((ans.extractLsb' 64 64).toNat % 2 ^ 56 + q.toNat * 2 ^ 56) * 2 ^ 64 := by
      rw [h120_mul]; ring
    rw [Nat.add_assoc, hmul, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt (ans.extractLsb' 0 64).isLt, Nat.zero_add]
    rw [BitVec.toNat_or, bv_shl_shr_toNat _ 8 (by decide), BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq]
    have hq_mul_lt : q.toNat * 2 ^ 56 < 2 ^ 64 := by
      have : (q.toNat + 1) * 2 ^ 56 ≤ 256 * 2 ^ 56 := Nat.mul_le_mul_right _ hq_lt
      linarith [show (0 : Nat) < 2 ^ 56 by positivity]
    have hlor : ((ans.extractLsb' 64 64).toNat % 2 ^ 56) ||| (q.toNat * 2 ^ 56) =
        (ans.extractLsb' 64 64).toNat % 2 ^ 56 + q.toNat * 2 ^ 56 := by
      simpa only [Nat.shiftLeft_eq] using
        nat_lor_eq_add_of_shift (b := q.toNat) (Nat.mod_lt (ans.extractLsb' 64 64).toNat (by positivity : 0 < 2 ^ 56))
    rw [show (64 - 8 : Nat) = 56 by rfl, Nat.mod_eq_of_lt hq_mul_lt, hlor, Nat.mod_eq_of_lt]
    have hlt1 : (ans.extractLsb' 64 64).toNat % 2 ^ 56 < 2 ^ 56 := Nat.mod_lt _ (by positivity)
    have hlt2 : (q.toNat + 1) * 2 ^ 56 ≤ 256 * 2 ^ 56 := Nat.mul_le_mul_right _ hq_lt
    linarith
  · rw [merkle_hiBit_zero (inMerkle_merkleNodeOf e ans)]

/-! ### Byte extraction and update helpers -/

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

/-! ============================================================================
    SECTION 4: `RegsPreserved`, `MemEqOutside`, `writeHash`, `readBuffer`, `initialState`
    ============================================================================ -/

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

theorem setPC_regsPreserved (clob : List Reg) (s : MachineState) (p : Word) :
    RegsPreserved clob s (s.setPC p) := fun _ _ => MachineState.getReg_setPC

theorem writeHash_regsPreserved (clob : List Reg) (s : MachineState) (a : BitVec 256) :
    RegsPreserved clob s (writeHash s a) := fun r _ => by cases r <;> rfl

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
      (Wire.packWords k (fun j => s.getMem (src + BitVec.ofNat 64 (8 * j)))).cast (by ring) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD s src.toNat (8 * k) i hi, BitVec.getLsbD_cast]
  set wIdx := i / 64
  set bIdx := (i / 8) % 8
  set bitIdx := i % 8
  have hwIdx : wIdx < k := by omega
  have hbIdx : bIdx < 8 := Nat.mod_lt _ (by decide)
  have hbitIdx : bitIdx < 8 := Nat.mod_lt _ (by decide)
  have hdiv : i / 8 = 8 * wIdx + bIdx := by omega
  rw [hdiv, getByte_aligned_eq s src hal wIdx bIdx hbIdx (by omega), extractByte_getLsbD]
  simp only [hbitIdx, decide_true, Bool.true_and]
  have hunp := Wire.unpackWord_packWords k
    (fun j => s.getMem (src + BitVec.ofNat 64 (8 * j))) hwIdx
  have hbit := congrArg (fun w : Word => w.getLsbD (bIdx * 8 + bitIdx)) hunp
  have hlt64 : bIdx * 8 + bitIdx < 64 := by omega
  have heq_i : 64 * wIdx + (bIdx * 8 + bitIdx) = i := by omega
  rw [← hbit]
  simp [Wire.unpackWord, hlt64, heq_i]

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

/-- Unified bridge from `Riscv.hashInput` to `Wire.mkQuery` for any block count `b ≥ 1`. -/
theorem hashInput_eq_mkQuery (s : MachineState) (src : Word) (b : Nat) (hb : 1 ≤ b)
    (w : Nat → Word)
    (h10 : s.getReg .x10 = src) (h11 : s.getReg .x11 = BitVec.ofNat 64 (64 * b))
    (hal : src.toNat % 8 = 0) (hbound : src.toNat + 64 * b < 2 ^ 64)
    (hm : ∀ j < 8 * b, s.getMem (src + BitVec.ofNat 64 (8 * j)) = w j) :
    hashInput s = Wire.mkQuery b hb w := by
  unfold hashInput Wire.mkQuery
  have h64b : 64 * b < 2 ^ 64 := by omega
  have hn : (s.getReg .x11).toNat / 64 - 1 = b - 1 := by
    rw [h11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64b]; omega
  dsimp only
  rw [h10]
  generalize (s.getReg .x11).toNat / 64 - 1 = N at hn ⊢
  subst hn
  refine Sigma.ext rfl (heq_of_eq ?_)
  have hrb := readBuffer_eq_packWords s src (8 * b) hal (by omega)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  dsimp only at hi
  have hi' : i < 8 * (8 * (8 * b)) := by omega
  have hbit : (readBuffer s src.toNat (64 * (b - 1 + 1))).getLsbD i =
      (readBuffer s src.toNat (8 * (8 * b))).getLsbD i := by
    rw [readBuffer_getLsbD _ _ _ _ hi, readBuffer_getLsbD _ _ _ _ hi']
  rw [hbit, hrb, BitVec.getLsbD_cast, BitVec.getLsbD_cast]
  have hpw : Wire.packWords (8 * b) (fun j => s.getMem (src + BitVec.ofNat 64 (8 * j))) =
      Wire.packWords (8 * b) w := by
    unfold Wire.packWords; congr 1
    apply Finset.sum_congr rfl; intro j hj
    dsimp only; rw [hm j (Finset.mem_range.mp hj)]
  rw [hpw]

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

/-! ### Millicode Epilogue Ladder (`CODE_rest_s`, 15 insns) -/

theorem step_li_t6 {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 12)
    (hw : code[idx]? = some w) (hd : decodeInstruction w = some (.base (.ADDI .x31 .x0 imm)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    ∃ u : MachineState,
      Steps image s 1 1 u ∧
      u.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      u.getReg .x31 = signExtend12 imm ∧
      RegsPreserved [.x31] s u ∧
      (∀ a, u.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.ADDI .x31 .x0 imm)) := by
    rw [CodeAt.fetch_at hcode idx w hw s hpc, hd]
  have hs : ordinaryStep s (.base (.ADDI .x31 .x0 imm)) =
      some ((s.setReg .x31 (s.getReg .x0 + signExtend12 imm)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  refine ⟨_, Steps.step hf hs (Steps.refl _), ?_, ?_, ?_, ?_⟩
  · change s.pc + 4#64 = _
    rw [hpc, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
    exact congrArg (base + BitVec.ofNat 64 ·) (by omega)
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      show s.getReg .x0 = 0#64 from rfl, BitVec.zero_add]
  · intro r hr
    have hne : Reg.x31 ≠ r := fun h => hr (by subst h; decide)
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne]
  · intro a; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

theorem Steps.of_jal_zero {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) =
      some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  exact Steps.step hf hs (Steps.refl _)

theorem step_li_t6_j {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w0 w1 : BitVec 32) (imm : BitVec 12) (off : BitVec 21)
    (hw0 : code[idx]? = some w0) (hw1 : code[idx + 1]? = some w1)
    (hd0 : decodeInstruction w0 = some (.base (.ADDI .x31 .x0 imm)))
    (hd1 : decodeInstruction w1 = some (.base (.JAL .x0 off)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    ∃ u : MachineState,
      Steps image s 2 2 u ∧
      u.pc = (base + BitVec.ofNat 64 (4 * (idx + 1))) + signExtend21 off ∧
      u.getReg .x31 = signExtend12 imm ∧
      RegsPreserved [.x31] s u ∧
      (∀ a, u.getMem a = s.getMem a) := by
  obtain ⟨u1, h1, hu1pc, hu1_31, hreg1, hmem1⟩ := step_li_t6 hcode idx w0 imm hw0 hd0 s hpc
  have hf1 : fetch image u1 = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at hcode (idx + 1) w1 hw1 u1 hu1pc, hd1]
  have h2 := Steps.of_jal_zero hf1
  refine ⟨u1.setPC (u1.pc + signExtend21 off), Steps.of_eq (h1.trans h2) rfl rfl, ?_, ?_, ?_, ?_⟩
  · change u1.pc + signExtend21 off = _; rw [hu1pc]
  · rw [MachineState.getReg_setPC, hu1_31]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hreg1 r hr
  · intro a; rw [MachineState.getMem_setPC, hmem1]

private def restS11Blk : List (BitVec 32) := CODE_rest_s.take 14
private def restS8Blk  : List (BitVec 32) := (CODE_rest_s.drop 3).take 11
private def restS7Blk  : List (BitVec 32) := (CODE_rest_s.drop 4).take 10
private def restS5Blk  : List (BitVec 32) := (CODE_rest_s.drop 6).take 8
private def restS2Blk  : List (BitVec 32) := (CODE_rest_s.drop 9).take 5

shrincs_block restS11Sym := symRun {} restS11Blk 0x1000#64 20
shrincs_block restS8Sym  := symRun {} restS8Blk  0x1000#64 16
shrincs_block restS7Sym  := symRun {} restS7Blk  0x1000#64 14
shrincs_block restS5Sym  := symRun {} restS5Blk  0x1000#64 12
shrincs_block restS2Sym  := symRun {} restS2Blk  0x1000#64 8

private theorem restS11Indep : allPcIndep restS11Blk = true := rfl
private theorem restS8Indep  : allPcIndep restS8Blk  = true := rfl
private theorem restS7Indep  : allPcIndep restS7Blk  = true := rfl
private theorem restS5Indep  : allPcIndep restS5Blk  = true := rfl
private theorem restS2Indep  : allPcIndep restS2Blk  = true := rfl

def restS11Clob : List Reg := [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]
def restS8Clob  : List Reg := [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]
def restS7Clob  : List Reg := [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23]
def restS5Clob  : List Reg := [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21]
def restS2Clob  : List Reg := [.x1, .x2, .x8, .x9, .x18]

private theorem restS11Pres : regFilePreserved restS11Clob restS11Sym.res.st.regs = true := rfl
private theorem restS8Pres  : regFilePreserved restS8Clob  restS8Sym.res.st.regs  = true := rfl
private theorem restS7Pres  : regFilePreserved restS7Clob  restS7Sym.res.st.regs  = true := rfl
private theorem restS5Pres  : regFilePreserved restS5Clob  restS5Sym.res.st.regs  = true := rfl
private theorem restS2Pres  : regFilePreserved restS2Clob  restS2Sym.res.st.regs  = true := rfl

private theorem restS11Mem : restS11Sym.res.st.mem = [] := rfl
private theorem restS8Mem  : restS8Sym.res.st.mem  = [] := rfl
private theorem restS7Mem  : restS7Sym.res.st.mem  = [] := rfl
private theorem restS5Mem  : restS5Sym.res.st.mem  = [] := rfl
private theorem restS2Mem  : restS2Sym.res.st.mem  = [] := rfl

theorem restS11_spec {image : Image} {rbase : Word}
    (hrest : CodeAt image rbase CODE_rest_s) (s : MachineState) (hpc : s.pc = rbase)
    (sp' frame : Word) (hsp : s.getReg .x2 = sp') (ht6 : s.getReg .x31 = frame)
    (hval : ∀ k < 13, accessValid (sp' + BitVec.ofNat 64 (8 * k)) 8 = true) :
    ∃ t : MachineState,
      Steps image s 15 15 t ∧
      t.pc = s.getMem sp' &&& ~~~1#64 ∧
      t.getReg .x2 = sp' + frame ∧
      t.getReg .x8 = s.getMem (sp' + 8#64) ∧
      t.getReg .x9 = s.getMem (sp' + 16#64) ∧
      t.getReg .x18 = s.getMem (sp' + 24#64) ∧
      t.getReg .x19 = s.getMem (sp' + 32#64) ∧
      t.getReg .x20 = s.getMem (sp' + 40#64) ∧
      t.getReg .x21 = s.getMem (sp' + 48#64) ∧
      t.getReg .x22 = s.getMem (sp' + 56#64) ∧
      t.getReg .x23 = s.getMem (sp' + 64#64) ∧
      t.getReg .x24 = s.getMem (sp' + 72#64) ∧
      t.getReg .x25 = s.getMem (sp' + 80#64) ∧
      t.getReg .x26 = s.getMem (sp' + 88#64) ∧
      t.getReg .x27 = s.getMem (sp' + 96#64) ∧
      RegsPreserved restS11Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image rbase restS11Blk := by simpa [restS11Blk] using CodeAt.sub hrest 0 14 (by decide)
  have hst := symRun_reloc restS11Sym restS11Indep hsub s hpc
    (by simp only [Result.obligs, restS11Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hsp, BitVec.add_zero, and_true]
        exact ⟨by simpa using hval 0 (by decide), hval 1 (by decide), hval 2 (by decide),
          hval 3 (by decide), hval 4 (by decide), hval 5 (by decide), hval 6 (by decide),
          hval 7 (by decide), hval 8 (by decide), hval 9 (by decide), hval 10 (by decide),
          hval 11 (by decide), hval 12 (by decide)⟩)
  set u := restS11Sym.res.st.toState s _ with hu
  have hupc : u.pc = rbase + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu, SymState.toState_pc, restS11Sym.res, E.eval]; exact bv_reloc_eq rbase _ _ rfl
  have hret := Steps.of_ret hrest 14 rfl u hupc
  refine ⟨_, Steps.of_eq (hst.trans hret) (by simp [restS11Sym.res]) (by simp [restS11Sym.res]),
    by change u.getReg .x1 &&& ~~~1#64 = _; simp [hu, restS11Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS11Sym.res, RegFile.get, E.eval, BinOp.eval, hsp, ht6],
    by rw [MachineState.getReg_setPC]; simp [hu, restS11Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS11Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS11Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS11Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS11Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS11Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS11Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS11Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS11Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS11Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS11Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS11Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    fun r hr => by rw [MachineState.getReg_setPC, hu]; exact SymState.regsPreserved restS11Pres s _ r hr,
    fun a => by rw [MachineState.getMem_setPC, hu]; exact SymState.memEq_of_nil restS11Mem s _ a⟩

theorem restS8_spec {image : Image} {rbase : Word}
    (hrest : CodeAt image rbase CODE_rest_s) (s : MachineState) (hpc : s.pc = rbase + BitVec.ofNat 64 (4 * 3))
    (sp' frame : Word) (hsp : s.getReg .x2 = sp') (ht6 : s.getReg .x31 = frame)
    (hval : ∀ k < 10, accessValid (sp' + BitVec.ofNat 64 (8 * k)) 8 = true) :
    ∃ t : MachineState,
      Steps image s 12 12 t ∧
      t.pc = s.getMem sp' &&& ~~~1#64 ∧
      t.getReg .x2 = sp' + frame ∧
      t.getReg .x8 = s.getMem (sp' + 8#64) ∧
      t.getReg .x9 = s.getMem (sp' + 16#64) ∧
      t.getReg .x18 = s.getMem (sp' + 24#64) ∧
      t.getReg .x19 = s.getMem (sp' + 32#64) ∧
      t.getReg .x20 = s.getMem (sp' + 40#64) ∧
      t.getReg .x21 = s.getMem (sp' + 48#64) ∧
      t.getReg .x22 = s.getMem (sp' + 56#64) ∧
      t.getReg .x23 = s.getMem (sp' + 64#64) ∧
      t.getReg .x24 = s.getMem (sp' + 72#64) ∧
      RegsPreserved restS8Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image (rbase + BitVec.ofNat 64 (4 * 3)) restS8Blk := by
    simpa [restS8Blk] using CodeAt.sub hrest 3 11 (by decide)
  have hst := symRun_reloc restS8Sym restS8Indep hsub s hpc
    (by simp only [Result.obligs, restS8Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hsp, BitVec.add_zero, and_true]
        exact ⟨by simpa using hval 0 (by decide), hval 1 (by decide), hval 2 (by decide),
          hval 3 (by decide), hval 4 (by decide), hval 5 (by decide), hval 6 (by decide),
          hval 7 (by decide), hval 8 (by decide), hval 9 (by decide)⟩)
  set u := restS8Sym.res.st.toState s _ with hu
  have hupc : u.pc = rbase + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu, SymState.toState_pc, restS8Sym.res, E.eval]; exact bv_reloc_off rbase _ _ _ rfl
  have hret := Steps.of_ret hrest 14 rfl u hupc
  refine ⟨_, Steps.of_eq (hst.trans hret) (by simp [restS8Sym.res]) (by simp [restS8Sym.res]),
    by change u.getReg .x1 &&& ~~~1#64 = _; simp [hu, restS8Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS8Sym.res, RegFile.get, E.eval, BinOp.eval, hsp, ht6],
    by rw [MachineState.getReg_setPC]; simp [hu, restS8Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS8Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS8Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS8Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS8Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS8Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS8Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS8Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS8Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    fun r hr => by rw [MachineState.getReg_setPC, hu]; exact SymState.regsPreserved restS8Pres s _ r hr,
    fun a => by rw [MachineState.getMem_setPC, hu]; exact SymState.memEq_of_nil restS8Mem s _ a⟩

theorem restS7_spec {image : Image} {rbase : Word}
    (hrest : CodeAt image rbase CODE_rest_s) (s : MachineState) (hpc : s.pc = rbase + BitVec.ofNat 64 (4 * 4))
    (sp' frame : Word) (hsp : s.getReg .x2 = sp') (ht6 : s.getReg .x31 = frame)
    (hval : ∀ k < 9, accessValid (sp' + BitVec.ofNat 64 (8 * k)) 8 = true) :
    ∃ t : MachineState,
      Steps image s 11 11 t ∧
      t.pc = s.getMem sp' &&& ~~~1#64 ∧
      t.getReg .x2 = sp' + frame ∧
      t.getReg .x8 = s.getMem (sp' + 8#64) ∧
      t.getReg .x9 = s.getMem (sp' + 16#64) ∧
      t.getReg .x18 = s.getMem (sp' + 24#64) ∧
      t.getReg .x19 = s.getMem (sp' + 32#64) ∧
      t.getReg .x20 = s.getMem (sp' + 40#64) ∧
      t.getReg .x21 = s.getMem (sp' + 48#64) ∧
      t.getReg .x22 = s.getMem (sp' + 56#64) ∧
      t.getReg .x23 = s.getMem (sp' + 64#64) ∧
      RegsPreserved restS7Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image (rbase + BitVec.ofNat 64 (4 * 4)) restS7Blk := by
    simpa [restS7Blk] using CodeAt.sub hrest 4 10 (by decide)
  have hst := symRun_reloc restS7Sym restS7Indep hsub s hpc
    (by simp only [Result.obligs, restS7Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hsp, BitVec.add_zero, and_true]
        exact ⟨by simpa using hval 0 (by decide), hval 1 (by decide), hval 2 (by decide),
          hval 3 (by decide), hval 4 (by decide), hval 5 (by decide), hval 6 (by decide),
          hval 7 (by decide), hval 8 (by decide)⟩)
  set u := restS7Sym.res.st.toState s _ with hu
  have hupc : u.pc = rbase + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu, SymState.toState_pc, restS7Sym.res, E.eval]; exact bv_reloc_off rbase _ _ _ rfl
  have hret := Steps.of_ret hrest 14 rfl u hupc
  refine ⟨_, Steps.of_eq (hst.trans hret) (by simp [restS7Sym.res]) (by simp [restS7Sym.res]),
    by change u.getReg .x1 &&& ~~~1#64 = _; simp [hu, restS7Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS7Sym.res, RegFile.get, E.eval, BinOp.eval, hsp, ht6],
    by rw [MachineState.getReg_setPC]; simp [hu, restS7Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS7Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS7Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS7Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS7Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS7Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS7Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS7Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    fun r hr => by rw [MachineState.getReg_setPC, hu]; exact SymState.regsPreserved restS7Pres s _ r hr,
    fun a => by rw [MachineState.getMem_setPC, hu]; exact SymState.memEq_of_nil restS7Mem s _ a⟩

theorem restS5_spec {image : Image} {rbase : Word}
    (hrest : CodeAt image rbase CODE_rest_s) (s : MachineState) (hpc : s.pc = rbase + BitVec.ofNat 64 (4 * 6))
    (sp' frame : Word) (hsp : s.getReg .x2 = sp') (ht6 : s.getReg .x31 = frame)
    (hval : ∀ k < 7, accessValid (sp' + BitVec.ofNat 64 (8 * k)) 8 = true) :
    ∃ t : MachineState,
      Steps image s 9 9 t ∧
      t.pc = s.getMem sp' &&& ~~~1#64 ∧
      t.getReg .x2 = sp' + frame ∧
      t.getReg .x8 = s.getMem (sp' + 8#64) ∧
      t.getReg .x9 = s.getMem (sp' + 16#64) ∧
      t.getReg .x18 = s.getMem (sp' + 24#64) ∧
      t.getReg .x19 = s.getMem (sp' + 32#64) ∧
      t.getReg .x20 = s.getMem (sp' + 40#64) ∧
      t.getReg .x21 = s.getMem (sp' + 48#64) ∧
      RegsPreserved restS5Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image (rbase + BitVec.ofNat 64 (4 * 6)) restS5Blk := by
    simpa [restS5Blk] using CodeAt.sub hrest 6 8 (by decide)
  have hst := symRun_reloc restS5Sym restS5Indep hsub s hpc
    (by simp only [Result.obligs, restS5Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hsp, BitVec.add_zero, and_true]
        exact ⟨by simpa using hval 0 (by decide), hval 1 (by decide), hval 2 (by decide),
          hval 3 (by decide), hval 4 (by decide), hval 5 (by decide), hval 6 (by decide)⟩)
  set u := restS5Sym.res.st.toState s _ with hu
  have hupc : u.pc = rbase + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu, SymState.toState_pc, restS5Sym.res, E.eval]; exact bv_reloc_off rbase _ _ _ rfl
  have hret := Steps.of_ret hrest 14 rfl u hupc
  refine ⟨_, Steps.of_eq (hst.trans hret) (by simp [restS5Sym.res]) (by simp [restS5Sym.res]),
    by change u.getReg .x1 &&& ~~~1#64 = _; simp [hu, restS5Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS5Sym.res, RegFile.get, E.eval, BinOp.eval, hsp, ht6],
    by rw [MachineState.getReg_setPC]; simp [hu, restS5Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS5Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS5Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS5Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS5Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS5Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    fun r hr => by rw [MachineState.getReg_setPC, hu]; exact SymState.regsPreserved restS5Pres s _ r hr,
    fun a => by rw [MachineState.getMem_setPC, hu]; exact SymState.memEq_of_nil restS5Mem s _ a⟩

theorem restS2_spec {image : Image} {rbase : Word}
    (hrest : CodeAt image rbase CODE_rest_s) (s : MachineState) (hpc : s.pc = rbase + BitVec.ofNat 64 (4 * 9))
    (sp' frame : Word) (hsp : s.getReg .x2 = sp') (ht6 : s.getReg .x31 = frame)
    (hval : ∀ k < 4, accessValid (sp' + BitVec.ofNat 64 (8 * k)) 8 = true) :
    ∃ t : MachineState,
      Steps image s 6 6 t ∧
      t.pc = s.getMem sp' &&& ~~~1#64 ∧
      t.getReg .x2 = sp' + frame ∧
      t.getReg .x8 = s.getMem (sp' + 8#64) ∧
      t.getReg .x9 = s.getMem (sp' + 16#64) ∧
      t.getReg .x18 = s.getMem (sp' + 24#64) ∧
      RegsPreserved restS2Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image (rbase + BitVec.ofNat 64 (4 * 9)) restS2Blk := by
    simpa [restS2Blk] using CodeAt.sub hrest 9 5 (by decide)
  have hst := symRun_reloc restS2Sym restS2Indep hsub s hpc
    (by simp only [Result.obligs, restS2Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hsp, BitVec.add_zero, and_true]
        exact ⟨by simpa using hval 0 (by decide), hval 1 (by decide), hval 2 (by decide), hval 3 (by decide)⟩)
  set u := restS2Sym.res.st.toState s _ with hu
  have hupc : u.pc = rbase + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu, SymState.toState_pc, restS2Sym.res, E.eval]; exact bv_reloc_off rbase _ _ _ rfl
  have hret := Steps.of_ret hrest 14 rfl u hupc
  refine ⟨_, Steps.of_eq (hst.trans hret) (by simp [restS2Sym.res]) (by simp [restS2Sym.res]),
    by change u.getReg .x1 &&& ~~~1#64 = _; simp [hu, restS2Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS2Sym.res, RegFile.get, E.eval, BinOp.eval, hsp, ht6],
    by rw [MachineState.getReg_setPC]; simp [hu, restS2Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS2Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp [hu, restS2Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    fun r hr => by rw [MachineState.getReg_setPC, hu]; exact SymState.regsPreserved restS2Pres s _ r hr,
    fun a => by rw [MachineState.getMem_setPC, hu]; exact SymState.memEq_of_nil restS2Mem s _ a⟩

end ShrincsGolfCandidate.M167_2832.Machine.Base
