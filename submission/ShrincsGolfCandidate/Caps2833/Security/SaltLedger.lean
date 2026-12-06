import ShrincsGolfCandidate.Caps2833.Security.ReadInputs
import ShrincsGolfCandidate.F5_2871.SaltLedger

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Advance
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
noncomputable section

export F5_2871.Selective (expectedValue_fixed expectedValue_list_sum expectedValue_finset_sum sum_le_sum_list mem_le_sum sum_mul_list)
def saltRisk : ENNReal := ENNReal.ofReal (F5Caps2833.Fees.salt:ℝ)
def charge : ENNReal := ENNReal.ofReal (F5Caps2833.Fees.merkle:ℝ)
theorem charge_fits : 2*saltRisk≤charge := by
  have e:0≤(F5Caps2833.Fees.salt:ℝ):=by exact_mod_cast (show 0≤F5Caps2833.Fees.salt by decide +kernel)
  unfold saltRisk charge
  rw [two_mul,←ENNReal.ofReal_add e e,←two_mul]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast F5Caps2833.Fees.private_charge.2)
def cellQuery (m:Message) (x:Answer) (c:Counter):= Forest.hmsgQuery (Forest.initialSalt x^^^c.val) m

theorem cell_guess (m:Message) (c:Counter) (q:Query) : Pr[fun x:Answer=>cellQuery m x c=q | ($ᵗ Answer)]≤saltRisk := by
  by_cases e:∃x:Answer,cellQuery m x c=q
  · obtain ⟨x,hx⟩:=e
    apply (probEvent_mono (q:=fun y=>Forest.initialSalt y^^^c.val=Forest.initialSalt x^^^c.val) ?_).trans (Salt.physical_trial _ c)
    intro y _ hit
    exact (ForestFrame.hmsg_injective ((Forest.trial_salt_lt y c.val c.isLt).trans_le (by decide : Logical.ChainSize≤2^129)) ((Forest.trial_salt_lt x c.val c.isLt).trans_le (by decide : Logical.ChainSize≤2^129)) (hit.trans hx.symm)).1
  · have zero:Pr[fun x:Answer=>cellQuery m x c=q | ($ᵗ Answer)]=0:=by
      rw [probEvent_eq_zero_iff];intro x _ hit;exact e ⟨x,hit⟩
    rw [zero];exact zero_le

abbrev Row:=Answer×Answers
def draw : ProbComp Row:=do let x←$ᵗ Answer;let t←$ᵗ Answers;pure (x,t)
structure State where
  cache : Query→Option Answer
def Addresses (m:Message) (q:Query):Prop:=∃k:Nat,Forest.hmsgQuery k m=q
def cellMemo (s:State) (m:Message) (x:Answer) : Memo:=fun c=>s.cache (cellQuery m x c)
def advance (s:State) (m:Message) (r:Row):Prop:=conflict (cellMemo s m r.1) r.2
theorem geom_range (n : Nat) :
    (∑ j ∈ Finset.range n, rejectRate ^ j) * gateRate + rejectRate ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, pow_succ]
    calc (∑ j ∈ Finset.range n, rejectRate ^ j) * gateRate + rejectRate ^ n * gateRate +
          rejectRate ^ n * rejectRate
        = (∑ j ∈ Finset.range n, rejectRate ^ j) * gateRate + rejectRate ^ n * (rejectRate + gateRate) := by
          ring
      _ = 1 := by rw [rate_add, mul_one, ih]

theorem geom_fin (N : Nat) : (∑ c : Fin N, rejectRate ^ c.val) * gateRate ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => rejectRate ^ j) N, ← geom_range N]
  exact le_self_add

/-- The position weights of one search sum to at most `1 / gateRate`. -/
theorem geom_cells : (∑ c : Counter, rejectRate ^ c.val) ≤ gateRate⁻¹ :=
  (ENNReal.le_inv_iff_mul_le).mpr (geom_fin (2 ^ 25))

/-! ### Expectations of finite sums -/

abbrev Entry := Query × Bool

/-- Weight of a cached answer on the search path. -/
noncomputable def entryWeight (b : Bool) : ℝ≥0∞ := gateRate + (if b = true then 1 else 0)

/-- What one cached query is charged at the first signing of its message. -/
noncomputable def deposit (b : Bool) : ℝ≥0∞ := saltRisk * entryWeight b * gateRate⁻¹

noncomputable def escrow (L : List Entry) : ℝ≥0∞ := (L.map (fun e => deposit e.2)).sum

theorem cellWeight_some (v : Answer) : cellWeight (some v) = entryWeight (hmsgAccept v) := rfl

/-- The expected deposit of a fresh raw `H_MSG` query fits the advance fee. -/
theorem raw_charge :
    expectedValue ($ᵗ BitVec 256) (fun a => deposit (hmsgAccept a)) ≤ charge := by
  have shape : (fun a : BitVec 256 => deposit (hmsgAccept a)) =
      fun a => (gateRate + (if hmsgAccept a = true then 1 else 0)) * (saltRisk * gateRate⁻¹) := by
    funext a
    unfold deposit entryWeight
    ring
  rw [shape, expectedValue_mul_const, expectedValue_add, expectedValue_fixed, expectedValue_ite_one,
    gate_probability]
  calc (gateRate + gateRate) * (saltRisk * gateRate⁻¹)
      = 2 * saltRisk * (gateRate * gateRate⁻¹) := by ring
    _ = 2 * saltRisk := by
        rw [ENNReal.mul_inv_cancel gateRate_ne_zero gateRate_ne_top, mul_one]
    _ ≤ charge := charge_fits

/-- First signing of `m`: the fresh row is predicted with probability at most the deposits of the
cached queries that address `m`. -/
theorem sign_charge (s : State) (m : Message) (L : List Entry)
    (cov : ∀ q a, Addresses m q → s.cache q = some a → (q, hmsgAccept a) ∈ L) :
    Pr[fun r : Row => advance s m r | draw] ≤ escrow L := by
  classical
  have tape (x : BitVec 256) :
      Pr[fun r : Row => advance s m r | ($ᵗ (Counter → BitVec 256)) >>= fun ds => pure (x, ds)] ≤
        scan (cellMemo s m x) := by
    rw [bind_pure_comp, probEvent_map]
    exact conflict_bound (cellMemo s m x)
  have cell (x : BitVec 256) (c : Counter) :
      cellWeight (cellMemo s m x c) ≤
        (L.map (fun e : Entry => (if cellQuery m x c = e.1 then 1 else 0) * entryWeight e.2)).sum := by
    cases cached : cellMemo s m x c with
    | none => exact zero_le
    | some a =>
      have member : (cellQuery m x c, hmsgAccept a) ∈ L := cov _ a ⟨_, rfl⟩ cached
      have term := mem_le_sum L
        (fun e : Entry => (if cellQuery m x c = e.1 then 1 else 0) * entryWeight e.2) member
      simpa only [if_true, one_mul, cellWeight_some] using term
  have pointwise (x : BitVec 256) : scan (cellMemo s m x) ≤
      ∑ c : Counter, (L.map (fun e : Entry =>
        (if cellQuery m x c = e.1 then 1 else 0) * entryWeight e.2)).sum * rejectRate ^ c.val := by
    unfold scan
    apply Finset.sum_le_sum
    intro c _
    rw [mul_comm]
    exact mul_le_mul' (cell x c) le_rfl
  have guess (c : Counter) (e : Entry) :
      expectedValue ($ᵗ BitVec 256)
          (fun x => (if cellQuery m x c = e.1 then 1 else 0) * entryWeight e.2) ≤
        saltRisk * entryWeight e.2 := by
    rw [expectedValue_mul_const, expectedValue_ite_one]
    exact mul_le_mul' (cell_guess m c e.1) le_rfl
  have position (c : Counter) :
      expectedValue ($ᵗ BitVec 256) (fun x => (L.map (fun e : Entry =>
          (if cellQuery m x c = e.1 then 1 else 0) * entryWeight e.2)).sum * rejectRate ^ c.val) ≤
        (L.map (fun e : Entry => saltRisk * entryWeight e.2)).sum * rejectRate ^ c.val := by
    rw [expectedValue_mul_const,
      expectedValue_list_sum ($ᵗ BitVec 256) L
        (fun e x => (if cellQuery m x c = e.1 then 1 else 0) * entryWeight e.2)]
    exact mul_le_mul' (sum_le_sum_list L _ _ (guess c)) le_rfl
  calc Pr[fun r : Row => advance s m r | draw]
      = expectedValue ($ᵗ BitVec 256) (fun x =>
          Pr[fun r : Row => advance s m r | ($ᵗ (Counter → BitVec 256)) >>= fun ds => pure (x, ds)]) := by
        rw [draw, probEvent_bind_eq_expectedValue]
    _ ≤ expectedValue ($ᵗ BitVec 256) (fun x => scan (cellMemo s m x)) := expectedValue_mono _ tape
    _ ≤ expectedValue ($ᵗ BitVec 256) (fun x => ∑ c : Counter, (L.map (fun e : Entry =>
          (if cellQuery m x c = e.1 then 1 else 0) * entryWeight e.2)).sum * rejectRate ^ c.val) :=
        expectedValue_mono _ pointwise
    _ = ∑ c : Counter, expectedValue ($ᵗ BitVec 256) (fun x => (L.map (fun e : Entry =>
          (if cellQuery m x c = e.1 then 1 else 0) * entryWeight e.2)).sum * rejectRate ^ c.val) :=
        expectedValue_finset_sum _ _ _
    _ ≤ ∑ c : Counter, (L.map (fun e : Entry => saltRisk * entryWeight e.2)).sum * rejectRate ^ c.val :=
        Finset.sum_le_sum (fun c _ => position c)
    _ = (L.map (fun e : Entry => saltRisk * entryWeight e.2)).sum * ∑ c : Counter, rejectRate ^ c.val := by
        rw [Finset.mul_sum]
    _ ≤ (L.map (fun e : Entry => saltRisk * entryWeight e.2)).sum * gateRate⁻¹ :=
        mul_le_mul' le_rfl geom_cells
    _ = escrow L := by
        rw [sum_mul_list]
        rfl

#print axioms sign_charge
#print axioms raw_charge
end
end ShrincsGolfCandidate.Caps2833.Security.Advance
