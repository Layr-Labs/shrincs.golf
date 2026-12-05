import ShrincsGolfCandidate.R2a.SecAdvanceBase
import ShrincsGolfCandidate.R2a.FoldScan

/-!
# R2a folded-salt ledger: the two charges

* `raw_charge`: the expected deposit of one fresh raw `H_MSG` query is at most `rHi`.
* `sign_charge`: at the first signing of a message, the probability that the fresh row is predicted
  (`SecAdvance.advance`) is at most the deposits of the cached queries that address the message.

Both are statements about a single step; `R2a.SecAdvance` amortises them over an adaptive run.

Why the deposits suffice. Fix the cache. For a PRF reply `x`, the scan bound (`conflict_bound`)
bounds the bad event by `∑ c, rejectRate ^ c * cellWeight (cache (cellQuery m x c))`. A cached query
`q` can be cell `c` of the search for at most one value of the 129 salt bits of `x`
(`cell_fixes`), so it is cell `c` with probability at most `2^-129` (`cell_guess`). Summing the
weights `rejectRate ^ c` over the positions gives at most `1 / gateRate` (`geom_cells`). Hence a
cached query costs `2^-129 / gateRate * (gateRate + [accepting])`.
-/

namespace ShrincsGolfCandidate.R2a.Selective
open ShrincsGolf Requests BgsCode SecAdvance OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option maxRecDepth 10000
set_option maxHeartbeats 600000
set_option exponentiation.threshold 512
set_option backward.isDefEq.respectTransparency false

export SaltCharge (saltRisk gateRate charge_fits)

theorem gate_probability : Pr[fun a:BitVec 256=>hmsgAccept a=true | ($ᵗ BitVec 256)]=gateRate := by
  rw [probEvent_uniformSample,card_hmsgAccept]
  norm_num [gateRate]

/-! ### One guess of the salt -/

def readSalt (n:Node):Salt:=n.2.extractLsb' 0 48 ++ n.1

theorem readSalt_node (r:Salt):readSalt (nodeOfSalt r)=r:=by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases low:i<64
  · simp only [readSalt,nodeOfSalt,BitVec.getLsbD_append,low,if_true,BitVec.getLsbD_extractLsb',
      decide_true,Bool.true_and,Nat.zero_add]
  · simp only [readSalt,nodeOfSalt,BitVec.getLsbD_append,low,if_false,BitVec.getLsbD_extractLsb',
      BitVec.zeroExtend,BitVec.getLsbD_setWidth,show i-64<48 by omega,show i-64<64 by omega,
      decide_true,Bool.true_and,Nat.zero_add,show 64+(i-64)=i by omega]

theorem saltNode_fixes {x x' : BitVec 256} (h : saltNode x = saltNode x') : saltOf x = saltOf x' := by
  have eq := congrArg readSalt h
  rwa [saltNode_eq, saltNode_eq, readSalt_node, readSalt_node] at eq

/-- The 129 salt bits of a PRF reply: the salt node and the counter field. -/
def salt129 (x : BitVec 256) : BitVec 129 := x.extractLsb' 0 129

/-- A cell of the search determines the 129 salt bits of the PRF reply. -/
theorem cell_fixes {m : Message} {c : Counter} {x x' : BitVec 256}
    (h : cellQuery m x c = cellQuery m x' c) : salt129 x = salt129 x' := by
  have inj := SecCodec.hMsg_input_injective h
  have hc : saltCtr x = saltCtr x' := by
    have eq := inj.1
    rwa [Nat.mod_eq_of_lt ((saltCtr_lt x).trans (by decide)),
      Nat.mod_eq_of_lt ((saltCtr_lt x').trans (by decide))] at eq
  have hn : saltNode x = saltNode x' := by
    have hs := inj.2.1
    apply Prod.ext
    · have h1 : (saltNode x).1 ^^^ BitVec.ofNat 64 c.val = (saltNode x').1 ^^^ BitVec.ofNat 64 c.val :=
        congrArg Prod.fst hs
      have h2 := congrArg (fun z => z ^^^ BitVec.ofNat 64 c.val) h1
      simpa only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using h2
    · have second : (foldSalt (saltNode x) c.val).2 = (foldSalt (saltNode x') c.val).2 :=
        congrArg Prod.snd hs
      exact second
  have low : x.extractLsb' 0 112 = x'.extractLsb' 0 112 := saltNode_fixes hn
  have high : x.extractLsb' 112 17 = x'.extractLsb' 112 17 := BitVec.eq_of_toNat_eq hc
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold salt129
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases lo : i < 112
  · have bit := congrArg (fun v : BitVec 112 => v.getLsbD i) low
    simpa only [BitVec.getLsbD_extractLsb', lo, decide_true, Bool.true_and, Nat.zero_add] using bit
  · have bit := congrArg (fun v : BitVec 17 => v.getLsbD (i - 112)) high
    simpa only [BitVec.getLsbD_extractLsb', show i - 112 < 17 by omega, decide_true, Bool.true_and,
      show 112 + (i - 112) = i by omega] using bit

theorem uniform_salt129 (target : BitVec 129) :
    Pr[fun x : BitVec 256 => salt129 x = target | ($ᵗ BitVec 256)] = saltRisk := by
  unfold salt129
  rw [← probOutput_map, probOutput_def, BlindCore.uniform_split_low 129 127]
  change Pr[= target | ($ᵗ BitVec 129)] = saltRisk
  norm_num [probOutput_uniformSample, saltRisk]

/-- A fixed query is cell `c` of the search with probability at most `2^-129`. -/
theorem cell_guess (m : Message) (c : Counter) (q : Query) :
    Pr[fun x : BitVec 256 => cellQuery m x c = q | ($ᵗ BitVec 256)] ≤ saltRisk := by
  by_cases ex : ∃ x0 : BitVec 256, cellQuery m x0 c = q
  · obtain ⟨x0, h0⟩ := ex
    refine (probEvent_mono (q := fun x => salt129 x = salt129 x0) ?_).trans (uniform_salt129 _).le
    intro x _ hit
    exact cell_fixes (hit.trans h0.symm)
  · have zero : Pr[fun x : BitVec 256 => cellQuery m x c = q | ($ᵗ BitVec 256)] = 0 := by
      rw [probEvent_eq_zero_iff]
      intro x _ hit
      exact ex ⟨x, hit⟩
    rw [zero]
    exact zero_le

/-! ### The positions of the search -/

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
  (ENNReal.le_inv_iff_mul_le).mpr (geom_fin (2 ^ 24))

/-! ### Expectations of finite sums -/

theorem expectedValue_zero {α : Type} (p : ProbComp α) : expectedValue p (fun _ => (0 : ℝ≥0∞)) = 0 := by
  simp [expectedValue_def]

theorem expectedValue_fixed {α : Type} (p : ProbComp α) (c : ℝ≥0∞) :
    expectedValue p (fun _ => c) = c := by
  have total : (∑' x : α, Pr[= x | p]) = 1 := by simp
  rw [expectedValue_def, ENNReal.tsum_mul_right, total, one_mul]

theorem expectedValue_finset_sum {α ι : Type} (p : ProbComp α) (s : Finset ι) (g : ι → α → ℝ≥0∞) :
    expectedValue p (fun x => ∑ c ∈ s, g c x) = ∑ c ∈ s, expectedValue p (g c) := by
  have : DecidableEq ι := Classical.decEq ι
  refine Finset.induction_on (motive := fun s =>
    expectedValue p (fun x => ∑ c ∈ s, g c x) = ∑ c ∈ s, expectedValue p (g c)) s ?_ ?_
  · simpa using expectedValue_zero p
  · intro a s ha ih
    simp only [Finset.sum_insert ha]
    rw [expectedValue_add, ih]

theorem expectedValue_list_sum {α ε : Type} (p : ProbComp α) (L : List ε) (g : ε → α → ℝ≥0∞) :
    expectedValue p (fun x => (L.map (fun e => g e x)).sum) =
      (L.map (fun e => expectedValue p (g e))).sum := by
  induction L with
  | nil => simpa using expectedValue_zero p
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [expectedValue_add, ih]

theorem mem_le_sum {ε : Type} (L : List ε) (f : ε → ℝ≥0∞) {e : ε} (mem : e ∈ L) :
    f e ≤ (L.map f).sum := by
  induction L with
  | nil => cases mem
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · exact le_self_add
    · exact (ih tail).trans le_add_self

theorem sum_le_sum_list {ε : Type} (L : List ε) (f g : ε → ℝ≥0∞) (le : ∀ e, f e ≤ g e) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact add_le_add (le a) ih

theorem sum_mul_list {ε : Type} (L : List ε) (f : ε → ℝ≥0∞) (k : ℝ≥0∞) :
    (L.map f).sum * k = (L.map (fun e => f e * k)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, add_mul, ih]

/-! ### Deposits -/

/-- A ledger entry: a fresh raw `H_MSG` query and whether its answer passed the gate. -/
abbrev Entry := Query × Bool

/-- Weight of a cached answer on the search path. -/
noncomputable def entryWeight (b : Bool) : ℝ≥0∞ := gateRate + (if b = true then 1 else 0)

/-- What one cached query is charged at the first signing of its message. -/
noncomputable def deposit (b : Bool) : ℝ≥0∞ := saltRisk * entryWeight b * gateRate⁻¹

noncomputable def escrow (L : List Entry) : ℝ≥0∞ := (L.map (fun e => deposit e.2)).sum

theorem cellWeight_some (v : Answer) : cellWeight (some v) = entryWeight (hmsgAccept v) := rfl

/-- The expected deposit of a fresh raw `H_MSG` query fits the advance fee. -/
theorem raw_charge :
    expectedValue ($ᵗ BitVec 256) (fun a => deposit (hmsgAccept a)) ≤ R2aRates.rHi := by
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
        rw [ENNReal.mul_inv_cancel SaltCharge.gateRate_ne_zero SaltCharge.gateRate_ne_top, mul_one]
    _ ≤ R2aRates.rHi := charge_fits

/-- First signing of `m`: the fresh row is predicted with probability at most the deposits of the
cached queries that address `m`. -/
theorem sign_charge (s : State) (m : Message) (L : List Entry)
    (cov : ∀ q a, Addresses m q → s.cache q = some a → (q, hmsgAccept a) ∈ L) :
    Pr[fun r : Row => advance s m r | draw] ≤ escrow L := by
  classical
  -- the tape is fresh: use the scan bound for every PRF reply
  have tape (x : BitVec 256) :
      Pr[fun r : Row => advance s m r | ($ᵗ (Counter → BitVec 256)) >>= fun ds => pure (x, ds)] ≤
        scan (cellMemo s m x) := by
    rw [bind_pure_comp, probEvent_map]
    exact conflict_bound (cellMemo s m x)
  -- every cached cell is a ledger entry
  have cell (x : BitVec 256) (c : Counter) :
      cellWeight (cellMemo s m x c) ≤
        (L.map (fun e : Entry => (if cellQuery m x c = e.1 then 1 else 0) * entryWeight e.2)).sum := by
    cases cached : cellMemo s m x c with
    | none => exact zero_le
    | some a =>
      have member : (cellQuery m x c, hmsgAccept a) ∈ L := cov _ a ⟨_, _, rfl⟩ cached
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

end ShrincsGolfCandidate.R2a.Selective
