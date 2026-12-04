/-
GAME stream, milestone S1 (`big/PROOF-PLAN.md`, risk 1; `big/HOPS.md`, hop "blind handler").

The abstract core of the blind game: a program that interacts with a hidden uniform table of planted
oracle answers through seven operations, a silent bad flag, and the bound

    Pr[flag] ≤ E[ sum of the risks of the probes the run makes ].

It generalises the reference certificate's `ShrincsSecurityHiddenInputs.guessing` and
`ShrincsSecurityBlindRates.charged` (one width, 128 bits, every probe at `2^-128`) to this design's
accounting: two truncation widths (128 bits for nodes and public keys, 129 bits for slot values),
a pair guess (the all-or-nothing tuple sites), a test against an explicit target (the layer-digest
match), and a risk per probe instead of a count.

The operations of a blind program (`Op D`, `D` the type of planted sites):
* `coin n`       a private coin;
* `raw q`        an untested fresh residual answer (256 bits);
* `reveal d`     read the planted answer at `d` (it becomes "seen");
* `guess d w x`  SILENT: the flag is set if `d` is unseen and the `w` low bits of its planted answer
                 are `x` (the program learns nothing);
* `guess2 …`     SILENT pair guess on two different unseen sites;
* `test q d w`   a fresh residual answer, returned to the program; the flag is set if its `w` low bits
                 equal those of the planted answer at `d` (a second preimage at an addressed target);
* `testv q w t`  the same against an explicit target `t`.

Risks: `guess`, `test`, `testv` cost `2^-w`; `guess2` costs `2^-2w`; the others nothing.

No scheme enters this file, and no module of the reference certificate is imported.
-/
import ShrincsGolf
import VCVio.EvalDist.Expectation
import VCVio.OracleComp.SimSemantics.StateT.StateProjection

namespace ShrincsGolfCandidate.BigRung.Sec.BlindRates

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist

set_option backward.isDefEq.respectTransparency false

/-! ### Low bits of a uniform answer -/

/-- Split a bit vector into its `w` low bits and the `k` bits above them. -/
def splitLow (k w : ℕ) : BitVec (k + w) ≃ BitVec w × BitVec k where
  toFun y := (y.extractLsb' 0 w, y.extractLsb' w k)
  invFun p := p.2 ++ p.1
  left_inv y := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    split <;> simp_all
    omega
  right_inv p := by
    apply Prod.ext
    · show (p.2 ++ p.1).extractLsb' 0 w = p.1
      rw [BitVec.extractLsb'_append_eq_of_add_le (by omega)]
      exact BitVec.extractLsb'_eq_self
    · show (p.2 ++ p.1).extractLsb' w k = p.2
      rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
      simp

/-- The `w` low bits of a uniform `(k + w)`-bit vector equal a fixed value with probability
`2^-w`. -/
theorem prob_extract (k w : ℕ) (x : BitVec w) :
    Pr[fun y : BitVec (k + w) => y.extractLsb' 0 w = x | ($ᵗ BitVec (k + w))] =
      ((2 : ℝ≥0∞) ^ w)⁻¹ := by
  have hsplit := evalSPMF_map_bijective_uniform_cross (BitVec (k + w))
    (splitLow k w) (splitLow k w).bijective
  have hlow := congrArg (fun distribution => Prod.fst <$> distribution) hsplit
  have heval :
      𝒮[(fun value : BitVec (k + w) => value.extractLsb' 0 w) <$> ($ᵗ BitVec (k + w))] =
        𝒮[$ᵗ BitVec w] := by
    calc
      _ = 𝒮[Prod.fst <$> (splitLow k w <$> ($ᵗ BitVec (k + w)))] := by
        simp only [Functor.map_map, splitLow, Equiv.coe_fn_mk]
      _ = 𝒮[Prod.fst <$> ($ᵗ (BitVec w × BitVec k))] := by
        simpa only [evalSPMF_map] using hlow
      _ = _ := evalSPMF_map_fst_uniformSample_prod
  rw [← probOutput_map]
  rw [probOutput_def, heval]
  change Pr[= x | ($ᵗ BitVec w)] = _
  simp [probOutput_uniformSample, Fintype.card_bitVec]

/-- The two truncation widths of the design (`big/SPEC.md` section 1): 128 bits for nodes, public
keys and the pinned words of a layer digest; 129 bits for slot values. -/
inductive Width where
  | w128
  | w129
  deriving DecidableEq

/-- The number of low answer bits a width keeps. -/
def Width.bits : Width → ℕ
  | .w128 => 128
  | .w129 => 129

/-- The low bits of an oracle answer (`T128`, `T129`). -/
def low (w : Width) (y : BitVec 256) : BitVec w.bits := y.extractLsb' 0 w.bits

/-- A fresh uniform answer has given low bits with probability exactly `2^-w`. -/
theorem prob_low (w : Width) (x : BitVec w.bits) :
    Pr[fun y : BitVec 256 => low w y = x | ($ᵗ BitVec 256)] = ((2 : ℝ≥0∞) ^ w.bits)⁻¹ := by
  cases w with
  | w128 => exact prob_extract 128 128 x
  | w129 => exact prob_extract 127 129 x

/-! ### The probe interface -/

/-- The operations of a blind program over planted sites `D`. -/
inductive Op (D : Type) where
  /-- A private coin. -/
  | coin (n : ℕ)
  /-- A fresh residual answer with no test. -/
  | raw (q : Query)
  /-- Read the planted answer at a site. -/
  | reveal (d : D)
  /-- Silent guess of the `w` low bits of the planted answer at an unseen site. -/
  | guess (d : D) (w : Width) (x : BitVec w.bits)
  /-- Silent guess of the `w` low bits of the planted answers at two different unseen sites. -/
  | guess2 (d₁ d₂ : D) (w : Width) (x₁ x₂ : BitVec w.bits)
  /-- A fresh residual answer, tested against the `w` low bits of the planted answer at a site. -/
  | test (q : Query) (d : D) (w : Width)
  /-- A fresh residual answer, tested against an explicit `w`-bit target. -/
  | testv (q : Query) (w : Width) (target : BitVec w.bits)

/-- What each operation returns to the program. -/
def BlindSpec (D : Type) : OracleSpec (Op D)
  | .coin n => unifSpec.Range n
  | .raw _ => BitVec 256
  | .reveal _ => BitVec 256
  | .guess .. => Unit
  | .guess2 .. => Unit
  | .test .. => BitVec 256
  | .testv .. => BitVec 256

/-- The planted answers: one full 256-bit answer per site. -/
abbrev Table (D : Type) := D → BitVec 256

/-- What the program has read so far. -/
abbrev Record (D : Type) := D → Option (BitVec 256)

variable {D : Type}

/-- The risk of one probe: `2^-w` for a guess or a test, `2^-2w` for a pair guess. -/
noncomputable def risk : Op D → ℝ≥0∞
  | .guess _ w _ => ((2 : ℝ≥0∞) ^ w.bits)⁻¹
  | .guess2 _ _ w _ _ => ((2 : ℝ≥0∞) ^ (2 * w.bits))⁻¹
  | .test _ _ w => ((2 : ℝ≥0∞) ^ w.bits)⁻¹
  | .testv _ w _ => ((2 : ℝ≥0∞) ^ w.bits)⁻¹
  | _ => 0

/-- What the program sees: coins and residual answers are fresh, a reveal reads the table, the
guesses return nothing. No flag. -/
def answer (g : Table D) : QueryImpl (BlindSpec D) ProbComp
  | .coin n => (query (spec := unifSpec) n : ProbComp _)
  | .raw _ => ($ᵗ BitVec 256)
  | .reveal d => pure (g d)
  | .guess .. => pure ()
  | .guess2 .. => pure ()
  | .test .. => ($ᵗ BitVec 256)
  | .testv .. => ($ᵗ BitVec 256)

/-- The effect of one operation and its answer on the record of seen sites and on the bad flag. -/
def next [DecidableEq D] (g : Table D) :
    (op : Op D) → Record D × Bool → (BlindSpec D).Range op → Record D × Bool
  | .coin _, s, _ => s
  | .raw _, s, _ => s
  | .reveal d, (st, bad), _ => (Function.update st d (some (g d)), bad)
  | .guess d w x, (st, bad), _ => (st, bad || ((st d).isNone && decide (low w (g d) = x)))
  | .guess2 d₁ d₂ w x₁ x₂, (st, bad), _ =>
      (st, bad || (decide (d₁ ≠ d₂) && ((st d₁).isNone && ((st d₂).isNone &&
        (decide (low w (g d₁) = x₁) && decide (low w (g d₂) = x₂))))))
  | .test _ d w, (st, bad), y => (st, bad || decide (low w y = low w (g d)))
  | .testv _ w t, (st, bad), y => (st, bad || decide (low w y = t))

/-- The monitored semantics: the program sees `answer`; the record and the silent flag follow
`next`. -/
def monitor [DecidableEq D] (g : Table D) :
    QueryImpl (BlindSpec D) (StateT (Record D × Bool) ProbComp) :=
  fun op s => (fun y => (y, next g op s y)) <$> answer g op

/-- The metered semantics: the program sees `answer`; the risks of its probes are added up. -/
noncomputable def meter (g : Table D) : QueryImpl (BlindSpec D) (StateT ℝ≥0∞ ProbComp) :=
  fun op c => (fun y => (y, c + risk op)) <$> answer g op

/-- The accumulated risk of a run from zero. -/
noncomputable def billed {α : Type} (g : Table D) (p : OracleComp (BlindSpec D) α) :
    ProbComp (α × ℝ≥0∞) :=
  (simulateQ (meter g) p).run 0

theorem monitor_run [DecidableEq D] (g : Table D) (op : Op D) (s : Record D × Bool) :
    (monitor g op).run s = (fun y => (y, next g op s y)) <$> answer g op := rfl

theorem meter_run (g : Table D) (op : Op D) (c : ℝ≥0∞) :
    (meter g op).run c = (fun y => (y, c + risk op)) <$> answer g op := rfl

/-! ### The three semantics show the program the same thing -/

/-- Erasing the record and the flag from a monitored run leaves the plain run. -/
theorem monitor_value [DecidableEq D] {α : Type} (g : Table D) (p : OracleComp (BlindSpec D) α)
    (s : Record D × Bool) :
    Prod.fst <$> (simulateQ (monitor g) p).run s = simulateQ (answer g) p := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind op k ih =>
    rw [run_simulateQ_query_bind, simulateQ_query_bind, monitor_run, bind_map_left, map_bind]
    apply bind_congr; intro y; exact ih y _

/-- Erasing the accumulated risk from a metered run leaves the plain run. -/
theorem meter_value {α : Type} (g : Table D) (p : OracleComp (BlindSpec D) α) (c : ℝ≥0∞) :
    Prod.fst <$> (simulateQ (meter g) p).run c = simulateQ (answer g) p := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind op k ih =>
    rw [run_simulateQ_query_bind, simulateQ_query_bind, meter_run, bind_map_left, map_bind]
    apply bind_congr; intro y; exact ih y _

/-- The meter is additive in its start value. -/
theorem meter_run_add {α : Type} (g : Table D) (p : OracleComp (BlindSpec D) α) (c : ℝ≥0∞) :
    (simulateQ (meter g) p).run c =
      (fun z => (z.1, c + z.2)) <$> (simulateQ (meter g) p).run 0 := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind op k ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, meter_run, meter_run, bind_map_left,
      bind_map_left, map_bind]
    apply bind_congr; intro y
    rw [ih y (c + risk op), ih y (0 + risk op), Functor.map_map]
    congr 1
    funext z
    simp [add_assoc]

theorem billed_pure {α : Type} (g : Table D) (a : α) :
    billed g (pure a : OracleComp (BlindSpec D) α) = pure (a, 0) := by
  simp [billed]

/-- One step of the meter: the answer, then the rest with the risk of the probe added. -/
theorem billed_query_bind {α : Type} (g : Table D) (op : Op D)
    (k : (BlindSpec D).Range op → OracleComp (BlindSpec D) α) :
    billed g ((liftM ((BlindSpec D).query op) : OracleComp (BlindSpec D) _) >>= k) =
      answer g op >>= fun y => (fun z => (z.1, risk op + z.2)) <$> billed g (k y) := by
  unfold billed
  rw [run_simulateQ_query_bind, meter_run, bind_map_left]
  apply bind_congr; intro y
  rw [meter_run_add, zero_add]

/-- The value marginal of `billed` is the plain run. -/
theorem billed_value {α : Type} (g : Table D) (p : OracleComp (BlindSpec D) α) :
    Prod.fst <$> billed g p = simulateQ (answer g) p := meter_value g p 0

/-! ### Pathwise bounds on the accumulated risk

How a concrete handler shows that each of its steps issues probes of bounded total risk: a
postcondition calculus over the metered semantics, whatever the table. -/

/-- One operation of the blind interface, as a program. -/
def ask (op : Op D) : OracleComp (BlindSpec D) ((BlindSpec D).Range op) :=
  liftM ((BlindSpec D).query op)

/-- Every path of `p` adds at most `r` to the meter and ends in a result that satisfies `Post`. -/
def Bounded {β : Type} (g : Table D) (p : OracleComp (BlindSpec D) β) (r : ℝ≥0∞)
    (Post : β → Prop) : Prop :=
  ∀ c : ℝ≥0∞, ∀ z ∈ support ((simulateQ (meter g) p).run c), z.2 ≤ c + r ∧ Post z.1

theorem Bounded.pure {β : Type} (g : Table D) (x : β) (r : ℝ≥0∞) {Post : β → Prop} (h : Post x) :
    Bounded g (pure x : OracleComp (BlindSpec D) β) r Post := by
  intro c z hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨le_self_add, h⟩

theorem Bounded.query_bind {β : Type} (g : Table D) (op : Op D)
    (f : (BlindSpec D).Range op → OracleComp (BlindSpec D) β) (r : ℝ≥0∞) {Post : β → Prop}
    (h : ∀ y, Bounded g (f y) r Post) :
    Bounded g ((liftM ((BlindSpec D).query op) : OracleComp (BlindSpec D) _) >>= f)
      (risk op + r) Post := by
  intro c z hz
  rw [run_simulateQ_query_bind, meter_run, bind_map_left, mem_support_bind_iff] at hz
  obtain ⟨y, _, hz⟩ := hz
  obtain ⟨h1, h2⟩ := h y _ z hz
  exact ⟨h1.trans_eq (add_assoc _ _ _), h2⟩

/-- One probe, then a continuation that is bounded for every answer. -/
theorem Bounded.ask_bind {β : Type} (g : Table D) (op : Op D)
    (f : (BlindSpec D).Range op → OracleComp (BlindSpec D) β) (r : ℝ≥0∞) {Post : β → Prop}
    (h : ∀ y, Bounded g (f y) r Post) : Bounded g (ask op >>= f) (risk op + r) Post :=
  Bounded.query_bind g op f r h

theorem Bounded.mono {β : Type} {g : Table D} {p : OracleComp (BlindSpec D) β} {r r' : ℝ≥0∞}
    {Post Post' : β → Prop} (h : Bounded g p r Post) (hr : r ≤ r')
    (hP : ∀ x, Post x → Post' x) : Bounded g p r' Post' :=
  fun c z hz => ⟨(h c z hz).1.trans (add_le_add le_rfl hr), hP _ (h c z hz).2⟩

/-- `Bounded.ask_bind` with the total stated as an inequality. -/
theorem Bounded.ask_le {β : Type} (g : Table D) (op : Op D)
    (f : (BlindSpec D).Range op → OracleComp (BlindSpec D) β) (r : ℝ≥0∞) {r' : ℝ≥0∞}
    {Post : β → Prop} (hr : risk op + r ≤ r') (h : ∀ y, Bounded g (f y) r Post) :
    Bounded g (ask op >>= f) r' Post :=
  (Bounded.ask_bind g op f r h).mono hr (fun _ h => h)

/-! ### Invariants of the monitored semantics

How a concrete handler shows what it has read: a postcondition calculus over the monitored
semantics. -/

/-- From every monitor state that satisfies `Pre`, every path of `p` ends in a result and a monitor
state that satisfy `Post`. -/
def Keeps [DecidableEq D] {β : Type} (g : Table D) (p : OracleComp (BlindSpec D) β)
    (Pre : Record D × Bool → Prop) (Post : β → Record D × Bool → Prop) : Prop :=
  ∀ st, Pre st → ∀ z ∈ support ((simulateQ (monitor g) p).run st), Post z.1 z.2

theorem Keeps.pure [DecidableEq D] {β : Type} (g : Table D) (x : β)
    {Pre : Record D × Bool → Prop} {Post : β → Record D × Bool → Prop}
    (h : ∀ st, Pre st → Post x st) :
    Keeps g (pure x : OracleComp (BlindSpec D) β) Pre Post := by
  intro st hst z hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact h st hst

/-- One operation, then a continuation: the intermediate condition holds after the operation's
effect `next`, for every answer the operation can give. -/
theorem Keeps.ask_bind [DecidableEq D] {β : Type} (g : Table D) (op : Op D)
    (f : (BlindSpec D).Range op → OracleComp (BlindSpec D) β)
    {Pre : Record D × Bool → Prop} (Mid : (BlindSpec D).Range op → Record D × Bool → Prop)
    {Post : β → Record D × Bool → Prop}
    (h1 : ∀ st y, Pre st → y ∈ support (answer g op) → Mid y (next g op st y))
    (h2 : ∀ y, Keeps g (f y) (Mid y) Post) : Keeps g (ask op >>= f) Pre Post := by
  intro st hst z hz
  unfold ask at hz
  rw [run_simulateQ_query_bind, monitor_run, bind_map_left, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  exact h2 y _ (h1 st y hst hy) z hz

/-- Only a reveal adds a site to the record. -/
theorem next_record [DecidableEq D] (g : Table D) (op : Op D) (st : Record D × Bool)
    (y : (BlindSpec D).Range op) (d : D) (h : (next g op st y).1 d ≠ none) :
    st.1 d ≠ none ∨ op = .reveal d := by
  obtain ⟨st1, b⟩ := st
  cases op with
  | reveal e =>
    by_cases he : d = e
    · exact Or.inr (by rw [he])
    · exact Or.inl (by simpa [next, Function.update_of_ne he] using h)
  | coin n => exact Or.inl h
  | raw q => exact Or.inl h
  | guess e w x => exact Or.inl h
  | guess2 e₁ e₂ w x₁ x₂ => exact Or.inl h
  | test q e w => exact Or.inl h
  | testv q w t => exact Or.inl h

/-! ### A fixed residual function

The same interface when the residual oracle is one fixed function `base : Hash` instead of fresh
samples. This is the semantics in which a blind game is compared, table by table and residual by
residual, with the real planted oracle (`Sec/BlindOneKeySound`). It is NOT connected here to
`monitor`: that needs the freshness bookkeeping of the lazy residual oracle (the reference's
`ShrincsSecurityBlindMemo`). -/

/-- What the program sees when the residual oracle is the function `base`: coins are real coins;
`raw q`, `test q _ _` and `testv q _ _` return `base q`; a reveal reads the table; the guesses
return nothing. -/
def answerFixed (g : Table D) (base : Hash) : QueryImpl (BlindSpec D) ProbComp
  | .coin n => (query (spec := unifSpec) n : ProbComp _)
  | .raw q => pure (base q)
  | .reveal d => pure (g d)
  | .guess .. => pure ()
  | .guess2 .. => pure ()
  | .test q _ _ => pure (base q)
  | .testv q _ _ => pure (base q)

/-- The monitored semantics over a fixed residual function: the program sees `answerFixed`; the
record and the silent flag follow the same `next` as in `monitor`. -/
def fixed [DecidableEq D] (g : Table D) (base : Hash) :
    QueryImpl (BlindSpec D) (StateT (Record D × Bool) ProbComp) :=
  fun op s => (fun y => (y, next g op s y)) <$> answerFixed g base op

theorem fixed_run [DecidableEq D] (g : Table D) (base : Hash) (op : Op D)
    (s : Record D × Bool) :
    (fixed g base op).run s = (fun y => (y, next g op s y)) <$> answerFixed g base op := rfl

theorem mem_answerFixed_raw {g : Table D} {base : Hash} {q : Query} {y : BitVec 256}
    (h : y ∈ support (answerFixed g base (.raw q))) : y = base q := by
  simpa [answerFixed] using h

theorem mem_answerFixed_reveal {g : Table D} {base : Hash} {d : D} {y : BitVec 256}
    (h : y ∈ support (answerFixed g base (.reveal d))) : y = g d := by
  simpa [answerFixed] using h

theorem mem_answerFixed_test {g : Table D} {base : Hash} {q : Query} {d : D} {w : Width}
    {y : BitVec 256} (h : y ∈ support (answerFixed g base (.test q d w))) : y = base q := by
  simpa [answerFixed] using h

theorem mem_answerFixed_testv {g : Table D} {base : Hash} {q : Query} {w : Width}
    {t : BitVec w.bits} {y : BitVec 256}
    (h : y ∈ support (answerFixed g base (.testv q w t))) : y = base q := by
  simpa [answerFixed] using h

/-- No operation lowers the flag. -/
theorem next_flag [DecidableEq D] (g : Table D) (op : Op D) (st : Record D × Bool)
    (y : (BlindSpec D).Range op) (h : st.2 = true) : (next g op st y).2 = true := by
  obtain ⟨st1, b⟩ := st
  cases op <;> simp_all [next]

/-- **The flag is sticky.** A run that starts flagged ends flagged. -/
theorem fixed_sticky [DecidableEq D] {β : Type} (g : Table D) (base : Hash)
    (p : OracleComp (BlindSpec D) β) (st : Record D × Bool) (h : st.2 = true) :
    ∀ z ∈ support ((simulateQ (fixed g base) p).run st), z.2.2 = true := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure x =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact h
  | query_bind op k ih =>
    intro z hz
    rw [run_simulateQ_query_bind, fixed_run, bind_map_left, mem_support_bind_iff] at hz
    obtain ⟨y, _, hz⟩ := hz
    exact ih y _ (next_flag g op st y h) z hz

/-- From every monitor state that satisfies `Pre`, every path of `p` over the fixed residual
function ends in a result and a monitor state that satisfy `Post`. -/
def KeepsFixed [DecidableEq D] {β : Type} (g : Table D) (base : Hash)
    (p : OracleComp (BlindSpec D) β) (Pre : Record D × Bool → Prop)
    (Post : β → Record D × Bool → Prop) : Prop :=
  ∀ st, Pre st → ∀ z ∈ support ((simulateQ (fixed g base) p).run st), Post z.1 z.2

theorem KeepsFixed.pure [DecidableEq D] {β : Type} (g : Table D) (base : Hash) (x : β)
    {Pre : Record D × Bool → Prop} {Post : β → Record D × Bool → Prop}
    (h : ∀ st, Pre st → Post x st) :
    KeepsFixed g base (pure x : OracleComp (BlindSpec D) β) Pre Post := by
  intro st hst z hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact h st hst

/-- One operation, then a continuation: the intermediate condition holds after the operation's
effect `next`, for every answer the operation can give over the fixed residual function. -/
theorem KeepsFixed.ask_bind [DecidableEq D] {β : Type} (g : Table D) (base : Hash) (op : Op D)
    (f : (BlindSpec D).Range op → OracleComp (BlindSpec D) β)
    {Pre : Record D × Bool → Prop} (Mid : (BlindSpec D).Range op → Record D × Bool → Prop)
    {Post : β → Record D × Bool → Prop}
    (h1 : ∀ st y, Pre st → y ∈ support (answerFixed g base op) → Mid y (next g op st y))
    (h2 : ∀ y, KeepsFixed g base (f y) (Mid y) Post) :
    KeepsFixed g base (ask op >>= f) Pre Post := by
  intro st hst z hz
  unfold ask at hz
  rw [run_simulateQ_query_bind, fixed_run, bind_map_left, mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz⟩ := hz
  exact h2 y _ (h1 st y hst hy) z hz

/-! ### Resampling a hidden coordinate -/

/-- In a speculative table, the seen entries are fixed; a hidden coordinate falls through to the raw
table and can be resampled without informing the program. -/
def table (seen : Record D) (raw : Table D) : Table D := fun d => (seen d).getD (raw d)

theorem seen_update [DecidableEq D] (seen : Record D) (g : Table D) (d : D) (v : BitVec 256)
    (fresh : seen d = none) :
    table seen (Function.update g d v) = table (Function.update seen d (some v)) g := by
  funext e
  by_cases h : e = d
  · subst e; simp [table, fresh]
  · simp [table, Function.update_of_ne h]

section Uniform

variable [Fintype D] [DecidableEq D] [SampleableType (Table D)]

/-- A coordinate of a uniform table can be replaced by a fresh uniform value. -/
theorem resample {α : Type} (d : D) (k : Table D → ProbComp α) :
    𝒮[do let v ← $ᵗ BitVec 256; let g ← $ᵗ Table D; k (Function.update g d v)] =
      𝒮[($ᵗ Table D) >>= k] := by
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) d
  have he := congrArg (fun m => m >>= fun t => 𝒮[k t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

/-- One coordinate of a uniform table is a uniform answer. -/
theorem cell_uniform (d : D) :
    𝒮[(fun g : Table D => g d) <$> ($ᵗ Table D)] = 𝒮[$ᵗ BitVec 256] := by
  have he := resample d (fun g : Table D => (pure (g d) : ProbComp (BitVec 256)))
  simp only [Function.update_self] at he
  rw [map_eq_bind_pure_comp]
  change 𝒮[($ᵗ Table D) >>= fun g => (pure (g d) : ProbComp (BitVec 256))] = _
  rw [← he]
  apply evalSPMF_ext
  intro y
  rw [probOutput_bind_bind_swap]
  simp only [bind_pure, probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]

/-- A fixed guess of the low bits of one hidden coordinate is right with probability `2^-w`. -/
theorem coordinate (d : D) (w : Width) (x : BitVec w.bits) :
    Pr[fun g : Table D => low w (g d) = x | ($ᵗ Table D)] = ((2 : ℝ≥0∞) ^ w.bits)⁻¹ := by
  rw [← prob_low w x]
  have h : Pr[fun g : Table D => low w (g d) = x | ($ᵗ Table D)] =
      Pr[fun y : BitVec 256 => low w y = x | (fun g : Table D => g d) <$> ($ᵗ Table D)] := by
    rw [probEvent_map]; rfl
  rw [h, probEvent_def, cell_uniform, ← probEvent_def]

/-- A fixed guess of the low bits of two different hidden coordinates is right with probability
`2^-2w`. -/
theorem coordinate2 {d₁ d₂ : D} (hne : d₁ ≠ d₂) (w : Width) (x₁ x₂ : BitVec w.bits) :
    Pr[fun g : Table D => low w (g d₁) = x₁ ∧ low w (g d₂) = x₂ | ($ᵗ Table D)] =
      ((2 : ℝ≥0∞) ^ (2 * w.bits))⁻¹ := by
  classical
  have hup := evalSPMF_uniformSample_bind_update (D := D) (R := BitVec 256) d₁
  rw [probEvent_def, ← hup, ← probEvent_def, probEvent_bind_eq_expectedValue]
  have inner (v : BitVec 256) :
      Pr[fun g : Table D => low w (g d₁) = x₁ ∧ low w (g d₂) = x₂ |
        (($ᵗ Table D) >>= fun g => (pure (Function.update g d₁ v) : ProbComp (Table D)))] =
      (if low w v = x₁ then 1 else 0) * ((2 : ℝ≥0∞) ^ w.bits)⁻¹ := by
    have hmap : (($ᵗ Table D) >>= fun g => (pure (Function.update g d₁ v) : ProbComp (Table D))) =
        (fun g : Table D => Function.update g d₁ v) <$> ($ᵗ Table D) := by
      rw [map_eq_bind_pure_comp]; rfl
    rw [hmap, probEvent_map]
    by_cases hv : low w v = x₁
    · rw [if_pos hv, one_mul, ← coordinate d₂ w x₂]
      apply probEvent_ext
      intro g _
      simp [Function.update_self, Function.update_of_ne (Ne.symm hne), hv]
    · rw [if_neg hv, zero_mul]
      apply probEvent_eq_zero
      intro g _ hg
      apply hv
      simpa [Function.update_self] using hg.1
  simp only [inner]
  rw [expectedValue_mul_const, expectedValue_ite_one, prob_low]
  rw [← ENNReal.mul_inv (by simp) (by simp), ← pow_add, two_mul]

/-! ### The charged bound -/

private theorem same_mean {α : Type} {p q : ProbComp α} (e : 𝒮[p] = 𝒮[q]) (f : α → ℝ≥0∞) :
    expectedValue p f = expectedValue q f := expectedValue_congr (evalSPMF_ext_iff.mp e) f

private theorem mean_shift {α : Type} (r : ℝ≥0∞) (m : ProbComp (α × ℝ≥0∞)) :
    expectedValue ((fun z : α × ℝ≥0∞ => (z.1, r + z.2)) <$> m) (fun z => z.2) =
      r + expectedValue m (fun z => z.2) := by
  rw [expectedValue_map]
  change expectedValue m (fun x => (fun _ => r) x + (fun z : α × ℝ≥0∞ => z.2) x) = _
  rw [expectedValue_add, expectedValue_const probFailure_eq_zero]

omit [Fintype D] [DecidableEq D] in
private theorem rhs_const {α β : Type} (A : ProbComp β) (r : ℝ≥0∞)
    (B : Table D → β → ProbComp (α × ℝ≥0∞)) :
    expectedValue (($ᵗ Table D) >>= fun g => A >>= fun y =>
        (fun z : α × ℝ≥0∞ => (z.1, r + z.2)) <$> B g y) (fun z => z.2) =
      r + expectedValue A (fun y => expectedValue (($ᵗ Table D) >>= fun g => B g y)
        (fun z => z.2)) := by
  rw [same_mean (evalSPMF_bind_bind_swap _ _ _) _, expectedValue_bind]
  have h : ∀ y, expectedValue (($ᵗ Table D) >>= fun g =>
        (fun z : α × ℝ≥0∞ => (z.1, r + z.2)) <$> B g y) (fun z => z.2) =
      r + expectedValue (($ᵗ Table D) >>= fun g => B g y) (fun z => z.2) := by
    intro y
    rw [← map_bind, mean_shift]
  simp only [h]
  change expectedValue A (fun y => (fun _ => r) y +
    (fun y => expectedValue (($ᵗ Table D) >>= fun g => B g y) (fun z => z.2)) y) = _
  rw [expectedValue_add, expectedValue_const probFailure_eq_zero]

omit [Fintype D] [DecidableEq D] in
/-- A step whose answer does not depend on the table and which neither flags nor reveals. -/
private theorem step_plain {α β : Type} (A : ProbComp β) (r : ℝ≥0∞)
    (K : Table D → β → ProbComp (α × Record D × Bool))
    (B : Table D → β → ProbComp (α × ℝ≥0∞))
    (h : ∀ y, Pr[fun z => z.2.2 = true | ($ᵗ Table D) >>= fun g => K g y] ≤
      expectedValue (($ᵗ Table D) >>= fun g => B g y) (fun z => z.2)) :
    Pr[fun z => z.2.2 = true | ($ᵗ Table D) >>= fun g => A >>= fun y => K g y] ≤
      expectedValue (($ᵗ Table D) >>= fun g => A >>= fun y =>
        (fun z : α × ℝ≥0∞ => (z.1, r + z.2)) <$> B g y) (fun z => z.2) := by
  rw [probEvent_bind_bind_swap, probEvent_bind_eq_expectedValue, rhs_const]
  exact (expectedValue_mono _ h).trans le_add_self

/-- A fresh answer hits a target fixed before it is drawn with probability `2^-w`. -/
private theorem fresh_step {α : Type} (w : Width) (target : BitVec w.bits)
    (k : BitVec 256 → Bool → ProbComp α) (ev : α → Prop) :
    Pr[ev | (($ᵗ BitVec 256) >>= fun y => k y (decide (low w y = target)))] ≤
      ((2 : ℝ≥0∞) ^ w.bits)⁻¹ + Pr[ev | (($ᵗ BitVec 256) >>= fun y => k y false)] := by
  classical
  rw [← prob_low w target, probEvent_bind_eq_tsum, probEvent_bind_eq_tsum,
    probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro y
  by_cases hit : low w y = target
  · simp only [hit, if_true, decide_true]
    exact (mul_le_of_le_one_right zero_le probEvent_le_one).trans le_self_add
  · simp only [hit, if_false, decide_false, zero_add]; exact le_rfl

omit [Fintype D] [DecidableEq D] in
/-- A step that draws a fresh answer and silently tests it against a target that may depend on the
table. -/
private theorem step_test {α : Type} (w : Width) (target : Table D → BitVec w.bits)
    (K : Table D → BitVec 256 → Bool → ProbComp (α × Record D × Bool))
    (B : Table D → BitVec 256 → ProbComp (α × ℝ≥0∞))
    (h : ∀ y, Pr[fun z => z.2.2 = true | ($ᵗ Table D) >>= fun g => K g y false] ≤
      expectedValue (($ᵗ Table D) >>= fun g => B g y) (fun z => z.2)) :
    Pr[fun z => z.2.2 = true | ($ᵗ Table D) >>= fun g => ($ᵗ BitVec 256) >>= fun y =>
        K g y (decide (low w y = target g))] ≤
      expectedValue (($ᵗ Table D) >>= fun g => ($ᵗ BitVec 256) >>= fun y =>
        (fun z : α × ℝ≥0∞ => (z.1, ((2 : ℝ≥0∞) ^ w.bits)⁻¹ + z.2)) <$> B g y) (fun z => z.2) := by
  rw [probEvent_bind_eq_expectedValue, rhs_const]
  calc expectedValue ($ᵗ Table D) (fun g => Pr[fun z => z.2.2 = true |
          ($ᵗ BitVec 256) >>= fun y => K g y (decide (low w y = target g))])
      ≤ expectedValue ($ᵗ Table D) (fun g => (fun _ => ((2 : ℝ≥0∞) ^ w.bits)⁻¹) g +
          (fun g => Pr[fun z => z.2.2 = true | ($ᵗ BitVec 256) >>= fun y => K g y false]) g) :=
        expectedValue_mono _ fun g => fresh_step w (target g) (K g) _
    _ = ((2 : ℝ≥0∞) ^ w.bits)⁻¹ + Pr[fun z => z.2.2 = true |
          ($ᵗ Table D) >>= fun g => ($ᵗ BitVec 256) >>= fun y => K g y false] := by
        rw [expectedValue_add, expectedValue_const probFailure_eq_zero,
          ← probEvent_bind_eq_expectedValue]
    _ = ((2 : ℝ≥0∞) ^ w.bits)⁻¹ + expectedValue ($ᵗ BitVec 256) (fun y =>
          Pr[fun z => z.2.2 = true | ($ᵗ Table D) >>= fun g => K g y false]) := by
        rw [probEvent_bind_bind_swap, probEvent_bind_eq_expectedValue]
    _ ≤ _ := add_le_add le_rfl (expectedValue_mono _ h)

omit [Fintype D] [DecidableEq D] in
/-- A step that silently raises the flag on a table event of probability at most `r`. -/
private theorem step_guess {α : Type} (hit : Table D → Bool) (r : ℝ≥0∞)
    (hr : Pr[fun g => hit g = true | ($ᵗ Table D)] ≤ r)
    (K : Table D → Bool → ProbComp (α × Record D × Bool))
    (B : Table D → ProbComp (α × ℝ≥0∞))
    (h : Pr[fun z => z.2.2 = true | ($ᵗ Table D) >>= fun g => K g false] ≤
      expectedValue (($ᵗ Table D) >>= B) (fun z => z.2)) :
    Pr[fun z => z.2.2 = true | ($ᵗ Table D) >>= fun g => K g (hit g)] ≤
      r + expectedValue (($ᵗ Table D) >>= B) (fun z => z.2) := by
  classical
  refine le_trans ?_ (add_le_add hr h)
  rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum, probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro g
  cases hb : hit g with
  | true =>
    simp only [if_true]
    exact (mul_le_of_le_one_right zero_le probEvent_le_one).trans le_self_add
  | false =>
    simp only [Bool.false_eq_true, if_false, zero_add]; exact le_rfl

private theorem guess_hit (st : Record D) (d : D) (w : Width) (x : BitVec w.bits) :
    Pr[fun g : Table D => ((st d).isNone && decide (low w (table st g d) = x)) = true |
      ($ᵗ Table D)] ≤ ((2 : ℝ≥0∞) ^ w.bits)⁻¹ := by
  cases hd : st d with
  | some v => simp
  | none =>
    simp only [Option.isNone_none, Bool.true_and, decide_eq_true_eq, table, hd, Option.getD_none]
    exact (coordinate d w x).le

private theorem guess2_hit (st : Record D) (d₁ d₂ : D) (w : Width) (x₁ x₂ : BitVec w.bits) :
    Pr[fun g : Table D => (decide (d₁ ≠ d₂) && ((st d₁).isNone && ((st d₂).isNone &&
        (decide (low w (table st g d₁) = x₁) && decide (low w (table st g d₂) = x₂))))) = true |
      ($ᵗ Table D)] ≤ ((2 : ℝ≥0∞) ^ (2 * w.bits))⁻¹ := by
  by_cases hne : d₁ = d₂
  · simp [hne]
  · cases h1 : st d₁ with
    | some v => simp
    | none =>
      cases h2 : st d₂ with
      | some v => simp
      | none =>
        simp only [ne_eq, hne, not_false_eq_true, decide_true, Option.isNone_none, Bool.true_and,
          Bool.and_eq_true, decide_eq_true_eq, table, h1, h2, Option.getD_none]
        exact (coordinate2 hne w x₁ x₂).le

/-- **The charged bound.** For a uniform hidden table (seen entries fixed by `st`), the probability
that a blind run raises the silent flag is at most the expected sum of the risks of its probes.
Reveals, repetitions and the choice of every later operation may depend on all earlier answers. -/
theorem charged {α : Type} (p : OracleComp (BlindSpec D) α) (st : Record D) :
    Pr[fun z => z.2.2 = true | (($ᵗ Table D) >>= fun g =>
        (simulateQ (monitor (table st g)) p).run (st, false))] ≤
      expectedValue (($ᵗ Table D) >>= fun g => billed (table st g) p) (fun z => z.2) := by
  classical
  induction p using OracleComp.inductionOn generalizing st with
  | pure a => simp [billed]
  | query_bind op k ih =>
    simp only [run_simulateQ_query_bind, billed_query_bind, monitor_run]
    cases op with
    | coin n =>
      simp only [answer, next, bind_map_left]
      exact step_plain (query (spec := unifSpec) n : ProbComp _) _
        (fun g y => (simulateQ (monitor (table st g)) (k y)).run (st, false))
        (fun g y => billed (table st g) (k y)) (fun y => ih y st)
    | raw q =>
      simp only [answer, next, bind_map_left]
      exact step_plain ($ᵗ BitVec 256) _
        (fun g y => (simulateQ (monitor (table st g)) (k y)).run (st, false))
        (fun g y => billed (table st g) (k y)) (fun y => ih y st)
    | reveal d =>
      simp only [answer, next, map_pure, pure_bind]
      cases hd : st d with
      | some v =>
        have hv (g : Table D) : table st g d = v := by simp [table, hd]
        have hu : Function.update st d (some v) = st := by
          funext e; by_cases he : e = d <;> simp [he, hd, Function.update_of_ne]
        simp only [hv, hu]
        rw [← map_bind, mean_shift]
        exact (ih v st).trans le_add_self
      | none =>
        let K := fun g : Table D => (simulateQ (monitor (table st g)) (k (table st g d))).run
          (Function.update st d (some (table st g d)), false)
        let L := fun g : Table D => (fun z : α × ℝ≥0∞ => (z.1, risk (Op.reveal d) + z.2)) <$>
          billed (table st g) (k (table st g d))
        change Pr[(fun z => z.2.2 = true) | (($ᵗ Table D) >>= K)] ≤
          expectedValue (($ᵗ Table D) >>= L) (fun z => z.2)
        rw [probEvent_def, ← resample d K, ← probEvent_def, ← same_mean (resample d L) _,
          probEvent_bind_eq_expectedValue, expectedValue_bind]
        apply expectedValue_mono
        intro v
        have hv (g : Table D) : table st (Function.update g d v) d = v := by simp [table, hd]
        simp only [K, L, hv, seen_update _ _ _ _ hd]
        rw [← map_bind, mean_shift]
        exact (ih v (Function.update st d (some v))).trans le_add_self
    | guess d w x =>
      simp only [answer, next, map_pure, pure_bind, Bool.false_or]
      rw [← map_bind, mean_shift]
      exact step_guess (fun g => (st d).isNone && decide (low w (table st g d) = x)) _
        (guess_hit st d w x)
        (fun g b => (simulateQ (monitor (table st g)) (k ())).run (st, b))
        (fun g => billed (table st g) (k ())) (ih () st)
    | guess2 d₁ d₂ w x₁ x₂ =>
      simp only [answer, next, map_pure, pure_bind, Bool.false_or]
      rw [← map_bind, mean_shift]
      exact step_guess (fun g => decide (d₁ ≠ d₂) && ((st d₁).isNone && ((st d₂).isNone &&
          (decide (low w (table st g d₁) = x₁) && decide (low w (table st g d₂) = x₂))))) _
        (guess2_hit st d₁ d₂ w x₁ x₂)
        (fun g b => (simulateQ (monitor (table st g)) (k ())).run (st, b))
        (fun g => billed (table st g) (k ())) (ih () st)
    | test q d w =>
      simp only [answer, next, bind_map_left, Bool.false_or]
      exact step_test w (fun g => low w (table st g d))
        (fun g y b => (simulateQ (monitor (table st g)) (k y)).run (st, b))
        (fun g y => billed (table st g) (k y)) (fun y => ih y st)
    | testv q w t =>
      simp only [answer, next, bind_map_left, Bool.false_or]
      exact step_test w (fun _ => t)
        (fun g y b => (simulateQ (monitor (table st g)) (k y)).run (st, b))
        (fun g y => billed (table st g) (k y)) (fun y => ih y st)

/-- The charged bound from the empty record: nothing is seen at the start. -/
theorem from_empty {α : Type} (p : OracleComp (BlindSpec D) α) :
    Pr[fun z => z.2.2 = true | (($ᵗ Table D) >>= fun g =>
        (simulateQ (monitor g) p).run (fun _ => none, false))] ≤
      expectedValue (($ᵗ Table D) >>= fun g => billed g p) (fun z => z.2) :=
  charged p (fun _ => none)

end Uniform

end ShrincsGolfCandidate.BigRung.Sec.BlindRates

#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindRates.prob_low
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindRates.coordinate2
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindRates.charged
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindRates.from_empty
