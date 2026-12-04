/-
GAME-F stream, relay 3: **hops H1-H6 composed** (`Assembly.Parts.transfer` for the blind experiment E7 of
`Sec/AssemblyGame`), from the hop statements of the ingredient streams and four statements of
`Sec/AssemblyStatements`:

    Pr[win ∧ calls ≤ Q | contract's game on the functional programs]
      ≤ Pr[verdict true | uniform key, cut marked game, real implementation, lazy oracle]        H1   (`H1Cut`)
      = Pr[… | uniform key, the game over the split interface, realized, lazy oracle]            `PerHash` with
                                                                                 `SecBase.FiniteTable.shared_ext`
      = Pr[… | uniform key, shared split oracle]                       `PrivateCoupling.realized_eq_shared`
      ≤ Pr[… ∨ key flag | uniform key, private tables]                 H2   `PrivateRate.shared_le_private_flag`
      ≤ E_tape Pr[… ∨ key flag ∨ WIDE | private tables ⊗ layer ⊗ digest on the tape]   H3 + H4 + ODIG split
                                                         (`LayerTape.monitoredLeTapeLayer`, with `RoutedGame`)
      ≤ E_tape Pr[… ∨ key hit on the log ∨ WIDE | GAME-B's honest law of the site adversary]     `BridgeB`
      = E_tape Pr[… | planted table, lazy oracle]                       H5   `Circuit.honest_probEvent`
      ≤ E_tape Pr[… ∨ silent flag | blind site game]                    H6   `disclosure_real_le_blind_law`
      = E_tape Pr[… | E7]                                               `AssemblyRates.lawK_inner`.
-/
import ShrincsGolfCandidate.BigRung.Sec.AssemblyRates
import ShrincsGolfCandidate.BigRung.Sec.LayerTape

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyTransfer

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.Sites
open ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure (Disc slots)
open ShrincsGolfCandidate.BigRung.Sec.TapeDigest (DigestSpec DState digest Row)
open ShrincsGolfCandidate.BigRung.Sec.LayerDigest (LayerSpec LState LKey layer)
open ShrincsGolfCandidate.BigRung.Sec.AssemblyGame
open ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements
open ShrincsGolfCandidate.BigRung.Sec.AssemblyRates

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

/-- The verdict of a result of the cut game is `true`. -/
def Won (r : CutOut) : Prop := r.1.map Prod.fst = some true

/-- The event of E7 that the hops produce: verdict, key hit, WIDE flag, silent flag of the site handler. -/
def hopEvent (z : Out) : Prop :=
  ((Won z.2.1 ∨ PrivateRate.hit z.1 z.2.2.1.1.1 = true) ∨ z.2.2.2.advance = true) ∨ z.2.2.1.1.2.2.2 = true

/-- The game over the split interface. -/
noncomputable def Xsplit (a : Adversary sizes) (Q : ℕ) : OracleComp PrivateCoupling.SplitWorld CutOut :=
  simulateQ (LayerStatements.compile3 nD (LayerStatements.realizeLayer nL)) (Pfull (MGL a Q))

/-- Hops H5 and H6 for one key and one tape: from the private-table world to E7's blind world. -/
theorem split_le_blind (hB : BridgeB) (a : Adversary sizes) (Q : ℕ) (sk : SecretKey) (tape : List Row) :
    Pr[fun z => (Won z.1 ∨ z.2.1.1.2 = true) ∨ z.2.2.advance = true |
        (simulateQ (((PrivateCoupling.monitored false sk).parallelStateT (layer nL)).parallelStateT
          (digest nD)) (Pfull (MGL a Q))).run (((∅, false), LState.init), TapeDigest.init tape)] ≤
      Pr[fun w : CutOut × St7 => hopEvent (sk, w) | combinedK (MGL a Q) tape] := by
  refine (hB CutOut (MGL a Q) sk tape Won).trans ?_
  rw [Circuit.honest_probEvent sites_laws CircuitScheme.order_spec]
  refine (BlindDisclosure.disclosure_real_le_blind_law (a3 (MGL a Q) tape) _).trans ?_
  rw [lawK_inner, probEvent_map]
  exact le_of_eq rfl

/-! ### Generic plumbing (no game inside: nothing to unfold) -/

section Generic

variable {α β γ : Type}

/-- Equal laws give equal probabilities. -/
theorem probEvent_congr_spmf {mx my : ProbComp α} (h : 𝒮[mx] = 𝒮[my]) (p : α → Prop) :
    Pr[p | mx] = Pr[p | my] := by
  rw [probEvent_def, probEvent_def, h]

/-- A probability after a bind, as a mean, with the inner probabilities rewritten. -/
theorem probEvent_bind_congr {mx : ProbComp α} {f : α → ProbComp β} {g : α → ProbComp γ} {p : β → Prop}
    {q : γ → Prop} (h : ∀ x, Pr[p | f x] = Pr[q | g x]) : Pr[p | mx >>= f] = Pr[q | mx >>= g] := by
  rw [probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
  exact congrArg (expectedValue mx) (funext h)

/-- The mean over a stamp `s` of the probability of an event of (stamp, run), run by run `t`, is the
probability of the event in the stamped game, in the mean over `t`. -/
theorem swap_stamp (ms : ProbComp α) (mt : ProbComp β) (C : β → ProbComp γ) (q : α × γ → Prop) :
    expectedValue ms (fun s => expectedValue mt fun t => Pr[fun w => q (s, w) | C t]) =
      expectedValue mt (fun t => Pr[q | ms >>= fun s => (fun w => (s, w)) <$> C t]) := by
  have h1 : Pr[q | ms >>= fun s => mt >>= fun t => (fun w => (s, w)) <$> C t] =
      expectedValue ms (fun s => expectedValue mt fun t => Pr[fun w => q (s, w) | C t]) := by
    rw [probEvent_bind_eq_expectedValue]
    refine congrArg (expectedValue ms) (funext fun s => ?_)
    rw [probEvent_bind_eq_expectedValue]
    refine congrArg (expectedValue mt) (funext fun t => ?_)
    rw [probEvent_map]
    rfl
  have h2 : Pr[q | mt >>= fun t => ms >>= fun s => (fun w => (s, w)) <$> C t] =
      expectedValue mt (fun t => Pr[q | ms >>= fun s => (fun w => (s, w)) <$> C t]) :=
    probEvent_bind_eq_expectedValue _ _ _
  rw [← h1, ← h2]
  exact probEvent_bind_bind_swap _ _ _ _

end Generic

/-- One hash function, then the shared split oracle: for every key, the real cut game against the contract's
lazy oracle has the law of results of the game over the split interface in the world with the shared oracle. -/
theorem real_eq_shared (hPH : PerHash) (a : Adversary sizes) (Q : ℕ) (sk : SecretKey) :
    Pr[Won | (simulateQ Circuit.lazyWorld (simulateQ (realImpl sk) (cutG a Q))).run' ∅] =
      Pr[fun r : CutOut × PrivateCoupling.Cache => Won r.1 |
        (simulateQ (PrivateCoupling.ordinary true sk) (Xsplit a Q)).run ∅] := by
  have h := SecBase.FiniteTable.shared_ext (simulateQ (realImpl sk) (cutG a Q))
    (simulateQ (PrivateCoupling.realize sk) (Xsplit a Q)) (fun H => hPH CutOut (cutG a Q) H sk)
  have h' := probEvent_congr_spmf h Won
  have h3 := PrivateCoupling.realized_eq_shared sk (Xsplit a Q)
  have h4 : Pr[Won | (simulateQ (PrivateCoupling.ordinary true sk) (Xsplit a Q)).run' ∅] =
      Pr[fun r : CutOut × PrivateCoupling.Cache => Won r.1 |
        (simulateQ (PrivateCoupling.ordinary true sk) (Xsplit a Q)).run ∅] := by
    rw [StateT.run'_eq, probEvent_map]
    rfl
  rw [← h4, ← h3]
  exact h'

/-- **Hops H1-H6 composed** (`Assembly.Parts.transfer` for E7). -/
theorem transfer (hH1 : H1Cut) (hPH : PerHash) (hR : RoutedGame) (hB : BridgeB)
    (a : Adversary sizes) (Q : ℕ) (hQ : 1 ≤ Q) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | ShrincsSecurityGame.experiment Skeleton.Spec.program a] ≤
      expectedValue Assembly.tape40 fun t =>
        Pr[fun z => verdict z = some true ∨ keyHit z ∨ advance z ∨ ghost z | law a Q t] := by
  have htape : Assembly.tape40 = TapeDigest.sample (2 ^ 40) := by
    unfold Assembly.tape40
    rfl
  rw [htape]
  refine (hH1 a Q hQ).trans ?_
  have hA : Pr[fun r : CutOut => r.1.map Prod.fst = some true |
        ($ᵗ SecretKey) >>= fun sk =>
          (simulateQ Circuit.lazyWorld (simulateQ (realImpl sk) (cutG a Q))).run' ∅] =
      Pr[fun r : CutOut × PrivateCoupling.Cache => Won r.1 |
        ($ᵗ SecretKey) >>= fun sk =>
          (simulateQ (PrivateCoupling.ordinary true sk) (Xsplit a Q)).run ∅] :=
    probEvent_bind_congr (mx := ($ᵗ SecretKey))
      (f := fun sk => (simulateQ Circuit.lazyWorld (simulateQ (realImpl sk) (cutG a Q))).run' ∅)
      (g := fun sk => (simulateQ (PrivateCoupling.ordinary true sk) (Xsplit a Q)).run ∅)
      (p := fun r : CutOut => r.1.map Prod.fst = some true)
      (q := fun r : CutOut × PrivateCoupling.Cache => Won r.1)
      (fun sk => real_eq_shared hPH a Q sk)
  have hB2 := PrivateRate.shared_le_private_flag (Xsplit a Q) ∅
    (fun r : CutOut × PrivateCoupling.Cache => Won r.1)
  have hC : ∀ sk : SecretKey, Pr[fun r => Won r.1 ∨ r.2.2 = true |
        (simulateQ (PrivateCoupling.monitored false sk) (Xsplit a Q)).run (∅, false)] ≤
      expectedValue (TapeDigest.sample (2 ^ 40)) (fun tape =>
        Pr[fun w : CutOut × St7 => hopEvent (sk, w) | combinedK (MGL a Q) tape]) := by
    intro sk
    have h5 := LayerTape.monitoredLeTapeLayer nD nL TapeHop.digest_cutoff_le sk CutOut (Pfull (MGL a Q))
      (hR a Q) Won (2 ^ 40)
    have h6 := expectedValue_mono (TapeDigest.sample (2 ^ 40)) (fun tape => split_le_blind hB a Q sk tape)
    exact h5.trans h6
  have hD := swap_stamp ($ᵗ SecretKey) (TapeDigest.sample (2 ^ 40))
    (fun tape => combinedK (MGL a Q) tape) hopEvent
  rw [hA]
  refine hB2.trans ?_
  rw [probEvent_bind_eq_expectedValue]
  refine (expectedValue_mono _ hC).trans ?_
  rw [hD]
  refine expectedValue_mono _ fun tape => probEvent_mono'' fun z hz => ?_
  rcases hz with ((hv | hk) | ha) | hs
  · exact Or.inl hv
  · exact Or.inr (Or.inl hk)
  · exact Or.inr (Or.inr (Or.inl ha))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hs)))

end ShrincsGolfCandidate.BigRung.Sec.AssemblyTransfer

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyTransfer.transfer
