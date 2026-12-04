import ShrincsGolfCandidate.Bgs4.Scan.Find
import ShrincsGolfCandidate.Bgs4.Scan.KeygenCalls
import ShrincsGolfCandidate.Bgs4.Security.Discount
import ShrincsGolfCandidate.Bgs4.CompactProjection

/-!
# Ideal security of the 2,996-byte scan scheme

A short adversary `A` against `ScanSpec.programs` is turned into a long adversary
`reduceScan A` against `Scheme.idealProgram`: signing answers are packed with `ScanWire.pack`,
and on a final short forgery `(msg, s)` the long adversary runs `scanFind (msg, pk, s)` (the
same hash calls as the scan verifier) and submits `(msg, ScanWire.expandAt j s)`.

Under every fixed hash, an accepted fresh short forgery yields an accepted fresh long forgery,
and the long game spends at most `VERIFY_MAX_BLOCKS = 2441` more hash calls (one long
verification). Key generation alone spends at least `2441` calls, so the discounted base bound
`(Q + 2441 - 2441) / 2^127` closes the argument.
-/

namespace ShrincsGolfCandidate.Bgs4.ScanSecurity
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.CompactProjection
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

/-- Lift a hash computation into an adversary computation (hash queries as `.inl (.inr q)`). -/
def liftHash {sz : Sizes} {α : Type} (c : OracleComp HashSpec α) : AdvC sz α :=
  OracleComp.construct (fun x => pure x)
    (fun q _ k => (liftM ((World + SigningSpec sz).query (.inl (.inr q))) : AdvC sz _) >>= k) c

theorem interaction_liftHash {sz : Sizes} {α : Type} (p : Programs sz) (sk : SecretKey)
    (c : OracleComp HashSpec α) :
    interaction p sk (liftHash c) =
      (fun x => (x, ([] : SigningLog sz))) <$> (liftM c : OracleComp World α) := by
  induction c using OracleComp.inductionOn with
  | pure x => simp [liftHash, interaction_pure]
  | query_bind q k ih =>
    change interaction p sk ((liftM ((World + SigningSpec sz).query (.inl (.inr q))) : AdvC sz _) >>=
      fun v => liftHash (k v)) = _
    rw [interaction_world, liftM_bind, map_bind]
    change _ = (liftM (World.query (.inr q)) : OracleComp World _) >>= _
    exact bind_congr fun v => ih v

theorem interaction_bind {sz : Sizes} {α β : Type} (p : Programs sz) (sk : SecretKey)
    (a : AdvC sz α) (f : α → AdvC sz β) :
    interaction p sk (a >>= f) =
      interaction p sk a >>= fun z =>
        (fun w => (w.1, z.2 ++ w.2)) <$> interaction p sk (f z.1) := by
  unfold interaction
  rw [simulateQ_bind]
  rfl

theorem interaction_map {sz : Sizes} {α β : Type} (p : Programs sz) (sk : SecretKey)
    (g : α → β) (a : AdvC sz α) :
    interaction p sk (g <$> a) = (fun z => (g z.1, z.2)) <$> interaction p sk a := by
  rw [map_eq_bind_pure_comp, interaction_bind, map_eq_bind_pure_comp]
  apply bind_congr
  intro z
  simp [interaction_pure]

/-! ### The reduction -/

/-- On a short forgery, find the scan offsets and submit the expanded long signature. -/
def scanPost (pk : PublicKey) :
    Option (Forgery ScanSpec.sizes) → AdvC bgs4Sizes (Option (Forgery bgs4Sizes))
  | none => pure none
  | some f =>
      (fun oj => oj.map fun j =>
          (⟨f.message, ScanWire.expandAt j f.signature⟩ : Forgery bgs4Sizes)) <$>
        liftHash (scanFind (f.message, pk, f.signature))

/-- The long adversary built from a short one. -/
def reduceScan (adv : Adversary ScanSpec.sizes) : Adversary bgs4Sizes :=
  fun pk => translate (L := bgs4Sizes) (S := ScanSpec.sizes) ScanWire.pack (adv pk) >>= scanPost pk

/-- The short game's final step after the shared phase. -/
def shortEndScan : Context bgs4Sizes ScanSpec.sizes → OracleComp HashSpec Bool
  | some (pk, some f, log) => do
      let ok ← checkForgery ScanSpec.programs pk
        (projectLog (L := bgs4Sizes) (S := ScanSpec.sizes) ScanWire.pack log) f
      return decide (projectLog (L := bgs4Sizes) (S := ScanSpec.sizes) ScanWire.pack log).WithinLifetime
        && ok
  | _ => pure false

/-- The long game's final step after the shared phase: the long adversary's offset search,
    then the long verification. -/
def longEndScan : Context bgs4Sizes ScanSpec.sizes → OracleComp HashSpec Bool
  | some (pk, some f, log) => do
      let oj ← scanFind (f.message, pk, f.signature)
      match oj with
      | none => pure false
      | some j => do
          let ok ← checkForgery idealProgram pk log ⟨f.message, ScanWire.expandAt j f.signature⟩
          return decide log.WithinLifetime && ok
  | _ => pure false

theorem scan_handlers (sk : SecretKey) :
    handlers ScanSpec.programs sk =
      handlers (projected (L := bgs4Sizes) (S := ScanSpec.sizes) idealProgram ScanWire.pack
        ScanWire.expand0) sk := by
  unfold handlers signingOracle
  rfl

theorem short_game_scan (adv : Adversary ScanSpec.sizes) :
    game ScanSpec.programs adv =
      sharedPhase idealProgram ScanWire.pack adv >>= fun z => liftM (shortEndScan z) := by
  unfold game sharedPhase
  rw [bind_assoc]
  apply bind_congr; intro sk
  rw [bind_assoc]
  change ((liftM (idealProgram .keygen sk) : OracleComp World _) >>= _) = _
  apply bind_congr; rintro (_|pk)
  · rfl
  · change (interaction ScanSpec.programs sk (adv pk) >>= _) = _
    rw [show interaction ScanSpec.programs sk (adv pk) =
        interaction (projected (L := bgs4Sizes) (S := ScanSpec.sizes) idealProgram ScanWire.pack
          ScanWire.expand0) sk (adv pk) by unfold interaction; rw [scan_handlers]]
    rw [interaction_translate, bind_map_left, bind_assoc]
    apply bind_congr; rintro ⟨(_|f), log⟩ <;> simp [shortEndScan, liftM_pure]

theorem long_game_scan (adv : Adversary ScanSpec.sizes) :
    game idealProgram (reduceScan adv) =
      sharedPhase idealProgram ScanWire.pack adv >>= fun z => liftM (longEndScan z) := by
  unfold game sharedPhase
  rw [bind_assoc]
  apply bind_congr; intro sk
  rw [bind_assoc]
  apply bind_congr; rintro (_|pk)
  · rfl
  · change PublicKey at pk
    change (interaction idealProgram sk (translate (L := bgs4Sizes) (S := ScanSpec.sizes)
      ScanWire.pack (adv pk) >>= scanPost pk) >>= _) = _
    rw [interaction_bind, bind_assoc, bind_assoc]
    apply bind_congr; rintro ⟨(_|f), log⟩
    · simp [scanPost, interaction_pure, longEndScan, liftM_pure]
    · simp only [pure_bind, longEndScan, scanPost]
      rw [interaction_map, interaction_liftHash]
      simp only [Functor.map_map, bind_map_left, liftM_bind]
      apply bind_congr; rintro (_|j)
      · simp [liftM_pure]
      · simp

/-! ### Fixed-hash transfer -/

/-- On every accepted fresh short forgery, the long game accepts the expanded signature, and
    spends at most one long verification (`≤ 2441` calls) more. -/
theorem final_transfer_scan (h : Hash) (ctx : Context bgs4Sizes ScanSpec.sizes)
    (ok : evalWithAnswerFn h (shortEndScan ctx) = true) :
    evalWithAnswerFn h (longEndScan ctx) = true ∧
      calls h (longEndScan ctx) ≤ calls h (shortEndScan ctx) + VERIFY_MAX_BLOCKS := by
  classical
  rcases ctx with _ | ⟨pk, (_|f), log⟩
  · simp [shortEndScan] at ok
  · simp [shortEndScan] at ok
  have win : (projectLog (L := bgs4Sizes) (S := ScanSpec.sizes) ScanWire.pack log).WithinLifetime ∧
      (evalWithAnswerFn h (ScanSpec.verifyScanIdeal (f.message, pk, f.signature))).isSome ∧
      ¬ (projectLog (L := bgs4Sizes) (S := ScanSpec.sizes) ScanWire.pack log).Contains
        f.message f.signature := by
    simpa [shortEndScan, checkForgery, ScanSpec.programs, evalWithAnswerFn_bind,
      evalWithAnswerFn_pure, and_assoc] using ok
  have hacc : evalWithAnswerFn h (ScanSpec.verifyScanIdeal (f.message, pk, f.signature)) = some () := by
    rcases hv : evalWithAnswerFn h (ScanSpec.verifyScanIdeal (f.message, pk, f.signature)) with _ | u
    · rw [hv] at win; simp at win
    · rfl
  obtain ⟨j, hj, hjok, hver⟩ := scanFind_spec h f.message pk f.signature hacc
  have life : log.WithinLifetime := by simpa [SigningLog.WithinLifetime] using win.1
  have fresh : ¬ log.Contains f.message (ScanWire.expandAt j f.signature) := fun hv =>
    win.2.2 (projectLog_contains ScanWire.pack log _ _ _ (ScanWire.pack_expandAt _ j hjok) hv)
  constructor
  · simp [longEndScan, hj, checkForgery, idealProgram, hver, life]
    simpa using fresh
  · have hcv := calls_verifyIdeal_le h (f.message, pk, ScanWire.expandAt j f.signature)
    have hcs := calls_scanFind h (f.message, pk, f.signature)
    simp only [longEndScan, shortEndScan, calls_bind, hj, checkForgery, ScanSpec.programs,
      idealProgram, calls_pure] at hcs ⊢
    omega

theorem transfer_scan (adv : Adversary ScanSpec.sizes) (Q : Nat) :
    Pr[winAt Q | experiment ScanSpec.programs adv] ≤
      Pr[winAt (Q + VERIFY_MAX_BLOCKS) | experiment idealProgram (reduceScan adv)] := by
  apply counted_event_le
  intro h
  change Pr[winAt Q | runFixed h (game ScanSpec.programs adv) 0] ≤
    Pr[winAt (Q + VERIFY_MAX_BLOCKS) | runFixed h (game idealProgram (reduceScan adv)) 0]
  rw [short_game_scan, long_game_scan, runFixed_bind, runFixed_bind]
  simp only [probEvent_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum
  rintro ⟨ctx, u⟩
  apply mul_le_mul' le_rfl
  simp only [runFixed_liftM, probEvent_pure]
  by_cases hs : winAt Q (evalWithAnswerFn h (shortEndScan ctx), u + calls h (shortEndScan ctx))
  · obtain ⟨ok, cost⟩ := final_transfer_scan h ctx hs.1
    have ht : winAt (Q + VERIFY_MAX_BLOCKS)
        (evalWithAnswerFn h (longEndScan ctx), u + calls h (longEndScan ctx)) :=
      ⟨ok, by have := hs.2; dsimp only at this ⊢; omega⟩
    split_ifs
    exact le_rfl
  · simp [hs]

/-- **Ideal security of the 2,996-byte scan scheme.** Every adaptive adversary making at most
    `Q ≥ 1` hash calls in total (key generation, signing and verification included) forges with
    probability at most `Q / 2 ^ 127`. -/
theorem ideal_secure : Security.FiniteTable.IdealSecure ScanSpec.programs := by
  intro adv Q _hQ
  refine (transfer_scan adv Q).trans
    ((Security.Discount.ideal_discounted VERIFY_MAX_BLOCKS (fun h sk => keygen_calls_ge h sk)
      (reduceScan adv) (Q + VERIFY_MAX_BLOCKS)).trans ?_)
  rw [Nat.add_sub_cancel]

end ShrincsGolfCandidate.Bgs4.ScanSecurity
