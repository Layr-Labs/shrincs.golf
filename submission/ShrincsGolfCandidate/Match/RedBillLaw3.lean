import ShrincsGolfCandidate.Match.RedPlantOver3
import ShrincsGolfCandidate.Match.CovClose
import ShrincsGolfCandidate.S2795.RedBillGen
import ShrincsGolfCandidate.Match.RedPkFPrice

/-! # `BillLaw.lean`, part 3 (`RedBillLaw3.lean`) -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolfCandidate.S2769.Security (cE HalfBad RootBad)

open ShrincsGolfCandidate.S2795 (Choice.digit)

open ShrincsGolfCandidate.S2795.Red (EdgeSent prfMsgFrame)

open scoped ENNReal

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

/-- D3. **Signing shows more.** -/
theorem rem_reveal {sd' : List GoodDigest} {sw' : Words} (hm : ∀ u, Disclosed sd sw u → Disclosed sd' sw' u) (hp : ∀ t, Pub sd sw t → Pub sd' sw' t)
    (f : Plant → Plant → ℝ≥0∞) (hf : ∀ a b, Seen sd' sw' a b → f a = f b) :
    expectedValue (rem sd sw w0) (fun w => expectedValue (rem sd' sw' w) (f w)) = expectedValue (rem sd sw w0) fun w => f w w :=
  PkE.rem_reveal hm hp f hf

theorem plant_rem (f : Plant → Plant → ℝ≥0∞) (hf : ∀ a b, Seen sd sw a b → f a = f b) :
    expectedValue ($ᵗ Plant) (fun w => expectedValue (rem sd sw w) (f w)) = expectedValue ($ᵗ Plant) fun w => f w w :=
  PkE.plant_rem f hf

/-- B0. **A search below a leaf of layers 1 to 3 succeeds at least half the time**, and fails with a chance that is not tiny: at most `mTop` offers, each accepted with
chance at most `1 / 48000`, and `(1 - 1 / m) ^ m ≥ 1 / 4`. `rem` fixes which of the two holds (`Seen.al`), so it raises the chance of a guess by at most these factors. -/
theorem unsent_alive (w : WotsLeaf) (h0 : w.l.val ≠ 0) : 1 / 2 ≤ Pr[fun f : TimeN → BitVec 256 => (pairU (skipOK w.l.val) (stream f) w).isSome | $ᵗ (TimeN → BitVec 256)] := Leak.alive w h0

theorem unsent_dead (w : WotsLeaf) (h0 : w.l.val ≠ 0) : 1 / 2 ^ 60 ≤ Pr[fun f : TimeN → BitVec 256 => pairU (skipOK w.l.val) (stream f) w = none | $ᵗ (TimeN → BitVec 256)] := Leak.dead w h0

/-- B1. Numbers: room for the guess, at a node and in the message hash; in a failed tree there is nothing to hit, only a guess (`dead_sq`). -/
theorem merkle_sq : mM + 2 * mG ≤ cE := Leak.merkle_sq

theorem wots_sq : mW + 2 * mG ≤ cE := Leak.wots_sq

theorem dead_sq : 2 ^ 60 * mG ≤ cE := Leak.dead_sq

/-- B2. **Two hidden values of a search** (`guess` and `early` of `Law3.lean`): a given pair is the top pair, or an examined input. -/
theorem pair_hidden {t : STree} (ht : ¬ Pub sd sw t) (p : Node × Node) : Pr[fun w => topA (w.sr t) t = some p | rem sd sw w0] ≤ (if (pairA (w0.sr t) t).isSome then 2 else 2 ^ 60) * mG :=
  (PkF.pair_hidden ht p).trans (mul_le_mul_left (PkF.fac_le w0 t) _)

theorem early_hidden (hc : SignedConsistent sd sw) {c : NodeCall} (hk : c.Ok) (ht : ¬ Pub sd sw c.t) :
    Pr[EarlyNode sd sw c | rem sd sw w0] ≤ (if (pairA (w0.sr c.t) c.t).isSome then 2 else 2 ^ 60) * mG :=
  (PkF.early_hidden hc hk ht).trans (mul_le_mul_left (PkF.fac_le w0 c.t) _)

/-- The same for the message calls of a search; rejected pairs count too. -/
theorem msg_hidden (hc : SignedConsistent sd sw) (f : WotsLeaf) (q : Query) (p : Node × Node) (hq : q = msgQ f p.1 p.2) :
    Pr[EarlyMsg sw f q p | rem sd sw w0] ≤ (if (pairA (w0.sr f.sub) f.sub).isSome then 2 else 2 ^ 60) * mG :=
  hq ▸ (PkF.msg_hidden hc f (by decide) p).trans (mul_le_mul_left (PkF.fac_le w0 f.sub) _)

/-- B3. Site calls: as at 2,790, without doubled nodes. -/
theorem site_price (raw : CtrTab) (hk : SkipOk sw) (hc : SignedConsistent sd sw) {q : Query} (h : (frame q).isSome) : price raw sd sw w0 q ≤ cE + cE * surcharge sd :=
  PkE.site_price raw hk hc h

/-- B4. **Calls at matched trees.** -/
theorem node_price (raw : CtrTab) (hk : SkipOk sw) (hc : SignedConsistent sd sw) {q : Query} (h : (nodeFrame q).isSome) :
    price raw sd sw w0 q ≤ cE + cE * surcharge sd :=
  PkF.node_price raw hk hc h

/-- B5. Counter hash, public root, keys, and calls that mean nothing. -/
theorem other_price (raw : CtrTab) (hk : SkipOk sw) (hc : SignedConsistent sd sw) {q : Query} (h : frame q = none) (h' : nodeFrame q = none) :
    price raw sd sw w0 q ≤ cE :=
  PkF.other_price raw hk hc h h'

/-- **The price of one hash call.** -/
theorem query_price (raw : CtrTab) (hk : SkipOk sw) (hc : SignedConsistent sd sw) (w0 : Plant) (q : Query) : price raw sd sw w0 q ≤ cE + cE * surcharge sd := by
  rcases hf : frame q with _ | a
  · rcases hn : nodeFrame q with _ | c
    · exact (other_price raw hk hc hf hn).trans le_self_add
    · exact node_price raw hk hc (by rw [hn]; rfl)
  · exact site_price raw hk hc (by rw [hf]; rfl)

end ShrincsGolfCandidate.S2769.Red
