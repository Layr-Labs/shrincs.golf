import ShrincsGolfCandidate.Match.CovFire
import ShrincsGolfCandidate.Match.CovHalf
import ShrincsGolfCandidate.Match.CovTail
import ShrincsGolfCandidate.Match.CodeWBill
import ShrincsGolfCandidate.Match.WinClose

/-! # The bill at 2,760 (`CovClose.lean`)

The names of `CodeWCovClose.lean` (namespace `KeyW`: weighted middle code, tables `CodeW.Sheet`, firewall `CodeW.Fire`, positions and
digests of `SkelCodec.lean`, numbers `Match2769` of `NumSec.lean`) under the names of the 2,790 proof (namespace `S2769`), so that the files
that import this one keep their text. -/

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.S2769.Security
export ShrincsGolfCandidate.KeyW.Security (tableFacts Btot rateA rateB charges_c Q_MIN numbers betaQ betaQ_le keyCost r97_le halfCost_le any_key)

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal

/-- The firewall with the weighted tables (`CodeWFireNum.gap_tab`, table `CodeW.Fire.tabN`). -/
theorem fireFact : FireFact := KeyW.Security.fireFact tableFacts

theorem strong_key {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (hS : Sheet.Zm ≤ wgt S)
    (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127) : keyCost P A Q ≤ ofQ (betaQ Q) :=
  KeyW.Security.strong_key tableFacts hP hS A hQ

theorem weak_key {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (hS : Sheet.Zw ≤ wgt S)
    (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127) : keyCost P A Q ≤ 5 * ofQ (betaQ Q) :=
  KeyW.Security.weak_key tableFacts hP hS A hQ

/-- **The bill**, with the weighted tables `CodeW.tableFacts`, from the window bill `WinBill94` (`Win/WinBill94.lean`). -/
theorem bill_le (hW : KeyW.Security.WinBill94) {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm Salt GoodDigest)
    (A : Env → Adv Salt Message GoodDigest) (hF : FailLaw σ fails) (hP : ∀ e, IsKey (alive (fails e)) (P e))
    {Q : Nat} (h1 : Q_MIN ≤ Q) (h2 : Q ≤ 2 ^ 127) :
    (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ (1 / 2 ^ 145) ≤ (Q : ℝ≥0∞) / 2 ^ 127 :=
  KeyW.Security.bill_le_of_winBill94 hW tableFacts σ fails P A hF hP h1 h2

end ShrincsGolfCandidate.S2769.Security
