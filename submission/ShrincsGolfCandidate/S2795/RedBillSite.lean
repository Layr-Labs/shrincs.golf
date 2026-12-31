import ShrincsGolfCandidate.S2795.RedBillLaw
import ShrincsGolfCandidate.S2795.RedFtsStrike
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Security (HalfBad RootBad cE ofQ)
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open scoped ENNReal
noncomputable def mS : ℝ≥0∞ := fr 1 (2 ^ 128)
noncomputable def mP : ℝ≥0∞ := fr 1 P_F
noncomputable def m1 : ℝ≥0∞ := fr 1 STEP1_RADIX + fr 1 (2 ^ 185)
noncomputable def mC : ℝ≥0∞ := fr 1 CHAIN_RADIX + fr 1 (2 ^ 185)
noncomputable def mM (e : Nat) : ℝ≥0∞ := fr 1 (MERKLE_RADIX e) + fr 1 (2 ^ 184)
noncomputable def mW : ℝ≥0∞ := fr K_HIT_144 (2 ^ 144)
noncomputable def mRep : ℝ≥0∞ := mM 1 / 2 + fr 1 (2 ^ 184)
noncomputable def siteMass : Site → ℝ≥0∞
  | .bgsGuard _ _ _ st => if st.val = 0 then m1 else mC
  | .bgsMerge .. | .bgsEdge .. | .htF .. => mC
  | .bgsNode _ r _ d _ _ => if r.val = 0 ∧ d.val = 0 then mM 0 else mC
  | .bgsMerkle .. | .htLeaf .. => mM 0
  | .htH l _ k _ => mM (htNodeExtra l.val k.val)
noncomputable def labMass : Label → ℝ≥0∞
  | .inl (.inl _) => mS
  | .inl (.inr _) => mP
  | .inr s => siteMass s
variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}
def HiddenMatch (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (s : Site) (xs : List Node) : Prop :=
  (∃ u ∈ parents s, ¬ Disclosed sd sw u) ∧ ∀ (i : Nat) u, (parents s)[i]? = some u → ¬ Disclosed sd sw u → xs[i]? = some (labelNode v u)
def siteBad (sd : List GoodDigest) (sw : Words) (s : Site) (xs : List Node) (y : BitVec 256) (v : CircuitVals) : Prop :=
  HiddenMatch v sd sw s xs ∨ siteExtra s = 0 ∧ matchesSite v s y
noncomputable def siteRep (s : Site) : ℝ≥0∞ := if siteExtra s = 0 then 0 else mRep
noncomputable def sitePrice (sd : List GoodDigest) (sw : Words) (w0 : Plant) (s : Site) (xs : List Node) : ℝ≥0∞ :=
  Pr[fun x : BitVec 256 × Plant => siteBad sd sw s xs x.1 x.2.vals | Gen.call (BitVec 256) (rem sd sw w0)] + siteRep s
noncomputable def siteOut (s : Site) : ℝ≥0∞ := if s = topRootSite then mS else if siteExtra s = 0 then siteMass s else mRep
open Classical in
noncomputable def surcharge (sd : List GoodDigest) : ℝ≥0∞ := (if HalfBad sd then 1 / 2 else 0) + if RootBad sd then 1 else 0
noncomputable def queryBad (tgt : Words) (sd : List GoodDigest) (sw : Words) (q : Query) (y : BitVec 256) (w : Plant) : Prop :=
  match frame q with
  | some (s, xs) => siteBad sd sw s xs y w.vals
  | none => match repFrame q with
    | some (s, i, x) => ¬ MidDisclosed sd sw s ∧ x = callAns w.vals s i
    | none => match prfAny q with
      | some (k, _) => skSeedOf w.key = k
      | none => match prfMsgFrame q with
        | some (k, _) => skPrfOf w.key = k
        | none => match wotsFrame q with
          | some (f, _, lt, rt) => (sw f = none ∧ (lt, rt) = msgPair w.vals f) ∨
              ∃ ds, tgt f = some ds ∧ decodeHWotsTarget f.l.val (auth0CarryOf w.vals f) y = some ds
          | none => False
noncomputable def repCost (q : Query) : ℝ≥0∞ :=
  match frame q with
  | some (s, _) => siteRep s
  | none => match repFrame q with
    | some _ => mRep
    | none => 0
end ShrincsGolfCandidate.S2795.Red
