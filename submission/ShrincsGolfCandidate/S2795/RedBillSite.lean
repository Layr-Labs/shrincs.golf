-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedBillLaw
import ShrincsGolfCandidate.S2795.RedFtsStrike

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

theorem cE_eq : cE = fr (2 ^ 59 + 140) (140 * 2 ^ 179) := by
  unfold cE ofQ Sheet.c fr
  rw [Rat.cast_div, ENNReal.ofReal_div_of_pos (by norm_num)]
  congr 1 <;> · rw [← ENNReal.ofReal_natCast]; congr 1; norm_num

theorem mM_eq (e : Nat) : mM e = fr (2 ^ 64 + mHi e) (mHi e * 2 ^ 184) := by
  have h := mHi_pos e
  unfold mM
  rw [fr_add (by positivity) (by positivity)]
  refine le_antisymm (fr_le_fr (by positivity) (by positivity) (le_of_eq ?_)) (fr_le_fr (by positivity) (by positivity) (le_of_eq ?_)) <;>
    · simp only [MERKLE_RADIX, LO_A]; ring

theorem mM_one_sq : mM 1 * mM 1 ≤ fr 1 (2 ^ 252) := by
  have h : mM 1 ≤ ip 126 := by rw [mM_eq, ip_eq_fr]; exact fr_le_fr (by norm_num [mHi]) (by norm_num) (by norm_num [mHi])
  refine (mul_le_mul' h h).trans (le_of_eq ?_)
  rw [← ip_eq_fr]; unfold ip
  rw [← ENNReal.mul_inv (.inl (by positivity)) (.inl (by finiteness)), ← pow_add]
theorem merkle_sq : mM 0 + mM 1 * mM 1 ≤ cE := by
  refine (add_le_add le_rfl mM_one_sq).trans ?_
  rw [cE_eq, mM_eq, fr_add (by norm_num [mHi]) (by positivity)]
  exact fr_le_fr (by norm_num [mHi]) (by norm_num) (by norm_num [mHi])
theorem wots_sq : mW + mM 1 * mM 1 ≤ cE := by
  refine (add_le_add le_rfl mM_one_sq).trans ?_
  rw [cE_eq]; unfold mW; rw [fr_add (by norm_num) (by positivity)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

noncomputable def siteMass : Site → ℝ≥0∞
  | .bgsGuard _ _ _ st => if st.val = 0 then m1 else mC
  | .bgsMerge .. | .bgsEdge .. | .htF .. => mC
  | .bgsNode _ r _ d _ _ => if r.val = 0 ∧ d.val = 0 then mM 0 else mC
  | .bgsMerkle .. | .htLeaf .. => mM 0
  | .htH l _ k _ => mM (htNodeExtra l.val k.val)

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

def HiddenMatch (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (s : Site) (xs : List Node) : Prop :=
  (∃ u ∈ parents s, ¬ Disclosed sd sw u) ∧ ∀ (i : Nat) u, (parents s)[i]? = some u → ¬ Disclosed sd sw u → xs[i]? = some (labelNode v u)

def siteBad (sd : List GoodDigest) (sw : Words) (s : Site) (xs : List Node) (y : BitVec 256) (v : CircuitVals) : Prop :=
  HiddenMatch v sd sw s xs ∨ siteExtra s = 0 ∧ matchesSite v s y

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

end ShrincsGolfCandidate.S2795.Red
