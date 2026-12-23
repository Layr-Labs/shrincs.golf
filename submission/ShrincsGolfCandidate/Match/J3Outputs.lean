-- Modified 2026-12-18 by Kasimir for paired history and actual rank decisions.
import ShrincsGolfCandidate.Match.PairedGrid
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.PkRootWeight
import ShrincsGolfCandidate.Match.SmHistory
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.SmGrid
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.J3
open ShrincsGolf S2769 S2769.Red
variable (w : Plant) (raw : CtrTab)

/-- An auditable family of terminal events on the recorded checks. A flag is evaluated exactly
when the new check is consed; signs, digest calls and repeated queries preserve the list. -/
noncomputable def checkFlag (B : List Check → Prop) (st : DetSt) (q : Query) (y : BitVec 256) : Bool := by
  classical exact decide (¬ B st.checks ∧ B ((st.sd, st.sw (wordsOf w.vals w.sr raw), q, y) :: st.checks))

end ShrincsGolfCandidate.J3

/-! The three root domains on the detached player's concrete check list. -/
namespace ShrincsGolfCandidate.J8
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769 S2769.Scheme S2769.Red S2769.SaltCore
local notation "cE" => PkE.circuitCharge
open Shared (checkMemo checkMemo_none)
open J3 (checkFlag)
open J4 (baseGuess)
open scoped ENNReal
open Classical

theorem pk_record_checks (w : Plant) (raw : CtrTab) (st : DetSt) (q : Query)
    (hmsg : hMsgFrameM q = none) (hmemo : checkMemo st q = none) (y : BitVec 256) :
    (st.record (wordsOf w.vals w.sr raw) q y).checks =
      (st.sd, st.sw (wordsOf w.vals w.sr raw), q, y) :: st.checks := by
  unfold DetSt.record
  rw [hmsg]
  dsimp only
  rw [if_neg (checkMemo_none hmemo)]

/-- Projecting away checks from other domains leaves the full root history intact. -/
theorem chainStateOf_filter (keep : Check → Bool)
    (hk : ∀ ch k, rootStage ch.2.2.1 = some k → keep ch = true) (xs : List Check) :
    chainStateOf (xs.filter keep) = chainStateOf xs := by
  induction xs with
  | nil => rfl
  | cons ch xs ih =>
    cases hs : rootStage ch.2.2.1 with
    | none => cases he : keep ch <;> simp [he, chainStateOf, hs, ih]
    | some k => simp [hk ch k hs, chainStateOf, hs, ih]

theorem rootWeight_step_record (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) (st : DetSt) (q : Query)
    (hmsg : hMsgFrameM q = none) (hmemo : checkMemo st q = none)
    {k : PkChain.ChainQuery} (hs : rootStage q = some k)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    baseGuess w q + sv * (rootWeight w st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if checkFlag w raw (RootHit w) st q y then 0
        else rootWeight w (st.record (wordsOf w.vals w.sr raw) q y).checks) := by
  rw [(rootStage_price w raw hs).1]
  have H := PkChain.pkWeight_step (rootSpec w) hh hc (chainStateOf st.checks)
    k (root_fresh hs (checkMemo_none hmemo)) PkChain.zero_le_gCap sv hsv
  simpa only [pk_record_checks w raw st q hmsg hmemo, checkFlag, RootHit, rootWeight,
    chainStateOf, hs, PkChain.pkFlag, decide_eq_true_eq] using H

/-- All other factors may be carried unchanged through a root query. -/
theorem rootProduct_step (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) (st : DetSt) (q : Query)
    (hmsg : hMsgFrameM q = none) (hmemo : checkMemo st q = none)
    {k : PkChain.ChainQuery} (hs : rootStage q = some k)
    {g : ℝ≥0∞} (hg : g ≤ baseGuess w q)
    (W : List Check → ℝ≥0∞) (B : List Check → Prop)
    (hw : ∀ xs, W xs ≤ 1) (hz : ∀ xs, B xs → W xs = 0)
    (he : ∀ y, let xs := (st.record (wordsOf w.vals w.sr raw) q y).checks
               B xs = B st.checks ∧ W xs = W st.checks)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    g + sv * ((W st.checks * rootWeight w st.checks) * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        let xs := (st.record (wordsOf w.vals w.sr raw) q y).checks
        if checkFlag w raw (fun cs => B cs ∨ RootHit w cs) st q y then 0
        else W xs * rootWeight w xs) := by
  have H := PkChain.prodWeight_step_pk W B hw hz (rootSpec w) hh hc st.checks
    (chainStateOf st.checks) k (root_fresh hs (checkMemo_none hmemo))
    (hg.trans ((rootStage_price w raw hs).1.le.trans PkChain.zero_le_gCap)) sv hsv
  simp only [pk_record_checks w raw st q hmsg hmemo] at he
  simpa only [pk_record_checks w raw st q hmsg hmemo, checkFlag, RootHit, rootWeight,
    chainStateOf, hs, fun y => (he y).1, fun y => (he y).2, decide_eq_true_eq] using H

/-- The root branch of the J8 combined step preserves all ordinary output checks. -/
theorem outputPkWeight_step_root (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) (st : DetSt) (q : Query)
    (hmsg : hMsgFrameM q = none) (hmemo : checkMemo st q = none)
    {k : PkChain.ChainQuery} (hs : rootStage q = some k)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    baseGuess w q + sv * (outputPkWeight w raw st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if checkFlag w raw (outputOrPkChecks w raw) st q y then 0
        else outputPkWeight w raw (st.record (wordsOf w.vals w.sr raw) q y).checks) := by
  refine rootProduct_step w raw hh hc st q hmsg hmemo hs le_rfl (outputWeight w raw)
    (J3.outputChecks w raw) (outputWeight_le_one w raw)
    (fun xs hx => by rw [outputWeight, if_pos hx]) ?_ sv hsv
  intro y
  rw [pk_record_checks w raw st q hmsg hmemo]
  exact rootStage_stable w raw _ _ _ hs y

/-- Lift the non-root transition to the recorded product. The non-root proof
only needs to handle calls outside the three root domains. -/
theorem outputPkWeight_step_record (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) (st : DetSt) (q : Query)
    (hmsg : hMsgFrameM q = none) (hmemo : checkMemo st q = none)
    (other : rootStage q = none → ∀ sv ≤ 1,
      baseGuess w q + sv * (outputWeight w raw st.checks * (1 - h)) ≤
        PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
          if checkFlag w raw (J3.outputChecks w raw) st q y then 0
          else outputWeight w raw (st.record (wordsOf w.vals w.sr raw) q y).checks))
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    baseGuess w q + sv * (outputPkWeight w raw st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if checkFlag w raw (outputOrPkChecks w raw) st q y then 0
        else outputPkWeight w raw (st.record (wordsOf w.vals w.sr raw) q y).checks) := by
  cases hs : rootStage q with
  | some _ => exact outputPkWeight_step_root w raw hh hc st q hmsg hmemo hs sv hsv
  | none =>
    have ho := other hs
    simp only [pk_record_checks w raw st q hmsg hmemo] at ho ⊢
    exact outputPkWeight_step_cons w raw st.checks st.sd (st.sw (wordsOf w.vals w.sr raw)) q
      (checkMemo_none hmemo) hh hc (J4.baseGuess_le_nS w q) ho sv hsv

end ShrincsGolfCandidate.J8

namespace ShrincsGolfCandidate.J3
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2795.Red (prfMsgFrame)
open scoped ENNReal

noncomputable def Guess (w : Plant) (ch : Check) : Prop :=
  let q := ch.2.2.1
  match frame q with
  | some (s,xs) => HiddenMatch w.vals ch.1 ch.2.1 s xs
  | none => match nodeFrame q with
    | some c => EarlyNode ch.1 ch.2.1 c w
    | none => match rootFrame q with
      | some _ => False
      | none => match prfAny q with
        | some (k,_) => skSeedOf w.key = k
        | none => match prfMsgFrame q with
          | some (k,_) => skPrfOf w.key = k
          | none => match wotsFrame q with
            | some (f,_,a,b) => EarlyMsg ch.2.1 f q (a,b) w
            | none => ∃ a : GuardRead, a.q = q ∧
                ¬ CodeW.View.EdgeK (posU a.pos.val) (hist ch.1 a.pos.val) 0 a.owner.val a.d.val a.i.val
                  a.st.val ∧ w.guardAt a.pos a.owner.val a.d.val a.i.val a.st.val = some a.x

theorem bad_split (w : Plant) (raw : CtrTab) (ch : Check) :
    ch.bad (wordsOf w.vals w.sr raw).words w ↔ Guess w ch ∨ Output w raw ch.2.2.1 ch.2.2.2 := by
  rcases ch with ⟨sd,sw,q,y⟩
  simp only [Check.bad,queryBad,Guess,Output]
  cases frame q with
  | some p => obtain ⟨s,xs⟩ := p; rfl
  | none => cases nodeFrame q with
    | some c => rfl
    | none => cases rootFrame q with
      | some p => simp
      | none => cases prfAny q with
        | some p => rcases p with ⟨k,c⟩; simp
        | none => cases prfMsgFrame q with
          | some p => rcases p with ⟨k,m⟩; simp
          | none => cases wotsFrame q with
            | some p => rcases p with ⟨f,n,a,b⟩; rfl
            | none =>
              simp only [GuardRead.bad, and_or_left, exists_or]

def struckChecks (w : Plant) (raw : CtrTab) (xs : List Check) :=
  ∃ ch ∈ xs, ch.bad (wordsOf w.vals w.sr raw).words w

theorem struck_nil (w : Plant) (raw : CtrTab) : ¬ struckChecks w raw [] := by
  simp [struckChecks]

theorem struck_split (w : Plant) (raw : CtrTab) (st : DetSt) :
    Struck w raw st ↔ outputChecks w raw st.checks ∨ ∃ ch ∈ st.checks, Guess w ch := by
  simp only [Struck,outputChecks,bad_split]
  grind

/-! Fresh outputs. Once the honest answers and selected nodes have been
fixed, there is at most one output target at each physical address. -/

namespace Mass
open Bgs4.Security.WaveD.Kernel
open Bgs4.Security.WaveD
open S2795.Red (Gen.prob_uniform frac_mass_le frac_red_fields card_range_mul_filter
  card_low_eq_le card_true probEvent_uniform_toNat_le)
open S2769.Red.Leak (mM_eq mW_eq)
open S2769.Red.PkE (nC)
theorem red_toNat (A k : Nat) (hA : 0 < A) (h : A * 2 ^ k ≤ 2 ^ 129) (x : BitVec 256) :
    (BitVec.ofNat 129 ((x.extractLsb' 0 k).toNat + ((x.extractLsb' 128 64).toNat % A) * 2 ^ k)).toNat =
      (x.extractLsb' 0 k).toNat + ((x.extractLsb' 128 64).toNat % A) * 2 ^ k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (x.extractLsb' 0 k).isLt
  have h2 : (x.extractLsb' 128 64).toNat % A + 1 ≤ A := Nat.mod_lt _ hA
  have h3 := Nat.mul_le_mul_right (2 ^ k) h2
  rw [Nat.succ_mul] at h3; omega

theorem mass_step1 (g : Node) : Pr[fun x : BitVec 256 => step1NodeOf x = g | ($ᵗ BitVec 256)] ≤ fr 1 STEP1_RADIX + fr 1 (2 ^ 185) := by
  apply frac_mass_le HI_1 (by decide) (by decide) 121 7 rfl (g.toNat % 2 ^ 121) (g.toNat / 2 ^ 121)
  intro x hx; subst hx; exact frac_red_fields HI_1 121 x _ (red_toNat HI_1 121 (by decide) (by decide) x)
theorem mass_chain (g : Node) : Pr[fun x : BitVec 256 => chainNodeOf x = g | ($ᵗ BitVec 256)] ≤ fr 1 CHAIN_RADIX + fr 1 (2 ^ 185) := by
  apply frac_mass_le HI_A (by decide) (by decide) 121 7 rfl (g.toNat % 2 ^ 121) (g.toNat / 2 ^ 121)
  intro x hx; subst hx; exact frac_red_fields HI_A 121 x _ (red_toNat HI_A 121 (by decide) (by decide) x)
/-- Lift the exact conditional grid inequality to the probability scale. -/
private theorem grid_bound {a b : Nat} (hb : 0 < b) (h : (a : ℚ) / b ≤ SmGrid.nC) :
    fr a b ≤ nC := by
  rw [nC, fr_add (by decide) (by decide)]
  apply fr_le_fr hb.ne' (by decide)
  have he : SmGrid.nC = ((1 * 2 ^ 185 + CHAIN_RADIX * 1 : Nat) : ℚ) /
      ((CHAIN_RADIX * 2 ^ 185 : Nat) : ℚ) := by decide +kernel
  rw [he, div_le_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr (by decide))] at h
  exact_mod_cast h

/-- A fresh physical answer is reduced modulo M in a shared group. -/
theorem mergeNodeOf_mass (x : Node) :
    Pr[fun y : BitVec 256 => mergeNodeOf y = x | $ᵗ BitVec 256] ≤ nC := by
  refine (S2795.Red.probEvent_uniform_toNat_le 256 (fun a => SmGrid.X a = x.toNat) _
    (fun y hy => by rw [← hy, mergeNodeOf_toNat]; rfl)).trans ?_
  apply grid_bound (by decide)
  exact (SmGrid.fresh_mass (SmGrid.modM_mass x.toNat)).trans (by decide +kernel)

/-- A given Merkle node. -/
theorem mass_mM (g : Node) : Pr[fun x : BitVec 256 => merkleNodeOf x = g | ($ᵗ BitVec 256)] ≤ mM := by
  rw [mM_eq]
  refine (probEvent_uniform_toNat_le 256 (fun n => (n % 2 ^ 128) % 2 ^ 120 = g.toNat % 2 ^ 120 ∧ (n / 2 ^ 128 % 2 ^ 64) % HI_A = g.toNat / 2 ^ 120) _ ?_).trans ?_
  · intro x hx
    obtain ⟨h1, h2⟩ := frac_red_fields HI_A 120 x g (by rw [← hx]; exact red_toNat HI_A 120 (by decide) (by decide) x)
    exact ⟨by rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 120 ≤ 128))]; exact h1, h2⟩
  · refine fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right _ ?_)
    have hc := card_range_mul_filter (2 ^ 128) (fun a => a % 2 ^ 120 = g.toNat % 2 ^ 120) (fun m => m % 2 ^ 64 % HI_A = g.toNat / 2 ^ 120) (2 ^ 128)
    rw [← pow_add] at hc
    have h1 : ((Finset.range (2 ^ 128)).filter (fun a => a % 2 ^ 120 = g.toNat % 2 ^ 120)).card ≤ 2 ^ 8 := by
      have h := card_low_eq_le 120 8 (g.toNat % 2 ^ 120); simpa only [and_true] using h
    have h2 : ((Finset.range (2 ^ 128)).filter (fun m => m % 2 ^ 64 % HI_A = g.toNat / 2 ^ 120)).card ≤ (2 ^ 64 / HI_A + 1) * 2 ^ 64 := by
      have h := card_range_mul_filter (2 ^ 64) (fun y => y % HI_A = g.toNat / 2 ^ 120) (fun _ => True) (2 ^ 64)
      rw [← pow_add, card_true] at h
      simp only [and_true] at h
      rw [h]; exact Nat.mul_le_mul_right _ (card_fiber_mod_le (2 ^ 64) HI_A _)
    refine (hc.trans_le (Nat.mul_le_mul h1 h2)).trans (le_of_eq ?_)
    ring

-- Adapted from BudCode.target_iff and card_target.
theorem paired_target_iff (l t : Nat) (u : BitVec 256) (v : List Nat) : decodeU l t u = some v ↔
    hWotsX u < K_HIT_144 * htCarryT l * N_HTX l ∧ hWotsX u / N_HTX l % htCarryT l = t ∧ PairedVerify.unrankWots l (hWotsX u % N_HTX l) = v := by
  rw [Bind2.decodeU_eq]; unfold PairedVerify.decodeHWots
  dsimp only
  split_ifs with h
  · dsimp only; split_ifs with h' <;> simp [h, h']
  · simp [h]

/-- Answers that decode, for the signer's carry, to a word with property `p`. -/
theorem paired_card_target {l t : Nat} (hl : l < 4) (ht : t < htCarryT l) (p : List Nat → Prop) [DecidablePred p]
    [DecidablePred fun u : BitVec 256 => ∃ v, decodeU l t u = some v ∧ p v] :
    (Finset.univ.filter fun u : BitVec 256 => ∃ v, decodeU l t u = some v ∧ p v).card =
      K_HIT_144 * ((Finset.range (N_HTX l)).filter fun r => p (PairedVerify.unrankWots l r)).card * 2 ^ 112 := by
  rw [← S2795.Budgets.SignV.card_low_carry (Bud.carry_room l hl) ht fun r => p (PairedVerify.unrankWots l r)]
  refine congrArg Finset.card (Finset.filter_congr fun u _ => ?_)
  simp only [paired_target_iff]
  constructor
  · rintro ⟨v, ⟨h1, h2, rfl⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨_, ⟨h1, h2, rfl⟩, h3⟩

/-- A given word for a given carry. -/
theorem mass_mW {l : Nat} (hl : l < 4) (c : Nat) (ds : List Nat) : Pr[fun y : BitVec 256 => decodeU l c y = some ds | ($ᵗ BitVec 256)] ≤ mW := by
  classical
  by_cases hc : c < htCarryT l
  · have h := paired_card_target hl hc fun x => x = ds
    have h1 : ((Finset.range (N_HTX l)).filter fun r => PairedVerify.unrankWots l r = ds).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha; obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
      exact PairedGrid.unrank_inj hl (Finset.mem_range.1 a1) (Finset.mem_range.1 b1) (a2.trans b2.symm)
    have h2 : Nat.card {u : BitVec 256 // decodeU l c u = some ds} ≤ K_HIT_144 * 2 ^ 112 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have e : (Finset.univ.filter fun u : BitVec 256 => decodeU l c u = some ds) =
          Finset.univ.filter fun u : BitVec 256 => ∃ v, decodeU l c u = some v ∧ v = ds := by
        refine Finset.filter_congr fun u _ => ⟨fun h => ⟨ds, h, rfl⟩, ?_⟩
        rintro ⟨x, h, hx⟩; rw [h, hx]
      rw [e, h]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)).trans (by rw [Nat.mul_one])
    have h3 : Nat.card (BitVec 256) = 2 ^ 256 := by rw [Nat.card_eq_fintype_card, HitMult.card_bitVec]
    rw [Gen.prob_uniform, h3]
    rw [mW_eq]; unfold fr
    exact ENNReal.div_le_div_right (Nat.cast_le.2 h2) _
  · rw [probEvent_eq_zero_iff.2 fun y _ h => hc ?_]
    · exact bot_le
    · obtain ⟨h1, h2, -⟩ := (paired_target_iff l c y ds).1 h
      rw [← h2]; refine Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => ?_)
      rw [h0] at h1; simp at h1


theorem guard (w : Plant) (q : Query) :
    Pr[fun y => ∃ a : GuardRead, a.q = q ∧
      w.guardAt a.pos a.owner.val a.d.val a.i.val a.st.val ≠ some a.x ∧
      w.guardAt a.pos a.owner.val a.d.val a.i.val (a.st.val+1) = some (chainNodeOf y) |
      $ᵗ BitVec 256] ≤ nC := by
  by_cases h : ∃ a : GuardRead, a.q = q
  · obtain ⟨a,rfl⟩ := h
    let x := w.guardAt a.pos a.owner.val a.d.val a.i.val (a.st.val+1)
    refine (probEvent_mono fun y _ hy => ?_).trans (mass_chain (x.getD 0))
    obtain ⟨b,hb,_,he⟩ := hy
    cases GuardRead.q_inj hb
    exact (congrArg (fun u : Option Node => u.getD 0) he).symm
  · rw [probEvent_eq_zero_iff.mpr fun _ _ ⟨a,ha,_⟩ => h ⟨a,ha⟩]
    exact bot_le

theorem selected (v : Option VT) :
    Pr[fun y => ∃ x, v = some x ∧ merkleNodeOf y = x.val | $ᵗ BitVec 256] ≤ mM := by
  refine (probEvent_mono fun y _ hy => ?_).trans (mass_mM (v.getD default).val)
  obtain ⟨x,hx,he⟩ := hy
  rw [hx]; exact he

theorem start (v : Option Node) :
    Pr[fun y => v = some (chainNodeOf y) | $ᵗ BitVec 256] ≤ nC := by
  refine (probEvent_mono fun y _ hy => ?_).trans (mass_chain (v.getD 0))
  rw [hy]; rfl

end Mass
end ShrincsGolfCandidate.J3
