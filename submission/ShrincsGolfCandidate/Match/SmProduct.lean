import ShrincsGolfCandidate.Match.J8Guess
import ShrincsGolfCandidate.Match.SmPrefix
import ShrincsGolfCandidate.Match.J4Guess

/-! Inlined from `ShrincsGolfCandidate.Match.J8RepWeight` (entry-count cut, TOP-C). -/
section
namespace ShrincsGolfCandidate.J8
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (cE)
open J4 (baseGuess baseGuess_seen baseGuess_le_nS outBound output_le_outBound
  baseGuess_add_outBound_le_cE)
open scoped ENNReal
open Shared (checkMemo)
open J3 (checkFlag outputChecks)
open Classical

/-- Single-call leaves and the three-stage root use the same hazard. -/
theorem outputPkWeight_step (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) (st : DetSt) (q : Query)
    (hd : hMsgFrameM q = none) (hm : checkMemo st q = none)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    baseGuess w q + sv * (outputPkWeight w raw st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if checkFlag w raw (outputOrPkChecks w raw) st q y then 0
        else outputPkWeight w raw (st.record (wordsOf w.vals w.sr raw) q y).checks) := by
  refine outputPkWeight_step_record w raw hh hc st q hd hm ?_ sv hsv
  intro _ s hs
  by_cases old : outputChecks w raw st.checks
  · rw [outputWeight, if_pos old]
    exact step_zero (baseGuess_le_nS w q)
  rw [outputWeight, if_neg old]
  refine step_scaled le_rfl hs hh (baseGuess_le_nS w q)
    ((baseGuess_add_outBound_le_cE w q).trans hc) ?_
  rw [mul_one]
  refine (pr_split_prop ($ᵗ BitVec 256) (J3.Output w raw q)).symm.le.trans
    (add_le_add (expectedValue_mono _ ?_) (output_le_outBound w raw q))
  intro y
  rw [pk_record_checks w raw st q hd hm y]
  by_cases hy : J3.Output w raw q y
  · rw [if_pos hy]; exact bot_le
  have hn : ¬ outputChecks w raw ((st.sd, st.sw (wordsOf w.vals w.sr raw),q,y)::st.checks) := by
    rintro ⟨ch,hc,hit⟩
    rcases List.mem_cons.mp hc with rfl|hc
    · exact hy hit
    · exact old ⟨ch,hc,hit⟩
  simp [checkFlag, outputWeight, hy, hn]

end ShrincsGolfCandidate.J8
end


namespace ShrincsGolfCandidate.J8.Shared

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (cE)
open J3 (checkFlag)
open scoped ENNReal
open Classical
noncomputable section

open Bgs4.Security.WaveD.Kernel (fr fr_add fr_le_fr)

private theorem fresh_bound {a : Nat} (ha : a ≤ SmGrid.T / SmGrid.M + 1) :
    fr a (2 ^ 256) ≤ PkE.nC := by
  have h : (a : ℚ) / (↑(2 ^ 256 : Nat) : ℚ) ≤ SmGrid.nC :=
    (SmGrid.fresh_mass ha).trans (by decide +kernel)
  rw [PkE.nC, fr_add (by decide) (by decide)]
  apply fr_le_fr (by decide) (by decide)
  have he : SmGrid.nC = ((1 * 2 ^ 185 + CHAIN_RADIX * 1 : Nat) : ℚ) /
      ((CHAIN_RADIX * 2 ^ 185 : Nat) : ℚ) := by decide +kernel
  rw [he, div_le_div_iff₀ (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))] at h
  exact_mod_cast h

theorem smSyn_mass_fst (A : Nat → Nat) (b : BitVec 256) (x : Node) :
    Pr[fun a : BitVec 256 => smSyn A a b = x | $ᵗ BitVec 256] ≤ PkE.nC := by
  refine (S2795.Red.probEvent_uniform_toNat_le 256
    (fun z => SmGrid.syn A z b.toNat = x.toNat) _ (fun y hy => by rw [← hy, smSyn_toNat]; rfl)).trans ?_
  exact fresh_bound (SmGrid.syn_fresh A b.toNat x.toNat).1

theorem smSyn_mass_snd (A : Nat → Nat) (a : BitVec 256) (x : Node) :
    Pr[fun b : BitVec 256 => smSyn A a b = x | $ᵗ BitVec 256] ≤ PkE.nC := by
  refine (S2795.Red.probEvent_uniform_toNat_le 256
    (fun z => SmGrid.syn A a.toNat z = x.toNat) _ (fun y hy => by rw [← hy, smSyn_toNat]; rfl)).trans ?_
  exact fresh_bound (SmGrid.syn_fresh A a.toNat x.toNat).2

def synIdx : SynLane → Fin 8
  | .y0 => 0 | .y1 => 1 | .y2 => 2

/-- All candidates at one child compete with the same eight planted labels. -/
def spec (w : Plant) (i : Key) : GroupSpec Node where
  rawOut _ := mergeNodeOf
  synOut s := smSyn (smA (synIdx s).val)
  rawTarget v := labelNode w.vals (.inr (i.1.site (idx v)))
  synTarget s := labelNode w.vals (.inr (i.1.site (synIdx s)))
  raw_mass _ := J3.Mass.mergeNodeOf_mass
  syn_mass_fst _ := smSyn_mass_fst _
  syn_mass_snd _ := smSyn_mass_snd _

def plain (xs : List Check) := xs.filter fun c => decide (¬ Physical c.2.2.1)

theorem plain_shared (sd : List GoodDigest) (sw : Words) (xs : List Check) (i : Key)
    (v : RawLane) (y : BitVec 256) :
    plain ((sd,sw,addr i v,y)::xs) = plain xs := by
  simp [plain, show Physical (addr i v) from ⟨i,v,rfl⟩]

theorem plain_cons (sd : List GoodDigest) (sw : Words) (xs : List Check) {q : Query}
    (hp : ¬ Physical q) (y : BitVec 256) :
    plain ((sd,sw,q,y)::xs) = (sd,sw,q,y)::plain xs := by simp [plain,hp]

def project (st : DetSt) := {st with checks := plain st.checks}

theorem memo_project {st : DetSt} {q : Query} (hm : checkMemo st q = none) :
    checkMemo (project st) q = none := by
  cases h : checkMemo (project st) q with
  | none => rfl
  | some z =>
    obtain ⟨c,hc,e,-⟩ := checkMemo_some h
    exact (checkMemo_none hm ⟨c,(List.mem_filter.mp hc).1,e⟩).elim

theorem plain_record_fresh (st : DetSt) (W : CWords) {q : Query} (hd : hMsgFrameM q = none)
    (hm : checkMemo st q = none) (y : BitVec 256) :
    plain (st.record W q y).checks =
      if Physical q then plain st.checks else ((project st).record W q y).checks := by
  rw [record_fresh st W hd hm, record_fresh _ W hd (memo_project hm)]
  split_ifs with hp
  · obtain ⟨i,v,rfl⟩ := hp; exact plain_shared ..
  · exact plain_cons _ _ _ hp _

/-- Projecting the checks commutes with every record, including repeats and message calls. -/
theorem plain_record (st : DetSt) (W : CWords) (q : Query) (y : BitVec 256) :
    plain (st.record W q y).checks =
      if Physical q then plain st.checks else ((project st).record W q y).checks := by
  cases hd : hMsgFrameM q with
  | some p =>
    obtain ⟨r,m⟩ := p
    simp only [DetSt.record,hd,project,ite_self]
  | none =>
    cases hm : checkMemo st q with
    | none => exact plain_record_fresh st W hd hm y
    | some z =>
      rw [record_memo st W hd hm]
      split_ifs with hp
      · rfl
      obtain ⟨c,hc,e,-⟩ := checkMemo_some hm
      have hx : ∃ a ∈ (project st).checks, a.2.2.1 = q :=
        ⟨c,List.mem_filter.mpr ⟨hc,decide_eq_true (by rw [e]; exact hp)⟩,e⟩
      unfold DetSt.record
      rw [hd]; dsimp only; rw [if_pos hx]; rfl

/-- The current disclosure affects the next price, but never the accumulated weight. -/
def weight (w : Plant) (raw : CtrTab) (xs : List Check) : ℝ≥0∞ :=
  outputPkWeight w raw (plain xs) * allMergeWeight (spec w) (states [] xs)

theorem weight_eq (w : Plant) (raw : CtrTab) (sd : List GoodDigest) (xs : List Check) :
    weight w raw xs = outputPkWeight w raw (plain xs) * allMergeWeight (spec w) (states sd xs) := rfl

theorem weight_le (w : Plant) (raw : CtrTab) (xs : List Check) : weight w raw xs ≤ 1 :=
  (mul_le_mul' (outputPkWeight_le_one ..) (allMergeWeight_le_one ..)).trans (by simp)

theorem weight_nil (w : Plant) (raw : CtrTab) : weight w raw [] = 1 := by
  unfold weight allMergeWeight
  rw [show plain [] = [] from rfl, outputPkWeight_nil, one_mul]
  apply Finset.prod_eq_one
  intro i _
  rw [states_nil, mergeWeight_disclose, mergeWeight_init]

theorem weight_sign (w : Plant) (raw : CtrTab) (st : DetSt) (m : Message)
    (o : Option (MRVal × GoodDigest)) :
    weight w raw (signDone w raw st m o).2.checks = weight w raw st.checks := by
  rcases o with _|⟨r,g⟩
  · rfl
  simp only [signDone,addSig_checks]

theorem price_addr (w : Plant) (st : DetSt) (i : Key) (v : RawLane) :
    priceR1 w st (addr i v) = (states st.sd st.checks i).guessCharge := by
  rw [priceR1, baseGuessR1, key_addr]
  rfl

theorem weight_step (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) (st : DetSt) (hv : Valid st.sd st.checks)
    (q : Query) (hd : hMsgFrameM q = none) (hm : checkMemo st q = none)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    priceR1 w st q + sv * (weight w raw st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256)
        (fun y => weight w raw (st.record (wordsOf w.vals w.sr raw) q y).checks) := by
  let W := wordsOf w.vals w.sr raw
  let old := states st.sd st.checks
  by_cases hp : Physical q
  · obtain ⟨i,v,rfl⟩ := hp
    rw [price_addr, weight_eq w raw st.sd, mul_comm (outputPkWeight w raw (plain st.checks))]
    refine scale_step le_rfl (outputPkWeight_le_one ..) (fun _ => false)
      (fun y => allMergeWeight (spec w) (Function.update old i ((old i).query v y))) _ ?_
      (allMergeWeight_step (spec w) hh hc old i (hv.groups i) v hm) hsv
    intro y
    rw [weight_eq w raw st.sd, record_fresh st W hd hm]
    dsimp only
    rw [plain_shared, states_cons,mul_comm]
  · have hm' := memo_project hm
    rw [weight_eq w raw st.sd]
    refine scale_step (baseGuessR1_le_baseGuess w st.checks st.sd q) (allMergeWeight_le_one (spec w) old)
      (checkFlag w raw (outputOrPkChecks w raw) (project st) q)
      (fun y => outputPkWeight w raw ((project st).record W q y).checks) _ ?_
      (outputPkWeight_step w raw hh hc (project st) q hd hm') hsv
    intro y
    rw [weight_eq w raw st.sd, plain_record _ _ q, if_neg hp, record_fresh st W hd hm]
    dsimp only
    rw [states_plain _ _ _ hp]

end
end ShrincsGolfCandidate.J8.Shared
