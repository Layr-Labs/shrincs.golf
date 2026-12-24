-- Modified 2026-12-18 by Kasimir for paired history and actual rank decisions.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.J4Guess
import ShrincsGolfCandidate.Match.SmHistory
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.J8
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
local notation "cE" => PkE.circuitCharge
open J4 (baseGuess baseGuess_seen baseGuess_le_nS outBound output_le_outBound
  baseGuess_add_outBound_le_cE)
open scoped ENNReal

def guessChecks (w : Plant) (checks : List Check) : Prop :=
  ∃ ch ∈ checks, J3.Guess w ch

theorem struck_split_j8 (w : Plant) (raw : CtrTab) (st : DetSt) :
    Struck w raw st ↔ J3.outputChecks w raw st.checks ∨ guessChecks w st.checks :=
  J3.struck_split w raw st

theorem mergeFrameR1_spec {q : Query} {k : MergeKeyR1} (hf : mergeFrameR1 q = some k)
    (w : Plant) (sd : List PairedVerify.Item) (sw : Words) (y : BitVec 256) :
    baseGuess w q = PkE.nC ∧ (J3.Guess w (sd, sw, q, y) ↔
      MergeHiddenMatch (k.truth w) k.input (k.disc sd)) := by
  unfold mergeFrameR1 at hf
  split at hf
  · rename_i p r o x a b e
    split at hf
    · cases hf
      constructor
      · simp only [baseGuess, e]
      · simp only [J3.Guess, e]
        exact MergeKeyR1.match_iff
          ⟨p, r, ⟨child r.val o.val x.val, Red.child_lt o.isLt x.isLt⟩, smGroup r.val o.val x.val, a, b⟩
          sd sw w (.bgsMerge p r o x) rfl
    · cases hf
  · cases hf

/-- R1 price at the current digest history `sd` with exactly the earlier checks.
The signing words can be omitted by `MergeKeyR1.disclosed_iff`. -/
noncomputable def baseGuessR1 (w : Plant) (earlier : List Check) (sd : List PairedVerify.Item)
    (q : Query) : ℝ≥0∞ :=
  match mergeFrameR1 q with
  | some k => k.charge earlier sd
  | none => baseGuess w q

theorem baseGuessR1_seen {sd : List PairedVerify.Item} {sw : Words} {w0 w : Plant}
    (h : Seen sd sw w0 w) (earlier : List Check) (sd' : List PairedVerify.Item) (q : Query) :
    baseGuessR1 w earlier sd' q = baseGuessR1 w0 earlier sd' q := by
  unfold baseGuessR1
  rw [baseGuess_seen h q]

theorem baseGuessR1_le_baseGuess (w : Plant) (earlier : List Check) (sd : List PairedVerify.Item)
    (q : Query) : baseGuessR1 w earlier sd q ≤ baseGuess w q := by
  unfold baseGuessR1
  cases hf : mergeFrameR1 q with
  | none => exact le_rfl
  | some k =>
    rw [(mergeFrameR1_spec hf w sd (fun _ => none) 0).1]
    exact k.charge_le earlier sd

theorem baseGuessR1_add_outBound_le_cE (w : Plant) (earlier : List Check)
    (sd : List PairedVerify.Item) (q : Query) :
    baseGuessR1 w earlier sd q + outBound w q ≤ cE :=
  (add_le_add (baseGuessR1_le_baseGuess w earlier sd q) le_rfl).trans
    (J4.baseGuess_add_outBound_le_cE w q)

theorem baseGuessR1_le_nS (w : Plant) (earlier : List Check) (sd : List PairedVerify.Item)
    (q : Query) : baseGuessR1 w earlier sd q ≤ PkE.nS :=
  (baseGuessR1_le_baseGuess w earlier sd q).trans (J4.baseGuess_le_nS w q)

/-- Sum of R1 prices in the reverse chronological order of `DetSt.checks`. -/
noncomputable def guessSumR1 (w : Plant) : List Check → ℝ≥0∞
  | [] => 0
  | ch :: earlier => baseGuessR1 w earlier ch.1 ch.2.2.1 + guessSumR1 w earlier

theorem guessSumR1_seen {sd : List PairedVerify.Item} {sw : Words} {w0 w : Plant}
    (h : Seen sd sw w0 w) (checks : List Check) :
    guessSumR1 w checks = guessSumR1 w0 checks := by
  induction checks with
  | nil => rfl
  | cons ch l ih => rw [guessSumR1, guessSumR1, baseGuessR1_seen h, ih]

noncomputable def priceR1 (w : Plant) (st : DetSt) (q : Query) : ℝ≥0∞ :=
  baseGuessR1 w st.checks st.sd q

end ShrincsGolfCandidate.J8

namespace ShrincsGolfCandidate.J8
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
local notation "cE" => PkE.circuitCharge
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

namespace ShrincsGolfCandidate.J8.Shared

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open scoped ENNReal
open Classical
noncomputable section

structure Valid (sd : List PairedVerify.Item) (xs : List Check) : Prop where
  consistent : Consistent xs
  groups : ∀ i, (states sd xs i).Valid

theorem valid_nil (sd : List PairedVerify.Item) : Valid sd [] := by
  refine ⟨fun _ h => (List.not_mem_nil h).elim, fun i => ?_⟩
  rw [states_nil]
  exact GroupState.valid_init.disclose (Finset.empty_subset _)

theorem disc_mono {sd sd' : List PairedVerify.Item} (h : ∀ g ∈ sd, g ∈ sd') (i : Key) :
    (key i).disc sd ⊆ (key i).disc sd' := by
  intro u hu
  simp only [MergeKeyR1.disc, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact Red.disclosed_mono h (fun _ _ h => h) hu

theorem Valid.reveal {sd sd' : List PairedVerify.Item} {xs : List Check}
    (hv : Valid sd xs) (h : ∀ g ∈ sd, g ∈ sd') : Valid sd' xs :=
  ⟨hv.consistent, fun i => (hv.groups i).disclose (disc_mono h i)⟩

theorem Valid.cons {sd : List PairedVerify.Item} {xs : List Check} (hv : Valid sd xs)
    (sw : Words) {q : Query} (hf : ¬ ∃ c ∈ xs, c.2.2.1 = q) (y : BitVec 256) :
    Valid sd ((sd,sw,q,y)::xs) := by
  constructor
  · intro c hc d hd e
    rcases List.mem_cons.mp hc with rfl | hc <;> rcases List.mem_cons.mp hd with rfl | hd
    · rfl
    · exact (hf ⟨d,hd,e.symm⟩).elim
    · exact (hf ⟨c,hc,e⟩).elim
    · exact hv.consistent c hc d hd e
  · intro j
    by_cases hp : Physical q
    · obtain ⟨i,v,rfl⟩ := hp
      rw [states_cons]
      by_cases hj : j = i
      · subst j; rw [Function.update_self]; exact (hv.groups i).query v y
      · rw [Function.update_of_ne hj]; exact hv.groups j
    · rw [states_plain _ _ _ hp]; exact hv.groups j

theorem record_fresh (st : DetSt) (W : CWords) {q : Query} (hd : hMsgFrameM q = none)
    (hm : checkMemo st q = none) (y : BitVec 256) :
    st.record W q y = { st with checks := (st.sd,st.sw W,q,y)::st.checks } := by
  unfold DetSt.record
  rw [hd]; exact if_neg (checkMemo_none hm)

theorem record_shared (st : DetSt) (W : CWords) (i : Key) (v : RawLane)
    (hd : hMsgFrameM (addr i v) = none) (hm : checkMemo st (addr i v) = none) (y : BitVec 256) :
    let post := st.record W (addr i v) y
    let old := states st.sd st.checks
    (old i).ans v = none ∧ states post.sd post.checks =
      Function.update old i ((old i).query v y) := by
  rw [record_fresh st W hd hm]
  exact ⟨hm, states_cons ..⟩

theorem record_memo (st : DetSt) (W : CWords) {q : Query} (hd : hMsgFrameM q = none)
    {z : BitVec 256} (hm : checkMemo st q = some z) (y : BitVec 256) : st.record W q y = st := by
  obtain ⟨c,hc,e,-⟩ := checkMemo_some hm
  unfold DetSt.record
  rw [hd]; exact if_pos ⟨c,hc,e⟩

theorem Valid.record {st : DetSt} (hv : Valid st.sd st.checks) (W : CWords)
    (q : Query) (y : BitVec 256) :
    Valid (st.record W q y).sd (st.record W q y).checks := by
  cases hd : hMsgFrameM q with
  | some p => obtain ⟨r,m⟩ := p; rw [DetSt.record, hd]; exact hv
  | none =>
    cases hm : checkMemo st q with
    | some z => rw [record_memo st W hd hm]; exact hv
    | none => rw [record_fresh st W hd hm]; exact hv.cons _ (checkMemo_none hm) y

theorem addSig_sd (st : DetSt) (x : Signed) : ∀ g ∈ st.sd, g ∈ (st.addSig x).sd := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  unfold DetSt.addSig
  split <;> exact List.mem_map.mpr ⟨a, by simp [ha], rfl⟩

theorem addSig_checks (st : DetSt) (x : Signed) : (st.addSig x).checks = st.checks := by
  unfold DetSt.addSig; split <;> rfl

theorem states_addSig (st : DetSt) (x : Signed) (i : Key) :
    let a := states st.sd st.checks i
    let b := states (st.addSig x).sd (st.addSig x).checks i
    a.disc ⊆ b.disc ∧ b = a.disclose b.disc ∧ b.ans = a.ans ∧
      b.seenH = a.seenH ∧ b.credit = a.credit := by
  rw [addSig_checks]
  exact ⟨disc_mono (addSig_sd st x) i,rfl,rfl,rfl,rfl⟩

theorem Valid.addSig {st : DetSt} (hv : Valid st.sd st.checks) (x : Signed) :
    Valid (st.addSig x).sd (st.addSig x).checks := by
  rw [addSig_checks]
  exact hv.reveal (addSig_sd st x)

theorem Valid.sign {st : DetSt} (hv : Valid st.sd st.checks) (w : Plant)
    (raw : CtrTab) (m : Message) (o : Option (MRVal × PairedVerify.Item)) :
    Valid (signDone w raw st m o).2.sd (signDone w raw st m o).2.checks := by
  rcases o with _ | ⟨r,g⟩
  · exact hv
  · exact hv.addSig (m,r,g)

end
end ShrincsGolfCandidate.J8.Shared

namespace ShrincsGolfCandidate.J8.Shared

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
local notation "cE" => PkE.circuitCharge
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

theorem plain_shared (sd : List PairedVerify.Item) (sw : Words) (xs : List Check) (i : Key)
    (v : RawLane) (y : BitVec 256) :
    plain ((sd,sw,addr i v,y)::xs) = plain xs := by
  simp [plain, show Physical (addr i v) from ⟨i,v,rfl⟩]

theorem plain_cons (sd : List PairedVerify.Item) (sw : Words) (xs : List Check) {q : Query}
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

theorem weight_eq (w : Plant) (raw : CtrTab) (sd : List PairedVerify.Item) (xs : List Check) :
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
    (o : Option (MRVal × PairedVerify.Item)) :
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

namespace ShrincsGolfCandidate.J8.Shared

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
local notation "cE" => PkE.circuitCharge
open J3 (checkFlag)
open scoped ENNReal
open Classical
noncomputable section

theorem sources (g : MergeGroup) (s : SynLane) :
    (g.site (synIdx s)).sources =
      some (g.site (idx (synEndpoints s).1),g.site (idx (synEndpoints s).2)) := by
  rw [g.sources_site]
  cases s <;> rfl

theorem sources_inv {u a b : Site} (h : u.sources = some (a,b)) :
    ∃ g : MergeGroup, ∃ s, u = g.site (synIdx s) ∧
      a = g.site (idx (synEndpoints s).1) ∧ b = g.site (idx (synEndpoints s).2) := by
  have hv : u.virtual = true := by
    unfold Site.sources at h
    split at h
    · assumption
    · cases h
  obtain ⟨hs,-⟩ := Bool.and_eq_true_iff.mp hv
  obtain ⟨j,hj⟩ := u.shared_index hs
  generalize u.group hs = g at hj
  subst u
  rw [g.virtual_site, decide_eq_true_eq] at hv
  obtain ⟨s,rfl⟩ := (by decide : ∀ j : Fin 8, j.val < 3 → ∃ s, synIdx s = j) j hv
  rw [sources] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨g,s,rfl,rfl,rfl⟩

theorem syn_iff (w : Plant) (sd : List PairedVerify.Item) {xs : List Check} (hc : Consistent xs) :
    Red.SynHit w xs ↔ ∃ i, J8.SynHit (spec w i) (states sd xs i).ans := by
  constructor
  · rintro ⟨u,a,b,tp,hs,c,hc',d,hd,ea,eb,ht⟩
    obtain ⟨g,s,rfl,rfl,rfl⟩ := sources_inv hs
    rw [g.lane_site] at ht
    exact ⟨(g,tp),s,_,_,(ans_iff hc sd _ _ _).mpr ⟨c,hc',ea,rfl⟩,
      (ans_iff hc sd _ _ _).mpr ⟨d,hd,eb,rfl⟩,ht⟩
  · rintro ⟨i,s,x,y,hx,hy,ht⟩
    obtain ⟨c,hc',ea,rfl⟩ := (ans_iff hc sd _ _ _).mp hx
    obtain ⟨d,hd,eb,rfl⟩ := (ans_iff hc sd _ _ _).mp hy
    refine ⟨_,_,_,i.2,sources i.1 s,c,hc',d,hd,ea,eb,?_⟩
    rw [i.1.lane_site]
    exact ht

theorem output_addr (w : Plant) (raw : CtrTab) (i : Key) (v : RawLane) (y : BitVec 256) :
    J3.Output w raw (addr i v) y ↔
      (spec w i).rawOut v y = (spec w i).rawTarget v := by
  rw [J3.Output, frame_addr]
  change (siteRed (i.1.site (idx v)) y = _) ↔ _
  rw [show siteRed (i.1.site (idx v)) = mergeNodeOf from if_pos (i.1.shared_site _)]
  rfl

theorem raw_iff (w : Plant) (raw : CtrTab) (sd : List PairedVerify.Item)
    {xs : List Check} (hc : Consistent xs) :
    (∃ c ∈ xs, Physical c.2.2.1 ∧ J3.Output w raw c.2.2.1 c.2.2.2) ↔
      ∃ i, RawHit (spec w i) (states sd xs i).ans := by
  constructor
  · rintro ⟨c,hc',⟨i,v,e⟩,ho⟩
    rw [e,output_addr] at ho
    exact ⟨i,v,_,(ans_iff hc sd i v _).mpr ⟨c,hc',e,rfl⟩,ho⟩
  · rintro ⟨i,v,y,hy,ht⟩
    obtain ⟨c,hc',e,rfl⟩ := (ans_iff hc sd _ _ _).mp hy
    refine ⟨c,hc',⟨i,v,e⟩,?_⟩
    rw [e, output_addr]; exact ht

theorem chain_plain (w : Plant) (raw : CtrTab) (xs : List Check) :
    chainStateOf (plain xs) = chainStateOf xs := by
  refine chainStateOf_filter _ ?_ xs
  intro ch k hk
  apply decide_eq_true
  rintro ⟨i,v,e⟩
  have hf := (rootStage_price w raw hk).2.1
  rw [e,frame_addr] at hf; cases hf

def billed (w : Plant) (raw : CtrTab) (xs : List Check) :=
  outputOrPkChecks w raw xs ∨ Red.SynHit w xs

theorem billed_nil (w : Plant) (raw : CtrTab) : ¬ billed w raw [] := by
  simp [billed, outputOrPkChecks_nil, Red.SynHit]

theorem extracted (w : Plant) (raw : CtrTab) (st : DetSt) :
    ((Struck w raw st ∨ RootHit w st.checks) ∨ Red.SynHit w st.checks) ↔
      billed w raw st.checks ∨ guessChecks w st.checks := by
  rw [struck_split_j8, billed, outputOrPkChecks]
  tauto

theorem billed_iff (w : Plant) (raw : CtrTab) (sd : List PairedVerify.Item)
    {xs : List Check} (hc : Consistent xs) :
    billed w raw xs ↔ outputOrPkChecks w raw (plain xs) ∨
      AnyGroupHit (spec w) (states sd xs) := by
  have ho : J3.outputChecks w raw xs ↔ J3.outputChecks w raw (plain xs) ∨
      ∃ i, RawHit (spec w i) (states sd xs i).ans := by
    rw [← raw_iff w raw sd hc]
    constructor
    · rintro ⟨c,hc',h⟩
      by_cases hp : Physical c.2.2.1
      · exact .inr ⟨c,hc',hp,h⟩
      · exact .inl ⟨c,List.mem_filter.mpr ⟨hc',decide_eq_true hp⟩,h⟩
    · rintro (⟨c,hc',h⟩ | ⟨c,hc',-,h⟩)
      · exact ⟨c,(List.mem_filter.mp hc').1,h⟩
      · exact ⟨c,hc',h⟩
  unfold billed outputOrPkChecks RootHit AnyGroupHit GroupHit
  rw [ho,chain_plain w raw xs,syn_iff w sd hc,exists_or]
  exact (by tauto : ∀ a b c d : Prop, ((a ∨ b) ∨ c) ∨ d ↔ (a ∨ c) ∨ (b ∨ d)) _ _ _ _

theorem weight_zero (w : Plant) (raw : CtrTab) {xs : List Check} (hc : Consistent xs)
    (hb : billed w raw xs) : weight w raw xs = 0 := by
  rcases (billed_iff w raw [] hc).mp hb with (h | h) | ⟨i,hi⟩
  · rw [weight,outputPkWeight,outputWeight,if_pos h,zero_mul,zero_mul]
  · unfold RootHit at h; rw [weight,outputPkWeight,rootWeight,PkChain.pkWeight,if_pos h,mul_zero,zero_mul]
  · unfold weight allMergeWeight
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [mergeWeight,if_pos hi]),mul_zero]

theorem flagged_step (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) (st : DetSt) (hv : Valid st.sd st.checks)
    (q : Query) (hd : hMsgFrameM q = none) (hm : checkMemo st q = none)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    priceR1 w st q + sv * (weight w raw st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if checkFlag w raw (billed w raw) st q y then 0
        else weight w raw (st.record (wordsOf w.vals w.sr raw) q y).checks) := by
  refine (weight_step w raw hh hc st hv q hd hm sv hsv).trans
    (add_le_add le_rfl (mul_le_mul' le_rfl (expectedValue_mono _ fun y => ?_)))
  split
  · rename_i hflag
    rw [record_fresh st _ hd hm]
    exact (weight_zero w raw (hv.cons _ (checkMemo_none hm) y).consistent
      (of_decide_eq_true hflag).2).le
  · exact le_rfl

/-- Only tests completed by this call can cause a first hit. -/
def completed (sp : GroupSpec Node) (a : GroupState) (v : RawLane) (y : BitVec 256) :=
  sp.rawOut v y = sp.rawTarget v ∨ ∃ s ∈ newSyns a.queried v, ∃ x z,
    (a.query v y).ans (synEndpoints s).1 = some x ∧
    (a.query v y).ans (synEndpoints s).2 = some z ∧ sp.synOut s x z = sp.synTarget s

theorem completed_iff (sp : GroupSpec Node) (a : GroupState) (v : RawLane) (y : BitVec 256)
    (hf : a.ans v = none) (hn : ¬ GroupHit sp a.ans) :
    GroupHit sp (a.query v y).ans ↔ completed sp a v y := by
  constructor
  · rintro (⟨u,z,hu,h⟩ | ⟨s,x,z,hx,hz,h⟩)
    · by_cases e : u = v
      · subst u; simp only [GroupState.query, Function.update_self, Option.some.injEq] at hu
        subst z; exact .inl h
      · simp only [GroupState.query, Function.update_of_ne e] at hu
        exact (hn (.inl ⟨u,z,hu,h⟩)).elim
    · have hready : s ∈ synReady (a.query v y).queried :=
        mem_synReady.mpr ⟨by simp [GroupState.queried,hx], by simp [GroupState.queried,hz]⟩
      have nv := GroupState.not_mem_queried_of_none hf
      rw [GroupState.queried_query, synReady_insert nv, Finset.mem_union] at hready
      refine .inr ⟨s,hready.resolve_left ?_,x,z,hx,hz,h⟩
      intro hold
      obtain ⟨h1,h2⟩ := mem_synReady.mp hold
      have e1 : (synEndpoints s).1 ≠ v := fun e => nv (e ▸ h1)
      have e2 : (synEndpoints s).2 ≠ v := fun e => nv (e ▸ h2)
      simp only [GroupState.query, Function.update_of_ne e1] at hx
      simp only [GroupState.query, Function.update_of_ne e2] at hz
      exact hn (.inr ⟨s,x,z,hx,hz,h⟩)
  · rintro (h | ⟨s,-,h⟩)
    · exact .inl ⟨v,y,by simp [GroupState.query],h⟩
    · exact .inr ⟨s,h⟩

theorem shared_flag (w : Plant) (raw : CtrTab) (st : DetSt) (hv : Valid st.sd st.checks)
    (i : Key) (v : RawLane) (hm : checkMemo st (addr i v) = none) (y : BitVec 256) :
    checkFlag w raw (billed w raw) st (addr i v) y = true ↔
      ¬ billed w raw st.checks ∧ completed (spec w i) (states st.sd st.checks i) v y := by
  rw [checkFlag, decide_eq_true_eq]
  refine and_congr_right fun hn => ?_
  have h0 := mt (billed_iff w raw st.sd hv.consistent).mpr hn
  rw [billed_iff w raw st.sd (hv.cons _ (checkMemo_none hm) y).consistent, plain_shared, states_cons,
    or_iff_right (fun h => h0 (.inl h)),
    ← completed_iff _ _ _ _ hm (fun h => h0 (.inr ⟨i,h⟩))]
  constructor
  · rintro ⟨j,hj⟩
    by_cases he : j = i
    · subst j; rw [Function.update_self] at hj; exact hj
    · rw [Function.update_of_ne he] at hj
      exact (h0 (.inr ⟨j,hj⟩)).elim
  · intro h
    exact ⟨i,by rw [Function.update_self]; exact h⟩

end
end ShrincsGolfCandidate.J8.Shared

namespace ShrincsGolfCandidate.J8.Shared

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
local notation "cE" => PkE.circuitCharge
open J3 (checkFlag)
open scoped ENNReal
open Classical
noncomputable section

open S2795.Transfer (shared)

theorem ev_fix {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) : expectedValue mx (fun _ => c) = c := expectedValue_const (by simp) c

theorem ev_avg {α : Type} (mx : ProbComp α) {f g p : α → ℝ≥0∞} {b : ℝ≥0∞} (h : ∀ x ∈ support mx, f x + b ≤ p x + g x) :
    expectedValue mx f + b ≤ expectedValue mx p + expectedValue mx g := by
  conv_lhs => rw [← ev_fix mx b, ← expectedValue_add]
  rw [← expectedValue_add]
  exact expectedValue_mono_of_support h

theorem ev_same {α : Type} (mx : ProbComp α) {f g : α → ℝ≥0∞} (h : ∀ x ∈ support mx, f x = g x) : expectedValue mx f = expectedValue mx g :=
  le_antisymm (expectedValue_mono_of_support fun x hx => (h x hx).le) (expectedValue_mono_of_support fun x hx => (h x hx).ge)

/-- Mean of `F` over the runs of `p` from the cache `c`. -/
noncomputable def sh {α : Type} (p : OracleComp World α) (c : QueryCache HashSpec) (F : α × QueryCache HashSpec → ℝ≥0∞) : ℝ≥0∞ :=
  expectedValue ((simulateQ shared p).run c) F

theorem sh_pure {α : Type} (a : α) (c : QueryCache HashSpec) (F : α × QueryCache HashSpec → ℝ≥0∞) : sh (pure a) c F = F (a, c) := by
  unfold sh; rw [simulateQ_pure, StateT.run_pure, expectedValue_pure]

theorem sh_bind {α β : Type} (p : OracleComp World α) (k : α → OracleComp World β) (c : QueryCache HashSpec) (F : β × QueryCache HashSpec → ℝ≥0∞) :
    sh (p >>= k) c F = sh p c fun x => sh (k x.1) x.2 F := by
  unfold sh; rw [simulateQ_bind, StateT.run_bind, expectedValue_bind]

theorem run_hash (q : Query) (c : QueryCache HashSpec) :
    (simulateQ shared (liftM (World.query (.inr q)) : OracleComp World (BitVec 256))).run c = (HashSpec.randomOracle q).run c := by
  rw [simulateQ_spec_query]; rfl

theorem sh_hash (q : Query) (c : QueryCache HashSpec) (F : BitVec 256 × QueryCache HashSpec → ℝ≥0∞) :
    sh (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) c F = expectedValue ((HashSpec.randomOracle q).run c) F := by
  unfold sh; rw [run_hash]

theorem sh_coin (n : unifSpec.Domain) (c : QueryCache HashSpec) (F : unifSpec.Range n × QueryCache HashSpec → ℝ≥0∞) :
    sh (liftM (World.query (.inl n)) : OracleComp World (unifSpec.Range n)) c F =
      expectedValue (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)) fun x => F (x, c) := by
  unfold sh; rw [simulateQ_spec_query]
  change expectedValue ((do let v ← (liftM (unifSpec.query n) : ProbComp _); pure (v, c)) : ProbComp _) F = _
  rw [expectedValue_bind]; simp only [expectedValue_pure]

open Bgs4.Ext2899.R97 (ind)

/-- Use the minimum hazard and scale one. This form applies to a random
number of recorded checks and charges nothing for steps without a record. -/
theorem additive_step (w : Plant) (raw : CtrTab) (st : DetSt) (hv : Valid st.sd st.checks)
    (q : Query) (hd : hMsgFrameM q = none) (hm : checkMemo st q = none) :
    priceR1 w st q + weight w raw st.checks ≤
      cE + expectedValue ($ᵗ BitVec 256)
        (fun y => weight w raw (st.record (wordsOf w.vals w.sr raw) q y).checks) := by
  let h := cE - PkE.nS
  have he : PkE.nS + h = cE := add_tsub_cancel_of_le J4.nS_le_cE
  have hh : h ≠ ⊤ := ne_top_of_le_ne_top J4.cE_ne_top tsub_le_self
  have step := weight_step w raw hh he.ge st hv q hd hm 1 le_rfl
  rw [one_mul,one_mul] at step
  let a := weight w raw st.checks
  have ha : a ≤ a * (1 - h) + h := by
    calc a = a * 1 := (mul_one _).symm
      _ ≤ a * (1 - h + h) := mul_le_mul' le_rfl le_tsub_add
      _ ≤ _ := by rw [mul_add]; exact add_le_add le_rfl (mul_le_of_le_one_left' (weight_le ..))
  refine (add_le_add le_rfl ha).trans ?_
  rw [← add_assoc]
  refine (add_le_add step le_rfl).trans ?_
  rw [add_right_comm, he]

def spent (xs : List Check) := (xs.map fun _ => cE).sum
def result (w : Plant) (raw : CtrTab) (xs : List Check) :=
  ind (billed w raw xs) + guessSumR1 w xs

def Paid {α : Type} (w : Plant) (raw : CtrTab) (xs : List Check) (c : QueryCache HashSpec)
    (p : OracleComp World (DetOut α)) : Prop :=
  sh p c (fun x => result w raw x.1.2.checks) + (weight w raw xs + spent xs) ≤
    (1 + guessSumR1 w xs) + sh p c (fun x => spent x.1.2.checks)

theorem stop {α : Type} (w : Plant) (raw : CtrTab) (st : DetSt) (hv : Valid st.sd st.checks)
    (c : QueryCache HashSpec) (o : Option (α × ℕ × ℕ)) :
    Paid w raw st.checks c (pure (o,st)) := by
  have h : ind (billed w raw st.checks) + weight w raw st.checks ≤ 1 := by
    unfold ind
    split_ifs with hb
    · rw [weight_zero w raw hv.consistent hb, add_zero]
    · rw [zero_add]; exact weight_le ..
  rw [Paid,sh_pure,sh_pure,result,← add_assoc,add_right_comm (ind _) (guessSumR1 _ _) (weight _ _ _)]
  exact add_le_add (add_le_add h le_rfl) le_rfl

private theorem settle {p a b e r f g : ℝ≥0∞} (hp : p ≠ ⊤)
    (step : p + a ≤ cE + e) (ih : f + (e + (cE + b)) ≤ 1 + (p + r) + g) :
    f + (a + b) ≤ 1 + r + g := by
  refine ENNReal.le_of_add_le_add_right hp ?_
  calc _ = f + ((p + a) + b) := by ac_rfl
    _ ≤ f + ((cE + e) + b) := add_le_add le_rfl (add_le_add step le_rfl)
    _ = f + (e + (cE + b)) := by ac_rfl
    _ ≤ _ := ih
    _ = _ := by ac_rfl

theorem fresh {α : Type} (w : Plant) (raw : CtrTab) (st : DetSt)
    (hv : Valid st.sd st.checks) (c : QueryCache HashSpec) (q : Query)
    (hd : hMsgFrameM q = none) (hm : checkMemo st q = none) (hq : c q = none)
    (D : BitVec 256 → OracleComp World (DetOut α))
    (ih : ∀ y, Paid w raw (st.record (wordsOf w.vals w.sr raw) q y).checks (c.cacheQuery q y) (D y)) :
    Paid w raw st.checks c
      ((liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= D) := by
  have hr : (HashSpec.randomOracle q).run c = ($ᵗ BitVec 256) >>= fun y => pure (y, c.cacheQuery q y) := by
    rw [randomOracle.run_eq,hq]
  unfold Paid at ih ⊢
  simp only [sh_bind,sh_hash,hr,expectedValue_bind,expectedValue_pure]
  refine settle (ne_top_of_le_ne_top J4.nS_ne_top (baseGuessR1_le_nS w st.checks st.sd q))
    (additive_step w raw st hv q hd hm) ?_
  have hsp (y) : spent (st.record (wordsOf w.vals w.sr raw) q y).checks = cE + spent st.checks := by
    rw [record_fresh st _ hd hm]; rfl
  have hgs (y) : guessSumR1 w (st.record (wordsOf w.vals w.sr raw) q y).checks =
      priceR1 w st q + guessSumR1 w st.checks := by
    rw [record_fresh st _ hd hm, guessSumR1]; rfl
  simp only [hsp,hgs] at ih
  have h := expectedValue_mono ($ᵗ BitVec 256) ih
  simp only [expectedValue_add,ev_fix] at h
  exact h

end
end ShrincsGolfCandidate.J8.Shared

namespace ShrincsGolfCandidate.J8.Shared

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
local notation "cE" => PkE.circuitCharge
open J3 (checkFlag)
open scoped ENNReal
open Classical
noncomputable section

open S2795.Transfer (shared)
open Bgs4.Ext2899.R97 (ind probEvent_eq_ev_ind)

/-- The accounting is uniform in the rule used to answer disclosed calls. -/
abbrev Opening := Plant → CtrTab → List PairedVerify.Item → Words → Query → Option (BitVec 256)

noncomputable def callWith (ans : Opening) (w : Plant) (raw : CtrTab) (st : DetSt) (q : Query) : OracleComp World (BitVec 256 × DetSt) :=
  match ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
  | some a => pure (a, st)
  | none => (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y => pure (y, st.record (wordsOf w.vals w.sr raw) q y)

/-- The run of a forger with `rem` calls and `srem` signatures left. -/
noncomputable def runWith (ans : Opening) (w : Plant) (pm : MsgTab) (raw : CtrTab) {α : Type} : OracleComp (World + SigningSpec Sizes69) α →
    Nat → Nat → DetSt → OracleComp World (DetOut α) :=
  OracleComp.construct (fun a rem srem st => pure (some (a, rem, srem), st)) fun q _ next rem srem st =>
    match q, next with
    | .inl (.inl coin), next => (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x => next x rem srem st
    | .inl (.inr q), next => match rem with
      | 0 => pure (none, st)
      | rem + 1 => callWith ans w raw st q >>= fun p => next p.1 rem srem p.2
    | .inr m, next => match rem, srem with
      | rem + 1, srem + 1 => detSign w pm raw st m >>= fun p => next p.1 rem srem p.2
      | _, _ => pure (none, st)

noncomputable def gameWith (ans : Opening) (w : Plant) (pm : MsgTab) (raw : CtrTab) (Q : Nat) (adv : Adversary Sizes69) : OracleComp World DetSt :=
  Prod.snd <$> runWith ans w pm raw (withVerify adv w.pk) Q S2795.LIFETIME ⟨[], [], []⟩

noncomputable def expWith (ans : Opening) (Q : Nat) (adv : Adversary Sizes69) : ProbComp (Plant × CtrTab × DetSt) := do
  let w ← $ᵗ Plant
  let pm ← $ᵗ MsgTab
  let raw ← $ᵗ CtrTab
  let st ← (simulateQ shared (gameWith ans w pm raw Q adv)).run' ∅
  return (w, raw, st)

section
variable (ans : Opening) (w : Plant) (pm : MsgTab) (raw : CtrTab) {α β : Type} (rem srem : Nat) (st : DetSt)

theorem detRun_pure (a : α) : runWith ans w pm raw (pure a) rem srem st = pure (some (a, rem, srem), st) := rfl
theorem detRun_coin (c : unifSpec.Domain) (k : unifSpec.Range c → OracleComp (World + SigningSpec Sizes69) α) :
    runWith ans w pm raw ((liftM ((World + SigningSpec Sizes69).query (.inl (.inl c))) : OracleComp (World + SigningSpec Sizes69) _) >>= k) rem srem st =
      (liftM (World.query (.inl c)) : OracleComp World _) >>= fun x => runWith ans w pm raw (k x) rem srem st := rfl
theorem detRun_hash_zero (q : Query) (k : BitVec 256 → OracleComp (World + SigningSpec Sizes69) α) :
    runWith ans w pm raw ((liftM ((World + SigningSpec Sizes69).query (.inl (.inr q))) : OracleComp (World + SigningSpec Sizes69) _) >>= k) 0 srem st =
      pure (none, st) := rfl
theorem detRun_hash (q : Query) (k : BitVec 256 → OracleComp (World + SigningSpec Sizes69) α) :
    runWith ans w pm raw ((liftM ((World + SigningSpec Sizes69).query (.inl (.inr q))) : OracleComp (World + SigningSpec Sizes69) _) >>= k) (rem + 1) srem st =
      callWith ans w raw st q >>= fun p => runWith ans w pm raw (k p.1) rem srem p.2 := rfl
theorem detRun_sign (m : Message) (k : Option Sig → OracleComp (World + SigningSpec Sizes69) α) :
    runWith ans w pm raw ((liftM ((World + SigningSpec Sizes69).query (.inr m)) : OracleComp (World + SigningSpec Sizes69) _) >>= k) (rem + 1) (srem + 1) st =
      detSign w pm raw st m >>= fun p => runWith ans w pm raw (k p.1) rem srem p.2 := rfl
theorem detRun_sign_stop (m : Message) (k : Option Sig → OracleComp (World + SigningSpec Sizes69) α) (h : rem = 0 ∨ srem = 0) :
    runWith ans w pm raw ((liftM ((World + SigningSpec Sizes69).query (.inr m)) : OracleComp (World + SigningSpec Sizes69) _) >>= k) rem srem st =
      pure (none, st) := by
  rcases h with rfl | rfl
  · rfl
  · cases rem <;> rfl
end

theorem addSig_mem (st : DetSt) (x y : Signed) : y ∈ (st.addSig x).sigs ↔ y = x ∨ y ∈ st.sigs := by
  unfold DetSt.addSig
  split_ifs with h
  · exact ⟨.inr, fun a => a.elim (fun e => e ▸ h) id⟩
  · exact List.mem_cons

theorem signDone_checks (w : Plant) (raw : CtrTab) (st : DetSt) (m : Message)
    (o : Option (MRVal × PairedVerify.Item)) : (signDone w raw st m o).2.checks = st.checks := by
  rcases o with _|⟨r,g⟩
  · rfl
  · exact addSig_checks _ _

structure Inv (W : CWords) (st : DetSt) (c : QueryCache HashSpec) : Prop where
  alive : ∀ x ∈ st.sigs, AliveAt W x.2.2.pos
  seen : ∀ q, (c q).isSome → (hMsgFrameM q).isSome ∨ ∃ ch ∈ st.checks, ch.2.2.1 = q
  /-- A query is recorded once. -/
  nodup : (st.checks.map fun ch => ch.2.2.1).Nodup

variable {raw : CtrTab} {W : CWords} {st : DetSt} {c : QueryCache HashSpec}

theorem Inv.sd (h : Inv W st c) : ∀ g ∈ st.sd, AliveAt W g.pos := fun g hg => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
  exact h.alive x hx

/-- A call that needs no new record. -/
theorem Inv.ro (h : Inv W st c) {q : Query} (hq : (hMsgFrameM q).isSome ∨ ∃ ch ∈ st.checks, ch.2.2.1 = q) {y : BitVec 256 × QueryCache HashSpec}
    (hy : y ∈ support ((HashSpec.randomOracle q).run c)) : Inv W st y.2 := by
  refine ⟨h.alive, fun q' hq' => ?_, h.nodup⟩
  rcases S2795.Budgets.mem_support_ro q c y hy with ⟨-, e⟩ | ⟨-, e⟩
  · rw [e] at hq'; exact h.seen q' hq'
  · by_cases hqq : q' = q
    · rw [hqq]; exact hq
    · rw [e, QueryCache.cacheQuery_of_ne _ _ hqq] at hq'; exact h.seen q' hq'

/-- The search of the signer asks only the message hash, and finds digests on living routes. -/
theorem find_inv (t3 : Nat → Nat) (r0 : SaltSeed) (m : Message) : ∀ (fuel i : Nat) (c : QueryCache HashSpec), Inv W st c →
    ∀ x ∈ support ((simulateQ shared (findM t3 W r0 m fuel i)).run c), Inv W st x.2 ∧ ∀ y, x.1 = some y → AliveAt W y.2.pos
  | 0, i, c, h, x, hx => by
    unfold findM at hx
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact ⟨h, fun _ e => by cases e⟩
  | fuel + 1, i, c, h, x, hx => by
    unfold findM at hx
    rw [simulateQ_bind, StateT.run_bind, run_hash, mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    have h' := h.ro (.inl (by rw [hMsgFrameM_wireHMsg]; rfl)) hy
    split at hx
    · exact find_inv t3 r0 m fuel (i + 1) y.2 h' x hx
    · split_ifs at hx with ha
      · rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
        subst hx; exact ⟨h', fun _ e => by cases e; exact ha⟩
      · exact find_inv t3 r0 m fuel (i + 1) y.2 h' x hx


theorem inv_fresh {W : CWords} {st : DetSt} {c : QueryCache HashSpec}
    (hi : Inv W st c) {q : Query} (hd : hMsgFrameM q = none) (hm : checkMemo st q = none) :
    c q = none ∧ ∀ y, Inv W (st.record W q y) (c.cacheQuery q y) := by
  constructor
  · by_contra hn
    rcases hi.seen q (Option.isSome_iff_ne_none.mpr hn) with h | h
    · rw [hd] at h; cases h
    · exact checkMemo_none hm h
  · intro y
    rw [record_fresh st W hd hm]
    refine ⟨hi.alive,fun t ht => ?_,List.nodup_cons.mpr ⟨?_,hi.nodup⟩⟩
    · by_cases e : t = q
      · exact .inr ⟨_,List.mem_cons_self,e.symm⟩
      · rw [QueryCache.cacheQuery_of_ne _ _ e] at ht
        exact (hi.seen t ht).imp_right fun ⟨a,ha,ea⟩ => ⟨a,List.mem_cons_of_mem _ ha,ea⟩
    · intro h
      obtain ⟨a,ha,e⟩ := List.mem_map.mp h
      exact checkMemo_none hm ⟨a,ha,e⟩

theorem inv_sign (w : Plant) (raw : CtrTab) {st : DetSt} {c : QueryCache HashSpec}
    (hi : Inv (wordsOf w.vals w.sr raw) st c) (m : Message) (o : Option (MRVal × PairedVerify.Item))
    (ha : ∀ y, o = some y → AliveAt (wordsOf w.vals w.sr raw) y.2.pos) :
    Inv (wordsOf w.vals w.sr raw) (signDone w raw st m o).2 c := by
  rcases o with _ | ⟨r,g⟩
  · exact hi
  · refine ⟨fun x hx => ?_,by rw [signDone_checks]; exact hi.seen,
      by rw [signDone_checks]; exact hi.nodup⟩
    rcases (addSig_mem st (m,r,g) x).mp hx with rfl | hx
    · exact ha _ rfl
    · exact hi.alive x hx

private theorem average {α : Type} (mx : ProbComp α) {f g : α → ℝ≥0∞} {a b : ℝ≥0∞}
    (h : ∀ x ∈ support mx, f x + a ≤ b + g x) :
    expectedValue mx f + a ≤ b + expectedValue mx g :=
  (ev_avg (p := fun _ => b) mx h).trans (add_le_add (ev_fix mx b).le le_rfl)

variable (ans : Opening)

theorem run_paid (w : Plant) (pm : MsgTab) (raw : CtrTab) {α : Type}
    (p : OracleComp (World + SigningSpec Sizes69) α) :
    ∀ n s st c, Inv (wordsOf w.vals w.sr raw) st c → Valid st.sd st.checks →
      Paid w raw st.checks c (runWith ans w pm raw p n s st) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro n s st c hi hv
    exact stop w raw st hv c _
  | query_bind q k ih =>
    intro n s st c hi hv
    rcases q with (a | q) | m
    · rw [detRun_coin]
      rw [Paid,sh_bind,sh_bind,sh_coin a,sh_coin a]
      exact average _ fun y _ => ih y n s st c hi hv
    · cases n with
      | zero => rw [detRun_hash_zero]; exact stop w raw st hv c _
      | succ n =>
        rw [detRun_hash, callWith]
        cases ho : ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
        | some a => simp only [pure_bind]; exact ih a n s st c hi hv
        | none =>
          simp only [bind_assoc,pure_bind]
          let W := wordsOf w.vals w.sr raw
          by_cases hq : (hMsgFrameM q).isSome ∨ ∃ ch ∈ st.checks, ch.2.2.1 = q
          · simp only [Paid,sh_bind,sh_hash]
            refine average _ fun y hy => ?_
            have hi' := hi.ro hq hy
            have he : (st.record W q y.1).sigs = st.sigs ∧ (st.record W q y.1).checks = st.checks := by
              unfold DetSt.record
              cases hd : hMsgFrameM q with
              | none => dsimp only; rw [if_pos (hq.resolve_left (by simp [hd]))]; exact ⟨rfl,rfl⟩
              | some p => obtain ⟨r,m⟩ := p; exact ⟨rfl,rfl⟩
            have ih' := ih y.1 n s (st.record W q y.1) y.2
              ⟨by rw [he.1]; exact hi'.alive,by rw [he.2]; exact hi'.seen,by rw [he.2]; exact hi'.nodup⟩
              (hv.record _ q _)
            rw [he.2] at ih'
            exact ih'
          · have hd : hMsgFrameM q = none := by
              by_contra hn; exact hq (.inl (Option.isSome_iff_ne_none.mpr hn))
            have hm : checkMemo st q = none := by
              cases e : checkMemo st q with
              | none => rfl
              | some z =>
                obtain ⟨a,ha,eq,-⟩ := checkMemo_some e
                exact (hq (.inr ⟨a,ha,eq⟩)).elim
            obtain ⟨hc,hi'⟩ := inv_fresh hi hd hm
            exact fresh w raw st hv c q hd hm hc _ fun y =>
              ih y n s _ _ (hi' y) (hv.record W q y)
    · by_cases hz : n = 0 ∨ s = 0
      · rw [detRun_sign_stop ans _ _ _ _ _ _ _ _ hz]; exact stop w raw st hv c _
      push Not at hz
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.1
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.2
      rw [detRun_sign,detSign]
      simp only [bind_assoc,pure_bind,Paid,sh_bind]
      unfold sh
      refine average _ fun x hx => ?_
      obtain ⟨hi',ha⟩ := find_inv (l3CarryOf w.vals w.sr) (saltSeed (pm m)) m M_FTS 0 c hi x hx
      have ih' := ih (signDone w raw st m x.1).1 n s _ x.2
        (inv_sign w raw hi' m x.1 ha) (hv.sign w raw m x.1)
      rw [signDone_checks] at ih'
      exact ih'

theorem additive_mean (adv : Adversary Sizes69) (Q : ℕ) :
    expectedValue (expWith ans Q adv) (fun x => result x.1 x.2.1 x.2.2.checks) ≤
      expectedValue (expWith ans Q adv) (fun x => spent x.2.2.checks) := by
  unfold expWith
  simp only [expectedValue_bind,expectedValue_pure]
  refine expectedValue_mono _ fun w => expectedValue_mono _ fun pm =>
    expectedValue_mono _ fun raw => ?_
  have h := run_paid ans w pm raw (withVerify adv w.pk) Q S2795.LIFETIME ⟨[],[],[]⟩ ∅
    ⟨fun _ h => (List.not_mem_nil h).elim,fun _ h => by simp at h,List.nodup_nil⟩ (valid_nil _)
  simp only [Paid,weight_nil,spent,List.map_nil,List.sum_nil,guessSumR1,add_zero] at h
  rw [add_comm 1] at h
  unfold gameWith
  simp only [simulateQ_map,StateT.run'_eq,StateT.run_map,expectedValue_map]
  exact ENNReal.le_of_add_le_add_right ENNReal.one_ne_top h

theorem recorded_le (w : Plant) (raw : CtrTab) (st : DetSt) (q : Query) (y : BitVec 256) :
    (st.record (wordsOf w.vals w.sr raw) q y).checks.length ≤ st.checks.length + 1 := by
  unfold DetSt.record
  split
  · exact Nat.le_succ _
  · split
    · exact Nat.le_succ _
    · exact le_rfl

/-- Only external hash requests can add one check. Even a failed
signature attempt consumes budget without enlarging this list. -/
theorem run_length (w : Plant) (pm : MsgTab) (raw : CtrTab) {α : Type}
    (p : OracleComp (World + SigningSpec Sizes69) α) :
    ∀ n s st c, sh (runWith ans w pm raw p n s st) c (fun x => x.1.2.checks.length) ≤
      ((st.checks.length + n : Nat) : ℝ≥0∞) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro n s st c
    rw [detRun_pure,sh_pure]; exact Nat.cast_le.mpr (Nat.le_add_right _ _)
  | query_bind q k ih =>
    intro n s st c
    rcases q with (a | q) | m
    · rw [detRun_coin,sh_bind,sh_coin]
      exact (expectedValue_mono _ fun y => ih y n s st c).trans (ev_fix _ _).le
    · cases n with
      | zero => rw [detRun_hash_zero,sh_pure]; exact le_rfl
      | succ n =>
        rw [detRun_hash,callWith]
        cases ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
        | some a =>
          rw [pure_bind]
          exact (ih a n s st c).trans (Nat.cast_le.mpr (Nat.le_succ _))
        | none =>
          simp only [bind_assoc,pure_bind,sh_bind,sh_hash]
          refine (expectedValue_mono _ ?_).trans (ev_fix _ _).le
          intro y
          refine (ih y.1 n s _ y.2).trans (Nat.cast_le.mpr ?_)
          have := recorded_le w raw st q y.1
          omega
    · by_cases hz : n = 0 ∨ s = 0
      · rw [detRun_sign_stop ans _ _ _ _ _ _ _ _ hz,sh_pure]
        exact Nat.cast_le.mpr (Nat.le_add_right _ _)
      push Not at hz
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.1
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.2
      rw [detRun_sign,detSign]
      simp only [bind_assoc,pure_bind,sh_bind]
      unfold sh
      refine (expectedValue_mono _ ?_).trans (ev_fix _ _).le
      intro x
      refine (ih _ n s _ x.2).trans (Nat.cast_le.mpr ?_)
      rw [signDone_checks]
      exact Nat.le_succ _

theorem exp_length (adv : Adversary Sizes69) (Q : ℕ) :
    expectedValue (expWith ans Q adv) (fun x => (x.2.2.checks.length : ℝ≥0∞)) ≤ Q := by
  unfold expWith
  simp only [expectedValue_bind,expectedValue_pure]
  refine (expectedValue_mono _ ?_).trans (ev_fix _ _).le
  intro w
  refine (expectedValue_mono _ ?_).trans (ev_fix _ _).le
  intro pm
  refine (expectedValue_mono _ ?_).trans (ev_fix _ _).le
  intro raw
  unfold gameWith
  simp only [simulateQ_map,StateT.run'_eq,StateT.run_map,expectedValue_map]
  have h := run_length ans w pm raw (withVerify adv w.pk) Q S2795.LIFETIME ⟨[],[],[]⟩ ∅
  rw [List.length_nil, Nat.zero_add] at h
  exact h

theorem spent_half_le (xs : List Check) :
    spent xs + (xs.map fun ch => J4.halfBadCharge ch.1).sum ≤
      (xs.map fun ch => cE + cE * surcharge ch.1).sum := by
  induction xs with
  | nil => simp [spent]
  | cons c xs ih =>
    simp only [spent,List.map_cons,List.sum_cons]
    rw [add_add_add_comm]
    exact add_le_add (add_le_add le_rfl (J4.halfBadCharge_le_surcharge c.1)) ih

/-- Combine the additive account with any posterior guess bound. Extra costs,
including global events, are paid once outside the per-record sum. -/
theorem strikes_le (adv : Adversary Sizes69) (Q : ℕ) (extra : ℝ≥0∞)
    (posterior : Pr[fun x => guessChecks x.1 x.2.2.checks ∧ ¬ billed x.1 x.2.1 x.2.2.checks | expWith ans Q adv] ≤
      expectedValue (expWith ans Q adv) (fun x => guessSumR1 x.1 x.2.2.checks) +
      expectedValue (expWith ans Q adv) (fun x =>
        (x.2.2.checks.map fun ch => J4.halfBadCharge ch.1).sum) + extra) :
    Pr[fun x => (Struck x.1 x.2.1 x.2.2 ∨ RootHit x.1 x.2.2.checks) ∨
      Red.SynHit x.1 x.2.2.checks | expWith ans Q adv] ≤
      expectedValue (expWith ans Q adv) (fun x =>
        (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).sum) + extra := by
  have h0 : Pr[fun x => (Struck x.1 x.2.1 x.2.2 ∨ RootHit x.1 x.2.2.checks) ∨
      Red.SynHit x.1 x.2.2.checks | expWith ans Q adv] ≤
      Pr[fun x => billed x.1 x.2.1 x.2.2.checks | expWith ans Q adv] +
      Pr[fun x => guessChecks x.1 x.2.2.checks ∧ ¬ billed x.1 x.2.1 x.2.2.checks | expWith ans Q adv] :=
    (probEvent_mono fun x _ h => by
      by_cases hb : billed x.1 x.2.1 x.2.2.checks
      · exact .inl hb
      exact .inr ⟨((extracted x.1 x.2.1 x.2.2).mp h).resolve_left hb,hb⟩).trans (probEvent_or_le _ _ _)
  refine h0.trans ((add_le_add le_rfl posterior).trans ?_)
  rw [← add_assoc]
  refine add_le_add ?_ le_rfl
  rw [probEvent_eq_ev_ind,← add_assoc,← expectedValue_add]
  refine (add_le_add (additive_mean ans adv Q) le_rfl).trans ?_
  rw [← expectedValue_add]
  exact expectedValue_mono _ fun x => spent_half_le x.2.2.checks

end
end ShrincsGolfCandidate.J8.Shared
