import ShrincsGolfCandidate.Match.SmWeight

/-!
# Charging merge guesses once per hidden set

Checks are newest first. The tail of each cons cell is exactly the history available
when its head was recorded. The potential is the posterior probability of the union
itself, so the fresh-query step only has to bound its increment.
-/

namespace ShrincsGolfCandidate.J8

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (cE)
open PkG (signed_seen l3CarryOf_seen alive_seen)
open PkJ (swOf reveal skipOk_signed signedWords_nil addSig_mem addSig_checks)
open PkJ.RunBill (ev_fix ev_avg ev_same sh sh_pure sh_bind sh_hash sh_coin Inv find_inv find_congr hid seen_of_hid)
open J4 (baseGuess baseGuess_seen baseGuess_ne_top halfBadCharge halfBadCharge_ne_top
  guessProb_le outBound)
open scoped ENNReal

/-- The lane is deliberately absent. Both decoded inputs remain part of the key,
even if only one of them is hidden. -/
structure MergeKeyR1 where
  pos : PosN
  r : Fin 14
  c : OwnerN pos.val (r.val + 1)
  a : Node
  b : Node

/-- Only the eight-lane rounds participate. The frame length condition forces
exactly two inputs at every merge, as shown in `mergeFrameR1_merge`. -/
noncomputable def mergeFrameR1 (q : Query) : Option MergeKeyR1 :=
  match frame q with
  | some (.bgsMerge p r o x, [a, b]) =>
    if 2 ≤ r.val then some ⟨p, r, ⟨child r.val o.val x.val, Red.child_lt o.isLt x.isLt⟩, a, b⟩
    else none
  | _ => none

theorem mergeFrameR1_merge {q : Query} {p : PosN} {r : Fin 14}
    {o : OwnerN p.val r.val} {x : Fin (2 ^ roundL r.val)} {xs : List Node}
    (hf : frame q = some (.bgsMerge p r o x, xs)) (hr : 2 ≤ r.val) :
    ∃ a b, xs = [a, b] ∧ mergeFrameR1 q =
      some ⟨p, r, ⟨child r.val o.val x.val, Red.child_lt o.isLt x.isLt⟩, a, b⟩ := by
  have hl : xs.length = 2 := (S2795.Red.decodeBy_spec hf).1.1
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
  exact ⟨a, b, rfl, by simp only [mergeFrameR1, hf, if_pos hr]⟩

namespace MergeKeyR1

variable (k : MergeKeyR1)

/-- Site whose answer supplies side `i` of the child's top pair. -/
def site (i : Fin 2) : Site :=
  .bgsEdge k.pos ⟨k.r.val + 1, by omega⟩ k.c ⟨0, S2795.Red.roundL_pos _⟩ i
    ⟨CodeW.cap (k.r.val + 1) 0 - 1, Nat.sub_lt
      ((by decide : ∀ r < 15, 0 < CodeW.cap r 0) (k.r.val + 1) (by omega)) (by decide)⟩

theorem site_ne : k.site 0 ≠ k.site 1 := by
  intro e
  have h := congrArg (fun s : Site => match s with
    | .bgsEdge _ _ _ _ i _ => i.val
    | _ => 0) e
  exact Nat.zero_ne_one h

def input (i : Fin 2) : Node := if i = 0 then k.a else k.b

def truth (w : Plant) (i : Fin 2) : Node := chainNodeOf (w.av (k.site i))

/-- Top edges depend only on the digest part of the signing history. -/
theorem disclosed_iff (sd : List GoodDigest) (sw : Words) (i : Fin 2) :
    Disclosed sd sw (.inr (k.site i)) ↔ Disclosed sd (fun _ => none) (.inr (k.site i)) := by
  simp only [PkE.disclosed_iff, site, PkE.DiscK]

open Classical in
noncomputable def disc (sd : List GoodDigest) : Finset (Fin 2) :=
  Finset.univ.filter fun i => Disclosed sd (fun _ => none) (.inr (k.site i))

theorem hidden_iff (sd : List GoodDigest) (sw : Words) (i : Fin 2) :
    i ∈ hiddenParents (k.disc sd) ↔ ¬ Disclosed sd sw (.inr (k.site i)) := by
  simp only [hiddenParents, disc, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
    true_and, k.disclosed_iff sd sw]

/-- Equivalent closed form through the edge predicate over `hist`.
Its subtree clause uses `CodeW.known`, defined by `CodeW.knownRev`. -/
theorem hidden_edgeK (sd : List GoodDigest) (i : Fin 2) :
    i ∈ hiddenParents (k.disc sd) ↔
      ¬ EdgeK (posU k.pos.val) (hist sd k.pos.val) (k.r.val + 1) k.c.val 0 i.val
        (CodeW.cap (k.r.val + 1) 0) := by
  rw [k.hidden_iff sd (fun _ => none)]
  exact not_congr (PkE.disclosed_edgeEnd k.pos ⟨k.r.val + 1, by omega⟩ k.c
    ⟨0, S2795.Red.roundL_pos _⟩ i)

theorem hidden_anti {sd sd' : List GoodDigest} (hd : ∀ g ∈ sd, g ∈ sd') :
    hiddenParents (k.disc sd') ⊆ hiddenParents (k.disc sd) := by
  intro i hi
  rw [k.hidden_iff sd (fun _ => none)]
  exact fun h => (k.hidden_iff sd' (fun _ => none) i).mp hi
    (PkJ.disclosed_mono hd (fun _ _ h => h) _ h)

/- Each old check contributes its own snapshot, even after further signatures. -/
open Classical in
noncomputable def seenH (earlier : List Check) : Finset (Finset (Fin 2)) :=
  Finset.univ.filter fun H => ∃ ch ∈ earlier, mergeFrameR1 ch.2.2.1 = some k ∧
    hiddenParents (k.disc ch.1) = H

theorem mem_seenH (earlier : List Check) (H : Finset (Fin 2)) :
    H ∈ k.seenH earlier ↔ ∃ ch ∈ earlier, mergeFrameR1 ch.2.2.1 = some k ∧
      hiddenParents (k.disc ch.1) = H := by
  simp only [seenH, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Only the disclosure and history fields are read by `GroupState.guessCharge`. -/
noncomputable def charge (earlier : List Check) (sd : List GoodDigest) : ℝ≥0∞ :=
  GroupState.guessCharge ⟨fun _ => none, k.disc sd, k.seenH earlier⟩

theorem charge_le (earlier : List Check) (sd : List GoodDigest) :
    k.charge earlier sd ≤ PkE.nC := by
  unfold charge GroupState.guessCharge
  dsimp only
  split
  · exact bot_le
  split
  · exact bot_le
  · exact le_rfl
  · exact (mul_le_mul' (le_refl PkE.nC) nC_le_one).trans (mul_one _).le

/-- The concrete two-input event expressed in the coordinates of `SmWeight`. -/
theorem match_iff (sd : List GoodDigest) (sw : Words) (w : Plant) (s : Site)
    (hp : parents s = [.inr (k.site 0), .inr (k.site 1)]) :
    HiddenMatch w.vals sd sw s [k.a, k.b] ↔
      MergeHiddenMatch (k.truth w) k.input (k.disc sd) := by
  unfold HiddenMatch
  rw [hp]
  constructor
  · rintro ⟨⟨u, hu, hn⟩, h⟩
    constructor
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact ⟨0, (k.hidden_iff sd sw 0).mpr hn⟩
      · exact ⟨1, (k.hidden_iff sd sw 1).mpr hn⟩
    · intro i hi
      have hn := (k.hidden_iff sd sw i).mp hi
      fin_cases i
      · exact Option.some.inj (h 0 _ rfl hn)
      · exact Option.some.inj (h 1 _ rfl hn)
  · rintro ⟨⟨i, hi⟩, h⟩
    constructor
    · refine ⟨.inr (k.site i), ?_, (k.hidden_iff sd sw i).mp hi⟩
      fin_cases i <;> simp
    · rintro (_ | (_ | n)) u hu hn
      · obtain rfl := Option.some.inj hu
        exact congrArg some (h 0 ((k.hidden_iff sd sw 0).mpr hn))
      · obtain rfl := Option.some.inj hu
        exact congrArg some (h 1 ((k.hidden_iff sd sw 1).mpr hn))
      · simp at hu

end MergeKeyR1

theorem mergeFrameR1_spec {q : Query} {k : MergeKeyR1} (hf : mergeFrameR1 q = some k)
    (w : Plant) (sd : List GoodDigest) (sw : Words) (y : BitVec 256) :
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
          ⟨p, r, ⟨child r.val o.val x.val, Red.child_lt o.isLt x.isLt⟩, a, b⟩
          sd sw w (.bgsMerge p r o x) rfl
    · cases hf
  · cases hf

/-- R1 price at the current digest history `sd` with exactly the earlier checks.
The signing words can be omitted by `MergeKeyR1.disclosed_iff`. -/
noncomputable def baseGuessR1 (w : Plant) (earlier : List Check) (sd : List GoodDigest)
    (q : Query) : ℝ≥0∞ :=
  match mergeFrameR1 q with
  | some k => k.charge earlier sd
  | none => baseGuess w q

theorem baseGuessR1_seen {sd : List GoodDigest} {sw : Words} {w0 w : Plant}
    (h : Seen sd sw w0 w) (earlier : List Check) (sd' : List GoodDigest) (q : Query) :
    baseGuessR1 w earlier sd' q = baseGuessR1 w0 earlier sd' q := by
  unfold baseGuessR1
  rw [baseGuess_seen h q]

theorem baseGuessR1_le_baseGuess (w : Plant) (earlier : List Check) (sd : List GoodDigest)
    (q : Query) : baseGuessR1 w earlier sd q ≤ baseGuess w q := by
  unfold baseGuessR1
  cases hf : mergeFrameR1 q with
  | none => exact le_rfl
  | some k =>
    rw [(mergeFrameR1_spec hf w sd (fun _ => none) 0).1]
    exact k.charge_le earlier sd

theorem baseGuessR1_add_outBound_le_cE (w : Plant) (earlier : List Check)
    (sd : List GoodDigest) (q : Query) :
    baseGuessR1 w earlier sd q + outBound w q ≤ cE :=
  (add_le_add (baseGuessR1_le_baseGuess w earlier sd q) le_rfl).trans
    (J4.baseGuess_add_outBound_le_cE w q)

theorem baseGuessR1_le_nS (w : Plant) (earlier : List Check) (sd : List GoodDigest)
    (q : Query) : baseGuessR1 w earlier sd q ≤ PkE.nS :=
  (baseGuessR1_le_baseGuess w earlier sd q).trans (J4.baseGuess_le_nS w q)

/-- Rechecking an old class cannot enlarge the union, even with arbitrary
intervening checks and disclosures. -/
theorem guessChecks_repeat {q : Query} {k : MergeKeyR1} {earlier : List Check}
    {sd : List GoodDigest} (hf : mergeFrameR1 q = some k)
    (hr : hiddenParents (k.disc sd) ∈ k.seenH earlier) (w : Plant) (sw : Words)
    (y : BitVec 256) (hg : J3.Guess w (sd, sw, q, y)) : guessChecks w earlier := by
  obtain ⟨⟨d, t, p, z⟩, hc, hp, he⟩ := (k.mem_seenH _ _).mp hr
  refine ⟨(d, t, p, z), hc, (mergeFrameR1_spec hp w d t z).2.mpr ?_⟩
  exact mergeGuess_dup _ _ he ((mergeFrameR1_spec hf w sd sw y).2.mp hg)

/-- The two top edges are distinct hidden sites when both coordinates are hidden.
For a singleton we only use the marginal of that hidden site. -/
theorem MergeKeyR1.fresh_le (k : MergeKeyR1) (earlier : List Check) (sd : List GoodDigest)
    (sw : Words) (w0 : Plant) (hn : hiddenParents (k.disc sd) ∉ k.seenH earlier) :
    Pr[fun w => MergeHiddenMatch (k.truth w) k.input (k.disc sd) | rem sd sw w0] ≤
      k.charge earlier sd := by
  unfold charge GroupState.guessCharge
  dsimp only
  rw [if_neg hn]
  cases hc : (hiddenParents (k.disc sd)).card with
  | zero =>
    rw [probEvent_eq_zero_iff.2 fun w _ h =>
      (Finset.nonempty_iff_ne_empty.mp h.1 (Finset.card_eq_zero.mp hc)).elim]
    exact bot_le
  | succ n =>
    cases n with
    | zero =>
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
      have hm : i ∈ hiddenParents (k.disc sd) := hi.symm ▸ Finset.mem_singleton_self i
      refine (probEvent_mono fun w _ h => (h.2 i hm).symm).trans
        (PkE.site_hidden_plain sd sw w0 (s := k.site i) rfl ((k.hidden_iff sd sw i).mp hm)
          (A := fun z => chainNodeOf z = k.input i) (PkE.mass_chain _))
    | succ m =>
      have hle := hiddenParents_card_le_two (k.disc sd)
      have hu : hiddenParents (k.disc sd) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simp only [Fintype.card_fin]; omega)
      have hm (i : Fin 2) : i ∈ hiddenParents (k.disc sd) := by rw [hu]; simp
      refine (probEvent_mono fun w _ h => ?_).trans
        (PkE.sites_hidden_plain sd sw w0 (s := k.site 0) (t := k.site 1) rfl rfl k.site_ne ((k.hidden_iff sd sw 0).mp (hm 0))
          ((k.hidden_iff sd sw 1).mp (hm 1))
          (A := fun z => chainNodeOf z = k.input 0) (B := fun z => chainNodeOf z = k.input 1)
          (PkE.mass_chain _) (PkE.mass_chain _))
      exact ⟨(h.2 0 (hm 0)).symm, (h.2 1 (hm 1)).symm⟩

/-- Sum of R1 prices in the reverse chronological order of `DetSt.checks`. -/
noncomputable def guessSumR1 (w : Plant) : List Check → ℝ≥0∞
  | [] => 0
  | ch :: earlier => baseGuessR1 w earlier ch.1 ch.2.2.1 + guessSumR1 w earlier

theorem guessSumR1_seen {sd : List GoodDigest} {sw : Words} {w0 w : Plant}
    (h : Seen sd sw w0 w) (checks : List Check) :
    guessSumR1 w checks = guessSumR1 w0 checks := by
  induction checks with
  | nil => rfl
  | cons ch l ih => rw [guessSumR1, guessSumR1, baseGuessR1_seen h, ih]

namespace R1

noncomputable def cost (w : Plant) (earlier : List Check) (sd : List GoodDigest)
    (q : Query) : ℝ≥0∞ :=
  baseGuessR1 w earlier sd q + halfBadCharge sd

theorem cost_seen (earlier : List Check) (sd : List GoodDigest) (sw : Words)
    (w0 w : Plant) (sd' : List GoodDigest) (q : Query) (h : Seen sd sw w0 w) :
    cost w earlier sd' q = cost w0 earlier sd' q := by
  unfold cost
  rw [baseGuessR1_seen h]

theorem cost_ne_top (w : Plant) (earlier : List Check) (sd : List GoodDigest) (q : Query) :
    cost w earlier sd q ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top (baseGuess_ne_top w q)
    (baseGuessR1_le_baseGuess w earlier sd q), halfBadCharge_ne_top sd⟩

noncomputable def bill (w : Plant) (checks : List Check) : ℝ≥0∞ :=
  guessSumR1 w checks + (checks.map fun ch => halfBadCharge ch.1).sum

theorem bill_cons (w : Plant) (earlier : List Check) (sd : List GoodDigest)
    (sw : Words) (q : Query) (y : BitVec 256) :
    bill w ((sd, sw, q, y) :: earlier) = cost w earlier sd q + bill w earlier := by
  simp only [bill, cost, guessSumR1, List.map_cons, List.sum_cons]
  exact add_add_add_comm _ _ _ _

theorem bill_seen {sd : List GoodDigest} {sw : Words} {w0 w : Plant}
    (h : Seen sd sw w0 w) (checks : List Check) : bill w checks = bill w0 checks := by
  unfold bill
  rw [guessSumR1_seen h]

noncomputable def unionPot (sd : List GoodDigest) (sw : Words) (w0 : Plant)
    (checks : List Check) : ℝ≥0∞ :=
  Pr[fun w => guessChecks w checks | rem sd sw w0]

theorem pot_nil (sd : List GoodDigest) (sw : Words) (w0 : Plant) :
    unionPot sd sw w0 [] = 0 :=
  probEvent_eq_zero_iff.mpr fun _ _ h => by obtain ⟨_, h, _⟩ := h; cases h

/-- Only the increment of the union is charged. Its new member may have
positive probability even in the zero-price repeat case. -/
theorem unionPot_query {sd : List GoodDigest} {sw : Words} {w0 : Plant}
    (hk : SkipOk sw) (hc : SignedConsistent sd sw) (earlier : List Check)
    (q : Query) (y : BitVec 256) :
    unionPot sd sw w0 ((sd, sw, q, y) :: earlier) ≤ unionPot sd sw w0 earlier + cost w0 earlier sd q := by
  have step (h : Pr[fun w => J3.Guess w (sd, sw, q, y) | rem sd sw w0] ≤ cost w0 earlier sd q) :
      unionPot sd sw w0 ((sd, sw, q, y) :: earlier) ≤ unionPot sd sw w0 earlier + cost w0 earlier sd q := by
    refine le_trans ((probEvent_mono fun w _ hg => ?_).trans
      (probEvent_or_le _ (fun w => guessChecks w earlier) (fun w => J3.Guess w (sd, sw, q, y))))
      (add_le_add le_rfl h)
    obtain ⟨ch, hm, hit⟩ := hg
    rcases List.mem_cons.mp hm with rfl | hm
    · exact .inr hit
    · exact .inl ⟨ch, hm, hit⟩
  cases hf : mergeFrameR1 q with
  | none =>
    apply step
    unfold cost baseGuessR1
    rw [hf]
    exact guessProb_le hk hc q
  | some k =>
    by_cases hr : hiddenParents (k.disc sd) ∈ k.seenH earlier
    · refine le_trans (b := unionPot sd sw w0 earlier) (probEvent_mono fun w _ hg => ?_) le_self_add
      obtain ⟨ch, hm, hit⟩ := hg
      rcases List.mem_cons.mp hm with rfl | hm
      · exact guessChecks_repeat hf hr w sw y hit
      · exact ⟨ch, hm, hit⟩
    · apply step
      unfold cost baseGuessR1
      rw [hf]
      exact (probEvent_mono fun w _ hg => (mergeFrameR1_spec hf w sd sw y).2.mp hg).trans
        ((k.fresh_le earlier sd sw w0 hr).trans le_self_add)

theorem reveal_pot (raw : CtrTab) {sd sd' : List GoodDigest} (hd : ∀ g ∈ sd, g ∈ sd')
    {w0 : Plant} (h0 : ∀ g ∈ sd', AliveAt (wordsOf w0.sr raw) g.pos) (checks : List Check) :
    expectedValue (rem sd (swOf raw sd w0) w0) (fun w => unionPot sd' (swOf raw sd' w) w checks) =
      unionPot sd (swOf raw sd w0) w0 checks := by
  classical
  unfold unionPot
  simp only [PkE.prob_eq_ev]
  exact reveal raw hd h0 (fun _ w => if guessChecks w checks then 1 else 0) fun _ _ _ _ => rfl

/- The posterior run induction follows J8.guessOnly_run_le. The old checks and
their bill survive a signature. Only a fresh recorded hash changes the bill. -/
noncomputable abbrev potS (raw : CtrTab) (st : DetSt) (w0 : Plant) : ℝ≥0∞ :=
  unionPot st.sd (swOf raw st.sd w0) w0 st.checks

def Paid {α : Type} (raw : CtrTab) (st : DetSt) (c : QueryCache HashSpec) (w0 : Plant)
    (D : Plant → OracleComp World (DetOut α)) : Prop :=
  expectedValue (hid raw st w0) (fun w => sh (D w) c fun x => gOnlyHit w x.1.2) + bill w0 st.checks ≤
    potS raw st w0 + expectedValue (hid raw st w0) fun w => sh (D w) c fun x => bill w x.1.2.checks

private theorem paid_congr {α : Type} {raw : CtrTab} {st : DetSt} {c : QueryCache HashSpec}
    {w0 : Plant} {D D' : Plant → OracleComp World (DetOut α)}
    (h : Paid raw st c w0 D)
    (e : ∀ w, Seen st.sd (swOf raw st.sd w0) w0 w → D' w = D w) :
    Paid raw st c w0 D' := by
  unfold Paid at h ⊢
  rw [ev_same (f := fun w => sh (D' w) c fun x => gOnlyHit w x.1.2) _ fun w hw => by rw [e w (seen_of_hid hw)],
    ev_same (f := fun w => sh (D' w) c fun x => bill w x.1.2.checks) _ fun w hw => by rw [e w (seen_of_hid hw)]]
  exact h

private theorem paid_stop {α : Type} {raw : CtrTab} {st : DetSt} {c : QueryCache HashSpec}
    (w0 : Plant) (o : Option (α × ℕ × ℕ)) :
    Paid raw st c w0 fun _ => pure (o, st) := by
  classical
  unfold Paid; simp only [sh_pure]
  have eBill : expectedValue (hid raw st w0) (fun w => bill w st.checks) = bill w0 st.checks := by
    rw [ev_same _ fun w hw => bill_seen (seen_of_hid hw) st.checks, ev_fix]
  rw [eBill]
  refine add_le_add ?_ le_rfl
  unfold potS unionPot
  rw [PkE.prob_eq_ev]
  exact le_rfl

private theorem paid_coin {α : Type} {raw : CtrTab} {st : DetSt} {c : QueryCache HashSpec}
    {w0 : Plant} (i : unifSpec.Domain) {D : unifSpec.Range i → Plant → OracleComp World (DetOut α)}
    (h : ∀ x, Paid raw st c w0 (D x)) :
    Paid raw st c w0 fun w => (liftM (World.query (.inl i)) : OracleComp World (unifSpec.Range i)) >>= fun x => D x w := by
  unfold Paid at h ⊢
  simp only [sh_bind, sh_coin]
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (hid raw st w0)]
  exact (ev_avg _ fun x _ => h x).trans (add_le_add (ev_fix _ _).le le_rfl)

private theorem paid_fresh {α : Type} {raw : CtrTab} {st : DetSt} {c : QueryCache HashSpec}
    {w0 : Plant} (hi : Inv (wordsOf w0.sr raw) st c) {q : Query} (hcq : c q = none)
    {D : BitVec 256 → Plant → OracleComp World (DetOut α)}
    (h : ∀ y, Paid raw { st with checks := (st.sd, swOf raw st.sd w0, q, y) :: st.checks } (c.cacheQuery q y) w0 (D y)) :
    Paid raw st c w0 fun w => (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y => D y w := by
  have hr : (HashSpec.randomOracle q).run c = ($ᵗ BitVec 256) >>= fun y => pure (y, c.cacheQuery q y) := by
    rw [randomOracle.run_eq, hcq]
  unfold Paid at h ⊢
  simp only [sh_bind, sh_hash, hr, expectedValue_bind, expectedValue_pure]
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (hid raw st w0)]
  have h2 : expectedValue ($ᵗ BitVec 256) (fun y => unionPot st.sd (swOf raw st.sd w0) w0 ((st.sd, swOf raw st.sd w0, q, y) :: st.checks)) ≤
      unionPot st.sd (swOf raw st.sd w0) w0 st.checks + cost w0 st.checks st.sd q := by
    refine le_trans (expectedValue_mono _ fun y =>
      unionPot_query (w0 := w0) (skipOk_signed w0.sr raw st.sd) hi.consistent st.checks q y) (ev_fix _ _).le
  have hb := bill_cons w0 st.checks st.sd (swOf raw st.sd w0) q
  dsimp only at h
  simp only [hb] at h
  have h1 := ev_avg ($ᵗ BitVec 256) fun y _ => h y
  refine (ENNReal.add_le_add_iff_left (cost_ne_top w0 st.checks st.sd q)).1 ?_
  calc _ = _ := by rw [add_left_comm]
    _ ≤ _ := h1
    _ ≤ _ := add_le_add h2 le_rfl
    _ = _ := by rw [add_comm (unionPot _ _ _ _), add_assoc]

/-- Posterior run bound for `guessChecks` alone, without `repPot` or `repCost`. -/
theorem guess_run_le (pm : MsgTab) (raw : CtrTab) {α : Type}
    (p : OracleComp (World + SigningSpec Sizes69) α) :
    ∀ (n s : ℕ) (st : DetSt) (c : QueryCache HashSpec) (w0 : Plant),
      Inv (wordsOf w0.sr raw) st c → Paid raw st c w0 fun w => detRun w pm raw p n s st := by
  induction p using OracleComp.inductionOn with
  | pure a => intro n s st c w0 _; exact paid_stop w0 _
  | query_bind q k ih =>
    intro n s st c w0 hi
    have sws : ∀ w, Seen st.sd (swOf raw st.sd w0) w0 w → st.sw (wordsOf w.sr raw) = swOf raw st.sd w0 :=
      fun w hw => signed_seen raw hi.sd hw
    rcases q with (i | q) | m
    · exact paid_coin i fun x => ih x n s st c w0 hi
    · cases n with
      | zero => simp only [PkJ.detRun_hash_zero]; exact paid_stop w0 _
      | succ n =>
        simp only [PkJ.detRun_hash]
        rcases ho : openAns w0 raw st.sd (swOf raw st.sd w0) q with _ | a
        swap
        · refine paid_congr (ih a n s st c w0 hi) fun w hw => ?_
          unfold detCall; rw [sws w hw, openAns_seen hi.consistent hw, ho]; rfl
        refine paid_congr (D := fun w => (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y =>
          detRun w pm raw (k y) n s (st.record (wordsOf w0.sr raw) q y)) ?_ fun w hw => by
            have er : ∀ y, st.record (wordsOf w.sr raw) q y = st.record (wordsOf w0.sr raw) q y := fun y => by
              unfold DetSt.record; rw [sws w hw]
            unfold detCall; rw [sws w hw, openAns_seen hi.consistent hw, ho]; simp only [bind_assoc, pure_bind, er]
        by_cases hq : (hMsgFrameM q).isSome ∨ ∃ ch ∈ st.checks, ch.2.2.1 = q
        · have hs : ∀ y, (st.record (wordsOf w0.sr raw) q y).sigs = st.sigs ∧ (st.record (wordsOf w0.sr raw) q y).checks = st.checks := fun y => by
            unfold DetSt.record
            rcases hm : hMsgFrameM q with _ | ⟨r, m⟩
            · dsimp only; rw [if_pos (hq.resolve_left (by rw [hm]; simp))]; exact ⟨rfl, rfl⟩
            · exact ⟨rfl, rfl⟩
          unfold Paid
          simp only [sh_bind, sh_hash]
          rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (hid raw st w0)]
          refine (ev_avg (p := fun _ => potS raw st w0) _ fun y hy => ?_).trans (add_le_add (ev_fix _ _).le le_rfl)
          have hi' := hi.ro hq hy
          obtain ⟨e1, e2⟩ := hs y.1
          have := ih y.1 n s (st.record (wordsOf w0.sr raw) q y.1) y.2 w0
            ⟨by rw [e1]; exact hi'.alive, by rw [e2]; exact hi'.seen, by rw [e2]; exact hi'.nodup⟩
          unfold Paid hid potS DetSt.sd at this
          rw [e1, e2] at this; exact this
        · push Not at hq
          obtain ⟨hm, hn⟩ := hq
          have hm : hMsgFrameM q = none := by simpa using hm
          refine paid_fresh hi ?_ fun y => ?_
          · by_contra hc
            rcases hi.seen q (Option.isSome_iff_ne_none.2 hc) with h | ⟨ch, h, e⟩
            · rw [hm] at h; cases h
            · exact hn ch h e
          · have e : st.record (wordsOf w0.sr raw) q y = { st with checks := (st.sd, swOf raw st.sd w0, q, y) :: st.checks } := by
              unfold DetSt.record; rw [hm]; dsimp only; rw [if_neg]; rintro ⟨ch, h, e⟩; exact hn ch h e
            rw [e]
            refine ih y n s _ _ w0 ⟨hi.alive, fun q' hq' => ?_, ?_⟩
            swap
            · refine List.nodup_cons.2 ⟨fun hm => ?_, hi.nodup⟩
              obtain ⟨ch, h, e⟩ := List.mem_map.1 hm
              exact hn ch h e
            by_cases hqq : q' = q
            · exact .inr ⟨_, List.mem_cons_self, hqq.symm⟩
            · rw [QueryCache.cacheQuery_of_ne _ _ hqq] at hq'
              exact (hi.seen q' hq').imp_right fun ⟨ch, h, e⟩ => ⟨ch, List.mem_cons_of_mem _ h, e⟩
    · by_cases h0 : n = 0 ∨ s = 0
      · simp only [PkJ.detRun_sign_stop _ _ _ _ _ _ _ _ h0]; exact paid_stop w0 _
      push Not at h0
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.1
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.2
      refine paid_congr (D := fun w => findM (l3CarryOf w0.sr) (wordsOf w0.sr raw) (rOfAnsM (pm m)) m M_FTS 0 >>= fun o =>
          detRun w pm raw (k (signDone w raw st m o).1) n s (signDone w raw st m o).2) ?_ fun w hw => by
            rw [PkJ.detRun_sign]; unfold detSign
            rw [l3CarryOf_seen hw, find_congr _ (alive_seen raw hw)]; simp only [bind_assoc, pure_bind]
      unfold Paid
      simp only [sh_bind]
      unfold sh
      rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (hid raw st w0)]
      refine (ev_avg (p := fun _ => potS raw st w0) _ fun x hx => ?_).trans (add_le_add (ev_fix _ _).le le_rfl)
      obtain ⟨hi', ha⟩ := find_inv (l3CarryOf w0.sr) (rOfAnsM (pm m)) m M_FTS 0 c hi x hx
      obtain ⟨o, c'⟩ := x
      rcases o with _ | ⟨r, g⟩
      · exact ih none n s st c' w0 hi'
      have ha : AliveAt (wordsOf w0.sr raw) g.pos := ha (r, g) rfl
      dsimp only [signDone]
      have hmem := fun y => addSig_mem st (m, r, g) y
      have hck : (st.addSig (m, r, g)).checks = st.checks := addSig_checks st _
      generalize st.addSig (m, r, g) = st' at hmem hck ⊢
      have hsd : ∀ y ∈ st.sd, y ∈ st'.sd := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact List.mem_map.2 ⟨x, (hmem x).2 (.inr hx), rfl⟩
      have hg : g ∈ st'.sd := List.mem_map.2 ⟨_, (hmem _).2 (.inl rfl), rfl⟩
      have hi2 : Inv (wordsOf w0.sr raw) st' c' := ⟨fun x hx => by
        rcases (hmem x).1 hx with rfl | hx
        exacts [ha, hi'.alive x hx], by rw [hck]; exact hi'.seen, by rw [hck]; exact hi'.nodup⟩
      have key : ∀ F : Plant → DetSt → ℝ≥0∞, expectedValue (hid raw st w0) (fun w =>
          expectedValue ((simulateQ S2795.Transfer.shared (detRun w pm raw (k (some (sigOf w (wordsOf w.sr raw) r g))) n s st')).run c') fun x => F w x.1.2) =
          expectedValue (hid raw st w0) fun w => expectedValue (hid raw st' w) fun w2 =>
            sh (detRun w2 pm raw (k (some (sigOf w (wordsOf w.sr raw) r g))) n s st') c' fun x => F w2 x.1.2 := fun F =>
        (reveal raw hsd hi2.sd (fun w w2 => sh (detRun w2 pm raw (k (some (sigOf w (wordsOf w.sr raw) r g))) n s st') c' fun x => F w2 x.1.2)
          fun a b hA hab => by rw [sigOf_seen raw hab hg (hA g hg)]).symm
      have k1 := key fun w st => gOnlyHit w st
      have k2 := key fun w st => bill w st.checks
      have hBill_eq : expectedValue (hid raw st w0) (fun w => bill w st'.checks) =
          bill w0 st.checks := by
        rw [hck, ev_same _ fun w hw => bill_seen (seen_of_hid hw) st.checks, ev_fix]
      have hstep : expectedValue (hid raw st w0) (fun w =>
            expectedValue (hid raw st' w) (fun w2 => sh (detRun w2 pm raw (k (some (sigOf w (wordsOf w.sr raw) r g))) n s st') c' fun x => gOnlyHit w2 x.1.2) +
            bill w st'.checks) ≤
          expectedValue (hid raw st w0) (fun w => potS raw st' w +
            expectedValue (hid raw st' w) (fun w2 => sh (detRun w2 pm raw (k (some (sigOf w (wordsOf w.sr raw) r g))) n s st') c' fun x => bill w2 x.1.2.checks)) :=
        expectedValue_mono_of_support fun w hw => ih (some (sigOf w (wordsOf w.sr raw) r g)) n s st' c' w
          ⟨fun x hx => (alive_seen raw (seen_of_hid hw) _).2 (hi2.alive x hx), hi2.seen, hi2.nodup⟩
      rw [expectedValue_add, expectedValue_add, hBill_eq, ← k1, ← k2] at hstep
      refine hstep.trans (add_le_add (le_of_eq ?_) le_rfl)
      unfold potS; rw [hck]
      exact reveal_pot raw hsd hi2.sd _

/-- Averaged over `detExp Q adv`, `Pr[guessChecks]` is at most the expected R1 bill. -/
theorem guessChecks_le_bill (adv : Adversary Sizes69) (Q : ℕ) :
    Pr[fun x => guessChecks x.1 x.2.2.checks | detExp Q adv] ≤
      expectedValue (detExp Q adv) (fun x => bill x.1 x.2.2.checks) := by
  classical
  rw [← expectedValue_ite_one]
  unfold detExp
  simp only [expectedValue_bind, expectedValue_pure]
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap ($ᵗ Plant)]
  refine expectedValue_mono _ fun pm => ?_
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap ($ᵗ Plant)]
  refine expectedValue_mono _ fun raw => ?_
  have e : ∀ (w : Plant) (F : DetSt → ℝ≥0∞),
      expectedValue ((simulateQ S2795.Transfer.shared (detGame w pm raw Q adv)).run' ∅) F =
        sh (detRun w pm raw (withVerify adv w.pk) Q S2795.LIFETIME ⟨[], [], []⟩) ∅ fun x => F x.1.2 := fun w F => by
    unfold detGame sh
    rw [simulateQ_map, StateT.run'_eq, StateT.run_map, expectedValue_map, expectedValue_map]
  simp only [e]
  let st0 : DetSt := ⟨[], [], []⟩
  have e0 : ∀ w0, hid raw st0 w0 = rem [] (fun _ => none) w0 := fun w0 => by
    unfold hid swOf; rw [show st0.sd = [] from rfl, signedWords_nil]
  have key : ∀ F : Plant → DetSt → ℝ≥0∞, expectedValue ($ᵗ Plant) (fun w =>
      sh (detRun w pm raw (withVerify adv w.pk) Q S2795.LIFETIME st0) ∅ fun x => F w x.1.2) =
      expectedValue ($ᵗ Plant) fun w0 => expectedValue (hid raw st0 w0) fun w =>
        sh (detRun w pm raw (withVerify adv w0.pk) Q S2795.LIFETIME st0) ∅ fun x => F w x.1.2 := fun F => by
    simp only [e0]
    exact (PkE.plant_rem (sd := []) (sw := fun _ => none)
      (fun w0 w => sh (detRun w pm raw (withVerify adv w0.pk) Q S2795.LIFETIME st0) ∅ fun x => F w x.1.2)
      fun a b hab => by rw [hab.pk_eq]).symm
  have k1 := key fun w st => gOnlyHit w st
  have k2 := key fun w st => bill w st.checks
  refine (k1.le.trans (expectedValue_mono _ fun w0 => ?_)).trans k2.ge
  have h := guess_run_le pm raw (withVerify adv w0.pk) Q S2795.LIFETIME st0 ∅ w0
    ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => by simp at h, List.nodup_nil⟩
  unfold Paid potS at h
  rw [show unionPot st0.sd (swOf raw st0.sd w0) w0 st0.checks = 0 from pot_nil _ _ _, zero_add] at h
  exact le_self_add.trans h

end R1

/-- R1 replacement for `J8.guessChecks_le_split`, for the same experiment and event. -/
theorem guessChecks_le_split_R1 (adv : Adversary Sizes69) (Q : ℕ) :
    Pr[fun x => guessChecks x.1 x.2.2.checks | detExp Q adv] ≤
      expectedValue (detExp Q adv) (fun x => guessSumR1 x.1 x.2.2.checks) +
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => halfBadCharge ch.1).sum) := by
  rw [← expectedValue_add]
  exact R1.guessChecks_le_bill adv Q

/-! ## Passing the same accumulated price through the fixed-plant game -/

open Bgs4.Ext2899.R97 S2795.Eager S2795.Cost
open PkJ (FibTab DigTab PEnv FSpec runV dK decPrm callT lock record_hMsg prog det_law
  penv ST mergeH mergeH_hMsg mergeH_other dec_fib r0Of)
open S2795.Security.Proj (Tape TS coinOf)
open S2795.Budgets (extend tableDraw)
open S2769.Security (covL)
open SpikeJ.Real (memo memo_none memo_some)
open J3 (playerY hashY Agrees agrees_record player_eq_empty checkFlag Player CCore CheckEvent tapes mean)
open J4 (erunY erunY_zero erunY_fst detGameY game_law_Y runY detGameY_eq_blind)

noncomputable def priceR1 (w : Plant) (st : DetSt) (q : Query) : ℝ≥0∞ :=
  baseGuessR1 w st.checks st.sd q

/-- State-dependent version of J4.checks_priced. Recording a fresh answer
extends the old list by one cell priced at precisely the pre-call state. -/
theorem checks_priced_R1 (w : Plant) (pm : MsgTab) (raw : CtrTab) (fib : FibTab) (tp : Tape)
    {H g : Hash} {V : DigTab}
    (digest : ∀ r m, dK w raw (H (S2795.Wire.wireHMsg (widen r) m)) = V (ofR r, m))
    (fiber : ∀ r m, H (S2795.Wire.wireHMsg (widen r) m) = fib ((r, m), V (ofR r, m)))
    (other : ∀ q, hMsgFrameM q = none → H q = g q)
    (B : List Check → Prop) {α : Type} (p : OracleComp FSpec α) :
    ∀ i n l st c, Agrees g st → PkJ.J w pm raw V st c →
      (B (runV w pm raw H tp p i n l st).checks → B st.checks ∨
        (erunY (decPrm (dK w raw)) (r0Of pm) V g
          (playerY w raw fib tp (checkFlag w raw B) (priceR1 w) p i st) n l c).2.1 = true) ∧
      guessSumR1 w (runV w pm raw H tp p i n l st).checks =
        guessSumR1 w st.checks +
          (erunY (decPrm (dK w raw)) (r0Of pm) V g
            (playerY w raw fib tp (checkFlag w raw B) (priceR1 w) p i st) n l c).2.2 := by
  classical
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro i n l st c _ _
    cases n <;> exact ⟨Or.inl, (add_zero _).symm⟩
  | query_bind q k ih =>
    intro i n l st c agree j
    rcases q with (a | q) | m
    · exact ih (coinOf tp i a) (i + 1) n l st c agree j
    · cases n with
      | zero =>
        rw [erunY_zero]
        exact ⟨Or.inl, (add_zero _).symm⟩
      | succ n =>
        let tail := fun y => playerY w raw fib tp (checkFlag w raw B) (priceR1 w) (k y) i
        change (B (runV _ _ _ _ _ (k (callT w raw H st q).1) i n l (callT w raw H st q).2).checks →
            B st.checks ∨ (erunY _ _ _ g (hashY w raw fib (checkFlag w raw B) (priceR1 w) st q tail) (n + 1) l c).2.1 = true) ∧
          guessSumR1 w (runV _ _ _ _ _ (k (callT w raw H st q).1) i n l (callT w raw H st q).2).checks =
            guessSumR1 w st.checks +
              (erunY _ _ _ g (hashY w raw fib (checkFlag w raw B) (priceR1 w) st q tail) (n + 1) l c).2.2
        unfold hashY
        cases hd : hMsgFrameM q with
        | some a =>
          obtain ⟨r, m⟩ := a
          have yEq : H q = fib ((r, m), V (ofR r, m)) := by rw [wireHMsg_of_hMsgFrameM hd]; exact fiber r m
          have hcall : callT w raw H st q = (H q, { st with msgs := (r, m, H q) :: st.msgs }) := by
            unfold callT; rw [PkJ.openAns_hMsg hd, record_hMsg _ st hd]
          obtain ⟨ha, hj⟩ := j.hash r m (H q) (by rw [wireHMsg_of_hMsgFrameM hd]; exact digest r m)
          rw [hcall]
          simp only [erunY, ha, tail, ← yEq, record_hMsg _ st hd]
          exact ih _ i n l { st with msgs := (r, m, H q) :: st.msgs } _ agree hj
        | none =>
          have eq := other q hd
          unfold callT
          cases ho : openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with
          | some a =>
            simp only [erunY, tail]
            exact ih a i n l st c agree j
          | none =>
            rw [eq]
            cases hm : memo st q with
            | some y =>
              obtain ⟨ch, hc, hq, hy⟩ := memo_some hm
              have gy : g q = y := hq ▸ hy ▸ agree ch hc
              have old : st.record (wordsOf w.sr raw) q (g q) = st := by
                unfold DetSt.record; rw [hd]; exact if_pos ⟨ch, hc, hq⟩
              dsimp only
              rw [old, gy]
              simp only [erunY, tail]
              exact ih y i n l st c agree j
            | none =>
              have newList : st.record (wordsOf w.sr raw) q (g q) =
                  { st with checks := (st.sd, st.sw (wordsOf w.sr raw), q, g q) :: st.checks } := by
                unfold DetSt.record; rw [hd]; exact if_neg (memo_none hm)
              let st' := st.record (wordsOf w.sr raw) q (g q)
              have hj : PkJ.J w pm raw V st' c := by
                rw [show st' = _ from newList]; exact ⟨j.tinv, j.msgs, j.signed, j.sigs⟩
              obtain ⟨ih1, ih2⟩ := ih (g q) i n l st' c (agrees_record g st agree _ q) hj
              simp only [erunY, tail]
              constructor
              · intro bad
                cases hf : checkFlag w raw B st q (g q) with
                | true => exact .inr (by simp)
                | false =>
                  by_cases prev : B st.checks
                  · exact .inl prev
                  · have nb : ¬ B st'.checks := by simpa [st', newList, checkFlag, prev] using hf
                    exact .inr (by simpa using (ih1 bad).resolve_left nb)
              · rw [ih2, show st'.checks = (st.sd, st.sw (wordsOf w.sr raw), q, g q) :: st.checks by rw [show st' = _ from newList],
                  guessSumR1]
                dsimp only [priceR1]
                ring
    · cases n with
      | zero =>
        rw [erunY_zero]
        exact ⟨Or.inl, (add_zero _).symm⟩
      | succ n => cases l with
        | zero => exact ⟨Or.inl, (add_zero _).symm⟩
        | succ l =>
          obtain ⟨he, hj⟩ := j.sign digest m
          let o := esignLookup V m (etouch (decPrm (dK w raw)) m (r0Of pm) V c)
          let a := signDone w raw st m (o.1.map fun y => (toR y.1, y.2))
          have he' : a = PkJ.signV w pm raw H st m := he
          have eq := PkJ.signV_checks w pm raw H st m
          obtain ⟨ih1, ih2⟩ := ih (PkJ.signV w pm raw H st m).1 i n l _ o.2
            (show Agrees g (PkJ.signV w pm raw H st m).2 by intro ch hc; exact agree _ (eq ▸ hc)) hj
          rw [eq] at ih1 ih2
          change (B (runV _ _ _ _ _ (k (PkJ.signV w pm raw H st m).1) i n l (PkJ.signV w pm raw H st m).2).checks →
              B st.checks ∨ (erunY _ _ _ g (playerY _ _ _ _ _ _ (k a.1) i a.2) n l o.2).2.1 = true) ∧
            guessSumR1 w (runV _ _ _ _ _ (k (PkJ.signV w pm raw H st m).1) i n l (PkJ.signV w pm raw H st m).2).checks =
              guessSumR1 w st.checks +
                (erunY _ _ _ g (playerY _ _ _ _ _ _ (k a.1) i a.2) n l o.2).2.2
          rw [he']
          exact ⟨ih1, ih2⟩

/-- Priced player for `detExp` → `detGameY`. -/
noncomputable abbrev pricedPlayerR1 (B : Plant → CtrTab → List Check → Prop)
    (adv : Adversary Sizes69) (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape) : Player :=
  playerY w raw fib tp (checkFlag w raw (B w raw)) (priceR1 w) (prog adv w) 0 ⟨[], [], []⟩

/-- Joint projection of `ind (B ∨ HWin) + guessSumR1` from `detExp` into `detGameY`. -/
theorem projection_Y_R1 (B : Plant → CtrTab → List Check → Prop) (empty : ∀ w raw, ¬ B w raw [])
    (adv : Adversary Sizes69) (Q : ℕ) (D : Finset Query)
    (domain : ∀ w pm raw, S2795.Transfer.footprint (detGame w pm raw Q adv) ⊆ D) :
    expectedValue (detExp Q adv) (fun x =>
        ind (B x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2) + guessSumR1 x.1 x.2.2.checks) ≤
      expectedValue (penv D adv) fun e =>
        expectedValue (detGameY e.P e.g (pricedPlayerR1 B adv e.w e.raw e.fib e.tp) Q ShrincsGolf.LIFETIME)
          (fun z => ind (z.2.1 = true ∨ detBadH covL z.1) + z.2.2) := by
  classical
  unfold detExp penv
  simp only [expectedValue_bind, expectedValue_pure]
  apply expectedValue_mono; intro w
  rw [ev_swap]
  apply expectedValue_mono; intro raw
  simp only [fun pm => det_law w pm raw Q adv D (domain w pm raw)]
  rw [ev_swap]
  apply expectedValue_mono; intro g
  rw [ev_swap]
  apply expectedValue_mono_of_support; intro fib hf
  let A (tp) := pricedPlayerR1 B adv w raw fib tp
  let F : CCore × Bool × ℝ≥0∞ → ℝ≥0∞ := fun z => ind (z.2.1 = true ∨ detBadH covL z.1) + z.2.2
  have invariant : ∀ c b z, F ({ c with otherBad := b }, z) = F (c, z) := fun _ _ _ => rfl
  have gl : ∀ tp, expectedValue (detGameY (decPrm (dK w raw)) (extend D ∅ g) (A tp) Q ShrincsGolf.LIFETIME) F =
      expectedValue ($ᵗ MsgTab) fun pm => expectedValue (ST (dK w raw)) fun T =>
        F (erunY (decPrm (dK w raw)) (r0Of pm) T (extend D ∅ g) (A tp) Q ShrincsGolf.LIFETIME emptyCore) :=
    fun tp => game_law_Y (dK w raw) (extend D ∅ g) (A tp) Q ShrincsGolf.LIFETIME F invariant
  simp only [PEnv.P]
  simp_rw [show ∀ tp, expectedValue (detGameY (decPrm (dK w raw)) (extend D ∅ g) (pricedPlayerR1 B adv w raw fib tp) Q ShrincsGolf.LIFETIME)
      (fun z => ind (z.2.1 = true ∨ detBadH covL z.1) + z.2.2) =
      expectedValue ($ᵗ MsgTab) (fun pm => expectedValue (ST (dK w raw)) fun T =>
        F (erunY (decPrm (dK w raw)) (r0Of pm) T (extend D ∅ g) (A tp) Q ShrincsGolf.LIFETIME emptyCore)) from gl]
  simp only [ev_swap (ST (dK w raw)) (TS _)]
  rw [ev_swap]
  apply expectedValue_mono; intro tp
  apply expectedValue_mono; intro pm
  apply expectedValue_mono_of_support; intro T ht
  let g' := extend D ∅ g
  let H := mergeH g' fib T
  have fiber := mergeH_hMsg g' fib T
  have digest : ∀ r m, dK w raw (H (S2795.Wire.wireHMsg (widen r) m)) = T (ofR r, m) := by
    intro r m; rw [show H _ = _ from fiber r m]; exact dec_fib _ hf ht r m
  have other : ∀ q, hMsgFrameM q = none → H q = g' q := fun _ h => mergeH_other _ _ _ h
  have j := (lock (pm := pm) tp digest fiber other (prog adv w) 0 Q ShrincsGolf.LIFETIME ⟨[], [], []⟩ emptyCore PkJ.J.empty).1
  obtain ⟨hflag, hsum⟩ := checks_priced_R1 w pm raw fib tp digest fiber other (B w raw)
    (prog adv w) 0 Q ShrincsGolf.LIFETIME ⟨[], [], []⟩ emptyCore (fun _ hc => nomatch hc) PkJ.J.empty
  dsimp only at hsum
  rw [guessSumR1, zero_add] at hsum
  refine add_le_add (S2795.Security.Proj.ind_mono ?_) hsum.le
  rintro (hb | hw)
  · exact .inl ((hflag hb).resolve_left (empty w raw))
  · right
    change detBadH covL (erunY _ _ T g' (A tp) Q ShrincsGolf.LIFETIME emptyCore).1
    rw [erunY_fst]
    have eq := player_eq_empty w raw fib tp (checkFlag w raw (B w raw)) (priceR1 w) g' (prog adv w)
    exact (show PkJ.J w pm raw T _ _ from j).win hw |> (fun h => eq ▸ h)


/-- Priced `blind_average` for `detGameY`, swapping `tableDraw D` and `tapes`. -/
theorem blind_average_Y_R1 (B : CheckEvent) (adv : Adversary Sizes69)
    (Q N : ℕ) (D : Finset Query) (F : CCore × Bool × ℝ≥0∞ → ℝ≥0∞) :
    (expectedValue (penv D adv) fun e =>
        expectedValue (detGameY e.P e.g (pricedPlayerR1 B adv e.w e.raw e.fib e.tp) Q ShrincsGolf.LIFETIME) F) =
      mean adv N fun w raw z => expectedValue (tableDraw D) fun t =>
        expectedValue (runY (decPrm (dK w raw)) (extend D ∅ t) (pricedPlayerR1 B adv w raw z.fib z.tp) Q ShrincsGolf.LIFETIME (initSt z.base z.early))
          (fun p => F (p.1.core, p.2)) := by
  unfold penv mean
  simp only [expectedValue_bind, expectedValue_pure, PEnv.P]
  congr 1; funext w; congr 1; funext raw
  have law (g : Hash) (A : Player) := ev_congr_S (detGameY_eq_blind (decPrm (dK w raw)) g A Q ShrincsGolf.LIFETIME N) F
  rw [ev_swap (tapes adv w raw N) (tableDraw D)]
  congr 1; funext t
  unfold tapes
  simp only [expectedValue_bind, expectedValue_pure, law]


/-- The old fixed-plant weighted step remains valid at the smaller price. -/
theorem repWeight_step_R1 (w : Plant) (raw : CtrTab) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h) (st : DetSt) (q : Query)
    (hmsg : hMsgFrameM q = none) (hmemo : memo st q = none)
    (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    priceR1 w st q + sv * (repWeight w raw st.checks * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if checkFlag w raw (outOrRepChecks w raw) st q y then 0
        else repWeight w raw (st.record (wordsOf w.sr raw) q y).checks) :=
  (add_le_add (baseGuessR1_le_baseGuess w st.checks st.sd q) le_rfl).trans
    (repOnly_step w raw hh hc st q hmsg hmemo sv hsv)

end ShrincsGolfCandidate.J8
