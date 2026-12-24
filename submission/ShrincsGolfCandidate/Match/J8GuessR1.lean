-- Modified 2026-12-18 by Kasimir. Cover the paired owner caps within the same total replay charge.
-- Modified 2026-12-18 by Kasimir for paired rank labels and clipped word accounting.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S2795.Closing
import ShrincsGolfCandidate.Match.RedPkGSig
import ShrincsGolfCandidate.Match.SmRun
import ShrincsGolfCandidate.Match.RedPkELaw
import ShrincsGolfCandidate.Match.RedPlantOver4
import ShrincsGolfCandidate.Match.Bind
set_option debug.skipKernelTC true

/-! The global exceptions are removed before conditioning on the view.
A repeated guess on the same pair of hidden parents is charged only once. -/
namespace ShrincsGolfCandidate.J8
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open Bgs4.Security.WaveD.Kernel (fr fr_add fr_le_fr)
open S2795.Red (Gen.unif_tower)
open J4 (baseGuess halfBadCharge baseGuess_ne_top halfBadCharge_ne_top)
open scoped ENNReal
open Classical

def bothHidden (w : Plant) (ch : Check) : Prop :=
  ∃ (s : PairSite) (a : Node × Node), s.wire a = ch.2.2.1 ∧ s.twoHidden .adversary ch.1 w a

/-- At the unpublished top, a read must be one of the actual offers.
A layer-zero message read is a read of the same stream. -/
def unpublished (w : Plant) (ch : Check) : Prop :=
  ∃ p : PosN, ¬ Pub ch.1 ch.2.1 (.fts p) ∧
    ch.2.2.1 ∈ callsOf w.vals (w.sr (.fts p)) (.fts p) ∧
    ((∃ c : NodeCall, nodeFrame ch.2.2.1 = some c ∧ c.t = .fts p ∧ 4 ≤ c.k) ∨
      ∃ f n a b, wotsFrame ch.2.2.1 = some (f,n,a,b) ∧ f.sub = .fts p)

def goodHalves (w : Plant) (p : PosN) : List Nat :=
  ((List.ofFn (w.draws p)).flatMap fun a =>
    [(a.extractLsb' 0 128).toNat,(a.extractLsb' 128 128).toNat]).filter (· < P_D)

def seedTail (w : Plant) (ch : Check) : Prop :=
  ∃ p o l st xs, frame ch.2.2.1 = some (.bgsGuard p o l st,xs) ∧ st.val = 0 ∧
    ((goodHalves w p).length < 125 ∨ 125 ≤ (PkE.guardPoints ch.1 p).card)

/-- All live histories are covered by one event on the planted table.
The detached counter tape does not enter the unsent word search. -/
def overflow (w : Plant) : Prop :=
  let W := wordsOf w.vals w.sr (fun _ _ => 0)
  ∃ sd : List PairedVerify.Item, (∀ g ∈ sd, AliveAt W g.pos) ∧ ¬ SkipOk (signedWords W.words sd)

def exceptional (w : Plant) (ch : Check) :=
  bothHidden w ch ∨ unpublished w ch ∨ seedTail w ch ∨ overflow w

/-- Only non-merge calls can require the additional estimates. -/
def regular (w : Plant) (ch : Check) :=
  J3.Guess w ch ∧ (mergeFrameR1 ch.2.2.1 = none → ¬ exceptional w ch)

def regularChecks (w : Plant) (xs : List Check) := ∃ ch ∈ xs, regular w ch

theorem split_regular {w : Plant} {xs : List Check} (h : guessChecks w xs) :
    regularChecks w xs ∨ ∃ ch ∈ xs, J3.Guess w ch ∧ exceptional w ch := by
  obtain ⟨ch,hc,hg⟩ := h
  by_cases e : exceptional w ch
  · exact .inr ⟨ch,hc,hg,e⟩
  · exact .inl ⟨ch,hc,hg,fun _ => e⟩

noncomputable def seedExtra := fr 1 P_D - PkE.nS

theorem seedExtra_add : PkE.nS + seedExtra = fr 1 P_D :=
  add_tsub_cancel_of_le (fr_le_fr (by decide) (by decide) (by decide))

theorem seedExtra_le : seedExtra ≤ fr 1 (2^248) := by
  apply tsub_le_iff_right.mpr
  rw [PkE.nS,fr_add (by decide) (by decide)]
  exact fr_le_fr (by decide) (by decide) (by decide +kernel)

theorem seedExtra_ne_top : seedExtra ≠ ⊤ :=
  ne_top_of_le_ne_top J4.nS_ne_top
    (seedExtra_le.trans (fr_le_fr (by decide) (by decide) (by decide +kernel)))

/-- The marginal and joint laws needed only at the two ordinary top edges. -/
structure GuessLaws : Prop where
  one : ∀ (k : MergeKeyR1) (sd : List PairedVerify.Item) (sw : Words) (w0 : Plant) (i : Fin 2),
    i ∈ hiddenParents (k.disc sd) →
    Pr[fun w => k.truth w i = k.input i | rem sd sw w0] ≤ PkE.nC
  two : ∀ (k : MergeKeyR1) (sd : List PairedVerify.Item) (sw : Words) (w0 : Plant),
    (∀ i, i ∈ hiddenParents (k.disc sd)) →
    Pr[fun w => k.truth w 0 = k.input 0 ∧ k.truth w 1 = k.input 1 | rem sd sw w0] ≤
      PkE.nC * PkE.nC
  other : ∀ (sd : List PairedVerify.Item) (sw : Words) (w0 : Plant) (q : Query) (y : BitVec 256),
    SkipOk sw → SignedConsistent sd sw → mergeFrameR1 q = none →
    Pr[fun w => regular w (sd,sw,q,y) | rem sd sw w0] ≤ baseGuess w0 q + halfBadCharge sd + seedExtra


/-- Rechecking an old class cannot enlarge the union, even with arbitrary
intervening checks and disclosures. -/
theorem guessChecks_repeat {q : Query} {k : MergeKeyR1} {earlier : List Check}
    {sd : List PairedVerify.Item} (hf : mergeFrameR1 q = some k)
    (hr : hiddenParents (k.disc sd) ∈ k.seenH earlier) (w : Plant) (sw : Words)
    (y : BitVec 256) (hg : J3.Guess w (sd, sw, q, y)) : regularChecks w earlier := by
  obtain ⟨⟨d, t, p, z⟩, hc, hp, he⟩ := (k.mem_seenH _ _).mp hr
  refine ⟨(d, t, p, z), hc, (mergeFrameR1_spec hp w d t z).2.mpr ?_, by simp [hp]⟩
  exact mergeGuess_dup _ _ he ((mergeFrameR1_spec hf w sd sw y).2.mp hg)

/-- The two top edges are distinct hidden sites when both coordinates are hidden.
For a singleton we only use the marginal of that hidden site. -/
theorem MergeKeyR1.fresh_le (guesses : GuessLaws) (k : MergeKeyR1) (earlier : List Check) (sd : List PairedVerify.Item)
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
        (guesses.one k sd sw w0 i hm)
    | succ m =>
      have hle := hiddenParents_card_le_two (k.disc sd)
      have hu : hiddenParents (k.disc sd) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simp only [Fintype.card_fin]; omega)
      have hm (i : Fin 2) : i ∈ hiddenParents (k.disc sd) := by rw [hu]; simp
      refine (probEvent_mono fun w _ h => ?_).trans
        (guesses.two k sd sw w0 hm)
      exact ⟨(h.2 0 (hm 0)).symm, (h.2 1 (hm 1)).symm⟩

namespace R1

noncomputable def cost (w : Plant) (earlier : List Check) (sd : List PairedVerify.Item)
    (q : Query) : ℝ≥0∞ :=
  baseGuessR1 w earlier sd q + halfBadCharge sd + seedExtra

theorem cost_seen (earlier : List Check) (sd : List PairedVerify.Item) (sw : Words)
    (w0 w : Plant) (sd' : List PairedVerify.Item) (q : Query) (h : Seen sd sw w0 w) :
    cost w earlier sd' q = cost w0 earlier sd' q := by
  unfold cost
  rw [baseGuessR1_seen h]

theorem cost_ne_top (w : Plant) (earlier : List Check) (sd : List PairedVerify.Item) (q : Query) :
    cost w earlier sd q ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top (baseGuess_ne_top w q)
    (baseGuessR1_le_baseGuess w earlier sd q), halfBadCharge_ne_top sd⟩,seedExtra_ne_top⟩

noncomputable def bill (w : Plant) (checks : List Check) : ℝ≥0∞ :=
  guessSumR1 w checks + (checks.map fun ch => halfBadCharge ch.1).sum + (checks.length : ℝ≥0∞) * seedExtra

theorem bill_cons (w : Plant) (earlier : List Check) (sd : List PairedVerify.Item)
    (sw : Words) (q : Query) (y : BitVec 256) :
    bill w ((sd, sw, q, y) :: earlier) = cost w earlier sd q + bill w earlier := by
  simp only [bill, cost, guessSumR1, List.map_cons, List.sum_cons]
  rw [List.length_cons,Nat.cast_succ,add_mul,one_mul]
  have reorder (a b c d e f : ℝ≥0∞) : a+b+(c+d)+(e+f) = a+c+f+(b+d+e) := by ac_rfl
  exact reorder _ _ _ _ _ _

theorem bill_seen {sd : List PairedVerify.Item} {sw : Words} {w0 w : Plant}
    (h : Seen sd sw w0 w) (checks : List Check) : bill w checks = bill w0 checks := by
  unfold bill
  rw [guessSumR1_seen h]

noncomputable def unionPot (sd : List PairedVerify.Item) (sw : Words) (w0 : Plant)
    (checks : List Check) : ℝ≥0∞ :=
  Pr[fun w => regularChecks w checks | rem sd sw w0]

theorem pot_nil (sd : List PairedVerify.Item) (sw : Words) (w0 : Plant) :
    unionPot sd sw w0 [] = 0 :=
  probEvent_eq_zero_iff.mpr fun _ _ h => by obtain ⟨_, h, _⟩ := h; cases h

/-- Only the increment of the union is charged. Its new member may have
positive probability even in the zero-price repeat case. -/
theorem unionPot_query_of_seen (guesses : GuessLaws) {sd : List PairedVerify.Item} {sw : Words} {w0 : Plant}
    (hk : ∀ w, Seen sd sw w0 w → ¬ overflow w → SkipOk sw)
    (hc : SignedConsistent sd sw) (earlier : List Check)
    (q : Query) (y : BitVec 256) :
    unionPot sd sw w0 ((sd, sw, q, y) :: earlier) ≤ unionPot sd sw w0 earlier + cost w0 earlier sd q := by
  have step (h : Pr[fun w => regular w (sd, sw, q, y) | rem sd sw w0] ≤ cost w0 earlier sd q) :
      unionPot sd sw w0 ((sd, sw, q, y) :: earlier) ≤ unionPot sd sw w0 earlier + cost w0 earlier sd q := by
    refine le_trans ((probEvent_mono fun w _ hg => ?_).trans
      (probEvent_or_le _ (fun w => regularChecks w earlier) (fun w => regular w (sd, sw, q, y))))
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
    by_cases ok : SkipOk sw
    · exact guesses.other sd sw w0 q y ok hc hf
    rw [probEvent_eq_zero_iff.mpr]
    · exact bot_le
    intro w hw hr
    have hs : Seen sd sw w0 w := by
      by_contra hn
      refine (probOutput_ne_zero_of_mem_support hw) ?_
      unfold Red.rem; rw [S2795.Red.Gen.prob_unif_eq, if_neg hn]
    exact ok (hk w hs fun he => hr.2 hf (.inr (.inr (.inr he))))
  | some k =>
    by_cases hr : hiddenParents (k.disc sd) ∈ k.seenH earlier
    · refine le_trans (b := unionPot sd sw w0 earlier) (probEvent_mono fun w _ hg => ?_) le_self_add
      obtain ⟨ch, hm, hit⟩ := hg
      rcases List.mem_cons.mp hm with rfl | hm
      · exact guessChecks_repeat hf hr w sw y hit.1
      · exact ⟨ch, hm, hit⟩
    · apply step
      unfold cost baseGuessR1
      rw [hf]
      exact (probEvent_mono fun w _ hg => (mergeFrameR1_spec hf w sd sw y).2.mp hg.1).trans
        ((k.fresh_le guesses earlier sd sw w0 hr).trans (le_self_add.trans le_self_add))

theorem unionPot_query (guesses : GuessLaws) {sd : List PairedVerify.Item} {sw : Words} {w0 : Plant}
    (hk : SkipOk sw) (hc : SignedConsistent sd sw) (earlier : List Check)
    (q : Query) (y : BitVec 256) :
    unionPot sd sw w0 ((sd, sw, q, y) :: earlier) ≤ unionPot sd sw w0 earlier + cost w0 earlier sd q :=
  unionPot_query_of_seen guesses (fun _ _ _ => hk) hc earlier q y

open Shared
open S2795.Red (Gen.unif_tower)
open Bgs4.Ext2899.R97 (ind)

open PkG (signedWords_at signedWords_some signedWords_mono alive_seen)

theorem decodeHWotsTarget_ok {l t : Nat} (hl : l < 4) {a : BitVec 256} {ds : List Nat} (h : decodeU l t a = some ds) : PairedVerify.WotsOK l ds := by
  rw [Bind2.decodeU_eq] at h
  split at h
  · rename_i v c e
    split_ifs at h
    exact Option.some.inj h ▸ (PairedVerify.decode_spec hl e).1
  · cases h

theorem wordsOf_ok {v : CircuitVals} {sr : SrchTab} {raw : CtrTab} (w : WotsLeaf) (ds : List Nat)
    (e : (wordsOf v sr raw).words w = some ds) : PairedVerify.WotsOK w.l.val ds := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
  unfold wordsOf at hx
  obtain ⟨ds, hd, rfl⟩ := Option.map_eq_some_iff.1 hx
  unfold wordU at hd
  obtain ⟨p,_,hp⟩ := Option.bind_eq_some_iff.mp hd
  exact decodeHWotsTarget_ok w.l.isLt hp

theorem skipOk_signed (w : Plant) (raw : CtrTab) (sd : List PairedVerify.Item)
    (hs : ∀ g ∈ sd, AliveAt (wordsOf w.vals w.sr raw) g.pos) (h : ¬ overflow w) :
    SkipOk (signedWords (wordsOf w.vals w.sr raw).words sd) :=
  Classical.byContradiction fun hn => h ⟨sd, hs, hn⟩

theorem consistent_signed {v : CircuitVals} {sr : SrchTab} {raw : CtrTab} {sd : List PairedVerify.Item}
    (hs : ∀ g ∈ sd, AliveAt (wordsOf v sr raw) g.pos) :
    SignedConsistent sd (signedWords (wordsOf v sr raw).words sd) := signedWords_consistent hs

theorem signedWords_nil (T : Words) : signedWords T [] = fun _ => none := funext fun _ => if_neg fun ⟨_, h, _⟩ => (List.not_mem_nil h).elim

theorem prob_eq_ev (m : ProbComp Plant) (P : Plant → Prop) [DecidablePred P] : Pr[P | m] = expectedValue m fun w => if P w then 1 else 0 := by
  rw [probEvent_eq_tsum_ite, expectedValue_def]; exact tsum_congr fun w => by split_ifs <;> simp

/-! ### A signature shows words that depend on the secrets -/

/-- The signed words of the secrets `w`. -/
noncomputable abbrev swOf (raw : CtrTab) (sd : List PairedVerify.Item) (w : Plant) : Words := signedWords (wordsOf w.vals w.sr raw).words sd

theorem mem_rem {sd : List PairedVerify.Item} {sw : Words} {w0 w : Plant} (h : w ∈ support (Red.rem sd sw w0)) : Seen sd sw w0 w := by
  classical
  by_contra hn
  refine (probOutput_ne_zero_of_mem_support h) ?_
  unfold Red.rem; rw [S2795.Red.Gen.prob_unif_eq, if_neg hn]

theorem consistent {raw : CtrTab} {w0 : Plant} {st c}
    (hi : Inv (wordsOf w0.vals w0.sr raw) st c) : SignedConsistent st.sd (swOf raw st.sd w0) :=
  consistent_signed hi.sd

noncomputable abbrev hid (raw : CtrTab) (st : DetSt) (w0 : Plant) := rem st.sd (swOf raw st.sd w0) w0

theorem seen_of_hid {raw : CtrTab} {st : DetSt} {w0 w : Plant} (h : w ∈ support (hid raw st w0)) :
    Seen st.sd (swOf raw st.sd w0) w0 w := mem_rem h

noncomputable def gOnlyHit (w : Plant) (st : DetSt) := ind (regularChecks w st.checks)

theorem find_congr (t3 : Nat → Nat) {W W' : CWords} (h : ∀ p, AliveAt W' p ↔ AliveAt W p) (r0 : SaltSeed) (m : Message) : ∀ fuel i, findM t3 W' r0 m fuel i = findM t3 W r0 m fuel i
  | 0, _ => rfl
  | fuel + 1, i => by
    unfold findM
    refine bind_congr fun a => ?_
    rcases PairedVerify.target t3 a with _ | g
    · exact find_congr t3 h r0 m fuel _
    · dsimp only
      rw [find_congr t3 h r0 m fuel]
      by_cases hg : AliveAt W g.pos
      · rw [if_pos hg, if_pos ((h _).2 hg)]
      · rw [if_neg hg, if_neg fun x => hg ((h _).1 x)]

theorem plant_unif (f : Plant → ℝ≥0∞) : expectedValue ($ᵗ Plant) f = expectedValue (S2795.Red.Gen.unif (fun _ : Plant => True) ⟨Classical.arbitrary _, trivial⟩) f := by
  classical
  have := Fintype.ofFinite Plant
  simp only [expectedValue_def, S2795.Red.Gen.prob_unif_eq, probOutput_uniformSample, if_true]
  refine tsum_congr fun w => ?_
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ : Plant => trivial), Nat.card_eq_fintype_card]
theorem plant_rem {sd : List PairedVerify.Item} {sw : Words} (f : Plant → Plant → ℝ≥0∞) (hf : ∀ a b, Seen sd sw a b → f a = f b) :
    expectedValue ($ᵗ Plant) (fun w => expectedValue (rem sd sw w) (f w)) = expectedValue ($ᵗ Plant) fun w => f w w := by
  rw [plant_unif, plant_unif]
  exact Gen.unif_tower _ _ (Seen sd sw) Seen.refl (fun _ _ h => funext fun _ => propext ⟨Seen.trans h, Seen.trans (Seen.symm h)⟩) (fun _ _ _ _ => trivial) f hf

/-- A signer can resample only inside its current observation class. -/
structure ViewLaws (ans : Opening) : Prop where
  signed : ∀ (raw : CtrTab) {sd : List PairedVerify.Item} {a b : Plant},
    (∀ g ∈ sd, AliveAt (wordsOf a.vals a.sr raw) g.pos) →
    Seen sd (swOf raw sd a) a b → swOf raw sd b = swOf raw sd a
  signature : ∀ (raw : CtrTab) {sd : List PairedVerify.Item} {a b : Plant},
    Seen sd (swOf raw sd a) a b → ∀ {g}, g ∈ sd →
    AliveAt (wordsOf a.vals a.sr raw) g.pos → ∀ r,
    sigOf b (wordsOf b.vals b.sr raw) r g = sigOf a (wordsOf a.vals a.sr raw) r g
  carry : ∀ {sd sw a b}, Seen sd sw a b → l3CarryOf b.vals b.sr = l3CarryOf a.vals a.sr
  answer : ∀ {sd sw a b}, SignedConsistent sd sw → Seen sd sw a b → ∀ (raw : CtrTab) (q : Query),
    ans b raw sd sw q = ans a raw sd sw q

theorem openView : ViewLaws openAns where
  signed raw {_ _ _} ha h := PkG.signed_seen raw ha h
  signature raw {_ _ _} h {_} hg ha r := PkG.sigOf_seen raw h hg ha r
  carry h := PkG.l3CarryOf_seen h
  answer hc h := PkG.openAns_seen hc h

variable {ans : Opening}
-- 2026-12-18, Kasimir. Apply the class tower before unfolding the
-- concrete paired-word observation test. This is the restriction
-- argument used in J8GuessR1 for the original signer.
private theorem class_tower (S : Plant → Prop) (hS : ∃ w, S w)
    (Al : Plant → Prop) (R : Plant → Plant → Prop)
    (rr : ∀ a, R a a)
    (rl : ∀ a b, Al a → R a b → Al b ∧ R b = R a)
    (ra : ∀ a b, S a → Al a → R a b → S b)
    (ha : ∀ w ∈ support (S2795.Red.Gen.unif S hS), Al w)
    (f : Plant → Plant → ℝ≥0∞) (hf : ∀ a b, Al a → R a b → f a = f b) :
    expectedValue (S2795.Red.Gen.unif S hS) (fun w => expectedValue
      (S2795.Red.Gen.unif (R w) ⟨w, rr w⟩) (f w)) =
        expectedValue (S2795.Red.Gen.unif S hS) fun w => f w w := by
  classical
  let T : Plant → Plant → Prop := fun a b => if Al a then R a b else a = b
  have ht : ∀ a, T a a := fun a => by unfold T; split_ifs; exacts [rr a,rfl]
  have tower := S2795.Red.Gen.unif_tower S hS T ht (fun a b h => by
      funext x
      unfold T at h ⊢
      by_cases ok : Al a
      · rw [if_pos ok] at h
        obtain ⟨hb,he⟩ := rl a b ok h
        rw [if_pos ok, if_pos hb, he]
      · rw [if_neg ok] at h; rw [h])
    (fun a b h h' => by
      unfold T at h'
      split_ifs at h' with ok
      exacts [ra a b h ok h', h' ▸ h])
    f (fun a b h => by
      unfold T at h
      split_ifs at h with ok
      exacts [hf a b ok h, by rw [h]])
  refine Eq.trans ?_ tower
  have same : ∀ w ∈ support (S2795.Red.Gen.unif S hS),
      expectedValue (S2795.Red.Gen.unif (R w) ⟨w,rr w⟩) (f w) =
        expectedValue (S2795.Red.Gen.unif (T w) ⟨w,ht w⟩) (f w) := fun w hw => by
    have e : T w = R w := funext fun _ => if_pos (ha w hw)
    congr 1
    congr 1
    exact e.symm
  exact le_antisymm (expectedValue_mono_of_support fun w hw => (same w hw).le)
    (expectedValue_mono_of_support fun w hw => (same w hw).ge)

/-- **Signing shows more**, and the new words are part of it. -/
theorem reveal (view : ViewLaws ans) (raw : CtrTab) {sd sd' : List PairedVerify.Item} (hd : ∀ g ∈ sd, g ∈ sd') {w0 : Plant} (h0 : ∀ g ∈ sd', AliveAt (wordsOf w0.vals w0.sr raw) g.pos) (f : Plant → Plant → ℝ≥0∞)
    (hf : ∀ a b, (∀ g ∈ sd', AliveAt (wordsOf a.vals a.sr raw) g.pos) → Seen sd' (swOf raw sd' a) a b → f a = f b) :
    expectedValue (Red.rem sd (swOf raw sd w0) w0) (fun w => expectedValue (Red.rem sd' (swOf raw sd' w) w) (f w)) =
      expectedValue (Red.rem sd (swOf raw sd w0) w0) fun w => f w w := by
  classical
  let Al : Plant → Prop := fun a => ∀ g ∈ sd', AliveAt (wordsOf a.vals a.sr raw) g.pos
  have hal : ∀ {sw a b}, Seen sd' sw a b → (Al a ↔ Al b) :=
    fun h => forall₂_congr fun g _ => (alive_seen raw h g.pos).symm
  refine class_tower (Seen sd (swOf raw sd w0) w0) ⟨w0, Seen.refl w0⟩ Al
    (fun a => Seen sd' (swOf raw sd' a) a) (fun a => Seen.refl a) ?_ ?_ ?_ f hf
  · intro a b ha h
    refine ⟨(hal h).1 ha, ?_⟩
    rw [show swOf raw sd' b = swOf raw sd' a from view.signed raw ha h]
    exact funext fun _ => propext ⟨Seen.trans h, Seen.trans (Seen.symm h)⟩
  · intro a b hS _ h
    refine Seen.trans hS (Seen.restrict h hd ?_)
    have e : swOf raw sd w0 = swOf raw sd a := (view.signed raw (fun g hg => h0 g (hd g hg)) hS).symm
    rw [e]
    exact signedWords_mono hd
  · intro w hw
    have h := mem_rem (sd := sd) (sw := swOf raw sd w0) (w0 := w0) hw
    exact fun g hg => (alive_seen raw h g.pos).2 (h0 g hg)

theorem reveal_pot (view : ViewLaws ans) (raw : CtrTab) {sd sd' : List PairedVerify.Item} (hd : ∀ g ∈ sd, g ∈ sd')
    {w0 : Plant} (h0 : ∀ g ∈ sd', AliveAt (wordsOf w0.vals w0.sr raw) g.pos) (checks : List Check) :
    expectedValue (rem sd (swOf raw sd w0) w0) (fun w => unionPot sd' (swOf raw sd' w) w checks) =
      unionPot sd (swOf raw sd w0) w0 checks := by
  classical
  unfold unionPot
  simp only [prob_eq_ev]
  exact reveal view raw hd h0 (fun _ w => if regularChecks w checks then 1 else 0) fun _ _ _ _ => rfl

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
  rw [prob_eq_ev]
  exact le_rfl

private theorem paid_coin {α : Type} {raw : CtrTab} {st : DetSt} {c : QueryCache HashSpec}
    {w0 : Plant} (i : unifSpec.Domain) {D : unifSpec.Range i → Plant → OracleComp World (DetOut α)}
    (h : ∀ x, Paid raw st c w0 (D x)) :
    Paid raw st c w0 fun w => (liftM (World.query (.inl i)) : OracleComp World (unifSpec.Range i)) >>= fun x => D x w := by
  unfold Paid at h ⊢
  simp only [sh_bind, sh_coin]
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (hid raw st w0)]
  exact (ev_avg _ fun x _ => h x).trans (add_le_add (ev_fix _ _).le le_rfl)

private theorem paid_fresh (guesses : GuessLaws) {α : Type} {raw : CtrTab} {st : DetSt} {c : QueryCache HashSpec}
    {w0 : Plant} (hi : Inv (wordsOf w0.vals w0.sr raw) st c) {q : Query} (hcq : c q = none)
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
      unionPot_query_of_seen guesses (w0 := w0) ?_ (consistent (w0 := w0) (raw := raw) hi)
        st.checks q y) (ev_fix _ _).le
    intro w hw hn
    rw [swOf, ← PkG.signed_seen raw hi.sd hw]
    exact skipOk_signed w raw st.sd (fun g hg => (alive_seen raw hw _).2 (hi.sd g hg)) hn
  have hb := bill_cons w0 st.checks st.sd (swOf raw st.sd w0) q
  dsimp only at h
  simp only [hb] at h
  have h1 := ev_avg ($ᵗ BitVec 256) fun y _ => h y
  refine (ENNReal.add_le_add_iff_left (cost_ne_top w0 st.checks st.sd q)).1 ?_
  calc _ = _ := by rw [add_left_comm]
    _ ≤ _ := h1
    _ ≤ _ := add_le_add h2 le_rfl
    _ = _ := by rw [add_comm (unionPot _ _ _ _), add_assoc]

/-- Posterior bound for ordinary guesses at all recorded queries. -/
theorem guess_run_le (view : ViewLaws ans) (guesses : GuessLaws) (pm : MsgTab) (raw : CtrTab) {α : Type}
    (p : OracleComp (World + SigningSpec Sizes69) α) :
    ∀ (n s : ℕ) (st : DetSt) (c : QueryCache HashSpec) (w0 : Plant),
      Inv (wordsOf w0.vals w0.sr raw) st c → Paid raw st c w0 fun w => runWith ans w pm raw p n s st := by
  induction p using OracleComp.inductionOn with
  | pure a => intro n s st c w0 _; exact paid_stop w0 _
  | query_bind q k ih =>
    intro n s st c w0 hi
    have sws : ∀ w, Seen st.sd (swOf raw st.sd w0) w0 w → st.sw (wordsOf w.vals w.sr raw) = swOf raw st.sd w0 :=
      fun w hw => view.signed raw hi.sd hw
    rcases q with (i | q) | m
    · exact paid_coin i fun x => ih x n s st c w0 hi
    · cases n with
      | zero => simp only [detRun_hash_zero]; exact paid_stop w0 _
      | succ n =>
        simp only [detRun_hash]
        rcases ho : ans w0 raw st.sd (swOf raw st.sd w0) q with _ | a
        swap
        · refine paid_congr (ih a n s st c w0 hi) fun w hw => ?_
          unfold callWith; rw [sws w hw, view.answer (consistent (w0 := w0) (raw := raw) hi) hw, ho]; rfl
        refine paid_congr (D := fun w => (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y =>
          runWith ans w pm raw (k y) n s (st.record (wordsOf w0.vals w0.sr raw) q y)) ?_ fun w hw => by
            have er : ∀ y, st.record (wordsOf w.vals w.sr raw) q y = st.record (wordsOf w0.vals w0.sr raw) q y := fun y => by
              unfold DetSt.record; rw [sws w hw]
            unfold callWith; rw [sws w hw, view.answer (consistent (w0 := w0) (raw := raw) hi) hw, ho]; simp only [bind_assoc, pure_bind, er]
        by_cases hq : (hMsgFrameM q).isSome ∨ ∃ ch ∈ st.checks, ch.2.2.1 = q
        · have hs : ∀ y, (st.record (wordsOf w0.vals w0.sr raw) q y).sigs = st.sigs ∧ (st.record (wordsOf w0.vals w0.sr raw) q y).checks = st.checks := fun y => by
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
          have := ih y.1 n s (st.record (wordsOf w0.vals w0.sr raw) q y.1) y.2 w0
            ⟨by rw [e1]; exact hi'.alive, by rw [e2]; exact hi'.seen, by rw [e2]; exact hi'.nodup⟩
          unfold Paid hid potS DetSt.sd at this
          rw [e1, e2] at this; exact this
        · push Not at hq
          obtain ⟨hm, hn⟩ := hq
          have hm : hMsgFrameM q = none := by simpa using hm
          refine paid_fresh guesses hi ?_ fun y => ?_
          · by_contra hc
            rcases hi.seen q (Option.isSome_iff_ne_none.2 hc) with h | ⟨ch, h, e⟩
            · rw [hm] at h; cases h
            · exact hn ch h e
          · have e : st.record (wordsOf w0.vals w0.sr raw) q y = { st with checks := (st.sd, swOf raw st.sd w0, q, y) :: st.checks } := by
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
      · simp only [detRun_sign_stop ans _ _ _ _ _ _ _ _ h0]; exact paid_stop w0 _
      push Not at h0
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.1
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.2
      refine paid_congr (D := fun w => findM (l3CarryOf w0.vals w0.sr) (wordsOf w0.vals w0.sr raw) (saltSeed (pm m)) m M_FTS 0 >>= fun o =>
          runWith ans w pm raw (k (signDone w raw st m o).1) n s (signDone w raw st m o).2) ?_ fun w hw => by
            rw [detRun_sign]; unfold detSign
            rw [view.carry hw, find_congr _ (alive_seen raw hw)]; simp only [bind_assoc, pure_bind]
      unfold Paid
      simp only [sh_bind]
      unfold sh
      rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (hid raw st w0)]
      refine (ev_avg (p := fun _ => potS raw st w0) _ fun x hx => ?_).trans (add_le_add (ev_fix _ _).le le_rfl)
      obtain ⟨hi', ha⟩ := find_inv (l3CarryOf w0.vals w0.sr) (saltSeed (pm m)) m M_FTS 0 c hi x hx
      obtain ⟨o, c'⟩ := x
      rcases o with _ | ⟨r, g⟩
      · exact ih none n s st c' w0 hi'
      have ha : AliveAt (wordsOf w0.vals w0.sr raw) g.pos := ha (r, g) rfl
      dsimp only [signDone]
      have hmem := fun y => addSig_mem st (m, r, g) y
      have hck : (st.addSig (m, r, g)).checks = st.checks := addSig_checks st _
      generalize st.addSig (m, r, g) = st' at hmem hck ⊢
      have hsd : ∀ y ∈ st.sd, y ∈ st'.sd := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact List.mem_map.2 ⟨x, (hmem x).2 (.inr hx), rfl⟩
      have hg : g ∈ st'.sd := List.mem_map.2 ⟨_, (hmem _).2 (.inl rfl), rfl⟩
      have hi2 : Inv (wordsOf w0.vals w0.sr raw) st' c' := ⟨fun x hx => by
        rcases (hmem x).1 hx with rfl | hx
        exacts [ha, hi'.alive x hx], by rw [hck]; exact hi'.seen, by rw [hck]; exact hi'.nodup⟩
      have key : ∀ F : Plant → DetSt → ℝ≥0∞, expectedValue (hid raw st w0) (fun w =>
          expectedValue ((simulateQ S2795.Transfer.shared (runWith ans w pm raw (k (some (sigOf w (wordsOf w.vals w.sr raw) r g))) n s st')).run c') fun x => F w x.1.2) =
          expectedValue (hid raw st w0) fun w => expectedValue (hid raw st' w) fun w2 =>
            sh (runWith ans w2 pm raw (k (some (sigOf w (wordsOf w.vals w.sr raw) r g))) n s st') c' fun x => F w2 x.1.2 := fun F =>
        (reveal view raw hsd hi2.sd (fun w w2 => sh (runWith ans w2 pm raw (k (some (sigOf w (wordsOf w.vals w.sr raw) r g))) n s st') c' fun x => F w2 x.1.2)
          fun a b hA hab => by rw [view.signature raw hab hg (hA g hg)]).symm
      have k1 := key fun w st => gOnlyHit w st
      have k2 := key fun w st => bill w st.checks
      have hBill_eq : expectedValue (hid raw st w0) (fun w => bill w st'.checks) =
          bill w0 st.checks := by
        rw [hck, ev_same _ fun w hw => bill_seen (seen_of_hid hw) st.checks, ev_fix]
      have hstep : expectedValue (hid raw st w0) (fun w =>
            expectedValue (hid raw st' w) (fun w2 => sh (runWith ans w2 pm raw (k (some (sigOf w (wordsOf w.vals w.sr raw) r g))) n s st') c' fun x => gOnlyHit w2 x.1.2) +
            bill w st'.checks) ≤
          expectedValue (hid raw st w0) (fun w => potS raw st' w +
            expectedValue (hid raw st' w) (fun w2 => sh (runWith ans w2 pm raw (k (some (sigOf w (wordsOf w.vals w.sr raw) r g))) n s st') c' fun x => bill w2 x.1.2.checks)) :=
        expectedValue_mono_of_support fun w hw => ih (some (sigOf w (wordsOf w.vals w.sr raw) r g)) n s st' c' w
          ⟨fun x hx => (alive_seen raw (seen_of_hid hw) _).2 (hi2.alive x hx), hi2.seen, hi2.nodup⟩
      rw [expectedValue_add, expectedValue_add, hBill_eq, ← k1, ← k2] at hstep
      refine hstep.trans (add_le_add (le_of_eq ?_) le_rfl)
      unfold potS; rw [hck]
      exact reveal_pot view raw hsd hi2.sd _

/-- Averaged over `expWith ans Q adv`, `Pr[regularChecks]` is at most the expected R1 bill. -/
theorem regularChecks_le_bill (view : ViewLaws ans) (guesses : GuessLaws) (adv : Adversary Sizes69) (Q : ℕ) :
    Pr[fun x => regularChecks x.1 x.2.2.checks | expWith ans Q adv] ≤
      expectedValue (expWith ans Q adv) (fun x => bill x.1 x.2.2.checks) := by
  classical
  rw [← expectedValue_ite_one]
  unfold expWith
  simp only [expectedValue_bind, expectedValue_pure]
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap ($ᵗ Plant)]
  refine expectedValue_mono _ fun pm => ?_
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap ($ᵗ Plant)]
  refine expectedValue_mono _ fun raw => ?_
  have e : ∀ (w : Plant) (F : DetSt → ℝ≥0∞),
      expectedValue ((simulateQ S2795.Transfer.shared (gameWith ans w pm raw Q adv)).run' ∅) F =
        sh (runWith ans w pm raw (withVerify adv w.pk) Q S2795.LIFETIME ⟨[], [], []⟩) ∅ fun x => F x.1.2 := fun w F => by
    unfold gameWith sh
    rw [simulateQ_map, StateT.run'_eq, StateT.run_map, expectedValue_map, expectedValue_map]
  simp only [e]
  let st0 : DetSt := ⟨[], [], []⟩
  have e0 : ∀ w0, hid raw st0 w0 = rem [] (fun _ => none) w0 := fun w0 => by
    unfold hid swOf; rw [show st0.sd = [] from rfl, signedWords_nil]
  have key : ∀ F : Plant → DetSt → ℝ≥0∞, expectedValue ($ᵗ Plant) (fun w =>
      sh (runWith ans w pm raw (withVerify adv w.pk) Q S2795.LIFETIME st0) ∅ fun x => F w x.1.2) =
      expectedValue ($ᵗ Plant) fun w0 => expectedValue (hid raw st0 w0) fun w =>
        sh (runWith ans w pm raw (withVerify adv w0.pk) Q S2795.LIFETIME st0) ∅ fun x => F w x.1.2 := fun F => by
    simp only [e0]
    exact (plant_rem (sd := []) (sw := fun _ => none)
      (fun w0 w => sh (runWith ans w pm raw (withVerify adv w0.pk) Q S2795.LIFETIME st0) ∅ fun x => F w x.1.2)
      fun a b hab => by rw [hab.pk_eq]).symm
  have k1 := key fun w st => gOnlyHit w st
  have k2 := key fun w st => bill w st.checks
  refine (k1.le.trans (expectedValue_mono _ fun w0 => ?_)).trans k2.ge
  have h := guess_run_le view guesses pm raw (withVerify adv w0.pk) Q S2795.LIFETIME st0 ∅ w0
    ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => by simp at h, List.nodup_nil⟩
  unfold Paid potS at h
  rw [show unionPot st0.sd (swOf raw st0.sd w0) w0 st0.checks = 0 from pot_nil _ _ _, zero_add] at h
  exact le_self_add.trans h


end R1
open Shared
open S2795.Security (ofQ ofQ_add ofQ_mono ofQ_pow_inv)
local notation "cE" => PkE.circuitCharge
namespace Extra

def p : ℚ := 136642548694144827 / 2^185
/-- The private path starts at one eighth. At the three joins the
opposite subtrees supply 1, 3 or 27 columns. The owner union counts
four quarters, two halves with four choices each and sixteen root choices. -/
def pathTail : ℚ := (CHAIN_RADIX : ℚ) / 10^114
def root : ℚ := ((81 * 3072 + 16812) * p)^2 + 54 * pathTail
def half : ℚ := ((9 * 3072 + 306) * p)^2 + 6 * pathTail
def quarter : ℚ := ((3 * 3072 + 27) * p)^2 + 2 * pathTail
def pairs : ℚ := 2^43 * (16 * root + 8 * half + 4 * quarter)
def twoInputs : ℚ := (TIMES * ((2^72 * (2^64 / HI_A + 1) : Nat) : ℚ) / 2^256)^2
/-- Each of the 2^37 positions has two possible search outcomes. The
new packed tape uses 75000 slots. Its squared ratio to 2^21 is at most 1/768. -/
def top : ℚ := 2^37 * (2 * (twoInputs / 768))
def reject : ℚ := 2^37 * (126 * 125 / 2) * (159 / 2^128)^2
def disclosure : ℚ :=
  107139301376 * (36 * 1171273575673 / 2787157849860)^125 / (Nat.factorial 125 : ℚ)

theorem pairs_le : pairs ≤ (1319792 / 10^20) / 2^127 := by decide +kernel
theorem top_le : top ≤ (832 / 10^20) / 2^127 := by decide +kernel
theorem reject_le : reject ≤ 1 / 2^191 := by decide +kernel
theorem disclosure_le : disclosure ≤ 1 / 2^168 := by decide +kernel

/-- Identify the numerical top factor with the actual two-input price. -/
theorem twoInputs_eq : ofQ twoInputs = mG := by
  let a := TIMES * (2^72 * (2^64 / HI_A + 1))
  have he : twoInputs = ((a : ℚ) / (↑(2^256 : Nat) : ℚ))^2 := by decide +kernel
  have hf : ofQ ((a : ℚ) / (↑(2^256 : Nat) : ℚ)) = TIMES * mM := by
    rw [Leak.mM_eq]
    unfold ofQ fr
    rw [Rat.cast_div, ENNReal.ofReal_div_of_pos (by positivity), Rat.cast_natCast, Rat.cast_natCast,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ← mul_div_assoc]
    rw [show (a : ℝ≥0∞) = _ from Nat.cast_mul _ _]
  rw [he,sq,S2795.Security.ofQ_mul (by positivity),hf,mG]

noncomputable def charge (Q : ℕ) : ℝ≥0∞ :=
  Q * seedExtra + (Q * ofQ pairs + (Q * ofQ top + (ofQ reject + ofQ disclosure))) + ofQ (4 / 2^168)

private theorem dyadic (n : ℕ) : fr 1 (2^n) = ofQ (1 / 2^n) := by
  rw [ofQ_pow_inv]; simp [fr]

theorem charge_le (Q : ℕ) :
    charge Q ≤ (Q : ℝ≥0∞) * ofQ ((1320624 / 10^20) / 2^127 + 1 / 2^248) +
      ofQ (1 / 2^191 + 5 / 2^168) := by
  rw [show (5 / 2^168 : ℚ) = 1 / 2^168 + 4 / 2^168 by norm_num,
    ofQ_add (by norm_num : (0 : ℚ) ≤ 1 / 2^191) (by positivity),
    ofQ_add (by norm_num : (0 : ℚ) ≤ 1 / 2^168) (by positivity)]
  have he : (1320624 / 10^20 : ℚ) / 2^127 = (1319792 / 10^20) / 2^127 + (832 / 10^20) / 2^127 :=
    by decide +kernel
  rw [he,ofQ_add (by decide +kernel) (by decide +kernel),
    ofQ_add (by decide +kernel) (by decide +kernel),
    mul_add,mul_add,← dyadic]
  refine (add_le_add (add_le_add (mul_le_mul' le_rfl seedExtra_le)
    (add_le_add (mul_le_mul' le_rfl (ofQ_mono pairs_le))
      (add_le_add (mul_le_mul' le_rfl (ofQ_mono top_le))
        (add_le_add (ofQ_mono reject_le) (ofQ_mono disclosure_le))))) le_rfl).trans ?_
  exact le_of_eq (by ac_rfl)

/-- At the key generation floor one rate covers the replay, four tree
tails, the crowded-position tail and both exceptions for the signing tier. -/
theorem charge_with_tails {Q : Nat} (h1 : 380688 ≤ Q) :
    charge Q + (ofQ (1 / 2^160) + ofQ (1 / 2^367)) ≤ (Q : ℝ≥0∞) * ofQ (1 / 2^173) := by
  let a : ℚ := (1320624 / 10^20) / 2^127 + 1 / 2^248
  let b : ℚ := 1 / 2^191 + 5 / 2^168 + (1 / 2^160 + 1 / 2^367)
  let r : ℚ := 1 / 2^173
  have ha : 0 ≤ a := by decide +kernel
  have hb : 0 ≤ b := by decide +kernel
  have hq : (0 : ℚ) ≤ Q := by positivity
  have hrate : b ≤ (380688 : ℚ) * (r - a) := by decide +kernel
  have hq' : b ≤ (Q : ℚ) * (r - a) := hrate.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by decide +kernel))
  rw [mul_sub] at hq'
  have he : (Q : ℚ) * a + b ≤ Q * r := by rw [add_comm]; exact le_sub_iff_add_le.mp hq'
  refine (add_le_add (charge_le Q) le_rfl).trans ?_
  rw [add_assoc, ← ofQ_add (by decide +kernel : (0 : ℚ) ≤ 1 / 2^160) (by decide +kernel),
    ← ofQ_add (by decide +kernel : (0 : ℚ) ≤ 1 / 2^191 + 5 / 2^168) (by decide +kernel)]
  have h := ofQ_mono he
  rw [ofQ_add (mul_nonneg hq ha) hb, S2795.Security.ofQ_mul hq, S2795.Security.ofQ_mul hq, S2795.Security.ofQ_nat] at h
  exact h

theorem charge_rate_tight {Q : Nat} (h1 : 380688 ≤ Q) :
    charge Q ≤ (Q : ℝ≥0∞) * ofQ (1 / 2^173) :=
  le_self_add.trans (charge_with_tails h1)

theorem charge_rate {Q : Nat} (h1 : 380688 ≤ Q) :
    charge Q ≤ (Q : ℝ≥0∞) * ofQ (1 / 2^172) :=
  (charge_rate_tight h1).trans (mul_le_mul' le_rfl (ofQ_mono (by decide +kernel)))

/-- At most one first guess is counted. Checks are newest first. -/
def first (E : Plant → Check → Prop) (x : Plant × CtrTab × DetSt) :=
  ¬ billed x.1 x.2.1 x.2.2.checks ∧ ¬ regularChecks x.1 x.2.2.checks ∧
  ∃ later ch earlier, x.2.2.checks = later ++ ch :: earlier ∧
    ¬ guessChecks x.1 earlier ∧ J3.Guess x.1 ch ∧ E x.1 ch

theorem oldest (w : Plant) (xs : List Check) (h : guessChecks w xs) :
    ∃ later ch earlier, xs = later ++ ch :: earlier ∧ ¬ guessChecks w earlier ∧ J3.Guess w ch := by
  induction xs with
  | nil => simp [guessChecks] at h
  | cons a xs ih =>
    by_cases ha : guessChecks w xs
    · obtain ⟨l,c,t,rfl,h1,h2⟩ := ih ha
      exact ⟨a::l,c,t,rfl,h1,h2⟩
    obtain ⟨ch,hc,hg⟩ := h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨[],ch,xs,rfl,ha,hg⟩
    · exact (ha ⟨ch,hc,hg⟩).elim

theorem first_split (x : Plant × CtrTab × DetSt)
    (h : guessChecks x.1 x.2.2.checks ∧ ¬ billed x.1 x.2.1 x.2.2.checks) :
    regularChecks x.1 x.2.2.checks ∨ (first bothHidden x ∨ first unpublished x) ∨ first seedTail x ∨ overflow x.1 := by
  by_cases hr : regularChecks x.1 x.2.2.checks
  · exact .inl hr
  obtain ⟨l,c,t,he,hn,hg⟩ := oldest _ _ h.1
  have exc : exceptional x.1 c := by
    by_contra hexc
    exact hr ⟨c,by rw [he]; simp,hg,fun _ => hexc⟩
  rcases exc with h1|h2|h3|h4
  · exact .inr (.inl (.inl ⟨h.2,hr,l,c,t,he,hn,hg,h1⟩))
  · exact .inr (.inl (.inr ⟨h.2,hr,l,c,t,he,hn,hg,h2⟩))
  · exact .inr (.inr (.inl ⟨h.2,hr,l,c,t,he,hn,hg,h3⟩))
  · exact .inr (.inr (.inr h4))

/-- The adversary cannot amplify the single initial draw of the table. -/
theorem overflow_exp (ans : Opening) (adv : Adversary Sizes69) (Q : ℕ) :
    Pr[fun x => overflow x.1 | expWith ans Q adv] = Pr[overflow | $ᵗ Plant] := by
  unfold expWith
  rw [Bgs4.Ext2899.R97.probEvent_eq_ev_ind, Bgs4.Ext2899.R97.probEvent_eq_ev_ind]
  simp only [expectedValue_bind, expectedValue_pure, ev_fix]

/- For one tree the answers to word queries are an independent coordinate.
Lower calls can depend on all other coordinates. Agreement is required on
the actual tape, with the original first-read index for a repeated call. -/
namespace WordFrame
open CosetNTT
variable {Ω Δ : Type} {l : Fin 4} {t : TreeN l}

def treeId (l : Fin 4) (t : TreeN l) : Fin (2^64) := ⟨t.val,PkACD.tree_lt l t⟩

def job (f : WotsLeaf) (w : Plant) := realU (skipOK f.l) w.vals f 0

def Tracks (f : WotsLeaf) (w : Plant) (h : Hash) : Prop :=
  let r := runU (skipOK f.l) w.vals (stream (w.sr f.sub)) f
  (∀ q ∈ r.tape, ∀ b, fixedLeaf w.vals q = some b → h q = b) ∧
  ∀ j q, r.keys[j]? = some q → h q = stream (w.sr f.sub) j

structure Frame (plant : Ω → Plant) (l : Fin 4) (t : TreeN l) (Δ : Type) where
  split : Ω ≃ Δ × CosetNTT.Raw l
  lower : Δ → Hash
  jobs : Δ → Leaf l → Search l
  zero : ∀ d i, (jobs d i).cr.val = 0
  program : ∀ z i, let s := jobs (split z).1 i
    fullU (Scheme.upCtx s.c s.k l t i) (judgeU (skipOK l) l s.cr)
      (.join s.b s.n s.left s.right) s.k = job ⟨l,t,i⟩ (plant z)
  tracks : ∀ z i, Tracks ⟨l,t,i⟩ (plant z)
    (install (treeId l t) (lower (split z).1) (split z).2)

open S2795.Budgets (onlyQueries_pure onlyQueries_mono)

theorem low_ctx (v : CircuitVals) (x : STree) : Lower (ctxOf v x) := by
  constructor
  · intro k i n a b
    apply Unsent4.tag (t := x)
    cases x with
    | ht l t => exact BudU.tq_ask l.isLt (PkACD.tree_lt _ t) _ k i n a b
    | fts p => exact BudU.fq_ask (p.isLt.trans (by decide)) _ _ k i n a b
  · intro k i a
    cases x with
    | ht => exact onlyQueries_pure _ _
    | fts p =>
      exact onlyQueries_mono (fun _ h => Unsent4.tag (t := .fts p) h)
        (BudU.fq_finish (p.isLt.trans (by decide)) _ _ k i a)

theorem branch (x : STree) : ∃ b n left right, x.shape = .join b n left right := by
  cases x with
  | ht l tr =>
    obtain ⟨j,hj⟩ : ∃ j, htHeight l = j+2 :=
      ⟨htHeight l - 2,by unfold htHeight; split <;> decide⟩
    rw [STree.shape,htShape,hj,shape,if_neg (by simp)]
    exact ⟨_,_,_,_,rfl⟩
  | fts p =>
    obtain ⟨j,hj⟩ : ∃ j, posULog p = j+1 :=
      ⟨posULog p - 1,by unfold posULog; omega⟩
    rw [STree.shape,ftsShape,hj,shape,if_neg (by simp)]
    exact ⟨_,_,_,_,rfl⟩

theorem template (v : CircuitVals) (f : WotsLeaf) :
    ∃ s : Search f.l, s.cr.val = 0 ∧
      fullU (Scheme.upCtx s.c s.k f.l f.tree f.leaf) (judgeU (skipOK f.l) f.l s.cr)
        (.join s.b s.n s.left s.right) s.k = realU (skipOK f.l) v f 0 := by
  obtain ⟨b,n,left,right,he⟩ := branch f.sub
  have hp : 0 < f.sub.height := by
    cases f.sub with
    | ht l => exact Nat.lt_trans Nat.one_pos (PkG.ht_sizes l).2.2.1
    | fts => exact Nat.zero_lt_succ _
  have ht : 0 < carry f.l := by unfold carry htCarryT; split <;> decide
  refine ⟨⟨ctxOf v f.sub,low_ctx v f.sub,⟨0,ht⟩,b,n,left,right,f.sub.height,hp⟩,rfl,?_⟩
  rw [realU,he]; rfl

/-- Only the independent split and physical tape agreement are needed.
The contexts, carry and search shape come from the planted program. -/
noncomputable def of_split (plant : Ω → Plant) (l : Fin 4) (t : TreeN l)
    (e : Ω ≃ Δ × CosetNTT.Raw l) (v : Δ → CircuitVals) (h : Δ → Hash)
    (vals : ∀ z, v (e z).1 = (plant z).vals)
    (ht : ∀ z i, Tracks ⟨l,t,i⟩ (plant z) (install (treeId l t) (h (e z).1) (e z).2)) :
    Frame plant l t Δ where
  split := e
  lower := h
  jobs d i := (template (v d) ⟨l,t,i⟩).choose
  zero d i := (template (v d) ⟨l,t,i⟩).choose_spec.1
  program z i := by
    have hg := (template (v (e z).1) ⟨l,t,i⟩).choose_spec.2
    exact hg.trans (by rw [vals]; rfl)
  tracks := ht

variable {plant : Ω → Plant} (F : Frame plant l t Δ)

noncomputable def Frame.win (z : Ω) (i : Leaf l) :=
  (actual (treeId l t) (install (treeId l t) (F.lower (F.split z).1) (F.split z).2)
    (PairedGrid.signerRank l) (F.jobs (F.split z).1 i) i).2

/-- The selected word is the decode of the original accepted read. -/
theorem Frame.selected (z : Ω) (i : Leaf l) {ds : List Nat}
    (hd : (wordsOf (plant z).vals (plant z).sr (fun _ _ => 0)).words ⟨l,t,i⟩ = some ds) :
    ∃ u, F.win z i = some u ∧ ds = PairedGrid.data u := by
  let f : WotsLeaf := ⟨l,t,i⟩
  let w := plant z
  let a := (F.split z).2
  let h := F.lower (F.split z).1
  let H := install (treeId l t) h a
  let s := F.jobs (F.split z).1 i
  let b := stream (w.sr f.sub)
  have he : wordU (skipOK f.l) w.vals b f = some ds := by
    change ((wordU (skipOK f.l) w.vals b f).map fun ds => (0,ds)).map Prod.snd = some ds at hd
    cases hw : wordU (skipOK f.l) w.vals b f <;> rw [hw] at hd <;> exact hd
  obtain ⟨p,hp,hread⟩ := Option.bind_eq_some_iff.mp he
  have tr : Tracks f w H := F.tracks z i
  have ok : PairedGrid.signerSearch (treeId l t) H s i = some p := by
    unfold PairedGrid.signerSearch
    erw [show fullU _ _ _ _ = job f w from F.program z i]
    exact (Memo.replay (fixedLeaf w.vals) b (job f w) [] H tr.1 tr.2).1.trans hp
  obtain ⟨u,hu,decode⟩ := PairedGrid.signer_selected (treeId l t) h a s i p ok
  refine ⟨u,?_,?_⟩
  · rw [Frame.win,actual_eq]; exact hu
  have hm := (Memo.accepted hp).1
  have hk := tr.2 _ _ (List.getElem?_idxOf hm)
  have hf := Memo.fresh (fixedLeaf w.vals) b (job f w) [] (by simp) _ hm
  change decodeU l s.cr (H (msgQ f p.1.val p.2.val)) = _ at decode
  rw [show s.cr.val = 0 from F.zero _ _, hk] at decode
  rw [Memo.answer,hf,Option.getD_none] at hread
  exact Option.some.inj (hread.symm.trans decode)

/-- Expose each winning leaf once, including all its chain bytes. Any
actual signed history is covered, regardless of caches and order. -/
noncomputable def Frame.entry (z : Ω) (i : Leaf l) : Event l :=
  (⟨i,true,true⟩, (F.win z i).map fun u =>
    (u, fun j => (layerOut (plant z) ⟨l,t,i⟩ (0,PairedGrid.data u)).chains.getD j.val 0))

noncomputable def Frame.read : TreeRead l Ω Δ where
  split := F.split
  tree := treeId l t
  rank := PairedGrid.signerRank l
  lower := F.lower
  jobs := F.jobs
  log z := List.ofFn (F.entry z)
  commit d a q u v hm := by
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hm
    obtain ⟨rfl,h⟩ := Prod.mk.inj hi
    obtain ⟨x,hx,he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl,_⟩ := Prod.mk.inj he
    rw [Frame.win,Equiv.apply_symm_apply] at hx
    exact hx

theorem Frame.logged (z : Ω) :
    PkE.Logged (wordsOf (plant z).vals (plant z).sr (fun _ _ => 0)).words l t (F.read.log z) := by
  intro i ds hd
  obtain ⟨u,hu,rfl⟩ := F.selected z i hd
  refine ⟨⟨i,true,true⟩,u,fun j => (layerOut (plant z) ⟨l,t,i⟩ (0,PairedGrid.data u)).chains.getD j.val 0,
    List.mem_ofFn.mpr ⟨i,?_⟩,rfl,rfl⟩
  change F.entry z i = _
  unfold Frame.entry
  rw [hu]; rfl

end WordFrame

/-- A single simultaneous charge for the actual planted read logs.
The history can depend on the complete planted sample. -/
theorem overflow_le {Ω Pad : Type} [Fintype Ω] [Fintype Pad] [Nonempty Pad]
    {Δ : Fin 4 → Type} [∀ l, Fintype (Δ l)] (e : Ω ≃ Plant × Pad)
    (reads : ∀ l, Fin (CosetNTT.trees l) → CosetNTT.TreeRead l Ω (Δ l))
    (logs : ∀ z l i, PkE.Logged (wordsOf (e z).1.vals (e z).1.sr (fun _ _ => 0)).words
      l (PkE.treeAtSlot l i) ((reads l i).log z)) :
    Pr[overflow | $ᵗ Plant] ≤ ofQ (4 / 2^168) := by
  have rate : ofQ (4 / 2^168) = fr 4 (2^168) := by
    rw [show (4 / 2^168 : ℚ) = (↑(4 : ℕ) : ℚ) * (1 / 2^168) by norm_num,
      S2795.Security.ofQ_mul (by positivity), S2795.Security.ofQ_nat, ← dyadic]
    simp [fr, div_eq_mul_inv]
  let _ : Fintype Plant := Fintype.ofFinite _
  have : Nonempty Ω := Nonempty.map e.symm inferInstance
  rw [rate, CapU.pr_unif, ← CapU.pr_part e overflow]
  unfold S2795.BudF.pr
  apply fr_le_fr Fintype.card_ne_zero (by decide)
  rw [Nat.mul_comm]
  let _ : DecidableEq Ω := Classical.typeDecidableEq Ω
  exact PkE.planted_overflow (Ω := Ω) (Δ := Δ) (fun z => (e z).1) (fun _ _ _ => 0) reads logs

theorem overflow_of_frames {Ω Pad : Type} [Fintype Ω] [Fintype Pad] [Nonempty Pad]
    {Δ : Fin 4 → Type} [∀ l, Fintype (Δ l)] (e : Ω ≃ Plant × Pad)
    (frames : ∀ l (i : Fin (CosetNTT.trees l)),
      WordFrame.Frame (fun z => (e z).1) l (PkE.treeAtSlot l i) (Δ l)) :
    Pr[overflow | $ᵗ Plant] ≤ ofQ (4 / 2^168) :=
  overflow_le (Δ := Δ) e (fun l i => (frames l i).read) (fun z l i => (frames l i).logged z)

namespace WordFrame
open CosetNTT
open S2795.Red.Gen (Plan)
noncomputable section

/- A common finite table for all possible first reads and all word
addresses, including those absent from the realized search. -/
abbrev Key := STree × TimeN
abbrev Point (l : Fin 4) := Leaf l × Node × Node

def loc (v : CircuitVals) (c : Key → BitVec 256) (k : Key) :=
  (callsOf v (fun j => c (k.1,j)) k.1)[k.2.val]?

def schedule (v : CircuitVals) : Plan Key Query (BitVec 256) where
  rk k := k.2.val
  loc := loc v
  enc _ _ := Equiv.refl _
  loc_dep c d k he := by
    apply Memo.callsOf_dep
    intro i hi
    apply he
    exact (Nat.mod_le _ _).trans_lt hi
  enc_dep _ _ _ _ := rfl
  inj c := by
    rintro ⟨x,i⟩ ⟨y,j⟩ q hi hj
    unfold loc at hi hj
    dsimp only at hi hj
    obtain rfl := callsOf_tree (List.mem_of_getElem? hi) (List.mem_of_getElem? hj)
    obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hj,d⟩ := List.getElem?_eq_some_iff.mp hj
    rw [Fin.ext ((Memo.callsOf_once ..).getElem_inj_iff.mp (e.trans d.symm))]

def scope (q : Query) : Prop :=
  (∃ (w : Plant) (k : Key), loc w.vals (Function.uncurry w.sr) k = some q) ∨
    ∃ (l : Fin 4) (t : TreeN l) (x : Point l), addr l (treeId l t) x = q

abbrev Cell := {q // scope q}
abbrev Pad := Cell → BitVec 256
abbrev Space := Plant × Pad

local instance cells : Finite Cell := by
  let _ := PkACD.finite_sTree
  let f : (Plant × Key) ⊕ (Σ l : Fin 4, TreeN l × Point l) → Option Query
    | .inl (w,k) => loc w.vals (Function.uncurry w.sr) k
    | .inr ⟨l,t,x⟩ => some (addr l (treeId l t) x)
  have covers (q : Cell) : ∃ a, f a = some q.val := by
    rcases q.property with ⟨w,k,h⟩ | ⟨l,t,x,h⟩
    · exact ⟨.inl (w,k),h⟩
    · exact ⟨.inr ⟨l,t,x⟩,congrArg some h⟩
  exact Finite.of_injective (fun q => (covers q).choose) fun a b he =>
    Subtype.ext (Option.some.inj ((covers a).choose_spec.symm.trans
      ((congrArg f he).trans (covers b).choose_spec)))

def exchange (z : Space) : Space :=
  let p := (schedule z.1.vals).restrict scope
  let c := Function.uncurry z.1.sr
  ({z.1 with sr := Function.curry (p.over c z.2)},p.plant c z.2)

theorem exchange_inj : Function.Injective exchange := by
  rintro ⟨⟨k,d,b,a,s,r⟩,g⟩ ⟨⟨k',d',b',a',s',r'⟩,g'⟩ he
  obtain ⟨hw,hp⟩ := Prod.mk.inj he
  obtain ⟨rfl,rfl,rfl,rfl,hs,rfl⟩ := Plant.mk.inj hw
  let p := (schedule (Plant.mk k d b a s r).vals).restrict scope
  have eq := p.plant_inj (a₁ := (Function.uncurry s,g)) (a₂ := (Function.uncurry s',g'))
    (Prod.ext (congrArg Function.uncurry hs) hp)
  obtain ⟨e,rfl⟩ := Prod.mk.inj eq
  rw [show s = s' from congrArg Function.curry e]

def shuffle : Equiv.Perm Space :=
  Equiv.ofBijective exchange (Finite.injective_iff_bijective.mp exchange_inj)

theorem placed (z : Space) (x : STree) (j : Nat) (q : Query)
    (hj : (callsOf z.1.vals (z.1.sr x) x)[j]? = some q) :
    ∃ hq : scope q, (shuffle z).2 ⟨q,hq⟩ = stream (z.1.sr x) j := by
  have lt := (List.getElem?_eq_some_iff.mp hj).choose.trans_le (Memo.callsOf_len ..)
  let k : Key := (x,⟨j,lt⟩)
  let c := Function.uncurry z.1.sr
  have hq : scope q := .inl ⟨z.1,k,hj⟩
  refine ⟨hq,?_⟩
  have h := ((schedule z.1.vals).restrict_loc scope c k ⟨q,hq⟩).mpr hj
  rw [show stream (z.1.sr x) j = c k from congrArg (z.1.sr x) (Fin.ext (Nat.mod_eq_of_lt lt))]
  exact ((schedule z.1.vals).restrict scope).plant_some h z.2

variable {l : Fin 4} (t : TreeN l)
def target (x : Point l) : Cell := ⟨addr l (treeId l t) x,.inr ⟨l,t,x,rfl⟩⟩

theorem target_inj : Function.Injective (target t) :=
  fun _ _ h => distinct_queries (treeId l t) (congrArg Subtype.val h)

abbrev Other := {q : Cell // q ∉ Set.range (target t)}
abbrev Rest := Plant × (Other t → BitVec 256)

/-- Group every possible word address for this tree into a single
coordinate. This includes addresses never queried by a successful leaf. -/
def separate : Space ≃ Rest t × Raw l :=
  let word := (Equiv.arrowCongr (Equiv.ofInjective (target t) (target_inj t)).symm
    (Equiv.refl (BitVec 256))).trans (Equiv.curry _ _ _)
  let tab := (Equiv.piEquivPiSubtypeProd (fun q => q ∈ Set.range (target t))
    (fun _ => BitVec 256)).trans ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr (Equiv.refl _) word))
  shuffle.trans ((Equiv.prodCongr (Equiv.refl _) tab).trans (Equiv.prodAssoc _ _ _).symm)

abbrev Residue (l : Fin 4) := Fin (Nat.card Space / Nat.card (Raw l))
def pack : Rest t ≃ Residue l :=
  (Finite.equivFin _).trans (finCongr (by
    rw [Nat.card_congr (separate t),Nat.card_prod (Rest t) (Raw l),Nat.mul_div_cancel _ Nat.card_pos]))

def lowerHash (r : Rest t) : Hash := fun q =>
  (fixedLeaf r.1.vals q).getD
    (if h : ∃ a : Other t, a.val.val = q then r.2 h.choose else 0)

def splitTree : Space ≃ Residue l × Raw l :=
  (separate t).trans (Equiv.prodCongr (pack t) (Equiv.refl _))

theorem off (z : Space) (q : Query) (hq : scope q) (hl : low q)
    (hf : fixedLeaf z.1.vals q = none) :
    lowerHash t (separate t z).1 q = (shuffle z).2 ⟨q,hq⟩ := by
  have hn : (⟨q,hq⟩ : Cell) ∉ Set.range (target t) := by
    rintro ⟨x,e⟩
    have hh : addr l (treeId l t) x = q := congrArg Subtype.val e
    rw [← hh,low,CosetNTT.addr,S2795.Wire.queryTag_wireHWots] at hl
    contradiction
  have ha : ∃ a : Other t, a.val.val = q := ⟨⟨⟨q,hq⟩,hn⟩,rfl⟩
  have eq : ha.choose.val = ⟨q,hq⟩ := Subtype.ext ha.choose_spec
  unfold lowerHash
  rw [show (separate t z).1.1.vals = z.1.vals from rfl,hf,Option.getD_none,dif_pos ha]
  exact congrArg (shuffle z).2 eq

theorem tracks (z : Space) (i : Leaf l) :
    Tracks ⟨l,t,i⟩ z.1 (install (treeId l t) (lowerHash t (separate t z).1)
      (separate t z).2) := by
  let f : WotsLeaf := ⟨l,t,i⟩
  constructor
  · intro q _ b hb
    rw [unchanged _ _ _ _ (fixed_tag hb)]
    unfold lowerHash
    rw [show (separate t z).1.1.vals = z.1.vals from rfl,hb]
    rfl
  · intro j q hj
    have hm : (callsOf z.1.vals (z.1.sr f.sub) f.sub)[j]? = some q := by
      rw [callsOf_some (sub_up f)]
      exact hj
    obtain ⟨hq,he⟩ := placed z f.sub j q hm
    refine Eq.trans ?_ he
    have hk := List.mem_of_getElem? hm
    rcases callsOf_ok hk with hl | ⟨w,a,b,hu,rfl⟩
    · have hlow : low q := Unsent4.tag hl
      rw [unchanged _ _ _ _ hlow]
      exact off t z q hq hlow (Memo.callsOf_fresh hk)
    · obtain rfl : f = w := Option.some.inj ((sub_up f).symm.trans hu)
      exact read (treeId l t) _ _ i (a,b)

def concrete : Frame (fun z : Space => z.1) l t (Residue l) :=
  of_split _ l t (splitTree t) (fun d => ((pack t).symm d).1.vals)
    (fun d => lowerHash t ((pack t).symm d))
    (by intro z; simp only [splitTree,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,
          Equiv.symm_apply_apply]; rfl)
    (by intro z i; simp only [splitTree,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,
          Equiv.symm_apply_apply]; exact tracks t z i)

theorem starts : Pr[overflow | $ᵗ Plant] ≤ ofQ (4 / 2^168) := by
  let _ : Fintype Pad := Fintype.ofFinite _
  let _ : Fintype Space := Fintype.ofFinite _
  exact overflow_of_frames (Δ := Residue) (Equiv.refl Space)
    (fun l i => concrete (PkE.treeAtSlot l i))

end
end WordFrame

/-- The extra tail budget allows the caller to reuse its tier and early
exceptions. A product probe can precede the first unpublished guess.
Bound their union so that the probe is charged exactly once. -/
structure Replay (ans : Opening) (adv : Adversary Sizes69) (Q : ℕ) (tail : ℝ≥0∞) : Prop where
  joint : Pr[fun r => first bothHidden r ∨ first unpublished r | expWith ans Q adv] ≤
    Q * ofQ pairs + Q * ofQ top
  seeds : Pr[first seedTail | expWith ans Q adv] ≤ ofQ reject + ofQ disclosure + tail

end Extra

section
variable {ans : Opening} {adv : Adversary Sizes69} {Q : ℕ} {tail : ℝ≥0∞}
variable (view : R1.ViewLaws ans) (guesses : GuessLaws) (replay : Extra.Replay ans adv Q tail)

include view guesses replay

theorem guessChecks_le_split_R1 :
    Pr[fun x => guessChecks x.1 x.2.2.checks ∧ ¬ billed x.1 x.2.1 x.2.2.checks | expWith ans Q adv] ≤
      expectedValue (expWith ans Q adv) (fun x => guessSumR1 x.1 x.2.2.checks) +
      expectedValue (expWith ans Q adv) (fun x =>
        (x.2.2.checks.map fun ch => J4.halfBadCharge ch.1).sum) + (Extra.charge Q + tail) := by
  have hr := R1.regularChecks_le_bill view guesses adv Q
  simp only [R1.bill,expectedValue_add,expectedValue_mul_const] at hr
  have h := hr.trans (add_le_add le_rfl (mul_le_mul' (exp_length ans adv Q) le_rfl))
  refine (probEvent_mono (fun x _ hx => Extra.first_split x hx)).trans ?_
  refine (probEvent_or_le _ _ _).trans ((add_le_add h
    ((probEvent_or_le _ _ _).trans (add_le_add replay.joint
      ((probEvent_or_le _ _ _).trans (add_le_add replay.seeds
        ((Extra.overflow_exp ans adv Q).trans_le Extra.WordFrame.starts)))))).trans ?_)
  unfold Extra.charge
  exact le_of_eq (by ac_rfl)

theorem additive_strikes_R1 :
    Pr[fun x => (Struck x.1 x.2.1 x.2.2 ∨ RootHit x.1 x.2.2.checks) ∨
      Red.SynHit x.1 x.2.2.checks | expWith ans Q adv] ≤
      expectedValue (expWith ans Q adv) (fun x =>
        (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).sum) + (Extra.charge Q + tail) :=
  strikes_le ans adv Q _ (guessChecks_le_split_R1 view guesses replay)

end
end ShrincsGolfCandidate.J8
