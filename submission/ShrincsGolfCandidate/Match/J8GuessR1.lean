-- Modified 2026-12-18 by Kasimir. Cover the paired owner caps within the same total replay charge.
-- Modified 2026-12-18 by Kasimir for paired rank labels and clipped word accounting.
import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.S2795.Closing
import ShrincsGolfCandidate.Match.RedPkGSig
import ShrincsGolfCandidate.Match.SmRun
import ShrincsGolfCandidate.Match.RedPkELaw
import ShrincsGolfCandidate.Match.RedPlantOver4
import ShrincsGolfCandidate.Match.Bind
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.J8
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open Bgs4.Security.WaveD.Kernel (fr fr_add fr_le_fr)
open S2795.Red (Gen.unif_tower)
open J4 (baseGuess halfBadCharge baseGuess_ne_top halfBadCharge_ne_top)
open scoped ENNReal
open Classical
proof_archive 4803 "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"
namespace R1
proof_archive 4349 "1VZLb9tGEL77V8wtZCkQjoG0qAO3QIw0LRAkbgykh8AgVuRQS4jkUksqiloH6KEonB57b9NDCrRA773np+iXdGZ3SVGU5Dz6AGo7kXb2NY/v+2ZLVcaqqOaNGOcICaYQq7oBbwHHcJaLsvHBQ6HzDDVZ7mc0dyoxnpK5TlrLmcg0Jo9RZ+ky/KLBwj8A+vFmtODLOeqlT19W3/20evHr4erqZzg+ofmxqPHeHOv60U1YQHsHHTqDAKTI0zsiOZVCT5CNAdSIyd1njRYHjUSlsTCeRmQu38tFmuUgv1I6qZ2/i0Pox10nN67b3ovOk/T9nD2hG+lYPohiNqeafPYDvEERnjjz4cB+fALjJW2bl6nKE7OIRnoBT3rpsjHLi81ElBg1qvrbldus2u4IyNHVi19g9cMrW8q7Dx48QpGHIkmcG2FRaVi9/G3/jB1FKo1y7HzvgmwtC5i52vTjpx3dcOCYP9rETntQnaxe/j7qMOTMZDsotxgwzvJ8M48xJ64epHEb0hN26HxeGES7PUG7OyxEBem8pAk4+WSA8FiGN/2wnhe99TmWk0ZuXOPDBzt4wP5GsSrrf4i2PV5sonxJ3+9kzWOM4ejWhy08TLoW4NHJIwL/CGYjYOwct4XxO7gPae62dp469NdZUYEq8yXBnlaMzO5RL70jEwBn1MTthpQ+M7xwlDFGm0W77IFowliwaMzjeMSYLOb5SBEW6JN3SfEUQVNWE/LGEzCGGBJASAdVOAYRjAMvDhI/8DBIOUIRxEEaeOMgCdC3oYCII53mdDA+E3HTnRytfzeLaIj9zTUVek6zXXVo0Fes57Z6O6VoH4JdAdzsiRsftoaBHPGsy+26Fp0abRNpXmaqPFPNOwixEeEWwzagtyTfmX7C7FowuTRO5rnQp3ZnF98lcKbbvKz1s1Ikn1n+vm46HnTRdol/ckEpPbTuVVqN7z7FsolwFn2NWkVZmhoxZK8ZC0YWCDRq3IisZI2MSMxGEJFKcSXkbSDwYg2yc7y9MpoxQ1lMbTs01UHOmdHI+2JBLr8jrgaomnLKr74F4vcAXbD6/kd4/Qeop0hgVwtnOZ9m1cMpLXJllDEDM5uUmJwSGckNSoY9Zp9Ybb0i9ijQduavE6PVi1c7drQOBDs6c68xG4Ug1ytLtB2gYyncvHwAO+PArkvacP7TgIjOmGYlAjVVaircRLw1VgtVKrAREkAnHOankR+ahc7X3mqlqTXTQm8vETufvTemjX7aG1ipyT36YC8JZCDt3JoqMRFFFvQva1q6TGx0ljO2X6BtEEQ7WgyLjNorn3ZJI7P49Z9OqcOs1HzWljXfvozWOF5ymyiQ+vlnWhRIr4CZuYMWXAKpI1K45kBRVdTbGEUOvt1jr/8qtu6T1sr0wjbaZWQvUkzGjl+bPjrqh4o0Qq/RMIMlbyMSyrQ7eK8mXWyeOSaFydHYsrLRimol6U8bi2GErLe7Tg9i1ndFewXI0pkc7gx+Hs4bahz8KjNukJBxrep5VSnd0GU+wa7jhsnWI0xCotVtE8j50Ucf3wrZdA/LkA+MiBAphTUC+ihxQtfaoGxElAqWtAU7zkiUaN5kOjziKnqm/P3/JTo8XkKtCoRpW8quJpK1S2ZJguWZ0JRTItI0TLI6ppQQR6+uYBqyOn/ekqDN8Rb/xpy5vYT24Y385LNqzFNmjMvaWzDlHbkyxJzleKSxQtFwFiVzmlxf8lXhzeGmXTwy0wN2XM+PTYa05b0+Q16fo1FdIZOCfTWZXvrhkQl6wk/yvtKRElFJU421ZJ1rm2xPVm2hpHb7wOsVwpl6FgLU7kb+rzXwdU/+//fjA9j3/GmT57Uvq8iQm16NFHN7CgniwV8="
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
proof_archive 13941 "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"
end R1
open Shared
open S2795.Security (ofQ ofQ_add ofQ_mono ofQ_pow_inv)
local notation "cE" => PkE.circuitCharge
namespace Extra
def p : ℚ := 136642548694144827 / 2^185
def pathTail : ℚ := (CHAIN_RADIX : ℚ) / 10^114
def root : ℚ := ((81 * 3072 + 16812) * p)^2 + 54 * pathTail
def half : ℚ := ((9 * 3072 + 306) * p)^2 + 6 * pathTail
def quarter : ℚ := ((3 * 3072 + 27) * p)^2 + 2 * pathTail
def pairs : ℚ := 2^43 * (16 * root + 8 * half + 4 * quarter)
def twoInputs : ℚ := (TIMES * ((2^72 * (2^64 / HI_A + 1) : Nat) : ℚ) / 2^256)^2
def top : ℚ := 2^37 * (2 * (twoInputs / 768))
def reject : ℚ := 2^37 * (126 * 125 / 2) * (159 / 2^128)^2
def disclosure : ℚ :=
  107139301376 * (36 * 1171273575673 / 2787157849860)^125 / (Nat.factorial 125 : ℚ)
theorem pairs_le : pairs ≤ (1319792 / 10^20) / 2^127 := by decide +kernel
theorem top_le : top ≤ (832 / 10^20) / 2^127 := by decide +kernel
theorem reject_le : reject ≤ 1 / 2^191 := by decide +kernel
theorem disclosure_le : disclosure ≤ 1 / 2^168 := by decide +kernel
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
proof_archive 917 "fVPNattAEL77Kea4ArGkofQQCKW4hJaW1DQuPZS2rKSRJXttyburOvGpUCjutQR6zDHJc/Seh/CT9Ju1TXxIehDaHX0/86eCSwqO+XVBytIRndQzepqQCjgPET8lm2zD6vDLM3w6Oqb11U3Q34xNB5MX/Zda+F9tIEthfXXbKyA5bjJSJYgfm+DfsikhucB1YM0sRA3Hxn4g5Sd1++4NlRo2C9H0VNJB1Bg6k0/8/2RUhfMr4ytJceCaFsI9IsuBXPToZg9bKI+czRRi2jt88V2WJFSCq9ar7zSn9WpFTgfTckoSyVIq63MuJIedyJyOyTdTpozWP39TFQNZAvw1hIQ1pnkKmQlf+E/jz893+Pke/oFEaNxDtMtD55hOnAFDtVIwiry7jdxd/Y9OTN1dyvWiZdRcsWNk5Ftb7zR+/SAg/v6hfuM5nA6H+r1ZkJXmNQt2grqMTtJdRDFPfx+MXbDxeMbG5VVkLtk1wEjhBdUpqUjCMdG5k5ah3APgWteMUNUWuhSoTMzLxCJFbTJdJvoJ1SAQlZ2VZTnLK56y7tp+OCevczwT2TpYwK0rRnw/bjTBCsYlUQGT1eMGrfI6wyNvyyVctatHFXopUtFfttumIa2xy7vGL0UkbPZxL+3thj5GgGc988FYi+ls/jEkK2OLPd4rM9m7HCa9fw=="
open S2795.Budgets (onlyQueries_pure onlyQueries_mono)
proof_archive 2289 "pVXBjts2EL37K+YooQqxa+TUzaZoXaQputgk3d32UAQCJVMmbVpUSWptL3IoEKBorkGBHnNs8wW9t/d8xH5JZ0jJlr1J0KLwaiUOh4/zZh6HXgpjxRK0WeWlX0NyDZ/CRNmyVf47rl0KyRotF5dWiBQ/zsxKWEjQ9UkF17BG2ykUmxFAaWrnbVt6Y3H015+gam8NLEBBDRwKNALwptEbuKqdqP195vkMEk8I6zRMl9wJB2tYKS+D4QVIDxo8nD4Esealhy/a6RXzP+bcLUAz5c48JE8Xn0++ZB5DzLWHHHyK//Y3fgGVd9Ac4FQRJ2kCECLw2kFSbGAqSjUVKeHsI+3x4h8JeruRqfXmWSusEi5vWisI8iCkMIT3+C9NbSCp2hoXSYK8mzkWQFKQaYcCkPTcKlUrJ/8NPZ6OfKeEAr1KeVD2219eQoFJ0KLyYNVM+gzWzEneCMAY5kbVB/M7Xeynp6+o7XmbwnNcffvmj3km57dv3nbbzTP0fCwClsZN5p+MEbMjid6DyXswzpBVW1dGT7erTsA1Wnl4cPKwI4zgYb1dwQ+BWmSQSX8R3/MsGlSV12IWUuXUskmfj3b1wa3zLP5spSPkQSk/Qqkx7urMzMgXGR3vMdrN3YPjAaHOfgJmKWb8QyQwgv/Foq+/F8tGcy/e1woqtHxvvDsTvEJZBDwi5kgrglvUTcV0Bo6Vll1zKtsROvzecaxara8guSilWArWNhNsOOiKz4LW4UNnmD4DfjJvpzOBC9xCNU++IXsa/Ah+IPcoP8cKfOgdROhYkGEawE/BCq4PkK6hwuh6me5qVmR1RhBZ1LkUoYCn/cGomGupE0h+LUA2yPwIHkQrk2JP+r34w+SdprbtEOfcM+3zeDxpYGqRY9GpsX3FpM+dukEUnbIx/o4HzWMP4kZYg/0vd21ZhhYTI/RdhCW3dhPSF8LrxRXN0k/ofXn3zCCOFdhIBKUG//rOHzhl/bXRj9HhCI8TZiw7SOMwQZlsyAOFl32WRz2TmkONMN/PTwCnRrWpS7NsWs8LLTCaCkyVx/ASVGhNxN69hdufX8NTGqJgkBs8wireT0N3BDoe55i4kLJEdAtevYR3v8Lfv8HEOOHPLy/Zt3yFXlHxOEWQ+8KXu4nH3HW9NkGFu3C0f4KbDHOAO9yk7Bjl1gWII/Lp3EMpgjOoDGPj5cJRVnXmM0Ui266CROFlyrVGGkjh6yl1zBBGt0XafYzT/hg+snwpIALQhYnRrqSwVL+YM6w6DXS4wHFAWpybwsEU+z+Ok+HBn6bDwFJWSoO5whUksv+wAuslyiDZxpoZhkjcB+cjSnR2B21L84OY40Ezk7PB3UZKoqRHFVHqfcw0cfajfwA="
variable {plant : Ω → Plant} (F : Frame plant l t Δ)
proof_archive 2809 "tVZLbuQ2EN33KWopAYLgeOmJPZu44yCT2JnEyGJgCOwW1aRbP5OU5e5gVtnkANnPMpkTZJ8DzCF8krwi1f92EgQILLglslhkvVf1inVTT5uq7ZyYlJJyWdDYiEqmva4pWtIZffoYU6Tx8kaKgsqYzs5HRJGYuk6UFDkj5Vc5leTYrLZOlPuj47Rsemn4xbaldrSM08/inc/TGD7h9UZoI/Mvjc5Tq2e1NG9FPedNYXzfTOyuD9IxnvR05JRsjKyGo1tZyqmT+Qvn/ym3/KWto2+Fex82VjnGor4xub0uKGpLUfs9HkVptz4toii6mjL8nV/QSRynfg09f/i9TFyinz98pHOyTQUsLbDy3p9/+Zm6hMYe1CXplUWHmd9gh++twHPhBKbOzmmywPJSOipwuB8bZ30ImNjabbDoeXg45jAkeGgH5GFC8cRRUgaDKzY4yqUiMdjY4OQYKYPFhC0sVosKyDJ0RWq7CTOtxKMkJREVo3dLkZ3r9vprGICfPoA+QdRrJNdoEE2VqGeSouhvl8ZpJVpiqhjeC4pOEvARRm9Mg/Sq8y33Aqjkwb2w0pLq//Fsn7+6INPTO9XfheV+RD6hMIKvZuIE+AZXbaLwAIic0wOhXLdON3U60XWeyYeMT5HpokirFqis8HEGZ/jBiOncYrs+sDJOXRhZepy9YTOH4UHlfC+Fmapd+q5A2zr72i1Qu7poyvwlJ95EcrBWNT1QLctbXwK+DAg54A9YmAYlmLammaEO+YR3YaXHJPpGVk1qJJJ0gSLSTzL36RwgjYFpNDiK6d0djuoMkgn/TpFUHHUNWtodXLtEdUkup00uB2APAsg2YrCXxx6KFuDBpZGFrmVw+TrDEwrrzz88w2tBTILogbK7Vyumu3U6V77efJRiOpUtb6raUFXBYs4WHJEHLmIJSmfSXZayep3p/AnKo6pNffhS9/4KI636F6BFkwVZXbUx3KtqtC6WgNEtYrfpFDV/RVFlZ99hXQts4Qq/p/wbx+Az43wOSxibFe281Nue08mK66U0DQeTILi7g2UBi9pCZxJVJEPWI+IvsrqpZagbLovRKkkGE87PVNf30GWeTu2iqoYUCBvEo/qFviVrZxYvdS66fMQ8YAg9DHzrxJlO+n/gPGEpG0R6oyAdBCR0CYg4D9x7RUEeS3PduU172OkCUJwDUYcAgREoqweB7j2caCIvRsPRexWQ8i2/lgiKPv1KvZKGUQ6y63XBv2KI0zzk2SrdmQ1uo8fqI/RXVmzfDTaNAUNe29cq721mQAYjPnObYlwzXgHxJectYqhwnhzV9QDYHoeiGERmU7g6UXqoWO+qklXG7rwAVnvGpigTtapvlu5q7nND6T3Dp0ThkbsaCxIPJPbIBtmxDaQ33JWAy4dOP6aibctFxmmZ+deQyk9bcoeP3VsJwJtt30nC1eBmfpm+GWb+++0DJDMTvlY8SfEadg12GigdrPa6kldPxD5EPt7cm/iK4o03unhYKl3yP5RC4kHZzwkTcsbLMp94OPVG39ZJ6LtbNlo3tC1NGDRJddBurB/9BQ=="
end WordFrame
proof_archive 1513 "zVTNbtQwEL7vU8yBg41Whlblb6UiQWklJFQWuojDqkRu4rQWjp06zrbZgoQEquAGqKgSZy59AJ6A+74D+ySMEydbSrlwYiOt4sk338x8nhm3J4wVGZiJsKkyB5EScDQ7gyFPYACjKhevYbwhtcM3mJ1tLw6IwNOm0SLLXVUfe4C/o9kJeiIKVmB+/LnlmL9/A6oPrTdBlKLbQASCMd78w1sYKq4d/Dj1XLTmIlbwpEDEwhvImimE2xyNmLNCFMhSh+msI7Q+RTdQnreJE9iU2W3JpvhZ9mH4cp09Mru7IgFyYGxSPE59SlPKltiEq6I7FBZIWmqI8Fm9C9cpZTW+JgYkI57KZ3TPbSnjPD0FEgrwB4bRkYvCoPYZ2nGrObyCKz+/nzb1b6MU38CkT4CswDVYfrF08zb6rMJOhX57fCLAcudVu4hZhdSi5uSCC4A9gHGxh3EWaK/Cu6/eh8yPP6Hdn7/Q1nwVyNKCeKcCbWwW6TLrh3q3lm/ducG2RFxa6SqGqURZiSIgNDeFdHKCZtq/DKe56+ONfYSk4omMm6YpZJbDOLV9SOQkEvueLZJ64r8q4VD0Qdc6TZtgecGArPgmUZOoVWgAXV9iDyC0PbKM5yBYUWUZSJ0K+1AXjutY9BqZvLR9WOP5M5bbqNQybXJtLTm3DkQ3LT69UqdGJaHS+2WygTg08zxXFd4IDlSE99LmGnObRFpEU2FNLVciYpkIGuJvcsd86bHJsvO1P/AovqPE+n6oaE3xopAxV8zz/v4dHcUhj13d3rmXSyRR122kIZid0Xo6/OsJbbp76ns7tDxdNHxoeQjNjFPUcxf3hkmxTJ7hQP5H6yNkFPYHEBmo/9whtO3s5zjVG96N1f+X6fK3YW9WzT/ONzqd38HnbibkgDHqLEJN9UrxF9Jd3WUA1ey2Ke39Ag=="
namespace WordFrame
open CosetNTT
open S2795.Red.Gen (Plan)
noncomputable section
/- A common finite table for all possible first reads and all word
addresses, including those absent from the realized search. -/
proof_archive 3230 "jVY7b9xGEO7vV0x3XGBBw0KSQoAs2IoNGHFkBTLSCAKxRy5F3vG5y3vJdhEHCIyUAYKULtI4vyB90udH3C/JzOyS4kVSbOhBcnfe881DzWZGr+AbvYXDIzh/ZbSGv3+DV3mpTyfKXZ7VedVBUMAhPMsr+EIQ6QutUiiI9rROdP+cJBpP6xiCFVKf5CZe5t33qrACghhPSM/up1/gCZ7qGA6+/AovFu6CxE4A6VRR2JcprCBIlxXM4egRoMBF+FDOhQB8iotFeBCuVHF5zAptnOlkWeg7tB7CWaEq1vvdUpstBGPV60wbjTrNAhbklBeLJ+QDHtBjhZ+6iiHCHzx62i7zVWh0WkDkCKNEN2hhgjIyTSSzLV4AqKYptvCtLuvQ+0SUfIUBNTXkkOUjykzzh96oGMN9qrqwrJMI3ULNIuyMqmxUdI4HDWK1kf9BrSYlw/NqDvHICONU7T583Mh89+EPetvKOb21KAqyOZMtq7QuEvZXdaPzxOZlA3WF5u2d17NOIRZQJ+nq3esIPsGL3KLpuozqNLrS3dNCl8fIKu67mYuxSLQvy6UmAwlmxNGTRrqNbF3qKE/TEM3y0RsxzmXyWYzOCbOGC0R0qDcY72AvUXUVawhD0YuIMK49d6BdMiAJ7bYshbj0KKwb9L5FzDHUGHymbjysd+9/hGDtAdmNYC856msCnoXg2bKKu7yuQnwuDQJ2HVqDqIcjIA+gFbB7/5HNZ4mjqgw6fKcKPoUCvzaki0u3QB0qSQzWa0Apeo6JBjRhg0LbvspPdMG5fN3Cgwfemfbt0ANUQpdMtF/APcV5o2JGP/tHDQF5JuiaKhCUtlMU0Rj5rbM47/Sgk7Fa6M4B+Wzx+OTrMGWSyJJD/jZFzmAQzy1j9/OvEPzzOwxhkH0E2ALvPpv8sqG4utxw/N5AmFcYkrVcCGoyn5OGG0ZDgCtkJzeEOGTn9AR3xpkAnqkV+l+vtLEOJOQ8YYTSqCQ6p4YckxHjGo6V1RaPG4STNh1ak3cZ6UfTZUb63wzW8Dez/fWn7yV4dePpvfd7Dsm4rq7MY3PlLPI8jtwlL8QaxqLQGCZ0jFt1S2EIvI+tCOOsrq0WQHcKZtQdjx6x6vPlrNs22lWeS0xIikJqX0EvQvUiItvomIvNVR7LACb0VqYo3PfIwYLZHrsQgstUb+JMVVdo8jUGn1Er+hdXqgQ1qloIhsFyHT5kYAhs/LYzOUaBK8RTc8O9BRlisoZq/zW+upxZs0fqCIMmJItRzHV4IN7KJmwY5O570mW6NrocLKewE9x7Ic+HLAy+9di56f74u5CJnEklrTSU4Ss/DehmKpOpnE2lmko7lWbK9/TfDaVRh13LrPEtFptbEpYLztl/yHAuyPFfZunR85FzA+P67ogHPRW2vgSxo8CCEfclgYtLtyTCB4+DFKjdux9Y7q3kWHmFywQRvLuHYIoREG40Bewqg3VA3C2GDNeNrBF7cdBjt0fh0u3EjR+b1Wv0DAt/CqmpS7gt30nXfshkyzTF8Bz6PeRMm3KMXXdap0/yW5gIfN0ORUvzLJr1hDTZxgi7wR3GM9bJXr3wcOFtEd8JjLitiPHsc2HL6GpY6PoiQklcGdgX8fdifnk8Gm6Hw2jLSJqfQxKR4T2/FuEBhbaVWcudFxALWpVjqfOhABgYuDRRij+xEvTdot+0MGJ7K0GhK9oIPFz99GbBG4n2zGXRoT3i81oC2zX2kMi5SaMopKK+PndNF1fNvNJcfK08jtyh42ft/9elIpppTkOMJt+ETaDPxu1BNzC8I45HzLePzBFBMKxP/bqKYcXBgBEvOlqMhnX2071U+MJ1A4da3+Rf"
variable {l : Fin 4} (t : TreeN l)
proof_archive 3597 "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"
end
end WordFrame
structure Replay (ans : Opening) (adv : Adversary Sizes69) (Q : ℕ) (tail : ℝ≥0∞) : Prop where
  joint : Pr[fun r => first bothHidden r ∨ first unpublished r | expWith ans Q adv] ≤
    Q * ofQ pairs + Q * ofQ top
  seeds : Pr[first seedTail | expWith ans Q adv] ≤ ofQ reject + ofQ disclosure + tail
end Extra
section
variable {ans : Opening} {adv : Adversary Sizes69} {Q : ℕ} {tail : ℝ≥0∞}
variable (view : R1.ViewLaws ans) (guesses : GuessLaws) (replay : Extra.Replay ans adv Q tail)
include view guesses replay
proof_archive 1349 "rVTNjtMwEL73KeaGDShSEaeVFiRWRYgTbSX2sFpFbjKpvXXsYDvZVuIB4D2Q4MBT7KPskzBOst30By2ViJVE8Xzz42/mS5BoHZawrNH7C4nZyqcaU19pFdLZGM5GQNcnd1XUBtZw/maIhHUypvsVrazbuP/2E+5+w0JpjfnWvAf6CriuLlWQIIyHKYi8uYb77z/aVBCNmAXMPwtdI7ADLAe2W8y8Lmfjg1o4vDg9YO8BwIahklJUECGZjEk/vk6k0MU7kV9I4ZZI28mYJ74uKSewyTo4QZ6taUo7QSjN4ewcFhuKL0WDIF38no0Th8taC/fIfKQOGoW33dnQxwphSo5elRVYozdwRY4R93LnZKnI872dstZpZo0P1yACJd2mj9mlS6hQIoGRY0xNL6CXKzSw6KnbAM9axujDLHvS2oJ4D+WcgjoslCFqK2cXkwZNSEtr7AOtKci2WR0xhXI+dANGNrnmvC/jbXo0knWUm2LQekCyYcWy7Rl7wmPg4LDSYpPcWGVC3+/TvT1i7h+npW+6bZAosbcpMTagqgsTw3awS+vy906UmPggXPC8vbY0REZrU1idw3CWRnGSRRYi8bZI8QuwxQZE1nZhFHohU40qqIYkHJxaoT8uYjYPrs5W+wol/f6CmbXhQ2zOgaDI2h95hnky35hjsP8o739SYzYhidHjOfjaZScJMoqqZ4l6s+0XtZ797X+4o8xuFvjoDw=="
end
end ShrincsGolfCandidate.J8
