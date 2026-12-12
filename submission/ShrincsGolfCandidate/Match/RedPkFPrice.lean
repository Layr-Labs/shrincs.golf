import ShrincsGolfCandidate.Match.RedBillDet2
import ShrincsGolfCandidate.Match.UnsentBill2
import ShrincsGolfCandidate.Match.UnsentLeak4
import ShrincsGolfCandidate.Match.UnsentLeak5
import ShrincsGolfCandidate.Match.RedPkESite
import ShrincsGolfCandidate.Match.RedPkC
import ShrincsGolfCandidate.Match.BudCode

/-!
# Price of a call at a matched tree, and of the other calls (`PkFPrice.lean`)

Package F: B2, B4 and B5 of `BillLaw.lean`. Two given values are among the answers of an unpublished search with probability at most `(TIMES * mM)^2`, times the factor `fac`
for knowing whether the search succeeds (`two_hidden`). With `callA_inputs`, `msgA_inputs` and `topA_inputs` this bounds early calls and guesses of an offered pair.
A search that is known to fail has no chosen node and no word, so there only the guess counts.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkF

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red ShrincsGolfCandidate.S2769.Red.PkE
open ShrincsGolfCandidate.S2769.Security (cE HalfBad RootBad)
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel ShrincsGolfCandidate.Bgs4.Security.WaveD
open ShrincsGolfCandidate.S2795.Red (Gen.call Gen.price_hidden Gen.price_second Gen.call_snd_le Gen.Free Gen.prob_uniform card_range_mul_filter card_low_eq_le card_true
  card_filter_eq_le probEvent_uniform_toNat_le probEvent_uniform_skSeed_le probEvent_uniform_skPrf_le frac_red_fields decodeBy_spec)
open scoped ENNReal

/-! ### B1. Numbers -/

open _root_.ShrincsGolfCandidate.S2769.Red.Leak (mM_eq mW_eq merkle_sq wots_sq dead_sq)
theorem times_mM : (TIMES : ℝ≥0∞) * mM = fr (TIMES * (2 ^ 72 * (2 ^ 64 / HI_A + 1))) (2 ^ 256) := by
  rw [mM_eq]; unfold fr; rw [Nat.cast_mul TIMES, mul_div_assoc]
theorem nM_le : nM ≤ TIMES * mM := by
  rw [times_mM]; unfold nM; rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)
theorem nC_le : nC ≤ nM := by
  unfold nC nM; rw [fr_add (by norm_num) (by norm_num), fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)
theorem nM2_le : nM + nM ≤ TIMES * mM := by
  rw [times_mM]; unfold nM; repeat rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)
theorem mG_of {a b : ℝ≥0∞} (ha : a ≤ nM + nM) (hb : b ≤ nM + nM) : a * b ≤ mG := mul_le_mul' (ha.trans nM2_le) (hb.trans nM2_le)
/-- A half-known owner root: one chain end and a Merkle node. -/
theorem half_room : nC + mM ≤ cE + cE / 2 := by
  have e : cE / 2 = fr (2 ^ 59 + 135) (135 * 2 ^ 180) := by
    rw [cE_eq]; unfold fr
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← ENNReal.mul_inv (.inr (by norm_num)) (.inr (by norm_num))]
    congr 2; norm_num
  rw [e, cE_eq, mM_eq]; unfold nC
  rw [fr_add (by norm_num) (by positivity), fr_add (by norm_num) (by norm_num), fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)
theorem root_room : fr 1 (2 ^ 128) ≤ cE := le_self_add.trans seed_guard

/-! ### Masses -/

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

/-- A given word for a given carry. -/
theorem mass_mW {l : Nat} (hl : l < 4) (c : Nat) (ds : List Nat) : Pr[fun y : BitVec 256 => decodeHWotsTarget l c y = some ds | ($ᵗ BitVec 256)] ≤ mW := by
  classical
  by_cases hc : c < htCarryT l
  · have h := Bud.card_target hl hc fun x => x = ds
    have h1 : ((Finset.range (N_HTX l)).filter fun r => unrankWots l r = ds).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha; obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
      exact Bud.unrankWots_inj hl (Finset.mem_range.1 a1) (Finset.mem_range.1 b1) (a2.trans b2.symm)
    have h2 : Nat.card {u : BitVec 256 // decodeHWotsTarget l c u = some ds} ≤ K_HIT_144 * 2 ^ 112 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have e : (Finset.univ.filter fun u : BitVec 256 => decodeHWotsTarget l c u = some ds) =
          Finset.univ.filter fun u : BitVec 256 => ∃ v, decodeHWotsTarget l c u = some v ∧ v = ds := by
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
    · obtain ⟨h1, h2, -⟩ := (Bud.target_iff l c y ds).1 h
      rw [← h2]; refine Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => ?_)
      rw [h0] at h1; simp at h1

/-! ### B2. Two values of a hidden search -/

theorem union_one {Ω : Type} (m : ProbComp Ω) {n : Nat} (P : Fin n → Ω → Prop) {a : ℝ≥0∞} (h : ∀ i, Pr[P i | m] ≤ a) : Pr[fun w => ∃ i, P i w | m] ≤ n * a := by
  refine ((probEvent_mono fun w _ hw => ?_).trans (Bgs4.Ext2899.R97.probEvent_exists_range_le' m (fun k w => ∃ hk : k < n, P ⟨k, hk⟩ w) n)).trans ?_
  · obtain ⟨i, hi⟩ := hw; exact ⟨i.val, i.isLt, i.isLt, hi⟩
  · refine (Finset.sum_le_card_nsmul _ _ a fun k hk => ?_).trans (by rw [Finset.card_range, nsmul_eq_mul])
    exact (probEvent_mono fun w _ hw => hw.2).trans (h ⟨k, Finset.mem_range.1 hk⟩)

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

/-- Two values of a uniform stream. -/
theorem two_unif (a b : Node) : Pr[fun f : Strm => TwoIn f a b | $ᵗ Strm] ≤ mG := by
  have h : Pr[fun f : Strm => TwoIn f a b | $ᵗ Strm] ≤ TIMES * (TIMES * (mM * mM)) := by
    refine union_one _ _ fun i => union_one _ _ fun j => ?_
    by_cases hij : i = j
    · rw [probEvent_eq_zero_iff.2 fun w _ h => h.1 hij]; exact bot_le
    · exact (probEvent_mono fun w _ h => h.2).trans (answers_unif hij (A := fun x => merkleNodeOf x = a) (B := fun x => merkleNodeOf x = b) (mass_mM a) (mass_mM b))
  refine h.trans (le_of_eq ?_)
  unfold mG; ring
/-- `Law0` of `div_fix`: layer 0 of `Leak.alive` and `Leak.dead` (`UnsentLeak5.lean`). -/
theorem law0 : Law0 := fun w _ => ⟨Leak.alive_all w, Leak.dead_all w⟩
theorem two_hidden {t : STree} (ht : ¬ Pub sd sw t) (a b : Node) : Pr[fun w => TwoIn (w.sr t) a b | rem sd sw w0] ≤ fac w0 t * mG :=
  (cond_le ht fun f => TwoIn f a b).trans ((div_fix law0 w0 t _).trans (mul_le_mul_right (two_unif a b) _))

/-- B2. -/
theorem pair_hidden {t : STree} (ht : ¬ Pub sd sw t) (p : Node × Node) : Pr[fun w => topA (w.sr t) t = some p | rem sd sw w0] ≤ fac w0 t * mG :=
  (probEvent_mono fun _ _ h => topA_inputs h).trans (two_hidden ht p.1 p.2)

theorem siteMass_le (s : Site) : siteMass s ≤ nM + nM := by
  cases s with
  | bgsGuard _ _ _ st => simp only [siteMass]; split_ifs; exacts [(n1_le.trans nC_le).trans le_self_add, nC_le.trans le_self_add]
  | bgsMerge | bgsEdge | bgsNode | htF => exact nC_le.trans le_self_add
  | htLeaf => simp only [siteMass]; split_ifs; exacts [nL_le, le_self_add]
theorem sites_guess {s s' : Site} (ps : s.shared = false) (ps' : s'.shared = false)
    (hne : s ≠ s') (h1 : ¬ Disclosed sd sw (.inr s)) (h2 : ¬ Disclosed sd sw (.inr s')) (a b : Node) :
    Pr[fun w => labelNode w.vals (.inr s) = a ∧ labelNode w.vals (.inr s') = b | rem sd sw w0] ≤ mG := by
  simp only [label_plain _ ps, label_plain _ ps']
  exact (sites_hidden_plain sd sw w0 ps ps' hne h1 h2 (A := fun x => siteRed s x = a) (B := fun x => siteRed s' x = b) (mass_site s a) (mass_site s' b)).trans (mG_of (siteMass_le s) (siteMass_le s'))

/-- The two values below a nonce node, if both are hidden. -/
theorem low_guess {t : STree} {k i : Nat} {u : Label × Label} (hu : t.inputs k i = some u) (h1 : ¬ Disclosed sd sw u.1) (h2 : ¬ Disclosed sd sw u.2) (a b : Node) :
    Pr[fun w => labelNode w.vals u.1 = a ∧ labelNode w.vals u.2 = b | rem sd sw w0] ≤ mG := by
  rcases inputs_cases hu with ⟨l, tree, -, x, y, -, hne, rfl⟩ | ⟨pos, -, o, rfl⟩
  · exact sites_guess rfl rfl (fun e => hne (eq_of_heq (Site.htLeaf.inj e).2.2)) h1 h2 a b
  · exact sites_guess rfl rfl (fun e => by have := (Site.bgsEdge.inj e).2.2.2.2; simp at this) h1 h2 a b

/-- B2. -/
theorem early_hidden (hc : SignedConsistent sd sw) {c : NodeCall} (hk : c.Ok) (ht : ¬ Pub sd sw c.t) : Pr[EarlyNode sd sw c | rem sd sw w0] ≤ fac w0 c.t * mG := by
  rcases hu : c.t.inputs c.k c.i with _ | u
  · refine (probEvent_mono fun w _ h => ?_).trans (two_hidden ht c.a c.b)
    rcases callA_inputs hk h.2 with ⟨u, hu', -⟩ | ⟨-, h⟩
    · rw [hu] at hu'; cases hu'
    · exact h
  · obtain ⟨h1, h2⟩ := PkE.low_hidden hc ht hu
    refine (probEvent_mono fun w _ h => ?_).trans ((low_guess hu h1 h2 c.a c.b).trans (le_mul_of_one_le_left' (one_le_fac w0 c.t)))
    rcases callA_inputs hk h.2 with ⟨u', hu', h⟩ | ⟨hu', -⟩
    · rw [hu] at hu'; obtain rfl := Option.some.inj hu'; exact h
    · rw [hu] at hu'; cases hu'

/-- The message calls of a search; rejected pairs count too. -/
theorem msg_hidden (hc : SignedConsistent sd sw) (f : WotsLeaf) {n : Nat} (hn : n < 2 ^ 24) (p : Node × Node) :
    Pr[EarlyMsg sw f (wotsQuery f n p.1 p.2) p | rem sd sw w0] ≤ fac w0 f.sub * mG := by
  by_cases h0 : sw f = none
  · have hp : ¬ Pub sd sw f.sub := fun h => by have := (PkE.pub_sub hc f).1 h; rw [h0] at this; cases this
    refine (probEvent_mono fun w _ h => ?_).trans (two_hidden hp p.1 p.2)
    exact msgA_inputs hn h.2
  · rw [probEvent_eq_zero_iff.2 fun w _ h => h0 h.1]; exact bot_le

/-! ### A hit in a hidden search -/

/-- `Seen.al` holds on every sample. -/
theorem fix_rem (t : STree) : Pr[fun w => ¬ Fix w0 t (w.sr t) | rem sd sw w0] = 0 := by
  unfold rem
  rw [S2795.Red.Gen.prob_unif]
  have : IsEmpty {w // Seen sd sw w0 w ∧ ¬ Fix w0 t (w.sr t)} := ⟨fun x => x.2.2 (fix_seen x.2.1)⟩
  rw [Nat.card_of_isEmpty, Nat.cast_zero, ENNReal.zero_div]

/-- **Guess or hit at a search.** Only a search that succeeds has something to hit. -/
theorem guess_hit (t : STree) {G : Plant → Prop} {T : BitVec 256 → Plant → Prop} {m : ℝ≥0∞} (hm : m + 2 * mG ≤ cE) (hG : Pr[G | rem sd sw w0] ≤ fac w0 t * mG)
    (hT : ∀ w, Pr[fun y => T y w | ($ᵗ BitVec 256)] ≤ m) (hd : ∀ y w, t.up.isSome → T y w → (pairA (w.sr t) t).isSome) :
    Pr[fun x : BitVec 256 × Plant => G x.2 ∨ T x.1 x.2 | Gen.call (BitVec 256) (rem sd sw w0)] ≤ cE := by
  by_cases h : t.up.isSome ∧ ¬ (pairA (w0.sr t) t).isSome
  · have hf : fac w0 t = 2 ^ 60 := by unfold fac; rw [if_neg (Option.isSome_iff_ne_none.1 h.1), if_neg h.2]
    rw [hf] at hG
    have hG' : Pr[fun w => G w ∨ ¬ Fix w0 t (w.sr t) | rem sd sw w0] ≤ 2 ^ 60 * mG := (probEvent_or_le _ _ _).trans (by rw [fix_rem, add_zero]; exact hG)
    refine (probEvent_mono fun x _ hx => ?_).trans ((Gen.call_snd_le (Y := BitVec 256) _ hG').trans dead_sq)
    rcases hx with hx | hx
    · exact .inl hx
    · exact .inr fun hF => h.2 (by rw [← hF h.1]; exact hd _ _ h.1 hx)
  · have hf : fac w0 t ≤ 2 := by
      unfold fac
      split_ifs with h1 h2
      exacts [one_le_two, le_rfl, absurd ⟨Option.isSome_iff_ne_none.2 h1, h2⟩ h]
    refine (Gen.price_hidden (rem sd sw w0) (hG.trans (mul_le_mul_left hf _)) hT).trans ?_
    rw [add_comm]; exact hm

/-! ### B4. Calls at matched trees -/

theorem hit_le (c : NodeCall) (w : Plant) : Pr[fun y => HitNode c y w | ($ᵗ BitVec 256)] ≤ mM := by
  rcases hx : chosenA (w.sr c.t) c.t c.k c.i with _ | x
  · rw [probEvent_eq_zero_iff.2 fun y _ h => by obtain ⟨_, h, _⟩ := h; rw [hx] at h; cases h]; exact bot_le
  · refine (probEvent_mono fun y _ h => ?_).trans (mass_mM x.val)
    obtain ⟨x', h, e⟩ := h
    rw [hx] at h; rwa [Option.some.inj h]

/-- B4. **Calls at matched trees.** -/
theorem node_price (raw : CtrTab) (hk : SkipOk sw) (hc : SignedConsistent sd sw) {q : Query} (h : (nodeFrame q).isSome) :
    price raw sd sw w0 q + repCost q ≤ cE + cE * surcharge sd := by
  have hf : frame q = none := by
    rcases hf : frame q with _ | a
    · rfl
    · have := ((PkACD.frames_apart q).1 (by rw [hf]; rfl)).1; rw [this] at h; cases h
  rw [PkACD.repCost_zero hf (PkACD.leafFrame_of_node h), add_zero]
  obtain ⟨c, hn⟩ := Option.isSome_iff_exists.1 h
  have hok : c.Ok := (decodeBy_spec hn).1
  unfold price queryBad; rw [hf, hn]
  have key : ∀ {a : ℝ≥0∞}, Pr[EarlyNode sd sw c | rem sd sw w0] ≤ a →
      Pr[fun x : BitVec 256 × Plant => EarlyNode sd sw c x.2 ∨ HitNode c x.1 x.2 | Gen.call (BitVec 256) (rem sd sw w0)] ≤ a + mM := fun ha =>
    Gen.price_hidden (rem sd sw w0) ha (hit_le c)
  have small : Pr[EarlyNode sd sw c | rem sd sw w0] ≤ mG →
      Pr[fun x : BitVec 256 × Plant => EarlyNode sd sw c x.2 ∨ HitNode c x.1 x.2 | Gen.call (BitVec 256) (rem sd sw w0)] ≤ cE + cE * surcharge sd := fun ha =>
    (key ha).trans ((add_comm _ _).trans_le (((add_le_add le_rfl (le_mul_of_one_le_left' one_le_two)).trans merkle_sq).trans le_self_add))
  by_cases ht : Pub sd sw c.t
  swap
  · refine (guess_hit c.t (G := EarlyNode sd sw c) (T := HitNode c) merkle_sq (early_hidden hc hok ht) (hit_le c) fun y w _ ⟨x, hx, _⟩ => ?_).trans le_self_add
    obtain ⟨p, hp, -⟩ := Option.bind_eq_some_iff.1 hx
    rw [hp]; rfl
  by_cases hl : LowOpen sd sw c.t c.k c.i
  · refine small ?_
    rw [probEvent_eq_zero_iff.2 fun w _ h => h.1 ⟨ht, hl⟩]; exact bot_le
  unfold LowOpen at hl
  push Not at hl
  obtain ⟨u, hu, hl⟩ := hl
  have hin : ∀ w, EarlyNode sd sw c w → labelNode w.vals u.1 = c.a ∧ labelNode w.vals u.2 = c.b := fun w h => by
    rcases callA_inputs hok h.2 with ⟨u', hu', h⟩ | ⟨hu', -⟩
    · rw [hu] at hu'; obtain rfl := Option.some.inj hu'; exact h
    · rw [hu] at hu'; cases hu'
  by_cases h1 : Disclosed sd sw u.1 ↔ Disclosed sd sw u.2
  · have h2 : ¬ Disclosed sd sw u.1 := fun a => hl a (h1.1 a)
    exact small ((probEvent_mono fun w _ h => hin w h).trans (low_guess hu h2 (fun a => h2 (h1.2 a)) c.a c.b))
  have hH := PkE.low_half hc hu h1
  have hs : cE + cE / 2 ≤ cE + cE * surcharge sd := by
    refine add_le_add le_rfl ?_
    unfold surcharge; rw [if_pos hH, mul_add, mul_one_div]; exact le_self_add
  refine (key (a := nC) ?_).trans (half_room.trans hs)
  rcases inputs_cases hu with ⟨l, tree, -, x, y, e, -, rfl⟩ | ⟨pos, -, o, rfl⟩
  · refine absurd ?_ h1
    rw [disclosed_htLeaf, disclosed_htLeaf]; unfold LeafK; rw [e]
  · by_cases h2 : Disclosed sd sw (topEdge pos 0 o 0)
    · exact (probEvent_mono fun w _ h => (hin w h).2).trans (label_hidden hk (hl h2) c.b)
    · exact (probEvent_mono fun w _ h => (hin w h).1).trans (label_hidden hk h2 c.a)

/-! ### B5. Other calls -/

theorem key_hidden {A : SecretKey → Prop} {a : ℝ≥0∞} (hA : Pr[A | ($ᵗ BitVec 256)] ≤ a) : Pr[fun w => A w.key | rem sd sw w0] ≤ a := by
  have F : Gen.Free (U := BitVec 256) (Seen sd sw w0) (fun w => w.key) fun w u => { w with key := u } :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ h => ⟨h.gs, h.fe, h.av, h.merge, h.sr, h.rt, h.al, h.mid⟩⟩
  exact F.prob_le _ hA

/-- **Message hash**: a pair that the search below an unsigned leaf offers is guessed, or the answer gives the signer's word and carry. -/
theorem wots_price (raw : CtrTab) (hc : SignedConsistent sd sw) (f : WotsLeaf) {n : Nat} (hn : n < 2 ^ 24) (lt rt : Node) :
    Pr[fun x : BitVec 256 × Plant => EarlyMsg sw f (wotsQuery f n lt rt) (lt, rt) x.2 ∨
      ∃ ds, (wordsOf x.2.sr raw).words f = some ds ∧ decodeHWotsTarget f.l.val (auth0CarryOf x.2.vals f) x.1 = some ds | Gen.call (BitVec 256) (rem sd sw w0)] ≤ cE := by
  refine guess_hit f.sub (G := EarlyMsg sw f (wotsQuery f n lt rt) (lt, rt))
    (T := fun y w => ∃ ds, (wordsOf w.sr raw).words f = some ds ∧ decodeHWotsTarget f.l.val (auth0CarryOf w.vals f) y = some ds) wots_sq (msg_hidden hc f hn (lt, rt)) (fun w => ?_) ?_
  · rcases ht : (wordsOf w.sr raw).words f with _ | ds
    · rw [probEvent_eq_zero_iff.2 fun y _ h => by obtain ⟨_, h, _⟩ := h; cases h]; exact bot_le
    · refine (probEvent_mono fun y _ h => ?_).trans (mass_mW f.l.isLt (auth0CarryOf w.vals f) ds)
      obtain ⟨ds', e, h⟩ := h; rwa [Option.some.inj e]
  · rintro y w - ⟨ds, h, -⟩
    rw [pairA_some (sub_up f), ← wordU_isSome]
    unfold CWords.words wordsOf at h
    rw [Option.map_map] at h
    obtain ⟨_, h, -⟩ := Option.map_eq_some_iff.1 h
    rw [h]; rfl

/-- B5. Counter hash, public root, keys, and calls that mean nothing. -/
theorem other_price (raw : CtrTab) (_hk : SkipOk sw) (hc : SignedConsistent sd sw) {q : Query} (h : frame q = none) (h' : nodeFrame q = none) :
    price raw sd sw w0 q + repCost q ≤ cE := by
  rcases hl : leafFrame q with _ | ⟨m, x⟩
  swap
  · obtain ⟨-, -, n3, n4, n5, n6⟩ := PkACD.leafFrame_apart hl
    unfold price queryBad repCost; rw [h, h', n3, n5, n6, n4, hl]; dsimp only
    refine (add_le_add (Gen.call_snd_le (Y := BitVec 256) _ (Q := fun w : Plant => ¬ InOpen sd sw m.site ∧ x = w.mid m) ?_) le_rfl).trans rep_room2
    by_cases ho : InOpen sd sw m.site
    · rw [probEvent_eq_zero_iff.2 fun w _ h => h.1 ho]; exact bot_le
    · exact (probEvent_mono fun w _ h => h.2.symm).trans (mid_hidden ho (A := fun z => z = x) (S2795.Red.probEvent_uniform_eq256_le x))
  rw [PkACD.repCost_zero h hl, add_zero]
  unfold price queryBad; rw [h, h']
  dsimp only
  rcases rootFrame q with _ | p
  swap; · exact (probEvent_eq_zero_iff.2 fun _ _ h => h).trans_le bot_le
  rcases prfAny q with _ | ⟨k, _⟩
  swap; · exact Gen.call_snd_le (Y := BitVec 256) _ (Q := fun w : Plant => skSeedOf w.key = k) (key_hidden (A := fun z => skSeedOf z = k) ((probEvent_uniform_skSeed_le k).trans root_room))
  rcases S2795.Red.prfMsgFrame q with _ | ⟨k, _⟩
  swap; · exact Gen.call_snd_le (Y := BitVec 256) _ (Q := fun w : Plant => skPrfOf w.key = k) (key_hidden (A := fun z => skPrfOf z = k) ((probEvent_uniform_skPrf_le k).trans root_room))
  rcases hw : wotsFrame q with _ | ⟨f, n, lt, rt⟩
  · rw [hl]; exact (probEvent_eq_zero_iff.2 fun _ _ h => h).trans_le bot_le
  · obtain ⟨hn, rfl⟩ := decodeBy_spec hw
    exact wots_price raw hc f hn lt rt

/-- **The price of one hash call**, from B3, B4 and B5. -/
theorem query_price (raw : CtrTab) (hk : SkipOk sw) (hc : SignedConsistent sd sw) (w0 : Plant) (q : Query) :
    price raw sd sw w0 q + repCost q ≤ cE + cE * surcharge sd := by
  rcases hf : frame q with _ | a
  · rcases hn : nodeFrame q with _ | c
    · exact (other_price raw hk hc hf hn).trans le_self_add
    · exact node_price raw hk hc (by rw [hn]; rfl)
  · exact PkE.site_price raw hk hc (by rw [hf]; rfl)

end ShrincsGolfCandidate.S2769.Red.PkF

namespace ShrincsGolfCandidate.S2769.Red

open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

export PkE (mergeNodeOf_mass)

theorem raw_site_spec (g : MergeGroup) (j : Fin 8) (hj : 3 ≤ j.val) :
    (g.site j).virtual = false ∧ siteRed (g.site j) = mergeNodeOf :=
  ⟨by rw [g.virtual_site, decide_eq_false (Nat.not_lt.mpr hj)], if_pos (g.shared_site j)⟩

/-- A fresh physical lane has the modular reduction, even if its answer is also
used to synthesize another label. -/
theorem raw_site_mass (g : MergeGroup) (j : Fin 8) (hj : 3 ≤ j.val) (x : Node) :
    Pr[fun y : BitVec 256 => siteRed (g.site j) y = x | $ᵗ BitVec 256] ≤ PkE.nC := by
  rw [(raw_site_spec g j hj).2]
  exact PkE.mergeNodeOf_mass x

/-- The guess price is separate from the mass of a fresh raw output. -/
theorem raw_site_price {sd : List GoodDigest} {sw : Words} {w0 : Plant}
    (g : MergeGroup) (j : Fin 8) (hj : 3 ≤ j.val) (xs : List Node) {a : ℝ≥0∞}
    (ha : Pr[fun w => HiddenMatch w.vals sd sw (g.site j) xs | rem sd sw w0] ≤ a) :
    PkE.sitePrice sd sw w0 (g.site j) xs ≤ a + PkE.nC := by
  refine S2795.Red.Gen.price_hidden (rem sd sw w0)
    (G := fun w => HiddenMatch w.vals sd sw (g.site j) xs)
    (T := fun y w => (g.site j).dbl = false ∧ siteRed (g.site j) y = labelNode w.vals (.inr (g.site j))) ha ?_
  intro w
  exact (probEvent_mono fun _ _ h => h.2).trans (raw_site_mass g j hj _)

end ShrincsGolfCandidate.S2769.Red
