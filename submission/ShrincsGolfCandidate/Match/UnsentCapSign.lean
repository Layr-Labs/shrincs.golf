import ShrincsGolfCandidate.Match.UnsentCapTab
import ShrincsGolfCandidate.Match.UnsentSign

/-!
# When the signer fails (`UnsentCapSign.lean`)

`RedBudFSign.lean` with three counters that are not sent. `eval_sign`: on the planted hash, if the top tree and the few-time tops succeed, the signer succeeds as `signRun` does, which
reads only the words of the leaves and the message digests. `run_link`: `signRun` fails only without a good digest, or after 26 failed leaves.
-/

namespace ShrincsGolfCandidate.S2769.CapU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Wire
open scoped BigOperators ENNReal

open ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Red.SignU (failAt failAt_some failAt_none topOf carry_top planted_hMsg planted_msg)
open ShrincsGolfCandidate.S2795.Red (searchV)
open ShrincsGolfCandidate.S2795.BudF (Good Skip good_not_skip Miss EB)

attribute [local instance 10] Classical.propDecidable

theorem searchV_none {β : Type} (ans : Nat → BitVec 256) (dec : BitVec 256 → Option β) (ok : β → Bool) : ∀ fuel ctr k,
    searchV dec ok ans fuel ctr k = none ↔ Miss dec ok k ((List.range' ctr fuel).map ans)
  | 0, _, _ => ⟨fun _ => .inl fun u hu => absurd hu List.not_mem_nil, fun _ => rfl⟩
  | fuel + 1, ctr, k => by
    unfold Miss
    rw [List.range'_succ, List.map_cons, List.forall_mem_cons, searchV.eq_def]
    dsimp only
    rcases hd : dec (ans ctr) with _ | v
    · have n1 : ¬ Good dec ok (ans ctr) := by rintro ⟨v, e, _⟩; rw [hd] at e; cases e
      have n2 : ¬ Skip dec ok (ans ctr) := by rintro ⟨v, e, _⟩; rw [hd] at e; cases e
      refine (searchV_none ans dec ok fuel (ctr + 1) k).trans (or_congr (and_iff_right n1).symm ?_)
      cases k
      · exact ⟨fun x => .inr ⟨n1, n2, x⟩, fun x => x.elim (fun y => absurd y n2) fun y => y.2.2⟩
      · exact ⟨fun x => .inr ⟨n1, n2, x⟩, fun x => x.elim (fun y => absurd y.1 n2) fun y => y.2.2⟩
    · dsimp only
      by_cases hv : ok v = true
      · have g : Good dec ok (ans ctr) := ⟨v, hd, hv⟩
        rw [if_pos hv]
        refine ⟨fun e => (by cases e), fun e => e.elim (fun x => absurd g x.1) fun x => ?_⟩
        cases k
        · exact x.elim (fun y => absurd y (good_not_skip g)) fun y => absurd g y.1
        · exact x.elim (fun y => absurd y.1 (good_not_skip g)) fun y => absurd g y.1
      · have y : Skip dec ok (ans ctr) := ⟨v, hd, hv⟩
        have n1 : ¬ Good dec ok (ans ctr) := fun g => good_not_skip g y
        rw [if_neg hv]
        rcases k with _ | k
        · exact ⟨fun _ => .inr (.inl y), fun _ => rfl⟩
        · refine (searchV_none ans dec ok fuel (ctr + 1) k).trans ⟨fun x => ?_, fun x => ?_⟩
          · rcases x with x | x
            · exact .inl ⟨n1, x⟩
            · exact .inr (.inl ⟨y, x⟩)
          · rcases x with x | x
            · exact .inl x.2
            · exact x.elim (fun z => .inr z.2) fun z => absurd y z.2.1

/-! ### The run -/

/-- Does the signer find a signature? `D i` is the digest of trial `i`. -/
def signRun (D : Nat → Option GoodDigest) (W : CWords) : Nat → Nat → Nat → List Nat → List (Nat × Nat) → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, trial, rej, bad3, bad2 =>
    match D trial with
    | none => signRun D W fuel (trial + 1) rej bad3 bad2
    | some gd =>
      if bad3.contains gd.pos.lf3.val || bad2.contains (gd.pos.lf3.val, gd.pos.lf2.val) then signRun D W fuel (trial + 1) rej bad3 bad2
      else match failAt W gd.pos with
        | none => true
        | some l => if rej + 1 > REJ_CAP then false
          else signRun D W fuel (trial + 1) (rej + 1) (if l.val = 3 then gd.pos.lf3.val :: bad3 else bad3)
            (if l.val = 2 then (gd.pos.lf3.val, gd.pos.lf2.val) :: bad2 else bad2)

theorem leaf_two {p q : HTPos} (e : wotsLeafAt 2 p = wotsLeafAt 2 q) : (p.lf3.val, p.lf2.val) = (q.lf3.val, q.lf2.val) := by
  have h := congrArg WotsLeaf.below e
  rw [below_wotsLeafAt, below_wotsLeafAt] at h
  have := HTPos.lt p; have := HTPos.lt q
  simp only [HTPos.nat, show ((2 : Fin 4).val) = 2 from rfl, htBitOffset] at h
  exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
theorem leaf_three {p q : HTPos} (e : wotsLeafAt 3 p = wotsLeafAt 3 q) : p.lf3.val = q.lf3.val := by
  have h := congrArg WotsLeaf.below e
  rw [below_wotsLeafAt, below_wotsLeafAt] at h
  have := HTPos.lt p; have := HTPos.lt q
  simp only [HTPos.nat, show ((3 : Fin 4).val) = 3 from rfl, htBitOffset] at h
  omega
theorem leaf_congr {p q : HTPos} {l : Fin 4} (h : p.nat / 2 ^ htBitOffset l.val = q.nat / 2 ^ htBitOffset l.val) : wotsLeafAt l p = wotsLeafAt l q :=
  key_inj (by rw [key_at, key_at]; exact Prod.ext rfl h)
theorem wotsLeafAt_three_congr {p q : HTPos} (h : p.lf3.val = q.lf3.val) : wotsLeafAt 3 p = wotsLeafAt 3 q := leaf_congr (by
  have := HTPos.lt p; have := HTPos.lt q
  simp only [HTPos.nat, show ((3 : Fin 4).val) = 3 from rfl, htBitOffset]; omega)
theorem wotsLeafAt_two_congr {p q : HTPos} (h : p.lf3.val = q.lf3.val) (h2 : p.lf2.val = q.lf2.val) : wotsLeafAt 2 p = wotsLeafAt 2 q := leaf_congr (by
  have := HTPos.lt p; have := HTPos.lt q
  simp only [HTPos.nat, show ((2 : Fin 4).val) = 2 from rfl, htBitOffset]; omega)

section
variable (dec : BitVec 256 → Option GoodDigest) (a : Nat → BitVec 256) (W : CWords)

/-- Digest whose four leaves find a word; digest behind leaf `w`. -/
def GoodU (u : BitVec 256) : Prop := ∃ gd, dec u = some gd ∧ ∀ l, ¬ W (wotsLeafAt l gd.pos) = none
def HitU (w : WotsLeaf) (u : BitVec 256) : Prop := ∃ gd, dec u = some gd ∧ wotsLeafAt w.l gd.pos = w

/-- The lists of failed leaves are right and hold the leaves `S` of layers 2 and 3. -/
structure MemoOk (S : Finset WotsLeaf) (bad3 : List Nat) (bad2 : List (Nat × Nat)) : Prop where
  s3 : ∀ p : HTPos, p.lf3.val ∈ bad3 → W (wotsLeafAt 3 p) = none
  s2 : ∀ p : HTPos, (p.lf3.val, p.lf2.val) ∈ bad2 → W (wotsLeafAt 2 p) = none
  m3 : ∀ p : HTPos, wotsLeafAt 3 p ∈ S → p.lf3.val ∈ bad3
  m2 : ∀ p : HTPos, wotsLeafAt 2 p ∈ S → (p.lf3.val, p.lf2.val) ∈ bad2

variable {W}

theorem MemoOk.insert {S : Finset WotsLeaf} {bad3 : List Nat} {bad2 : List (Nat × Nat)} (M : MemoOk W S bad3 bad2) {q : HTPos} {l : Fin 4}
    (hl : W (wotsLeafAt l q) = none) : MemoOk W (insert (wotsLeafAt l q) S) (if l.val = 3 then q.lf3.val :: bad3 else bad3)
      (if l.val = 2 then (q.lf3.val, q.lf2.val) :: bad2 else bad2) where
  s3 p hp := by
    split_ifs at hp with h3
    · rcases List.mem_cons.1 hp with hp | hp
      · obtain rfl : l = 3 := Fin.ext h3
        rw [wotsLeafAt_three_congr hp]; exact hl
      · exact M.s3 p hp
    · exact M.s3 p hp
  s2 p hp := by
    split_ifs at hp with h2
    · rcases List.mem_cons.1 hp with hp | hp
      · obtain rfl : l = 2 := Fin.ext h2
        rw [wotsLeafAt_two_congr (congrArg Prod.fst hp) (congrArg Prod.snd hp)]; exact hl
      · exact M.s2 p hp
    · exact M.s2 p hp
  m3 p hp := by
    rcases Finset.mem_insert.1 hp with e | hp
    · obtain rfl : 3 = l := congrArg WotsLeaf.l e
      rw [if_pos (show ((3 : Fin 4).val) = 3 from rfl), leaf_three e]; exact List.mem_cons_self
    · split_ifs
      · exact List.mem_cons_of_mem _ (M.m3 p hp)
      · exact M.m3 p hp
  m2 p hp := by
    rcases Finset.mem_insert.1 hp with e | hp
    · obtain rfl : 2 = l := congrArg WotsLeaf.l e
      rw [if_pos (show ((2 : Fin 4).val) = 2 from rfl), leaf_two e]; exact List.mem_cons_self
    · split_ifs
      · exact List.mem_cons_of_mem _ (M.m2 p hp)
      · exact M.m2 p hp

/-- **The signer fails only** if no trial gives a good digest, or after 26 failed leaves before the first good one. -/
theorem run_link : ∀ fuel trial rej bad3 bad2 (S : Finset WotsLeaf), rej ≤ REJ_CAP → MemoOk W S bad3 bad2 →
    signRun (fun i => dec (a i)) W fuel trial rej bad3 bad2 = false → (∀ u ∈ (List.range' trial fuel).map a, ¬ GoodU dec W u) ∨
    ∃ β : List WotsLeaf, β.length = 26 - rej ∧ Valid S β ∧ (∀ w ∈ β, W w = none) ∧
      EB (GoodU dec W) (β.map (HitU dec)) ((List.range' trial fuel).map a)
  | 0, _, _, _, _, _, _, _, _ => .inl fun u hu => absurd hu List.not_mem_nil
  | fuel + 1, trial, rej, bad3, bad2, S, hr, M, h => by
    rw [signRun] at h
    rw [List.range'_succ, List.map_cons, List.forall_mem_cons]
    -- a trial that is passed over
    have pass : ¬ GoodU dec W (a trial) → signRun (fun i => dec (a i)) W fuel (trial + 1) rej bad3 bad2 = false →
        (¬ GoodU dec W (a trial) ∧ ∀ u ∈ (List.range' (trial + 1) fuel).map a, ¬ GoodU dec W u) ∨
        ∃ β : List WotsLeaf, β.length = 26 - rej ∧ Valid S β ∧ (∀ w ∈ β, W w = none) ∧
          EB (GoodU dec W) (β.map (HitU dec)) (a trial :: (List.range' (trial + 1) fuel).map a) := fun hn h => by
      refine (run_link fuel (trial + 1) rej bad3 bad2 S hr M h).imp (fun x => ⟨hn, x⟩) fun ⟨β, h1, h2, h3, h4⟩ => ⟨β, h1, h2, h3, ?_⟩
      rcases β with _ | ⟨b, β⟩
      · trivial
      · exact .inr ⟨hn, h4⟩
    rcases hd : dec (a trial) with _ | gd
    · rw [hd] at h; exact pass (by rintro ⟨gd, e, -⟩; rw [hd] at e; cases e) h
    rw [hd] at h
    have bad : ∀ l, W (wotsLeafAt l gd.pos) = none → ¬ GoodU dec W (a trial) := fun l hl => by
      rintro ⟨gd', e', n⟩; rw [hd] at e'; cases e'; exact n l hl
    dsimp only at h
    by_cases hc : (bad3.contains gd.pos.lf3.val || bad2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
    · rw [if_pos hc] at h
      refine pass ?_ h
      rcases Bool.or_eq_true_iff.1 hc with hc | hc
      · exact bad 3 (M.s3 _ (List.contains_iff_mem.1 hc))
      · exact bad 2 (M.s2 _ (List.contains_iff_mem.1 hc))
    rw [if_neg hc] at h
    rcases hf : failAt W gd.pos with _ | l
    · rw [hf] at h; cases h
    rw [hf] at h
    dsimp only at h
    have hl := failAt_some hf
    have hnew : wotsLeafAt l gd.pos ∈ S → (wotsLeafAt l gd.pos).l.val < 2 := fun hm => by
      by_contra h2
      have : l.val = 2 ∨ l.val = 3 := by have := l.isLt; change ¬ l.val < 2 at h2; omega
      rcases this with h | h
      · obtain rfl : l = 2 := Fin.ext h
        exact hc (Bool.or_eq_true_iff.2 (.inr (List.contains_iff_mem.2 (M.m2 _ hm))))
      · obtain rfl : l = 3 := Fin.ext h
        exact hc (Bool.or_eq_true_iff.2 (.inl (List.contains_iff_mem.2 (M.m3 _ hm))))
    have hhit : HitU dec (wotsLeafAt l gd.pos) (a trial) := ⟨gd, hd, rfl⟩
    by_cases hcap : rej + 1 > REJ_CAP
    · refine .inr ⟨[wotsLeafAt l gd.pos], ?_, ⟨hnew, trivial⟩, fun w hw => ?_, .inl ⟨hhit, trivial⟩⟩
      · rw [List.length_singleton]; unfold REJ_CAP at hcap hr; omega
      · rw [List.mem_singleton.1 hw]; exact hl
    · rw [if_neg hcap] at h
      refine (run_link fuel (trial + 1) (rej + 1) _ _ _ (not_lt.1 hcap) (M.insert hl) h).imp (fun x => ⟨bad l hl, x⟩) fun ⟨β, h1, h2, h3, h4⟩ =>
        ⟨wotsLeafAt l gd.pos :: β, ?_, ⟨hnew, h2⟩, fun w hw => ?_, .inl ⟨hhit, h4⟩⟩
      · rw [List.length_cons, h1]; unfold REJ_CAP at hcap; omega
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact hl
        · exact h3 w hw
end

/-! ### The signer -/

/-- The secrets behind a table of honest answers. -/
def plantOf (sk : SecretKey) (t : HTab) : Plant := ⟨sk, (prfPlant fun c => t (.prf c)).1, (prfPlant fun c => t (.prf c)).2, fun s => t (.site s), t.sr, t .root⟩
theorem plantOf_tab (sk : SecretKey) (t : HTab) : (plantOf sk t).tab (fun c => t (.prf c)) (fun m => t (.msg m)) (fun w c => t (.wots w c)) = t := by funext k; cases k <;> rfl
theorem plantOf_prf (sk : SecretKey) (t : HTab) : (fun c => t (.prf c)) ∈ support (prfGiven (plantOf sk t)) := by
  have := finite_prfTab
  refine (mem_support_iff _ _).2 fun h => ?_
  have e := S2795.Red.Gen.prob_unif_eq (fun a => prfPlant a = ((plantOf sk t).gs, (plantOf sk t).co)) (prfPlant_surj _) fun c => t (.prf c)
  rw [if_pos (show (prfPlant fun c => t (.prf c)) = ((plantOf sk t).gs, (plantOf sk t).co) from rfl)] at e
  exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _) (e.symm.trans h)

/-- The words that the table `t` holds. -/
noncomputable abbrev wordsT (t : HTab) : CWords := wordsOf t.sr fun w c => t (.wots w c)

section
variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w)) (pm : MsgTab) (raw : CtrTab) (base : Hash) (hT : TreesOk w.sr)
  (hZ : SignU.Zero0 w pa pm raw base)
include hpa hT hZ

attribute [local irreducible] decodeHMsg decodeHMsgTarget encodeSig signAttemptM planted wordsOf sigOf in
theorem run_loop (msg : Message) (r0 : RVal) : ∀ fuel trial rej bad3 bad2 c2 c1,
    (∀ k tc, c2.lookup k = some tc → SignU.PlantC2 w raw k tc) →
    (∀ k tc, c1.lookup k = some tc → SignU.PlantC1 w raw k tc) →
    (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signLoopM (skSeedOf w.key) msg (topOf w) r0 fuel trial rej bad3 bad2 c2 c1)).isSome =
      signRun (fun i => decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg96 (rAt r0 i) msg))) (wordsOf w.sr raw) fuel trial rej bad3 bad2
  | 0, _, _, _, _, _, _, _, _ => by rw [signLoopM, evalWithAnswerFn_pure, signRun]; rfl
  | fuel + 1, trial, rej, bad3, bad2, c2, c1, hc2, hc1 => by
    have ih := run_loop msg r0 fuel (trial + 1)
    rw [signLoopM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, planted_hMsg, signRun, carry_top]
    rcases decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg96 (rAt r0 trial) msg)) with _ | gd
    · exact ih _ _ _ _ _ hc2 hc1
    dsimp only
    by_cases hb : (bad3.contains gd.pos.lf3.val || bad2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
    · rw [if_pos hb, if_pos hb]; exact ih _ _ _ _ _ hc2 hc1
    rw [if_neg hb, if_neg hb, evalWithAnswerFn_bind]
    have ha := SignU.eval_attempt_spec hpa pm raw base hZ (c2.lookup gd.pos.lf3.val) (c1.lookup (gd.pos.lf3.val, gd.pos.lf2.val)) (rAt r0 trial) gd
      (fun tc htc => hc2 _ tc htc) (fun tc htc => hc1 _ tc htc)
    rcases hf : failAt (wordsOf w.sr raw) gd.pos with _ | l
    · rw [hf] at ha; rw [ha, evalWithAnswerFn_pure]; rfl
    · rw [hf] at ha
      obtain ⟨tc2?, tc1?, hae, htc2, htc1⟩ := ha
      rw [hae]
      dsimp only
      rw [if_neg (by have := l.isLt; omega)]
      by_cases hcap : rej + 1 > REJ_CAP
      · rw [if_pos hcap, if_pos hcap, evalWithAnswerFn_pure]; rfl
      · rw [if_neg hcap, if_neg hcap]
        refine ih _ _ _ _ _ (fun k tc htc => ?_) (fun k tc htc => ?_)
        · cases h2e : tc2? with
          | none => rw [h2e] at htc; exact hc2 k tc htc
          | some tc2 =>
            rw [h2e] at htc; simp only [List.lookup_cons] at htc
            by_cases hk : (k == gd.pos.lf3.val) = true
            · rw [hk] at htc; obtain rfl := Option.some.inj htc; rw [beq_iff_eq.1 hk]; exact htc2 tc2 h2e
            · rw [Bool.eq_false_iff.2 hk] at htc; exact hc2 k tc htc
        · cases h1e : tc1? with
          | none => rw [h1e] at htc; exact hc1 k tc htc
          | some tc1 =>
            rw [h1e] at htc; simp only [List.lookup_cons] at htc
            by_cases hk : (k == (gd.pos.lf3.val, gd.pos.lf2.val)) = true
            · rw [hk] at htc; obtain rfl := Option.some.inj htc; rw [beq_iff_eq.1 hk]; exact htc1 tc1 h1e
            · rw [Bool.eq_false_iff.2 hk] at htc; exact hc1 k tc htc

attribute [local irreducible] pairOf in
theorem run_sign (msg : Message) : (evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (signIdeal w.key msg)).isSome =
    signRun (fun i => decodeHMsgTarget (l3CarryOf w.sr) (base (wireHMsg96 (rAt (rOfAns (pm msg)) i) msg))) (wordsOf w.sr raw) M_FTS 0 0 [] [] := by
  have ht := PlantU.tree w.key (w.tab pa pm raw) base 3 ⟨0, by decide⟩ up_top
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hT
  have hq' : pairOf ((w.tab pa pm raw).sr (.ht 3 ⟨0, by decide⟩)) (.ht 3 ⟨0, by decide⟩) = some q := hq
  rw [hq', PlantU.tab_vals hpa pm raw] at ht
  have e3 : (⟨q⟩ : Scheme.Top) = topOf w := by unfold topOf; rw [hq]; rfl
  rw [signIdeal, signWithFuel, evalWithAnswerFn_bind,
    show evalWithAnswerFn (planted w.key (w.tab pa pm raw) base) (htTreeM (skSeedOf w.key) 3 0) = _ from ht]
  dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, planted_msg, e3]
  exact run_loop hpa pm raw base hT hZ msg _ _ _ _ _ _ _ _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)
end

/-- **The signer on the planted hash**, if the top tree succeeds (`TreesOk`) and layer 0 is as `Zero0` says (lane U: `RedBillDet7.zero0`). -/
theorem eval_sign (sk : SecretKey) (t : HTab) (base : Hash) (hT : TreesOk t.sr)
    (hZ : SignU.Zero0 (plantOf sk t) (fun c => t (.prf c)) (fun m => t (.msg m)) (fun w c => t (.wots w c)) base) (msg : Message) :
    (evalWithAnswerFn (planted sk t base) (signIdeal sk msg)).isSome =
    signRun (fun i => decodeHMsgTarget (l3CarryOf t.sr) (base (wireHMsg96 (rAt (rOfAns (t (.msg msg))) i) msg))) (wordsT t) M_FTS 0 0 [] [] := by
  have h := run_sign (plantOf_prf sk t) (fun m => t (.msg m)) (fun w c => t (.wots w c)) base hT hZ msg
  rw [plantOf_tab] at h
  exact h

theorem l3_lt (sr : SrchTab) (x : Nat) : l3CarryOf sr x < HMSG_T := Nat.mod_lt _ (by decide)

end ShrincsGolfCandidate.S2769.CapU
