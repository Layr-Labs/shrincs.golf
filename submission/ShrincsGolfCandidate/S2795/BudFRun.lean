import ShrincsGolfCandidate.S2795.BudFTab
import ShrincsGolfCandidate.S2795.RedSignRun

/-!
# The signer's caps (`BudFRun.lean`)

`signPlain` is the signer without the rejection cap and without the lists of failed leaves: it signs the first digest whose four leaves find a
word. `run_link`: the real signer does the same, unless it meets 26 failed leaves, none of layers 2 and 3 twice, before that digest.
-/

namespace ShrincsGolfCandidate.S2795.BudF

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Red ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

attribute [local instance 10] Classical.propDecidable

/-! ### The plain signer -/

/-- Try the salts `r0 + trial` in order until an attempt succeeds. -/
def signPlainLoopM (seed : BitVec 128) (msg : Message) (lv3 : List (List Node)) (r0 : RVal) : Nat → Nat → OracleComp HashSpec (Option Sig)
  | 0, _ => pure none
  | fuel + 1, trial => do
      let ans ← hQuery (wireHMsg (rAt r0 trial) msg)
      match decodeHMsgTarget (fun lf3 => (authTopStrip (topSib lv3 lf3)).2) ans with
      | none => signPlainLoopM seed msg lv3 r0 fuel (trial + 1)
      | some gd => match ← signAttemptM seed lv3 (rAt r0 trial) gd with
        | .inr sig => pure (some sig)
        | .inl _ => signPlainLoopM seed msg lv3 r0 fuel (trial + 1)

def signPlainFuel (fuel : Nat) (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := do
  let (lv3, _) ← htTreeM (skSeedOf sk) 3 0 none []
  let a ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  signPlainLoopM (skSeedOf sk) msg lv3 (rOfAns a) fuel 0

/-- **The signer without caps.** -/
def signPlain (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Sig) := signPlainFuel M_FTS sk msg

/-- `signRun` without caps: the first trial whose digest has four words. -/
def plainRun (D : Nat → Option GoodDigest) (W : CWords) : Nat → Nat → Option (Nat × GoodDigest × (Fin 4 → Nat × List Nat))
  | 0, _ => none
  | fuel + 1, trial =>
    match D trial with
    | none => plainRun D W fuel (trial + 1)
    | some gd => match attemptV W gd.pos with
      | .inr x => some (trial, gd, x)
      | .inl _ => plainRun D W fuel (trial + 1)

section
variable {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v)
include ha

theorem eval_plainLoop (sk : BitVec 128) (msg : Message) (r0 : RVal) (hst : Starts h sk v) : ∀ fuel trial,
    evalWithAnswerFn h (signPlainLoopM sk msg (topRows v) r0 fuel trial) =
      (plainRun (trialDigest h v r0 msg) (leafWord h v) fuel trial).map fun y => encodeSig (sigVals v (rAt r0 y.1) y.2.1 y.2.2)
  | 0, _ => rfl
  | fuel + 1, trial => by
    have ih := eval_plainLoop sk msg r0 hst fuel (trial + 1)
    have hdec : decodeHMsgTarget (fun lf3 => (authTopStrip (topSib (topRows v) lf3)).2) (h (wireHMsg (rAt r0 trial) msg)) = trialDigest h v r0 msg trial :=
      decodeHMsgTarget_congr (fun lf hf => l3CarryOf_eq hf) _
    rw [signPlainLoopM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hdec, plainRun]
    rcases trialDigest h v r0 msg trial with _ | gd
    · exact ih
    dsimp only
    rw [evalWithAnswerFn_bind, eval_signAttempt_eq ha sk (rAt r0 trial) gd hst]
    rcases attemptV (leafWord h v) gd.pos with l | x
    · exact ih
    · rfl

theorem eval_signPlainFuel (fuel : Nat) (sk : SecretKey) (msg : Message) (hst : Starts h (skSeedOf sk) v) :
    evalWithAnswerFn h (signPlainFuel fuel sk msg) = (plainRun (trialDigest h v (saltOf h sk msg) msg) (leafWord h v) fuel 0).map
      fun y => encodeSig (sigVals v (rAt (saltOf h sk msg) y.1) y.2.1 y.2.2) := by
  have ht := eval_htTreeM ha (skSeedOf sk) 3 ⟨0, by decide⟩ none [] (hst.tree _ _) (fun _ _ => Nat.zero_le _) (fun _ hp => by cases hp)
  have hs : signPlainFuel fuel sk msg = htTreeM (skSeedOf sk) (3 : Fin 4).val (⟨0, by decide⟩ : TreeN (3 : Fin 4).val).val none [] >>= fun t =>
    hQuery (wirePrfMsg (skPrfOf sk) msg) >>= fun a => signPlainLoopM (skSeedOf sk) msg t.1 (rOfAns a) fuel 0 := rfl
  rw [hs, evalWithAnswerFn_bind, ht, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  exact eval_plainLoop ha _ _ _ hst _ _

/-- **The plain signer, exactly.** -/
theorem eval_signPlain (sk : SecretKey) (msg : Message) (hst : Starts h (skSeedOf sk) v) :
    evalWithAnswerFn h (signPlain sk msg) = (plainRun (trialDigest h v (saltOf h sk msg) msg) (leafWord h v) M_FTS 0).map
      fun y => encodeSig (sigVals v (rAt (saltOf h sk msg) y.1) y.2.1 y.2.2) := by
  unfold signPlain; exact eval_signPlainFuel ha M_FTS sk msg hst

end

/-! ### The search is `Miss` -/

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

/-! ### The real signer and the plain one -/

theorem leaf_two {p q : HTPos} (e : wotsLeafAt 2 p = wotsLeafAt 2 q) : (p.lf3.val, p.lf2.val) = (q.lf3.val, q.lf2.val) := by
  have h := congrArg WotsLeaf.below e
  rw [below_wotsLeafAt, below_wotsLeafAt] at h
  have := p.lt; have := q.lt
  simp only [HTPos.nat, show ((2 : Fin 4).val) = 2 from rfl, htBitOffset] at h
  exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)

theorem leaf_three {p q : HTPos} (e : wotsLeafAt 3 p = wotsLeafAt 3 q) : p.lf3.val = q.lf3.val := by
  have h := congrArg WotsLeaf.below e
  rw [below_wotsLeafAt, below_wotsLeafAt] at h
  have := p.lt; have := q.lt
  simp only [HTPos.nat, show ((3 : Fin 4).val) = 3 from rfl, htBitOffset] at h
  omega

section
variable (dec : BitVec 256 → Option GoodDigest) (a : Nat → BitVec 256) (W : CWords)

/-- Digest whose four leaves find a word; digest behind leaf `w`. -/
def GoodU (u : BitVec 256) : Prop := ∃ gd, dec u = some gd ∧ ∀ l, ¬ W (wotsLeafAt l gd.pos) = none
def HitU (w : WotsLeaf) (u : BitVec 256) : Prop := ∃ gd, dec u = some gd ∧ wotsLeafAt w.l gd.pos = w

theorem plain_none : ∀ fuel trial, plainRun (fun i => dec (a i)) W fuel trial = none → ∀ u ∈ (List.range' trial fuel).map a, ¬ GoodU dec W u
  | 0, _, _, u, hu => by cases hu
  | fuel + 1, trial, h, u, hu => by
    rw [plainRun] at h
    rw [List.range'_succ, List.map_cons] at hu
    rcases hd : dec (a trial) with _ | gd
    · rw [hd] at h
      rcases List.mem_cons.1 hu with rfl | hu
      · rintro ⟨gd, e, -⟩; rw [hd] at e; cases e
      · exact plain_none fuel (trial + 1) h u hu
    · rw [hd] at h
      dsimp only at h
      rcases attemptV_spec W gd.pos with ⟨x, e, -⟩ | ⟨l, e, hl⟩
      · rw [e] at h; cases h
      · rw [e] at h
        rcases List.mem_cons.1 hu with rfl | hu
        · rintro ⟨gd', e', n⟩
          rw [hd] at e'; cases e'; exact n l hl
        · exact plain_none fuel (trial + 1) h u hu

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

/-- **The caps matter only after 26 failed leaves before the first good digest.** -/
theorem run_link : ∀ fuel trial rej bad3 bad2 (S : Finset WotsLeaf), rej ≤ REJ_CAP → MemoOk W S bad3 bad2 →
    signRun (fun i => dec (a i)) W fuel trial rej bad3 bad2 = plainRun (fun i => dec (a i)) W fuel trial ∨
    ∃ β : List WotsLeaf, β.length = 26 - rej ∧ Valid S β ∧ (∀ w ∈ β, W w = none) ∧
      EB (GoodU dec W) (β.map (HitU dec)) ((List.range' trial fuel).map a)
  | 0, _, _, _, _, _, _, _ => .inl rfl
  | fuel + 1, trial, rej, bad3, bad2, S, hr, M => by
    rw [signRun, plainRun, List.range'_succ, List.map_cons]
    -- a trial that is passed over
    have pass : ¬ GoodU dec W (a trial) → signRun (fun i => dec (a i)) W fuel (trial + 1) rej bad3 bad2 = plainRun (fun i => dec (a i)) W fuel (trial + 1) ∨
        ∃ β : List WotsLeaf, β.length = 26 - rej ∧ Valid S β ∧ (∀ w ∈ β, W w = none) ∧
          EB (GoodU dec W) (β.map (HitU dec)) (a trial :: (List.range' (trial + 1) fuel).map a) := fun hn => by
      refine (run_link fuel (trial + 1) rej bad3 bad2 S hr M).imp id fun ⟨β, h1, h2, h3, h4⟩ => ⟨β, h1, h2, h3, ?_⟩
      rcases β with _ | ⟨b, β⟩
      · trivial
      · exact .inr ⟨hn, h4⟩
    rcases hd : dec (a trial) with _ | gd
    · exact pass (by rintro ⟨gd, e, -⟩; rw [hd] at e; cases e)
    have bad : ∀ l, W (wotsLeafAt l gd.pos) = none → ¬ GoodU dec W (a trial) := fun l hl => by
      rintro ⟨gd', e', n⟩; rw [hd] at e'; cases e'; exact n l hl
    dsimp only
    rcases attemptV_spec W gd.pos with ⟨x, e, hx⟩ | ⟨l, e, hl⟩
    · have n : ∀ l, ¬ W (wotsLeafAt l gd.pos) = none := fun l h => by rw [hx l] at h; cases h
      rw [if_neg, e]
      · exact .inl rfl
      · intro hc
        rcases Bool.or_eq_true_iff.1 hc with hc | hc
        · exact n 3 (M.s3 _ (List.contains_iff_mem.1 hc))
        · exact n 2 (M.s2 _ (List.contains_iff_mem.1 hc))
    rw [e]
    dsimp only
    by_cases hc : (bad3.contains gd.pos.lf3.val || bad2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
    · rw [if_pos hc]; exact pass (bad l hl)
    rw [if_neg hc]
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
    · rw [if_neg hcap]
      refine (run_link fuel (trial + 1) (rej + 1) _ _ _ (not_lt.1 hcap) (M.insert hl)).imp id fun ⟨β, h1, h2, h3, h4⟩ =>
        ⟨wotsLeafAt l gd.pos :: β, ?_, ⟨hnew, h2⟩, fun w hw => ?_, .inl ⟨hhit, h4⟩⟩
      · rw [List.length_cons, h1]; unfold REJ_CAP at hcap; omega
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact hl
        · exact h3 w hw

end

end ShrincsGolfCandidate.S2795.BudF
