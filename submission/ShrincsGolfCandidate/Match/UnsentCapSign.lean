-- Modified 2026-12-18 by Kasimir. Paired HT0 and two-book signer completeness.
import ShrincsGolfCandidate.Match.PairedProg
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.UnsentCapTab
import ShrincsGolfCandidate.S54.Bridge
set_option debug.skipKernelTC true

/-! A failed run of the cached signer has no good trial, or encounters
26 failed leaves before its first good trial. Bans skip trials. A failed
lower prefix consumes a retry each time it is encountered. -/

namespace ShrincsGolfCandidate.S2769.CapU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Wire
open scoped BigOperators ENNReal

open ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2795.BudF (EB)

/-- The signer and the prime-field walk use the same point on every trial. -/
theorem saltAt_line (a : BitVec 256) (i : Nat) :
    (saltAt (saltSeed a) i).toNat = (S54.lineG (S54.seedOf a) i).val := by
  have h := Nat.mod_lt ((saltSeed a).start + i * (saltSeed a).step) (by decide : 0 < SALT_P)
  rw [saltAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h.trans (by decide))]
  simp only [saltSeed, S54.seedOf, S54.lineG, ZMod.val_add, ZMod.val_mul, ZMod.val_natCast,
    S54.step_val, Nat.add_comm 1]
  change _ % S54.modulus = _
  rw [Nat.mod_mul_mod, Nat.add_mod_mod]
  rfl

theorem saltAt_inj (a : BitVec 256) : Set.InjOn (saltAt (saltSeed a)) (Set.Iio (2^26 : Nat)) := by
  intro i hi j hj e
  apply S54.line_injective (S54.seedOf a) hi hj
  apply ZMod.val_injective
  rw [← saltAt_line, ← saltAt_line, e]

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
variable (W : WotsLeaf → Prop)

/-- The lists of failed leaves are right and hold the leaves `S` of layers 2 and 3. -/
structure MemoOk (S : Finset WotsLeaf) (bad3 : List Nat) (bad2 : List (Nat × Nat)) : Prop where
  s3 : ∀ p : HTPos, p.lf3.val ∈ bad3 → W (wotsLeafAt 3 p)
  s2 : ∀ p : HTPos, (p.lf3.val, p.lf2.val) ∈ bad2 → W (wotsLeafAt 2 p)
  m3 : ∀ p : HTPos, wotsLeafAt 3 p ∈ S → p.lf3.val ∈ bad3
  m2 : ∀ p : HTPos, wotsLeafAt 2 p ∈ S → (p.lf3.val, p.lf2.val) ∈ bad2

variable {W}

theorem MemoOk.insert {S : Finset WotsLeaf} {bad3 : List Nat} {bad2 : List (Nat × Nat)} (M : MemoOk W S bad3 bad2) {q : HTPos} {l : Fin 4}
    (hl : W (wotsLeafAt l q)) : MemoOk W (insert (wotsLeafAt l q) S) (if l.val = 3 then q.lf3.val :: bad3 else bad3)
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

end

namespace Places
variable {α : Type} [Fintype α] [DecidableEq α] (L : Places α)
    (g : α → BitVec 256) (h : Hash) (seed : BitVec 128) (t : Scheme.Top)

/-- The single-attempt interface to the planted simulation. The invariant
may also describe cached winners and the two lists of lower failures. -/
def Tracks (ok : PrefixCache → Prop) : Prop :=
  ∀ r (gd : PairedVerify.Item) (c c' : PrefixCache), ok c → c.banned gd.pos = false →
    evalWithAnswerFn h (PairedVerify.NewRow.signAttemptM seed t r gd c) = .inl c' →
    ok c' ∧ ∃ l : Fin 4, L.Fail g (wotsLeafAt l gd.pos) ∧
      c'.bad3 = (if l.val = 3 then gd.pos.lf3.val :: c.bad3 else c.bad3) ∧
      c'.bad2 = (if l.val = 2 then (gd.pos.lf3.val, gd.pos.lf2.val) :: c.bad2 else c.bad2)

section
variable (msg : Message) (r0 : SaltSeed) (ok : PrefixCache → Prop)
  (track : L.Tracks g h seed t ok)
  (target : (fun i => (PairedVerify.NewRow.authTopStrip (topSib t i)).2) = L.t3)
  (digest : ∀ i < M_FTS, h (wireHMsg (widen (saltAt r0 i)) msg) = g (L.pm msg i))
include track target digest

theorem run_link : ∀ fuel trial rej (c : PrefixCache) (S : Finset WotsLeaf),
    trial + fuel ≤ M_FTS → rej ≤ REJ_CAP → ok c → MemoOk (L.Fail g) S c.bad3 c.bad2 →
    evalWithAnswerFn h (PairedVerify.NewRow.signLoopM seed msg t r0 fuel trial rej c) = none →
    (∀ u ∈ (List.range' trial fuel).map (g ∘ L.pm msg), ¬ L.GoodD g u) ∨
    ∃ β : List WotsLeaf, β.length = 26 - rej ∧ Valid S β ∧ (∀ w ∈ β, L.Fail g w) ∧
      EB (L.GoodD g) (β.map L.HitW) ((List.range' trial fuel).map (g ∘ L.pm msg))
    := by
  intro fuel
  induction fuel with
  | zero => exact fun _ _ _ _ _ _ _ _ _ => .inl fun u hu => absurd hu List.not_mem_nil
  | succ fuel ih =>
    intro trial rej c S hf hr ho M fail
    rw [PairedVerify.NewRow.signLoopM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, target, digest _ (by omega)] at fail
    rw [List.range'_succ, List.map_cons, Function.comp_apply, List.forall_mem_cons]
    have pass : ¬ L.GoodD g (g (L.pm msg trial)) →
        evalWithAnswerFn h (PairedVerify.NewRow.signLoopM seed msg t r0 fuel (trial + 1) rej c) = none →
        (¬ L.GoodD g (g (L.pm msg trial)) ∧ ∀ u ∈ (List.range' (trial + 1) fuel).map (g ∘ L.pm msg), ¬ L.GoodD g u) ∨
        ∃ β : List WotsLeaf, β.length = 26 - rej ∧ Valid S β ∧ (∀ w ∈ β, L.Fail g w) ∧
          EB (L.GoodD g) (β.map L.HitW) (g (L.pm msg trial) :: (List.range' (trial + 1) fuel).map (g ∘ L.pm msg)) := fun hn e => by
      refine (ih (trial + 1) rej c S (by omega) hr ho M e).imp (fun x => ⟨hn, x⟩) fun ⟨β, h1, h2, h3, h4⟩ => ⟨β, h1, h2, h3, ?_⟩
      rcases β with _ | ⟨b, β⟩
      · trivial
      · exact .inr ⟨hn, h4⟩
    rcases hd : PairedVerify.target L.t3 (g (L.pm msg trial)) with _ | gd
    · rw [hd] at fail; exact pass (by rintro ⟨gd, e, -⟩; rw [hd] at e; cases e) fail
    rw [hd] at fail
    have bad : ∀ l, L.Fail g (wotsLeafAt l gd.pos) → ¬ L.GoodD g (g (L.pm msg trial)) := fun l hl => by
      rintro ⟨gd', e', n⟩; rw [hd] at e'; cases e'; exact n l hl
    dsimp only at fail
    by_cases hc : c.banned gd.pos = true
    · rw [if_pos hc] at fail
      refine pass ?_ fail
      rcases Bool.or_eq_true_iff.1 hc with hc | hc
      · exact bad 3 (M.s3 _ (List.contains_iff_mem.1 hc))
      · exact bad 2 (M.s2 _ (List.contains_iff_mem.1 hc))
    rw [if_neg hc, evalWithAnswerFn_bind] at fail
    rcases he : evalWithAnswerFn h (PairedVerify.NewRow.signAttemptM seed t (saltAt r0 trial) gd c) with c' | sig
    case inr => rw [he] at fail; change some sig = none at fail; cases fail
    rw [he] at fail
    dsimp only at fail
    obtain ⟨ho', l, hl, h3', h2'⟩ := track _ _ _ _ ho (Bool.eq_false_iff.2 hc) he
    have hnew : wotsLeafAt l gd.pos ∈ S → (wotsLeafAt l gd.pos).l.val < 2 := fun hm => by
      by_contra h2
      have : l.val = 2 ∨ l.val = 3 := by have := l.isLt; change ¬ l.val < 2 at h2; omega
      rcases this with h | h
      · obtain rfl : l = 2 := Fin.ext h
        exact hc (Bool.or_eq_true_iff.2 (.inr (List.contains_iff_mem.2 (M.m2 _ hm))))
      · obtain rfl : l = 3 := Fin.ext h
        exact hc (Bool.or_eq_true_iff.2 (.inl (List.contains_iff_mem.2 (M.m3 _ hm))))
    have hhit : L.HitW (wotsLeafAt l gd.pos) (g (L.pm msg trial)) := ⟨gd, hd, rfl⟩
    by_cases hcap : rej + 1 > REJ_CAP
    · refine .inr ⟨[wotsLeafAt l gd.pos], ?_, ⟨hnew, trivial⟩, fun w hw => ?_, .inl ⟨hhit, trivial⟩⟩
      · rw [List.length_singleton]; unfold REJ_CAP at hcap hr; omega
      · rw [List.mem_singleton.1 hw]; exact hl
    · rw [if_neg hcap] at fail
      have M' : MemoOk (L.Fail g) (insert (wotsLeafAt l gd.pos) S) c'.bad3 c'.bad2 := by
        rw [h3', h2']; exact M.insert hl
      refine (ih (trial + 1) (rej + 1) c' _ (by omega) (not_lt.1 hcap) ho' M' fail).imp (fun x => ⟨bad l hl, x⟩) fun ⟨β, h1, h2, h3, h4⟩ =>
        ⟨wotsLeafAt l gd.pos :: β, ?_, ⟨hnew, h2⟩, fun w hw => ?_, .inl ⟨hhit, h4⟩⟩
      · rw [List.length_cons, h1]; unfold REJ_CAP at hcap; omega
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact hl
        · exact h3 w hw
end

/-- Top success and the simulation facts needed for one fixed oracle. -/
def Path (sk : SecretKey) : Prop :=
  let tc := evalWithAnswerFn h (Sparse.treeM searchM (skSeedOf sk))
  ∃ q, tc.1.top = some q ∧
    (fun i => (PairedVerify.NewRow.authTopStrip (topSib ⟨q, tc.2⟩ i)).2) = L.t3 ∧
    (∃ ok : PrefixCache → Prop, ok {} ∧ L.Tracks g h (skSeedOf sk) ⟨q, tc.2⟩ ok) ∧
    ∀ m i, i < M_FTS →
      h (wireHMsg (widen (saltAt (saltSeed (h (wirePrfMsg (skPrfOf sk) m))) i)) m) = g (L.pm m i)

theorem bad_of (sk : SecretKey) (path : L.Path g h sk) (m : Message)
    (hb : evalWithAnswerFn h (PairedVerify.NewRow.signEncoded encodeSig sk m) = none) : L.Cap m g ∨ L.NoGood m g := by
  obtain ⟨q, hq, ht, ⟨ok, init, track⟩, hd⟩ := path
  rw [PairedVerify.NewRow.signEncoded, evalWithAnswerFn_map, Option.map_eq_none_iff] at hb
  rw [PairedVerify.NewRow.signIdeal, PairedVerify.NewRow.signWithFuel, evalWithAnswerFn_bind] at hb
  dsimp only at hb
  rw [hq] at hb
  dsimp only at hb
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hb
  have link := L.run_link g h _ _ m _ ok track ht (hd m) M_FTS 0 0 {} ∅ (by rw [zero_add]) (Nat.zero_le _) init
    ⟨fun _ hp => absurd hp List.not_mem_nil, fun _ hp => absurd hp List.not_mem_nil, fun _ hp => absurd hp (Finset.notMem_empty _),
      fun _ hp => absurd hp (Finset.notMem_empty _)⟩ hb
  unfold Cap NoGood mq
  rw [List.map_map]
  exact link.symm

end Places
end ShrincsGolfCandidate.S2769.CapU
