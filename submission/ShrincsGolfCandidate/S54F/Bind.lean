-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.RedBillMass
import ShrincsGolfCandidate.S2795.RedFrame
import ShrincsGolfCandidate.S54F.Correct

namespace ShrincsGolfCandidate.S54F

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery compBlocks compBlocks_bind compBlocks_pure compBlocks_hQuery)
open ShrincsGolfCandidate.S2795.Red (Within within_bind within_hQuery)

namespace Row

open ShrincsGolfCandidate.S2795 (KIND_F_HT KIND_WOTS_LEAF)
open ShrincsGolfCandidate.S2795.Red (Addr wireCircuit_addr asked)

variable {r s : Row} {a b : Address} {h : Hash} {Q : Query → Prop}
    {v w : Table} {c st n nonce : Nat} {x y : Node} {ds d : Digits} {z : Node}

def site (r : Row) (a : Address) (c st : Nat) : Addr :=
  ⟨KIND_F_HT, r.layer, a.tree, a.leaf, c, st⟩

theorem site_ok (a : Address) (hc : c < r.size) (hs : st < r.top c) :
    (r.site a c st).Ok := by
  have hh := r.shape
  unfold size at hc
  unfold top width at hs
  exact ⟨show KIND_F_HT < 8 by decide, Nat.lt_trans r.layer.isLt (by decide), a.tree.isLt, a.leaf.isLt,
    show c < 32 by omega, show st < 128 by omega⟩

/-- A physical chain call selects a unique layer, tree, leaf, chain and height,
even across the plain / absorbing boundary. -/
theorem site_unique {i j : Nat} (hc : c < r.size) (hs : st < r.top c)
    (hi : i < s.size) (hj : j < s.top i)
    (e : r.query a v c st x = s.query b w i j y) :
    r.site a c st = s.site b i j := by
  unfold query at e
  split_ifs at e <;> exact wireCircuit_addr (site_ok a hc hs) (site_ok b hi hj) e

theorem step_inj (hc : c < r.size) (hs : st < r.top c)
    (e : r.query a v c st x = r.query a w c st y) :
    x = y ∧ (r.plain ≤ c → r.pair v (r.ix c st) = r.pair w (r.ix c st)) := by
  have ok := site_ok a hc hs
  have hl := Nat.lt_trans r.layer.isLt (by decide : 4 < 16)
  unfold query at e
  split at e
  · have hh := wireCircuit_inj (k1 := KIND_F_HT) (k2 := KIND_F_HT)
      (by decide) (by decide) hl hl a.tree.isLt a.tree.isLt a.leaf.isLt a.leaf.isLt
      ok.i2 ok.i2 ok.step ok.step (ns1 := [x]) (ns2 := [y]) (b1 := 1) (b2 := 1) (hb1 := le_rfl) (hb2 := le_rfl)
      rfl (by simp) (by simp) e
    exact ⟨(List.cons.inj hh.2.2.2.2.2.2.2).1, fun h => by omega⟩
  · let t := r.pair v (r.ix c st)
    let u := r.pair w (r.ix c st)
    have hh := wireCircuit_inj (k1 := KIND_F_HT) (k2 := KIND_F_HT)
      (by decide) (by decide) hl hl a.tree.isLt a.tree.isLt a.leaf.isLt a.leaf.isLt
      ok.i2 ok.i2 ok.step ok.step (ns1 := [x,t.1,t.2]) (ns2 := [y,u.1,u.2]) (b1 := 1) (b2 := 1) (hb1 := le_rfl) (hb2 := le_rfl)
      rfl (by simp) (by simp) e
    have ee := hh.2.2.2.2.2.2.2
    simp only [List.cons.injEq, and_true] at ee
    exact ⟨ee.1, fun _ => Prod.ext ee.2.1 ee.2.2⟩

theorem finish_inj (hn : n < mNonce r.layer) (hn' : nonce < mNonce r.layer)
    (e : r.finish a n w = r.finish a nonce v) :
    n = nonce ∧ r.roots w = r.roots v := by
  have hl := Nat.lt_trans r.layer.isLt (by decide : 4 < 16)
  have hh := wireCircuit_inj (k1 := KIND_WOTS_LEAF) (k2 := KIND_WOTS_LEAF)
    (by decide) (by decide) hl hl a.tree.isLt a.tree.isLt a.leaf.isLt a.leaf.isLt
    (j1 := 0) (j2 := 0) (by decide) (by decide)
    (hn.trans_le r.shape.2.2.2) (hn'.trans_le r.shape.2.2.2)
    (ns1 := r.roots w) (ns2 := r.roots v) (b1 := 1) (b2 := 1) (hb1 := le_rfl) (hb2 := le_rfl) rfl
    (show 3 ≤ 24 by decide) (show 2 + 2 * 3 ≤ 8 * 1 by decide) e
  exact hh.2.2.2.2.2.2

/-- Same-address second preimage, or a call before the signed disclosure.
The witness table only supplies the two scheduled ends. Padding is canonical. -/
inductive Strike (r : Row) (a : Address) (h : Hash) (Q : Query → Prop)
    (v : Table) (nonce : Nat) (ds : Digits) (z : Node) : Prop
  | step (c st : Nat) (w : Table) (x : Node) (hc : c < r.size) (hs : st < r.top c)
      (hq : Q (r.query a w c st x))
      (hit : chainNodeOf (h (r.query a w c st x)) = v c (st+1))
      (bad : ¬ (r.query a w c st x = r.query a v c st (v c st) ∧ r.start ds c ≤ st))
  | leaf (n : Nat) (w : Table) (hn : n < mNonce r.layer)
      (hq : Q (r.finish a n w)) (hit : leafNodeOf r.layer (h (r.finish a n w)) = z)
      (bad : r.finish a n w ≠ r.finish a nonce v)

theorem back (safe : ¬ r.Strike a h Q v nonce ds z) (hc : c < r.size)
    (steps : r.Steps a h Q w c (r.start d c) (r.top c) (w c))
    (endEq : r.endAt w c = r.endAt v c) (i : Nat) (hi : i ≤ r.top c) (lo : r.start d c ≤ i) :
    w c i = v c i ∧ r.start ds c ≤ i ∧
    (i < r.top c → r.plain ≤ c → r.pair w (r.ix c i) = r.pair v (r.ix c i)) := by
  induction hi using Nat.decreasingInduction with
  | self => exact ⟨endEq, Nat.sub_le _ _, fun h => by omega⟩
  | of_succ i hi ih =>
    obtain ⟨hq,he⟩ := steps i lo hi
    have ok : r.query a w c i (w c i) = r.query a v c i (v c i) ∧ r.start ds c ≤ i := by
      by_contra hb
      exact safe (.step c i w _ hc hi hq (he.symm.trans (ih (by omega)).1) hb)
    obtain ⟨ex,ep⟩ := step_inj hc hi ok.1
    exact ⟨ex,ok.2,fun _ => ep⟩

theorem parent (r : Row) (c : Nat) (hc : c < r.plain+6) :
    ∃ p < r.m+3, c = r.left p ∨ (¬ r.pad p ∧ c = r.left p+1) := by
  have := r.shape.1
  by_cases he : c < r.plain
  · refine ⟨c/2, by omega, ?_⟩
    unfold left pad
    rw [if_pos (show c/2 < r.m by omega)]
    omega
  · refine ⟨r.m + (c-r.plain)/2, by omega, ?_⟩
    unfold left pad
    rw [if_neg (by omega)]
    omega

theorem lower_tier {k p j : Nat} (ha : r.plain ≤ k) (he : r.schedule k j = p)
    (member : c = r.left p ∨ (¬ r.pad p ∧ c = r.left p+1)) :
    r.tier c < r.tier k := by
  have hs := r.shape.1
  have h1 : k < r.plain+4 → p < r.m := by
    intro hk
    have e : k - r.plain < 4 := by omega
    rw [← he]
    simp only [schedule, if_pos e, Nat.not_lt_zero, if_false]
    exact Nat.mod_lt _ (by omega)
  have h2 : k < r.plain+6 → p < r.m+2 := by
    intro hk
    by_cases h : k < r.plain+4
    · have := h1 h; omega
    rw [← he]
    simp only [schedule, if_neg (show ¬k-r.plain < 4 by omega),
      if_pos (show k-r.plain < 6 by omega)]
    split
    · rw [if_neg (by simp)]
      omega
    · exact lt_trans (Nat.mod_lt _ (by omega)) (show r.m < r.m+2 by omega)
  have hl := r.earlier ha j
  rw [he] at hl
  unfold left pad at member
  unfold tier
  split_ifs at member ⊢ <;> omega

/-- Descend from the three roots, using a visited parent of each lower
chain. The order within a tier is immaterial. -/
theorem ends_back {send : Sends} (safe : ¬ r.Strike a h Q v nonce ds z)
    (hd : r.Admissible d) (run : r.Runs a h Q d send r.size w)
    (rootsEq : r.roots w = r.roots v) (c : Nat) (hc : c < r.size) :
    r.endAt w c = r.endAt v c := by
  by_cases high : r.plain+6 ≤ c
  · simp only [roots, List.cons.injEq, and_true] at rootsEq
    unfold size at hc
    rcases (show c = r.plain+6 ∨ c = r.plain+7 ∨ c = r.plain+8 by omega) with e|e|e
    · exact e.symm ▸ rootsEq.1
    · exact e.symm ▸ rootsEq.2.1
    · exact e.symm ▸ rootsEq.2.2
  obtain ⟨p,hp,member⟩ := r.parent c (by omega)
  obtain ⟨k,hk,habs,j,hj,hp'⟩ := (covers_iff hd.1).mp hd.2 p hp
  have hck := lower_tier habs hp' member
  have bound : d k ≤ r.top k := by have := hd.1.1 k hk; unfold top; omega
  let i := r.top k - 1 - j
  have he := back safe hk (run k hk).2 (ends_back safe hd run rootsEq k hk)
    i (by unfold i; omega) (by unfold i start; omega)
  have eq := he.2.2 (by unfold i; omega) habs
  rw [ix, show r.top k - 1 - i = j by unfold i; omega, hp'] at eq
  rcases member with e|⟨hpad,e⟩
  · rw [e]; exact congrArg Prod.fst eq
  · rw [e]; simpa only [pair, if_neg hpad] using congrArg Prod.snd eq
termination_by 3 - r.tier c
decreasing_by
  have hmax : r.tier k ≤ 3 := by unfold tier; split_ifs <;> decide
  omega


/-- Bind a fixed-sum word and every sent value against an arbitrary
honest table, as in the planted-values argument. -/
theorem leaf_back {send : Sends} (safe : ¬ r.Strike a h Q v nonce ds z)
    (hs : r.Valid ds) (hn' : nonce < mNonce r.layer)
    (hw : Within h Q (r.verifyM a n d send))
    (hit : evalWithAnswerFn h (r.verifyM a n d send) = some z) :
    n = nonce ∧ ∀ c < r.size, d c = ds c ∧ send c = r.reveal v ds c := by
  by_cases ok : n < mNonce r.layer ∧ r.Admissible d
  swap
  · simp [verifyM,ok] at hit
  have hn := ok.1
  have hd := ok.2
  rw [verifyM, if_pos ok, within_bind, foldM, within_bind, leafM, within_bind,
    within_hQuery] at hw
  simp only [verifyM, if_pos ok, foldM, leafM, evalWithAnswerFn_bind,
    evalWithAnswerFn_pure, Option.some.injEq, evalWithAnswerFn_hQuery] at hit
  have run := run_spec (fun c hc => by have := hd.1.1 c hc; unfold top; omega) hw.1.1
  generalize evalWithAnswerFn h (r.runM a d send r.size) = t at *
  have eq : r.finish a n t = r.finish a nonce v := by
    by_contra hb
    exact safe (.leaf n t hn hw.1.2.1 hit hb)
  obtain ⟨en,er⟩ := finish_inj hn hn' eq
  have allc (c : Nat) (hc : c < r.size) :=
    back safe hc (run c hc).2 (ends_back safe hd run er c hc) (r.start d c) (Nat.sub_le _ _) le_rfl
  have le (c : Nat) (hc : c < r.size) : d c ≤ ds c := by
    have := (allc c hc).2.1
    have hh := hd.1.1 c hc
    unfold start top at this
    omega
  refine ⟨en, fun c hc => ?_⟩
  have ed : d c = ds c := by
    by_contra he
    have hlt := Finset.sum_lt_sum (s := Finset.range r.size) (f := d) (g := ds)
      (fun i hi => le i (Finset.mem_range.mp hi))
      ⟨c,Finset.mem_range.mpr hc,lt_of_le_of_ne (le c hc) he⟩
    rw [hd.1.2, hs.2] at hlt
    omega
  refine ⟨ed, ?_⟩
  rw [← (run c hc).1, (allc c hc).1, reveal, start, start, ed]

/-- Every distinct accepted opening strikes an actual verifier query. -/
theorem binding {send seed : Sends} (hs : r.Admissible ds)
    (hn' : nonce < mNonce r.layer)
    (hit : evalWithAnswerFn h (r.verifyM a n d send) =
      some (evalWithAnswerFn h (r.keygenM a nonce seed)))
    (fresh : ¬ (n = nonce ∧ ∀ c < r.size, d c = ds c ∧
      send c = r.reveal (evalWithAnswerFn h (r.generateM a nonce seed)).2 ds c)) :
    r.Strike a h (fun q => q ∈ asked h (r.verifyM a n d send))
      (evalWithAnswerFn h (r.generateM a nonce seed)).2 nonce ds
      (evalWithAnswerFn h (r.keygenM a nonce seed)) := by
  by_contra safe
  exact fresh (leaf_back safe hs.1 hn' (fun _ hm => hm) hit)

/-- All legal interpretations of a physical query, including every
possible word and lower-tier table, have at most one chain target. -/
def AtStep (q : Query) (u : Addr) : Prop :=
  ∃ (r : Row) (a : Address) (c st : Nat) (w : Table) (x : Node),
    c < r.size ∧ st < r.top c ∧ r.query a w c st x = q ∧ r.site a c st = u

theorem unique_target {q : Query} {u t : Addr} (h1 : AtStep q u) (h2 : AtStep q t) :
    u = t := by
  obtain ⟨_,_,_,_,_,_,hc,hs,e,rfl⟩ := h1
  obtain ⟨_,_,_,_,_,_,hi,hj,f,rfl⟩ := h2
  exact site_unique hc hs hi hj (e.trans f.symm)

open OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel ShrincsGolfCandidate.Bgs4.Security.WaveD

/-- State the physical price here so the binding interface can be imported
before the adaptive game. This expression unfolds to PkE.nC. -/
private theorem mass_chain (g : Node) :
    Pr[fun x : BitVec 256 => chainNodeOf x = g | $ᵗ BitVec 256] ≤
      fr 1 CHAIN_RADIX + fr 1 (2 ^ 185) := by
  apply S2795.Red.frac_mass_le HI_A (by decide) (by decide) 121 7 rfl
    (g.toNat % 2 ^ 121) (g.toNat / 2 ^ 121)
  intro x hx
  subst hx
  apply S2795.Red.frac_red_fields
  rw [chainNodeOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h := (x.extractLsb' 0 121).isLt
  have b := Nat.mod_lt (x.extractLsb' 128 64).toNat (by decide : 0 < HI_A)
  unfold HI_A at *
  omega

/-- The built fresh-answer price, with no factor for the nine absorbers. -/
theorem fresh_chain (q : Query) (target : Addr → Node) :
    Pr[fun y => ∃ u, AtStep q u ∧ chainNodeOf y = target u | $ᵗ BitVec 256] ≤
      fr 1 CHAIN_RADIX + fr 1 (2 ^ 185) := by
  by_cases hu : ∃ u, AtStep q u
  · obtain ⟨u,hu⟩ := hu
    refine (probEvent_mono fun y _ hy => ?_).trans (mass_chain (target u))
    obtain ⟨t,ht,hit⟩ := hy
    rwa [unique_target hu ht]
  · rw [probEvent_eq_zero_iff.mpr fun _ _ ⟨u,ha,_⟩ => hu ⟨u,ha⟩]
    exact bot_le






end Row
end ShrincsGolfCandidate.S54F
