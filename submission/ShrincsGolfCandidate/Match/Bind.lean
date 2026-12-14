import ShrincsGolfCandidate.Match.SkelScheme
import ShrincsGolfCandidate.S2795.RedHt

/-!
# Binding of matched trees (`Bind.lean`)

`climb_back`: a matched path read backwards, for any queries `ask`, any number `n` of hashed levels and any rule `sib` that makes a sibling from the
node next to it. `word_back`: the word is the signed one. `verifyLayerM_eq` splits the verifier of `SkelScheme.lean`. One layer is in `Bind2Ht.lean`.
-/

namespace ShrincsGolfCandidate.S2769.Bind

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Fold (FoldOK)
open ShrincsGolfCandidate.S2795.Wire (wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2795.Red (Within within_bind within_hQuery within_seqM order_back eval_seqM_range)
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)

/-! ### A matched path -/

section climb
variable {h : Hash} {Q : Query → Prop} {ask : Nat → Nat → Node → Node → Query} {f : Nat → Nat → Node}

/-- No call of `Q` hits a node of `f` from other children. -/
def NoHit (h : Hash) (Q : Query → Prop) (ask : Nat → Nat → Node → Node → Query) (f : Nat → Nat → Node) : Prop :=
  ∀ k i a b, Q (ask k i a b) → merkleNodeOf (h (ask k i a b)) = f (k + 1) i → a = f k (2 * i) ∧ b = f k (2 * i + 1)

/-- **A matched path read backwards**: the node at the start, and every sibling that the verifier made. -/
theorem climb_back (hn : NoHit h Q ask f) (sib : Nat → Node → Node) : ∀ n k idx cur, Within h Q (climbM ask sib n k idx cur) →
    evalWithAnswerFn h (climbM ask sib n k idx cur) = f (k + n) (idx / 2 ^ n) →
    cur = f k idx ∧ ∀ j < n, sib (k + j) (f (k + j) (idx / 2 ^ j)) = f (k + j) (idx / 2 ^ j ^^^ 1)
  | 0, k, idx, cur, _, e => ⟨by simpa [climbM] using e, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | n + 1, k, idx, cur, hw, e => by
    rw [climbM, within_bind, within_hQuery] at hw
    rw [climbM, evalWithAnswerFn_bind] at e
    obtain ⟨h1, h2⟩ := climb_back hn sib n (k + 1) (idx / 2) _ hw.2 (by
      rw [show k + 1 + n = k + (n + 1) by omega, Nat.div_div_eq_div_mul, ← pow_succ']; exact e)
    obtain ⟨a, b⟩ := hn _ _ _ _ hw.1 h1
    obtain ⟨c, d⟩ := order_back (f := fun i x => x = f k i) a b
    refine ⟨c, fun j hj => ?_⟩
    rcases j with _ | j
    · rw [pow_zero, Nat.div_one, Nat.add_zero, ← c]; exact d
    · have := h2 j (by omega)
      rwa [show k + 1 + j = k + (j + 1) by omega, Nat.div_div_eq_div_mul, ← pow_succ'] at this
end climb

abbrev SWords : Type := Nat → Nat → Nat → Option (List Nat)
abbrev SCtrs : Type := Nat → Nat → Nat → Nat

/-- Chain value `st` is known from the signed word. -/
def Kn (sw : SWords) (l tree lf c st : Nat) : Prop := ∃ ds, sw l tree lf = some ds ∧ htW l - 1 - ds.getD c 0 ≤ st

/-! ### One leaf -/

section
variable {sw : SWords}

theorem eq_of_le_sum : ∀ {u w : List Nat}, List.Forall₂ (· ≤ ·) u w → u.sum = w.sum → u = w
  | [], [], _, _ => rfl
  | a :: u, b :: w, .cons h t, e => by
    have hs : ∀ {u w : List Nat}, List.Forall₂ (· ≤ ·) u w → u.sum ≤ w.sum := fun h => h.sum_le_sum
    have := hs t
    simp only [List.sum_cons] at e
    rw [eq_of_le_sum t (by omega), show a = b by omega]

/-- **The word is the signed one**: every other word needs a chain value before the opened one. -/
theorem word_back (hv : ∀ l tree lf ds, sw l tree lf = some ds → WotsOK l ds) {l tree lf : Nat} (hl : 0 < htL l) {ds : List Nat} (hds : WotsOK l ds)
    (hd : ∀ c < htL l, Kn sw l tree lf c (htW l - 1 - ds.getD c 0)) : sw l tree lf = some ds := by
  obtain ⟨d0, e, _⟩ := hd 0 hl
  have h0 := hv _ _ _ _ e
  rw [e, eq_of_le_sum ?_ (hds.2.2.trans h0.2.2.symm)]
  refine List.forall₂_iff_get.2 ⟨hds.1.trans h0.1.symm, fun i h1 h2 => ?_⟩
  obtain ⟨d1, e', h3⟩ := hd i (hds.1 ▸ h1)
  obtain rfl : d0 = d1 := Option.some.inj (e.symm.trans e')
  have b1 := hds.2.1 _ (List.get_mem ds ⟨i, h1⟩)
  have b2 := h0.2.1 _ (List.get_mem d0 ⟨i, h2⟩)
  have g1 : ds.getD i 0 = ds.get ⟨i, h1⟩ := by simp [List.getD_eq_getElem?_getD, h1]
  have g2 : d0.getD i 0 = d0.get ⟨i, h2⟩ := by simp [List.getD_eq_getElem?_getD, h2]
  rw [g1, g2] at h3
  omega

/-! ### One layer -/

theorem auth0Strip_join {l rem c : Nat} {x : Node} (hc : c < htCarryT l) (h : auth0Join l rem c = some x) : auth0Strip l x = (rem, c) := by
  unfold auth0Join at h
  dsimp only at h
  split_ifs at h with hv
  rw [← Option.some.inj h, auth0Strip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hv ((leafRadix_le l).trans (by decide))), Nat.mul_comm, Nat.mul_add_div (by omega),
    Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc, Nat.add_zero]

theorem wotsOK_getD {l : Nat} {ds : List Nat} (h : WotsOK l ds) (c : Nat) : ds.getD c 0 ≤ htW l - 1 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hc : c < ds.length
  · rw [List.getElem?_eq_getElem hc, Option.getD_some]; have := h.2.1 _ (List.getElem_mem hc); omega
  · rw [List.getElem?_eq_none (by omega), Option.getD_none]; exact Nat.zero_le _

/-- Hashed levels above the nonce node, not counting the root of layer 3. -/
def lvls (l lf : Nat) : Nat := pathLen l lf - 2
/-- Sibling `j` above the nonce node (`j = lvls l lf` is the top one), from the node next to it. -/
def sibOf (p : HTPos) (sg : ParsedSig) (pkSum authTop l j : Nat) (cur : Node) : Node :=
  if l = 3 ∧ j = lvls l (p.leafAt l) then topJoin pkSum authTop cur else sibAt p sg (laySlot p l + j) cur

theorem leafIdx_top : ∀ l < 4, ∀ lf < htN l, leafIdx l lf / 2 ^ (lvls l lf + 1) < 2 ∧ shallow l lf + 1 + lvls l lf = htHeight l - 1 := by
  decide +kernel
theorem leafAt_lt (p : HTPos) : ∀ l < 4, p.leafAt l < htN l
  | 0, _ => p.lf0.isLt
  | 1, _ => p.lf1.isLt
  | 2, _ => p.lf2.isLt
  | 3, _ => p.lf3.isLt

/-- End of the verifier's layer, from the last hashed node `nd`. -/
def topM (p : HTPos) (sg : ParsedSig) (pkSum authTop l : Nat) (nd : Node) : OracleComp HashSpec (Option ((Node × Node) × PublicKey)) :=
  let t := order (leafIdx l (p.leafAt l) / 2 ^ (lvls l (p.leafAt l) + 1)) nd (if l = 3 then topJoin pkSum authTop nd else sibAt p sg (laySlot p l + lvls l (p.leafAt l)) nd)
  if l = 3 then pkChainM t >>= fun root => pure (some ((0, 0), root)) else pure (some (t, 0))

/-- Second half of `verifyLayerM`, from the word `ds` and the sibling leaf `a0`. -/
def restM (p : HTPos) (sg : ParsedSig) (pkSum authTop l : Nat) (ds : List Nat) (a0 : Node) : OracleComp HashSpec (Option ((Node × Node) × PublicKey)) :=
  Fold.foldLeafM l (htTree l p.nat) (p.leafAt l) (sg.non l) ds (fun c => sg.chainLike (1 + htChainOff l + c)) >>= fun la =>
  hQuery (wireHN l (htTree l p.nat) (leafIdx l (p.leafAt l) / 2) (shallow l (p.leafAt l)) 0 (order (leafIdx l (p.leafAt l)) la a0).1
    (order (leafIdx l (p.leafAt l)) la a0).2) >>= fun ans =>
  climbM (fun k i => wireHN l (htTree l p.nat) i k 0) (fun k => sibAt p sg (laySlot p l + (k - shallow l (p.leafAt l) - 1))) (lvls l (p.leafAt l))
    (shallow l (p.leafAt l) + 1) (leafIdx l (p.leafAt l) / 2) (merkleNodeOf ans) >>= topM p sg pkSum authTop l

theorem verifyLayerM_eq (p : HTPos) (sg : ParsedSig) (pkSum authTop l : Nat) (msg : Node × Node) : verifyLayerM p sg pkSum authTop l msg =
    (hQuery (wireHWots l (htTree l p.nat) (p.leafAt l) (if h : l < 4 then sg.ctr ⟨l, h⟩ else 0) msg.1 msg.2) >>= fun a => match decodeHWots l a with
      | none => pure none
      | some (ds, c) => if ¬ FoldOK l ds then pure none else match auth0Join l (sg.carried l) c with
        | none => pure none
        | some a0 => restM p sg pkSum authTop l ds a0) := by
  unfold verifyLayerM
  apply congrArg (fun f : BitVec 256 → OracleComp HashSpec (Option ((Node × Node) × PublicKey)) =>
    hQuery (wireHWots l (htTree l p.nat) (p.leafAt l)
      (if h : l < 4 then sg.ctr ⟨l,h⟩ else 0) msg.1 msg.2) >>= f)
  funext a
  cases decodeHWots l a with
  | none => rfl
  | some v =>
    rcases v with ⟨ds,c⟩
    dsimp only
    split
    · rfl
    · cases auth0Join l (sg.carried l) c <;> rfl

theorem totRow_all : ∀ l < 4, N_HTX l = S2795.Scheme.Counts.totRow (htW l) (htV l) (htLeft l) (htRight l) := by decide +kernel

/-- Ranks and words, one to one. -/
theorem unrankWots_bij {l : Nat} (hl : l < 4) : Set.BijOn (unrankWots l) (Set.Iio (N_HTX l)) {v | WotsOK l v} := by
  have h := S2795.WotsCode.split_bij (htW l) (htLeft l) (htRight l) (htV l)
  rw [← S2795.Scheme.Counts.totRow_eq (by interval_cases l <;> decide), ← totRow_all l hl,
    show htLeft l + htRight l = htL l by unfold htLeft htRight; omega] at h
  exact h

theorem decode_spec {l : Nat} (hl : l < 4) {a : BitVec 256} {ds : List Nat} {c : Nat}
    (hd : decodeHWots l a = some (ds, c)) : WotsOK l ds ∧ c < htCarryT l := by
  have hL : 0 < N_HTX l ∧ 0 < htCarryT l := by interval_cases l <;> decide
  unfold decodeHWots at hd
  dsimp only at hd
  split_ifs at hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hd)
  exact ⟨(unrankWots_bij hl).1 (Nat.mod_lt _ hL.1), Nat.mod_lt _ hL.2⟩

end

end ShrincsGolfCandidate.S2769.Bind
