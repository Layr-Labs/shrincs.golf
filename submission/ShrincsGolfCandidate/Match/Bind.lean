-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CosetNTT
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.SkelScheme
import ShrincsGolfCandidate.S2795.RedHt

/-!
# Binding of matched trees (`Bind.lean`)

`climb_back`: a matched path read backwards, for any queries `ask`, any number `n` of hashed levels and any rule `sib` that makes a sibling from the
node next to it. The row determines the chain-specific upper bound. `verifyLayerM_eq` splits the verifier of `SkelScheme.lean`. One layer is in `Bind2Ht.lean`.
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
def Kn (sw : SWords) (l tree lf c st : Nat) : Prop := ∃ ds, sw l tree lf = some ds ∧ htWidth l c - 1 - ds.getD c 0 ≤ st

/-! ### One leaf -/

section

theorem row_width (l : Fin 4) (c : Nat) :
    (S54F.package91 l).width c = htWidth l c := by fin_cases l <;> rfl

theorem row_top (l : Fin 4) (c : Nat) :
    (S54F.package91 l).top c = htWidth l c - 1 := by rw [S54F.Row.top, row_width]

theorem list_eq {xs ys : List Nat} {n : Nat} (hx : xs.length = n) (hy : ys.length = n)
    (h : ∀ i < n, xs.getD i 0 = ys.getD i 0) : xs = ys := by
  apply List.ext_getElem (hx.trans hy.symm)
  intro i hi hj
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some] using h i (hi.trans_eq hx)

/-! ### One layer -/

theorem auth0Strip_join {l rem c : Nat} {x : Node} (hc : c < htCarryT l) (h : auth0Join l rem c = some x) : auth0Strip l x = (rem, c) := by
  unfold auth0Join at h
  dsimp only at h
  split_ifs at h with hv
  rw [← Option.some.inj h, auth0Strip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hv ((leafRadix_le l).trans (by decide))), Nat.mul_comm, Nat.mul_add_div (by omega),
    Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc, Nat.add_zero]

theorem wotsOK_getD {l : Nat} {ds : List Nat} (h : WotsOK l ds) (c : Nat) :
    ds.getD c 0 ≤ (Fold.row l).top c := by
  by_cases hc : c < ds.length
  · have hb := h.2.1 c (hc.trans_eq h.1)
    dsimp only at hb
    unfold S54F.Row.top
    omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; exact Nat.zero_le _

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

theorem unrankWots_bij {l : Nat} (hl : l < 4) :
    Set.BijOn (unrankWots l) (Set.Iio (N_HTX l)) {v | WotsOK l v} :=
  Bud.unrankWots_bij hl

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

/-! Identification of the disclosure experiment's search with the signer's
two physical search contexts and its actual split-cut word order. -/
namespace ShrincsGolfCandidate.S2769.CosetNTT
open S2769 S2769.Scheme ShrincsGolf OracleComp OracleSpec S2795.Wire
open S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind)
open S54F
set_option maxHeartbeats 800000
variable {l : Fin 4}

theorem ht_lower (layer tree : Nat) (ends : List (List Node)) :
    Lower (htCtx layer tree ends) where
  ask := by
    intro k i n a b
    simp only [low,htCtx]; split <;> apply queryTag_wireCircuit
  finish := by intros; exact onlyQueries_pure _ _

private theorem guard_lower (p r o d i st n x) :
    OnlyQueries low (ftsChainM p r o d i st n x) := by
  induction n generalizing st x with
  | zero => exact onlyQueries_pure _ _
  | succ n ih =>
    rw [ftsChainM]
    exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (queryTag_wireCircuit ..)) fun _ => ih _ _

private theorem save_lower (U p r o d i e x) :
    OnlyQueries low (ftsChainSaveM U p r o d i e x) := by
  unfold ftsChainSaveM
  exact onlyQueries_bind (guard_lower ..) fun _ =>
    onlyQueries_bind (guard_lower ..) fun _ => onlyQueries_pure _ _

theorem fts_lower (p : Nat) (tops : List (Node × Node)) (ds : List Nat) :
    Lower (ftsCtx p tops ds) where
  ask := by
    intro k i n a b
    simp only [low,ftsCtx]; split <;> apply queryTag_wireCircuit
  finish := by
    intro k i a
    simp only [ftsCtx]; split <;> first | apply save_lower | exact onlyQueries_pure _ _

def takes (l : Fin 4) (i : Fin (total l)) : Prop := skipOK l (unrankWots l i) = true
instance (l : Fin 4) : DecidablePred (takes l) := by unfold takes; infer_instance

abbrev GoodIndex (l : Fin 4) := {i : Fin (total l) // takes l i}
abbrev BadIndex (l : Fin 4) := {i : Fin (total l) // ¬ takes l i}

theorem word_vec (w : (package91 l).Vec) :
    (fun i => (List.ofFn w).getD i 0) = (package91 l).vec w := by
  funext i
  by_cases hi : i < (package91 l).size
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn, Row.vec, dif_pos hi]
  · simp [Row.vec,hi,List.getD_eq_getElem?_getD]

theorem word_iff (w : (package91 l).Vec) :
    w ∈ (package91 l).goodWords ↔ WotsOK l (List.ofFn w) ∧ skipOK l (List.ofFn w) := by
  rw [Row.mem_good,wotsOK_iff,skipOK_iff,word_vec,List.length_ofFn,eq_self,true_and]
  rfl

private def vectorAt (i : GoodIndex l) : (package91 l).Vec := fun c =>
  (unrankWots l i.val).getD c 0

private theorem toList_vectorAt (i : GoodIndex l) :
    List.ofFn (vectorAt i) = unrankWots l i.val := by
  have h := (wotsOK_iff l _).mp (Bud.unrankWots_ok l.isLt i.val.isLt)
  apply List.ext_getElem (List.length_ofFn.trans h.1.symm)
  intro j hj hk
  rw [List.getElem_ofFn]
  exact List.getD_eq_getElem _ _ hk

private def acceptedAt (i : GoodIndex l) : HTWord l :=
  ⟨vectorAt i, (word_iff _).mpr (by
    rw [toList_vectorAt]
    exact ⟨Bud.unrankWots_ok l.isLt i.val.isLt,i.property⟩)⟩

noncomputable def indexEquiv (l : Fin 4) : GoodIndex l ≃ HTWord l :=
  Equiv.ofBijective acceptedAt (by
    constructor
    · intro i j e
      apply Subtype.ext
      apply Fin.ext
      apply Bud.unrankWots_inj l.isLt i.val.isLt j.val.isLt
      rw [← toList_vectorAt,← toList_vectorAt j]
      exact congrArg List.ofFn (congrArg Subtype.val e)
    · intro w
      obtain ⟨hw,hk⟩ := (word_iff _).mp w.property
      obtain ⟨i,hi,he⟩ := (Bind.unrankWots_bij l.isLt).2.2 hw
      let z : GoodIndex l := ⟨⟨i,hi⟩,show skipOK l (unrankWots l i) = true by rw [he]; exact hk⟩
      exact ⟨z,Subtype.ext (List.ofFn_injective ((toList_vectorAt z).trans he))⟩)

noncomputable def refusedEquiv (l : Fin 4) : BadIndex l ≃ Fin (total l - good l) :=
  Fintype.equivOfCardEq (by
    have h := Fintype.card_congr (Equiv.sumCompl (takes l))
    rw [Fintype.card_sum,Fintype.card_congr (indexEquiv l),Fintype.card_coe,good_eq,
      Fintype.card_fin] at h
    rw [Fintype.card_fin]
    exact (Nat.add_sub_cancel_left (good l) _).symm.trans (congrArg (· - good l) h))

noncomputable def signerRank (l : Fin 4) : Rank l :=
  ((Equiv.sumCompl (takes l)).symm.trans
    (Equiv.sumCongr (indexEquiv l) (refusedEquiv l))).trans (Equiv.sumComm _ _)

theorem signerRank_good (w : HTWord l) :
    unrankWots l ((signerRank l).symm (.inr w)) = List.ofFn w.val := by
  obtain ⟨i,rfl⟩ := (indexEquiv l).surjective w
  simp only [signerRank,Equiv.symm_trans_apply,Equiv.sumComm_symm,Equiv.sumComm_apply,
    Sum.swap_inr,Equiv.sumCongr_symm,Equiv.sumCongr_apply,Sum.map_inl,Equiv.symm_apply_apply,
    Equiv.symm_symm,Equiv.sumCompl_apply_inl]
  exact (toList_vectorAt i).symm

theorem signerRank_bad (i : Fin (total l - good l)) :
    skipOK l (unrankWots l ((signerRank l).symm (.inl i))) = false := by
  exact Bool.eq_false_iff.mpr ((refusedEquiv l).symm i).property

private theorem decode_low (r : Rank l) (y : Code l) :
    hWotsX ((decode r).symm y) = (match y.2 with
    | .inl k => 124275 * (carry l * total l) + k.val
    | .inr (m,c,i) => (r.symm i).val + total l * c.val + (carry l * total l) * m.val) := by
  rw [Bud.hWotsX_eq]
  let bits : BitVec 256 ≃ Fin (2^112 * 2^144) :=
    (show BitVec 256 ≃ Fin (2^256) from ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩).trans
      (finCongr (by decide +kernel))
  change ((bits.trans finProdFinEquiv.symm) ((decode r).symm y)).2.val = _
  rw [decode]
  dsimp only
  rw [Equiv.symm_trans_apply,Equiv.apply_symm_apply]
  rcases y with ⟨u,k|⟨m,c,i⟩⟩ <;> rfl

private theorem target_code (r : Rank l) (cr : Fin (carry l)) (y : Code l) :
    decodeHWotsTarget l cr ((decode r).symm y) = (match y.2 with
      | .inl _ => none
      | .inr (_,c,i) => if c = cr then some (unrankWots l (r.symm i)) else none) := by
  rw [decodeHWotsTarget,decodeHWots,decode_low]
  simp only [K_HIT_144,← show carry l = htCarryT l from rfl,← show total l = N_HTX l from rfl]
  rcases y with ⟨u,k|⟨m,c,i⟩⟩
  · simp [Nat.mul_assoc]
  · dsimp only
    have hm := (finProdFinEquiv (m,finProdFinEquiv (c,r.symm i))).isLt
    rw [finProdFinEquiv_apply_val,finProdFinEquiv_apply_val,← Nat.mul_assoc 124275] at hm
    simp only [if_pos hm]
    have ht : 0 < total l := (Nat.zero_le _).trans_lt (r.symm i).isLt
    rw [show (r.symm i).val + total l * c.val + (carry l * total l) * m.val =
      (r.symm i).val + total l * (c.val + carry l * m.val) by ring]
    change (if (_ / total l % carry l) = cr.val then some (unrankWots l (_ % total l)) else none) = _
    rw [Nat.add_mul_div_left _ _ ht,Nat.div_eq_of_lt (r.symm i).isLt,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt c.isLt,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (r.symm i).isLt]
    simp only [Fin.val_inj]

theorem signer_code (cr : Fin (carry l)) (u : BitVec 256) :
    let ds := decodeHWotsTarget l cr u
    let x := decode (signerRank l) u
    ds.any (skipOK l) = (payload cr x).isSome ∧
    ds.any (fun v => !skipOK l v) = skip cr x ∧
    ∀ w, payload cr x = some w → ds = some (List.ofFn w.val) := by
  obtain ⟨y,rfl⟩ := (decode (signerRank l)).symm.surjective u
  dsimp only
  rw [target_code,Equiv.apply_symm_apply]
  rcases y with ⟨u,k|⟨m,c,i|w⟩⟩
  · simp [payload,skip]
  · by_cases h : c = cr <;> simp [h,payload,skip,signerRank_bad]
  · have hw := ((word_iff w.val).mp w.property).2
    by_cases h : c = cr <;> simp [h,payload,skip,signerRank_good,hw]

theorem signer_judge (cr : Fin (carry l)) :
    accU (skipOK l) l cr = judge (decode (signerRank l)) cr := by
  exact congrArg₂ Judge.mk (funext fun u => (signer_code cr u).1)
    (funext fun u => (signer_code cr u).2.1)

/-- The signer tests the actual carry and skip rule, then rereads the first
winning pair. Every accepted answer decodes to the very list being opened. -/
def signerSearch (t : Fin (2^64)) (g : Hash) (s : Search l) (i : Leaf l) :=
  evalWithAnswerFn g (fullU (Scheme.upCtx s.c s.k l t i) (accU (skipOK l) l s.cr)
    (.join s.b s.n s.left s.right) s.k)

theorem signer_winner (t : Fin (2^64)) (h : Hash) (a : Raw l) (s : Search l) (i : Leaf l) :
    signerSearch t (install t h a) s i =
    winner (s.engine t i h) (coded (decode (signerRank l)) a i) := by
  rw [signerSearch,signer_judge]
  exact congrArg Prod.fst (actual_eq t h (signerRank l) s i a)

theorem signer_selected (t : Fin (2^64)) (h : Hash) (a : Raw l) (s : Search l) (i : Leaf l)
    (p : Pair) (ok : signerSearch t (install t h a) s i = some p) :
    ∃ w, selected (s.engine t i h) (coded (decode (signerRank l)) a i) = some w ∧
      decodeHWotsTarget l s.cr (install t h a (wireHWots l t i 0 p.1.val p.2.val)) =
        some (List.ofFn w.val) := by
  rw [signer_winner] at ok
  have good := accepted (s.engine t i h) (coded (decode (signerRank l)) a i) _ _ _ p ok
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp good
  refine ⟨w,by rw [selected,ok]; exact hw,?_⟩
  erw [read t h a i (key p)]
  exact (signer_code s.cr (a i (key p))).2.2 w hw

/-- Fail-early trace with actual fullU acceptance, refusal, and reread. The
padding words at failed leaves contribute no openings. -/
theorem signer_two_visits (t : Fin (2^64)) (h : Hash) (a : Raw l) (s : Leaf l → Search l)
    (pad : Sheet l) (post : Post l) (co : Coef l) (i j : Leaf l) (p : Pair)
    (ok : signerSearch t (install t h a) (s i) i = some p)
    (fail : signerSearch t (install t h a) (s j) j = none) :
    ∃ w : HTWord l,
      decodeHWotsTarget l (s i).cr (install t h a (wireHWots l t i 0 p.1.val p.2.val)) =
        some (List.ofFn w.val) ∧
      let y : Response l := some (w, opening post co i w)
      let log := run (engines t h s) (coded (decode (signerRank l)) a,pad) post co
        (revisit i j) (fun _ => none)
      log = [(⟨i,true,true⟩,y),(⟨j,true,false⟩,none),(⟨i,true,false⟩,y),(⟨i,true,true⟩,y)] ∧
      known log = Finset.univ.filter (fun q : Pos l => q.1 = i ∧ depth w q.2 = 0) ∧
      (known log).card < D l := by
  obtain ⟨w,hw,eq⟩ := signer_selected t h a (s i) i p ok
  rw [signer_winner] at fail
  exact ⟨w,eq,two_visits (engines t h s) (coded (decode (signerRank l)) a,pad) post co i j w hw fail⟩

end ShrincsGolfCandidate.S2769.CosetNTT
