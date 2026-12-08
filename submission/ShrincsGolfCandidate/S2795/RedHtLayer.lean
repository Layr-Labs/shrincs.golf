import ShrincsGolfCandidate.S2795.RedHt

/-!
# Hypertree extraction, one layer (`RedHtLayer.lean`)

`layer_back`: if layer `l` of the verifier ends in the honest pair (layer 3: the height-8 child of the root), then there is a strike, or
everything in it is what the signer sent (`LayerOk`): the pair it checks, the counter, the chain values, the remainder of the lowest path
node, and the sent path. The carry that the counter hash gives is then the carry of the honest lowest node, so another counter would be a strike.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-! ### Decoders -/

theorem merkleRadix_lt' (e : Nat) : MERKLE_RADIX e < 2 ^ 129 := (merkleRadix_lt e).trans (by norm_num)

theorem decodeHWots_spec {l : Fin 4} {a : BitVec 256} {ds : List Nat} {c : Nat} (hd : decodeHWots l.val a = some (ds, c)) :
    WotsOK l.val ds ∧ c < htCarryT l.val := by
  unfold decodeHWots at hd
  dsimp only at hd
  split_ifs at hd with h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hd)
  have hN : 0 < N_HTX l.val := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at h; omega
  exact ⟨unrankWots_ok l.isLt (Nat.mod_lt _ hN), Nat.mod_lt _ (by unfold htCarryT; split <;> decide)⟩

theorem wotsOK_getD {l : Nat} {ds : List Nat} (h : WotsOK l ds) (c : Nat) : ds.getD c 0 ≤ htW l - 1 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hc : c < ds.length
  · rw [List.getElem?_eq_getElem hc, Option.getD_some]; have := h.2.1 _ (List.getElem_mem hc); omega
  · rw [List.getElem?_eq_none (by omega), Option.getD_none]; exact Nat.zero_le _

/-- Remainder and carry are read back from the joined node. -/
theorem strip_join {T R rem c : Nat} (hR : R < 2 ^ 129) (hc : c < T) (h : rem * T + c < R) :
    ((BitVec.ofNat 129 (rem * T + c)).toNat / T, (BitVec.ofNat 129 (rem * T + c)).toNat % T) = (rem, c) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h.trans hR), Nat.mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc, Nat.add_zero]

theorem auth0Strip_join {l rem c : Nat} {x : Node} (hc : c < htCarryT l) (h : auth0Join l rem c = some x) : auth0Strip l x = (rem, c) := by
  unfold auth0Join at h
  dsimp only at h
  by_cases hl : l = 0 ∨ l = 2
  · rw [if_pos hl] at h; split_ifs at h with hv; rw [← Option.some.inj h]; exact strip_join (merkleRadix_lt' 1) hc hv
  · rw [if_neg hl] at h; split_ifs at h with hv; rw [← Option.some.inj h]; exact strip_join (merkleRadix_lt' 0) hc hv

theorem authTopStrip_join {rem c b : Nat} {x : Node} (hc : c < HMSG_T) (hb : b < 2) (h : authTopJoin rem c b = some x) : authTopStrip x = (rem, c) := by
  unfold authTopJoin at h
  dsimp only at h
  split_ifs at h with hv
  rw [← Option.some.inj h]
  have hlt := hv.trans (merkleRadix_lt' 1)
  unfold authTopStrip
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  refine Prod.ext ?_ ?_
  · have h1 : ((2 * rem + b) * HMSG_T + c) / (2 * HMSG_T) = ((2 * rem + b) * HMSG_T + c) / HMSG_T / 2 := by
      rw [Nat.mul_comm 2 HMSG_T, Nat.div_div_eq_div_mul]
    rw [h1, Nat.mul_comm (2 * rem + b) HMSG_T, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hc, Nat.add_zero]
    omega
  · rw [Nat.mul_comm (2 * rem + b) HMSG_T, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

/-! ### The verifier's layer in parts -/

/-- Path that the verifier uses, from the lowest node `a0`. -/
def layerPath (p : HTPos) (sg : ParsedSig) (l : Nat) (a0 : Node) : List Node :=
  a0 :: (List.range (singleLen p l)).map (fun j => sg.node (singleOff p l + j)) ++
    (List.range (htDbl l)).map fun j => sg.node (dblOff l + j)

/-- Hashed levels of the verifier above a leaf (for layer 3, up to height 8). -/
def layerN (p : HTPos) (l : Nat) : Nat := htHeight l - shallow l (p.leafAt l) - 1

/-- Number of path entries used by `verifyLayerM` (all of `authPath` for `l < 3`, and all except the top sibling for `l = 3`). -/
def layerUsed (p : HTPos) (l : Nat) : Nat := if l = 3 then layerN p 3 else htHeight l - shallow l (p.leafAt l)

/-- Second half of `verifyLayerM`. -/
def layerRestM (p : HTPos) (sg : ParsedSig) (l : Nat) (ds : List Nat) (a0 : Node) : OracleComp HashSpec (Option (Node × Node)) :=
  leafEndsM l (htTree l p.nat) (p.leafAt l) ds (fun c => sg.chainLike (1 + htChainOff l + c)) >>= fun ends =>
  repHashM (htLeafExtra l) (wireWotsLeaf l (htTree l p.nat) (p.leafAt l) ends) (wireWotsLeafRep l (htTree l p.nat) (p.leafAt l)) >>= fun la =>
  htVerifyClimbM l (htTree l p.nat) (layerN p l) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l)) (merkleNodeOf (htLeafExtra l) la) 0
    (layerPath p sg l a0) >>= fun x =>
  if l = 3 then pure (some (x.1, 0))
  else pure (some (order (leafIdx l (p.leafAt l) / 2 ^ layerN p l) x.1 ((layerPath p sg l a0).getD (layerN p l) 0)))

theorem verifyLayerM_eq (p : HTPos) (sg : ParsedSig) (l : Fin 4) (msg : Node × Node) : verifyLayerM p sg l.val msg =
    (hQuery (wotsQuery (wotsLeafAt l p) (sg.ctr l) msg.1 msg.2) >>= fun a => match decodeHWots l.val a with
      | none => pure none
      | some (ds, c) => match auth0Join l.val (sg.auth0Rem l) c with
        | none => pure none
        | some a0 => layerRestM p sg l.val ds a0) := by
  have e1 : (if h : l.val < 4 then sg.ctr ⟨l.val, h⟩ else 0) = sg.ctr l := dif_pos l.isLt
  have e2 : sg.carried (l.val + 1) = sg.auth0Rem l := by simp [ParsedSig.carried]
  unfold verifyLayerM
  dsimp only
  rw [e1, e2]
  rfl

section
variable {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {sw : Words} {sc : Ctrs} {Q : Query → Prop}

/-- Layer `l` of the signature `sg` is what the signer sent, and it signs `msg`. -/
structure LayerOk (v : CircuitVals) (sw : Words) (sc : Ctrs) (p : HTPos) (sg : ParsedSig) (l : Fin 4) (msg : Node × Node) : Prop where
  pair : msg = msgPair v (wotsLeafAt l p)
  ctr : sg.ctr l = sc (wotsLeafAt l p)
  word : ∃ ds, sw (wotsLeafAt l p) = some ds ∧
    (List.range (htL l.val)).map (fun c => sg.chainLike (1 + htChainOff l.val + c)) = openedAt v l (treeAt l p) (wotsLeafAt l p).leaf ds
  rem : sg.auth0Rem l = (auth0Strip l.val (labelNode v (.inr (auth0Site (wotsLeafAt l p))))).1
  path : (layerPath p sg l.val (labelNode v (.inr (auth0Site (wotsLeafAt l p))))).take (layerUsed p l.val) =
    (authPath ((List.range (htHeight l.val)).map (htRow v l (treeAt l p))) l.val (p.leafAt l.val)).take (layerUsed p l.val)

/-- What the end of layer `l` must be: the pair that the next layer signs, or the height-8 child of the public root for layer 3. -/
def EndGood (v : CircuitVals) (p : HTPos) (l : Fin 4) (out : Node × Node) : Prop :=
  if l.val = 3 then HtEq v 3 ⟨0, by decide⟩ 8 (topHalf p.lf3.val) out.1
  else out = (htVal v l (treeAt l p) (htHeight l.val - 1) 0, htVal v l (treeAt l p) (htHeight l.val - 1) 1)

theorem htEq_iff {l : Fin 4} {tree : TreeN l.val} {k i : Nat} {x : Node} (hk : k ≤ htHeight l.val) (hi : i < htWidth l.val k) :
    HtEq v l tree k i x ↔ x = htVal v l tree k i := by
  rw [htVal_eq l tree hk hi]; exact ⟨fun ⟨_, _, e⟩ => e, fun e => ⟨hk, hi, e⟩⟩

theorem singleLen_eq (p : HTPos) (l : Fin 4) : 1 + singleLen p l.val + htDbl l.val = htHeight l.val - shallow l.val (p.leafAt l.val) := by
  have hs := shallow_le l.val (p.leafAt l.val)
  have hf := HTPos.leafAt_lt p l.isLt
  unfold singleLen
  obtain ⟨l, hl⟩ := l
  dsimp only at *
  interval_cases l
  · have : shallow 0 (p.leafAt 0) = 0 := if_neg (by change ¬ 512 ≤ _; exact Nat.not_le.2 hf)
    rw [this]; rfl
  · change 1 + (10 - _ - 1 - 8) + 8 = 10 - _; omega
  · have : shallow 2 (p.leafAt 2) = 0 := if_neg (by change ¬ 512 ≤ _; exact Nat.not_le.2 hf)
    rw [this]; rfl
  · change 1 + (9 - _ - 1 - 7) + 7 = 9 - _; omega

theorem layerPath_length (p : HTPos) (sg : ParsedSig) (l : Fin 4) (a0 : Node) :
    (layerPath p sg l.val a0).length = htHeight l.val - shallow l.val (p.leafAt l.val) := by
  rw [← singleLen_eq p l]; simp [layerPath]; omega

theorem layerUsed_le (p : HTPos) (l : Fin 4) : layerUsed p l.val ≤ htHeight l.val - shallow l.val (p.leafAt l.val) := by
  unfold layerUsed layerN; split_ifs with h3
  · rw [h3]; omega
  · exact le_rfl

/-- The public root. Layer 3 has one tree. -/
theorem rawOk_top (t : TreeN (3 : Fin 4).val) {x : BitVec 256} (hx : pkRootOf x = pkRootOf (v.av topRootSite)) : RawOk v 3 t 8 0 x := by
  obtain rfl : t = ⟨0, by decide⟩ := Fin.ext (by have := t.isLt; change _ < 1 at this; change _ = 0; omega)
  refine ⟨by decide, by decide, ?_⟩
  change matchesSite v topRootSite x
  rw [matchesSite, if_pos rfl]; exact hx

/-- Leaf node and path, from the end of the layer. -/
theorem layer_path_back (hn : ¬ Strike h v sd sw sc Q) (p : HTPos) (sg : ParsedSig) (l : Fin 4) {ds : List Nat} {a0 : Node}
    {out : Node × Node} (hw : Within h Q (layerRestM p sg l.val ds a0))
    (ho : evalWithAnswerFn h (layerRestM p sg l.val ds a0) = some out) (hg : EndGood v p l out) :
    HtEq v l (treeAt l p) (shallow l.val (p.leafAt l.val)) (leafIdx l.val (p.leafAt l.val))
      (merkleNodeOf (htLeafExtra l.val) (evalWithAnswerFn h (repHashM (htLeafExtra l.val)
        (wireWotsLeaf l.val (htTree l.val p.nat) (p.leafAt l.val)
          (evalWithAnswerFn h (leafEndsM l.val (htTree l.val p.nat) (p.leafAt l.val) ds fun c => sg.chainLike (1 + htChainOff l.val + c))))
        (wireWotsLeafRep l.val (htTree l.val p.nat) (p.leafAt l.val))))) ∧
    ∀ j < layerUsed p l.val, HtEq v l (treeAt l p) (shallow l.val (p.leafAt l.val) + j)
      (leafIdx l.val (p.leafAt l.val) / 2 ^ j ^^^ 1) ((layerPath p sg l.val a0).getD j 0) := by
  have hf := HTPos.leafAt_lt p l.isLt
  have hs := shallow_le l.val (p.leafAt l.val)
  have hH := htHeight_cases l.val
  have hi := leafIdx_lt hf
  have hlt := leafIdx_div_lt hf
  rw [layerRestM, within_bind, within_bind, within_bind] at hw
  rw [layerRestM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_bind] at ho
  obtain ⟨_, _, hwc, _⟩ := hw
  generalize merkleNodeOf (htLeafExtra l.val) (evalWithAnswerFn h (repHashM _ _ _)) = nd at hwc ho ⊢
  generalize hN : layerN p l.val = n at hwc ho
  have hN' : htHeight l.val - shallow l.val (p.leafAt l.val) - 1 = n := hN
  have hU : layerUsed p l.val = if l.val = 3 then n else htHeight l.val - shallow l.val (p.leafAt l.val) := by
    unfold layerUsed; split_ifs with h3
    · rw [← hN, h3]
    · rfl
  generalize hs_eq : shallow l.val (p.leafAt l.val) = s at *
  generalize hidx_eq : leafIdx l.val (p.leafAt l.val) = idx at *
  generalize layerPath p sg l.val a0 = path at *
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 := hlt (m + 1) (by omega)
  rw [show s + (m + 1) = htHeight l.val - 1 by omega, htWidth_top] at h2
  unfold EndGood at hg
  by_cases h3 : l.val = 3
  · obtain rfl : l = 3 := Fin.ext h3
    rw [if_pos h3] at ho hg hU
    rw [evalWithAnswerFn_pure] at ho
    rw [← Option.some.inj ho] at hg
    have ht3 : treeAt 3 p = ⟨0, by decide⟩ := Fin.ext (by have := (treeAt 3 p).isLt; change _ < 1 at this; change _ = 0; omega)
    have hH3 : htHeight (3 : Fin 4).val = 9 := rfl
    have h8 : s + m + 1 = 8 := by omega
    have htop : topHalf p.lf3.val = idx / 2 ^ (m + 1) := by
      change leafIdx 3 (p.leafAt 3) / 2 ^ (8 - shallow 3 (p.leafAt 3)) = idx / 2 ^ (m + 1)
      rw [show shallow 3 (p.leafAt 3) = s from hs_eq, show leafIdx 3 (p.leafAt 3) = idx from hidx_eq]
      congr 2; omega
    rw [← ht3, htop, ← h8, climb_fst] at hg
    have hc : idx / 2 ^ (m + 1) < htCalls 3 (s + m) := by
      rw [← htWidth_succ (by omega), h8, show htWidth 3 8 = 2 by decide]; exact h2
    obtain ⟨a, b⟩ := climb_back_ht hn 3 (treeAt 3 p) m s idx nd 0 path hi hwc (rawOk_of_eq hc (by omega) hg)
    exact ⟨a, fun j hj => b j (by rw [hU] at hj; omega)⟩
  · rw [if_neg h3] at ho hg hU
    rw [evalWithAnswerFn_pure] at ho
    rw [← Option.some.inj ho] at hg
    have e0 : idx / 2 ^ (m + 1) / 2 = 0 := Nat.div_eq_of_lt h2
    have hw2 := htWidth_top l.val
    obtain ⟨ka, kb⟩ := order_back (f := HtEq v l (treeAt l p) (htHeight l.val - 1)) (idx := idx / 2 ^ (m + 1))
      ((htEq_iff (by omega) (by omega)).2 (by rw [e0]; exact congrArg Prod.fst hg))
      ((htEq_iff (by omega) (by omega)).2 (by rw [e0]; exact congrArg Prod.snd hg))
    rw [climb_fst, show htHeight l.val - 1 = s + m + 1 by omega] at ka
    have hc : idx / 2 ^ (m + 1) < htCalls l.val (s + m) := by
      rw [← htWidth_succ (by omega), show s + m + 1 = htHeight l.val - 1 by omega, hw2]; exact h2
    obtain ⟨a, b⟩ := climb_back_ht hn l (treeAt l p) m s idx nd 0 path hi hwc (rawOk_of_eq hc (by omega) ka)
    refine ⟨a, fun j hj => ?_⟩
    rw [hU] at hj
    rcases Nat.lt_or_ge m j with hj' | hj'
    · obtain rfl : j = m + 1 := by omega
      rw [show s + (m + 1) = htHeight l.val - 1 by omega]; exact kb
    · exact b j hj'

/-- **One layer read backwards.** -/
theorem layer_back (hn : ¬ Strike h v sd sw sc Q) (hv : ∀ w ds, sw w = some ds → WotsOK w.l.val ds) (p : HTPos) (sg : ParsedSig)
    (l : Fin 4) (msg : Node × Node) {out : Node × Node} (h24 : sg.ctr l < 2 ^ 24) (h24' : (sw (wotsLeafAt l p)).isSome → sc (wotsLeafAt l p) < 2 ^ 24)
    (hw : Within h Q (verifyLayerM p sg l.val msg)) (ho : evalWithAnswerFn h (verifyLayerM p sg l.val msg) = some out)
    (hg : EndGood v p l out) : LayerOk v sw sc p sg l msg := by
  have hf := HTPos.leafAt_lt p l.isLt
  rw [verifyLayerM_eq, within_bind, within_hQuery, evalWithAnswerFn_hQuery] at hw
  rw [verifyLayerM_eq, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at ho
  obtain ⟨hq, hw⟩ := hw
  rcases hdec : decodeHWots l.val (h (wotsQuery (wotsLeafAt l p) (sg.ctr l) msg.1 msg.2)) with _ | ⟨ds, c⟩
  · rw [hdec] at ho; cases ho
  rw [hdec] at ho hw
  dsimp only at ho hw
  rcases hj : auth0Join l.val (sg.auth0Rem l) c with _ | a0
  · rw [hj] at ho; cases ho
  rw [hj] at ho hw
  dsimp only at ho hw
  obtain ⟨hds, hc⟩ := decodeHWots_spec hdec
  obtain ⟨hleaf, hpath⟩ := layer_path_back hn p sg l hw ho hg
  -- the chains
  rw [layerRestM, within_bind, within_bind] at hw
  have hs := shallow_lt l.val (p.leafAt l.val)
  obtain ⟨_, _, hleaf⟩ := hleaf
  have hN := htNode_leaf l (treeAt l p) ⟨p.leafAt l.val, hf⟩ hs.le
  have hch := leaf_back hn l (treeAt l p) ⟨p.leafAt l.val, hf⟩ (wotsOK_getD hds) hw.1 hw.2.1 (hleaf.trans (congrArg (fun s => labelNode v (.inr s)) hN))
  have hsw : sw (wotsLeafAt l p) = some ds := word_back hv hds fun c => (hch c).2
  -- the lowest node and the counter
  have hUpos : 0 < layerUsed p l.val := by
    have hH := htHeight_cases l.val; have hsl := shallow_le l.val (p.leafAt l.val)
    unfold layerUsed layerN; split_ifs with h3
    · have : shallow 3 (p.leafAt 3) ≤ 1 := by rw [← h3]; exact hsl
      change 0 < 9 - shallow 3 (p.leafAt 3) - 1; omega
    · omega
  have e0 : a0 = labelNode v (.inr (auth0Site (wotsLeafAt l p))) := by
    have := hpath 0 hUpos
    rw [pow_zero, Nat.div_one, Nat.add_zero] at this
    obtain ⟨_, _, e⟩ := this
    exact e
  have hst := auth0Strip_join hc hj
  rw [e0] at hst
  have hcall : wotsQuery (wotsLeafAt l p) (sg.ctr l) msg.1 msg.2 = signedCall v sc (wotsLeafAt l p) := by
    by_contra hne
    refine hn (.inr ⟨wotsLeafAt l p, sg.ctr l, msg, hq, hne, ds, hsw, ?_⟩)
    have hca : auth0CarryOf v (wotsLeafAt l p) = c := congrArg Prod.snd hst
    unfold decodeHWotsTarget
    rw [show (wotsLeafAt l p).l.val = l.val from rfl, hdec, hca]
    exact if_pos rfl
  obtain ⟨_, e1, e2, e3⟩ := wotsQuery_inj h24 (h24' (by rw [hsw]; rfl)) hcall
  refine ⟨Prod.ext e2 e3, e1, ⟨ds, hsw, ?_⟩, (congrArg Prod.fst hst).symm, ?_⟩
  · rw [← map_finRange]
    exact List.map_congr_left fun c _ => (hch c).1
  · rw [← e0]
    have hlenA : (authPath ((List.range (htHeight l.val)).map (htRow v l (treeAt l p))) l.val (p.leafAt l.val)).length =
        htHeight l.val - shallow l.val (p.leafAt l.val) := by simp [authPath]
    have hle := layerUsed_le p l
    have hlen1 : ((layerPath p sg l.val a0).take (layerUsed p l.val)).length = layerUsed p l.val := by
      rw [List.length_take, layerPath_length, min_eq_left hle]
    have hlen2 : ((authPath ((List.range (htHeight l.val)).map (htRow v l (treeAt l p))) l.val (p.leafAt l.val)).take (layerUsed p l.val)).length = layerUsed p l.val := by
      rw [List.length_take, hlenA, min_eq_left hle]
    refine List.ext_getElem (hlen1.trans hlen2.symm) fun j h1 h2 => ?_
    rw [hlen1] at h1
    have hj_all : j < htHeight l.val - shallow l.val (p.leafAt l.val) := lt_of_lt_of_le h1 hle
    have e := hpath j h1
    have hi : leafIdx l.val (p.leafAt l.val) / 2 ^ j ^^^ 1 < htWidth l.val (shallow l.val (p.leafAt l.val) + j) := e.2.1
    rw [htEq_iff (by omega) hi, ← authPath_getD l (treeAt l p) hf hj_all] at e
    rw [List.getElem_take, List.getElem_take]
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, Option.getD_some, layerPath_length, hlenA, hj_all] using e

end

end ShrincsGolfCandidate.S2795.Red
