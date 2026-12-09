import ShrincsGolfCandidate.S2795.RedHtLayer
import ShrincsGolfCandidate.S2795.RedFtsStrike
import ShrincsGolfCandidate.S2795.CodecProof
import ShrincsGolfCandidate.S2795.DigestProof

/-!
# Extraction from a whole signature (`RedHtMain.lean`)

`verify_extract`: if a signature verifies under the honest public root, then the verifier's run contains a strike, or the message hash gives an
accepted digest `g` that the signed digests cover, and the signature is `honestSig r g`: all its bytes are fixed by the salt `r` and by `g`.
`forge_extract` is the strong form: a signature that the signer did not send gives a strike, or a covered digest from a new pair of salt and message.

`honestSig` is written with `mkSig`, as in `signAttemptM`. The hash `h` need not agree with the circuit values `v`.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Security (covL)

/-! ### The honest signature -/

/-- Layer `l` as the signer sends it on the route of `p`. -/
def honestLayer (v : CircuitVals) (sw : Words) (sc : Ctrs) (p : HTPos) (l : Fin 4) : LayerOut where
  ctr := sc (wotsLeafAt l p)
  a0Rem := (auth0Strip l.val (labelNode v (.inr (auth0Site (wotsLeafAt l p))))).1
  chains := openedAt v l (treeAt l p) (wotsLeafAt l p).leaf ((sw (wotsLeafAt l p)).getD [])
  path := authPath ((List.range (htHeight l.val)).map (htRow v l (treeAt l p))) l.val (p.leafAt l.val)
  top := if l.val = 3 then (0, 0) else (htVal v l (treeAt l p) (htHeight l.val - 1) 0, htVal v l (treeAt l p) (htHeight l.val - 1) 1)

/-- Few-time part as the signer sends it: guard value, edges, path (`eval_ftsSignM`). -/
def honestFts (v : CircuitVals) (g : GoodDigest) : Node × List Node × List Node :=
  (guardVal v (posFin g.pos) (g.owner 14) (g.ch.leaf 14) (19 - (g.ch.digits 14).getD 2 0),
    (List.range 15).flatMap fun r => (List.range (roundL r)).map (edgeOut v (posFin g.pos) r (g.owner r) (g.ch.leaf r) (g.ch.digits r)),
    (List.range g.pos.uLog).map fun j => ownerVal v (posFin g.pos) j (g.owner 0 / 2 ^ j ^^^ 1))

/-- The top sibling on the route of `p`. -/
def honestTopSib (v : CircuitVals) (p : HTPos) : Node := labelNode v (.inr (topChild (if topHalf p.lf3.val = 0 then 1 else 0)))

/-- **The signature of digest `g` with salt `r`.** -/
def honestSig (v : CircuitVals) (sw : Words) (sc : Ctrs) (r : RVal) (g : GoodDigest) : ParsedSig :=
  mkSig r (honestTopSib v g.pos) (honestFts v g).1
    (fun l => [honestLayer v sw sc g.pos 0, honestLayer v sw sc g.pos 1, honestLayer v sw sc g.pos 2, honestLayer v sw sc g.pos 3].getD l
      (honestLayer v sw sc g.pos 3)) (honestFts v g).2.1 (honestFts v g).2.2

section
variable {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {sw : Words} {sc : Ctrs} {Q : Query → Prop}

/-- `ftsVerify_extract` with the few-time part in one piece. No agreement of `h` and `v` is needed. -/
theorem fts_part (g : GoodDigest) (p : ParsedSig) (hn : ¬ FtsStrike h v sd sw Q (posFin g.pos)) (hw : Within h Q (ftsVerifyM g p))
    (ho : evalWithAnswerFn h (ftsVerifyM g p) = msgPair v (wotsLeafAt 0 g.pos)) : covL sd g ∧ ftsPart g p = honestFts v g := by
  obtain ⟨hg, he, hp⟩ := fts_back g p hn hw ho
  refine ⟨covL_of_disclosed g (fun r d => (he r d).2) hg.2, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · change p.guard = guardVal ..
    rw [hg.1]; unfold guardVal; rw [dif_pos ⟨gd_owner_last g, choice_leaf_lt g.ch (by decide), Nat.sub_le _ _⟩]; rfl
  · change (List.range 46).map (fun i => p.chainLike (1 + i)) = List.flatMap _ _
    rw [← edgeOff_list, List.map_flatMap]
    simp only [List.flatMap_def]
    congr 1
    refine List.map_congr_left fun r hr => ?_
    have hr := List.mem_range.1 hr
    rw [List.map_map]
    refine List.map_congr_left fun d hd => ?_
    have hd := List.mem_range.1 hd
    have e := (he ⟨r, hr⟩ ⟨d, hd⟩).1
    dsimp only at e
    rw [Function.comp_apply, ← Nat.add_assoc, e]
    unfold edgeOut; rw [dif_pos ⟨hr, gd_owner_lt g hr, hd⟩]
    unfold edgeVal; rw [dif_pos ⟨sib_lt hd (choice_leaf_lt g.ch hr), Nat.sub_le _ _⟩]; rfl
  · refine List.map_congr_left fun j hj => ?_
    obtain ⟨h1, h2, e⟩ := hp j (List.mem_range.1 hj)
    exact (ownEq_iff h1 h2).1 ⟨h1, h2, e⟩

/-! ### The parts fix the signature -/

theorem range_map_add {α : Type} (f : Nat → α) (a b : Nat) : (List.range a).map f ++ (List.range b).map (fun j => f (a + j)) = (List.range (a + b)).map f := by
  rw [List.range_add, List.map_append, List.map_map]; rfl

theorem range_map_five {α : Type} (f : Nat → α) (a b c d e : Nat) : (List.range a).map f ++ (List.range b).map (fun j => f (a + j)) ++
    (List.range c).map (fun j => f (a + b + j)) ++ (List.range d).map (fun j => f (a + b + c + j)) ++ (List.range e).map (fun j => f (a + b + c + d + j)) =
      (List.range (a + b + c + d + e)).map f := by simp only [range_map_add]

/-- The single nodes of layer `l` in the verifier's path. -/
theorem singles_layerPath (p : HTPos) (sg : ParsedSig) (authTop : Node) (l : Fin 4) (a0 : Node) :
    singles l.val (layerPath p sg authTop l.val a0) = (List.range (singleLen p l.val)).map fun j => sg.node (singleOff p l.val + j) := by
  have e : (layerPath p sg authTop l.val a0).length - 1 - htDbl l.val = singleLen p l.val := by
    rw [layerPath_length, ← singleLen_eq]; omega
  unfold singles; rw [e]
  exact List.take_left' (by rw [List.length_map, List.length_range])

/-- The doubled ones. -/
theorem doubles_layerPath (p : HTPos) (sg : ParsedSig) (authTop : Node) (l : Fin 4) (a0 : Node) :
    doubles l.val (layerPath p sg authTop l.val a0) =
      (List.range (htDbl l.val)).map fun j => if l.val = 3 ∧ j + 1 = htDbl l.val then authTop else sg.node (dblOff l.val + j) := by
  have e : (layerPath p sg authTop l.val a0).length - htDbl l.val = 1 + singleLen p l.val := by
    rw [layerPath_length, ← singleLen_eq]; omega
  unfold doubles; rw [e]
  exact List.drop_left' (by rw [List.length_cons, List.length_map, List.length_range, Nat.add_comm])

theorem doubles_low (p : HTPos) (sg : ParsedSig) (authTop : Node) (l : Fin 4) (a0 : Node) (hl : l.val ≠ 3) :
    doubles l.val (layerPath p sg authTop l.val a0) = (List.range (htDbl l.val)).map fun j => sg.node (dblOff l.val + j) := by
  rw [doubles_layerPath]; exact List.map_congr_left fun j _ => if_neg fun a => hl a.1

theorem doubles_top (p : HTPos) (sg : ParsedSig) (authTop a0 : Node) :
    (doubles 3 (layerPath p sg authTop 3 a0)).take (htDbl 3 - 1) = (List.range 6).map fun j => sg.node (dblOff 3 + j) := by
  rw [show doubles 3 (layerPath p sg authTop 3 a0) = _ from doubles_layerPath p sg authTop 3 a0, ← List.map_take, List.take_range]
  refine List.map_congr_left fun j hj => if_neg fun a => ?_
  have hj : j < 6 := List.mem_range.1 hj
  have : j + 1 = 7 := a.2
  omega

/-- The verifier's top sibling is the last node of its layer 3 path. -/
theorem top_layerPath (p : HTPos) (sg : ParsedSig) (authTop a0 : Node) : (layerPath p sg authTop 3 a0).getLastD 0 = authTop := by
  unfold layerPath
  rw [show List.range (htDbl 3) = List.range 6 ++ [6] from rfl, List.map_append, ← List.append_assoc]
  simp only [List.map_cons, List.map_nil, List.getLastD_concat]
  exact if_pos ⟨trivial, rfl⟩

theorem treeAt_three (p : HTPos) : treeAt 3 p = ⟨0, by decide⟩ :=
  Fin.ext (by have := (treeAt 3 p).isLt; change _ < 1 at this; change _ = 0; omega)

theorem LayerOk.authTop {p : HTPos} {sg : ParsedSig} {authTop : Node} {msg : Node × Node} (o : LayerOk v sw sc p sg authTop 3 msg) :
    authTop = honestTopSib v p := by
  have e : (layerPath p sg authTop 3 _).getLastD 0 = (authPath _ 3 _).getLastD 0 := congrArg (fun L => L.getLastD 0) o.path
  rw [treeAt_three] at e
  exact (top_layerPath ..).symm.trans (e.trans (topSib_rows p.lf3.isLt))

/-- **All parts honest: the signature is `honestSig`.** -/
theorem sig_eq {g : GoodDigest} {sg : ParsedSig} {authTop : Node} (m : Fin 4 → Node × Node) (hf : ftsPart g sg = honestFts v g)
    (ht : sg.authTopRem = (authTopStrip (honestTopSib v g.pos)).1) (ho : ∀ l, LayerOk v sw sc g.pos sg authTop l (m l)) :
    sg = honestSig v sw sc sg.r g := by
  have hch : ∀ l, (honestLayer v sw sc g.pos l).chains = (List.range (htL l.val)).map fun c => sg.chainLike (1 + (htChainOff l.val + c)) := fun l => by
    obtain ⟨ds, e, hc⟩ := (ho l).word
    simp only [← Nat.add_assoc]
    rw [hc]; unfold honestLayer; rw [e]; rfl
  have hpa : ∀ l, (honestLayer v sw sc g.pos l).path = layerPath g.pos sg authTop l.val (labelNode v (.inr (auth0Site (wotsLeafAt l g.pos)))) :=
    fun l => (ho l).path.symm
  have c0 := hch 0; have c1 := hch 1; have c2 := hch 2; have c3 := hch 3
  have hC : (honestFts v g).2.1 ++ (honestLayer v sw sc g.pos 0).chains ++ (honestLayer v sw sc g.pos 1).chains ++
      (honestLayer v sw sc g.pos 2).chains ++ (honestLayer v sw sc g.pos 3).chains = (List.range 132).map fun i => sg.chainLike (1 + i) := by
    rw [← hf, c0, c1, c2, c3]
    exact range_map_five (fun i => sg.chainLike (1 + i)) 46 21 22 21 22
  have hM : (honestFts v g).2.2 ++ singles 0 (honestLayer v sw sc g.pos 0).path ++ singles 1 (honestLayer v sw sc g.pos 1).path ++
      singles 2 (honestLayer v sw sc g.pos 2).path ++ singles 3 (honestLayer v sw sc g.pos 3).path ++
      doubles 0 (honestLayer v sw sc g.pos 0).path ++ doubles 1 (honestLayer v sw sc g.pos 1).path ++ doubles 2 (honestLayer v sw sc g.pos 2).path ++
      (doubles 3 (honestLayer v sw sc g.pos 3).path).take (htDbl 3 - 1) = (List.range 36).map sg.node := by
    have s0 := singles_layerPath g.pos sg authTop 0 (labelNode v (.inr (auth0Site (wotsLeafAt 0 g.pos))))
    have s1 := singles_layerPath g.pos sg authTop 1 (labelNode v (.inr (auth0Site (wotsLeafAt 1 g.pos))))
    have s2 := singles_layerPath g.pos sg authTop 2 (labelNode v (.inr (auth0Site (wotsLeafAt 2 g.pos))))
    have s3 := singles_layerPath g.pos sg authTop 3 (labelNode v (.inr (auth0Site (wotsLeafAt 3 g.pos))))
    have d0 := doubles_low g.pos sg authTop 0 (labelNode v (.inr (auth0Site (wotsLeafAt 0 g.pos)))) (by decide)
    have d1 := doubles_low g.pos sg authTop 1 (labelNode v (.inr (auth0Site (wotsLeafAt 1 g.pos)))) (by decide)
    have d2 := doubles_low g.pos sg authTop 2 (labelNode v (.inr (auth0Site (wotsLeafAt 2 g.pos)))) (by decide)
    have d3 := doubles_top g.pos sg authTop (labelNode v (.inr (auth0Site (wotsLeafAt 3 g.pos))))
    rw [← hpa 0] at s0 d0
    rw [← hpa 1] at s1 d1
    rw [← hpa 2] at s2 d2
    rw [← hpa 3] at s3
    have d3 : (doubles 3 (honestLayer v sw sc g.pos 3).path).take (htDbl 3 - 1) = _ := (congrArg (fun L => (doubles 3 L).take (htDbl 3 - 1)) (hpa 3)).trans d3
    have e6 : (honestFts v g).2.2 ++ singles 0 (honestLayer v sw sc g.pos 0).path ++ singles 1 (honestLayer v sw sc g.pos 1).path ++
        singles 2 (honestLayer v sw sc g.pos 2).path ++ singles 3 (honestLayer v sw sc g.pos 3).path = (List.range 6).map sg.node := by
      rw [← hf]
      refine ((congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl s0) s1) s2) s3)).trans ?_
      refine (range_map_five sg.node g.pos.uLog (singleLen g.pos 0) (singleLen g.pos 1) (singleLen g.pos 2) (singleLen g.pos 3)).trans ?_
      exact congrArg (fun n => (List.range n).map sg.node) (singleOff_four g.pos)
    rw [e6, d3]
    refine ((congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl d0) d1) d2) rfl)).trans ?_
    exact range_map_five sg.node 6 8 8 8 6
  have hctr : sg.ctr = (honestSig v sw sc sg.r g).ctr := by
    funext l; rw [(ho l).ctr]; fin_cases l <;> rfl
  have hrem : sg.auth0Rem = (honestSig v sw sc sg.r g).auth0Rem := by
    funext l; rw [(ho l).rem]; fin_cases l <;> rfl
  have hguard : sg.guard = (honestSig v sw sc sg.r g).guard := congrArg Prod.fst hf
  have hchains : sg.chains = (honestSig v sw sc sg.r g).chains := by
    funext i
    refine (CodecBits.chainLike_succ sg i).symm.trans (Eq.trans ?_ (congrArg (fun L => L.getD i.val 0) hC).symm)
    exact (getD_map_range (fun i => sg.chainLike (1 + i)) 0 i.isLt).symm
  have hmerkle : sg.merkle = (honestSig v sw sc sg.r g).merkle := by
    funext j
    refine (CodecBits.node_val sg j).symm.trans (Eq.trans ?_ (congrArg (fun L => L.getD j.val 0) hM).symm)
    exact (getD_map_range sg.node 0 j.isLt).symm
  have key : ∀ a b : ParsedSig, a.r = b.r → a.ctr = b.ctr → a.authTopRem = b.authTopRem → a.auth0Rem = b.auth0Rem → a.guard = b.guard →
      a.chains = b.chains → a.merkle = b.merkle → a = b := by
    rintro ⟨⟩ ⟨⟩ h1 h2 h3 h4 h5 h6 h7
    dsimp only at *
    subst h1 h2 h3 h4 h5 h6 h7; rfl
  exact key _ _ rfl hctr ht hrem hguard hchains hmerkle

/-! ### The whole verifier -/

theorem htMaxCtr_lt (l : Nat) : htMaxCtr l < 2 ^ 24 := by unfold htMaxCtr; split <;> decide

/-- **Extraction.** `sw` and `sc` are the words and counters of the signed leaves. -/
theorem verify_extract (hc : SignedConsistent sd sw) (hsc : ∀ w, (sw w).isSome → sc w < 2 ^ 24) {msg : Message} {sig : Sig}
    (hver : evalWithAnswerFn h (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) = true) :
    Strike h v sd sw sc (· ∈ asked h (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig)) ∨
    ∃ r g, wireHMsg r msg ∈ asked h (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) ∧
      decodeHMsgTarget (l3CarryOf v) (h (wireHMsg r msg)) = some g ∧ covL sd g ∧ (∀ l, (sw (wotsLeafAt l g.pos)).isSome) ∧
      decodeSig sig = some (honestSig v sw sc r g) ∧ sig = encodeSig (honestSig v sw sc r g) := by
  refine or_iff_not_imp_left.2 fun hn => ?_
  have hw : Within h (· ∈ asked h (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig)) (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) := fun _ hq => hq
  change Within h _ _ at hw
  generalize hQ : (· ∈ asked h (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig)) = Q at hn hw
  have hQ' : ∀ q, Q q → q ∈ asked h (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) := fun q hq => by rw [← hQ] at hq; exact hq
  have hft : ∀ p, ¬ FtsStrike h v sd sw Q p := fun p ⟨s, xs, _, a⟩ => hn (.inl ⟨s, xs, a⟩)
  clear hQ
  generalize asked h (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) = L at hQ' ⊢
  unfold verifyIdeal at hver hw
  rcases hdec : decodeSig sig with _ | sg
  · rw [hdec] at hver; cases hver
  rw [hdec] at hver hw
  obtain ⟨henc, hsig⟩ := encode_decode hdec
  have h24 : ∀ l, sg.ctr l < 2 ^ 24 := fun l => (henc.1 l).trans (htMaxCtr_lt l.val)
  dsimp only at hver hw
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hver
  rw [within_bind, within_hQuery, evalWithAnswerFn_hQuery] at hw
  obtain ⟨hq, hw⟩ := hw
  rcases hm : decodeHMsg (h (wireHMsg sg.r msg)) with _ | ⟨g, c⟩
  · rw [hm] at hver; cases hver
  rw [hm] at hver hw
  dsimp only at hver hw
  rcases hj : authTopJoin sg.authTopRem c with _ | authTop
  · rw [hj] at hver; cases hver
  rw [hj] at hver hw
  dsimp only at hver hw
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind] at hver
  rw [within_bind, within_bind] at hw
  obtain ⟨hwf, hw0, hw⟩ := hw
  generalize hm0 : evalWithAnswerFn h (ftsVerifyM g sg) = m0 at hver hw hw0
  rcases h0 : evalWithAnswerFn h (verifyLayerM g.pos sg authTop 0 m0) with _ | ⟨m1, r1⟩
  · rw [h0] at hver; cases hver
  rw [h0] at hver hw
  dsimp only at hver hw
  rw [evalWithAnswerFn_bind] at hver
  rw [within_bind] at hw
  obtain ⟨hw1, hw⟩ := hw
  rcases h1 : evalWithAnswerFn h (verifyLayerM g.pos sg authTop 1 m1) with _ | ⟨m2, r2⟩
  · rw [h1] at hver; cases hver
  rw [h1] at hver hw
  dsimp only at hver hw
  rw [evalWithAnswerFn_bind] at hver
  rw [within_bind] at hw
  obtain ⟨hw2, hw⟩ := hw
  rcases h2 : evalWithAnswerFn h (verifyLayerM g.pos sg authTop 2 m2) with _ | ⟨m3, r3⟩
  · rw [h2] at hver; cases hver
  rw [h2] at hver hw
  dsimp only at hver hw
  rw [evalWithAnswerFn_bind] at hver
  rw [within_bind] at hw
  obtain ⟨hw3, _⟩ := hw
  rcases h3 : evalWithAnswerFn h (verifyLayerM g.pos sg authTop 3 m3) with _ | ⟨m4, raw⟩
  · rw [h3] at hver; cases hver
  rw [h3] at hver
  have hpk : pkRootOf raw = pkRootOf (v.av topRootSite) := beq_iff_eq.1 hver
  -- from the root down
  have o3 := layer_back hn hc.valid g.pos sg authTop 3 m3 (h24 3) (hsc _) hw3 h3 hpk
  have o2 := layer_back hn hc.valid g.pos sg authTop 2 m2 (h24 2) (hsc _) hw2 h2 (o3.pair.trans (msgPair_succ g.pos 2 (by decide)))
  have o1 := layer_back hn hc.valid g.pos sg authTop 1 m1 (h24 1) (hsc _) hw1 h1 (o2.pair.trans (msgPair_succ g.pos 1 (by decide)))
  have o0 := layer_back hn hc.valid g.pos sg authTop 0 m0 (h24 0) (hsc _) hw0 h0 (o1.pair.trans (msgPair_succ g.pos 0 (by decide)))
  obtain ⟨hcov, hpart⟩ := fts_part g sg (hft _) hwf (hm0.trans o0.pair)
  have ho : ∀ l, LayerOk v sw sc g.pos sg authTop l (![m0, m1, m2, m3] l) := by
    intro l; fin_cases l
    exacts [o0, o1, o2, o3]
  have hct : c < HMSG_T := by
    unfold decodeHMsg at hm
    split_ifs at hm
    rw [← (Prod.mk.inj (Option.some.inj hm)).2]; exact Nat.mod_lt _ (by decide)
  have hst := authTopStrip_join hct hj
  rw [o3.authTop] at hst
  have e := sig_eq _ hpart (congrArg Prod.fst hst).symm ho
  refine ⟨sg.r, g, hQ' _ hq, ?_, hcov, fun l => ?_, congrArg some e, hsig.symm.trans (congrArg encodeSig e)⟩
  · unfold decodeHMsgTarget
    rw [hm]
    exact if_pos (congrArg Prod.snd hst).symm
  · obtain ⟨ds, e, _⟩ := (ho l).word
    rw [e]; rfl

/-- **Strong form.** `log` lists what was signed: message, salt, digest. A verifying pair that the signer did not send gives a strike, or a covered
digest from a call of the message hash that no signature used. A second signature of a signed message needs another salt. -/
theorem forge_extract (hc : SignedConsistent sd sw) (hsc : ∀ w, (sw w).isSome → sc w < 2 ^ 24) {log : List (Message × RVal × GoodDigest)}
    (hlog : ∀ x ∈ log, decodeHMsgTarget (l3CarryOf v) (h (wireHMsg x.2.1 x.1)) = some x.2.2) {msg : Message} {sig : Sig}
    (hver : evalWithAnswerFn h (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) = true)
    (hnew : ∀ x ∈ log, (x.1, encodeSig (honestSig v sw sc x.2.1 x.2.2)) ≠ (msg, sig)) :
    Strike h v sd sw sc (· ∈ asked h (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig)) ∨
    ∃ r g, wireHMsg r msg ∈ asked h (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) ∧
      decodeHMsgTarget (l3CarryOf v) (h (wireHMsg r msg)) = some g ∧ covL sd g ∧ ∀ x ∈ log, wireHMsg x.2.1 x.1 ≠ wireHMsg r msg := by
  refine (verify_extract hc hsc hver).imp id fun ⟨r, g, hq, hd, hcov, _, _, e⟩ => ⟨r, g, hq, hd, hcov, fun x hx he => hnew x hx ?_⟩
  obtain ⟨e1, e2⟩ := wireHMsg_inj he
  have e3 := hlog x hx
  rw [e1, e2, hd] at e3
  rw [e, e1, e2, Option.some.inj e3]

end

end ShrincsGolfCandidate.S2795.Red
