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

theorem range_map_six {α : Type} (f : Nat → α) (a b c d e g : Nat) : (List.range a).map f ++ (List.range b).map (fun j => f (a + j)) ++
    (List.range c).map (fun j => f (a + b + j)) ++ (List.range d).map (fun j => f (a + b + c + j)) ++ (List.range e).map (fun j => f (a + b + c + d + j)) ++
    (List.range g).map (fun j => f (a + b + c + d + e + j)) = (List.range (a + b + c + d + e + g)).map f := by simp only [range_map_add]

/-- The single nodes of layer `l` in the verifier's path. -/
theorem singles_layerPath (p : HTPos) (sg : ParsedSig) (l : Fin 4) (a0 : Node) :
    singles l.val (layerPath p sg l.val a0) = (List.range (singleLen p l.val)).map fun j => sg.node (singleOff p l.val + j) := by
  have e : (layerPath p sg l.val a0).length - 1 - htDbl l.val = singleLen p l.val := by
    rw [layerPath_length, ← singleLen_eq]; omega
  unfold singles; rw [e]
  exact List.take_left' (by rw [List.length_map, List.length_range])

/-- The doubled ones. -/
theorem doubles_layerPath (p : HTPos) (sg : ParsedSig) (l : Fin 4) (a0 : Node) :
    doubles l.val (layerPath p sg l.val a0) = (List.range (htDbl l.val)).map fun j => sg.node (dblOff l.val + j) := by
  have e : (layerPath p sg l.val a0).length - htDbl l.val = 1 + singleLen p l.val := by
    rw [layerPath_length, ← singleLen_eq]; omega
  unfold doubles; rw [e]
  exact List.drop_left' (by rw [List.length_cons, List.length_map, List.length_range, Nat.add_comm])

theorem doubles_top (p : HTPos) (sg : ParsedSig) (a0 : Node) :
    (doubles 3 (layerPath p sg 3 a0)).take (htDbl 3 - 1) = (List.range 6).map fun j => sg.node (dblOff 3 + j) := by
  rw [show doubles 3 (layerPath p sg 3 a0) = _ from doubles_layerPath p sg 3 a0, ← List.map_take, List.take_range]; rfl

theorem treeAt_three (p : HTPos) : treeAt 3 p = ⟨0, by decide⟩ :=
  Fin.ext (by have := (treeAt 3 p).isLt; change _ < 1 at this; change _ = 0; omega)

/-- Extracting `singles` from `LayerOk.path` (also for layer 3, where only the prefix `layerN p 3` is matched). -/
theorem LayerOk.singles_eq {p : HTPos} {sg : ParsedSig} {l : Fin 4} {msg : Node × Node} (o : LayerOk v sw sc p sg l msg) :
    singles l.val (honestLayer v sw sc p l).path = (List.range (singleLen p l.val)).map fun j => sg.node (singleOff p l.val + j) := by
  have h1 : 1 + singleLen p l.val ≤ layerUsed p l.val := by
    have hse := singleLen_eq p l
    unfold layerUsed layerN; split_ifs with h3
    · rw [h3] at hse ⊢; have : htDbl 3 = 7 := rfl; omega
    · omega
  have hlenA : (honestLayer v sw sc p l).path.length = htHeight l.val - shallow l.val (p.leafAt l.val) := by simp [honestLayer, authPath]
  have hlenB : (layerPath p sg l.val (labelNode v (.inr (auth0Site (wotsLeafAt l p))))).length = htHeight l.val - shallow l.val (p.leafAt l.val) :=
    layerPath_length p sg l _
  have key : ∀ (L : List Node), L.length = htHeight l.val - shallow l.val (p.leafAt l.val) →
      singles l.val L = ((L.take (layerUsed p l.val)).drop 1).take (singleLen p l.val) := fun L hL => by
    unfold singles
    have e1 : L.length - 1 - htDbl l.val = singleLen p l.val := by rw [hL, ← singleLen_eq p l]; omega
    rw [e1, List.drop_take, List.take_take, min_eq_left (by omega)]
  rw [key _ hlenA]
  change (((authPath ((List.range (htHeight l.val)).map (htRow v l (treeAt l p))) l.val (p.leafAt l.val)).take (layerUsed p l.val)).drop 1).take (singleLen p l.val) = _
  rw [← o.path, ← key _ hlenB]
  exact singles_layerPath p sg l _

theorem LayerOk.doubles_low_eq {p : HTPos} {sg : ParsedSig} {l : Fin 4} {msg : Node × Node} (hl : l.val ≠ 3) (o : LayerOk v sw sc p sg l msg) :
    doubles l.val (honestLayer v sw sc p l).path = (List.range (htDbl l.val)).map fun j => sg.node (dblOff l.val + j) := by
  have hU : layerUsed p l.val = htHeight l.val - shallow l.val (p.leafAt l.val) := if_neg hl
  have hp := o.path
  rw [hU, List.take_of_length_le (layerPath_length p sg l _).le, List.take_of_length_le (by simp [authPath])] at hp
  change doubles l.val (authPath _ _ _) = _
  rw [← hp]
  exact doubles_layerPath p sg l _

theorem LayerOk.doubles_top_eq {p : HTPos} {sg : ParsedSig} {msg : Node × Node} (o : LayerOk v sw sc p sg 3 msg) :
    (doubles 3 (honestLayer v sw sc p 3).path).take (htDbl 3 - 1) = (List.range 6).map fun j => sg.node (dblOff 3 + j) := by
  have hse : 1 + singleLen p 3 + htDbl 3 = htHeight 3 - shallow 3 (p.leafAt 3) := singleLen_eq p 3
  have hU : layerUsed p 3 = 1 + singleLen p 3 + 6 := by
    unfold layerUsed layerN; rw [if_pos rfl]
    have : htDbl 3 = 7 := rfl; omega
  have hlenA : (honestLayer v sw sc p 3).path.length = htHeight 3 - shallow 3 (p.leafAt 3) := by simp [honestLayer, authPath]
  have hlenB : (layerPath p sg 3 (labelNode v (.inr (auth0Site (wotsLeafAt 3 p))))).length = htHeight 3 - shallow 3 (p.leafAt 3) :=
    layerPath_length p sg 3 _
  have key : ∀ (L : List Node), L.length = htHeight 3 - shallow 3 (p.leafAt 3) →
      (doubles 3 L).take (htDbl 3 - 1) = ((L.take (layerUsed p 3)).drop (1 + singleLen p 3)).take 6 := fun L hL => by
    unfold doubles
    have e1 : L.length - htDbl 3 = 1 + singleLen p 3 := by rw [hL, ← hse]; omega
    rw [e1, List.drop_take, List.take_take, hU, show 1 + singleLen p 3 + 6 - (1 + singleLen p 3) = 6 by omega, show htDbl 3 - 1 = 6 from rfl, min_self]
  rw [key _ hlenA]
  change (((authPath ((List.range (htHeight 3)).map (htRow v 3 (treeAt 3 p))) 3 (p.leafAt 3)).take (layerUsed p 3)).drop (1 + singleLen p 3)).take 6 = _
  rw [← show (layerPath p sg 3 (labelNode v (.inr (auth0Site (wotsLeafAt 3 p))))).take (layerUsed p 3) =
      (authPath ((List.range (htHeight 3)).map (htRow v 3 (treeAt 3 p))) 3 (p.leafAt 3)).take (layerUsed p 3) from o.path, ← key _ hlenB]
  exact doubles_top p sg _

/-- **All parts honest: the signature is `honestSig`.** -/
theorem sig_eq {g : GoodDigest} {sg : ParsedSig} (m : Fin 4 → Node × Node) (hf : ftsPart g sg = honestFts v g)
    (ht : sg.authTopRem = (authTopStrip (honestTopSib v g.pos)).1) (ho : ∀ l, LayerOk v sw sc g.pos sg l (m l)) :
    sg = honestSig v sw sc sg.r g := by
  have hch : ∀ l, (honestLayer v sw sc g.pos l).chains = (List.range (htL l.val)).map fun c => sg.chainLike (1 + (htChainOff l.val + c)) := fun l => by
    obtain ⟨ds, e, hc⟩ := (ho l).word
    simp only [← Nat.add_assoc]
    rw [hc]; unfold honestLayer; dsimp only; rw [e]; rfl
  have hC : (honestFts v g).2.1 ++ (honestLayer v sw sc g.pos 0).chains ++ (honestLayer v sw sc g.pos 1).chains ++
      (honestLayer v sw sc g.pos 2).chains ++ (honestLayer v sw sc g.pos 3).chains = (List.range N_CHAINS).map fun i => sg.chainLike (1 + i) := by
    rw [← congrArg (fun x => x.2.1) hf, hch 0, hch 1, hch 2, hch 3]
    exact range_map_five (fun i => sg.chainLike (1 + i)) 46 21 22 21 22
  have hfp_len : (honestFts v g).2.2.length - 4 = g.pos.sh := by
    unfold honestFts HTPos.uLog; simp
  have hfp_take : (honestFts v g).2.2.take g.pos.sh = (List.range g.pos.sh).map sg.node := by
    rw [← congrArg (fun x => x.2.2) hf]
    unfold ftsPart; dsimp only
    rw [← List.map_take, List.take_range, min_eq_left (by unfold HTPos.uLog; omega)]
    exact List.map_congr_left fun k hk => by unfold ftsSib; rw [if_pos (List.mem_range.1 hk)]
  have hfp_drop : (honestFts v g).2.2.drop g.pos.sh = (List.range 4).map fun j => sg.node (2 + j) := by
    rw [← congrArg (fun x => x.2.2) hf]
    unfold ftsPart; dsimp only
    rw [show g.pos.uLog = g.pos.sh + 4 by unfold HTPos.uLog; omega, List.range_add, List.map_append,
      List.drop_left' (by rw [List.length_map, List.length_range]), List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, ftsSib, if_neg (by omega : ¬ g.pos.sh + j < g.pos.sh), N_SINGLE]
    congr 1; omega
  have hs0 : singles 0 (honestLayer v sw sc g.pos 0).path = (List.range (singleLen g.pos 0)).map fun j => sg.node (singleOff g.pos 0 + j) := (ho 0).singles_eq
  have hs1 : singles 1 (honestLayer v sw sc g.pos 1).path = (List.range (singleLen g.pos 1)).map fun j => sg.node (singleOff g.pos 1 + j) := (ho 1).singles_eq
  have hs2 : singles 2 (honestLayer v sw sc g.pos 2).path = (List.range (singleLen g.pos 2)).map fun j => sg.node (singleOff g.pos 2 + j) := (ho 2).singles_eq
  have hs3 : singles 3 (honestLayer v sw sc g.pos 3).path = (List.range (singleLen g.pos 3)).map fun j => sg.node (singleOff g.pos 3 + j) := (ho 3).singles_eq
  have hd0 : doubles 0 (honestLayer v sw sc g.pos 0).path = (List.range (htDbl 0)).map fun j => sg.node (dblOff 0 + j) := (ho 0).doubles_low_eq (by decide)
  have hd1 : doubles 1 (honestLayer v sw sc g.pos 1).path = (List.range (htDbl 1)).map fun j => sg.node (dblOff 1 + j) := (ho 1).doubles_low_eq (by decide)
  have hd2 : doubles 2 (honestLayer v sw sc g.pos 2).path = (List.range (htDbl 2)).map fun j => sg.node (dblOff 2 + j) := (ho 2).doubles_low_eq (by decide)
  have hd3 : (doubles 3 (honestLayer v sw sc g.pos 3).path).take (htDbl 3 - 1) = (List.range 6).map fun j => sg.node (dblOff 3 + j) := (ho 3).doubles_top_eq
  have hM : (honestFts v g).2.2.take ((honestFts v g).2.2.length - 4) ++ singles 0 (honestLayer v sw sc g.pos 0).path ++
      singles 1 (honestLayer v sw sc g.pos 1).path ++ singles 2 (honestLayer v sw sc g.pos 2).path ++
      singles 3 (honestLayer v sw sc g.pos 3).path ++ (honestFts v g).2.2.drop ((honestFts v g).2.2.length - 4) ++
      doubles 0 (honestLayer v sw sc g.pos 0).path ++ doubles 1 (honestLayer v sw sc g.pos 1).path ++
      doubles 2 (honestLayer v sw sc g.pos 2).path ++ (doubles 3 (honestLayer v sw sc g.pos 3).path).take (htDbl 3 - 1) =
      (List.range N_MERKLE).map sg.node := by
    rw [hfp_len, hfp_take, hfp_drop, hs0, hs1, hs2, hs3, hd0, hd1, hd2, hd3]
    have e2 : (List.range g.pos.sh).map sg.node ++ (List.range (singleLen g.pos 0)).map (fun j => sg.node (singleOff g.pos 0 + j)) ++
        (List.range (singleLen g.pos 1)).map (fun j => sg.node (singleOff g.pos 1 + j)) ++
        (List.range (singleLen g.pos 2)).map (fun j => sg.node (singleOff g.pos 2 + j)) ++
        (List.range (singleLen g.pos 3)).map (fun j => sg.node (singleOff g.pos 3 + j)) = (List.range 2).map sg.node := by
      refine (range_map_five sg.node g.pos.sh (singleLen g.pos 0) (singleLen g.pos 1) (singleLen g.pos 2) (singleLen g.pos 3)).trans ?_
      exact congrArg (fun n => (List.range n).map sg.node) (singleOff_four g.pos)
    rw [e2]
    exact range_map_six sg.node 2 4 8 8 8 6
  have hctr : sg.ctr = (honestSig v sw sc sg.r g).ctr := by
    funext l; rw [(ho l).ctr]; fin_cases l <;> rfl
  have hrem : sg.auth0Rem = (honestSig v sw sc sg.r g).auth0Rem := by
    funext l; rw [(ho l).rem]; fin_cases l <;> rfl
  have hguard : sg.guard = (honestSig v sw sc sg.r g).guard := congrArg Prod.fst hf
  have hchains : sg.chains = (honestSig v sw sc sg.r g).chains := by
    funext i
    unfold honestSig mkSig; dsimp only
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hC, getD_map_range (fun i => sg.chainLike (1 + i)) 0 i.isLt]
    exact (CodecBits.chainLike_succ sg i).symm
  have hmerkle : sg.merkle = (honestSig v sw sc sg.r g).merkle := by
    funext j
    unfold honestSig mkSig; dsimp only
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hM, getD_map_range sg.node 0 j.isLt]
    exact (CodecBits.node_val sg j).symm
  have key : ∀ a b : ParsedSig, a.r = b.r → a.ctr = b.ctr → a.authTopRem = b.authTopRem → a.auth0Rem = b.auth0Rem → a.guard = b.guard →
      a.chains = b.chains → a.merkle = b.merkle → a = b := by
    rintro ⟨⟩ ⟨⟩ h1 h2 h3 h4 h5 h6 h7
    dsimp only at *
    subst h1 h2 h3 h4 h5 h6 h7; rfl
  exact key _ _ rfl hctr ht hrem hguard hchains hmerkle

/-! ### Top check extraction (`k_top = 2`) -/

theorem top_back (hn : ¬ Strike h v sd sw sc Q) (p : HTPos) (nd3 : Node) (rem c : Nat) (authTop0 : Node)
    (hj0 : authTopJoin rem c 0 = some authTop0) (hct : c < HMSG_T)
    (hw : Within h Q (verifyTopM (pkRootOf (v.av topRootSite)) p.lf3.val nd3 rem c authTop0))
    (ho : evalWithAnswerFn h (verifyTopM (pkRootOf (v.av topRootSite)) p.lf3.val nd3 rem c authTop0) = true) :
    HtEq v 3 ⟨0, by decide⟩ 8 (topHalf p.lf3.val) nd3 ∧ authTopStrip (honestTopSib v p) = (rem, c) := by
  have hth : topHalf p.lf3.val < 2 := by
    have hs3 : shallow 3 p.lf3.val ≤ 1 := shallow_le 3 p.lf3.val
    have hlt := leafIdx_div_lt (l := 3) p.lf3.isLt (8 - shallow 3 p.lf3.val) (by change shallow 3 p.lf3.val + (8 - shallow 3 p.lf3.val) < 9; omega)
    have h8 : shallow 3 p.lf3.val + (8 - shallow 3 p.lf3.val) = 8 := by omega
    rw [h8] at hlt
    exact hlt
  have hdiv : topHalf p.lf3.val / 2 = 0 := Nat.div_eq_of_lt hth
  have hxor : topHalf p.lf3.val ^^^ 1 = if topHalf p.lf3.val = 0 then 1 else 0 := by
    have h01 : topHalf p.lf3.val = 0 ∨ topHalf p.lf3.val = 1 := by omega
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  have step : ∀ (b : Nat) (atp : Node), b < 2 → authTopJoin rem c b = some atp →
      Within h Q (htNodeHashM 3 0 0 8 (order (topHalf p.lf3.val) nd3 atp).1 (order (topHalf p.lf3.val) nd3 atp).2) →
      pkRootOf (evalWithAnswerFn h (htNodeHashM 3 0 0 8 (order (topHalf p.lf3.val) nd3 atp).1 (order (topHalf p.lf3.val) nd3 atp).2)) =
        pkRootOf (v.av topRootSite) →
      HtEq v 3 ⟨0, by decide⟩ 8 (topHalf p.lf3.val) nd3 ∧ authTopStrip (honestTopSib v p) = (rem, c) := by
    intro b atp hb hjb hwb hpk
    have hnb := node_back_ht hn 3 ⟨0, by decide⟩ (k := 8) (idx := topHalf p.lf3.val) (a := nd3) (b := atp)
      (by rwa [hdiv]) (by rw [hdiv]; exact rawOk_top _ hpk)
    have hat : atp = honestTopSib v p := by
      obtain ⟨_, _, e⟩ := hnb.2
      simp only [hxor] at e
      refine e.trans ?_
      unfold honestTopSib
      congr 2
      split_ifs <;> rfl
    rw [← hat]
    exact ⟨hnb.1, authTopStrip_join hct hb hjb⟩
  unfold verifyTopM verifyTopOptM at hw ho
  rw [within_bind, within_bind] at hw
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind] at ho
  obtain ⟨⟨hw0, hwr⟩, _⟩ := hw
  change Within h Q (htNodeHashM 3 0 0 8 (order (topHalf p.lf3.val) nd3 authTop0).1 (order (topHalf p.lf3.val) nd3 authTop0).2) at hw0
  set raw0 := evalWithAnswerFn h (htNodeHashM 3 0 0 8
    (order (leafIdx 3 p.lf3.val / 2 ^ (8 - shallow 3 p.lf3.val)) nd3 authTop0).1
    (order (leafIdx 3 p.lf3.val / 2 ^ (8 - shallow 3 p.lf3.val)) nd3 authTop0).2)
  by_cases h0 : (pkRootOf raw0 == pkRootOf (v.av topRootSite)) = true
  · exact step 0 authTop0 (by decide) hj0 hw0 (beq_iff_eq.1 h0)
  · rw [if_neg h0] at hwr ho
    rcases hj1 : authTopJoin rem c 1 with _ | authTop1
    · rw [hj1] at ho; simp at ho
    · rw [hj1] at hwr ho
      dsimp only at hwr ho
      rw [within_bind] at hwr
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure, evalWithAnswerFn_pure] at ho
      exact step 1 authTop1 (by decide) hj1 hwr.1 (beq_iff_eq.1 ho)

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
  rcases hj : authTopJoin sg.authTopRem c 0 with _ | authTop0
  · rw [hj] at hver; cases hver
  rw [hj] at hver hw
  dsimp only at hver hw
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind] at hver
  rw [within_bind, within_bind] at hw
  obtain ⟨hwf, hw0, hw⟩ := hw
  generalize hm0 : evalWithAnswerFn h (ftsVerifyM g sg) = m0 at hver hw hw0
  rcases h0 : evalWithAnswerFn h (verifyLayerM g.pos sg 0 m0) with _ | m1
  · rw [h0] at hver; cases hver
  rw [h0] at hver hw
  dsimp only at hver hw
  rw [evalWithAnswerFn_bind] at hver
  rw [within_bind] at hw
  obtain ⟨hw1, hw⟩ := hw
  rcases h1 : evalWithAnswerFn h (verifyLayerM g.pos sg 1 m1) with _ | m2
  · rw [h1] at hver; cases hver
  rw [h1] at hver hw
  dsimp only at hver hw
  rw [evalWithAnswerFn_bind] at hver
  rw [within_bind] at hw
  obtain ⟨hw2, hw⟩ := hw
  rcases h2 : evalWithAnswerFn h (verifyLayerM g.pos sg 2 m2) with _ | m3
  · rw [h2] at hver; cases hver
  rw [h2] at hver hw
  dsimp only at hver hw
  rw [evalWithAnswerFn_bind] at hver
  rw [within_bind] at hw
  obtain ⟨hw3, hwt⟩ := hw
  rcases h3 : evalWithAnswerFn h (verifyLayerM g.pos sg 3 m3) with _ | ⟨nd3, nd3'⟩
  · rw [h3] at hver; cases hver
  rw [h3] at hver hwt
  dsimp only at hver hwt
  have hct : c < HMSG_T := by
    unfold decodeHMsg at hm
    split_ifs at hm
    rw [← (Prod.mk.inj (Option.some.inj hm)).2]; exact Nat.mod_lt _ (by decide)
  -- from the root down
  obtain ⟨hnd3, hst⟩ := top_back hn g.pos nd3 sg.authTopRem c authTop0 hj hct hwt hver
  have o3 := layer_back hn hc.valid g.pos sg 3 m3 (h24 3) (hsc _) hw3 h3 hnd3
  have o2 := layer_back hn hc.valid g.pos sg 2 m2 (h24 2) (hsc _) hw2 h2 (o3.pair.trans (msgPair_succ g.pos 2 (by decide)))
  have o1 := layer_back hn hc.valid g.pos sg 1 m1 (h24 1) (hsc _) hw1 h1 (o2.pair.trans (msgPair_succ g.pos 1 (by decide)))
  have o0 := layer_back hn hc.valid g.pos sg 0 m0 (h24 0) (hsc _) hw0 h0 (o1.pair.trans (msgPair_succ g.pos 0 (by decide)))
  obtain ⟨hcov, hpart⟩ := fts_part g sg (hft _) hwf (hm0.trans o0.pair)
  have ho : ∀ l, LayerOk v sw sc g.pos sg l (![m0, m1, m2, m3] l) := by
    intro l; fin_cases l
    exacts [o0, o1, o2, o3]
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
