import ShrincsGolfCandidate.Match.SkelCorrLay
import ShrincsGolfCandidate.Match.SkelCorrRange
import ShrincsGolfCandidate.Match.Bind2

/-! # The signature holds the signer's values (`SkelCorrOut.lean`): `out_sent`, `out_fts`, `out_encodable` -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2769.Bind (lvls sibOf leafAt_lt)
open ShrincsGolfCandidate.S2769.Bind2 (lvls_len laySlot_four)

/-- Block `l` of four blocks behind `E`. -/
theorem block_getD {α : Type} (z : α) (E : List α) (c : Nat → List α) (off len : Nat → Nat) (h0 : E.length = off 0) (hs : ∀ l < 4, off (l + 1) = off l + len l)
    (hc : ∀ l < 4, (c l).length = len l) {l : Nat} (hl : l < 4) {j : Nat} (hj : j < len l) :
    (E ++ c 0 ++ c 1 ++ c 2 ++ c 3).getD (off l + j) z = (c l).getD j z := by
  have s0 := hs 0 (by decide); have s1 := hs 1 (by decide); have s2 := hs 2 (by decide); have s3 := hs 3 (by decide)
  have c0 := hc 0 (by decide); have c1 := hc 1 (by decide); have c2 := hc 2 (by decide); have c3 := hc 3 (by decide)
  simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1 s2 s3
  have right {A B : List α} {n j : Nat} (hA : A.length = n) : (A ++ B).getD (n + j) z = B.getD j z := by
    rw [List.getD_append_right _ _ _ _ (by omega), hA, Nat.add_sub_cancel_left]
  interval_cases l
  · rw [List.append_assoc, List.append_assoc, List.append_assoc, right h0, List.getD_append _ _ _ _ (by omega)]
  · rw [List.append_assoc, List.append_assoc, right (n := off 1) (by simp only [List.length_append]; omega), List.getD_append _ _ _ _ (by omega)]
  · rw [List.append_assoc, right (n := off 2) (by simp only [List.length_append]; omega), List.getD_append _ _ _ _ (by omega)]
  · rw [right (n := off 3) (by simp only [List.length_append]; omega)]

/-! ### Slots -/

theorem slotBits_eq (p : HTPos) : slotBits p = (List.range p.uLog).map (ftsBits p.uLog) ++ (List.range (layLen p 0)).map (fun j => layBits 0 (p.leafAt 0) (j + 1)) ++
    (List.range (layLen p 1)).map (fun j => layBits 1 (p.leafAt 1) (j + 1)) ++ (List.range (layLen p 2)).map (fun j => layBits 2 (p.leafAt 2) (j + 1)) ++
    (List.range (layLen p 3)).map (fun j => layBits 3 (p.leafAt 3) (j + 1)) := by
  simp [slotBits, List.range_succ, List.append_assoc]
theorem slot_lay (p : HTPos) {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen p l) : (slotBits p).getD (laySlot p l + j) 0 = layBits l (p.leafAt l) (j + 1) := by
  rw [slotBits_eq]
  refine (block_getD 0 _ (fun l => (List.range (layLen p l)).map fun j => layBits l (p.leafAt l) (j + 1)) (laySlot p) (layLen p) ?_ (fun _ _ => rfl) (fun l _ => ?_) hl hj).trans ?_
  · rw [List.length_map, List.length_range]; rfl
  · rw [List.length_map, List.length_range]
  · exact getD_map_range _ _ hj
theorem slot_fts (p : HTPos) {j : Nat} (hj : j < p.uLog) : (slotBits p).getD j 0 = ftsBits p.uLog j := by
  rw [slotBits, List.getD_append _ _ _ _ (by rw [List.length_map, List.length_range]; exact hj), getD_map_range _ _ hj]
theorem slot_lt (p : HTPos) {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen p l) : laySlot p l + j < N_MERKLE := by
  have h4 := laySlot_four p
  have e : ∀ l < 4, laySlot p (l + 1) ≤ laySlot p 4 := by intro l hl; interval_cases l <;> simp only [laySlot] <;> omega
  have := e l hl
  rw [laySlot] at this; omega
theorem fts_lt (p : HTPos) {j : Nat} (hj : j < p.uLog) : j < N_MERKLE := by
  have h4 := laySlot_four p; simp only [laySlot] at h4; omega

/-- Sent nodes of layer `l`. -/
def blk (o : Nat → LayerOut) (l : Nat) : List Node := if l = 3 then ((o 3).path.drop 1).dropLast else (o l).path.drop 1
theorem sent_eq (f : FtsOut) (o : Nat → LayerOut) : sentNodes f o = f.path ++ blk o 0 ++ blk o 1 ++ blk o 2 ++ blk o 3 := rfl
theorem out_hi (r : RVal) (p : HTPos) (f : FtsOut) (o : Nat → LayerOut) : (mkSig r p f o).hi = fun j => ((sentNodes f o).getD j.val 0).toNat / 2 ^ 120 := by rw [mkSig]
theorem out_stream (r : RVal) (p : HTPos) (f : FtsOut) (o : Nat → LayerOut) :
    (mkSig r p f o).stream = streamOf p (sentNodes f o) (o 1).nonce (o 3).nonce := by rw [mkSig]

theorem cval_in (h : Hash) (seed : BitVec 128) (l tree lf c : Nat) : ∀ n, InChain (cval h seed l tree lf c n)
  | 0 => by rw [cval]; split_ifs <;> exact start_in _ _ _
  | n + 1 => by
    rw [cval]
    split_ifs
    · rw [lowV, hchain_add, htChainM, evalWithAnswerFn_bind]; exact inChain_chainNodeOf _
    · rw [foldchain_add, Scheme.Fold.foldChainM, evalWithAnswerFn_bind]; exact inChain_chainNodeOf _

section
variable {h : Hash} {seed : BitVec 128} {gd : GoodDigest} (r : RVal) {f : FtsOut} {q : VT × VT} (hf : FMade h seed gd f q) {o : Nat → LayerOut} {msg : Nat → Node × Node}
  {ds : Nat → List Nat} {w : Nat → VT × VT} (hm : ∀ l < 4, Made h seed gd.pos l (msg l) (o l) (ds l) (w l))
include hm

theorem path_len {l : Nat} (hl : l < 4) : (o l).path.length = lvls l (gd.pos.leafAt l) + 2 := by
  rw [(hm l hl).path]; exact (path_fwd h hl (leafAt_lt _ l hl) (hm l hl).pair).1
theorem path_in {l : Nat} (hl : l < 4) : ∀ x ∈ (o l).path, InMerkle x := by
  rw [(hm l hl).path]; exact (path_fwd h hl (leafAt_lt _ l hl) (hm l hl).pair).2.2.1
theorem non_lt_lim {l : Nat} (hl : l < 4) : (o l).nonce < nonLim gd.pos l := by
  rw [(hm l hl).nonce]; unfold nonLim; simp only [hl, true_and]
  exact (path_fwd h hl (leafAt_lt _ l hl) (hm l hl).pair).2.1

theorem blk_len {l : Nat} (hl : l < 4) : (blk o l).length = layLen gd.pos l := by
  have e := path_len hm hl
  unfold blk layLen
  rw [lvls_len]
  split_ifs with h3
  · subst h3; rw [List.length_dropLast, List.length_drop, e]; omega
  · rw [List.length_drop, e]; omega
theorem blk_getD {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) : (blk o l).getD j 0 = (o l).path.getD (j + 1) 0 := by
  have e := blk_len hm hl
  have e2 : (blk o l).getD j 0 = ((o l).path.drop 1).getD j 0 := by
    unfold blk at e ⊢
    split_ifs at e ⊢ with h3
    · subst h3
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_dropLast, List.getD_eq_getElem]
    · rfl
  rw [e2]; simp [List.getD_eq_getElem?_getD, Nat.add_comm]

include hf
theorem sent_lay {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) : (sentNodes f o).getD (laySlot gd.pos l + j) 0 = (o l).path.getD (j + 1) 0 := by
  rw [sent_eq, block_getD 0 _ (blk o) (laySlot gd.pos) (layLen gd.pos) (fpath h hf).1 (fun _ _ => rfl) (fun l hl => blk_len hm hl) hl hj, blk_getD hm hl hj]
omit hm in
theorem sent_fts {j : Nat} (hj : j < gd.pos.uLog) : (sentNodes f o).getD j 0 = f.path.getD j 0 := by
  rw [sent_eq]; simp only [List.append_assoc]
  exact List.getD_append _ _ _ _ (by rw [(fpath h hf).1]; exact hj)

theorem top_last : (o 3).path.getLastD 0 = (o 3).path.getD (lvls 3 (gd.pos.leafAt 3) + 1) 0 := by
  have e := path_len hm (l := 3) (by decide)
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, e, List.getD_eq_getElem?_getD]; rfl
theorem top_in : InMerkle ((o 3).path.getLastD 0) := by
  rw [top_last hf hm]; exact getD_in (by decide) (path_in hm (by decide)) _

theorem edges_len : f.edges.length = 46 := by
  rw [hf.edges, rounds_length h seed gd 15 le_rfl]; rfl

theorem chain_lay {l : Nat} (hl : l < 4) {c : Nat} (hc : c < htL l) : (mkSig r gd.pos f o).chainLike (1 + htChainOff l + c) = (o l).chains.getD c 0 := by
  have hoff : ∀ l < 4, htChainOff l + htL l ≤ N_CHAINS := by decide
  have hn : htChainOff l + c < N_CHAINS := lt_of_lt_of_le (Nat.add_lt_add_left hc _) (hoff l hl)
  have hlen : ∀ l < 4, (o l).chains.length = htL l := fun l hl => by rw [(hm l hl).chains, opened, List.length_map, List.length_range]
  have e := block_getD 0 f.edges (fun l => (o l).chains) htChainOff htL (edges_len hf hm) (fun _ _ => rfl) hlen hl hc
  unfold ParsedSig.chainLike
  rw [if_neg (by omega), dif_pos (by omega)]
  unfold mkSig
  dsimp only
  rw [show 1 + htChainOff l + c - 1 = htChainOff l + c by omega]
  exact e

theorem sib_lay {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) (cur : Node) (ha : agree (layBits l (gd.pos.leafAt l) (j + 1)) cur ((o l).path.getD (j + 1) 0) = true) :
    sibAt gd.pos (mkSig r gd.pos f o) (laySlot gd.pos l + j) cur = (o l).path.getD (j + 1) 0 := by
  rw [← slot_lay gd.pos hl hj, ← sent_lay hf hm hl hj] at ha
  rw [← sent_lay hf hm hl hj]
  exact sibAt_fwd (out_hi r gd.pos f o) (out_stream r gd.pos f o) (non_lt_lim hm (by decide)) (non_lt_lim hm (by decide)) (slot_lt _ hl hj) cur ha

theorem out_non_lo {l : Nat} (hl : l < 4) : (mkSig r gd.pos f o).non l = (o l).nonce % mNonce l := by
  unfold ParsedSig.non; rw [dif_pos (by omega)]; exact if_pos hl

theorem out_pad : padOK gd.pos (mkSig r gd.pos f o) = true :=
  pad_fwd (out_stream r gd.pos f o) (non_lt_lim hm (by decide)) (non_lt_lim hm (by decide))
    (out_non_lo r hf hm (by decide)) (out_non_lo r hf hm (by decide))

theorem out_sent {l : Nat} (hl : l < 4) : Sent gd.pos (mkSig r gd.pos f o) (((o 3).path.getLastD 0).toNat / 2 ^ mBit 3 1) l (o l) where
  ctr := by rw [dif_pos hl]; rfl
  non := nonFull_fwd hl (out_stream r gd.pos f o) (non_lt_lim hm (by decide)) (non_lt_lim hm (by decide))
    (non_lt_lim hm hl) (out_non_lo r hf hm hl) (fun h => h ▸ rfl) (fun h => h ▸ rfl)
  rem := by unfold ParsedSig.carried; rw [dif_pos hl]; rfl
  chain := fun c hc => chain_lay r hf hm hl hc
  sib := fun j hj cur ha => by
    unfold sibOf
    split_ifs with h3
    · obtain ⟨rfl, rfl⟩ := h3
      have hb : layBits 3 (gd.pos.leafAt 3) (lvls 3 (gd.pos.leafAt 3) + 1) = mBit 3 1 := by
        have e1 := lvls_len 3 (gd.pos.leafAt 3)
        have e2 : pathLen 3 (gd.pos.leafAt 3) = lvls 3 (gd.pos.leafAt 3) + 2 := by omega
        unfold layBits; rw [if_neg (by omega)]; congr 1; omega
      rw [hb] at ha
      rw [top_last hf hm]; exact topJoin_fwd ha
    · have hlt : j < layLen gd.pos l := by
        unfold layLen; rw [lvls_len]; split_ifs <;> omega
      exact sib_lay r hf hm hl hlt cur ha

theorem out_fts : evalWithAnswerFn h (ftsVerifyM gd (mkSig r gd.pos f o)) = f.top := by
  refine (fpath h hf).2.2.2 _ ?_ rfl (fun i hi => ?_) (fun j hj cur ha => ?_)
  · unfold ParsedSig.non; rw [dif_pos (by decide)]; rfl
  · have hn : i < N_CHAINS := hi.trans (by decide)
    unfold ParsedSig.chainLike
    rw [if_neg (by omega), dif_pos (by omega)]
    unfold mkSig
    dsimp only
    rw [Nat.add_sub_cancel_left]
    simp only [List.append_assoc]
    exact List.getD_append _ _ _ _ (by rw [edges_len hf hm]; exact hi)
  · rw [← slot_fts _ hj, ← sent_fts (o := o) hf hj] at ha
    rw [← sent_fts (o := o) hf hj]
    exact sibAt_fwd (out_hi r gd.pos f o) (out_stream r gd.pos f o) (non_lt_lim hm (by decide)) (non_lt_lim hm (by decide)) (fts_lt _ hj) cur ha

theorem out_encodable : Encodable (mkSig r gd.pos f o) := by
  have hR := rounds_in h seed gd 15 le_rfl []
  refine ⟨fun l => (hm l.val l.isLt).ctr, fun t => ?_, authTop_rem (top_in hf hm), fun l => ?_, ?_, fun i => ?_, fun j => ?_⟩
  · change (if t.val < 4 then (o t.val).nonce % mNonce t.val else f.nonce) < _
    split_ifs with ht
    · exact Nat.mod_lt _ (by have h := t.isLt; interval_cases t.val <;> decide)
    · rw [show t.val = 4 by omega]; exact (fpath h hf).2.1
  · exact auth0_rem l.isLt (getD_in (by decide) (path_in hm l.isLt) _)
  · change InStep1 f.guard; rw [hf.guard]; exact hR.1
  · refine getD_in zero_chain (fun x hx => ?_) _
    have hc : ∀ l < 4, ∀ x ∈ (o l).chains, InChain x := fun l hl x hx => by
      rw [(hm l hl).chains] at hx
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      exact cval_in h seed _ _ _ _ _
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · rw [hf.edges] at hx; exact hR.2 x hx
    · exact hc 0 (by decide) x hx
    · exact hc 1 (by decide) x hx
    · exact hc 2 (by decide) x hx
    · exact hc 3 (by decide) x hx
  · have hb : ∀ l < 4, ∀ x ∈ blk o l, InMerkle x := fun l hl x hx => by
      unfold blk at hx
      split_ifs at hx with h3
      · exact path_in hm (l := 3) (by decide) x (List.mem_of_mem_drop (List.mem_of_mem_dropLast hx))
      · exact path_in hm hl x (List.mem_of_mem_drop hx)
    have : InMerkle ((sentNodes f o).getD j.val 0) := getD_in (by decide) (fun x hx => by
      rw [sent_eq] at hx
      simp only [List.mem_append] at hx
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact (fpath h hf).2.2.1 x hx
      · exact hb 0 (by decide) x hx
      · exact hb 1 (by decide) x hx
      · exact hb 2 (by decide) x hx
      · exact hb 3 (by decide) x hx) _
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)

end

end ShrincsGolfCandidate.S2769.Corr
