import ShrincsGolfCandidate.Bgs4.Budgets

namespace ShrincsGolfCandidate.Bgs4.CompactPath
open ShrincsGolf OracleComp OracleSpec Wire Codebook Scheme Budgets
open scoped BigOperators
open private htRemPosBound_step canonHtCurRoot_zero canonHtCurRoot_succ canonHtTreeRoot_eq
  evalWithAnswerFn_bind_treehash evalWithAnswerFn_bind_prod
  from ShrincsGolfCandidate.Bgs4.Budgets

def width (l : Fin 4) : Nat := ![2^19,2^19,2^18,2^20] l

/-- Remaining Merkle position at each successive hypertree layer. -/
def pathRem (pos : Fin (2^37)) : Nat → Nat
  | 0 => pos.val
  | l+1 => pathRem pos l / 2 ^ htHeight l

theorem pathRem_lt (pos : Fin (2^37)) (l : Nat) (hl : l ≤ 4) :
    pathRem pos l < htRemPosBound l := by
  induction l with
  | zero => exact pos.isLt
  | succ l ih =>
    rw [pathRem]
    apply Nat.div_lt_of_lt_mul
    rw [← htRemPosBound_step l (by unfold D_LAYERS; omega)]
    exact ih (by omega)

def pathIndex (pos : Fin (2^37)) (l : Fin 4) : HtPos :=
  ⟨l, ⟨pathRem pos l.val, pathRem_lt pos _ (Nat.le_of_lt l.isLt)⟩⟩

def pathQuery (h : Hash) (skSeed : BitVec 128) (pos : Fin (2^37)) (l : Fin 4) (c : Nat) : Query :=
  wireHWots l.val (pathRem pos l.val / 2 ^ htHeight l.val)
    (pathRem pos l.val % 2 ^ htHeight l.val) c
    (canonHtCurRoot h skSeed l.val (pathRem pos l.val))

/-- Every layer admits a successful search counter, with the four upper quotients summing to at most twelve. -/
def GoodPath (h : Hash) (skSeed : BitVec 128) (pos : Fin (2^37)) : Prop :=
  ∃ w : Fin 4 → Nat, (∀ l, w l < htMaxCtr l.val ∧ (decodeWots l.val (h (pathQuery h skSeed pos l (w l)))).isSome) ∧
    ∑ l, w l / width l ≤ 12

/-- An exhibited success bounds the counter actually returned by the first-success search. -/
private theorem searchLoop_le_witness {β : Type} (h : Hash)
    (inputs : Nat → Query) (decode : BitVec 256 → Option β) (witness : Nat) :
    ∀ fuel ctr0, ctr0 ≤ witness → witness < ctr0 + fuel →
      (decode (h (inputs witness))).isSome →
      ∃ c v, c ≤ witness ∧ evalWithAnswerFn h (searchLoop inputs decode fuel ctr0) = some (c, v) := by
  intro fuel
  induction fuel with
  | zero => intro ctr0 hlo hhi; omega
  | succ fuel ih =>
    intro ctr0 hlo hhi hs
    unfold searchLoop
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    cases hd : decode (h (inputs ctr0)) with
    | some v => exact ⟨ctr0, v, hlo, rfl⟩
    | none =>
      have hne : ctr0 ≠ witness := by rintro rfl; simp [hd] at hs
      exact ih (ctr0 + 1) (by omega) (by omega) hs

/-- Extending the reverse counter accumulator preserves all previously established bounds. -/
private theorem pathCtrs_cons (w : Fin 4 → Nat) (ctrs : List (BitVec 24))
    (l : Fin 4) (hlen : ctrs.length = l.val) (c : Nat) (hc : c ≤ w l)
    (hb : ∀ j : Fin 4, j.val < ctrs.length → (ctrs.reverse.getD j.val 0).toNat ≤ w j) :
    ∀ j : Fin 4, j.val < (BitVec.ofNat 24 c :: ctrs).length →
      ((BitVec.ofNat 24 c :: ctrs).reverse.getD j.val 0).toNat ≤ w j := by
  intro j hj
  rw [List.reverse_cons]
  by_cases hprev : j.val < ctrs.length
  · simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simpa only [List.length_reverse] using hprev : j.val < ctrs.reverse.length)]
      using hb j hprev
  · have heq : j = l := Fin.ext (by simp only [List.length_cons] at hj; omega)
    subst j
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hlen]), List.length_reverse, hlen,
      Nat.sub_self]
    exact le_trans (Nat.mod_le _ _) hc

theorem signHtLoop_path (h : Hash) (skSeed : BitVec 128)
    (pos : Fin (2^37)) (w : Fin 4 → Nat)
    (hw : ∀ l, w l < htMaxCtr l.val ∧ (decodeWots l.val (h (pathQuery h skSeed pos l (w l)))).isSome) :
    ∀ rem curRoot sigNodes ctrs,
      rem ≤ D_LAYERS →
      (0 < rem → curRoot = canonHtCurRoot h skSeed (D_LAYERS-rem) (pathRem pos (D_LAYERS-rem))) →
      ctrs.length = D_LAYERS-rem →
      (∀ l : Fin 4, l.val < ctrs.length → (ctrs.reverse.getD l.val 0).toNat ≤ w l) →
      ∃ ns cs, evalWithAnswerFn h
        (signHtLoop skSeed rem (pathRem pos (D_LAYERS-rem)) curRoot sigNodes ctrs) = some (ns,cs) ∧
        ∀ l : Fin 4, (cs.getD l.val 0).toNat ≤ w l := by
  intro rem
  induction rem with
  | zero =>
    intro curRoot sigNodes ctrs hrem hcur hlen hb
    exact ⟨sigNodes, ctrs.reverse, rfl, fun l => hb l (by simpa only [hlen, Nat.sub_zero, D_LAYERS] using l.isLt)⟩
  | succ rem ih =>
    intro curRoot sigNodes ctrs hrem hcur hlen hb
    let l : Fin 4 := ⟨D_LAYERS-(rem+1), by unfold D_LAYERS at *; omega⟩
    have hl : D_LAYERS-rem = l.val+1 := by dsimp only [l]; omega
    have htree : pathRem pos (D_LAYERS-rem) = pathRem pos l.val / 2 ^ htHeight l.val := by
      rw [hl]; rfl
    have hq := (hw l).2
    unfold pathQuery at hq
    rw [← hcur (by omega)] at hq
    obtain ⟨c, v, hcw, hsearch⟩ := searchLoop_le_witness h
      (fun c => wireHWots l.val (pathRem pos l.val / 2 ^ htHeight l.val)
        (pathRem pos l.val % 2 ^ htHeight l.val) c curRoot) (decodeWots l.val) (w l)
      (htMaxCtr l.val) 0 (Nat.zero_le _) (by simpa using (hw l).1) hq
    have hval := (evalWithAnswerFn_searchLoop_some h _ _ (htMaxCtr l.val) 0 c v hsearch).2.2
    dsimp only [l] at hsearch
    unfold signHtLoop
    rw [evalWithAnswerFn_bind, hsearch]
    rw [evalWithAnswerFn_bind_treehash]
    · dsimp only
      rw [← htree]
      apply ih _ _ _ (by omega)
      · intro _
        rw [hl, canonHtCurRoot_succ, canonHtTreeRoot_eq]
      · simpa only [List.length_cons, hlen] using hl.symm
      · exact pathCtrs_cons w ctrs l hlen c hcw hb
    · exact htVf_validSaveV ((decodeWots_some_iff _ _ _).mp hval).2

theorem sign_of_good (h : Hash) (sk : SecretKey) (msg : Message)
    (hfts : ∃ c < 2^25,
      (decodeHMsg (h (wireHMsg c ((h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128) msg))).isSome)
    (hht : ∀ pos, GoodPath h (skSeedOf sk) pos) :
    ∃ p : ParsedSig, Encodable p ∧ p.ctrFts.toNat < 2^25 ∧
      (∑ l, (p.ctrsHt l).toNat / width l) ≤ 12 ∧
      evalWithAnswerFn h (signIdeal (sk,msg)) = some (encodeSig p) := by
  unfold signIdeal
  dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  obtain ⟨fts, hftsLt, hftsGood⟩ := hfts
  obtain ⟨ctrFts, gd, hctr, hsearch⟩ := searchLoop_le_witness h
    (fun c => wireHMsg c ((h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128) msg)
    decodeHMsg fts M_FTS 0 (Nat.zero_le _) (lt_of_lt_of_le hftsLt (by decide)) hftsGood
  rw [evalWithAnswerFn_bind, hsearch]
  dsimp only
  have hroot := (evalWithAnswerFn_bgsSignFtsM_spec h (skSeedOf sk) gd).1
  rw [evalWithAnswerFn_bind_prod h _ _ hroot]
  dsimp only
  rw [←canonHtCurRoot_zero]
  let pos : Fin (2^37) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  obtain ⟨w, hw, hsum⟩ := hht pos
  obtain ⟨ns, cs, heval, hb⟩ := signHtLoop_path h (skSeedOf sk) pos w hw D_LAYERS
    (canonHtCurRoot h (skSeedOf sk) 0 gd.pos.toNat) (evalWithAnswerFn h (bgsSignFtsM (skSeedOf sk) gd)).2 []
    le_rfl (fun _ => rfl) rfl (by simp)
  change evalWithAnswerFn h (signHtLoop (skSeedOf sk) D_LAYERS gd.pos.toNat _ _ []) = some _ at heval
  rw [evalWithAnswerFn_bind, heval]
  dsimp only [evalWithAnswerFn_pure]
  refine ⟨_,fun l => lt_of_le_of_lt (hb l) (hw l).1,?_,?_,rfl⟩
  · exact lt_of_le_of_lt (Nat.mod_le _ _) (lt_of_le_of_lt hctr hftsLt)
  · exact le_trans (Finset.sum_le_sum fun j _ => Nat.div_le_div_right (hb j)) hsum

end ShrincsGolfCandidate.Bgs4.CompactPath
