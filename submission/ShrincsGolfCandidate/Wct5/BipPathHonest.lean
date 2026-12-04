import ShrincsGolfCandidate.Wct5.Budgets

namespace ShrincsGolfCandidate.Wct5.BipPath
open ShrincsGolf OracleComp OracleSpec Wire Codebook Scheme Budgets
open scoped BigOperators
open private htRemPosBound_step canonHtCurRoot_zero canonHtCurRoot_succ canonHtTreeRoot_eq canonForestRoot_eq
  evalWithAnswerFn_bind_treehash evalWithAnswerFn_signWctLoop_roots evalWithAnswerFn_bind_prod
  from ShrincsGolfCandidate.Wct5.Budgets

/-- Remaining Merkle position at each successive hypertree layer. -/
def pathRem (pos : Fin (2^43)) : Nat → Nat
  | 0 => pos.val
  | l+1 => pathRem pos l / 2 ^ htHeight l

theorem pathRem_lt (pos : Fin (2^43)) (l : Nat) (hl : l ≤ 5) :
    pathRem pos l < htRemPosBound l := by
  induction l with
  | zero => exact pos.isLt
  | succ l ih =>
    rw [pathRem]
    apply Nat.div_lt_of_lt_mul
    rw [← htRemPosBound_step l (by unfold D_LAYERS; omega)]
    exact ih (by omega)

def pathIndex (pos : Fin (2^43)) (l : Fin 5) : HtPos :=
  ⟨l, ⟨pathRem pos l.val, pathRem_lt pos _ (Nat.le_of_lt l.isLt)⟩⟩

def pathQuery (h : Hash) (skSeed : BitVec 128) (pos : Fin (2^43)) (l : Fin 5) (c : Nat) : Query :=
  wireHWots l.val (pathRem pos l.val / 2 ^ htHeight l.val)
    (pathRem pos l.val % 2 ^ htHeight l.val) c
    (canonHtCurRoot h skSeed l.val (pathRem pos l.val))

/-- Every layer admits a successful search counter, with the five high halfwords fitting jointly. -/
def GoodPath (h : Hash) (skSeed : BitVec 128) (pos : Fin (2^43)) : Prop :=
  ∃ w : Fin 5 → Nat, (∀ l, w l < M_WOTS ∧ (decodeWots l.val (h (pathQuery h skSeed pos l (w l)))).isSome) ∧
    ∑ l, w l / 65536 ≤ 142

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
private theorem pathCtrs_cons (w : Fin 5 → Nat) (ctrs : List (BitVec 23))
    (l : Fin 5) (hlen : ctrs.length = l.val) (c : Nat) (hc : c ≤ w l)
    (hb : ∀ j : Fin 5, j.val < ctrs.length → (ctrs.reverse.getD j.val 0).toNat ≤ w j) :
    ∀ j : Fin 5, j.val < (BitVec.ofNat 23 c :: ctrs).length →
      ((BitVec.ofNat 23 c :: ctrs).reverse.getD j.val 0).toNat ≤ w j := by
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
    (pos : Fin (2^43)) (w : Fin 5 → Nat)
    (hw : ∀ l, w l < M_WOTS ∧ (decodeWots l.val (h (pathQuery h skSeed pos l (w l)))).isSome) :
    ∀ rem curRoot sigNodes aHi cHi ctrs,
      rem ≤ D_LAYERS →
      (0 < rem → curRoot = canonHtCurRoot h skSeed (D_LAYERS-rem) (pathRem pos (D_LAYERS-rem))) →
      ctrs.length = D_LAYERS-rem →
      (∀ l : Fin 5, l.val < ctrs.length → (ctrs.reverse.getD l.val 0).toNat ≤ w l) →
      ∃ ns aOut cOut cs, evalWithAnswerFn h
        (signHtLoop skSeed rem (pathRem pos (D_LAYERS-rem)) curRoot sigNodes aHi cHi ctrs) = some (ns,aOut,cOut,cs) ∧
        ∀ l : Fin 5, (cs.getD l.val 0).toNat ≤ w l := by
  intro rem
  induction rem with
  | zero =>
    intro curRoot sigNodes aHi cHi ctrs hrem hcur hlen hb
    exact ⟨sigNodes, aHi,cHi,ctrs.reverse, rfl, fun l => hb l (by simpa only [hlen, Nat.sub_zero, D_LAYERS] using l.isLt)⟩
  | succ rem ih =>
    intro curRoot sigNodes aHi cHi ctrs hrem hcur hlen hb
    let l : Fin 5 := ⟨D_LAYERS-(rem+1), by unfold D_LAYERS at *; omega⟩
    have hl : D_LAYERS-rem = l.val+1 := by dsimp only [l]; omega
    have htree : pathRem pos (D_LAYERS-rem) = pathRem pos l.val / 2 ^ htHeight l.val := by
      rw [hl]; rfl
    have hq := (hw l).2
    unfold pathQuery at hq
    rw [← hcur (by omega)] at hq
    obtain ⟨c, v, hcw, hsearch⟩ := searchLoop_le_witness h
      (fun c => wireHWots l.val (pathRem pos l.val / 2 ^ htHeight l.val)
        (pathRem pos l.val % 2 ^ htHeight l.val) c curRoot) (decodeWots l.val) (w l)
      M_WOTS 0 (Nat.zero_le _) (by simpa using (hw l).1) hq
    dsimp only [l] at hsearch
    unfold signHtLoop
    rw [evalWithAnswerFn_bind, hsearch]
    rw [evalWithAnswerFn_bind_treehash]
    · dsimp only
      rw [← htree]
      apply ih _ _ _ _ _ (by omega)
      · intro _
        rw [hl, canonHtCurRoot_succ, canonHtTreeRoot_eq]
      · simpa only [List.length_cons, hlen] using hl.symm
      · exact pathCtrs_cons w ctrs l hlen c hcw hb
    · intro ci hci; simp only [treeL, treeMaxStep, Bool.false_eq_true, ↓reduceIte] at hci ⊢
      simp only [hci, ↓reduceDIte]
      have := (v ⟨ci, hci⟩).isLt; simp only [HT_W]; omega

theorem sign_of_good (h : Hash) (sk : SecretKey)
    (msg : Message)
    (hfts : ∃ c < M_FTS,
      (decodeHMsg (h (wireHMsg c ((h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128) msg))).isSome)
    (hht : ∀ pos, GoodPath h (skSeedOf sk) pos) :
    ∃ p : ParsedSig, p.ctrFts.toNat < M_FTS ∧ (∀ i, (p.ctrsHt i).toNat < M_WOTS) ∧ (∑ l, (p.ctrsHt l).toNat/65536) ≤ 142 ∧
      evalWithAnswerFn h (signIdeal (sk,msg)) = some (encodeSig p) := by
  unfold signIdeal
  dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  obtain ⟨fts, hftsLt, hftsGood⟩ := hfts
  obtain ⟨ctrFts, ⟨posBv, coords⟩, hctr, hsearch⟩ := searchLoop_le_witness h
    (fun c => wireHMsg c ((h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128) msg)
    decodeHMsg fts M_FTS 0 (Nat.zero_le _) (by simpa using hftsLt) hftsGood
  rw [evalWithAnswerFn_bind, hsearch]
  dsimp only
  have hwctRoots : (evalWithAnswerFn h (signWctLoop (skSeedOf sk) posBv.toNat coords WCT_K [] [] [] [])).1 =
      (List.range WCT_K).map (fun j => canonWctRoot h (skSeedOf sk) j posBv.toNat) := by
    simpa using evalWithAnswerFn_signWctLoop_roots h (skSeedOf sk) posBv.toNat coords WCT_K [] [] [] [] le_rfl
  rw [evalWithAnswerFn_bind_prod h _ _ hwctRoots]
  dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  have hfrEq : h (wireForestRoot posBv.toNat
      ((List.range WCT_K).map (fun j => canonWctRoot h (skSeedOf sk) j posBv.toNat))) =
      canonHtCurRoot h (skSeedOf sk) 0 posBv.toNat := by
    rw [canonHtCurRoot_zero, canonForestRoot_eq]
  rw [hfrEq]
  let pos : Fin (2^43) := ⟨posBv.toNat, posBv.isLt⟩
  obtain ⟨w, hw, hsum⟩ := hht pos
  obtain ⟨ns, aHi, cHi, cs, heval, hb⟩ := signHtLoop_path h (skSeedOf sk) pos w hw
    D_LAYERS (canonHtCurRoot h (skSeedOf sk) 0 posBv.toNat)
    (evalWithAnswerFn h (signWctLoop (skSeedOf sk) posBv.toNat coords WCT_K [] [] [] [])).2.1 [] [] []
    le_rfl (fun _ => rfl) rfl (by simp)
  change evalWithAnswerFn h (signHtLoop (skSeedOf sk) D_LAYERS posBv.toNat _ _ [] [] []) = some _ at heval
  rw [evalWithAnswerFn_bind, heval]
  dsimp only [evalWithAnswerFn_pure]
  refine ⟨_,?_,?_,?_,rfl⟩
  · exact lt_of_le_of_lt (Nat.mod_le _ _) (lt_of_le_of_lt hctr hftsLt)
  · intro i
    exact lt_of_le_of_lt (hb i) (hw i).1
  · exact le_trans (Finset.sum_le_sum fun j _ => Nat.div_le_div_right (hb j)) hsum

end ShrincsGolfCandidate.Wct5.BipPath
