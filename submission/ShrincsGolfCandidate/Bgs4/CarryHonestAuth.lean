import ShrincsGolfCandidate.Bgs4.CarryCodec
import Mathlib.Data.List.GetD
import ShrincsGolfCandidate.Bgs4.CarrySignTop
import ShrincsGolfCandidate.Bgs4.CarryMachine.SignFinal

namespace ShrincsGolfCandidate.Bgs4.CarryHonestAuth
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4
open Scheme Wire Codebook
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
attribute [local irreducible] htLayerSignM resSearch htVf

def cut : Nat → Nat
  | 1 => 256
  | 2 => 262144
  | 3 => 134217728
  | _ => 68719476736

def last (xs : List Node) : Node := xs.getD (xs.length-1) 0

theorem last_append (xs : List Node) (n : Node) : last (xs ++ [n]) = n := by
  unfold last
  rw [List.length_append,List.length_singleton,show xs.length+1-1=xs.length by omega,
    List.getD_append_right xs [n] 0 xs.length le_rfl]
  simp

theorem top_auth_last (xs : List Node) (cache : TopCache.Table) (leaf : Nat) :
    last (xs ++ htAuthStrip 3 (TopCache.auth cache leaf)) =
      cache (8,TopCache.sibling (leaf/256)) := by
  have he : htAuthStrip 3 (TopCache.auth cache leaf) =
      htAuthStrip 3 (TopCache.authAt cache 8 leaf) ++ [cache (8,TopCache.sibling (leaf/256))] := rfl
  rw [he,← List.append_assoc,last_append]

theorem ht_last (h : Hash) (seed : BitVec 128) (cache : TopCache.Table)
    (hc : TopCacheScheme.Correct h seed cache) :
    ∀ rem pos cur s1s oths auths ctrs res, 0 < rem → rem ≤ 4 → pos < 2*cut rem →
      evalWithAnswerFn h (signHtLoop seed rem pos cur s1s oths auths ctrs) = some res →
      last res.2.2.1 = cache (8,TopCache.sibling (pos/cut rem)) := by
  intro rem
  induction rem with
  | zero => intros; omega
  | succ rem ih =>
    intro pos cur s1s oths auths ctrs res hposrem hrem hp he
    let l := D_LAYERS-(rem+1)
    let tree := pos / 2^htHeight l
    let leaf := pos % 2^htHeight l
    unfold signHtLoop at he
    rw [evalWithAnswerFn_bind] at he
    dsimp only at he
    rw [evalWithAnswerFn_bind] at he
    cases hs : evalWithAnswerFn h
        (resSearch (fun c => wireHWots l tree leaf c cur.1 cur.2) (decodeHWotsCarry l) (auth0Carry l (merkleNodeOf (evalWithAnswerFn h
            (sibLeafM seed l tree (leaf ^^^ 1))).1)) (htWireRadix l) HT_CANDS (htMaxCtr l) 0 0) with
    | none => rw [hs] at he; simp [evalWithAnswerFn_pure] at he
    | some hit =>
      rw [hs] at he
      rcases hit with ⟨ctr,digits⟩
      dsimp only at he
      rw [evalWithAnswerFn_bind] at he
      by_cases hr : rem = 0
      · subst rem
        have hleaf : leaf = pos := by
          dsimp [leaf,l,D_LAYERS,htHeight]
          exact Nat.mod_eq_of_lt (by simpa [cut] using hp)
        have htree : tree = 0 := by
          dsimp [tree,l,D_LAYERS,htHeight]
          exact Nat.div_eq_of_lt (by simpa [cut] using hp)
        have hl : l = 3 := rfl
        have hlay : evalWithAnswerFn h (htLayerSignM seed l tree leaf (htVf digits)) =
            ((0,0),TopCache.auth cache pos,evalWithAnswerFn h (leafSkipM seed 3 0 pos (htVf digits))) := by
          rw [hl,htree,hleaf,← TopCacheScheme.eval_cachedLayerM h seed cache hc pos (by simpa [cut] using hp) (htVf digits)]
          simp only [TopCacheScheme.cachedLayerM,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
        rw [hlay] at he
        simp only [TopCacheScheme.cachedLayerM,evalWithAnswerFn_bind,evalWithAnswerFn_pure,signHtLoop,Option.some.injEq] at he
        subst res
        exact top_auth_last auths cache pos
      · have hrem' : 0 < rem := by omega
        have hrem3 : rem ≤ 3 := by omega
        have ht : tree < 2*cut rem := by
          have hh : 2*cut (rem+1) ≤ 2^htHeight l*(2*cut rem) := by
            dsimp only [l]
            interval_cases rem <;> norm_num [cut,D_LAYERS,htHeight]
          exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hp hh)
        have hcut : tree/cut rem = pos/cut (rem+1) := by
          dsimp only [tree]
          rw [Nat.div_div_eq_div_mul]
          have hh : 2^htHeight l*cut rem = cut (rem+1) := by
            dsimp only [l]
            interval_cases rem <;> norm_num [cut,D_LAYERS,htHeight]
          rw [hh]
        have hx := ih tree _ _ _ _ _ res hrem' (by omega) ht he
        rwa [hcut] at hx

theorem selected_eq (cache : TopCache.Table) (a : BitVec 256) (gd : GoodDigest)
    (hd : HMsgCarry.strict (TopCache.halves cache) a = some gd) :
    HMsgCarry.selectedByte (TopCache.halves cache) a =
      HMsgCarry.nodeByte (cache (8,TopCache.sibling (gd.pos.toNat/cut 4))) := by
  have hw := (HMsgCarry.strict_some_iff _ _ _).mp hd |>.1
  have hp : gd.pos = extractPos a := by
    unfold HMsgCarry.weak decodeHMsg at hw
    split at hw
    · cases hw
      exact HMsgCarry.extractPos_setByte a 0
    · contradiction
  have hb : a.getLsbD 63 = gd.pos.getLsbD 36 := by
    rw [hp]
    simp only [extractPos,BitVec.getLsbD_extractLsb']
    rfl
  have hn : gd.pos.toNat < 137438953472 := gd.pos.isLt
  have hdiv : gd.pos.toNat / cut 4 < 2 := by change gd.pos.toNat / 68719476736 < 2; omega
  unfold HMsgCarry.selectedByte TopCache.halves
  rw [hb,← BitVec.testBit_toNat,Nat.testBit_eq_decide_div_mod_eq]
  change HMsgCarry.nodeByte (cache (8,if !decide (gd.pos.toNat / 68719476736 % 2 = 1) then 1 else 0)) = _
  have he : gd.pos.toNat / 68719476736 = 0 ∨ gd.pos.toNat / 68719476736 = 1 := by
    change gd.pos.toNat / 68719476736 < 2 at hdiv
    omega
  rcases he with he | he <;> simp [cut,TopCache.sibling,he]

theorem sign_witness (h : Hash) (sk : SecretKey) (msg : Message) (full : Bytes S_BYTES)
    (hs : evalWithAnswerFn (CarrySignTop.cachedHash h (skSeedOf sk))
      (Scheme.signIdeal (sk,msg)) = some full) :
    ∃ p gd, Encodable p ∧ full = encodeSig p ∧
      HMsgCarry.strict (TopCache.halves (evalWithAnswerFn h (TopCacheScheme.buildTopRowsM (skSeedOf sk))))
        (h (wireHMsg p.r msg)) = some gd ∧
      CarryWire.carry full = HMsgCarry.answerByte (h (wireHMsg p.r msg)) := by
  let cache := evalWithAnswerFn h (TopCacheScheme.buildTopRowsM (skSeedOf sk))
  let ht := CarrySignTop.cachedHash h (skSeedOf sk)
  let r0 := rOfAns (h (wirePrfMsg (skPrfOf sk) msg))
  change evalWithAnswerFn (CarryOracle.twistHash (TopCache.halves cache) h) (Scheme.signIdeal (sk,msg)) = some full at hs
  rw [CarrySignTop.eval_old_twist] at hs
  change CarrySignTop.finish (evalWithAnswerFn ht (Scheme.signTryLoopMemo (skSeedOf sk) r0 msg M_FTS 0 MemoPR.empty 0)) = some full at hs
  cases hf : evalWithAnswerFn ht (Scheme.signTryLoopMemo (skSeedOf sk) r0 msg M_FTS 0 MemoPR.empty 0) with
  | none => change CarrySignTop.finish _ = some full at hs; rw [hf] at hs; cases hs
  | some res =>
    rcases res with ⟨r,fts,s1s,oths,auths,ctrs⟩
    change CarrySignTop.finish _ = some full at hs
    rw [hf] at hs
    have hfull : full = encodeSig (mkParsedSig r fts s1s oths auths ctrs) := (Option.some.inj hs).symm
    obtain ⟨j,gd,hr,hd,hfts,hht⟩ := CarryMachine.SignFinal.evalWithAnswerFn_signTryLoopMemo_some' ht
      (skSeedOf sk) r0 msg M_FTS 0 MemoPR.empty 0 _ hf
    dsimp only at hr hd hht
    have hstrict : HMsgCarry.strict (TopCache.halves cache) (h (wireHMsg r msg)) = some gd := by
      rw [hr]
      change decodeHMsg (CarryOracle.twistHash (TopCache.halves cache) h (wireHMsg (rAt r0 j) msg)) = some gd at hd
      rw [CarryOracle.twistHash_hmsg] at hd
      exact hd
    have hlen := (signHtLoop_spec ht (skSeedOf sk) _ rfl D_LAYERS gd.pos.toNat _ [] [] [] [] _ le_rfl
      (lt_of_lt_of_eq gd.inRange (by decide)) (by simp [D_LAYERS])
      (by simp [D_LAYERS,htOthBase]) (by simp [D_LAYERS,htAuthBase]) (by simp [D_LAYERS]) hht).2.2.2.2.2.2.1
    have hc : TopCacheScheme.Correct ht (skSeedOf sk) cache :=
      CarryCacheCircuit.correct_twist (TopCache.halves cache) (TopCacheScheme.buildTopRows_correct h (skSeedOf sk))
    have hl := ht_last ht (skSeedOf sk) cache hc D_LAYERS gd.pos.toNat _ [] [] [] [] _
      (by decide) (by decide) (lt_trans gd.inRange (by decide)) hht
    change last auths = _ at hl
    have hlast : auths.getD 36 0 = cache (8,TopCache.sibling (gd.pos.toNat/cut 4)) := by
      simpa only [last,hlen,D_LAYERS,Nat.reduceSub] using hl
    refine ⟨mkParsedSig r fts s1s oths auths ctrs,gd,
      CarryMachine.SignFinal.encodable_of_signTryLoopMemo ht _ _ _ _ _ _ _ hf,hfull,hstrict,?_⟩
    rw [hfull,CarryCodec.carry_encodeSig]
    change HMsgCarry.nodeByte (auths.getD 36 0) = _
    rw [hlast,← selected_eq cache _ gd hstrict]
    exact ((HMsgCarry.strict_some_iff _ _ _).mp hstrict).2.symm

end ShrincsGolfCandidate.Bgs4.CarryHonestAuth
