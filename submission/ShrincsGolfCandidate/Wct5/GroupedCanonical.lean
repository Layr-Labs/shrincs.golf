import ShrincsGolfCandidate.Wct5.Scheme

namespace ShrincsGolfCandidate.Wct5.GroupedScheme

open ShrincsGolf Wire Codebook Scheme

open private packHi_lt from ShrincsGolfCandidate.Wct5.R117CounterCodec
open private signHtLoop_counter_bounds getD_counter_bounded from ShrincsGolfCandidate.Wct5.Scheme

theorem high_lt_44 (p : ParsedSig) (fit : Encodable p) :
    R117CounterCodec.high p.ctrFts p.ctrsHt < 2^44 := by
  have h := packHi_lt 5 (fun i => (p.ctrsHt i).toNat / 65536) (t := p.ctrFts.toNat / 65536) (tmax := 702)
    (fun i => Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using fit.2 i))
    (Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using fit.1))
  exact Nat.lt_of_lt_of_le h (by decide)

theorem canonical_encode (p : ParsedSig) (fit : Encodable p) :
    (encodeSig p).getLsbD 27391 = false := by
  rw [encodeSig_counterBit _ _ (by decide) (by decide)]
  change (BitVec.ofNat 45 (R117CounterCodec.high p.ctrFts p.ctrsHt)).getLsbD 44 = false
  change ((R117CounterCodec.high p.ctrFts p.ctrsHt) % 2^45).testBit 44 = false
  exact Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (high_lt_44 p fit))

theorem sign_encodable (h : Hash) (sk : SecretKey) (msg : Message)
    {w : Bytes S_BYTES} (hs : evalWithAnswerFn h (signIdeal (sk,msg)) = some w) :
    ∃ p : ParsedSig, Encodable p ∧ encodeSig p = w := by
  unfold signIdeal at hs
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hs
  let r := (h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128
  cases hf : evalWithAnswerFn h (searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0) with
  | none => rw [hf] at hs; simp at hs
  | some pair =>
    rw [hf] at hs
    rcases pair with ⟨counter, pos, coords⟩
    obtain ⟨_, hcounter, _⟩ := evalWithAnswerFn_searchLoop_some h _ _ M_FTS 0 counter (pos, coords) hf
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hs
    let res := evalWithAnswerFn h (signWctLoop (skSeedOf sk) pos.toNat coords WCT_K [] [])
    let root := ansNode (h (wireForestRoot pos.toNat res.1))
    cases hh : evalWithAnswerFn h (signHtLoop (skSeedOf sk) D_LAYERS pos.toNat root res.2 []) with
    | none => rw [hh] at hs; simp at hs
    | some result =>
      rw [hh] at hs
      rcases result with ⟨nodes, counters⟩
      simp only [evalWithAnswerFn_pure, Option.some.injEq] at hs
      refine ⟨_, ?_, hs⟩
      have hb := signHtLoop_counter_bounds h _ _ _ _ _ [] _ _ (by simp) hh
      constructor
      · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hcounter
      · intro i
        exact getD_counter_bounded counters i.val hb

theorem sign_high_zero (h : Hash) (sk : SecretKey) (msg : Message)
    {w : Bytes S_BYTES} (hs : evalWithAnswerFn h (signIdeal (sk,msg)) = some w) :
    w.getLsbD 27391 = false := by
  obtain ⟨p,fit, rfl⟩ := sign_encodable h sk msg hs
  exact canonical_encode p fit

end ShrincsGolfCandidate.Wct5.GroupedScheme
