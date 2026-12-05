import ShrincsGolfCandidate.V3.SecFinishTransfer

/-!
# Trace inclusion for the recovering verifier (`S = 2,943 B`)

On every accepted run, each query of the structured verifier on the recovered signature is
also a query of the recovering verifier: the accepted candidates are queried by the candidate
loops, and everything after them (the BGS climb and the layer tails) is literally shared.
-/

namespace ShrincsGolfCandidate.V3.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Requests Spec SecCodec BgsCode Digits
open SecFinalTransfer

set_option maxHeartbeats 800000

theorem queryTrace_queryH (h : Hash) (q : Query) : queryTrace h (queryH q) = [q] := rfl

theorem queryTrace_queryNodeHash (h : Hash) (q : Query) : queryTrace h (queryNodeHash q) = [q] := by
  unfold queryNodeHash
  rw [map_eq_pure_bind, queryTrace_bind_final]
  rfl

theorem queryTrace_map {α β : Type} (h : Hash) (p : OracleComp HashSpec α) (f : α → β) :
    queryTrace h (f <$> p) = queryTrace h p := by
  rw [map_eq_pure_bind, queryTrace_bind_final]
  simp [queryTrace]

/-- The accepted candidate's query is among the candidate loop's queries. -/
theorem cand_trace_mem {β : Type} (h : Hash) (req : Nat → Query) (ask : Nat → OracleComp HashSpec β)
    (traceAsk : ∀ i, queryTrace h (ask i) = [req i]) (accept : β → Bool) (k c x : Nat)
    (found : findCtrAux (fun i => accept (evalWithAnswerFn h (ask i))) k c = some x) :
    req x ∈ queryTrace h (candOracle ask accept k c) := by
  induction k generalizing c with
  | zero => simp [findCtrAux] at found
  | succ k ih =>
    simp only [findCtrAux] at found
    simp only [candOracle]
    rw [queryTrace_bind_final, traceAsk]
    by_cases hp : accept (evalWithAnswerFn h (ask c)) = true
    · simp only [hp, ↓reduceIte, Option.some.injEq] at found
      subst found
      exact List.mem_append_left _ (List.mem_singleton_self _)
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at found ⊢
      exact List.mem_append_right _ (ih (c + 1) found)

private theorem eval_queryH (h : Hash) (q : Query) : evalWithAnswerFn h (queryH q) = h q := rfl

/-- One layer: the structured layer check of the recovered layer signature reads only queries
    of the recovering layer check. -/
theorem layer_trace_sub (h : Hash) (t : Nat) (l : Fin 4) (ls : HtLayerSig l) (cur : Node)
    (room : ls.ctr.toNat + kHt l ≤ 2 ^ htCtrBits l) (c : Nat)
    (hc : layerRecCtr h t l ls cur = some c) :
    ∀ q ∈ queryTrace h (htLayerOracle t l (withCtr ls c) cur),
      q ∈ queryTrace h (layerRecOracle t l ls cur) := by
  obtain ⟨-, -, hi, -⟩ := findCtrAux_spec' _ _ _ _ hc
  have hc' : (withCtr ls c).ctr.toNat = c := by
    simp only [withCtr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ htCtrBits l by omega)]
  intro q mem
  rw [htLayerOracle_eq, queryTrace_bind_final, queryTrace_queryH, eval_queryH,
    layerTail_withCtr, hc'] at mem
  unfold layerRecOracle
  rw [queryTrace_bind_final, eval_candOracle, layerRecCtr_eq, hc]
  simp only [Option.map_some]
  rw [eval_queryH]
  rcases List.mem_append.mp mem with head | tail
  · rw [List.mem_singleton] at head
    subst head
    exact List.mem_append_left _ (cand_trace_mem h _ _ (fun i => queryTrace_queryH h _) _ _ _ _
      ((layerRecCtr_eq h t l ls cur).trans hc))
  · exact List.mem_append_right _ tail

/-- On every accepted run, the structured verifier of the recovered signature reads only
    queries of the recovering verifier. -/
theorem recovered_trace_sub (h : Hash) (msg : Message) (pk : PublicKey) (s : Sig)
    (room : BaseOk s) (ok : v3VerifyRecF h msg pk s = true) :
    ∀ q ∈ queryTrace h (verifyOracle msg pk (recoveredSig h msg s)),
      q ∈ queryTrace h (verifyRecOracle msg pk s) := by
  unfold v3VerifyRecF at ok
  cases hc : ftsRecCtr h msg s with
  | none => rw [hc] at ok; cases ok
  | some cF =>
    rw [hc] at ok
    simp only at ok
    obtain ⟨passF, -, hiF, -⟩ := findCtrAux_spec' _ _ _ _ hc
    have hcF : (BitVec.ofNat 26 cF).toNat = cF := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := room.1; unfold kFts at hiF this; omega)]
    -- the recovered signature, field by field
    set d := decodeHMsg (h (reqHMsg cF s.rand msg)) with hd
    have hcan : bgsCanonical d s.bgs6 s.bgs7 = true := by
      by_contra hn
      have hn' : bgsCanonical d s.bgs6 s.bgs7 = false := Bool.eq_false_of_not_eq_true hn
      rw [hn'] at ok; simp at ok
    rw [hcan] at ok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
    set t := d.treeIdx.val with ht
    set rb := bgsVerifyF h d s.uPath s.bgs6 s.bgs7 with hrb
    rcases e0 : v3VerifyHtLayerRecF h t ⟨0, by decide⟩ (s.ht ⟨0, by decide⟩) rb with _ | r0
    · rw [e0] at ok; cases ok
    rw [e0] at ok; simp only at ok
    obtain ⟨c0, h0, v0⟩ := layerRec_some _ _ _ _ _ _ e0
    rcases e1 : v3VerifyHtLayerRecF h t ⟨1, by decide⟩ (s.ht ⟨1, by decide⟩) r0 with _ | r1
    · rw [e1] at ok; cases ok
    rw [e1] at ok; simp only at ok
    obtain ⟨c1, h1, v1⟩ := layerRec_some _ _ _ _ _ _ e1
    rcases e2 : v3VerifyHtLayerRecF h t ⟨2, by decide⟩ (s.ht ⟨2, by decide⟩) r1 with _ | r2
    · rw [e2] at ok; cases ok
    rw [e2] at ok; simp only at ok
    obtain ⟨c2, h2, v2⟩ := layerRec_some _ _ _ _ _ _ e2
    rcases e3 : v3VerifyHtLayerRecF h t ⟨3, by decide⟩ (s.ht ⟨3, by decide⟩) r2 with _ | r3
    · rw [e3] at ok; cases ok
    obtain ⟨c3, h3, v3⟩ := layerRec_some _ _ _ _ _ _ e3
    have rs : recoveredSig h msg s =
        { s with ctrFts := BitVec.ofNat 26 cF,
                 ht := htOf (withCtr (s.ht ⟨0, by decide⟩) c0) (withCtr (s.ht ⟨1, by decide⟩) c1)
                   (withCtr (s.ht ⟨2, by decide⟩) c2) (withCtr (s.ht ⟨3, by decide⟩) c3) } := by
      unfold recoveredSig
      rw [hc]
      simp only [Option.getD_some]
      rw [← hd, ← ht, ← hrb]
      unfold recLayer
      rw [h0, Option.getD_some, v0, Option.getD_some, h1, Option.getD_some, v1, Option.getD_some,
        h2, Option.getD_some, v2, Option.getD_some, h3, Option.getD_some]
    rw [rs]
    intro q mem
    -- structured side
    unfold verifyOracle at mem
    rw [queryTrace_bind_final, queryTrace_queryH] at mem
    simp only [hcF] at mem
    -- recovering side
    unfold verifyRecOracle
    rw [queryTrace_bind_final, eval_candOracle]
    have hf : findCtrAux (fun i => hmsgAccept (evalWithAnswerFn h (queryH (reqHMsg i s.rand msg))))
        kFts s.ctrFts.toNat = ftsRecCtr h msg s := rfl
    rcases List.mem_append.mp mem with head | rest
    · rw [List.mem_singleton] at head
      subst head
      exact List.mem_append_left _ (cand_trace_mem h _ _ (fun i => queryTrace_queryH h _) _ _ _ _
        (hf.trans hc))
    apply List.mem_append_right
    rw [hf, hc]
    simp only [Option.map_some]
    change q ∈ queryTrace h (if !hmsgAccept (h (reqHMsg cF s.rand msg)) then pure false else
      bgsOracle d s.uPath s.bgs6 s.bgs7 >>= fun b =>
        if !bgsCanonical d s.bgs6 s.bgs7 then pure false else
          acceptRoot pk <$> htOracle t _ [0, 1, 2, 3] b) at rest
    simp only [ftsPass] at passF
    rw [passF] at rest
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at rest
    rw [queryTrace_bind_final, eval_bgsOracle, hcan] at rest
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, queryTrace_map] at rest
    change q ∈ queryTrace h (if !bgsCanonical d s.bgs6 s.bgs7 then pure false else
      bgsOracle d s.uPath s.bgs6 s.bgs7 >>= fun b =>
        acceptRoot pk <$> htRecOracle t s [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] b)
    rw [hcan]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [queryTrace_bind_final, eval_bgsOracle, queryTrace_map]
    rcases List.mem_append.mp rest with bgs | layers
    · exact List.mem_append_left _ bgs
    apply List.mem_append_right
    rw [← hrb] at layers ⊢
    have roomL := room.2
    -- numeral forms of the four layer facts (the structured verifier indexes layers by numerals)
    simp only [htOracle, htRecOracle, htOf_zero, htOf_one, htOf_two, htOf_three] at layers ⊢
    have v0' : v3VerifyHtLayerF h t 0 (withCtr (s.ht ⟨0, by decide⟩) c0) rb = some r0 := v0
    have v1' : v3VerifyHtLayerF h t 1 (withCtr (s.ht ⟨1, by decide⟩) c1) r0 = some r1 := v1
    have v2' : v3VerifyHtLayerF h t 2 (withCtr (s.ht ⟨2, by decide⟩) c2) r1 = some r2 := v2
    have v3' : v3VerifyHtLayerF h t 3 (withCtr (s.ht ⟨3, by decide⟩) c3) r2 = some r3 := v3
    -- layer 0
    rw [queryTrace_bind_final, eval_htLayerOracle] at layers
    rw [queryTrace_bind_final, eval_layerRecOracle h t _ _ rb (roomL _), e0]
    rcases List.mem_append.mp layers with l0 | after0
    · exact List.mem_append_left _ (layer_trace_sub h t _ _ rb (roomL _) c0 h0 q l0)
    apply List.mem_append_right
    rw [v0'] at after0
    simp only at after0 ⊢
    -- layer 1
    rw [queryTrace_bind_final, eval_htLayerOracle] at after0
    rw [queryTrace_bind_final, eval_layerRecOracle h t _ _ r0 (roomL _), e1]
    rcases List.mem_append.mp after0 with l1 | after1
    · exact List.mem_append_left _ (layer_trace_sub h t _ _ r0 (roomL _) c1 h1 q l1)
    apply List.mem_append_right
    rw [v1'] at after1
    simp only at after1 ⊢
    -- layer 2
    rw [queryTrace_bind_final, eval_htLayerOracle] at after1
    rw [queryTrace_bind_final, eval_layerRecOracle h t _ _ r1 (roomL _), e2]
    rcases List.mem_append.mp after1 with l2 | after2
    · exact List.mem_append_left _ (layer_trace_sub h t _ _ r1 (roomL _) c2 h2 q l2)
    apply List.mem_append_right
    rw [v2'] at after2
    simp only at after2 ⊢
    -- layer 3
    rw [queryTrace_bind_final, eval_htLayerOracle] at after2
    rw [queryTrace_bind_final, eval_layerRecOracle h t _ _ r2 (roomL _), e3]
    rcases List.mem_append.mp after2 with l3 | after3
    · exact List.mem_append_left _ (layer_trace_sub h t _ _ r2 (roomL _) c3 h3 q l3)
    rw [v3'] at after3
    simp [queryTrace] at after3

/-- The recovered structured signature packs back to the received wire. -/
theorem encodeSig_recovered (h : Hash) (msg : Message) (w : Bytes 2935) (hv : validShort w) :
    encodeSig (recoveredSig h msg (decodeSig w)) = w := by
  obtain ⟨room, mF, mL⟩ := decodeSig_base w hv
  obtain ⟨hr, hu, h6, h7, hf, hl⟩ := recovered_fields h msg (decodeSig w) room mF mL
  rw [encodeSig_congr _ _ hr hu h6 h7 hf hl, encodeSig_decodeSig w hv]

end ShrincsGolfCandidate.V3.SecFinish
