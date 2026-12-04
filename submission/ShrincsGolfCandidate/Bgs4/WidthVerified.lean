import ShrincsGolfCandidate.Bgs4.WidthVerifyReplay
import ShrincsGolfCandidate.Bgs4.WidthCodecOracle

namespace ShrincsGolfCandidate.Bgs4.WidthPublic
open ShrincsGolf OracleComp OracleSpec Wire Codebook Scheme
attribute [local irreducible] parsed WidthWire.expand WidthWire.long WidthWire.short WidthFlags.ht WidthFlags.forest

theorem replay_certificate (h : Hash) (msg : Message) (s : WidthWire.Short) (top : Node) (raw : WidthWire.Long)
    (hs : evalWithAnswerFn h (replay msg s) = some (top,raw)) :
    (∃ m, WidthWire.pack m raw = some s) ∧
    evalWithAnswerFn h (reconstruct msg raw) = some s ∧
    evalWithAnswerFn h (WidthProjected.verify (msg,nodeLo top,raw)) = some () := by
  unfold replay at hs
  dsimp only at hs
  split_ifs at hs
  · cases hs
  · rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hs
    cases hd : decodeHMsg (h (wireHMsg (parsed [] s).ctrFts.toNat (parsed [] s).r msg)) with
    | none => rw [hd] at hs;cases hs
    | some gd =>
      rw [hd] at hs; dsimp only at hs
      rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at hs
      let fs := WidthFlags.forest gd
      let fr := evalWithAnswerFn h (WidthProjected.run (bgsVerifyFtsM gd (parsed fs s).nodes))
      cases ht : evalWithAnswerFn h (scanHt s D_LAYERS gd.pos.toNat fr fs) with
      | none => change (evalWithAnswerFn h (scanHt s D_LAYERS gd.pos.toNat fr fs) >>= _) = _ at hs
                rw [ht] at hs;cases hs
      | some z =>
        rcases z with ⟨root,m⟩
        change (evalWithAnswerFn h (scanHt s D_LAYERS gd.pos.toNat fr fs) >>= _) = _ at hs
        rw [ht] at hs
        change (WidthWire.unpack m s >>= _) = _ at hs
        unfold WidthWire.unpack at hs
        split_ifs at hs with hm
        · change some (root,WidthWire.expand m s) = some (top,raw) at hs
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hs)
          refine ⟨⟨m,WidthWire.canonical _ _ hm⟩,?_⟩
          obtain ⟨⟨rest,he⟩,hverified⟩ := scan_sound h s D_LAYERS gd.pos.toNat fr fs root m
            le_rfl (WidthFlags.forest_len gd) ht
          let H := WidthProjected.hash h
          have hf : evalWithAnswerFn H (bgsVerifyFtsM gd (parsed m s).nodes) = fr := by
            rw [he]; dsimp only [fs]; rw [forest_prefix]
            exact (WidthAction.eval_run ..).symm
          have dg : decodeHMsg (h (wireHMsg (parsed m s).ctrFts.toNat (parsed m s).r msg)) = some gd := by
            rw [r_stable s m [],f_stable s m []];exact hd
          constructor
          · rw [reconstruct_when h msg _ _ gd (decode_parsed _ _) dg,hf,
                (scan_iff h s D_LAYERS gd.pos.toNat fr fs root m le_rfl (WidthFlags.forest_len gd)).mp ht]
            exact WidthWire.canonical _ _ hm
          change evalWithAnswerFn h (WidthProjected.run (verifyIdeal (msg,nodeLo root,WidthWire.expand m s))) = some ()
          rw [WidthAction.eval_run]
          change evalWithAnswerFn H (verifyIdeal (msg,nodeLo root,WidthWire.expand m s)) = some ()
          have md : H (wireHMsg (parsed m s).ctrFts.toNat (parsed m s).r msg) = h (wireHMsg (parsed m s).ctrFts.toNat (parsed m s).r msg) := WidthProjected.hash_mdig h _ _ _
          rw [verifyIdeal,decode_parsed]
          dsimp only
          rw [evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,md,
              r_stable s m [],f_stable s m [],hd]
          dsimp only
          rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind]
          change evalWithAnswerFn H (verifyHtLoop (parsed m s).nodes (parsed m s).ctrsHt D_LAYERS gd.pos.toNat fr) = some root at hverified
          rw [hf,hverified]; simp
        · cases hs

theorem replay_sound (h : Hash) (msg : Message) (s : WidthWire.Short) (top : Node) (raw : WidthWire.Long)
    (hs : evalWithAnswerFn h (replay msg s) = some (top,raw)) :
    (∃ m, WidthWire.pack m raw = some s) ∧
    evalWithAnswerFn h (WidthProjected.verify (msg,nodeLo top,raw)) = some () :=
  ⟨(replay_certificate h msg s top raw hs).1,(replay_certificate h msg s top raw hs).2.2⟩

theorem accepted_transfer (h : Hash) (msg : Message) (pk : PublicKey) (s : WidthWire.Short)
    (ok : evalWithAnswerFn h (verify (msg,pk,s))=some ()) :
    ∃ w, evalWithAnswerFn h (recover msg s)=some w ∧
      evalWithAnswerFn h (reconstruct msg w)=some s ∧
      evalWithAnswerFn h (WidthProjected.verify (msg,pk,w))=some () := by
  simp only [verify,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at ok
  cases hr : evalWithAnswerFn h (replay msg s) with
  | none => rw [hr] at ok;cases ok
  | some pair =>
    obtain ⟨top,w⟩ := pair
    rw [hr] at ok
    change (if nodeLo top = pk then some () else none) = some () at ok
    split_ifs at ok with he
    · obtain ⟨_,hc,hv⟩ := replay_certificate _ _ _ _ _ hr
      refine ⟨w,?_,hc,he ▸ hv⟩
      simp only [recover,evalWithAnswerFn_bind,hr,evalWithAnswerFn_pure];rfl

theorem verifier_sound (h : Hash) (msg : Message) (pk : PublicKey) (s : WidthWire.Short)
    (ok : evalWithAnswerFn h (verify (msg,pk,s)) = some ()) :
    ∃ raw m, WidthWire.pack m raw = some s ∧ evalWithAnswerFn h (WidthProjected.verify (msg,pk,raw)) = some () := by
  simp only [verify,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at ok
  cases hr : evalWithAnswerFn h (replay msg s) with
  | none => rw [hr] at ok;cases ok
  | some pair =>
    obtain ⟨root,raw⟩ := pair
    rw [hr] at ok
    change (if nodeLo root = pk then some () else none) = some () at ok
    split_ifs at ok with he
    · obtain ⟨⟨m,hm⟩,hv⟩ := replay_sound h msg s root raw hr
      exact ⟨raw,m,hm,he ▸ hv⟩

end ShrincsGolfCandidate.Bgs4.WidthPublic
