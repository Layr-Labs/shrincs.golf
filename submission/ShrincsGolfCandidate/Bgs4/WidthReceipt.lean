import ShrincsGolfCandidate.Bgs4.WidthCodecOracle
namespace ShrincsGolfCandidate.Bgs4.WidthPublic
open ShrincsGolf OracleComp OracleSpec Wire Codebook Scheme
attribute [local irreducible] parsed WidthWire.expand WidthWire.long WidthWire.short WidthFlags.ht WidthFlags.forest

theorem replay_complete (h : Hash) (msg : Message) (gd : GoodDigest) (m : List Bool)
    (s : WidthWire.Short) (top : Node) (ok : WidthWire.Readable m s)
    (dg : decodeHMsg (h (wireHMsg (parsed m s).ctrFts.toNat (parsed m s).r msg))=some gd)
    (hp : longPath h (parsed m s) D_LAYERS gd.pos.toNat
      (evalWithAnswerFn (WidthProjected.hash h) (bgsVerifyFtsM gd (parsed m s).nodes))
      (WidthFlags.forest gd)=some (top,m)) :
    evalWithAnswerFn h (replay msg s)=some (top,WidthWire.expand m s) := by
  let fs := WidthFlags.forest gd
  let fr := evalWithAnswerFn h (WidthProjected.run (bgsVerifyFtsM gd (parsed fs s).nodes))
  have hm := longPath_prefix _ _ _ _ _ _ _ _ hp
  have hf : evalWithAnswerFn (WidthProjected.hash h) (bgsVerifyFtsM gd (parsed m s).nodes)=fr := by
    obtain ⟨rest,he⟩ := hm
    rw [he,forest_prefix]
    exact (WidthAction.eval_run ..).symm
  rw [hf] at hp
  have hs := (scan_iff h s D_LAYERS gd.pos.toNat fr fs top m le_rfl (WidthFlags.forest_len gd)).mpr hp
  have rank : WidthCounter.rankField (WidthWire.short s).2.2 < 1820 := ok.2.2.2
  rw [r_stable s m [],f_stable s m []] at dg
  unfold replay
  dsimp only
  rw [if_neg (Nat.not_le.mpr rank)]
  simp only [evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,dg,
    evalWithAnswerFn_pure]
  change (evalWithAnswerFn h (scanHt s D_LAYERS gd.pos.toNat fr fs) >>= _) = _
  rw [hs]
  change (WidthWire.unpack m s >>= _) = _
  rw [WidthWire.unpack,if_pos ok];rfl

theorem verify_of_replay (h : Hash) (msg : Message) (s : WidthWire.Short) (top : Node) (w : WidthWire.Long)
    (hr : evalWithAnswerFn h (replay msg s)=some (top,w)) :
    evalWithAnswerFn h (verify (msg,nodeLo top,s))=some () := by
  simp only [verify,evalWithAnswerFn_bind,hr,evalWithAnswerFn_pure]
  change (if nodeLo top=nodeLo top then some () else none)=_
  rw [if_pos rfl]

theorem verify_compressed (h : Hash) (msg : Message) (gd : GoodDigest) (m : List Bool) (w : WidthWire.Long)
    (p : ParsedSig) (top : Node) (ok : WidthWire.Packable m w) (hw : decodeSig w=some p)
    (dg : decodeHMsg (h (wireHMsg p.ctrFts.toNat p.r msg))=some gd)
    (hp : longPath h p D_LAYERS gd.pos.toNat (evalWithAnswerFn (WidthProjected.hash h) (bgsVerifyFtsM gd p.nodes))
      (WidthFlags.forest gd)=some (top,m)) :
    evalWithAnswerFn h (verify (msg,nodeLo top,WidthWire.compress m w))=some () := by
  let s := WidthWire.compress m w
  have he : WidthWire.expand m s=w := WidthWire.expand_compress _ _ ok
  have pp := decode_parsed m s
  rw [he,hw] at pp
  have ep := Option.some.inj pp
  rw [ep] at dg hp
  exact verify_of_replay _ _ _ _ _ (replay_complete _ _ _ _ _ _ (WidthWire.read_compress _ _ ok) dg hp)

#print axioms verify_compressed
end ShrincsGolfCandidate.Bgs4.WidthPublic
