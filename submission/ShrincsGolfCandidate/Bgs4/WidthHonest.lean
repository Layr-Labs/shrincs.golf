import ShrincsGolfCandidate.Bgs4.WidthProjected

namespace ShrincsGolfCandidate.Bgs4.WidthProjected
open ShrincsGolf OracleComp OracleSpec
open Wire Codebook Scheme Security.Circuit

/-- The collision target of a framed physical reply is 128 bits at a narrow gate
    or the public root, and 129 bits at each remaining gate. -/
theorem binding_target (h : Hash) (v : CircuitVals) {q : Query} {s : Site} {xs : List Node}
    (hf : frame q = some (s,xs)) :
    matchesSite (values v) s (ansNode (hash h q)) ↔
      if s = topRootSite ∨ WidthEdges.narrow s then
        nodeLo (ansNode (h q)) = nodeLo (v.nv s)
      else ansNode (h q) = v.nv s := by
  rw [hash,WidthAction.hash,WidthAction.reply_frame _ hf,WidthAction.siteReply_node]
  by_cases ht : s = topRootSite
  · subst s
    simp [matchesSite,WidthAction.values_nv,WidthAction.node_lo]
  · by_cases hn : WidthEdges.narrow s
    · simp only [matchesSite, ht, hn, WidthAction.values_nv, WidthAction.node_narrow hn,
        false_or, ↓reduceIte]
      exact ⟨fun e => by simpa only [seedNode,nodeLo_mkNode] using congrArg nodeLo e, congrArg seedNode⟩
    · simp [matchesSite,ht,hn,WidthAction.node_wide]

theorem label_seed (v : CircuitVals) (s : Seed) :
    labelNode (values v) (.inl s) = seedNode (v.sv s) := rfl

theorem honest_message (v : CircuitVals) (w : WotsLeaf) :
    (values v).nv (honestMsgSite w) = v.nv (honestMsgSite w) :=
  WidthAction.node_wide (WidthEdges.honest_message w) _

theorem honest_sign {base : Hash} {sk : SecretKey} {msg : Message} {v : CircuitVals} {sig : Bytes S_BYTES}
    (ok : evalWithAnswerFn (overlay base (skSeedOf sk) v) (sign (sk,msg)) = some sig) :
    let h := overlay base (skSeedOf sk) v
    let r := (h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128
    ∃ (ctrFts : Nat) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      evalWithAnswerFn h (searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0) = some (ctrFts,gd) ∧
      (∀ l : Fin D_LAYERS,
        let w := wotsLeafOfPos l ⟨gd.pos.toNat,gd.pos.isLt⟩
        evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w)))
          (WidthBook.decode l.val) (htMaxCtr l.val) 0) = some (ctrs l,cws l)) ∧
      sig = encodeSig ⟨r, canonicalSigNodes (values v) gd cws, BitVec.ofNat 26 ctrFts,
        fun l => BitVec.ofNat 24 (ctrs l)⟩ := by
  have hag := WidthAction.agrees wots base (skSeedOf sk) v
  rw [sign,WidthAction.eval_run] at ok
  obtain ⟨fc,gd,cs,ws,hF,hW,bytes⟩ := eval_signIdeal_honest hag ok
  simp only [hash_prfmsg,eval_search_mdig] at hF
  simp only [honest_message,eval_search_wots] at hW
  refine ⟨fc,gd,cs,ws,hF,hW,?_⟩
  simpa only [hash_prfmsg] using bytes

/-- Deterministic localization, with the adversary-facing raw MDIG value and all
    signature openings bound to the width-specific planted circuit. -/
theorem localize {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun (hash h) (values v) disclosed signedWots signedDigests)
    {msg : Message} {sig : Bytes S_BYTES}
    (ok : evalWithAnswerFn h (verify (msg,nodeLo (v.nv topRootSite),sig)) = some ()) :
    ∃ (p : ParsedSig) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      decodeSig sig = some p ∧ decodeHMsg (h (wireHMsg p.ctrFts.toNat p.r msg)) = some gd ∧
      bgsDigestCovered signedDigests gd ∧
      (∀ l : Fin D_LAYERS, signedWots (wotsLeafOfPos l ⟨gd.pos.toNat,gd.pos.isLt⟩) = some (ctrs l,cws l)) ∧
      p.nodes = canonicalSigNodes (values v) gd cws ∧
      p.ctrsHt = (fun l => BitVec.ofNat 24 (ctrs l)) ∧
      sig = encodeSig ⟨p.r, canonicalSigNodes (values v) gd cws, p.ctrFts,
          fun l => BitVec.ofNat 24 (ctrs l)⟩ := by
  have ok' : evalWithAnswerFn (hash h) (verifyIdeal (msg,nodeLo ((values v).nv topRootSite),sig)) = some () := by
    simpa [verify,WidthAction.eval_run,WidthAction.node_lo] using ok
  obtain ⟨p,gd,ctrs,cws,hd,hm,hs,hw,hn,hc,he⟩ := localize_forgery hrun ok'
  exact ⟨p,gd,ctrs,cws,hd,by simpa only [hash_mdig] using hm,hs,hw,hn,hc,he⟩

end ShrincsGolfCandidate.Bgs4.WidthProjected
