import ShrincsGolfCandidate.Bgs4.WidthWitness
namespace ShrincsGolfCandidate.Bgs4.WidthSigner
open ShrincsGolf OracleComp OracleSpec Wire Scheme Codebook Security.Circuit
open private htMaxCtr_le_pow24 from ShrincsGolfCandidate.Bgs4.Budgets

noncomputable def fields (h : Hash) (sk : SecretKey) (msg : Message) (v : CircuitVals)
    (f : Nat) (gd : GoodDigest) (cs : Counters) (cw : Words) : ParsedSig :=
  ⟨salt h sk msg,canonicalSigNodes (WidthAction.values v) gd cw,BitVec.ofNat 26 f,fun l => BitVec.ofNat 24 (cs l)⟩

theorem parsed_witness {h sk msg v long f gd cs cw} (H : Honest h sk msg v long f gd cs cw) :
    let p := fields h sk msg v f gd cs cw
    decodeSig long = some p ∧ decodeHMsg (h (wireHMsg p.ctrFts.toNat p.r msg))=some gd ∧
      ∀ l : Fin D_LAYERS,
        let w := wotsLeafOfPos l (position gd)
        WidthBook.decode l.val (h (wireHWots l.val w.tree.val w.leaf.val (p.ctrsHt l).toNat
          ((WidthAction.values v).nv (honestMsgSite w))))=some (cw l) := by
  let p := fields h sk msg v f gd cs cw
  have dig := evalWithAnswerFn_searchLoop_some _ _ _ _ _ _ _ H.digest
  have df : f < M_FTS := by simpa only [Nat.zero_add] using dig.2.1
  have rootBound : f < 2^26 := df.trans_le (by decide)
  have cap (l : Fin D_LAYERS) : cs l < htMaxCtr l.val := by
    simpa only [Nat.zero_add] using (evalWithAnswerFn_searchLoop_some _ _ _ _ _ _ _ (H.words l)).2.1
  have ctr (l : Fin D_LAYERS) : (p.ctrsHt l).toNat=cs l :=
    Nat.mod_eq_of_lt (lt_of_lt_of_le (cap l) (htMaxCtr_le_pow24 _))
  have fit : Scheme.Encodable p := fun l => (ctr l).symm ▸ cap l
  refine ⟨?_,?_,?_⟩
  · rw [H.layout]
    exact decodeSig_encodeSig p fit
  · change decodeHMsg (h (wireHMsg ((BitVec.ofNat 26 f).toNat) (salt h sk msg) msg))=some gd
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt rootBound]
    exact dig.2.2
  · intro l
    change WidthBook.decode l.val (h (wireHWots _ _ _ (p.ctrsHt l).toNat _))=_
    rw [ctr]
    exact (evalWithAnswerFn_searchLoop_some _ _ _ _ _ _ _ (H.words l)).2.2

#print axioms parsed_witness
end ShrincsGolfCandidate.Bgs4.WidthSigner
