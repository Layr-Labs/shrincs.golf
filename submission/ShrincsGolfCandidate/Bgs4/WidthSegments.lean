
import ShrincsGolfCandidate.Bgs4.WidthHonest
namespace ShrincsGolfCandidate.Bgs4.WidthPublic
open ShrincsGolf OracleComp OracleSpec Wire Codebook Scheme Security.Circuit
local instance : NeZero D_LAYERS := ⟨by decide⟩

def chainSeg (v : CircuitVals) (gd : GoodDigest) (cws : Fin D_LAYERS → WotsDigits) (l : Fin D_LAYERS) :=
  let w := wotsLeafOfPos l ⟨gd.pos.toNat,gd.pos.isLt⟩
  htSavedChains v l w.tree w.leaf (cws l)

def authSeg (v : CircuitVals) (gd : GoodDigest) (l : Fin D_LAYERS) :=
  let w := wotsLeafOfPos l ⟨gd.pos.toNat,gd.pos.isLt⟩
  htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl

theorem chainSeg_len (v gd cw l) : (chainSeg v gd cw l).length=htL l.val := by simp [chainSeg,htSavedChains]
theorem authSeg_len (v gd l) : (authSeg v gd l).length=htHeight l.val := by simp [authSeg,htAuthPath]

private theorem sectionSlice (all before part after : List Node) (j n : Nat)
    (eq : all = before ++ (part ++ after)) (hj : before.length=j) (hn : part.length=n)
    (hb : j+n≤TOTAL_NODES) :
    sliceNodes (fun i : Fin TOTAL_NODES => all.getD i.val 0) j n = part := by
  apply sliceNodes_eq _ _ _ _ hn hb
  intro i hi
  simp only [eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : before.length≤j+i),
    show j+i-before.length=i by omega,List.getElem?_append_left (by omega : i<part.length)]

theorem segments (v : CircuitVals) (gd : GoodDigest) (cw : Fin D_LAYERS → WotsDigits) :
    canonicalSigNodesList v gd cw = canonicalBgsFtsNodes v gd ++
      ((chainSeg v gd cw 0 ++ authSeg v gd 0) ++ ((chainSeg v gd cw 1 ++ authSeg v gd 1) ++
      ((chainSeg v gd cw 2 ++ authSeg v gd 2) ++ (chainSeg v gd cw 3 ++ authSeg v gd 3)))) := by
  change _ ++ (_ ++ (_ ++ (_ ++ (_ ++ [])))) = _
  simp only [List.append_nil]
  rfl

theorem canonical_ht_slice (h : Hash) (seed : BitVec 128) (v : CircuitVals) (hag : AgreesOnCircuit h seed v)
    (gd : GoodDigest) (cw : Fin D_LAYERS → WotsDigits) (l : Fin D_LAYERS) :
    sliceNodes (canonicalSigNodes v gd cw) (htSigBase l.val) (htL l.val) = chainSeg v gd cw l ∧
    sliceNodes (canonicalSigNodes v gd cw) (htSigBase l.val+htL l.val) (htHeight l.val) = authSeg v gd l := by
  have hf := (evalWithAnswerFn_bgsSignFtsM_spec h seed gd).2.1
  rw [eval_bgsSignFtsM_honest hag] at hf
  change (canonicalBgsFtsNodes v gd).length=62 at hf
  let f := canonicalBgsFtsNodes v gd
  let c := chainSeg v gd cw
  let a := authSeg v gd
  have hf' : f.length=62 := hf
  have hc : ∀ i, (c i).length=htL i.val := chainSeg_len v gd cw
  have ha : ∀ i, (a i).length=htHeight i.val := authSeg_len v gd
  have e := segments v gd cw
  change canonicalSigNodesList v gd cw = f ++ ((c 0++a 0)++((c 1++a 1)++((c 2++a 2)++(c 3++a 3)))) at e
  fin_cases l
  · constructor
    · apply sectionSlice (canonicalSigNodesList v gd cw) (f) (c 0) (a 0 ++ c 1 ++ a 1 ++ c 2 ++ a 2 ++ c 3 ++ a 3)
      · simpa only [List.append_assoc,List.append_nil] using e
      · simp only [List.length_append,hf',hc,ha]; rfl
      · exact hc _
      · decide
    · apply sectionSlice (canonicalSigNodesList v gd cw) (f ++ c 0) (a 0) (c 1 ++ a 1 ++ c 2 ++ a 2 ++ c 3 ++ a 3)
      · simpa only [List.append_assoc,List.append_nil] using e
      · simp only [List.length_append,hf',hc,ha]; rfl
      · exact ha _
      · decide
  · constructor
    · apply sectionSlice (canonicalSigNodesList v gd cw) (f ++ c 0 ++ a 0) (c 1) (a 1 ++ c 2 ++ a 2 ++ c 3 ++ a 3)
      · simpa only [List.append_assoc,List.append_nil] using e
      · simp only [List.length_append,hf',hc,ha]; rfl
      · exact hc _
      · decide
    · apply sectionSlice (canonicalSigNodesList v gd cw) (f ++ c 0 ++ a 0 ++ c 1) (a 1) (c 2 ++ a 2 ++ c 3 ++ a 3)
      · simpa only [List.append_assoc,List.append_nil] using e
      · simp only [List.length_append,hf',hc,ha]; rfl
      · exact ha _
      · decide
  · constructor
    · apply sectionSlice (canonicalSigNodesList v gd cw) (f ++ c 0 ++ a 0 ++ c 1 ++ a 1) (c 2) (a 2 ++ c 3 ++ a 3)
      · simpa only [List.append_assoc,List.append_nil] using e
      · simp only [List.length_append,hf',hc,ha]; rfl
      · exact hc _
      · decide
    · apply sectionSlice (canonicalSigNodesList v gd cw) (f ++ c 0 ++ a 0 ++ c 1 ++ a 1 ++ c 2) (a 2) (c 3 ++ a 3)
      · simpa only [List.append_assoc,List.append_nil] using e
      · simp only [List.length_append,hf',hc,ha]; rfl
      · exact ha _
      · decide
  · constructor
    · apply sectionSlice (canonicalSigNodesList v gd cw) (f ++ c 0 ++ a 0 ++ c 1 ++ a 1 ++ c 2 ++ a 2) (c 3) (a 3)
      · simpa only [List.append_assoc,List.append_nil] using e
      · simp only [List.length_append,hf',hc,ha]; rfl
      · exact hc _
      · decide
    · apply sectionSlice (canonicalSigNodesList v gd cw) (f ++ c 0 ++ a 0 ++ c 1 ++ a 1 ++ c 2 ++ a 2 ++ c 3) (a 3) ([])
      · simpa only [List.append_assoc,List.append_nil] using e
      · simp only [List.length_append,hf',hc,ha]; rfl
      · exact ha _
      · decide
end ShrincsGolfCandidate.Bgs4.WidthPublic
