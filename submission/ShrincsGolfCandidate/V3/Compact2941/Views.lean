import ShrincsGolfCandidate.V3.Compact2941.Wire
import ShrincsGolfCandidate.V3.Spec
namespace ShrincsGolfCandidate.V3.Compact2941.Views
open ShrincsGolf Wire
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option exponentiation.threshold 30000
private theorem nested {n : Nat} (x : BitVec n) (i size j len : Nat) (fit : j+len≤size) :
    (x.extractLsb' i size).extractLsb' j len = x.extractLsb' (i+j) len := by
  apply BitVec.eq_of_getLsbD_eq;intro k hk
  simp only [BitVec.getLsbD_extractLsb',hk,decide_true,Bool.true_and,
    show j+k<size by omega,Nat.add_assoc]

/-- The original and compact parsers retain the nonce in the first 128 bits. -/
def randomizer (p : Prefix) : Requests.Node := (p.extractLsb' 0 64,p.extractLsb' 64 64)

theorem rand (w : Long) : randomizer (longView w).lowNodes = (Spec.decodeSig w).rand := by
  change ((w.extractLsb' 0 23296).extractLsb' 0 64,(w.extractLsb' 0 23296).extractLsb' 64 64) = _
  rw [nested,nested] <;> first | rfl | decide

private theorem c1_join (w : Long) :
    w.extractLsb' 23404 23 = w.extractLsb' 23424 3 ++ w.extractLsb' 23404 20 := by
  let x := w.extractLsb' 23404 23
  have h : x.extractLsb' 20 3 ++ x.extractLsb' 0 20 = x := BitVec.extractLsb'_append_extractLsb'
  dsimp only [x] at h
  simp (disch:=decide) only [nested] at h
  exact h.symm

theorem c0 (w : Long) : (longView w).c0 = ((Spec.decodeSig w).ht 0).ctr := by
  change (((w.extractLsb' 23296 256).extractLsb' 41 215).extractLsb' 0 23) = (w.extractLsb' 23296 64).extractLsb' 41 23
  simp (disch:=decide) only [nested]

theorem c1 (w : Long) : (longView w).c1 = ((Spec.decodeSig w).ht 1).ctr := by
  change (((((w.extractLsb' 23296 256).extractLsb' 41 215).extractLsb' 23 192).extractLsb' 44 148).extractLsb' 0 23) = ((w.extractLsb' 23424 64).extractLsb' 0 3 ++ (w.extractLsb' 23360 64).extractLsb' 44 20)
  simp (disch:=decide) only [nested]
  exact c1_join w

theorem c2 (w : Long) : (longView w).c2 = ((Spec.decodeSig w).ht 2).ctr := by
  change ((((((w.extractLsb' 23296 256).extractLsb' 41 215).extractLsb' 23 192).extractLsb' 44 148).extractLsb' 23 125).extractLsb' 0 23) = (w.extractLsb' 23424 64).extractLsb' 3 23
  simp (disch:=decide) only [nested]

theorem c3 (w : Long) : (longView w).c3 = ((Spec.decodeSig w).ht 3).ctr := by
  change (((((((w.extractLsb' 23296 256).extractLsb' 41 215).extractLsb' 23 192).extractLsb' 44 148).extractLsb' 23 125).extractLsb' 23 102).extractLsb' 0 22) = (w.extractLsb' 23424 64).extractLsb' 26 22
  simp (disch:=decide) only [nested]

theorem fts (w : Long) : (longView w).f = (Spec.decodeSig w).ctrFts := by
  change ((((((((((w.extractLsb' 23296 256).extractLsb' 41 215).extractLsb' 23 192).extractLsb' 44 148).extractLsb' 23 125).extractLsb' 23 102).extractLsb' 22 80).extractLsb' 16 64).extractLsb' 55 9) ++ ((((((((w.extractLsb' 23296 256).extractLsb' 41 215).extractLsb' 23 192).extractLsb' 44 148).extractLsb' 23 125).extractLsb' 23 102).extractLsb' 22 80).extractLsb' 0 16)) = ((w.extractLsb' 23488 64).extractLsb' 55 9 ++ (w.extractLsb' 23424 64).extractLsb' 48 16)
  simp (disch:=decide) only [nested]

open private tailWord_encodeSig extract_t0_w0 extract_t0_w2 extract_t1_w1 extract_t1_w3 extract_t3_ft from ShrincsGolfCandidate.V3.Spec

private theorem top02_slice (w : Long) : (longView w).w02 =
    (w.extractLsb' 23296 64).extractLsb' 0 41 := by
  change (w.extractLsb' 23296 256).extractLsb' 0 41 = _
  simp (disch:=decide) only [nested]
private theorem top02_join (x : BitVec 64) (a : BitVec 20) (b : BitVec 21)
    (ha : x.extractLsb' 21 20 = a) (hb : x.extractLsb' 0 21 = b) :
    x.extractLsb' 0 41 = a ++ b := by
  let y := x.extractLsb' 0 41
  have e : y.extractLsb' 21 20 ++ y.extractLsb' 0 21 = y := BitVec.extractLsb'_append_extractLsb'
  dsimp only [y] at e
  simp (disch:=decide) only [nested,Nat.zero_add] at e
  rw [← ha,← hb]
  exact e.symm
private theorem top02_field (s : Spec.Sig) :
    (Spec.sigTailWord s ⟨0,by decide⟩).extractLsb' 0 41 = ((Spec.sigWotsTop s ⟨2,by decide⟩).cast (by decide) : BitVec 20) ++ ((Spec.sigWotsTop s ⟨0,by decide⟩).cast (by decide) : BitVec 21) :=
  top02_join _ _ _ (extract_t0_w2 s) (extract_t0_w0 s)

theorem top02 (s : Spec.Sig) : (longView (Spec.encodeSig s)).w02 = ((Spec.sigWotsTop s ⟨2,by decide⟩).cast (by decide) : BitVec 20) ++ ((Spec.sigWotsTop s ⟨0,by decide⟩).cast (by decide) : BitVec 21) :=
  (top02_slice _).trans ((congrArg (fun x : BitVec 64 => x.extractLsb' 0 41)
    (tailWord_encodeSig s (⟨0,by decide⟩ : Fin 4))).trans (top02_field s))

private theorem top13_slice (w : Long) : (longView w).w13 =
    (w.extractLsb' 23360 64).extractLsb' 0 44 := by
  change (((w.extractLsb' 23296 256).extractLsb' 41 215).extractLsb' 23 192).extractLsb' 0 44 = _
  simp (disch:=decide) only [nested]
private theorem top13_join (x : BitVec 64) (a : BitVec 22) (b : BitVec 22)
    (ha : x.extractLsb' 22 22 = a) (hb : x.extractLsb' 0 22 = b) :
    x.extractLsb' 0 44 = a ++ b := by
  let y := x.extractLsb' 0 44
  have e : y.extractLsb' 22 22 ++ y.extractLsb' 0 22 = y := BitVec.extractLsb'_append_extractLsb'
  dsimp only [y] at e
  simp (disch:=decide) only [nested,Nat.zero_add] at e
  rw [← ha,← hb]
  exact e.symm
private theorem top13_field (s : Spec.Sig) :
    (Spec.sigTailWord s ⟨1,by decide⟩).extractLsb' 0 44 = ((Spec.sigWotsTop s ⟨3,by decide⟩).cast (by decide) : BitVec 22) ++ ((Spec.sigWotsTop s ⟨1,by decide⟩).cast (by decide) : BitVec 22) :=
  top13_join _ _ _ (extract_t1_w3 s) (extract_t1_w1 s)

theorem top13 (s : Spec.Sig) : (longView (Spec.encodeSig s)).w13 = ((Spec.sigWotsTop s ⟨3,by decide⟩).cast (by decide) : BitVec 22) ++ ((Spec.sigWotsTop s ⟨1,by decide⟩).cast (by decide) : BitVec 22) :=
  (top13_slice _).trans ((congrArg (fun x : BitVec 64 => x.extractLsb' 0 44)
    (tailWord_encodeSig s (⟨1,by decide⟩ : Fin 4))).trans (top13_field s))

private theorem topBgs_slice (w : Long) : (longView w).bgs =
    (w.extractLsb' 23488 64).extractLsb' 0 55 := by
  change ((((((((w.extractLsb' 23296 256).extractLsb' 41 215).extractLsb' 23 192).extractLsb' 44 148).extractLsb' 23 125).extractLsb' 23 102).extractLsb' 22 80).extractLsb' 16 64).extractLsb' 0 55 = _
  simp (disch:=decide) only [nested]
private theorem topBgs_field (s : Spec.Sig) :
    (Spec.sigTailWord s ⟨3,by decide⟩).extractLsb' 0 55 = Spec.sigFtsTop s :=
  extract_t3_ft s

theorem topBgs (s : Spec.Sig) : (longView (Spec.encodeSig s)).bgs = Spec.sigFtsTop s :=
  (topBgs_slice _).trans ((congrArg (fun x : BitVec 64 => x.extractLsb' 0 55)
    (tailWord_encodeSig s (⟨3,by decide⟩ : Fin 4))).trans (topBgs_field s))
end ShrincsGolfCandidate.V3.Compact2941.Views
