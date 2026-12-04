import ShrincsGolfCandidate.Bgs4.WidthWire
import ShrincsGolfCandidate.Bgs4.WidthBudget.ProjectedComplete
namespace ShrincsGolfCandidate.Bgs4.WidthFit
open ShrincsGolf Scheme
open scoped BigOperators
set_option exponentiation.threshold 30000
set_option maxRecDepth 10000

local instance : NeZero D_LAYERS := ⟨by decide⟩

private theorem sub {n : Nat} (s : BitVec n) (a b c d : Nat) (h : c+d≤b) :
    (s.extractLsb' a b).extractLsb' c d = s.extractLsb' (a+c) d := by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,
    show c+i<b by omega,Nat.add_assoc]

private theorem parts (s : WidthWire.Long) :
    let p := (decodeSig s).get (by rfl)
    WidthCounter.raw (WidthWire.long s).2.2 =
      (p.ctrFts.toNat,(p.ctrsHt 0).toNat,(p.ctrsHt 1).toNat,(p.ctrsHt 2).toNat,(p.ctrsHt 3).toNat) := by
  let c := (s.extractLsb' 23680 304).extractLsb' 184 120
  let d := c.extractLsb' 26 94
  let e := d.extractLsb' 23 71
  let f := e.extractLsb' 23 48
  change ((c.extractLsb' 0 26).toNat,(d.extractLsb' 0 23).toNat,(e.extractLsb' 0 23).toNat,
      (f.extractLsb' 0 24).toNat,(f.extractLsb' 24 24).toNat) =
    ((s.extractLsb' 23864 26).toNat,((s.extractLsb' 23890 23).setWidth 24).toNat,
      ((s.extractLsb' 23913 23).setWidth 24).toNat,(s.extractLsb' 23936 24).toNat,(s.extractLsb' 23960 24).toNat)
  simp (disch := decide) only [c,d,e,f,sub,BitVec.toNat_setWidth_of_le]

theorem encoded (p : ParsedSig) (hp : Encodable p) (hf : p.ctrFts.toNat < 2^25)
    (hw : ∑ l, (p.ctrsHt l).toNat / WidthBudget.width l ≤ 12) :
    WidthCounter.FitsTail (WidthWire.long (encodeSig p)).2.2 := by
  have e := parts (encodeSig p)
  simp only [decodeSig_encodeSig p hp,Option.get_some] at e
  simp only [WidthCounter.FitsTail,e]
  refine ⟨hf,?_⟩
  change (∑ l : Fin 4, (p.ctrsHt l).toNat / WidthBudget.width l) ≤ 12 at hw
  rw [Fin.sum_univ_four] at hw
  change (p.ctrsHt 0).toNat / 524288 + (p.ctrsHt 1).toNat / 524288 +
    (p.ctrsHt 2).toNat / 524288 + (p.ctrsHt 3).toNat / 1048576 ≤ 12 at hw
  change (p.ctrsHt 3).toNat / 1048576 + ((p.ctrsHt 2).toNat / 524288 +
    ((p.ctrsHt 1).toNat / 524288 + ((p.ctrsHt 0).toNat / 524288 + 0))) ≤ 12
  omega

#print axioms encoded
end ShrincsGolfCandidate.Bgs4.WidthFit
