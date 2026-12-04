import ShrincsGolfCandidate.Bgs4.WidthAction

namespace ShrincsGolfCandidate.Bgs4.WidthAction
open ShrincsGolf OracleComp OracleSpec Wire Scheme Security.Circuit

/-- The width rule used by the native implementation on its public header fields. -/
def fieldsNarrow (kind layer depth step : Nat) : Prop :=
  match kind with
  | 0 => (step+1)%2=0 ∧ step+1 < htW layer-1
  | 1 => True
  | 2 => (depth+1)%2=0 ∧ depth+1 < htHeight layer
  | 3 => if depth = BGS_L then (step+1)%2 = 0 else
          (WidthEdges.edgeBase depth+(step+1))%2=1
  | 4 => False
  | 5 => depth%2=0
  | 6 => (depth+1)%2=0 ∧ depth+1 < BGS_U
  | _ => False

def headerNarrow (q : Query) : Prop :=
  let w := (unpackWord q.2 0).toNat
  fieldsNarrow ((w/256)%16) ((w/4096)%16) ((w/2^28)%32) ((w/2^33)%128)

theorem header_wireCircuit (b : Nat) (hb : 1 ≤ b) (k l t i j s : Nat) (ns : List Node) :
    headerNarrow (wireCircuit b hb k l t i j s ns) ↔ fieldsNarrow (k%16) (l%16) (j%32) (s%128) := by
  have h0 : unpackWord (wireCircuit b hb k l t i j s ns).2 0 = packHdr0 TAG_CIRCUIT k l i j s (hiMaskOf ns) := by
    rw [wireCircuit, query_word b hb _ (by omega)]; rfl
  unfold headerNarrow
  rw [h0]
  dsimp only
  have hk : (packHdr0 TAG_CIRCUIT k l i j s (hiMaskOf ns)).toNat / 256 % 16 = k%16 := by
    simp only [packHdr0, BitVec.toNat_ofNat, TAG_CIRCUIT]; omega
  have hl : (packHdr0 TAG_CIRCUIT k l i j s (hiMaskOf ns)).toNat / 4096 % 16 = l%16 := by
    simp only [packHdr0, BitVec.toNat_ofNat, TAG_CIRCUIT]; omega
  have hj : (packHdr0 TAG_CIRCUIT k l i j s (hiMaskOf ns)).toNat / 2^28 % 32 = j%32 := by
    simp only [packHdr0, BitVec.toNat_ofNat, TAG_CIRCUIT]; omega
  have hs : (packHdr0 TAG_CIRCUIT k l i j s (hiMaskOf ns)).toNat / 2^33 % 128 = s%128 := by
    simp only [packHdr0, BitVec.toNat_ofNat, TAG_CIRCUIT]; omega
  rw [hk,hl,hj,hs]

private theorem cap_lt (d : Nat) : bgsCap d ≤ 5 := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | n+6 => simp [bgsCap]

theorem header_siteQuery (s : Site) (xs : List Node) :
    headerNarrow (siteQuery s xs) ↔ WidthEdges.narrow s := by
  cases s with
  | bgsLeafChain pos l owner leaf step =>
    have h : step.val < 128 := lt_trans step.isLt (by decide)
    simp only [siteQuery,wireBgsGuard,header_wireCircuit,KIND_BGS_GUARD,
      Nat.mod_eq_of_lt h,WidthEdges.narrow]; rfl
  | bgsLeaf pos l owner leaf =>
    by_cases hg : l.val+1 < BGS_R <;>
      simp only [siteQuery,hg,↓reduceIte,wireBgsLeaf,header_wireCircuit,KIND_BGS_LEAF,WidthEdges.narrow] <;> rfl
  | bgsEdgeChain pos l owner d idx step =>
    have hd : d.val < 32 := lt_trans d.isLt (by decide)
    have hs : step.val < 128 := lt_of_lt_of_le step.isLt (le_trans (cap_lt _) (by decide))
    have hne : d.val ≠ BGS_L := Nat.ne_of_lt d.isLt
    simp [siteQuery,wireBgsGuard,header_wireCircuit,KIND_BGS_GUARD,WidthEdges.narrow,
      fieldsNarrow,Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt hs,hne]
  | bgsNode pos l owner d idx =>
    have hd : d.val < 32 := lt_trans d.isLt (by decide)
    simp [siteQuery,wireBgsNode,header_wireCircuit,KIND_BGS_NODE,WidthEdges.narrow,
      fieldsNarrow,Nat.mod_eq_of_lt hd]
  | bgsMerkle pos h idx =>
    have hh : h.val < 32 := lt_trans h.isLt (by decide)
    simp [siteQuery,wireBgsMerkle,header_wireCircuit,KIND_BGS_MERKLE,WidthEdges.narrow,
      fieldsNarrow,Nat.mod_eq_of_lt hh]
  | htF l tree leaf chain step =>
    have hl : l.val < 16 := lt_trans l.isLt (by decide)
    have hs : step.val < 128 := lt_of_lt_of_le step.isLt (le_trans (htW_sub_one_le_79 _) (by decide))
    simp [siteQuery,wireF,header_wireCircuit,KIND_F_HT,WidthEdges.narrow,
      fieldsNarrow,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hs]
  | htLeaf => simp [siteQuery,wireWotsLeaf,header_wireCircuit,KIND_WOTS_LEAF,WidthEdges.narrow,fieldsNarrow]
  | htH l tree h idx =>
    have hl : l.val < 16 := lt_trans l.isLt (by decide)
    have hh : h.val < 32 := lt_of_lt_of_le h.isLt (le_trans (htHeight_le_ten _) (by decide))
    simp [siteQuery,wireH,header_wireCircuit,KIND_H_HT,WidthEdges.narrow,
      fieldsNarrow,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hh]

theorem header_frame {q : Query} {s : Site} {xs : List Node} (hf : frame q = some (s,xs)) :
    headerNarrow q ↔ WidthEdges.narrow s := by
  rw [(siteQuery_of_frame hf).1]
  exact header_siteQuery _ _

end ShrincsGolfCandidate.Bgs4.WidthAction
