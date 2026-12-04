import ShrincsGolfCandidate.Bgs4.WidthHeader

namespace ShrincsGolfCandidate.Bgs4.WidthNativeHeader
open ShrincsGolf OracleComp OracleSpec Wire Scheme Security.Circuit
/-- Branches of native_project after the circuit tag test. The guard comparison is the
low bit test of step XOR (74 >> depth), written as equality of its two low bits. -/
def branches (kind layer depth step : Nat) : Prop :=
  match kind with
  | 0 => step%2=1 ∧ (if layer<2 then step≠35 else if layer=2 then step≠65 else True)
  | 1 => True
  | 2 => depth%2=1 ∧ depth≠(if layer=3 then 7 else 9)
  | 3 => step%2 = (74/2^depth)%2
  | 5 => depth%2=0
  | 6 => depth≠5 ∧ depth%2=1
  | _ => False

def test (q : Query) : Prop :=
  let w := (unpackWord q.2 0).toNat
  branches (w/256%16) (w/4096%16) (w/2^28%32) (w/2^33%128)

theorem test_wire (b : Nat) (hb : 1 ≤ b) (k l t i j s : Nat) (ns : List Node) :
    test (wireCircuit b hb k l t i j s ns) ↔ branches (k%16) (l%16) (j%32) (s%128) := by
  have hw : unpackWord (wireCircuit b hb k l t i j s ns).2 0 = packHdr0 TAG_CIRCUIT k l i j s (hiMaskOf ns) := by
    rw [wireCircuit, query_word b hb _ (by omega)]; rfl
  unfold test
  rw [hw]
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

private theorem cap (d : Nat) : bgsCap d ≤ 5 := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | n+6 => simp [bgsCap]

theorem test_site (s : Site) (xs : List Node) : test (siteQuery s xs) ↔ WidthEdges.narrow s := by
  cases s with
  | bgsLeafChain pos l owner leaf step =>
    have hx : step.val <128 := lt_trans step.isLt (by decide)
    simp only [siteQuery,wireBgsGuard,test_wire,KIND_BGS_GUARD,WidthEdges.narrow,branches,BGS_L,
      Nat.mod_eq_of_lt hx]
    norm_num
    omega
  | bgsLeaf pos l owner leaf =>
    by_cases hc : l.val+1 < BGS_R <;> simp [siteQuery,hc,wireBgsLeaf,test_wire,KIND_BGS_LEAF,WidthEdges.narrow,branches]
  | bgsEdgeChain pos l owner d idx step =>
    have hd : d.val < 6 := d.isLt
    have hx : step.val <128 := lt_of_lt_of_le step.isLt ((cap _).trans (by decide))
    simp only [siteQuery,wireBgsGuard,test_wire,KIND_BGS_GUARD,branches,WidthEdges.narrow,
      Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt (show d.val<32 by omega)]
    obtain ⟨v,hv⟩ := d
    dsimp at *
    interval_cases v <;> norm_num [WidthEdges.edgeBase] <;> omega
  | bgsNode pos l owner d idx =>
    have hd : d.val <32 := lt_trans d.isLt (by decide)
    simp [siteQuery,wireBgsNode,test_wire,KIND_BGS_NODE,WidthEdges.narrow,branches,Nat.mod_eq_of_lt hd]
  | bgsMerkle pos h idx =>
    have hh : h.val<6 := h.isLt
    simp only [siteQuery,wireBgsMerkle,test_wire,KIND_BGS_MERKLE,WidthEdges.narrow,branches,
      Nat.mod_eq_of_lt (show h.val<32 by omega),BGS_U]
    omega
  | htF l tree leaf chain step =>
    have hl : l.val <4 := l.isLt
    have hs := step.isLt
    have hh : step.val <128 := lt_of_lt_of_le hs ((htW_sub_one_le_79 _).trans (by decide))
    simp only [siteQuery,wireF,test_wire,KIND_F_HT,WidthEdges.narrow,branches,Nat.mod_eq_of_lt hh,
      Nat.mod_eq_of_lt (show l.val<16 by omega)]
    obtain ⟨v,hv⟩ := l; dsimp at *
    interval_cases v <;> norm_num [htW] at * <;> omega
  | htLeaf => simp [siteQuery,wireWotsLeaf,test_wire,KIND_WOTS_LEAF,WidthEdges.narrow,branches]
  | htH l tree h idx =>
    have hl : l.val <4 := l.isLt
    have hs := h.isLt
    have hh : h.val<32 := lt_of_lt_of_le hs ((htHeight_le_ten _).trans (by decide))
    simp only [siteQuery,wireH,test_wire,KIND_H_HT,WidthEdges.narrow,branches,Nat.mod_eq_of_lt hh,
      Nat.mod_eq_of_lt (show l.val<16 by omega)]
    obtain ⟨v,hv⟩ := l; dsimp at *
    interval_cases v <;> norm_num [htHeight] at * <;> omega

theorem test_frame {q : Query} {s : Site} {xs : List Node} (hf : frame q = some (s,xs)) :
    test q ↔ WidthEdges.narrow s := by
  rw [(siteQuery_of_frame hf).1]
  exact test_site _ _

end ShrincsGolfCandidate.Bgs4.WidthNativeHeader
#print axioms ShrincsGolfCandidate.Bgs4.WidthNativeHeader.test_frame
