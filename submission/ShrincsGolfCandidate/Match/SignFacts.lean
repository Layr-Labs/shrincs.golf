-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.Bind
import ShrincsGolfCandidate.Match.SkelCorrFts
import ShrincsGolfCandidate.S2795.RedCircuitFts

/-! Node ranges and signature layout shared by correctness and machine refinement. -/
namespace ShrincsGolfCandidate.S2769
open ShrincsGolf OracleComp OracleSpec Scheme
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2769.Bind (lvls)

namespace Bind2
theorem lvls_len (l lf : Nat) : pathLen l lf - 1 = lvls l lf + 1 := by
  have h1 := shallow_lt l lf
  have h2 : 9 ≤ htHeight l := by unfold htHeight; split <;> decide
  unfold lvls pathLen; omega
theorem laySlot_four (p : HTPos) : laySlot p 4 = N_MERKLE := by
  rw [← slotBits_length p]
  simp only [slotBits, List.length_append, List.length_map, List.length_range, List.length_flatMap, laySlot,
    show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

end Bind2

namespace Corr
open Bind2 (laySlot_four)

theorem zero_chain : InChain 0 := by decide
theorem chain_step1 {x : Node} (hx : InChain x) : InStep1 x := lt_of_lt_of_le hx (Nat.mul_le_mul_right _ (by decide))
theorem seed_in (x : BitVec 128) : InStep1 (seedNode x) := by
  unfold InStep1 seedNode
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (x.isLt.trans (by decide))]
  exact x.isLt.trans (by decide)
theorem start_in (l : Nat) (co : List Nat) (lf ch : Nat) : InChain (startOf l co lf ch) := by
  have e : ∀ x cs, polyAt x cs < P_F := fun x cs => by
    cases cs
    · rw [polyAt]; decide
    · exact Nat.mod_lt _ (by decide)
  unfold InChain startOf; rw [BitVec.toNat_ofNat]
  exact ((Nat.mod_le _ _).trans_lt (e _ _)).trans (by decide)
theorem getD_in {P : Node → Prop} (h0 : P 0) {L : List Node} (hL : ∀ x ∈ L, P x) (i : Nat) : P (L.getD i 0) := by
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem _ _ hi]; exact hL _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; exact h0

/-- Block `l` of four blocks behind `E`. -/
theorem block_getD {α : Type} (z : α) (E : List α) (c : Nat → List α) (off len : Nat → Nat) (h0 : E.length = off 0) (hs : ∀ l < 4, off (l + 1) = off l + len l)
    (hc : ∀ l < 4, (c l).length = len l) {l : Nat} (hl : l < 4) {j : Nat} (hj : j < len l) :
    (E ++ c 0 ++ c 1 ++ c 2 ++ c 3).getD (off l + j) z = (c l).getD j z := by
  have s0 := hs 0 (by decide); have s1 := hs 1 (by decide); have s2 := hs 2 (by decide); have s3 := hs 3 (by decide)
  have c0 := hc 0 (by decide); have c1 := hc 1 (by decide); have c2 := hc 2 (by decide); have c3 := hc 3 (by decide)
  simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1 s2 s3
  have right {A B : List α} {n j : Nat} (hA : A.length = n) : (A ++ B).getD (n + j) z = B.getD j z := by
    rw [List.getD_append_right _ _ _ _ (by omega), hA, Nat.add_sub_cancel_left]
  interval_cases l
  · rw [List.append_assoc, List.append_assoc, List.append_assoc, right h0, List.getD_append _ _ _ _ (by omega)]
  · rw [List.append_assoc, List.append_assoc, right (n := off 1) (by simp only [List.length_append]; omega), List.getD_append _ _ _ _ (by omega)]
  · rw [List.append_assoc, right (n := off 2) (by simp only [List.length_append]; omega), List.getD_append _ _ _ _ (by omega)]
  · rw [right (n := off 3) (by simp only [List.length_append]; omega)]

/-! ### Slots -/

theorem slotBits_eq (p : HTPos) : slotBits p = (List.range p.uLog).map (ftsBits p.uLog) ++ (List.range (layLen p 0)).map (fun j => layBits 0 (p.leafAt 0) (j + 1)) ++
    (List.range (layLen p 1)).map (fun j => layBits 1 (p.leafAt 1) (j + 1)) ++ (List.range (layLen p 2)).map (fun j => layBits 2 (p.leafAt 2) (j + 1)) ++
    (List.range (layLen p 3)).map (fun j => layBits 3 (p.leafAt 3) (j + 1)) := by
  simp [slotBits, List.range_succ, List.append_assoc]
theorem slot_lay (p : HTPos) {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen p l) : (slotBits p).getD (laySlot p l + j) 0 = layBits l (p.leafAt l) (j + 1) := by
  rw [slotBits_eq]
  refine (block_getD 0 _ (fun l => (List.range (layLen p l)).map fun j => layBits l (p.leafAt l) (j + 1)) (laySlot p) (layLen p) ?_ (fun _ _ => rfl) (fun l _ => ?_) hl hj).trans ?_
  · rw [List.length_map, List.length_range]; rfl
  · rw [List.length_map, List.length_range]
  · exact getD_map_range _ _ hj
theorem slot_fts (p : HTPos) {j : Nat} (hj : j < p.uLog) : (slotBits p).getD j 0 = ftsBits p.uLog j := by
  rw [slotBits, List.getD_append _ _ _ _ (by rw [List.length_map, List.length_range]; exact hj), getD_map_range _ _ hj]

theorem slotMods_eq (p : HTPos) : slotMods p = (List.range p.uLog).map (ftsMod p.uLog) ++ (List.range (layLen p 0)).map (fun j => layMod 0 (p.leafAt 0) (j + 1)) ++
    (List.range (layLen p 1)).map (fun j => layMod 1 (p.leafAt 1) (j + 1)) ++ (List.range (layLen p 2)).map (fun j => layMod 2 (p.leafAt 2) (j + 1)) ++
    (List.range (layLen p 3)).map (fun j => layMod 3 (p.leafAt 3) (j + 1)) := by
  simp [slotMods, List.range_succ, List.append_assoc]
theorem slotMod_lay (p : HTPos) {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen p l) : slotMod p (laySlot p l + j) = layMod l (p.leafAt l) (j + 1) := by
  rw [slotMod, slotMods_eq]
  refine (block_getD 1 _ (fun l => (List.range (layLen p l)).map fun j => layMod l (p.leafAt l) (j + 1)) (laySlot p) (layLen p) ?_ (fun _ _ => rfl) (fun l _ => ?_) hl hj).trans ?_
  · rw [List.length_map, List.length_range]; rfl
  · rw [List.length_map, List.length_range]
  · exact getD_map_range _ _ hj
theorem slotMod_fts (p : HTPos) {j : Nat} (hj : j < p.uLog) : slotMod p j = ftsMod p.uLog j := by
  rw [slotMod, slotMods, List.getD_append _ _ _ _ (by rw [List.length_map, List.length_range]; exact hj), getD_map_range _ _ hj]

theorem slot_lt (p : HTPos) {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen p l) : laySlot p l + j < N_MERKLE := by
  have h4 := laySlot_four p
  have e : ∀ l < 4, laySlot p (l + 1) ≤ laySlot p 4 := by intro l hl; interval_cases l <;> simp only [laySlot] <;> omega
  have := e l hl
  rw [laySlot] at this; omega
theorem fts_lt (p : HTPos) {j : Nat} (hj : j < p.uLog) : j < N_MERKLE := by
  have h4 := laySlot_four p; simp only [laySlot] at h4; omega

/-- Sent nodes of layer `l`. -/
def blk (o : Nat → LayerOut) (l : Nat) : List Node := if l = 3 then ((o 3).path.drop 1).dropLast else (o l).path.drop 1
theorem sent_eq (f : FtsOut) (o : Nat → LayerOut) : sentNodes f o = f.path ++ blk o 0 ++ blk o 1 ++ blk o 2 ++ blk o 3 := rfl
theorem out_hi (r : MRVal) (p : HTPos) (f : FtsOut) (o : Nat → LayerOut) : (mkSig r p f o).hi = fun j => highOf p (sentNodes f o) j.val := by rw [mkSig]
theorem out_stream (r : MRVal) (p : HTPos) (f : FtsOut) (o : Nat → LayerOut) : (mkSig r p f o).stream = streamOf p (sentNodes f o) := by rw [mkSig]

end Corr
end ShrincsGolfCandidate.S2769
