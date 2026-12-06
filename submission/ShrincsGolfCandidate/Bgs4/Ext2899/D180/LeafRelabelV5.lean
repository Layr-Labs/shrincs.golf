import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalDefs

/-! Relabeling the trailing two leaf bits inside one height-two subtree. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180

open Codebook

def leafBlock (x : Fin 32) : Fin 8 := ⟨x.val / 4, by have := x.isLt; omega⟩
def leafTag (x : Fin 32) : Fin 4 := ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩

def joinLeaf (block : Fin 8) (tag : Fin 4) : Fin 32 :=
  ⟨4 * block.val + tag.val, by have := block.isLt; have := tag.isLt; omega⟩

@[simp] theorem leafBlock_joinLeaf (block : Fin 8) (tag : Fin 4) :
    leafBlock (joinLeaf block tag) = block := by
  apply Fin.ext
  change (4 * block.val + tag.val) / 4 = block.val
  have := tag.isLt
  omega

@[simp] theorem leafTag_joinLeaf (block : Fin 8) (tag : Fin 4) :
    leafTag (joinLeaf block tag) = tag := by
  apply Fin.ext
  change (4 * block.val + tag.val) % 4 = tag.val
  have := tag.isLt
  omega

@[simp] theorem joinLeaf_split (x : Fin 32) : joinLeaf (leafBlock x) (leafTag x) = x := by
  apply Fin.ext
  exact Nat.div_add_mod x.val 4

def xorTag (k x : Fin 4) : Fin 4 := ⟨(k.val ^^^ x.val) % 4, Nat.mod_lt _ (by decide)⟩

theorem xorTag_involutive (k x : Fin 4) : xorTag k (xorTag k x) = x := by
  fin_cases k <;> fin_cases x <;> decide +kernel

theorem xorTag_div_two_iff (k x y : Fin 4) :
    (xorTag k x).val / 2 = (xorTag k y).val / 2 ↔ x.val / 2 = y.val / 2 := by
  fin_cases k <;> fin_cases x <;> fin_cases y <;> decide +kernel

theorem xorTag_comm (x y : Fin 4) : xorTag x y = xorTag y x := by
  fin_cases x <;> fin_cases y <;> decide +kernel

def relabelLeaf (block : Fin 8) (k : Fin 4) (x : Fin 32) : Fin 32 :=
  joinLeaf (leafBlock x) (if leafBlock x = block then xorTag k (leafTag x) else leafTag x)

@[simp] theorem leafBlock_relabel (block : Fin 8) (k : Fin 4) (x : Fin 32) :
    leafBlock (relabelLeaf block k x) = leafBlock x := by simp [relabelLeaf]

theorem relabelLeaf_involutive (block : Fin 8) (k : Fin 4) (x : Fin 32) :
    relabelLeaf block k (relabelLeaf block k x) = x := by
  calc
    _ = joinLeaf (leafBlock x) (leafTag x) := by
      conv_lhs => unfold relabelLeaf
      by_cases h : leafBlock x = block <;>
        simp only [leafBlock_joinLeaf, leafTag_joinLeaf, h, ↓reduceIte, xorTag_involutive]
    _ = x := joinLeaf_split x

theorem leafTag_relabel_eq (block : Fin 8) (k : Fin 4) (x : Fin 32) :
    leafTag (relabelLeaf block k x) =
      if leafBlock x = block then xorTag k (leafTag x) else leafTag x := by
  simp only [relabelLeaf, leafTag_joinLeaf]

theorem equal_tag_relabels (x y : Fin 32) (h : leafBlock x ≠ leafBlock y) :
    ({k : Fin 4 | leafTag (relabelLeaf (leafBlock x) k x) =
      leafTag (relabelLeaf (leafBlock x) k y)} : Finset (Fin 4)).card = 1 := by
  have heq : ∀ k : Fin 4, xorTag k (leafTag x) = leafTag y ↔
      k = xorTag (leafTag x) (leafTag y) := by
    intro k
    rw [xorTag_comm k]
    exact ⟨fun hk => by simpa only [xorTag_involutive] using congrArg (xorTag (leafTag x)) hk,
      fun hk => by rw [hk, xorTag_involutive]⟩
  have hset : ({k : Fin 4 | leafTag (relabelLeaf (leafBlock x) k x) =
      leafTag (relabelLeaf (leafBlock x) k y)} : Finset (Fin 4)) = {xorTag (leafTag x) (leafTag y)} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      leafTag_relabel_eq, if_true, if_neg h.symm, heq]
  rw [hset, Finset.card_singleton]

private theorem leaf_div_two (x : Fin 32) : x.val / 2 = 2 * (leafBlock x).val + (leafTag x).val / 2 := by
  change x.val / 2 = 2 * (x.val / 4) + (x.val % 4) / 2
  omega

theorem sharesPrefix_relabel (block : Fin 8) (k : Fin 4) (j : ℕ) (hj : j ≤ 5) (x y : Fin 32) :
    BgsLocal.sharesPrefix j (relabelLeaf block k x) (relabelLeaf block k y) ↔ BgsLocal.sharesPrefix j x y := by
  unfold BgsLocal.sharesPrefix
  by_cases h : j ≤ 3
  · rw [show 5 - j = 2 + (3 - j) by omega, pow_add]
    simp only [Nat.reducePow, ← Nat.div_div_eq_div_mul]
    change (leafBlock (relabelLeaf block k x)).val / 2 ^ (3-j) =
      (leafBlock (relabelLeaf block k y)).val / 2 ^ (3-j) ↔
      (leafBlock x).val / 2 ^ (3-j) = (leafBlock y).val / 2 ^ (3-j)
    simp
  by_cases h4 : j = 4
  · subst j
    simp only [Nat.reduceSub, pow_one, leaf_div_two, leafBlock_relabel]
    simp only [relabelLeaf, leafTag_joinLeaf]
    by_cases hxy : leafBlock x = leafBlock y
    · by_cases hx : leafBlock x = block
      · have hy := hxy.symm.trans hx
        simp only [hxy, hy, ↓reduceIte, Nat.add_right_inj, xorTag_div_two_iff]
      · simp only [hxy] at hx
        simp [hxy, hx]
    · have hne : (leafBlock x).val ≠ (leafBlock y).val := Fin.val_ne_of_ne hxy
      have ha := (leafTag x).isLt
      have hb := (leafTag y).isLt
      have hc := (if leafBlock x = block then xorTag k (leafTag x) else leafTag x).isLt
      have hd := (if leafBlock y = block then xorTag k (leafTag y) else leafTag y).isLt
      constructor <;> intro he <;> omega
  · have h5 : j = 5 := by omega
    subst j
    simp only [Nat.sub_self, pow_zero, Nat.div_one]
    rw [← Fin.ext_iff, ← Fin.ext_iff]
    exact ⟨fun h => by simpa [relabelLeaf_involutive] using congrArg (relabelLeaf block k) h, congrArg _⟩

theorem priorCoversReq_relabel (block : Fin 8) (k : Fin 4) (target prior : Fin 32 × BgsDigits) (i : Fin 6) :
    BgsLocal.priorCoversReq (relabelLeaf block k target.1, target.2) (relabelLeaf block k prior.1, prior.2) i ↔
      BgsLocal.priorCoversReq target prior i := by
  unfold BgsLocal.priorCoversReq
  split_ifs with h
  · unfold BgsLocal.divergesAt
    simp only [sharesPrefix_relabel block k i.val (by omega), sharesPrefix_relabel block k (i.val + 1) (by omega)]
  · have he : relabelLeaf block k prior.1 = relabelLeaf block k target.1 ↔ prior.1 = target.1 :=
      ⟨fun h => by simpa [relabelLeaf_involutive] using congrArg (relabelLeaf block k) h, congrArg _⟩
    exact and_congr_left' he

end ShrincsGolfCandidate.Bgs4.Ext2899.D180
