import ShrincsGolfCandidate.BigRung.Sec.LabelsProofsSlot

namespace ShrincsGolfCandidate.BigRung.Sec.LabelsProofs

open ShrincsGolf Spec Sites Extract Extract.SpecBridge

def addressNode {width : ℕ} {Value : Type*} (branch : ℕ → ℕ → Value → Value → Value)
    (leaf : ℕ → Value) : ℕ → BitVec width → Value
  | 0, addr => leaf addr.toNat
  | height + 1, addr => branch (height + 1) addr.toNat
      (addressNode branch leaf height (2 * addr)) (addressNode branch leaf height (2 * addr + 1))

def SubtreeFits (width height addr : ℕ) : Prop := (addr + 1) * 2 ^ height ≤ 2 ^ width

theorem addressNode_eq_merkleNode {width : ℕ} {Value : Type*} (branch : ℕ → ℕ → Value → Value → Value)
    (leaf : ℕ → Value) (height : ℕ) (addr : BitVec width) (hf : SubtreeFits width height addr.toNat) :
    addressNode branch leaf height addr = merkleNode branch leaf height addr.toNat := by
  induction height generalizing addr with
  | zero => rfl
  | succ height ih =>
    have rightFit : (2 * addr.toNat + 1 + 1) * 2 ^ height ≤ 2 ^ width := calc
      _ = (addr.toNat + 1) * 2 ^ (height + 1) := by rw [pow_succ]; ring
      _ ≤ _ := hf
    have leftFit := (Nat.mul_le_mul_right (2 ^ height) (Nat.le_succ (2 * addr.toNat + 1))).trans rightFit
    have bound := (Nat.le_mul_of_pos_right (2 * addr.toNat + 1 + 1) (pow_pos (by decide : 0 < 2) height)).trans rightFit
    have lv : BitVec.ofNat width (2 * addr.toNat) = 2 * addr := by rw [BitVec.ofNat_mul, ofNat_addr]; rfl
    have rv : BitVec.ofNat width (2 * addr.toNat + 1) = 2 * addr + 1 := by rw [BitVec.ofNat_add, lv]; rfl
    have leftNat : (2 * addr).toNat = 2 * addr.toNat := by
      rw [← lv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have rightNat : (2 * addr + 1).toNat = 2 * addr.toNat + 1 := by
      rw [← rv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [addressNode, merkleNode_succ, ih (2 * addr) (by rwa [SubtreeFits, leftNat]),
      ih (2 * addr + 1) (by rwa [SubtreeFits, rightNat]), leftNat, rightNat]

variable (hash : Hash) (sk : SecretKey)

theorem onodeAt_wrapped (i : Fin LAYERS) (height : Fin ((layer i).height + 1)) (addr : BitVec 40) :
    T128 (labelTable hash sk (Site.onodeAt i height addr)) =
      addressNode ((FS hash sk).onode i.val) ((FS hash sk).opkH i.val) height.val addr := by
  induction height using Fin.induction generalizing addr with
  | zero => exact opk_eq hash sk i addr
  | succ height ih =>
    rw [Site.onodeAt_succ, label_eq hash sk (.onode i height addr) (by intro h; cases h)]
    simp only [Site.input]
    rw [ih (2 * addr), ih (2 * addr + 1)]
    change _ = T128 (hash (nodeQuery (wordAH 4 i.val (height.val + 1) addr.toNat) _ _))
    have he := (frozen_layer_bounds i).2.2
    rw [onode_bridge i _ _ (by have := height.isLt; omega) addr.isLt, ofNat_addr addr]
    rfl

theorem fnodeAt_wrapped (idx : BitVec 40) (height : Fin (FOREST_HEIGHT + 1)) (addr : BitVec 12) :
    T128 (labelTable hash sk (Site.fnodeAt idx height addr)) =
      addressNode ((FS hash sk).fnode idx.toNat) ((FS hash sk).fpkH idx.toNat) height.val addr := by
  induction height using Fin.induction generalizing addr with
  | zero => exact fpk_eq hash sk idx addr
  | succ height ih =>
    rw [Site.fnodeAt_succ, label_eq hash sk (.fnode idx height addr) (by intro h; cases h)]
    simp only [Site.input]
    rw [ih (2 * addr), ih (2 * addr + 1)]
    change _ = T128 (hash (nodeQuery (wordAF 11 addr.toNat (height.val + 1) idx.toNat) _ _))
    rw [fnode_bridge _ _ _ idx.isLt (lt_of_le_of_lt height.isLt (by decide)) addr.isLt,
      ofNat_addr idx, ofNat_addr addr]
    rfl

theorem onodeAt_eq (i : Fin LAYERS) (height : Fin ((layer i).height + 1)) (addr : BitVec 40)
    (hf : SubtreeFits 40 height.val addr.toNat) :
    T128 (labelTable hash sk (Site.onodeAt i height addr)) = (FS hash sk).onodeH i.val height.val addr.toNat :=
  (onodeAt_wrapped hash sk i height addr).trans (addressNode_eq_merkleNode _ _ _ _ hf)

theorem fnodeAt_eq (idx : BitVec 40) (height : Fin (FOREST_HEIGHT + 1)) (addr : BitVec 12)
    (hf : SubtreeFits 12 height.val addr.toNat) :
    T128 (labelTable hash sk (Site.fnodeAt idx height addr)) = (FS hash sk).fnodeH idx.toNat height.val addr.toNat :=
  (fnodeAt_wrapped hash sk idx height addr).trans (addressNode_eq_merkleNode _ _ _ _ hf)

theorem rootAt_eq (idx : BitVec 40) (tree : Fin FOREST_TREES) :
    T128 (labelTable hash sk (Site.rootAt idx tree)) = (FS hash sk).frootsH idx.toNat tree := by
  have ht : tree.val < 2 ^ 12 := lt_trans tree.isLt (by decide)
  have hn : (BitVec.ofNat 12 tree.val).toNat = tree.val := Nat.mod_eq_of_lt ht
  have hf : SubtreeFits 12 FOREST_HEIGHT tree.val :=
    (Nat.mul_le_mul_right (2 ^ FOREST_HEIGHT) tree.isLt).trans (by decide)
  change _ = (FS hash sk).fnodeH idx.toNat FOREST_HEIGHT tree.val
  simpa only [Site.rootAt, Fin.val_last, hn] using fnodeAt_eq hash sk idx (Fin.last FOREST_HEIGHT)
    (BitVec.ofNat 12 tree.val) (by simpa only [Fin.val_last, hn] using hf)

theorem froot_eq (idx : BitVec 40) :
    T128 (labelTable hash sk (.froot idx)) = (FS hash sk).fkeyH idx.toNat := by
  rw [label_eq hash sk (.froot idx) (by intro h; cases h)]
  simp only [Site.input]
  change _ = T128 (hash (rootsQuery (wordAF 12 0 0 idx.toNat)
    (List.ofFn (fun t : Fin FOREST_TREES => (FS hash sk).frootsH idx.toNat t))))
  rw [froot_bridge _ idx.isLt, ofNat_addr idx]
  exact congrArg (fun roots => T128 (hash (frootQuery idx roots))) (funext (rootAt_eq hash sk idx))

def LabelsNodeInRange : Prop :=
  ∀ (hash : Hash) (sk : SecretKey),
    (∀ i q, T128 (labelTable hash sk (.opk i q)) = (FS hash sk).opkH i.val q.toNat) ∧
    (∀ i e g, SubtreeFits 40 (e.val + 1) g.toNat →
      T128 (labelTable hash sk (.onode i e g)) = (FS hash sk).onodeH i.val (e.val + 1) g.toNat) ∧
    (∀ idx gc, T128 (labelTable hash sk (.fpk idx gc)) = (FS hash sk).fpkH idx.toNat gc.toNat)

theorem labelsNodeInRange : LabelsNodeInRange := fun hash sk =>
  ⟨opk_eq hash sk, fun i e g hf => onodeAt_eq hash sk i e.succ g hf, fpk_eq hash sk⟩

theorem onode_eq_of_FRange (i : Fin LAYERS) (e : Fin (layer i).height) (g : BitVec 40) {left right : BitVec 128}
    (hr : FRange (.onode i.val (e.val + 1) g.toNat left right)) :
    T128 (labelTable hash sk (.onode i e g)) = (FS hash sk).onodeH i.val (e.val + 1) g.toNat := by
  apply onodeAt_eq hash sk i e.succ
  have hg := hr.1.2.2.2
  rw [frozen_shape_off] at hg
  have eh := (layer_chains_le i).2
  have he := e.isLt
  have bound : g.toNat < 2 ^ (40 - (e.val + 1)) :=
    hg.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  change (g.toNat + 1) * 2 ^ (e.val + 1) ≤ 2 ^ 40
  exact (Nat.mul_le_mul_right _ bound).trans (by rw [← pow_add, Nat.sub_add_cancel (by omega)])

theorem fnode_eq_of_FRange (idx : BitVec 40) (e : Fin FOREST_HEIGHT) (y : BitVec 12) {left right : BitVec 128}
    (hr : FRange (.fnode idx.toNat (e.val + 1) y.toNat left right)) :
    T128 (labelTable hash sk (.fnode idx e y)) = (FS hash sk).fnodeH idx.toNat (e.val + 1) y.toNat := by
  apply fnodeAt_eq hash sk idx e.succ
  have hy : y.toNat < FOREST_TREES * 2 ^ (FOREST_HEIGHT - (e.val + 1)) := hr.1.2.2.2
  change (y.toNat + 1) * 2 ^ (e.val + 1) ≤ 2 ^ 12
  exact (Nat.mul_le_mul_right _ hy).trans (by
    rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel e.isLt]; decide)

end ShrincsGolfCandidate.BigRung.Sec.LabelsProofs

#print axioms ShrincsGolfCandidate.BigRung.Sec.LabelsProofs.labelsNodeInRange
#print axioms ShrincsGolfCandidate.BigRung.Sec.LabelsProofs.onodeAt_wrapped
#print axioms ShrincsGolfCandidate.BigRung.Sec.LabelsProofs.fnodeAt_wrapped
#print axioms ShrincsGolfCandidate.BigRung.Sec.LabelsProofs.onode_eq_of_FRange
#print axioms ShrincsGolfCandidate.BigRung.Sec.LabelsProofs.fnode_eq_of_FRange
#print axioms ShrincsGolfCandidate.BigRung.Sec.LabelsProofs.rootAt_eq
#print axioms ShrincsGolfCandidate.BigRung.Sec.LabelsProofs.froot_eq
