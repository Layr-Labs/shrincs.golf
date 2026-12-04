import ShrincsGolfCandidate.BigRung.Sec.LabelsStatements
import ShrincsGolfCandidate.BigRung.Sec.Extract.SpecFrames

namespace ShrincsGolfCandidate.BigRung.Sec.LabelsProofs

open ShrincsGolf Spec Sites Extract Extract.SpecBridge
open LabelsStatements (startOf)

noncomputable section

abbrev labelTable (hash : Hash) (sk : SecretKey) (v : Site) : BitVec 256 :=
  CircuitScheme.honestTable hash (startOf hash sk) v

def extChain (i : Fin LAYERS) (c : Fin (layer i).chains) : Fin ((shapeOf frozen).l i.val) :=
  Fin.cast (can_layer_l i).symm c

abbrev oval (hash : Hash) (sk : SecretKey) (i : Fin LAYERS) (q : BitVec 40)
    (c : Fin (layer i).chains) (pos : ℕ) : BitVec 129 :=
  ((FS hash sk).ots i.val q.toNat).val ((FS hash sk).oseed i.val q.toNat) (extChain i c) pos

abbrev fval (hash : Hash) (sk : SecretKey) (idx : BitVec 40) (gc : BitVec 12)
    (g : Fin child.k) (c : Fin child.s) (pos : ℕ) : BitVec 129 :=
  ((FS hash sk).child idx.toNat gc.toNat).cval ((FS hash sk).fseed idx.toNat gc.toNat) g c pos

abbrev gval (hash : Hash) (sk : SecretKey) (idx : BitVec 40) (gc : BitVec 12)
    (g : Fin child.k) (pos : ℕ) : BitVec 129 :=
  ((FS hash sk).child idx.toNat gc.toNat).gval ((FS hash sk).fseed idx.toNat gc.toNat) g pos

variable (hash : Hash) (sk : SecretKey)

theorem ofNat_addr {width : ℕ} (addr : BitVec width) : BitVec.ofNat width addr.toNat = addr :=
  (BitVec.ofNat_toNat width addr).trans (BitVec.setWidth_eq addr)

theorem label_eq (v : Site) (hv : v.kind ≠ .source) : labelTable hash sk v =
    hash (v.input (fun u => T129 (labelTable hash sk u)) (fun u => T128 (labelTable hash sk u))) :=
  CircuitScheme.honestTable_eq hash (startOf hash sk) v hv

private theorem label_source (v : Site) (hv : v.kind = .source) :
    labelTable hash sk v = startOf hash sk v := CircuitScheme.honestTable_source hash (startOf hash sk) v hv

theorem oslot_eq (i : Fin LAYERS) (q : BitVec 40) (c : Fin (layer i).chains)
    (p : Fin (layer i).radix) :
    T129 (labelTable hash sk (Site.oslot i q c p)) = oval hash sk i q c p.val := by
  obtain ⟨pos, hpos⟩ := p
  induction pos with
  | zero =>
    rw [Site.oslot_zero, label_source hash sk (.oseed i q c) rfl]
    rfl
  | succ pos ih =>
    rw [Site.oslot_succ, label_eq hash sk (.ostep i q c ⟨pos, by omega⟩) (by intro h; cases h)]
    simp only [Site.input]
    rw [ih (by omega)]
    change _ = chainVal _ _ (pos + 1)
    rw [chainVal_succ]
    change _ = T129 (hash (stepQuery (wordAH 2 i 0 q.toNat) c.val pos (oval hash sk i q c pos)))
    obtain ⟨hc, hp, _⟩ := frozen_layer_bounds i
    rw [ostep_bridge i q.toNat c.val pos q.isLt (by have := c.isLt; omega) (by omega),
      ofNat_addr q]

theorem fslot_eq (idx : BitVec 40) (gc : BitVec 12) (g : Fin child.k) (c : Fin child.s)
    (p : Fin child.w) :
    T129 (labelTable hash sk (Site.fslot idx gc g c p)) = fval hash sk idx gc g c p.val := by
  obtain ⟨pos, hpos⟩ := p
  induction pos with
  | zero =>
    rw [Site.fslot_zero, label_source hash sk (.fseed idx gc g c) rfl]
    rfl
  | succ pos ih =>
    rw [Site.fslot_succ, label_eq hash sk (.fstep idx gc g c ⟨pos, by omega⟩) (by intro h; cases h)]
    simp only [Site.input]
    rw [ih (by omega)]
    change _ = chainVal _ _ (pos + 1)
    rw [chainVal_succ]
    change _ = T129 (hash (stepQuery (wordAF 7 gc.toNat g.val idx.toNat) c.val pos
      (fval hash sk idx gc g c pos)))
    rw [fstep_bridge _ _ _ _ _ idx.isLt gc.isLt (lt_trans g.isLt (by decide))
      (lt_trans c.isLt (by decide)) (lt_trans (Nat.lt_of_succ_lt hpos) (by decide))]
    rw [ofNat_addr idx, ofNat_addr gc]

theorem gslot_eq (idx : BitVec 40) (gc : BitVec 12) (g : Fin child.k) (p : Fin child.w2) :
    T129 (labelTable hash sk (Site.gslot idx gc g p)) = gval hash sk idx gc g p.val := by
  obtain ⟨pos, hpos⟩ := p
  induction pos with
  | zero =>
    rw [Site.gslot_zero, label_eq hash sk (.fgrp idx gc g) (by intro h; cases h)]
    simp only [Site.input, Site.fend]
    change _ = T129 (hash (packQuery (wordAF 8 gc.toNat g.val idx.toNat)
      (List.ofFn (fun c : Fin child.s => fval hash sk idx gc g c (child.w - 1)))))
    rw [fgrp_bridge _ _ _ idx.isLt gc.isLt (lt_trans g.isLt (by decide))]
    rw [ofNat_addr idx, ofNat_addr gc]
    exact congrArg (fun ends => T129 (hash (fgrpQuery idx gc (BitVec.ofNat 4 g.val) ends)))
      (funext fun c => fslot_eq hash sk idx gc g c _)
  | succ pos ih =>
    rw [Site.gslot_succ, label_eq hash sk (.fgstep idx gc g ⟨pos, by omega⟩) (by intro h; cases h)]
    simp only [Site.input]
    rw [ih (by omega)]
    change _ = chainVal _ _ (pos + 1)
    rw [chainVal_succ]
    change _ = T129 (hash (stepQuery (wordAF 9 gc.toNat g.val idx.toNat) 0 pos
      (gval hash sk idx gc g pos)))
    rw [fgstep_bridge _ _ _ _ idx.isLt gc.isLt (lt_trans g.isLt (by decide))
      (lt_trans (Nat.lt_of_succ_lt hpos) (by decide))]
    rw [ofNat_addr idx, ofNat_addr gc]

structure LabelsSlot : Prop where
  oseed : ∀ hash sk i q c, T129 (labelTable hash sk (.oseed i q c)) = oval hash sk i q c 0
  ostep : ∀ hash sk i q c p, T129 (labelTable hash sk (.ostep i q c p)) = oval hash sk i q c (p.val + 1)
  fseed : ∀ hash sk idx gc g c, T129 (labelTable hash sk (.fseed idx gc g c)) = fval hash sk idx gc g c 0
  fstep : ∀ hash sk idx gc g c p,
    T129 (labelTable hash sk (.fstep idx gc g c p)) = fval hash sk idx gc g c (p.val + 1)
  fgrp : ∀ hash sk idx gc g, T129 (labelTable hash sk (.fgrp idx gc g)) = gval hash sk idx gc g 0
  fgstep : ∀ hash sk idx gc g p,
    T129 (labelTable hash sk (.fgstep idx gc g p)) = gval hash sk idx gc g (p.val + 1)

theorem labelsSlot : LabelsSlot where
  oseed hash sk i q c := oslot_eq hash sk i q c ⟨0, radix_pos i⟩
  ostep hash sk i q c p := oslot_eq hash sk i q c ⟨p.val + 1, by have := p.isLt; omega⟩
  fseed hash sk idx gc g c := fslot_eq hash sk idx gc g c ⟨0, child_radix_pos.1⟩
  fstep hash sk idx gc g c p := fslot_eq hash sk idx gc g c ⟨p.val + 1, by have := p.isLt; omega⟩
  fgrp hash sk idx gc g := gslot_eq hash sk idx gc g ⟨0, child_radix_pos.2⟩
  fgstep hash sk idx gc g p := gslot_eq hash sk idx gc g ⟨p.val + 1, by have := p.isLt; omega⟩

theorem opk_eq (i : Fin LAYERS) (q : BitVec 40) :
    T128 (labelTable hash sk (.opk i q)) = (FS hash sk).opkH i.val q.toNat := by
  rw [label_eq hash sk (.opk i q) (by intro h; cases h)]
  simp only [Site.input, Site.oend]
  change _ = T128 (hash (packQuery (wordAH 3 i.val 0 q.toNat) (List.ofFn _)))
  have hl : (shapeOf frozen).l i.val = (layer i).chains := can_layer_l i
  rw [List.ofFn_congr hl _, opk_bridge i _ q.isLt, ofNat_addr q]
  apply congrArg T128
  apply congrArg hash
  apply congrArg (opkQuery i q)
  funext c
  change _ = oval hash sk i q c ((frozen.layer i.val).radix c.val - 1)
  rw [frozen_radix i c.val c.isLt]
  exact oslot_eq hash sk i q c _

theorem fpk_eq (idx : BitVec 40) (gc : BitVec 12) :
    T128 (labelTable hash sk (.fpk idx gc)) = (FS hash sk).fpkH idx.toNat gc.toNat := by
  rw [label_eq hash sk (.fpk idx gc) (by intro h; cases h)]
  simp only [Site.input, Site.gend]
  change _ = T128 (hash (packQuery (wordAF 10 gc.toNat 0 idx.toNat)
    (List.ofFn (fun g : Fin child.k => gval hash sk idx gc g (child.w2 - 1)))))
  rw [fpk_bridge _ _ idx.isLt gc.isLt]
  rw [ofNat_addr idx, ofNat_addr gc]
  exact congrArg (fun ends => T128 (hash (fpkQuery idx gc ends)))
    (funext fun g => gslot_eq hash sk idx gc g _)

end

end ShrincsGolfCandidate.BigRung.Sec.LabelsProofs

#print axioms ShrincsGolfCandidate.BigRung.Sec.LabelsProofs.labelsSlot
#print axioms ShrincsGolfCandidate.BigRung.Sec.LabelsProofs.opk_eq
#print axioms ShrincsGolfCandidate.BigRung.Sec.LabelsProofs.fpk_eq
