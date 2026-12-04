import ShrincsGolfCandidate.BigRung.Sec.LabelsHonestSearch
import ShrincsGolfCandidate.BigRung.Sec.LabelsProofsNodes

namespace ShrincsGolfCandidate.BigRung.Sec.Labels

open ShrincsGolf
open ShrincsGolfCandidate.BigRung.Spec
open Extract.SpecBridge Sites

abbrev Row := ℕ × List ℕ
abbrev Part := List (BitVec 129) × List (BitVec 128)

theorem parsed_idx_lt {a : BitVec 256} {f : Gen.DigestFields} (hf : frozen.parseDigest a = some f) :
    f.idx < 2 ^ 40 := by
  have hb := (Spec.parseDigest_facts _ _ _ hf).1
  rw [Spec.frozen_Htot] at hb
  exact lt_trans hb (by decide : 2 ^ HYPERTREE_BITS < 2 ^ 40)

theorem key_lt {idx : ℕ} (hi : idx < 2 ^ 40) (i : ℕ) : keyOf idx i < 2 ^ 40 :=
  lt_of_le_of_lt (Nat.div_le_self ..) hi

theorem toNat_addr {w x : ℕ} (hx : x < 2 ^ w) : (BitVec.ofNat w x).toNat = x :=
  Nat.mod_eq_of_lt hx

theorem div_level_lt {w e x : ℕ} (he : e ≤ w) (hx : x < 2 ^ w) : x / 2 ^ e < 2 ^ (w - e) := by
  apply Nat.div_lt_of_lt_mul
  rwa [← pow_add, Nat.add_sub_of_le he]

theorem fits_level {w e y : ℕ} (he : e ≤ w) (hy : y < 2 ^ (w - e)) : LabelsProofs.SubtreeFits w e y := by
  calc (y + 1) * 2 ^ e ≤ 2 ^ (w - e) * 2 ^ e := Nat.mul_le_mul_right _ hy
       _ = 2 ^ w := by rw [← pow_add, Nat.sub_add_cancel he]

theorem node_at_layer (H : Hash) (sk : SecretKey) (i : Fin LAYERS)
    (e : Fin ((layer i).height + 1)) (y : ℕ) (he : e.val ≤ 40) (hy : y < 2 ^ (40 - e.val)) :
    nodeVal H sk (Site.onodeAt i e (BitVec.ofNat 40 y)) = (FS H sk).onodeH i.val e.val y := by
  have ht := toNat_addr (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
  have hb := fits_level he hy
  change T128 (LabelsProofs.labelTable H sk _) = _
  simpa only [ht] using LabelsProofs.onodeAt_eq H sk i e (BitVec.ofNat 40 y) (by rwa [ht])

theorem forest_root_read (H : Hash) (sk : SecretKey) {idx : ℕ} (hb : idx < 2 ^ 40) :
    nodeVal H sk (.froot (BitVec.ofNat 40 idx)) = (FS H sk).fkeyH idx := by
  change T128 (LabelsProofs.labelTable H sk _) = _
  simpa only [toNat_addr hb] using LabelsProofs.froot_eq H sk (BitVec.ofNat 40 idx)

noncomputable abbrev msgAt (H : Hash) (sk : SecretKey) (idx i : ℕ) := msgOf frozen H sk frozenConv i (keyOf idx i)

def treeAt (H : Hash) (sk : SecretKey) (idx i : ℕ) (x : List ℕ) : BitVec 128 × Part :=
  let q := keyOf idx i
  let L := frozen.layer i
  Spec.eval H (Spec.otsTree L sk i (q / 2 ^ L.h) (q % 2 ^ L.h) (some x))

theorem msgAt_zero (H : Hash) (sk : SecretKey) (idx : ℕ) : msgAt H sk idx 0 = (FS H sk).fkeyH idx := by
  simp only [msgAt, keyOf, Gen.off_zero, pow_zero, Nat.div_one]
  rfl

theorem next_msg (H : Hash) (sk : SecretKey) (idx i : ℕ) (hi : i < frozen.d) :
    msgAt H sk idx (i + 1) = (FS H sk).onodeH i (frozen.layer i).h (keyOf idx i / 2 ^ (frozen.layer i).h) := by
  simp only [msgAt, keyOf, frozen.off_succ i hi, pow_add, ← Nat.div_div_eq_div_mul]
  rfl

theorem treeAt_root (H : Hash) (sk : SecretKey) (idx i : ℕ) (hi : i < frozen.d) (x : List ℕ)
    (hx : DigitsOk (frozen.layer i) x) : (treeAt H sk idx i x).1 = msgAt H sk idx (i + 1) := by
  rw [next_msg H sk idx i hi]
  apply otsTree_root frozen H sk frozenConv _
  rintro _ heq
  cases heq
  exact hx

theorem layer_root_read (H : Hash) (sk : SecretKey) {idx : ℕ} (hb : idx < 2 ^ 40) (i : Fin LAYERS) :
    nodeVal H sk (Site.onodeAt i ⟨(layer i).height, Nat.lt_succ_self _⟩
      (BitVec.ofNat 40 (keyOf idx i.val / 2 ^ (layer i).height))) = msgAt H sk idx (i.val + 1) := by
  have hh : ∀ j : Fin LAYERS, (layer j).height ≤ 40 := by decide
  rw [next_msg H sk idx i.val i.isLt, can_layer_h i]
  exact node_at_layer H sk i _ _ (hh i) (div_level_lt (hh i) (key_lt hb i.val))

noncomputable def searchAt (H : Hash) (sk : SecretKey) (idx i : ℕ) : Option Row :=
  Spec.eval H (Spec.search (Spec.layerInput i (keyOf idx i) (msgAt H sk idx i))
    (Spec.decodeDigits (frozen.layer i)) 0 (2 ^ (frozen.layer i).ctrBits))

noncomputable def rows (H : Hash) (sk : SecretKey) (idx : ℕ) (i : ℕ) : ℕ → Option (List Row)
  | 0 => some []
  | fuel + 1 => (searchAt H sk idx i).bind fun row => (rows H sk idx (i + 1) fuel).map (row :: ·)

def renderRows (H : Hash) (sk : SecretKey) (idx i : ℕ) : List Row → List (ℕ × Part)
  | [] => []
  | row :: rest => (row.1, (treeAt H sk idx i row.2).2) :: renderRows H sk idx (i + 1) rest

theorem layersPure_rows (H : Hash) (sk : SecretKey) {idx : ℕ} (hb : idx < 2 ^ 40) (i fuel : ℕ)
    (hi : i + fuel ≤ frozen.d) : layersPure H sk idx i (msgAt H sk idx i) fuel = rows H sk idx i fuel := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    have hlt : i < LAYERS := by change i < frozen.d; omega
    rw [layersPure, rows]
    rw [← searchAt]
    cases searchAt H sk idx i with
    | none => rfl
    | some row =>
      obtain ⟨ctr, x⟩ := row
      simp only [dif_pos hlt, Option.bind_some, layer_root_read H sk hb ⟨i, hlt⟩,
        ih (i + 1) (by omega)]

theorem searchAt_good (H : Hash) (sk : SecretKey) (idx i : ℕ) (hi : i < frozen.d) (row : Row)
    (hr : searchAt H sk idx i = some row) :
    DigitsOk (frozen.layer i) row.2 ∧
      (FS H sk).hdigits i (keyOf idx i) = some (fun c => row.2.getD c.val 0) := by
  have hd := (search_some H _ _ _ 0 row.1 row.2 hr).1
  refine ⟨Spec.frozen_digitsOk _ _ _ hi hd, ?_⟩
  change (Spec.decodeDigits (frozen.layer i) (H (Spec.layerInput i (keyOf idx i) (msgAt H sk idx i)
    (((searchAt H sk idx i).map Prod.fst).getD 0)))).map _ = _
  rw [hr]
  change (Spec.decodeDigits _ (H (Spec.layerInput i _ _ row.1))).map _ = _
  rw [hd]; rfl

theorem rows_good (H : Hash) (sk : SecretKey) (idx i fuel : ℕ) (hi : i + fuel ≤ frozen.d) (ls : List Row)
    (hr : rows H sk idx i fuel = some ls) : ls.length = fuel ∧ ∀ k, k < fuel →
      searchAt H sk idx (i + k) = some (ls.getD k (0, [])) := by
  induction fuel generalizing i ls with
  | zero => cases hr; exact ⟨rfl, by omega⟩
  | succ fuel ih =>
    rw [rows] at hr
    obtain ⟨row, hs, hrest⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨rest, ht, rfl⟩ := Option.map_eq_some_iff.mp hrest
    obtain ⟨hlen, hentry⟩ := ih (i + 1) (by omega) rest ht
    refine ⟨by simp [hlen], ?_⟩
    rintro (_ | k) hk
    · exact hs
    · simpa only [List.getD_cons_succ, Nat.add_right_comm i 1, Nat.add_assoc] using hentry k (by omega)

theorem layersSign_rows (H : Hash) (sk : SecretKey) (idx i fuel : ℕ) (hi : i + fuel ≤ frozen.d) :
    Spec.eval H (Spec.layersSign frozen sk idx i (msgAt H sk idx i) fuel) =
      (rows H sk idx i fuel).map (renderRows H sk idx i) := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    rw [Spec.layersSign, Spec.eval_bind, rows]
    rw [show Spec.eval H (Spec.search (Spec.layerInput i (idx / 2 ^ frozen.off i) (msgAt H sk idx i))
      (Spec.decodeDigits (frozen.layer i)) 0 (2 ^ (frozen.layer i).ctrBits)) = searchAt H sk idx i from rfl]
    cases hs : searchAt H sk idx i with
    | none => rfl
    | some row =>
      obtain ⟨ctr, x⟩ := row
      have hlt : i < frozen.d := by omega
      have hr := treeAt_root H sk idx i hlt x (searchAt_good H sk idx i hlt (ctr, x) hs).1
      simp only [Spec.eval_bind, Option.bind_some]
      simp only [treeAt, keyOf] at hr
      rw [hr, ih (i + 1) (by omega)]
      cases rows H sk idx (i + 1) fuel <;> rfl

def forestAt (H : Hash) (sk : SecretKey) (f : Gen.DigestFields) :=
  Spec.eval H (Spec.forest frozen sk f.idx f.cs (some (f.ranks.map frozen.unrankCodeword)))

theorem forestAt_root (H : Hash) (sk : SecretKey) (f : Gen.DigestFields) :
    (forestAt H sk f).1 = msgAt H sk f.idx 0 := by
  rw [msgAt_zero]
  apply forest_fkey frozen H sk frozenConv _
  rintro ws heq t
  cases heq
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases f.ranks[t]? with
  | none => exact Spec.wordOk_nil _
  | some rank => exact Spec.unrankCodeword_ok _ _

def packRows (H : Hash) (sk : SecretKey) (R : BitVec 128) (ctr : ℕ) (f : Gen.DigestFields)
    (ls : List Row) : Bytes frozen.S :=
  let parts := renderRows H sk f.idx 0 ls
  Spec.encodeSig frozen ⟨R, ctr, parts.map Prod.fst, (forestAt H sk f).2, parts.map Prod.snd⟩

theorem sign_after_digest (H : Hash) (sk : SecretKey) (m : Message) (ctr : ℕ) (f : Gen.DigestFields)
    (hs : Spec.eval H (Spec.search (Spec.digestInput (T128 (H (randQuery sk m))) m) frozen.parseDigest 0
      (2 ^ frozen.dctrBits)) = some (ctr, f)) : Spec.eval H (Spec.sign frozen sk m) =
      (rows H sk f.idx 0 frozen.d).map (packRows H sk (T128 (H (randQuery sk m))) ctr f) := by
  simp only [Spec.sign, Spec.eval_bind, Spec.eval_ask, hs]
  rw [← forestAt, forestAt_root, layersSign_rows H sk f.idx 0 frozen.d (by omega)]
  cases rows H sk f.idx 0 frozen.d <;> rfl

theorem opened_lt {a : BitVec 256} {f : Gen.DigestFields} (hf : frozen.parseDigest a = some f)
    (t : Fin FOREST_TREES) : openedOf f t.val < 2 ^ 12 := by
  have hc := (Spec.parseDigest_facts _ _ _ hf).2.2.2 t.val t.isLt
  have ht := t.isLt
  change t.val < 4 at ht
  change f.cs.getD t.val 0 < 128 at hc
  change t.val * 128 + f.cs.getD t.val 0 < 4096
  omega

theorem disc_digits_good (H : Hash) (sk : SecretKey) (f : Gen.DigestFields) (ls : List Row)
    (hr : rows H sk f.idx 0 frozen.d = some ls) (i : Fin LAYERS) :
    let x := (ls.getD i.val (0, [])).2
    DigitsOk (frozen.layer i.val) x ∧
      (FS H sk).hdigits i.val (keyOf f.idx i.val) = some (fun c => x.getD c.val 0) ∧
      ∀ c, ((discOf f (codeFor f) ls).digits i c).val = x.getD c.val 0 := by
  have hs := (rows_good H sk f.idx 0 frozen.d (by omega) ls hr).2 i.val i.isLt
  rw [Nat.zero_add] at hs
  obtain ⟨hok, hd⟩ := searchAt_good H sk f.idx i.val i.isLt _ hs
  refine ⟨hok, hd, fun c => ?_⟩
  have hb := hok c.val (by rw [can_layer_l]; exact c.isLt)
  rw [frozen_radix i _ c.isLt] at hb
  exact Nat.min_eq_left hb

end ShrincsGolfCandidate.BigRung.Sec.Labels

#print axioms ShrincsGolfCandidate.BigRung.Sec.Labels.layersPure_rows
#print axioms ShrincsGolfCandidate.BigRung.Sec.Labels.layersSign_rows
#print axioms ShrincsGolfCandidate.BigRung.Sec.Labels.rows_good
