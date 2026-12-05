import ShrincsGolfCandidate.V3.R2aSigEncode
import ShrincsGolfCandidate.R2a.WireIface

/-!
# R2a wire round trip and `R2a.Spec.WireCodec` instance

`encodeSig` ORs the puts of `semPuts σ` at their wire positions. `semPutsW` carries each put's width, and its
(position, width) list is `staticShape`. Partitioning `staticShape` at bit 22829 matches `expectedShapes` (exact
wire order: field lo/hi puts, 7 base-5 limbs, 5 counters), whose contiguity on `[0, 23367)` is checked in O(N) by the
kernel. That immediately yields Nodup, pairwise disjointness, bounds, full coverage of `[0, 23367)`, and exact
classification without any O(N²) kernel check or unfolding of the 376-entry put list during proof search.

Main exports:
- `decodeSig_encodeSig`: `WellFormed σ → decodeSig (encodeSig σ) = σ`
- `canonical_encodeSig`: `WellFormed σ → UnpackSpec.canonical (encodeSig σ)`
- `encodeSig_decodeSig`: `UnpackSpec.canonical b → encodeSig (decodeSig b) = b`
- `wellFormed_decodeSig`: `UnpackSpec.canonical b → WellFormed (decodeSig b)`
- `decodeSig_cleared`: `R2a.Spec.CarryCleared (decodeSig b)`
- `honest_wellFormed`: `R2a.Spec.v3SignStructF h sk msg = some σ → WellFormed σ`
- `wireCodec`: `R2a.Spec.WireCodec` instance
-/

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.V3 Rv RvCommon UnpackSpec VerifyUnpack PackSpec R2aSigWire R2aSigEncode
open ShrincsGolfCandidate.R2a.Requests ShrincsGolfCandidate.R2a.Digits

namespace ShrincsGolfCandidate.V3.R2aSigRound

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private abbrev Sig := ShrincsGolfCandidate.R2a.Spec.Sig
private abbrev Wire := UnpackSpec.Wire

/-! ### Bit-level OR packing and structural extraction -/

theorem orPack_testBit : ∀ (ps : List (Nat × Nat)) (P b : Nat),
    (orPack P ps).testBit b = (P.testBit b || ps.any (fun x => decide (x.2 ≤ b) && x.1.testBit (b - x.2)))
  | [], P, b => by simp [orPack]
  | (v, pos) :: ps, P, b => by
    simp only [orPack]
    rw [orPack_testBit ps, Nat.testBit_or, Nat.testBit_shiftLeft, List.any_cons]
    simp only [ge_iff_le, Bool.or_assoc]

/-- Extraction: a put whose range no other put's bits reach is read back exactly. -/
theorem orPack_extract (ps : List (Nat × Nat)) (v pos w : Nat) (hmem : (v, pos) ∈ ps) (hv : v < 2 ^ w)
    (hother : ∀ x ∈ ps, x ≠ (v, pos) → ∀ b, pos ≤ b → b < pos + w → x.2 ≤ b → x.1.testBit (b - x.2) = false) :
    (orPack 0 ps >>> pos) % 2 ^ w = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, orPack_testBit, Nat.zero_testBit, Bool.false_or]
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and]
    by_cases hb : v.testBit i = true
    · rw [hb]
      apply List.any_eq_true.mpr
      exact ⟨(v, pos), hmem, by simp [hb]⟩
    · rw [Bool.not_eq_true] at hb
      rw [hb]
      apply List.any_eq_false.mpr
      intro x hx
      by_cases hxe : x = (v, pos)
      · subst hxe
        simp [hb]
      · have hx' := hother x hx hxe (pos + i) (by omega) (by omega)
        by_cases hle : x.2 ≤ pos + i
        · simp [hle, hx' hle]
        · simp [hle]
  · simp only [hi, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem eq_of_map_nodup {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | c :: cs, hnd, a, b, ha, hb, heq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (heq ▸ List.mem_map_of_mem hb') hnd.1
    · exact absurd (heq.symm ▸ List.mem_map_of_mem ha') hnd.1
    · exact eq_of_map_nodup hnd.2 ha' hb' heq

private theorem perm_filter_append {α : Type} (p : α → Bool) :
    ∀ l : List α, l.Perm (l.filter p ++ l.filter (fun x => !p x))
  | [] => List.Perm.nil
  | a :: l => by
    have ih := perm_filter_append p l
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons a).trans List.perm_middle.symm
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact ih.cons a

/-! ### `semPuts` with widths, and its O(N)-checked static shape -/

structure WState where
  acc : Nat
  j : Nat
  g : Nat
  puts : List (Nat × Nat × Nat)

def semStepW (σ : Sig) (st : WState) (f : Field) : WState :=
  let n := sigNode σ f.slot
  let st := { st with puts := (n.2.1.toNat % 2 ^ f.hiW, f.hiPos, f.hiW) ::
    (n.1.toNat >>> f.shift, f.pos, 64 - f.shift) :: st.puts }
  if f.kind = 0 then st
  else
    let acc := (st.acc + nodeDigit f n * 5 ^ st.j) % 2 ^ 64
    if st.j + 1 = 27 then { acc := 0, j := 0, g := st.g + 1, puts := (acc, 22829 + 63 * st.g, 63) :: st.puts }
    else { st with acc := acc, j := st.j + 1 }

def ctrW (σ : Sig) : List (Nat × Nat × Nat) :=
  [(σ.ctrFts.toNat, 23252, 24), ((σ.ht 0).ctr.toNat, 23276, 23), ((σ.ht 1).ctr.toNat, 23299, 23),
    ((σ.ht 2).ctr.toNat, 23322, 23), ((σ.ht 3).ctr.toNat, 23345, 22)]

def semPutsW (σ : Sig) : List (Nat × Nat × Nat) :=
  let st := fields.foldl (semStepW σ) ⟨0, 0, 0, []⟩
  ((st.acc, 22829 + 63 * st.g, 45) :: st.puts).reverse ++ ctrW σ

def vp (x : Nat × Nat × Nat) : Nat × Nat := (x.1, x.2.1)
def shp (x : Nat × Nat × Nat) : Nat × Nat := (x.2.1, x.2.2)

theorem foldW_vp (σ : Sig) : ∀ (fs : List Field) (a : WState) (b : SState),
    a.acc = b.acc → a.j = b.j → a.g = b.g → a.puts.map vp = b.puts →
    let a' := fs.foldl (semStepW σ) a
    let b' := fs.foldl (semStep σ) b
    a'.acc = b'.acc ∧ a'.j = b'.j ∧ a'.g = b'.g ∧ a'.puts.map vp = b'.puts
  | [], a, b, h1, h2, h3, h4 => ⟨h1, h2, h3, h4⟩
  | f :: fs, a, b, h1, h2, h3, h4 => by
    simp only [List.foldl_cons]
    apply foldW_vp σ fs
    all_goals
      unfold semStepW semStep
      by_cases hk : f.kind = 0
      · simp [hk, h1, h2, h3, ← h4, vp]
      · by_cases hj : b.j + 1 = 27 <;> simp [hk, hj, h1, h2, h3, ← h4, vp]

theorem semPutsW_vp (σ : Sig) : (semPutsW σ).map vp = semPuts σ := by
  obtain ⟨h1, _, h3, h4⟩ := foldW_vp σ fields ⟨0, 0, 0, []⟩ ⟨0, 0, 0, []⟩ rfl rfl rfl rfl
  unfold semPutsW semPuts
  simp only [List.map_append, List.map_reverse, List.map_cons, h4, h1, h3, ctrW, vp, List.map_nil]
  rfl

structure ZState where
  j : Nat
  g : Nat
  puts : List (Nat × Nat)

def shapeStep (st : ZState) (f : Field) : ZState :=
  let st := { st with puts := (f.hiPos, f.hiW) :: (f.pos, 64 - f.shift) :: st.puts }
  if f.kind = 0 then st
  else if st.j + 1 = 27 then { j := 0, g := st.g + 1, puts := (22829 + 63 * st.g, 63) :: st.puts }
  else { st with j := st.j + 1 }

def staticShape : List (Nat × Nat) :=
  let st := fields.foldl shapeStep ⟨0, 0, []⟩
  ((22829 + 63 * st.g, 45) :: st.puts).reverse ++ [(23252, 24), (23276, 23), (23299, 23), (23322, 23), (23345, 22)]

theorem foldW_shape (σ : Sig) : ∀ (fs : List Field) (a : WState) (b : ZState),
    a.j = b.j → a.g = b.g → a.puts.map shp = b.puts →
    let a' := fs.foldl (semStepW σ) a
    let b' := fs.foldl shapeStep b
    a'.j = b'.j ∧ a'.g = b'.g ∧ a'.puts.map shp = b'.puts
  | [], _, _, h2, h3, h4 => ⟨h2, h3, h4⟩
  | f :: fs, a, b, h2, h3, h4 => by
    simp only [List.foldl_cons]
    apply foldW_shape σ fs
    all_goals
      unfold semStepW shapeStep
      by_cases hk : f.kind = 0
      · simp [hk, h2, h3, ← h4, shp]
      · by_cases hj : b.j + 1 = 27 <;> simp [hk, hj, h2, h3, ← h4, shp]

theorem semPutsW_shape (σ : Sig) : (semPutsW σ).map shp = staticShape := by
  obtain ⟨_, h3, h4⟩ := foldW_shape σ fields ⟨0, 0, 0, []⟩ ⟨0, 0, []⟩ rfl rfl rfl
  unfold semPutsW staticShape
  simp only [List.map_append, List.map_reverse, List.map_cons, h4, h3, ctrW, shp, List.map_nil]

def expectedShapes : List (Nat × Nat) :=
  fields.flatMap (fun f => [(f.pos, 64 - f.shift), (f.hiPos, f.hiW)]) ++
  (List.range 7).map (fun g => (limbPos g, limbW g)) ++
  [(23252, 24), (23276, 23), (23299, 23), (23322, 23), (23345, 22)]

def checkCover (cur : Nat) : List (Nat × Nat) → Bool
  | [] => cur == 23367
  | (p, w) :: xs => (p == cur) && decide (0 < w) && checkCover (p + w) xs

/-- O(N) kernel check: partitioning `staticShape` at bit 22829 yields `expectedShapes` identically. -/
theorem ordered_eq_expected :
    staticShape.filter (fun a => decide (a.1 < 22829)) ++
      staticShape.filter (fun a => !decide (a.1 < 22829)) = expectedShapes := by
  decide +kernel

/-- O(N) kernel check: `expectedShapes` partitions `[0, 23367)` into positive-width contiguous intervals. -/
theorem expected_cover_ok : checkCover 0 expectedShapes = true := by
  decide +kernel

theorem staticShape_perm : staticShape.Perm expectedShapes := by
  rw [← ordered_eq_expected]
  exact perm_filter_append (fun a => decide (a.1 < 22829)) staticShape

private theorem checkCover_bounds : ∀ (xs : List (Nat × Nat)) (cur : Nat),
    checkCover cur xs = true →
    ∀ a ∈ xs, cur ≤ a.1 ∧ 0 < a.2 ∧ a.1 + a.2 ≤ 23367
  | [], _, _, _, ha => absurd ha List.not_mem_nil
  | (p, w) :: xs, cur, h, a, ha => by
    simp only [checkCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hw⟩, hrest⟩ := h
    have hge : p + w ≤ 23367 := by
      clear ha
      induction xs generalizing p w with
      | nil => simp only [checkCover, beq_iff_eq] at hrest; omega
      | cons b bs ih =>
        simp only [checkCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrest
        have := ih b.1 b.2 hrest.2
        omega
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨le_refl _, hw, hge⟩
    · obtain ⟨h1, h2, h3⟩ := checkCover_bounds xs (p + w) hrest a ha'
      exact ⟨by omega, h2, h3⟩

private theorem checkCover_pairwise : ∀ (xs : List (Nat × Nat)) (cur : Nat),
    checkCover cur xs = true → xs.Pairwise (fun a b => a.1 + a.2 ≤ b.1)
  | [], _, _ => List.Pairwise.nil
  | (p, w) :: xs, cur, h => by
    simp only [checkCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, _⟩, hrest⟩ := h
    exact List.Pairwise.cons
      (fun b hb => (checkCover_bounds xs (p + w) hrest b hb).1)
      (checkCover_pairwise xs (p + w) hrest)

private theorem pairwise_disj_symm : ∀ {xs : List (Nat × Nat)},
    xs.Pairwise (fun a b => a.1 + a.2 ≤ b.1) →
    ∀ {a b}, a ∈ xs → b ∈ xs → a = b ∨ a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1
  | [], _, _, _, ha, _ => absurd ha List.not_mem_nil
  | c :: cs, hp, a, b, ha, hb => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hp.1 b hb'))
    · exact Or.inr (Or.inr (hp.1 a ha'))
    · exact pairwise_disj_symm hp.2 ha' hb'

theorem shape_nodup : staticShape.Nodup := by
  rw [staticShape_perm.nodup_iff]
  have hp := checkCover_pairwise expectedShapes 0 expected_cover_ok
  have hb := checkCover_bounds expectedShapes 0 expected_cover_ok
  exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
    have hle := List.pairwise_iff_getElem.mp hp i j hi hj hij
    have hpos := (hb _ (List.getElem_mem hi)).2.1
    intro heq
    have h1 := congrArg Prod.fst heq
    omega)

theorem shape_disjoint {a b : Nat × Nat} (ha : a ∈ staticShape) (hb : b ∈ staticShape) (hne : a ≠ b) :
    a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1 := by
  have ha' := staticShape_perm.subset ha
  have hb' := staticShape_perm.subset hb
  rcases pairwise_disj_symm (checkCover_pairwise expectedShapes 0 expected_cover_ok) ha' hb' with rfl | h
  · exact absurd rfl hne
  · exact h

theorem shape_le_23367 {a : Nat × Nat} (ha : a ∈ staticShape) : a.1 + a.2 ≤ 23367 :=
  (checkCover_bounds expectedShapes 0 expected_cover_ok a (staticShape_perm.subset ha)).2.2

private theorem mem_of_checkCover : ∀ (xs : List (Nat × Nat)) (cur i : Nat),
    checkCover cur xs = true → cur ≤ i → i < 23367 →
    ∃ a ∈ xs, a.1 ≤ i ∧ i < a.1 + a.2
  | [], cur, i, h, hle, hlt => by
    simp only [checkCover, beq_iff_eq] at h
    omega
  | (p, w) :: xs, cur, i, h, hle, hlt => by
    simp only [checkCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, _⟩, hrest⟩ := h
    by_cases hi : i < p + w
    · exact ⟨(p, w), List.mem_cons_self, hle, hi⟩
    · obtain ⟨a, ha, h1, h2⟩ := mem_of_checkCover xs (p + w) i hrest (by omega) hlt
      exact ⟨a, List.mem_cons_of_mem _ ha, h1, h2⟩

theorem shape_covers {i : Nat} (hi : i < 23367) :
    ∃ a ∈ staticShape, a.1 ≤ i ∧ i < a.1 + a.2 := by
  obtain ⟨a, ha, h1, h2⟩ := mem_of_checkCover expectedShapes 0 i expected_cover_ok (Nat.zero_le _) hi
  exact ⟨a, staticShape_perm.symm.subset ha, h1, h2⟩

/-- Structural extraction: never unfolds `semPutsW` or `staticShape`. -/
theorem extractW (σ : Sig) (hfit : ∀ x ∈ semPutsW σ, x.1 < 2 ^ x.2.2)
    {v pos w : Nat} (hmem : (v, pos, w) ∈ semPutsW σ) :
    (encNat σ >>> pos) % 2 ^ w = v := by
  have hnd : ((semPutsW σ).map shp).Nodup := by rw [semPutsW_shape]; exact shape_nodup
  unfold encNat
  rw [← semPutsW_vp σ]
  apply orPack_extract ((semPutsW σ).map vp) v pos w
  · exact List.mem_map_of_mem (f := vp) hmem
  · exact hfit (v, pos, w) hmem
  · intro y hy hne b hpb hbp hyb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hxne : x ≠ (v, pos, w) := fun he => hne (by rw [he]; rfl)
    have hshne : shp x ≠ (pos, w) := fun he => hxne (eq_of_map_nodup hnd hx hmem he)
    have hxsh : shp x ∈ staticShape := semPutsW_shape σ ▸ List.mem_map_of_mem (f := shp) hx
    have hpsh : (pos, w) ∈ staticShape := semPutsW_shape σ ▸ List.mem_map_of_mem (f := shp) hmem
    rcases shape_disjoint hxsh hpsh hshne with hle | hge
    · apply Nat.testBit_lt_two_pow
      simp only [vp] at hyb ⊢
      simp only [shp] at hle
      exact lt_of_lt_of_le (hfit x hx) (Nat.pow_le_pow_right (by decide) (by omega))
    · simp only [vp] at hyb
      simp only [shp] at hge
      omega

theorem encNat_testBit_ge (σ : Sig) (hfit : ∀ x ∈ semPutsW σ, x.1 < 2 ^ x.2.2)
    {b : Nat} (hb : 23367 ≤ b) : (encNat σ).testBit b = false := by
  unfold encNat
  rw [← semPutsW_vp σ, orPack_testBit, Nat.zero_testBit, Bool.false_or]
  apply List.any_eq_false.mpr
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have hxsh : shp x ∈ staticShape := semPutsW_shape σ ▸ List.mem_map_of_mem (f := shp) hx
  have hle := shape_le_23367 hxsh
  simp only [shp] at hle
  by_cases hxb : x.2.1 ≤ b
  · have htb : x.1.testBit (b - x.2.1) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (hfit x hx) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [vp, hxb, htb]
  · simp [vp, hxb]

theorem encNat_lt (σ : Sig) (hfit : ∀ x ∈ semPutsW σ, x.1 < 2 ^ x.2.2) :
    encNat σ < 2 ^ 23367 := by
  by_contra hge
  have hle : 2 ^ 23367 ≤ encNat σ := Nat.le_of_not_lt hge
  have hne : encNat σ ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos 23367) hle)
  have hlog : 23367 ≤ Nat.log 2 (encNat σ) := (Nat.le_log_iff_pow_le (by decide) hne).mpr hle
  have hpos : 0 < 2 ^ Nat.log 2 (encNat σ) := Nat.two_pow_pos _
  have hdiv : encNat σ / 2 ^ Nat.log 2 (encNat σ) = 1 := by
    have h1 : 2 ^ Nat.log 2 (encNat σ) ≤ encNat σ := Nat.pow_log_le_self 2 hne
    have h2 : encNat σ < 2 * 2 ^ Nat.log 2 (encNat σ) := by
      simpa [pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (encNat σ)
    have hge1 : 1 ≤ encNat σ / 2 ^ Nat.log 2 (encNat σ) := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have hlt2 : encNat σ / 2 ^ Nat.log 2 (encNat σ) < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
    omega
  have ht : (encNat σ).testBit (Nat.log 2 (encNat σ)) = true := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
  have hf := encNat_testBit_ge σ hfit hlog
  rw [ht] at hf
  exact Bool.noConfusion hf

theorem extractW_wire (σ : Sig) (hfit : ∀ x ∈ semPutsW σ, x.1 < 2 ^ x.2.2)
    {v pos w : Nat} (hmem : (v, pos, w) ∈ semPutsW σ) :
    ((encodeSig σ).extractLsb' pos w).toNat = v := by
  have hlt := encNat_lt σ hfit
  have hlt2 : encNat σ < 2 ^ (8 * Images.SIG_BYTES) :=
    lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 23367 ≤ 8 * Images.SIG_BYTES))
  rw [BitVec.extractLsb'_toNat, encodeSig, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]
  exact extractW σ hfit hmem

theorem pad_encodeSig (σ : Sig) (hfit : ∀ x ∈ semPutsW σ, x.1 < 2 ^ x.2.2) :
    ((encodeSig σ).extractLsb' PAD_POS 1).toNat = 0 := by
  have hlt := encNat_lt σ hfit
  have hlt2 : encNat σ < 2 ^ (8 * Images.SIG_BYTES) :=
    lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 23367 ≤ 8 * Images.SIG_BYTES))
  rw [BitVec.extractLsb'_toNat, encodeSig, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2,
    PAD_POS, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

/-! ### Base-5 limb arithmetic -/

theorem sum_base5_lt (D : Nat → Nat) : ∀ (k : Nat), (∀ m < k, D m < 5) →
    (∑ m ∈ Finset.range k, D m * 5 ^ m) < 5 ^ k
  | 0, _ => by simp
  | k + 1, hD => by
    rw [Finset.sum_range_succ]
    have ih := sum_base5_lt D k (fun m hm => hD m (by omega))
    have hk := hD k (by omega)
    have hpow : 5 ^ (k + 1) = 5 ^ k + 4 * 5 ^ k := by rw [pow_succ]; omega
    have hmul : D k * 5 ^ k ≤ 4 * 5 ^ k := Nat.mul_le_mul_right _ (by omega)
    omega

theorem sum_base5_digit (D : Nat → Nat) : ∀ (k i : Nat), (∀ m < k, D m < 5) → i < k →
    (∑ m ∈ Finset.range k, D m * 5 ^ m) / 5 ^ i % 5 = D i
  | 0, _, _, hi => by omega
  | k + 1, i, hD, hi => by
    have hsplit : ∑ m ∈ Finset.range (k + 1), D m * 5 ^ m =
        D 0 + 5 * ∑ m ∈ Finset.range k, D (m + 1) * 5 ^ m := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, Nat.mul_one, pow_succ', ← Nat.mul_assoc]
      rw [Nat.add_comm]
      congr 1
      refine Finset.sum_congr rfl fun m _ => by ring
    cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hD 0 (by omega))]
    | succ i =>
      rw [hsplit, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide : 0 < 5),
        Nat.div_eq_of_lt (hD 0 (by omega)), Nat.zero_add]
      exact sum_base5_digit (fun m => D (m + 1)) k i (fun m hm => hD (m + 1) (by omega)) (by omega)

theorem sum_base5_reassemble : ∀ (k x : Nat), x < 5 ^ k →
    (∑ m ∈ Finset.range k, (x / 5 ^ m % 5) * 5 ^ m) = x
  | 0, x, hx => by simp at hx; simp [hx]
  | k + 1, x, hx => by
    have hx5 : x / 5 < 5 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 5)]
      rwa [pow_succ] at hx
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, Nat.mul_one]
    have hshift : ∑ m ∈ Finset.range k, (x / 5 ^ (m + 1) % 5) * 5 ^ (m + 1) =
        5 * ∑ m ∈ Finset.range k, ((x / 5) / 5 ^ m % 5) * 5 ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    rw [hshift, sum_base5_reassemble k (x / 5) hx5, Nat.add_comm, Nat.mod_add_div]

/-! ### Structural characterization of `semPutsW σ` -/

theorem fields_dig_seq :
    (fields.filter (fun f => decide (f.kind ≠ 0))).map (·.dig) = List.range' 0 181 := by
  decide +kernel

theorem fields_len : fields.length = 182 := by decide +kernel

theorem fields_slot_nodup : (fields.map (·.slot)).Nodup := by
  have hsub : ∀ k ∈ List.range 182, k ∈ fields.map (·.slot) := by
    intro k hk
    obtain ⟨hm, hs⟩ := fieldAt_mem (List.mem_range.mp hk)
    exact hs ▸ List.mem_map_of_mem hm
  have hlen : (List.range 182).length = (fields.map (·.slot)).length := by
    rw [List.length_range, List.length_map, fields_len]
  have hcard : (fields.map (·.slot)).toFinset.card = (fields.map (·.slot)).length := by
    have hle1 : (fields.map (·.slot)).toFinset.card ≤ (fields.map (·.slot)).length :=
      List.toFinset_card_le _
    have hsubF : (List.range 182).toFinset ⊆ (fields.map (·.slot)).toFinset := by
      intro k hk
      rw [List.mem_toFinset] at hk ⊢
      exact hsub k hk
    have hle2 : 182 ≤ (fields.map (·.slot)).toFinset.card := by
      have hr : (List.range 182).toFinset.card = 182 := by
        rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]
      exact hr ▸ Finset.card_le_card hsubF
    rw [List.length_map, fields_len] at hle1 ⊢
    omega
  have hdedup : (fields.map (·.slot)).dedup.length = (fields.map (·.slot)).length := by
    rw [← List.card_toFinset]; exact hcard
  have heq : (fields.map (·.slot)).dedup = fields.map (·.slot) :=
    (List.dedup_sublist _).eq_of_length hdedup
  rw [← heq]
  exact List.nodup_dedup _

theorem fieldAt_eq {f : Field} (hf : f ∈ fields) : fieldAt f.slot = f := by
  obtain ⟨hm, hs⟩ := fieldAt_mem (field_props hf).1
  exact eq_of_map_nodup fields_slot_nodup hm hf hs

def limbSum (D : Nat → Nat) (g k : Nat) : Nat :=
  ∑ m ∈ Finset.range k, D (27 * g + m) * 5 ^ m

theorem limbSum_lt (D : Nat → Nat) (g k : Nat) (hD : ∀ m < k, D (27 * g + m) < 5) :
    limbSum D g k < 5 ^ k :=
  sum_base5_lt (fun m => D (27 * g + m)) k hD

structure FoldInv (σ : Sig) (D : Nat → Nat) (n : Nat) (st : WState) : Prop where
  g_eq : st.g = n / 27
  j_eq : st.j = n % 27
  acc_eq : st.acc = limbSum D st.g st.j
  limbs : ∀ g' < st.g, (limbSum D g' 27, limbPos g', 63) ∈ st.puts
  fit : ∀ x ∈ st.puts, x.1 < 2 ^ x.2.2

theorem foldW_inv (σ : Sig) (D : Nat → Nat) (hD : ∀ i < 181, D i < 5) :
    ∀ (fs : List Field) (n : Nat) (st : WState),
      (∀ f ∈ fs, f ∈ fields) →
      (∀ f ∈ fs, f.kind ≠ 0 → nodeDigit f (sigNode σ f.slot) = D f.dig) →
      (fs.filter (fun f => decide (f.kind ≠ 0))).map (·.dig) =
        List.range' n (fs.filter (fun f => decide (f.kind ≠ 0))).length →
      n + (fs.filter (fun f => decide (f.kind ≠ 0))).length ≤ 181 →
      FoldInv σ D n st →
      let st' := fs.foldl (semStepW σ) st
      FoldInv σ D (n + (fs.filter (fun f => decide (f.kind ≠ 0))).length) st' ∧
      (∀ x ∈ st.puts, x ∈ st'.puts) ∧
      (∀ f ∈ fs,
        ((sigNode σ f.slot).1.toNat >>> f.shift, f.pos, 64 - f.shift) ∈ st'.puts ∧
        ((sigNode σ f.slot).2.1.toNat % 2 ^ f.hiW, f.hiPos, f.hiW) ∈ st'.puts)
  | [], n, st, _, _, _, _, hinv => by
    simp only [List.filter_nil, List.length_nil, Nat.add_zero, List.foldl_nil]
    exact ⟨hinv, fun _ hx => hx, fun _ hf => absurd hf List.not_mem_nil⟩
  | f :: fs, n, st, hsub, hdig, hseq, hlen, hinv => by
    have hf : f ∈ fields := hsub f List.mem_cons_self
    have hprops := field_props hf
    have hlo_lt : (sigNode σ f.slot).1.toNat >>> f.shift < 2 ^ (64 - f.shift) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))),
        ← pow_add, show 64 - f.shift + f.shift = 64 by omega]
      exact (sigNode σ f.slot).1.isLt
    have hhi_lt : (sigNode σ f.slot).2.1.toNat % 2 ^ f.hiW < 2 ^ f.hiW :=
      Nat.mod_lt _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
    set loEntry : Nat × Nat × Nat := ((sigNode σ f.slot).1.toNat >>> f.shift, f.pos, 64 - f.shift)
    set hiEntry : Nat × Nat × Nat := ((sigNode σ f.slot).2.1.toNat % 2 ^ f.hiW, f.hiPos, f.hiW)
    by_cases hk : f.kind = 0
    · have hfilt : ((f :: fs).filter (fun g => decide (g.kind ≠ 0))) =
          fs.filter (fun g => decide (g.kind ≠ 0)) := by simp [hk]
      rw [hfilt] at hseq hlen ⊢
      simp only [List.foldl_cons]
      have hst1 : semStepW σ st f = { st with puts := hiEntry :: loEntry :: st.puts } := by
        simp [semStepW, hk, loEntry, hiEntry]
      rw [hst1]
      have hinv1 : FoldInv σ D n { st with puts := hiEntry :: loEntry :: st.puts } :=
        { g_eq := hinv.g_eq
          j_eq := hinv.j_eq
          acc_eq := hinv.acc_eq
          limbs := fun g' hg' => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hinv.limbs g' hg'))
          fit := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hhi_lt
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact hlo_lt
              · exact hinv.fit x hx }
      obtain ⟨hinv', hkeep, hfs⟩ := foldW_inv σ D hD fs n _
        (fun g hg => hsub g (List.mem_cons_of_mem _ hg))
        (fun g hg => hdig g (List.mem_cons_of_mem _ hg))
        hseq hlen hinv1
      refine ⟨hinv', fun x hx => hkeep x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)), ?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact ⟨hkeep _ (List.mem_cons_of_mem _ List.mem_cons_self), hkeep _ List.mem_cons_self⟩
      · exact hfs g hg'
    · have hfilt : ((f :: fs).filter (fun g => decide (g.kind ≠ 0))) =
          f :: fs.filter (fun g => decide (g.kind ≠ 0)) := by simp [hk]
      rw [hfilt] at hseq hlen ⊢
      simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hseq
      obtain ⟨hfdig, hseq'⟩ := hseq
      have hfn : nodeDigit f (sigNode σ f.slot) = D n := by
        rw [← hfdig]; exact hdig f List.mem_cons_self hk
      have hn181 : n < 181 := by simp only [List.length_cons] at hlen; omega
      have hne : 27 * st.g + st.j = n := by rw [hinv.g_eq, hinv.j_eq]; omega
      have hj27 : st.j < 27 := by rw [hinv.j_eq]; exact Nat.mod_lt _ (by decide)
      have hacc_lt : limbSum D st.g (st.j + 1) < 5 ^ (st.j + 1) :=
        limbSum_lt D st.g (st.j + 1) (fun m hm => hD _ (by omega))
      have h5_63 : 5 ^ (st.j + 1) < 2 ^ 63 :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : st.j + 1 ≤ 27)) (by decide)
      have hacc_eq : (st.acc + nodeDigit f (sigNode σ f.slot) * 5 ^ st.j) % 2 ^ 64 =
          limbSum D st.g (st.j + 1) := by
        rw [hinv.acc_eq, hfn, ← hne]
        have hstep : limbSum D st.g st.j + D (27 * st.g + st.j) * 5 ^ st.j =
            limbSum D st.g (st.j + 1) := (Finset.sum_range_succ _ _).symm
        rw [hstep, Nat.mod_eq_of_lt (lt_trans hacc_lt (lt_trans h5_63 (by decide)))]
      simp only [List.foldl_cons, List.length_cons]
      have hlen' : (n + 1) + (fs.filter (fun g => decide (g.kind ≠ 0))).length ≤ 181 := by
        simp only [List.length_cons] at hlen; omega
      have hnadd : n + ((fs.filter (fun g => decide (g.kind ≠ 0))).length + 1) =
          (n + 1) + (fs.filter (fun g => decide (g.kind ≠ 0))).length := by omega
      rw [hnadd]
      by_cases h27 : st.j + 1 = 27
      · have hst1 : semStepW σ st f =
            { acc := 0, j := 0, g := st.g + 1,
              puts := (limbSum D st.g 27, limbPos st.g, 63) :: hiEntry :: loEntry :: st.puts } := by
          unfold semStepW
          simp only [hk, if_false, hacc_eq, h27, if_true, limbPos, loEntry, hiEntry]
        rw [hst1]
        have hinv1 : FoldInv σ D (n + 1)
            { acc := 0, j := 0, g := st.g + 1,
              puts := (limbSum D st.g 27, limbPos st.g, 63) :: hiEntry :: loEntry :: st.puts } :=
          { g_eq := by dsimp only; omega
            j_eq := by dsimp only; omega
            acc_eq := by simp [limbSum]
            limbs := fun g' hg' => by
              dsimp only at hg'
              by_cases heq : g' = st.g
              · subst heq; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (hinv.limbs g' (by omega))))
            fit := fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx
              · exact h27 ▸ lt_trans hacc_lt h5_63
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact hhi_lt
                · rcases List.mem_cons.mp hx with rfl | hx
                  · exact hlo_lt
                  · exact hinv.fit x hx }
        obtain ⟨hinv', hkeep, hfs⟩ := foldW_inv σ D hD fs (n + 1) _
          (fun g hg => hsub g (List.mem_cons_of_mem _ hg))
          (fun g hg => hdig g (List.mem_cons_of_mem _ hg))
          hseq' hlen' hinv1
        refine ⟨hinv', fun x hx => hkeep x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))), ?_⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact ⟨hkeep _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
            hkeep _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
        · exact hfs g hg'
      · have hst1 : semStepW σ st f =
            { acc := limbSum D st.g (st.j + 1), j := st.j + 1, g := st.g,
              puts := hiEntry :: loEntry :: st.puts } := by
          unfold semStepW
          simp only [hk, if_false, hacc_eq, h27, if_false, loEntry, hiEntry]
        rw [hst1]
        have hinv1 : FoldInv σ D (n + 1)
            { acc := limbSum D st.g (st.j + 1), j := st.j + 1, g := st.g,
              puts := hiEntry :: loEntry :: st.puts } :=
          { g_eq := by dsimp only; omega
            j_eq := by dsimp only; omega
            acc_eq := rfl
            limbs := fun g' hg' => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hinv.limbs g' hg'))
            fit := fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx
              · exact hhi_lt
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact hlo_lt
                · exact hinv.fit x hx }
        obtain ⟨hinv', hkeep, hfs⟩ := foldW_inv σ D hD fs (n + 1) _
          (fun g hg => hsub g (List.mem_cons_of_mem _ hg))
          (fun g hg => hdig g (List.mem_cons_of_mem _ hg))
          hseq' hlen' hinv1
        refine ⟨hinv', fun x hx => hkeep x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)), ?_⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact ⟨hkeep _ (List.mem_cons_of_mem _ List.mem_cons_self), hkeep _ List.mem_cons_self⟩
        · exact hfs g hg'

def digField (i : Nat) : Field :=
  (fields.filter (fun f => decide (f.kind ≠ 0))).getD i dfltField

def digSeq (σ : Sig) (i : Nat) : Nat :=
  nodeDigit (digField i) (sigNode σ (digField i).slot)

theorem nzFields_len : (fields.filter (fun f => decide (f.kind ≠ 0))).length = 181 := by decide +kernel

theorem digField_mem {i : Nat} (hi : i < 181) : digField i ∈ fields ∧ (digField i).kind ≠ 0 := by
  have hmem : digField i ∈ fields.filter (fun f => decide (f.kind ≠ 0)) := by
    unfold digField
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [nzFields_len]; exact hi), Option.getD_some]
    exact List.getElem_mem _
  have := List.mem_filter.mp hmem
  exact ⟨this.1, of_decide_eq_true this.2⟩

theorem digField_of_mem {f : Field} (hf : f ∈ fields) (hk : f.kind ≠ 0) :
    digField f.dig = f := by
  have hmem : f ∈ fields.filter (fun g => decide (g.kind ≠ 0)) :=
    List.mem_filter.mpr ⟨hf, decide_eq_true hk⟩
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
  have hdig : f.dig = idx := by
    have hmap := congrArg (fun l => l[idx]?) fields_dig_seq
    rw [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some, hget] at hmap
    have hidx181 : idx < 181 := by rwa [nzFields_len] at hidx
    rw [List.getElem?_eq_getElem (by simp [hidx181]), List.getElem_range'] at hmap
    simp only [Nat.zero_add, Nat.one_mul, Option.some.injEq] at hmap
    exact hmap
  subst hdig
  unfold digField
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
  exact hget

theorem fieldWF_digit_lt {σ : Sig} {f : Field} (hk : f.kind ≠ 0) (hwf : fieldWF σ f) :
    nodeDigit f (sigNode σ f.slot) < 5 := by
  unfold fieldWF at hwf
  unfold nodeDigit
  have hwf2 := hwf.2
  simp only [hk, if_false] at hwf2
  split
  · rename_i h1
    simp only [h1, if_true] at hwf2
    have := hwf2.1
    omega
  · rename_i h1
    simp only [h1, if_false] at hwf2
    unfold nodeDigit at hwf2
    simp only [h1, if_false] at hwf2
    exact hwf2

theorem semPutsW_summary (σ : Sig) (D : Nat → Nat) (hD : ∀ i < 181, D i < 5)
    (hdig : ∀ f ∈ fields, f.kind ≠ 0 → nodeDigit f (sigNode σ f.slot) = D f.dig) :
    (∀ x ∈ semPutsW σ, x.1 < 2 ^ x.2.2) ∧
    (∀ f ∈ fields,
      ((sigNode σ f.slot).1.toNat >>> f.shift, f.pos, 64 - f.shift) ∈ semPutsW σ ∧
      ((sigNode σ f.slot).2.1.toNat % 2 ^ f.hiW, f.hiPos, f.hiW) ∈ semPutsW σ) ∧
    (∀ g < 7, (limbSum D g (limbK g), limbPos g, limbW g) ∈ semPutsW σ) ∧
    (∀ x ∈ ctrW σ, x ∈ semPutsW σ) := by
  have hinit : FoldInv σ D 0 ⟨0, 0, 0, []⟩ :=
    ⟨rfl, rfl, by simp [limbSum], fun _ hg => by dsimp only at hg; omega, fun _ hx => absurd hx List.not_mem_nil⟩
  have hseq : (fields.filter (fun f => decide (f.kind ≠ 0))).map (·.dig) =
      List.range' 0 (fields.filter (fun f => decide (f.kind ≠ 0))).length := by
    rw [nzFields_len]; exact fields_dig_seq
  obtain ⟨hinv, _, hfs⟩ := foldW_inv σ D hD fields 0 ⟨0, 0, 0, []⟩
    (fun _ hf => hf) hdig hseq (by rw [nzFields_len]) hinit
  rw [Nat.zero_add, nzFields_len] at hinv
  have hg6 : (fields.foldl (semStepW σ) ⟨0, 0, 0, []⟩).g = 6 := hinv.g_eq
  have hj19 : (fields.foldl (semStepW σ) ⟨0, 0, 0, []⟩).j = 19 := hinv.j_eq
  have hacc19 : (fields.foldl (semStepW σ) ⟨0, 0, 0, []⟩).acc = limbSum D 6 19 := by
    rw [hinv.acc_eq, hg6, hj19]
  have hlast_lt : limbSum D 6 19 < 2 ^ 45 :=
    lt_trans (limbSum_lt D 6 19 (fun m hm => hD _ (by omega))) (by decide)
  have hctr_fit : ∀ x ∈ ctrW σ, x.1 < 2 ^ x.2.2 := by
    intro x hx
    simp only [ctrW, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact σ.ctrFts.isLt
    · exact (σ.ht 0).ctr.isLt
    · exact (σ.ht 1).ctr.isLt
    · exact (σ.ht 2).ctr.isLt
    · exact (σ.ht 3).ctr.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    unfold semPutsW at hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · rw [List.mem_reverse] at hx1
      rcases List.mem_cons.mp hx1 with rfl | hx1'
      · rw [hacc19]; exact hlast_lt
      · exact hinv.fit x hx1'
    · exact hctr_fit x hx2
  · intro f hf
    obtain ⟨hlo, hhi⟩ := hfs f hf
    unfold semPutsW
    exact ⟨List.mem_append_left _ (List.mem_reverse.mpr (List.mem_cons_of_mem _ hlo)),
      List.mem_append_left _ (List.mem_reverse.mpr (List.mem_cons_of_mem _ hhi))⟩
  · intro g hg
    unfold semPutsW
    by_cases hg6' : g < 6
    · have hl := hinv.limbs g (by rw [hg6]; exact hg6')
      have heq : (limbSum D g (limbK g), limbPos g, limbW g) = (limbSum D g 27, limbPos g, 63) := by
        simp [limbK, limbW, hg6']
      rw [heq]
      exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_cons_of_mem _ hl))
    · have hgval : g = 6 := by omega
      subst hgval
      have heq : (limbSum D 6 (limbK 6), limbPos 6, limbW 6) =
          ((fields.foldl (semStepW σ) ⟨0, 0, 0, []⟩).acc,
            22829 + 63 * (fields.foldl (semStepW σ) ⟨0, 0, 0, []⟩).g, 45) := by
        rw [hacc19, hg6]; rfl
      rw [heq]
      exact List.mem_append_left _ (List.mem_reverse.mpr List.mem_cons_self)
  · intro x hx
    unfold semPutsW
    exact List.mem_append_right _ hx

theorem wellFormed_digSeq {σ : Sig} (h : WellFormed σ) :
    (∀ i < 181, digSeq σ i < 5) ∧
    (∀ f ∈ fields, f.kind ≠ 0 → nodeDigit f (sigNode σ f.slot) = digSeq σ f.dig) := by
  refine ⟨fun i hi => ?_, fun f hf hk => ?_⟩
  · obtain ⟨hmem, hk⟩ := digField_mem hi
    exact fieldWF_digit_lt hk (h _ hmem)
  · unfold digSeq
    rw [digField_of_mem hf hk]

/-! ### `canonical_encodeSig` and `decodeSig_encodeSig` -/

theorem canonical_encodeSig (σ : Sig) (h : WellFormed σ) : UnpackSpec.canonical (encodeSig σ) := by
  obtain ⟨hD, hdig⟩ := wellFormed_digSeq h
  obtain ⟨hfit, _, hlimbs, _⟩ := semPutsW_summary σ (digSeq σ) hD hdig
  refine ⟨fun g hg => ?_, pad_encodeSig σ hfit⟩
  unfold limbVal
  rw [extractW_wire σ hfit (hlimbs g hg)]
  apply limbSum_lt
  intro m hm
  apply hD
  unfold limbK at hm
  split at hm <;> omega

theorem encodeSig_field_lo {σ : Sig} (h : WellFormed σ) {f : Field} (hf : f ∈ fields) :
    f.lo (encodeSig σ) = (sigNode σ f.slot).1 := by
  obtain ⟨hD, hdig⟩ := wellFormed_digSeq h
  obtain ⟨hfit, hfields, _, _⟩ := semPutsW_summary σ (digSeq σ) hD hdig
  have hsh := (field_props hf).2.2.2
  have hmod : (sigNode σ f.slot).1.toNat % 2 ^ f.shift = 0 := (h f hf).1
  have hex := extractW_wire σ hfit (hfields f hf).1
  apply BitVec.eq_of_toNat_eq
  simp only [Field.lo, BitVec.toNat_shiftLeft, bitsW_toNat _ _ _ (by omega : 64 - f.shift ≤ 64),
    hex, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hmul : (sigNode σ f.slot).1.toNat / 2 ^ f.shift * 2 ^ f.shift = (sigNode σ f.slot).1.toNat := by
    have := Nat.div_add_mod (sigNode σ f.slot).1.toNat (2 ^ f.shift)
    rw [hmod, Nat.add_zero] at this
    rw [Nat.mul_comm]; exact this
  rw [hmul, Nat.mod_eq_of_lt (sigNode σ f.slot).1.isLt]

theorem encodeSig_digit {σ : Sig} (h : WellFormed σ) {f : Field} (hf : f ∈ fields) (hk : f.kind ≠ 0) :
    digit (encodeSig σ) f.dig = nodeDigit f (sigNode σ f.slot) := by
  obtain ⟨hD, hdig⟩ := wellFormed_digSeq h
  obtain ⟨hfit, _, hlimbs, _⟩ := semPutsW_summary σ (digSeq σ) hD hdig
  have hfok := fields_ok
  rw [List.all_eq_true] at hfok
  have hlt181 : f.dig < 181 := by
    have := hfok f hf
    simp only [Field.ok, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.2
  have hg7 : f.dig / 27 < 7 := by omega
  have hmK : f.dig % 27 < limbK (f.dig / 27) := by
    unfold limbK
    split <;> omega
  rw [hdig f hf hk]
  unfold digit limbVal
  rw [extractW_wire σ hfit (hlimbs (f.dig / 27) hg7)]
  have hsum := sum_base5_digit (fun m => digSeq σ (27 * (f.dig / 27) + m)) (limbK (f.dig / 27))
    (f.dig % 27) (fun m hm => hD _ (by unfold limbK at hm; split at hm <;> omega)) hmK
  unfold limbSum
  rw [hsum, show 27 * (f.dig / 27) + f.dig % 27 = f.dig by omega]

theorem encodeSig_field_hi {σ : Sig} (h : WellFormed σ) {f : Field} (hf : f ∈ fields) :
    f.hi (encodeSig σ) = (sigNode σ f.slot).2.1 ∧
    (f.kind = 2 → topOf (encodeSig σ) f.slot = (sigNode σ f.slot).2.2) := by
  obtain ⟨hD, hdig⟩ := wellFormed_digSeq h
  obtain ⟨hfit, hfields, _, _⟩ := semPutsW_summary σ (digSeq σ) hD hdig
  have hp := field_props hf
  have hwf := h f hf
  have hex := extractW_wire σ hfit (hfields f hf).2
  set n := sigNode σ f.slot
  by_cases hk0 : f.kind = 0
  · have hhiW : f.hiW = 48 := by have := hp.2.2.1; simp [hk0] at this; exact this
    have hlt : n.2.1.toNat < 2 ^ f.hiW := by
      have := hwf.2; simp only [hk0, if_true] at this; exact this.1
    refine ⟨?_, fun h2 => by omega⟩
    apply BitVec.eq_of_toNat_eq
    simp only [Field.hi, hk0, if_true, bitsW_toNat _ _ _ (by omega : f.hiW ≤ 64), hex]
    exact Nat.mod_eq_of_lt hlt
  · have hdig_eq : digit (encodeSig σ) f.dig = nodeDigit f n := encodeSig_digit h hf hk0
    by_cases hk1 : f.kind = 1
    · have hhiW : f.hiW = 61 := by have := hp.2.2.1; simp [hk1] at this; exact this
      have htopW : f.topW = 61 := by simp [Field.topW, hk1]
      have hlt5 : n.2.1.toNat < 5 * 2 ^ 61 := by
        have := hwf.2; simp only [hk1, if_true] at this; exact this.1
      have hnd : nodeDigit f n = n.2.1.toNat / 2 ^ 61 := by simp [nodeDigit, hk1]
      refine ⟨?_, fun h2 => by omega⟩
      apply BitVec.eq_of_toNat_eq
      simp only [Field.hi, hk0, if_false, htopW, BitVec.toNat_or,
        bitsW_toNat _ _ _ (by decide : 61 ≤ 64), BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        hdig_eq, hnd]
      rw [← hhiW, hex, hhiW, Nat.shiftLeft_eq]
      have hq : n.2.1.toNat / 2 ^ 61 < 5 := by omega
      rw [Nat.mod_eq_of_lt (by omega : n.2.1.toNat / 2 ^ 61 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : n.2.1.toNat / 2 ^ 61 * 2 ^ 61 < 2 ^ 64)]
      have hlo61 : n.2.1.toNat % 2 ^ 61 < 2 ^ 61 := Nat.mod_lt _ (by decide)
      rw [Nat.or_comm, Nat.mul_comm _ (2 ^ 61), ← Nat.two_pow_add_eq_or_of_lt hlo61,
        Nat.add_comm, Nat.mod_add_div]
    · have hk2 : f.kind = 2 := by omega
      have hhiW : f.hiW = 62 := by have := hp.2.2.1; simp [hk0, hk1] at this; exact this
      have htopW : f.topW = 62 := by simp [Field.topW, hk1]
      have hnd : nodeDigit f n = n.2.1.toNat / 2 ^ 62 + 4 * n.2.2.toNat := by simp [nodeDigit, hk1]
      have hq4 : n.2.1.toNat / 2 ^ 62 < 4 := by
        have := n.2.1.isLt; omega
      have ht2 : n.2.2.toNat < 2 := n.2.2.isLt
      constructor
      · apply BitVec.eq_of_toNat_eq
        simp only [Field.hi, hk0, if_false, htopW, BitVec.toNat_or,
          bitsW_toNat _ _ _ (by decide : 62 ≤ 64), BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          hdig_eq, hnd]
        rw [← hhiW, hex, hhiW, Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega : n.2.1.toNat / 2 ^ 62 + 4 * n.2.2.toNat < 2 ^ 64)]
        have hmul64 : (n.2.1.toNat / 2 ^ 62 + 4 * n.2.2.toNat) * 2 ^ 62 % 2 ^ 64 =
            2 ^ 62 * (n.2.1.toNat / 2 ^ 62) := by
          rw [Nat.add_mul, show 4 * n.2.2.toNat * 2 ^ 62 = 2 ^ 64 * n.2.2.toNat by ring,
            Nat.add_mul_mod_self_left, Nat.mul_comm]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmul64, Nat.or_comm]
        have hlo62 : n.2.1.toNat % 2 ^ 62 < 2 ^ 62 := Nat.mod_lt _ (by decide)
        rw [← Nat.two_pow_add_eq_or_of_lt hlo62, Nat.add_comm, Nat.mod_add_div]
      · intro _
        unfold topOf
        rw [fieldAt_eq hf, hdig_eq, hnd]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, show (n.2.1.toNat / 2 ^ 62 + 4 * n.2.2.toNat) / 4 = n.2.2.toNat by omega]
        exact Nat.mod_eq_of_lt ht2

/-- O(N) kernel check of every field's kind, shift, and width by slot range. -/
theorem fields_layout_ok :
    (fields.all fun f =>
      (if f.slot == 0 then f.kind == 0 && f.shift == 0 && f.hiW == 48
       else if (f.slot < 5) || (80 ≤ f.slot && f.slot < 89) || (111 ≤ f.slot && f.slot < 121) ||
               (141 ≤ f.slot && f.slot < 150) || (173 ≤ f.slot && f.slot < 182) then
         f.kind == 1 &&
         (if f.slot == 80 then f.shift == 12
          else if f.slot == 111 then f.shift == 13
          else if f.slot == 141 then f.shift == 12
          else if f.slot == 173 then f.shift == 11
          else f.shift == 0)
       else f.kind == 2 && f.shift == 0)) = true := by
  decide +kernel

theorem fieldAt_kind2 {k : Nat} (hk : k < 182)
    (hc : (5 ≤ k ∧ k < 80) ∨ (89 ≤ k ∧ k < 111) ∨ (121 ≤ k ∧ k < 141) ∨ (150 ≤ k ∧ k < 173)) :
    (fieldAt k).kind = 2 := by
  obtain ⟨hm, hs⟩ := fieldAt_mem hk
  have h := fields_layout_ok
  rw [List.all_eq_true] at h
  have hf := h (fieldAt k) hm
  rw [hs] at hf
  have h0 : ¬ (k = 0) := by omega
  have hcond : ((decide (k < 5) || (decide (80 ≤ k) && decide (k < 89)) ||
      (decide (111 ≤ k) && decide (k < 121)) ||
      (decide (141 ≤ k) && decide (k < 150)) ||
      (decide (173 ≤ k) && decide (k < 182))) = false) := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp only [show (k == 0) = false from by simpa using h0, hcond, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq] at hf
  exact hf.1

theorem fieldAt_not_kind2 {k : Nat} (hk : k < 182)
    (hc : k = 0 ∨ (1 ≤ k ∧ k < 5) ∨ (80 ≤ k ∧ k < 89) ∨ (111 ≤ k ∧ k < 121) ∨
          (141 ≤ k ∧ k < 150) ∨ (173 ≤ k ∧ k < 182)) :
    (fieldAt k).kind ≠ 2 := by
  obtain ⟨hm, hs⟩ := fieldAt_mem hk
  have h := fields_layout_ok
  rw [List.all_eq_true] at h
  have hf := h (fieldAt k) hm
  rw [hs] at hf
  rcases hc with rfl | hrest
  · simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hf
    omega
  · have h0 : ¬ (k = 0) := by omega
    have hcond : ((decide (k < 5) || (decide (80 ≤ k) && decide (k < 89)) ||
        (decide (111 ≤ k) && decide (k < 121)) ||
        (decide (141 ≤ k) && decide (k < 150)) ||
        (decide (173 ≤ k) && decide (k < 182))) = true) := by
      rcases hrest with h | h | h | h | h <;> simp [h]
    simp only [show (k == 0) = false from by simpa using h0, hcond, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, beq_iff_eq] at hf
    omega

theorem encodeSig_nodeOf {σ : Sig} (h : WellFormed σ) {k : Nat} (hk : k < 182) :
    nodeOf (encodeSig σ) k = ((sigNode σ k).1, (sigNode σ k).2.1) := by
  obtain ⟨hm, hs⟩ := fieldAt_mem hk
  unfold nodeOf
  have hlo := encodeSig_field_lo h hm
  have hhi := (encodeSig_field_hi h hm).1
  rw [hs] at hlo hhi
  exact Prod.ext hlo hhi

theorem encodeSig_chainOf {σ : Sig} (h : WellFormed σ) {k : Nat} (hk : k < 182)
    (hk2 : (fieldAt k).kind = 2) :
    chainOf (encodeSig σ) k = sigNode σ k := by
  obtain ⟨hm, hs⟩ := fieldAt_mem hk
  unfold chainOf
  have hlo := encodeSig_field_lo h hm
  have hhi := encodeSig_field_hi h hm
  rw [hs] at hlo hhi
  have htop := hhi.2 hk2
  rcases hsn : sigNode σ k with ⟨a, b, c⟩
  rw [hsn] at hlo hhi htop
  exact Prod.ext hlo (Prod.ext hhi.1 htop)

theorem decodeSig_encodeSig (σ : Sig) (h : WellFormed σ) :
    R2aSigWire.decodeSig (R2aSigEncode.encodeSig σ) = σ := by
  obtain ⟨hD, hdig⟩ := wellFormed_digSeq h
  obtain ⟨hfit, _, _, hctrs⟩ := semPutsW_summary σ (digSeq σ) hD hdig
  set w : Wire := R2aSigEncode.encodeSig σ
  have hnode : ∀ k < 182, nodeOf w k = ((sigNode σ k).1, (sigNode σ k).2.1) :=
    fun k hk => encodeSig_nodeOf h hk
  have hchain : ∀ k < 182, (fieldAt k).kind = 2 → chainOf w k = sigNode σ k :=
    fun k hk hk2 => encodeSig_chainOf h hk hk2
  have hfts : BitVec.ofNat 24 (bitsW w 23252 24).toNat = σ.ctrFts := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, bitsW_toNat _ _ _ (by decide : 24 ≤ 64),
      extractW_wire σ hfit (hctrs (σ.ctrFts.toNat, 23252, 24) (by simp [ctrW])),
      Nat.mod_eq_of_lt σ.ctrFts.isLt]
  have hhtCtr : ∀ l : Fin 4,
      BitVec.ofNat (htCtrBits l) (bitsW w (ctrPos l) (htCtrBits l)).toNat = (σ.ht l).ctr := by
    intro l
    apply BitVec.eq_of_toNat_eq
    fin_cases l <;> dsimp only
    · rw [BitVec.toNat_ofNat]
      change (bitsW w 23276 23).toNat % 2 ^ 23 = (σ.ht 0).ctr.toNat
      rw [bitsW_toNat _ _ _ (by decide : 23 ≤ 64),
        extractW_wire σ hfit (hctrs ((σ.ht 0).ctr.toNat, 23276, 23) (by simp [ctrW]))]
      exact Nat.mod_eq_of_lt (σ.ht 0).ctr.isLt
    · rw [BitVec.toNat_ofNat]
      change (bitsW w 23299 23).toNat % 2 ^ 23 = (σ.ht 1).ctr.toNat
      rw [bitsW_toNat _ _ _ (by decide : 23 ≤ 64),
        extractW_wire σ hfit (hctrs ((σ.ht 1).ctr.toNat, 23299, 23) (by simp [ctrW]))]
      exact Nat.mod_eq_of_lt (σ.ht 1).ctr.isLt
    · rw [BitVec.toNat_ofNat]
      change (bitsW w 23322 23).toNat % 2 ^ 23 = (σ.ht 2).ctr.toNat
      rw [bitsW_toNat _ _ _ (by decide : 23 ≤ 64),
        extractW_wire σ hfit (hctrs ((σ.ht 2).ctr.toNat, 23322, 23) (by simp [ctrW]))]
      exact Nat.mod_eq_of_lt (σ.ht 2).ctr.isLt
    · rw [BitVec.toNat_ofNat]
      change (bitsW w 23345 22).toNat % 2 ^ 22 = (σ.ht 3).ctr.toNat
      rw [bitsW_toNat _ _ _ (by decide : 22 ≤ 64),
        extractW_wire σ hfit (hctrs ((σ.ht 3).ctr.toNat, 23345, 22) (by simp [ctrW]))]
      exact Nat.mod_eq_of_lt (σ.ht 3).ctr.isLt
  clear_value w
  clear hfit hctrs hD hdig h
  rcases σ with ⟨rand, uPath, bgs6, bgs7, ht, ctrFts⟩
  unfold R2aSigWire.decodeSig
  congr 1
  · simpa only [sigNode, merkle129, ↓reduceIte, Prod.mk.eta] using hnode 0 (by decide)
  · funext j
    have h1 := hnode (1 + j.val) (by omega)
    simpa only [sigNode, merkle129, show ¬ (1 + j.val = 0) by omega, show 1 + j.val < 5 by omega,
      dif_pos, if_false, Nat.add_sub_cancel_left, Prod.mk.eta] using h1
  · funext r
    have hg := hchain (5 + 7 * r.val) (by omega)
      (fieldAt_kind2 (by omega) (Or.inl ⟨by omega, by omega⟩))
    have hgr : sigNode ⟨rand, uPath, bgs6, bgs7, ht, ctrFts⟩ (5 + 7 * r.val) = (bgs6 r).guard := by
      simp only [sigNode, bgsNode, show ¬ (5 + 7 * r.val = 0) by omega,
        show ¬ (5 + 7 * r.val < 5) by omega, show 5 + 7 * r.val < 60 by omega,
        show 5 + 7 * r.val - 5 = 7 * r.val by omega, show 7 * r.val < 49 by omega,
        show 7 * r.val % 7 = 0 by omega, show 7 * r.val / 7 = r.val by omega,
        ↓reduceDIte, ↓reduceIte]
    rw [hgr] at hg
    have hed : (fun j : Fin 6 => chainOf w (5 + 7 * r.val + 1 + j.val)) =
        (bgs6 r).edges := by
      funext j
      have he := hchain (5 + 7 * r.val + 1 + j.val) (by omega)
        (fieldAt_kind2 (by omega) (Or.inl ⟨by omega, by omega⟩))
      have her : sigNode ⟨rand, uPath, bgs6, bgs7, ht, ctrFts⟩ (5 + 7 * r.val + 1 + j.val) = (bgs6 r).edges j := by
        simp only [sigNode, bgsNode, show ¬ (5 + 7 * r.val + 1 + j.val = 0) by omega,
          show ¬ (5 + 7 * r.val + 1 + j.val < 5) by omega, show 5 + 7 * r.val + 1 + j.val < 60 by omega,
          show 5 + 7 * r.val + 1 + j.val - 5 = 7 * r.val + (1 + j.val) by omega,
          show 7 * r.val + (1 + j.val) < 49 by omega,
          show ¬ ((7 * r.val + (1 + j.val)) % 7 = 0) by omega,
          show (7 * r.val + (1 + j.val)) / 7 = r.val by omega,
          show (7 * r.val + (1 + j.val)) % 7 - 1 = j.val by omega,
          ↓reduceDIte, ↓reduceIte]
      rw [her] at he; exact he
    cases hb : bgs6 r
    simp only [hb] at hg hed
    rw [hg, hed]
  · have hg := hchain 54 (by decide) (fieldAt_kind2 (by decide) (Or.inl ⟨by decide, by decide⟩))
    have hgr : sigNode ⟨rand, uPath, bgs6, bgs7, ht, ctrFts⟩ 54 = bgs7.guard := by
      simp [sigNode, bgsNode]
    rw [hgr] at hg
    have hed : (fun j : Fin 5 => chainOf w (55 + j.val)) = bgs7.edges := by
      funext j
      have he := hchain (55 + j.val) (by omega)
        (fieldAt_kind2 (by omega) (Or.inl ⟨by omega, by omega⟩))
      have her : sigNode ⟨rand, uPath, bgs6, bgs7, ht, ctrFts⟩ (55 + j.val) = bgs7.edges j := by
        simp only [sigNode, bgsNode, show ¬ (55 + j.val = 0) by omega,
          show ¬ (55 + j.val < 5) by omega, show 55 + j.val < 60 by omega,
          show 55 + j.val - 5 = 50 + j.val by omega, show ¬ (50 + j.val < 49) by omega,
          show ¬ (50 + j.val = 49) by omega, show 50 + j.val < 55 by omega,
          show 50 + j.val - 50 = j.val by omega, ↓reduceDIte, ↓reduceIte]
      rw [her] at he; exact he
    cases hb : bgs7
    simp only [hb] at hg hed
    rw [hg, hed]
  · funext l
    have hctr := hhtCtr l
    have hwots : (fun c : Fin (htL l) => chainOf w (wotsSlot l + c.val)) = (ht l).wots := by
      funext c
      fin_cases l <;> dsimp only
      · have hc : c.val < 20 := c.isLt
        have he := hchain (60 + c.val) (by omega)
          (fieldAt_kind2 (by omega) (Or.inl ⟨by omega, by omega⟩))
        have her : sigNode ⟨rand, uPath, bgs6, bgs7, ht, ctrFts⟩ (60 + c.val) = (ht ⟨0, by decide⟩).wots c := by
          simp only [sigNode, show ¬ (60 + c.val = 0) by omega, show ¬ (60 + c.val < 5) by omega,
            show ¬ (60 + c.val < 60) by omega, show 60 + c.val < 80 by omega,
            show 60 + c.val - 60 = c.val by omega, ↓reduceDIte, ↓reduceIte]
          congr 1
        simpa only [wotsSlot, her] using he
      · have hc : c.val < 22 := c.isLt
        have he := hchain (89 + c.val) (by omega)
          (fieldAt_kind2 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        have her : sigNode ⟨rand, uPath, bgs6, bgs7, ht, ctrFts⟩ (89 + c.val) = (ht ⟨1, by decide⟩).wots c := by
          simp only [sigNode, show ¬ (89 + c.val = 0) by omega, show ¬ (89 + c.val < 5) by omega,
            show ¬ (89 + c.val < 60) by omega, show ¬ (89 + c.val < 80) by omega,
            show ¬ (89 + c.val < 89) by omega, show 89 + c.val < 111 by omega,
            show 89 + c.val - 89 = c.val by omega, ↓reduceDIte, ↓reduceIte]
          congr 1
        simpa only [wotsSlot, her] using he
      · have hc : c.val < 20 := c.isLt
        have he := hchain (121 + c.val) (by omega)
          (fieldAt_kind2 (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
        have her : sigNode ⟨rand, uPath, bgs6, bgs7, ht, ctrFts⟩ (121 + c.val) = (ht ⟨2, by decide⟩).wots c := by
          simp only [sigNode, show ¬ (121 + c.val = 0) by omega, show ¬ (121 + c.val < 5) by omega,
            show ¬ (121 + c.val < 60) by omega, show ¬ (121 + c.val < 80) by omega,
            show ¬ (121 + c.val < 89) by omega, show ¬ (121 + c.val < 111) by omega,
            show ¬ (121 + c.val < 121) by omega, show 121 + c.val < 141 by omega,
            show 121 + c.val - 121 = c.val by omega, ↓reduceDIte, ↓reduceIte]
          congr 1
        simpa only [wotsSlot, her] using he
      · have hc : c.val < 23 := c.isLt
        have he := hchain (150 + c.val) (by omega)
          (fieldAt_kind2 (by omega) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
        have her : sigNode ⟨rand, uPath, bgs6, bgs7, ht, ctrFts⟩ (150 + c.val) = (ht ⟨3, by decide⟩).wots c := by
          simp only [sigNode, show ¬ (150 + c.val = 0) by omega, show ¬ (150 + c.val < 5) by omega,
            show ¬ (150 + c.val < 60) by omega, show ¬ (150 + c.val < 80) by omega,
            show ¬ (150 + c.val < 89) by omega, show ¬ (150 + c.val < 111) by omega,
            show ¬ (150 + c.val < 121) by omega, show ¬ (150 + c.val < 141) by omega,
            show ¬ (150 + c.val < 150) by omega, show 150 + c.val < 173 by omega,
            show 150 + c.val - 150 = c.val by omega, ↓reduceDIte, ↓reduceIte]
          congr 1
        simpa only [wotsSlot, her] using he
    have hauth : (fun j : Fin (htH l) => nodeOf w (authSlot l + j.val)) = (ht l).auth := by
      funext j
      fin_cases l <;> dsimp only
      · have hj : j.val < 9 := j.isLt
        have he := hnode (80 + j.val) (by omega)
        have her : ((sigNode ⟨rand, uPath, bgs6, bgs7, ht, ctrFts⟩ (80 + j.val)).1,
            (sigNode ⟨rand, uPath, bgs6, bgs7, ht, ctrFts⟩ (80 + j.val)).2.1) = (ht ⟨0, by decide⟩).auth j := by
          simp only [sigNode, merkle129, show ¬ (80 + j.val = 0) by omega, show ¬ (80 + j.val < 5) by omega,
            show ¬ (80 + j.val < 60) by omega, show ¬ (80 + j.val < 80) by omega,
            show 80 + j.val < 89 by omega, show 80 + j.val - 80 = j.val by omega, ↓reduceDIte, ↓reduceIte,
            Prod.mk.eta]
          congr 1
        simpa only [authSlot, her] using he
      · have hj : j.val < 10 := j.isLt
        have he := hnode (111 + j.val) (by omega)
        have her : ((sigNode ⟨rand, uPath, bgs6, bgs7, ht, ctrFts⟩ (111 + j.val)).1,
            (sigNode ⟨rand, uPath, bgs6, bgs7, ht, ctrFts⟩ (111 + j.val)).2.1) = (ht ⟨1, by decide⟩).auth j := by
          simp only [sigNode, merkle129, show ¬ (111 + j.val = 0) by omega, show ¬ (111 + j.val < 5) by omega,
            show ¬ (111 + j.val < 60) by omega, show ¬ (111 + j.val < 80) by omega,
            show ¬ (111 + j.val < 89) by omega, show ¬ (111 + j.val < 111) by omega,
            show 111 + j.val < 121 by omega, show 111 + j.val - 111 = j.val by omega, ↓reduceDIte, ↓reduceIte,
            Prod.mk.eta]
          congr 1
        simpa only [authSlot, her] using he
      · have hj : j.val < 9 := j.isLt
        have he := hnode (141 + j.val) (by omega)
        have her : ((sigNode ⟨rand, uPath, bgs6, bgs7, ht, ctrFts⟩ (141 + j.val)).1,
            (sigNode ⟨rand, uPath, bgs6, bgs7, ht, ctrFts⟩ (141 + j.val)).2.1) = (ht ⟨2, by decide⟩).auth j := by
          simp only [sigNode, merkle129, show ¬ (141 + j.val = 0) by omega, show ¬ (141 + j.val < 5) by omega,
            show ¬ (141 + j.val < 60) by omega, show ¬ (141 + j.val < 80) by omega,
            show ¬ (141 + j.val < 89) by omega, show ¬ (141 + j.val < 111) by omega,
            show ¬ (141 + j.val < 121) by omega, show ¬ (141 + j.val < 141) by omega,
            show 141 + j.val < 150 by omega, show 141 + j.val - 141 = j.val by omega, ↓reduceDIte, ↓reduceIte,
            Prod.mk.eta]
          congr 1
        simpa only [authSlot, her] using he
      · have hj : j.val < 9 := j.isLt
        have he := hnode (173 + j.val) (by omega)
        have her : ((sigNode ⟨rand, uPath, bgs6, bgs7, ht, ctrFts⟩ (173 + j.val)).1,
            (sigNode ⟨rand, uPath, bgs6, bgs7, ht, ctrFts⟩ (173 + j.val)).2.1) = (ht ⟨3, by decide⟩).auth j := by
          simp only [sigNode, merkle129, show ¬ (173 + j.val = 0) by omega, show ¬ (173 + j.val < 5) by omega,
            show ¬ (173 + j.val < 60) by omega, show ¬ (173 + j.val < 80) by omega,
            show ¬ (173 + j.val < 89) by omega, show ¬ (173 + j.val < 111) by omega,
            show ¬ (173 + j.val < 121) by omega, show ¬ (173 + j.val < 141) by omega,
            show ¬ (173 + j.val < 150) by omega, show ¬ (173 + j.val < 173) by omega,
            show 173 + j.val < 182 by omega, show 173 + j.val - 173 = j.val by omega, ↓reduceDIte, ↓reduceIte,
            Prod.mk.eta]
          congr 1
        simpa only [authSlot, her] using he
    cases hl : ht l
    simp only [hl] at hwots hauth hctr
    rw [hwots, hauth, hctr]

/-! ### `wellFormed_decodeSig`, `encodeSig_decodeSig`, and `decodeSig_cleared` -/

theorem sigNode_decodeSig (b : Wire) {k : Nat} (hk : k < 182) :
    sigNode (R2aSigWire.decodeSig b) k =
      ((fieldAt k).lo b, (fieldAt k).hi b, if (fieldAt k).kind = 2 then topOf b k else 0) := by
  by_cases h0 : k = 0
  · subst h0
    have hnk : (fieldAt 0).kind ≠ 2 := fieldAt_not_kind2 (by decide) (Or.inl rfl)
    simp [sigNode, R2aSigWire.decodeSig, merkle129, nodeOf, hnk]
  · by_cases h5 : k < 5
    · have hnk : (fieldAt k).kind ≠ 2 := fieldAt_not_kind2 hk (Or.inr (Or.inl ⟨by omega, h5⟩))
      simp only [sigNode, h0, h5, ↓reduceIte, ↓reduceDIte, R2aSigWire.decodeSig, merkle129, nodeOf, hnk]
      rw [show 1 + (k - 1) = k by omega]
    · by_cases h60 : k < 60
      · have hk2 : (fieldAt k).kind = 2 := fieldAt_kind2 hk (Or.inl ⟨by omega, by omega⟩)
        simp only [sigNode, h0, h5, h60, ↓reduceIte, ↓reduceDIte, hk2, bgsNode]
        by_cases h49 : k - 5 < 49
        · simp only [h49, ↓reduceDIte, R2aSigWire.decodeSig, chainOf]
          by_cases hmod : (k - 5) % 7 = 0
          · simp only [hmod, ↓reduceDIte]
            rw [show 5 + 7 * ((k - 5) / 7) = k by omega]
          · simp only [hmod, ↓reduceDIte]
            rw [show 5 + 7 * ((k - 5) / 7) + 1 + ((k - 5) % 7 - 1) = k by omega]
        · by_cases h54 : k - 5 = 49
          · have hk54 : k = 54 := by omega
            subst hk54
            simp [R2aSigWire.decodeSig, chainOf]
          · have h55 : k - 5 < 55 := by omega
            simp only [h49, h54, h55, ↓reduceDIte, R2aSigWire.decodeSig, chainOf]
            rw [show 55 + (k - 5 - 50) = k by omega]
      · by_cases h80 : k < 80
        · have hk2 : (fieldAt k).kind = 2 := fieldAt_kind2 hk (Or.inl ⟨by omega, by omega⟩)
          simp only [sigNode, h0, h5, h60, h80, ↓reduceIte, ↓reduceDIte, hk2,
            R2aSigWire.decodeSig, wotsSlot, chainOf, show 60 + (k - 60) = k by omega]
        · by_cases h89 : k < 89
          · have hnk : (fieldAt k).kind ≠ 2 := fieldAt_not_kind2 hk (Or.inr (Or.inr (Or.inl ⟨by omega, h89⟩)))
            simp only [sigNode, h0, h5, h60, h80, h89, ↓reduceIte, ↓reduceDIte, hnk,
              R2aSigWire.decodeSig, merkle129, authSlot, nodeOf, show 80 + (k - 80) = k by omega]
          · by_cases h111 : k < 111
            · have hk2 : (fieldAt k).kind = 2 := fieldAt_kind2 hk (Or.inr (Or.inl ⟨by omega, by omega⟩))
              simp only [sigNode, h0, h5, h60, h80, h89, h111, ↓reduceIte, ↓reduceDIte, hk2,
                R2aSigWire.decodeSig, wotsSlot, chainOf, show 89 + (k - 89) = k by omega]
            · by_cases h121 : k < 121
              · have hnk : (fieldAt k).kind ≠ 2 :=
                  fieldAt_not_kind2 hk (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h121⟩))))
                simp only [sigNode, h0, h5, h60, h80, h89, h111, h121, ↓reduceIte, ↓reduceDIte, hnk,
                  R2aSigWire.decodeSig, merkle129, authSlot, nodeOf, show 111 + (k - 111) = k by omega]
              · by_cases h141 : k < 141
                · have hk2 : (fieldAt k).kind = 2 := fieldAt_kind2 hk (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
                  simp only [sigNode, h0, h5, h60, h80, h89, h111, h121, h141, ↓reduceIte, ↓reduceDIte, hk2,
                    R2aSigWire.decodeSig, wotsSlot, chainOf, show 121 + (k - 121) = k by omega]
                · by_cases h150 : k < 150
                  · have hnk : (fieldAt k).kind ≠ 2 :=
                      fieldAt_not_kind2 hk (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h150⟩)))))
                    simp only [sigNode, h0, h5, h60, h80, h89, h111, h121, h141, h150, ↓reduceIte, ↓reduceDIte, hnk,
                      R2aSigWire.decodeSig, merkle129, authSlot, nodeOf, show 141 + (k - 141) = k by omega]
                  · by_cases h173 : k < 173
                    · have hk2 : (fieldAt k).kind = 2 := fieldAt_kind2 hk (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
                      simp only [sigNode, h0, h5, h60, h80, h89, h111, h121, h141, h150, h173, ↓reduceIte, ↓reduceDIte, hk2,
                        R2aSigWire.decodeSig, wotsSlot, chainOf, show 150 + (k - 150) = k by omega]
                    · have hnk : (fieldAt k).kind ≠ 2 :=
                        fieldAt_not_kind2 hk (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hk⟩)))))
                      simp only [sigNode, h0, h5, h60, h80, h89, h111, h121, h141, h150, h173, hk, ↓reduceIte, ↓reduceDIte, hnk,
                        R2aSigWire.decodeSig, merkle129, authSlot, nodeOf, show 173 + (k - 173) = k by omega]

theorem decodeSig_field_facts (b : Wire) {f : Field} (hf : f ∈ fields) :
    fieldWF (R2aSigWire.decodeSig b) f ∧
    (sigNode (R2aSigWire.decodeSig b) f.slot).1.toNat >>> f.shift = (b.extractLsb' f.pos (64 - f.shift)).toNat ∧
    (sigNode (R2aSigWire.decodeSig b) f.slot).2.1.toNat % 2 ^ f.hiW = (b.extractLsb' f.hiPos f.hiW).toNat ∧
    (f.kind ≠ 0 → nodeDigit f (sigNode (R2aSigWire.decodeSig b) f.slot) = digit b f.dig) := by
  have hp := field_props hf
  have hsn := sigNode_decodeSig b hp.1
  rw [fieldAt_eq hf] at hsn
  have hlo_lt : (b.extractLsb' f.pos (64 - f.shift)).toNat < 2 ^ (64 - f.shift) := BitVec.isLt _
  have hlo_toNat : (f.lo b).toNat = (b.extractLsb' f.pos (64 - f.shift)).toNat * 2 ^ f.shift := by
    simp only [Field.lo, BitVec.toNat_shiftLeft, bitsW_toNat _ _ _ (by omega : 64 - f.shift ≤ 64),
      Nat.shiftLeft_eq]
    have hfit : (b.extractLsb' f.pos (64 - f.shift)).toNat * 2 ^ f.shift < 2 ^ 64 := by
      calc (b.extractLsb' f.pos (64 - f.shift)).toNat * 2 ^ f.shift
          < 2 ^ (64 - f.shift) * 2 ^ f.shift := Nat.mul_lt_mul_of_pos_right hlo_lt (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
        _ = 2 ^ 64 := by rw [← pow_add, show 64 - f.shift + f.shift = 64 by omega]
    exact Nat.mod_eq_of_lt hfit
  have hlo_mod : (f.lo b).toNat % 2 ^ f.shift = 0 := by rw [hlo_toNat, Nat.mul_mod_left]
  have hlo_shr : (f.lo b).toNat >>> f.shift = (b.extractLsb' f.pos (64 - f.shift)).toNat := by
    rw [Nat.shiftRight_eq_div_pow, hlo_toNat, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))]
  have hd_lt : digit b f.dig < 5 := digit_lt b f.dig
  by_cases hk0 : f.kind = 0
  · have hhiW : f.hiW = 48 := by have := hp.2.2.1; simp [hk0] at this; exact this
    have hhi_toNat : (f.hi b).toNat = (b.extractLsb' f.hiPos f.hiW).toNat := by
      simp only [Field.hi, hk0, if_true, bitsW_toNat _ _ _ (by omega : f.hiW ≤ 64)]
    have hhi_lt : (f.hi b).toNat < 2 ^ f.hiW := by rw [hhi_toNat]; exact BitVec.isLt _
    refine ⟨?_, ?_, ?_, fun h => absurd hk0 h⟩
    · simp only [fieldWF, hsn, hk0, if_true, show ¬ (0 = 2) by decide, if_false]
      exact ⟨hlo_mod, hhi_lt, trivial⟩
    · simp only [hsn, hlo_shr]
    · simp only [hsn, hhi_toNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
  · by_cases hk1 : f.kind = 1
    · have hhiW : f.hiW = 61 := by have := hp.2.2.1; simp [hk1] at this; exact this
      have htopW : f.topW = 61 := by simp [Field.topW, hk1]
      have hsub_lt : (b.extractLsb' f.hiPos 61).toNat < 2 ^ 61 := BitVec.isLt _
      have hhi_toNat : (f.hi b).toNat = (b.extractLsb' f.hiPos 61).toNat + 2 ^ 61 * digit b f.dig := by
        simp only [Field.hi, hk0, if_false, htopW, BitVec.toNat_or,
          bitsW_toNat _ _ _ (by decide : 61 ≤ 64), BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega : digit b f.dig < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : digit b f.dig * 2 ^ 61 < 2 ^ 64),
          Nat.or_comm, Nat.mul_comm _ (2 ^ 61), ← Nat.two_pow_add_eq_or_of_lt hsub_lt, Nat.add_comm]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [fieldWF, hsn, hk1, ↓reduceIte, show ¬ (1 = 2) by decide]
        exact ⟨hlo_mod, by rw [hhi_toNat]; omega, trivial⟩
      · simp only [hsn, hlo_shr]
      · simp only [hsn, hhiW, hhi_toNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub_lt]
        rw [hhiW]
      · intro _
        simp only [nodeDigit, hsn, hk1, if_true, hhi_toNat]
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 61), Nat.div_eq_of_lt hsub_lt, Nat.zero_add]
    · have hk2 : f.kind = 2 := by omega
      have hhiW : f.hiW = 62 := by have := hp.2.2.1; simp [hk0, hk1] at this; exact this
      have htopW : f.topW = 62 := by simp [Field.topW, hk1]
      have hsub_lt : (b.extractLsb' f.hiPos 62).toNat < 2 ^ 62 := BitVec.isLt _
      have hhi_toNat : (f.hi b).toNat = (b.extractLsb' f.hiPos 62).toNat + 2 ^ 62 * (digit b f.dig % 4) := by
        simp only [Field.hi, hk0, if_false, htopW, BitVec.toNat_or,
          bitsW_toNat _ _ _ (by decide : 62 ≤ 64), BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega : digit b f.dig < 2 ^ 64)]
        have hmul64 : digit b f.dig * 2 ^ 62 % 2 ^ 64 = 2 ^ 62 * (digit b f.dig % 4) := by
          have hs : digit b f.dig = digit b f.dig % 4 + 4 * (digit b f.dig / 4) := (Nat.mod_add_div _ _).symm
          conv_lhs => rw [hs]
          rw [Nat.add_mul, show 4 * (digit b f.dig / 4) * 2 ^ 62 = 2 ^ 64 * (digit b f.dig / 4) by ring,
            Nat.add_mul_mod_self_left, Nat.mul_comm]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmul64, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hsub_lt, Nat.add_comm]
      have htop_toNat : (topOf b f.slot).toNat = digit b f.dig / 4 := by
        unfold topOf
        rw [fieldAt_eq hf, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      have hnd : nodeDigit f (sigNode (R2aSigWire.decodeSig b) f.slot) = digit b f.dig := by
        simp only [nodeDigit, hsn, hk2, show ¬ (2 = 1) by decide, ↓reduceIte, hhi_toNat, htop_toNat]
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 62), Nat.div_eq_of_lt hsub_lt, Nat.zero_add]
        omega
      refine ⟨?_, ?_, ?_, fun _ => hnd⟩
      · simp only [fieldWF, hk0, hk1, if_false, hnd]
        exact ⟨by simp only [hsn, hlo_mod], hd_lt⟩
      · simp only [hsn, hlo_shr]
      · simp only [hsn, hhiW, hhi_toNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub_lt]
        rw [hhiW]

theorem wellFormed_decodeSig (b : Wire) (_h : UnpackSpec.canonical b) :
    WellFormed (R2aSigWire.decodeSig b) :=
  fun _ hf => (decodeSig_field_facts b hf).1

theorem encodeSig_decodeSig (b : Wire) (h : UnpackSpec.canonical b) :
    R2aSigEncode.encodeSig (R2aSigWire.decodeSig b) = b := by
  let σ := R2aSigWire.decodeSig b
  have hD : ∀ i < 181, digit b i < 5 := fun i _ => digit_lt b i
  have hdig : ∀ f ∈ fields, f.kind ≠ 0 → nodeDigit f (sigNode σ f.slot) = digit b f.dig :=
    fun f hf hk => (decodeSig_field_facts b hf).2.2.2 hk
  obtain ⟨hfit, hfields, hlimbs, hctrs⟩ := semPutsW_summary σ (digit b) hD hdig
  have hnd : ((semPutsW σ).map shp).Nodup := by rw [semPutsW_shape]; exact shape_nodup
  have hlimb_val : ∀ g < 7, limbSum (digit b) g (limbK g) = (b.extractLsb' (limbPos g) (limbW g)).toNat := by
    intro g hg
    unfold limbSum
    have heq : ∀ m ∈ Finset.range (limbK g),
        digit b (27 * g + m) * 5 ^ m = (limbVal b g / 5 ^ m % 5) * 5 ^ m := by
      intro m hm
      have hm' := Finset.mem_range.mp hm
      have hm27 : m < 27 := by unfold limbK at hm'; split at hm' <;> omega
      congr 1
      unfold digit
      rw [show (27 * g + m) / 27 = g by omega, show (27 * g + m) % 27 = m by omega]
    rw [Finset.sum_congr rfl heq, sum_base5_reassemble (limbK g) (limbVal b g) (h.1 g hg)]
    rfl
  have hput_eq : ∀ x ∈ semPutsW σ, x.1 = (b.extractLsb' x.2.1 x.2.2).toNat := by
    intro x hx
    have hshx : shp x ∈ expectedShapes :=
      staticShape_perm.subset (semPutsW_shape σ ▸ List.mem_map_of_mem (f := shp) hx)
    have hmatch : ∃ y ∈ semPutsW σ, shp y = shp x ∧ y.1 = (b.extractLsb' x.2.1 x.2.2).toNat := by
      unfold expectedShapes at hshx
      rcases List.mem_append.mp hshx with h12 | hctr
      · rcases List.mem_append.mp h12 with hfmem | hlmem
        · obtain ⟨f, hf, hfp⟩ := List.mem_flatMap.mp hfmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hfp
          rcases hfp with hpos | hhi
          · refine ⟨_, (hfields f hf).1, hpos.symm, ?_⟩
            obtain ⟨h1, h2⟩ := Prod.mk.inj hpos
            rw [h1, h2]
            exact (decodeSig_field_facts b hf).2.1
          · refine ⟨_, (hfields f hf).2, hhi.symm, ?_⟩
            obtain ⟨h1, h2⟩ := Prod.mk.inj hhi
            rw [h1, h2]
            exact (decodeSig_field_facts b hf).2.2.1
        · obtain ⟨g, hg, hlg⟩ := List.mem_map.mp hlmem
          have hg7 : g < 7 := List.mem_range.mp hg
          refine ⟨_, hlimbs g hg7, hlg, ?_⟩
          obtain ⟨h1, h2⟩ := Prod.mk.inj hlg.symm
          rw [h1, h2]
          exact hlimb_val g hg7
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hctr
        rcases hctr with hc | hc | hc | hc | hc
        · refine ⟨(σ.ctrFts.toNat, 23252, 24), hctrs _ (by simp [ctrW]), hc.symm, ?_⟩
          obtain ⟨h1, h2⟩ := Prod.mk.inj hc
          rw [h1, h2]
          simp only [σ, R2aSigWire.decodeSig, BitVec.toNat_ofNat, bitsW_toNat _ _ _ (by decide : 24 ≤ 64),
            Nat.mod_eq_of_lt (BitVec.isLt _)]
        · refine ⟨((σ.ht 0).ctr.toNat, 23276, 23), hctrs _ (by simp [ctrW]), hc.symm, ?_⟩
          obtain ⟨h1, h2⟩ := Prod.mk.inj hc
          rw [h1, h2]
          simp only [σ, R2aSigWire.decodeSig, ctrPos, htCtrBits, BitVec.toNat_ofNat,
            bitsW_toNat _ _ _ (by decide : 23 ≤ 64), Nat.mod_eq_of_lt (BitVec.isLt _)]
        · refine ⟨((σ.ht 1).ctr.toNat, 23299, 23), hctrs _ (by simp [ctrW]), hc.symm, ?_⟩
          obtain ⟨h1, h2⟩ := Prod.mk.inj hc
          rw [h1, h2]
          simp only [σ, R2aSigWire.decodeSig, ctrPos, htCtrBits, BitVec.toNat_ofNat,
            bitsW_toNat _ _ _ (by decide : 23 ≤ 64), Nat.mod_eq_of_lt (BitVec.isLt _)]
        · refine ⟨((σ.ht 2).ctr.toNat, 23322, 23), hctrs _ (by simp [ctrW]), hc.symm, ?_⟩
          obtain ⟨h1, h2⟩ := Prod.mk.inj hc
          rw [h1, h2]
          simp only [σ, R2aSigWire.decodeSig, ctrPos, htCtrBits, BitVec.toNat_ofNat,
            bitsW_toNat _ _ _ (by decide : 23 ≤ 64), Nat.mod_eq_of_lt (BitVec.isLt _)]
        · refine ⟨((σ.ht 3).ctr.toNat, 23345, 22), hctrs _ (by simp [ctrW]), hc.symm, ?_⟩
          obtain ⟨h1, h2⟩ := Prod.mk.inj hc
          rw [h1, h2]
          simp only [σ, R2aSigWire.decodeSig, ctrPos, htCtrBits, BitVec.toNat_ofNat,
            bitsW_toNat _ _ _ (by decide : 22 ≤ 64), Nat.mod_eq_of_lt (BitVec.isLt _)]
    obtain ⟨y, hy, hsh, hv⟩ := hmatch
    have heq : x = y := eq_of_map_nodup hnd hx hy hsh.symm
    rw [heq] at hv ⊢; exact hv
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hi7 : i < 23367
  · obtain ⟨a, ha, h1, h2⟩ := shape_covers hi7
    rw [← semPutsW_shape σ] at ha
    obtain ⟨x, hx, hxa⟩ := List.mem_map.mp ha
    have hv := hput_eq x hx
    have hex := extractW_wire σ hfit hx
    have hbits : (encodeSig σ).extractLsb' x.2.1 x.2.2 = b.extractLsb' x.2.1 x.2.2 :=
      BitVec.eq_of_toNat_eq (hex.trans hv)
    have hbit := congrArg (fun z => z.getLsbD (i - x.2.1)) hbits
    rw [← hxa] at h1 h2
    simp only [shp] at h1 h2
    simp only [BitVec.getLsbD_extractLsb', show i - x.2.1 < x.2.2 by omega, decide_true,
      Bool.true_and, show x.2.1 + (i - x.2.1) = i by omega] at hbit
    exact hbit
  · have hi_eq : i = 23367 := by
      change i < 8 * 2921 at hi; omega
    subst hi_eq
    have hpadL := pad_encodeSig σ hfit
    have hpadR := h.2
    have hbits : (encodeSig σ).extractLsb' PAD_POS 1 = b.extractLsb' PAD_POS 1 :=
      BitVec.eq_of_toNat_eq (hpadL.trans hpadR.symm)
    have hbit := congrArg (fun z => z.getLsbD 0) hbits
    simpa only [BitVec.getLsbD_extractLsb', Nat.zero_lt_one, decide_true, Bool.true_and,
      Nat.add_zero, PAD_POS] using hbit

theorem authZero_shifts :
    (fieldAt (authSlot 0)).shift = htP 0 ∧
    (fieldAt (authSlot 1)).shift = htP 1 ∧
    (fieldAt (authSlot 2)).shift = htP 2 ∧
    (fieldAt (authSlot 3)).shift = htP 3 := by
  decide +kernel

theorem decodeSig_cleared (b : Wire) :
    ShrincsGolfCandidate.R2a.Spec.CarryCleared (R2aSigWire.decodeSig b) := by
  intro l
  have hslot : authSlot l < 182 := by fin_cases l <;> decide
  obtain ⟨hm, hs⟩ := fieldAt_mem hslot
  have hwf := (decodeSig_field_facts b hm).1.1
  have hsn := sigNode_decodeSig b hslot
  rw [hs] at hwf
  rw [hsn] at hwf
  have hsh : (fieldAt (authSlot l)).shift = htP l := by
    fin_cases l
    · exact authZero_shifts.1
    · exact authZero_shifts.2.1
    · exact authZero_shifts.2.2.1
    · exact authZero_shifts.2.2.2
  rw [hsh] at hwf
  exact hwf

/-! ### `honest_wellFormed`: every honest signature is `WellFormed` -/

private def MerkleForm (n : Node) : Prop := n.2.toNat < 5 * 2 ^ 61
private def ChainForm (n : Node129) : Prop := n.2.1.toNat / 2 ^ 62 + 4 * n.2.2.toNat < 5

private theorem merkleForm_zero : MerkleForm (0#64, 0#64) := by
  unfold MerkleForm; decide

private theorem chainForm_zero : ChainForm (0#64, 0#64, 0#1) := by
  unfold ChainForm; decide

private theorem merkleForm_loNode (ans : BitVec 256) : MerkleForm (loNode ans) := by
  unfold MerkleForm loNode
  have hlo : (ans.extractLsb' 64 61).toNat < 2 ^ 61 := BitVec.isLt _
  have hd : digit5 ans < 5 := Nat.mod_lt _ (by decide)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (ans.extractLsb' 64 61).toNat + 2 ^ 61 * digit5 ans < 2 ^ 64)]
  omega

private theorem chainForm_loNode129 (ans : BitVec 256) : ChainForm (loNode129 ans) := by
  unfold ChainForm loNode129
  have hlo : (ans.extractLsb' 64 62).toNat < 2 ^ 62 := BitVec.isLt _
  have hd : digit5 ans < 5 := Nat.mod_lt _ (by decide)
  have hm4 : digit5 ans % 4 < 4 := Nat.mod_lt _ (by decide)
  have hsum : (ans.extractLsb' 64 62).toNat + 2 ^ 62 * (digit5 ans % 4) < 2 ^ 64 := by omega
  have htop : digit5 ans / 4 < 2 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum, Nat.mod_eq_of_lt htop]
  rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 62), Nat.div_eq_of_lt hlo, Nat.zero_add]
  omega

private theorem merkleForm_chainToMerkle {n : Node129} (hn : ChainForm n) :
    MerkleForm (chainToMerkle n) := by
  unfold MerkleForm chainToMerkle
  unfold ChainForm at hn
  have hlo : n.2.1.toNat % 2 ^ 61 < 2 ^ 61 := Nat.mod_lt _ (by decide)
  have hsum : n.2.1.toNat % 2 ^ 61 + 2 ^ 61 * (n.2.1.toNat / 2 ^ 62 + 4 * n.2.2.toNat) < 5 * 2 ^ 61 := by
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hsum (by decide))]
  exact hsum

private theorem merkleForm_carryClear (l : Fin 4) {n : Node} (hn : MerkleForm n) :
    MerkleForm (ShrincsGolfCandidate.R2a.Spec.carryClear l n) := hn

private theorem chainForm_bgsGuardChainF (h : Hash) (ri ow lf : Nat) (ta : BitVec 64) :
    ∀ (steps start : Nat) (n : Node129), ChainForm n →
      ChainForm (ShrincsGolfCandidate.R2a.Spec.bgsGuardChainF h ri ow lf ta n start steps)
  | 0, _, _, hn => hn
  | steps + 1, start, _, _ =>
    chainForm_bgsGuardChainF h ri ow lf ta steps (start + 1) _ (chainForm_loNode129 _)

private theorem chainForm_bgsEdgeChainF (h : Hash) (ri ow d idx : Nat) (ta : BitVec 64) :
    ∀ (steps start : Nat) (n : Node129), ChainForm n →
      ChainForm (ShrincsGolfCandidate.R2a.Spec.bgsEdgeChainF h ri ow d idx ta n start steps)
  | 0, _, _, hn => hn
  | steps + 1, start, _, _ =>
    chainForm_bgsEdgeChainF h ri ow d idx ta steps (start + 1) _ (chainForm_loNode129 _)

private theorem chainForm_bgsOwnerNodeF (h : Hash) (skSeed : Node) (ta : BitVec 64)
    (ri ow : Nat) (nr : Nat → Node129) (d p : Nat) :
    ChainForm (ShrincsGolfCandidate.R2a.Spec.bgsOwnerNodeF h skSeed ta ri ow nr d p) := by
  rw [ShrincsGolfCandidate.R2a.Spec.bgsOwnerNodeF]
  split_ifs
  · exact chainForm_loNode129 _
  · exact chainForm_loNode129 _
  · exact chainForm_zero

private theorem chainForm_bgsRoundRootF (h : Hash) (skSeed : Node) (ta : BitVec 64) (ri ow : Nat) :
    ChainForm (ShrincsGolfCandidate.R2a.Spec.bgsRoundRootF h skSeed ta ri ow) := by
  rw [ShrincsGolfCandidate.R2a.Spec.bgsRoundRootF_eq]
  exact chainForm_bgsOwnerNodeF ..

private theorem merkleForm_bgsTopNodeF (h : Hash) (skSeed : Node) (ta : BitVec 64) (lvl p : Nat) :
    MerkleForm (ShrincsGolfCandidate.R2a.Spec.bgsTopNodeF h skSeed ta lvl p) := by
  cases lvl with
  | zero =>
    rw [ShrincsGolfCandidate.R2a.Spec.bgsTopNodeF]
    · simp only [show (0 : Nat) < 4 by decide, if_true]; exact merkleForm_loNode _
    · decide
  | succ k =>
    cases k with
    | zero =>
      rw [ShrincsGolfCandidate.R2a.Spec.bgsTopNodeF]
      · simp only [show (1 : Nat) < 4 by decide, if_true]; exact merkleForm_loNode _
      · decide
    | succ k =>
      cases k with
      | zero =>
        rw [ShrincsGolfCandidate.R2a.Spec.bgsTopNodeF]
        · simp only [show (2 : Nat) < 4 by decide, if_true]; exact merkleForm_loNode _
        · decide
      | succ k =>
        cases k with
        | zero =>
          rw [ShrincsGolfCandidate.R2a.Spec.bgsTopNodeF]
          · simp only [show (3 : Nat) < 4 by decide, if_true]; exact merkleForm_loNode _
          · decide
        | succ k =>
          cases k with
          | zero =>
            rw [ShrincsGolfCandidate.R2a.Spec.bgsTopNodeF]
            exact merkleForm_chainToMerkle (chainForm_bgsRoundRootF ..)
          | succ k =>
            rw [ShrincsGolfCandidate.R2a.Spec.bgsTopNodeF]
            · simp only [show ¬ (k + 5 < 4) by omega, if_false]; exact merkleForm_zero
            · omega

private theorem chainForm_wotsChainF (h : Hash) (l : Fin 4) (lf ch : Nat) (ta : BitVec 64) :
    ∀ (steps start : Nat) (n : Node129), ChainForm n →
      ChainForm (ShrincsGolfCandidate.R2a.Spec.wotsChainF h l lf ch ta n start steps)
  | 0, _, _, hn => hn
  | steps + 1, start, _, _ =>
    chainForm_wotsChainF h l lf ch ta steps (start + 1) _ (chainForm_loNode129 _)

private theorem merkleForm_xmssNodeF (h : Hash) (skSeed : Node) (l : Fin 4) (ta : BitVec 64) :
    ∀ (ht idx : Nat), MerkleForm (ShrincsGolfCandidate.R2a.Spec.xmssNodeF h skSeed l ta ht idx)
  | 0, _ => merkleForm_loNode _
  | ht + 1, p => by
    unfold ShrincsGolfCandidate.R2a.Spec.xmssNodeF
    dsimp only
    split_ifs
    · exact merkleForm_loNode _
    · exact merkleForm_xmssNodeF h skSeed l ta ht (2 * p)

private theorem merkleForm_xmssAuthF (h : Hash) (skSeed : Node) (l : Fin 4) (ta : BitVec 64)
    (lf : Nat) (k : Fin (htH l)) :
    MerkleForm (ShrincsGolfCandidate.R2a.Spec.xmssAuthF h skSeed l ta lf k) := by
  unfold ShrincsGolfCandidate.R2a.Spec.xmssAuthF
  dsimp only
  split_ifs
  · exact merkleForm_xmssNodeF ..
  · exact merkleForm_zero

private theorem merkleForm_bgsSignUPathF (h : Hash) (skSeed : Node) (tIdx : BitVec 64) (uIdx : Nat) (j : Fin 4) :
    MerkleForm (ShrincsGolfCandidate.R2a.Spec.bgsSignUPathF h skSeed tIdx uIdx j) :=
  merkleForm_bgsTopNodeF ..

private theorem chainForm_bgsSignRound6F (h : Hash) (skSeed : Node) (tIdx : BitVec 64)
    (ri : Fin 7) (ow lf : Nat) (cw : Fin 7640) :
    ChainForm (ShrincsGolfCandidate.R2a.Spec.bgsSignRound6F h skSeed tIdx ri ow lf cw).guard ∧
    ∀ j, ChainForm ((ShrincsGolfCandidate.R2a.Spec.bgsSignRound6F h skSeed tIdx ri ow lf cw).edges j) :=
  ⟨chainForm_bgsGuardChainF _ _ _ _ _ _ _ _ (chainForm_loNode129 _),
   fun _ => chainForm_bgsEdgeChainF _ _ _ _ _ _ _ _ _ (chainForm_bgsOwnerNodeF ..)⟩

private theorem chainForm_bgsSignRound5F (h : Hash) (skSeed : Node) (tIdx : BitVec 64)
    (ow lf : Nat) (cw : Fin 3150) :
    ChainForm (ShrincsGolfCandidate.R2a.Spec.bgsSignRound5F h skSeed tIdx ow lf cw).guard ∧
    ∀ j, ChainForm ((ShrincsGolfCandidate.R2a.Spec.bgsSignRound5F h skSeed tIdx ow lf cw).edges j) :=
  ⟨chainForm_bgsGuardChainF _ _ _ _ _ _ _ _ (chainForm_loNode129 _),
   fun _ => chainForm_bgsEdgeChainF _ _ _ _ _ _ _ _ _ (chainForm_bgsOwnerNodeF ..)⟩

private theorem saltNode_hi_lt (ans : BitVec 256) : (saltNode ans).2.toNat < 2 ^ 48 := by
  unfold saltNode
  simp only
  rw [low_bits _ 16 (by decide)]
  exact Nat.mod_lt _ (by decide)

private theorem honest_ht_forms (h : Hash) (skSeed : Node) (treeIdx : Nat) (l : Fin 4)
    (cur : BitVec 256) (lsig : ShrincsGolfCandidate.R2a.Spec.HtLayerSig l) (root : BitVec 256)
    (hs : ShrincsGolfCandidate.R2a.Spec.v3SignHtLayerF h skSeed treeIdx l cur = some (lsig, root)) :
    (∀ c, ChainForm (lsig.wots c)) ∧ (∀ k, MerkleForm (lsig.auth k)) := by
  unfold ShrincsGolfCandidate.R2a.Spec.v3SignHtLayerF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  cases hfc : ShrincsGolfCandidate.R2a.Spec.findWotsCtrF h l
      (ShrincsGolfCandidate.R2a.Spec.htLeafIdx treeIdx l)
      (ShrincsGolfCandidate.R2a.Spec.htTreeAddr treeIdx l) cur
      (ShrincsGolfCandidate.R2a.Spec.carryTarget l
        (ShrincsGolfCandidate.R2a.Spec.xmssAuthF h skSeed l
          (ShrincsGolfCandidate.R2a.Spec.htTreeAddr treeIdx l)
          (ShrincsGolfCandidate.R2a.Spec.htLeafIdx treeIdx l)
          (ShrincsGolfCandidate.R2a.Spec.authZero l))) with
  | none => rw [hfc] at hs; simp at hs
  | some c =>
    rw [hfc] at hs; dsimp only at hs
    injection hs with hp
    rw [← (Prod.mk.inj hp).1]
    refine ⟨fun ch => chainForm_wotsChainF _ _ _ _ _ _ _ _ (chainForm_loNode129 _), fun k => ?_⟩
    dsimp only
    by_cases hk : k = ShrincsGolfCandidate.R2a.Spec.authZero l
    · subst hk
      rw [Function.update_self]
      exact merkleForm_carryClear l (merkleForm_xmssAuthF ..)
    · rw [Function.update_of_ne hk]
      exact merkleForm_xmssAuthF ..

section HonestForms
attribute [local irreducible]
  ShrincsGolfCandidate.R2a.Spec.bgsRootF
  ShrincsGolfCandidate.R2a.Spec.xmssRootF
  ShrincsGolfCandidate.R2a.Spec.bgsSignUPathF
  ShrincsGolfCandidate.R2a.Spec.bgsSignRound6F
  ShrincsGolfCandidate.R2a.Spec.bgsSignRound5F
  ShrincsGolfCandidate.R2a.Spec.findFtsCtrF
  ShrincsGolfCandidate.R2a.Spec.v3SignHtLayerF

private theorem honest_forms {h : Hash} {sk : SecretKey} {msg : Message} {σ : Sig}
    (hs : ShrincsGolfCandidate.R2a.Spec.v3SignStructF h sk msg = some σ) :
    σ.rand.2.toNat < 2 ^ 48 ∧
    (∀ j, MerkleForm (σ.uPath j)) ∧
    (∀ r, ChainForm (σ.bgs6 r).guard ∧ ∀ j, ChainForm ((σ.bgs6 r).edges j)) ∧
    (ChainForm σ.bgs7.guard ∧ ∀ j, ChainForm (σ.bgs7.edges j)) ∧
    (∀ l : Fin 4, (∀ c, ChainForm ((σ.ht l).wots c)) ∧ ∀ k, MerkleForm ((σ.ht l).auth k)) := by
  unfold ShrincsGolfCandidate.R2a.Spec.v3SignStructF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  set skSeed := ShrincsGolfCandidate.R2a.Spec.skSeedOf sk
  set r := saltNode (h (reqPrfMsg (ShrincsGolfCandidate.R2a.Spec.skPrfOf sk) msg))
  cases hfc : ShrincsGolfCandidate.R2a.Spec.findFtsCtrF h r msg with
  | none => rw [hfc] at hs; simp at hs
  | some ctrFts =>
    rw [hfc] at hs; dsimp only at hs
    set dec := ShrincsGolfCandidate.R2a.BgsCode.decodeHMsg (h (reqHMsg ctrFts r msg))
    set tIdx := BitVec.ofNat 64 dec.treeIdx.val
    set rBgs := ShrincsGolfCandidate.R2a.Spec.bgsRootF h skSeed tIdx
    cases h0 : ShrincsGolfCandidate.R2a.Spec.v3SignHtLayerF h skSeed dec.treeIdx.val ⟨0, by decide⟩ rBgs with
    | none => rw [h0] at hs; simp at hs
    | some p0 =>
      rcases p0 with ⟨ls0, r0⟩; rw [h0] at hs; dsimp only at hs
      cases h1 : ShrincsGolfCandidate.R2a.Spec.v3SignHtLayerF h skSeed dec.treeIdx.val ⟨1, by decide⟩ r0 with
      | none => rw [h1] at hs; simp at hs
      | some p1 =>
        rcases p1 with ⟨ls1, r1⟩; rw [h1] at hs; dsimp only at hs
        cases h2 : ShrincsGolfCandidate.R2a.Spec.v3SignHtLayerF h skSeed dec.treeIdx.val ⟨2, by decide⟩ r1 with
        | none => rw [h2] at hs; simp at hs
        | some p2 =>
          rcases p2 with ⟨ls2, r2⟩; rw [h2] at hs; dsimp only at hs
          cases h3 : ShrincsGolfCandidate.R2a.Spec.v3SignHtLayerF h skSeed dec.treeIdx.val ⟨3, by decide⟩ r2 with
          | none => rw [h3] at hs; simp at hs
          | some p3 =>
            rcases p3 with ⟨ls3, r3⟩; rw [h3] at hs; dsimp only at hs
            injection hs with hsig; subst hsig
            refine ⟨saltNode_hi_lt _, fun j => merkleForm_bgsSignUPathF ..,
              fun ri => chainForm_bgsSignRound6F .., chainForm_bgsSignRound5F .., fun l => ?_⟩
            fin_cases l
            · exact honest_ht_forms _ _ _ _ _ _ _ h0
            · exact honest_ht_forms _ _ _ _ _ _ _ h1
            · exact honest_ht_forms _ _ _ _ _ _ _ h2
            · exact honest_ht_forms _ _ _ _ _ _ _ h3
end HonestForms

theorem honest_wellFormed {h : Hash} {sk : SecretKey} {msg : Message} {σ : Sig}
    (hs : ShrincsGolfCandidate.R2a.Spec.v3SignStructF h sk msg = some σ) :
    WellFormed σ := by
  have hcl := ShrincsGolfCandidate.R2a.Spec.v3SignStructF_cleared h sk msg σ hs
  obtain ⟨hrand, huPath, hbgs6, hbgs7, hht⟩ := honest_forms hs
  have hlay := fields_layout_ok
  rw [List.all_eq_true] at hlay
  intro f hf
  have hfl := hlay f hf
  have hslot := (field_props hf).1
  unfold fieldWF
  by_cases hs0 : f.slot = 0
  · simp only [hs0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hfl
    obtain ⟨⟨hk0, hsh0⟩, hhi48⟩ := hfl
    simp only [hs0, sigNode, merkle129, hk0, hsh0, hhi48, ↓reduceIte, pow_zero, Nat.mod_one, true_and]
    exact ⟨hrand, trivial⟩
  · by_cases hm : f.slot < 5 ∨ (80 ≤ f.slot ∧ f.slot < 89) ∨ (111 ≤ f.slot ∧ f.slot < 121) ∨
        (141 ≤ f.slot ∧ f.slot < 150) ∨ (173 ≤ f.slot ∧ f.slot < 182)
    · have hcond : ((decide (f.slot < 5) || (decide (80 ≤ f.slot) && decide (f.slot < 89)) ||
          (decide (111 ≤ f.slot) && decide (f.slot < 121)) ||
          (decide (141 ≤ f.slot) && decide (f.slot < 150)) ||
          (decide (173 ≤ f.slot) && decide (f.slot < 182))) = true) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        rcases hm with h | h | h | h | h <;> tauto
      simp only [show (f.slot == 0) = false from by simpa using hs0, Bool.false_eq_true, ↓reduceIte,
        hcond, Bool.and_eq_true, beq_iff_eq] at hfl
      obtain ⟨hk1, hsh⟩ := hfl
      simp only [hk1, show ¬ (1 = 0) by decide, ↓reduceIte]
      have hshift_ok : (sigNode σ f.slot).1.toNat % 2 ^ f.shift = 0 := by
        by_cases h80 : f.slot = 80
        · simp [h80] at hsh
          rw [h80, hsh]
          exact hcl ⟨0, by decide⟩
        · by_cases h111 : f.slot = 111
          · simp [h111] at hsh
            rw [h111, hsh]
            exact hcl ⟨1, by decide⟩
          · by_cases h141 : f.slot = 141
            · simp [h141] at hsh
              rw [h141, hsh]
              exact hcl ⟨2, by decide⟩
            · by_cases h173 : f.slot = 173
              · simp [h173] at hsh
                rw [h173, hsh]
                exact hcl ⟨3, by decide⟩
              · simp [h80, h111, h141, h173] at hsh
                rw [hsh]; exact Nat.mod_one _
      refine ⟨hshift_ok, ?_⟩
      rcases hm with h5 | ⟨h80, h89⟩ | ⟨h111, h121⟩ | ⟨h141, h150⟩ | ⟨h173, h182⟩
      · simp only [sigNode, hs0, h5, if_false, dif_pos, merkle129]
        exact ⟨huPath _, trivial⟩
      · simp only [sigNode, show ¬ (f.slot = 0) by omega, show ¬ (f.slot < 5) by omega,
          show ¬ (f.slot < 60) by omega, show ¬ (f.slot < 80) by omega, h89, ↓reduceIte, ↓reduceDIte, merkle129]
        exact ⟨(hht 0).2 _, trivial⟩
      · simp only [sigNode, show ¬ (f.slot = 0) by omega, show ¬ (f.slot < 5) by omega,
          show ¬ (f.slot < 60) by omega, show ¬ (f.slot < 80) by omega, show ¬ (f.slot < 89) by omega,
          show ¬ (f.slot < 111) by omega, h121, ↓reduceIte, ↓reduceDIte, merkle129]
        exact ⟨(hht 1).2 _, trivial⟩
      · simp only [sigNode, show ¬ (f.slot = 0) by omega, show ¬ (f.slot < 5) by omega,
          show ¬ (f.slot < 60) by omega, show ¬ (f.slot < 80) by omega, show ¬ (f.slot < 89) by omega,
          show ¬ (f.slot < 111) by omega, show ¬ (f.slot < 121) by omega, show ¬ (f.slot < 141) by omega,
          h150, ↓reduceIte, ↓reduceDIte, merkle129]
        exact ⟨(hht 2).2 _, trivial⟩
      · simp only [sigNode, show ¬ (f.slot = 0) by omega, show ¬ (f.slot < 5) by omega,
          show ¬ (f.slot < 60) by omega, show ¬ (f.slot < 80) by omega, show ¬ (f.slot < 89) by omega,
          show ¬ (f.slot < 111) by omega, show ¬ (f.slot < 121) by omega, show ¬ (f.slot < 141) by omega,
          show ¬ (f.slot < 150) by omega, show ¬ (f.slot < 173) by omega, h182,
          ↓reduceIte, ↓reduceDIte, merkle129]
        exact ⟨(hht 3).2 _, trivial⟩
    · have hcond : ((decide (f.slot < 5) || (decide (80 ≤ f.slot) && decide (f.slot < 89)) ||
          (decide (111 ≤ f.slot) && decide (f.slot < 121)) ||
          (decide (141 ≤ f.slot) && decide (f.slot < 150)) ||
          (decide (173 ≤ f.slot) && decide (f.slot < 182))) = false) := by
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
      simp only [show (f.slot == 0) = false from by simpa using hs0, hcond, Bool.false_eq_true,
        ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hfl
      obtain ⟨hk2, hsh0⟩ := hfl
      simp only [hk2, hsh0, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, ↓reduceIte,
        pow_zero, Nat.mod_one, true_and, nodeDigit]
      change ChainForm (sigNode σ f.slot)
      by_cases h60 : f.slot < 60
      · simp only [sigNode, hs0, show ¬ (f.slot < 5) by omega, h60, ↓reduceIte, ↓reduceDIte, bgsNode]
        by_cases h49 : f.slot - 5 < 49
        · simp only [h49, ↓reduceDIte]
          by_cases hmod : (f.slot - 5) % 7 = 0
          · simp only [hmod, ↓reduceDIte]; exact (hbgs6 _).1
          · simp only [hmod, ↓reduceDIte]; exact (hbgs6 _).2 _
        · by_cases h54 : f.slot - 5 = 49
          · simp only [h54, ↓reduceDIte]; exact hbgs7.1
          · have h55 : f.slot - 5 < 55 := by omega
            simp only [h49, h54, h55, ↓reduceDIte]; exact hbgs7.2 _
      · by_cases h80 : f.slot < 80
        · simp only [sigNode, hs0, show ¬ (f.slot < 5) by omega, h60, h80, ↓reduceIte, ↓reduceDIte]
          exact (hht 0).1 _
        · by_cases h111 : f.slot < 111
          · simp only [sigNode, hs0, show ¬ (f.slot < 5) by omega, h60, h80, show ¬ (f.slot < 89) by omega,
              h111, ↓reduceIte, ↓reduceDIte]
            exact (hht 1).1 _
          · by_cases h141 : f.slot < 141
            · simp only [sigNode, hs0, show ¬ (f.slot < 5) by omega, h60, h80, show ¬ (f.slot < 89) by omega,
                h111, show ¬ (f.slot < 121) by omega, h141, ↓reduceIte, ↓reduceDIte]
              exact (hht 2).1 _
            · have h173 : f.slot < 173 := by omega
              simp only [sigNode, hs0, show ¬ (f.slot < 5) by omega, h60, h80, show ¬ (f.slot < 89) by omega,
                h111, show ¬ (f.slot < 121) by omega, h141, show ¬ (f.slot < 150) by omega,
                h173, ↓reduceIte, ↓reduceDIte]
              exact (hht 3).1 _

/-! ### Boolean canonicity predicate and `R2a.Spec.WireCodec` instance -/

/-- Decidable boolean check matching `UnpackSpec.canonical`. -/
def canonicalB (b : Wire) : Bool :=
  ((List.range 7).all fun g => decide (limbVal b g < 5 ^ limbK g)) &&
    decide ((b.extractLsb' PAD_POS 1).toNat = 0)

theorem canonicalB_iff (b : Wire) : canonicalB b = true ↔ UnpackSpec.canonical b := by
  simp only [canonicalB, UnpackSpec.canonical, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq]

theorem canonicalB_eq_decide (b : Wire) [Decidable (UnpackSpec.canonical b)] :
    canonicalB b = decide (UnpackSpec.canonical b) := by
  cases hc : canonicalB b
  · exact (decide_eq_false (by rw [← canonicalB_iff]; simp [hc])).symm
  · exact (decide_eq_true ((canonicalB_iff b).mp hc)).symm

theorem canonicalB_encodeSig (σ : Sig) (h : WellFormed σ) : canonicalB (R2aSigEncode.encodeSig σ) = true :=
  (canonicalB_iff _).mpr (canonical_encodeSig σ h)

/-- Concrete `R2a.Spec.WireCodec` instance for the frozen-v3 2921-byte R2a wire. -/
instance wireCodec : ShrincsGolfCandidate.R2a.Spec.WireCodec where
  canonical := canonicalB
  decodeSig := R2aSigWire.decodeSig
  encodeSig := R2aSigEncode.encodeSig
  encode_decode := fun w hw => encodeSig_decodeSig w ((canonicalB_iff w).mp hw)
  decode_cleared := decodeSig_cleared

end ShrincsGolfCandidate.V3.R2aSigRound
