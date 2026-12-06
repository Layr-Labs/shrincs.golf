import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardClosureCertHelper

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardCert

open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid (SCALE_160)
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Wloc (wloc160Pair gleaf160)
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardCore

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

/-! ### Fast Matrix-Collapsed Boosted-Step Upper Bound (`evalUpwardQ160_fastMat`, 21× speedup!) -/

def divCeil160 (a : Nat) : Nat := (SCALE_MASK + a) >>> 160

private theorem scale_160_pos : 0 < SCALE_160 := by unfold SCALE_160; positivity

private theorem scale_mask_eq : SCALE_MASK = SCALE_160 - 1 := rfl

private theorem div160_le_scale (a : Nat) : div160 a ≤ SCALE_160 := by
  unfold div160; dsimp only; split_ifs <;> omega

private theorem div160_mono {a b : Nat} (h : a ≤ b) : div160 a ≤ div160 b := by
  have hsh : (SCALE_MASK + a) >>> 160 ≤ (SCALE_MASK + b) >>> 160 := by
    simp only [Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right (by omega)
  unfold div160; dsimp only; split_ifs <;> omega

private theorem le_scale_mul_divCeil160 (a : Nat) : a ≤ SCALE_160 * divCeil160 a := by
  unfold divCeil160
  rw [Nat.shiftRight_eq_div_pow]
  have hscale : SCALE_160 = 2 ^ 160 := rfl
  have hmask : SCALE_MASK = 2 ^ 160 - 1 := rfl
  rw [hscale, hmask]
  have hpos : 0 < 2 ^ 160 := by positivity
  have hdm := Nat.div_add_mod (2 ^ 160 - 1 + a) (2 ^ 160)
  have hmod := Nat.mod_lt (2 ^ 160 - 1 + a) hpos
  omega

private theorem scale_mul_div160_le (a : Nat) : SCALE_160 * div160 a ≤ a + SCALE_160 := by
  have hle : div160 a ≤ (SCALE_MASK + a) >>> 160 := by
    unfold div160; dsimp only; split_ifs <;> omega
  have h1 : SCALE_160 * div160 a ≤ SCALE_160 * ((SCALE_MASK + a) >>> 160) :=
    Nat.mul_le_mul_left SCALE_160 hle
  have h2 : SCALE_160 * ((SCALE_MASK + a) >>> 160) ≤ SCALE_MASK + a := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_le (SCALE_MASK + a) SCALE_160
  have hmask : SCALE_MASK + 1 = SCALE_160 := by unfold SCALE_MASK; have := scale_160_pos; omega
  omega

private theorem listSum_add (xs : List Nat) : ∀ acc, listSum xs acc = acc + listSum xs 0 := by
  induction xs with
  | nil => intro acc; simp [listSum]
  | cons x xs ih =>
    intro acc
    simp only [listSum]
    rw [Nat.zero_add, ih (acc + x), ih x]
    omega

private theorem zipDotTail_add_acc (w g : List Nat) :
    ∀ a b, zipDotTail w g (a + b) = zipDotTail w g a + b := by
  induction w generalizing g with
  | nil => intro a b; simp [zipDotTail]
  | cons p ps ih =>
    cases g with
    | nil =>
      intro a b; simp only [zipDotTail]
      rw [show a + b + SCALE_160 * p = (a + SCALE_160 * p) + b by omega]
      exact ih [] _ _
    | cons v vs =>
      intro a b; simp only [zipDotTail]
      rw [show a + b + p * v = (a + p * v) + b by omega]
      exact ih vs _ _

private theorem zipDotTail_le_scale_sum (w g : List Nat) (hAll : ∀ x ∈ g, x ≤ SCALE_160) :
    ∀ acc, zipDotTail w g acc ≤ acc + SCALE_160 * listSum w 0 := by
  induction w generalizing g with
  | nil => intro acc; simp [zipDotTail, listSum]
  | cons p ps ih =>
    cases g with
    | nil =>
      intro acc
      simp only [zipDotTail, listSum]
      rw [Nat.zero_add, listSum_add ps p]
      have h1 := ih [] hAll (acc + SCALE_160 * p)
      rw [Nat.mul_add, ← Nat.add_assoc]
      exact h1
    | cons v vs =>
      intro acc
      simp only [zipDotTail, listSum]
      rw [Nat.zero_add, listSum_add ps p]
      have hv : v ≤ SCALE_160 := hAll v (by simp)
      have hvs : ∀ x ∈ vs, x ≤ SCALE_160 := fun x hx => hAll x (by simp [hx])
      have h1 := ih vs hvs (acc + p * v)
      have hpv : p * v ≤ SCALE_160 * p := by
        rw [Nat.mul_comm SCALE_160 p]; exact Nat.mul_le_mul_left p hv
      rw [Nat.mul_add, ← Nat.add_assoc]
      exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.add_le_add_left hpv acc) _)

private theorem zipDotTail_le_take_drop (n : Nat) (w g : List Nat) (hAll : ∀ x ∈ g, x ≤ SCALE_160) :
    ∀ acc, zipDotTail w g acc ≤ zipDotTail (w.take n) g (acc + SCALE_160 * listSum (w.drop n) 0) := by
  induction n generalizing w g with
  | zero =>
    intro acc
    simp only [List.take_zero, List.drop_zero, zipDotTail]
    exact zipDotTail_le_scale_sum w g hAll acc
  | succ n' ih =>
    cases w with
    | nil => intro acc; simp [zipDotTail, listSum]
    | cons p ps =>
      cases g with
      | nil =>
        intro acc
        simp only [List.take_succ_cons, List.drop_succ_cons, zipDotTail]
        have h := ih ps [] hAll (acc + SCALE_160 * p)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      | cons v vs =>
        intro acc
        simp only [List.take_succ_cons, List.drop_succ_cons, zipDotTail]
        have hvs : ∀ x ∈ vs, x ≤ SCALE_160 := fun x hx => hAll x (by simp [hx])
        have h := ih ps vs hvs (acc + p * v)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem vecAddScaled_length (a b : List Nat) (s : Nat) :
    (vecAddScaled a b s).length = a.length := by
  induction a generalizing b with
  | nil => simp [vecAddScaled]
  | cons x xs ih =>
    cases b with
    | nil => simp [vecAddScaled]
    | cons y ys => simp [vecAddScaled, ih ys]

private theorem zipDotTail_vecAddScaled (accM wHead g : List Nat) (s : Nat)
    (hlen : wHead.length ≤ accM.length) :
    ∀ a, zipDotTail accM g a + s * zipDotTail wHead g 0 = zipDotTail (vecAddScaled accM wHead s) g a := by
  induction accM generalizing wHead g with
  | nil =>
    cases wHead with
    | nil => intro a; simp [vecAddScaled, zipDotTail]
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases wHead with
    | nil => intro a; simp [vecAddScaled, zipDotTail]
    | cons w ws =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      cases g with
      | nil =>
        intro a
        simp only [vecAddScaled, zipDotTail]
        have h1 : zipDotTail ws [] (0 + SCALE_160 * w) = zipDotTail ws [] 0 + SCALE_160 * w := by
          rw [Nat.zero_add, ← Nat.zero_add (SCALE_160 * w), zipDotTail_add_acc, Nat.zero_add]
        have h2 := ih ws [] hlen (a + SCALE_160 * p)
        have hdist : SCALE_160 * (p + s * w) = SCALE_160 * p + s * (SCALE_160 * w) := by
          rw [Nat.mul_add, Nat.mul_left_comm]
        have h3 : zipDotTail (vecAddScaled ps ws s) [] (a + SCALE_160 * (p + s * w)) =
            zipDotTail (vecAddScaled ps ws s) [] (a + SCALE_160 * p) + s * (SCALE_160 * w) := by
          rw [show a + SCALE_160 * (p + s * w) = (a + SCALE_160 * p) + s * (SCALE_160 * w) by omega]
          exact zipDotTail_add_acc _ _ _ _
        rw [h1, Nat.mul_add, h3, ← h2, Nat.add_assoc]
      | cons v vs =>
        intro a
        simp only [vecAddScaled, zipDotTail]
        have h1 : zipDotTail ws vs (0 + w * v) = zipDotTail ws vs 0 + w * v := by
          rw [Nat.zero_add, ← Nat.zero_add (w * v), zipDotTail_add_acc, Nat.zero_add]
        have h2 := ih ws vs hlen (a + p * v)
        have hdist : (p + s * w) * v = p * v + s * (w * v) := by
          rw [Nat.add_mul, Nat.mul_assoc]
        have h3 : zipDotTail (vecAddScaled ps ws s) vs (a + (p + s * w) * v) =
            zipDotTail (vecAddScaled ps ws s) vs (a + p * v) + s * (w * v) := by
          rw [show a + (p + s * w) * v = (a + p * v) + s * (w * v) by omega]
          exact zipDotTail_add_acc _ _ _ _
        rw [h1, Nat.mul_add, h3, ← h2, Nat.add_assoc]

private theorem zipDotTail_replicate_zero (n : Nat) (g : List Nat) :
    ∀ a, zipDotTail (List.replicate n 0) g a = a := by
  induction n generalizing g with
  | zero => intro a; simp [zipDotTail]
  | succ n' ih =>
    cases g with
    | nil => intro a; simp [List.replicate_succ, zipDotTail, ih []]
    | cons v vs => intro a; simp [List.replicate_succ, zipDotTail, ih vs]

def listLe : List Nat → List Nat → Prop
  | [], [] => True
  | a :: as, b :: bs => a ≤ b ∧ listLe as bs
  | _, _ => False

private theorem listLe_refl (xs : List Nat) : listLe xs xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨le_rfl, ih⟩

private theorem listLe_trans {xs ys zs : List Nat} (h1 : listLe xs ys) (h2 : listLe ys zs) :
    listLe xs zs := by
  induction xs generalizing ys zs with
  | nil => cases ys <;> cases zs <;> simp_all [listLe]
  | cons x xs ih =>
    cases ys with
    | nil => cases h1
    | cons y ys =>
      cases zs with
      | nil => cases h2
      | cons z zs => exact ⟨Nat.le_trans h1.1 h2.1, ih h1.2 h2.2⟩

private theorem listLe_getD {xs ys : List Nat} (h : listLe xs ys) :
    ∀ i d, xs.getD i d ≤ ys.getD i d := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [listLe]
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      intro i d
      cases i with
      | zero => simpa using h.1
      | succ i' => simpa using ih h.2 i' d

private theorem listLe_drop {xs ys : List Nat} (h : listLe xs ys) :
    ∀ n, listLe (xs.drop n) (ys.drop n) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [listLe]
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      intro n
      cases n with
      | zero => exact h
      | succ n' => simpa using ih h.2 n'

private theorem zipDotTail_mono_left {w1 w2 : List Nat} (hw : listLe w1 w2) (g : List Nat) :
    ∀ {a1 a2}, a1 ≤ a2 → zipDotTail w1 g a1 ≤ zipDotTail w2 g a2 := by
  induction w1 generalizing w2 g with
  | nil =>
    cases w2 with
    | nil => intro a1 a2 h; simpa [zipDotTail] using h
    | cons _ _ => cases hw
  | cons p1 ps1 ih =>
    cases w2 with
    | nil => cases hw
    | cons p2 ps2 =>
      cases g with
      | nil =>
        intro a1 a2 ha; simp only [zipDotTail]
        exact ih hw.2 [] (Nat.add_le_add ha (Nat.mul_le_mul_left SCALE_160 hw.1))
      | cons v vs =>
        intro a1 a2 ha; simp only [zipDotTail]
        exact ih hw.2 vs (Nat.add_le_add ha (Nat.mul_le_mul_right v hw.1))

private theorem zipDotTail_mono_right (w : List Nat) {g1 g2 : List Nat} (hg : listLe g1 g2) :
    ∀ {a1 a2}, a1 ≤ a2 → zipDotTail w g1 a1 ≤ zipDotTail w g2 a2 := by
  induction w generalizing g1 g2 with
  | nil => intro a1 a2 h; simpa [zipDotTail] using h
  | cons p ps ih =>
    cases g1 with
    | nil =>
      cases g2 with
      | nil => intro a1 a2 ha; simp only [zipDotTail]; exact ih (g1 := []) (g2 := []) trivial (Nat.add_le_add_right ha _)
      | cons _ _ => cases hg
    | cons v1 vs1 =>
      cases g2 with
      | nil => cases hg
      | cons v2 vs2 =>
        intro a1 a2 ha; simp only [zipDotTail]
        exact ih hg.2 (Nat.add_le_add ha (Nat.mul_le_mul_left p hg.1))

private theorem zipDotTail_scale_left (w g : List Nat) :
    ∀ a, SCALE_160 * zipDotTail w g a = zipDotTail (w.map (SCALE_160 * ·)) g (SCALE_160 * a) := by
  induction w generalizing g with
  | nil => intro a; simp [zipDotTail]
  | cons p ps ih =>
    cases g with
    | nil =>
      intro a; simp only [List.map_cons, zipDotTail]
      rw [ih [] (a + SCALE_160 * p), Nat.mul_add]
    | cons v vs =>
      intro a; simp only [List.map_cons, zipDotTail]
      rw [ih vs (a + p * v), Nat.mul_add, Nat.mul_assoc]

private theorem listLe_map_scale_divCeil160 (xs : List Nat) :
    listLe xs (xs.map fun x => SCALE_160 * divCeil160 x) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨le_scale_mul_divCeil160 x, ih⟩

def boostDist1D (ctx : Mat1D160) (n1Det n2Bin8 : Nat) : List Nat × Nat :=
  stepBoosted1D.go64 ctx n1Det (binomPtsPow2 n2Bin8 3) 0 ctx.p64 (List.replicate (ctx.n1c + 1) 0) (SCALE_160 * ctx.tail64)

def mkBoostMat1DRow (mc m : Nat) (pN1 : List Nat) (tailN1 : Nat) : List Nat × Nat :=
  let rec goN1 (n1 : Nat) (ps : List Nat) (accM : List Nat) (accT : Nat) : List Nat × Nat :=
    match ps with
    | [] => (accM.map divCeil160, divCeil160 accT)
    | pn1 :: ps' =>
      if pn1 == 0 then goN1 (n1 + 1) ps' accM accT
      else
        let (wrow, wtail) := wloc160Pair m n1
        let wHead := wrow.take (mc + 1)
        let wExtra := listSum (wrow.drop (mc + 1)) 0
        goN1 (n1 + 1) ps' (vecAddScaled accM wHead pn1) (accT + pn1 * (wtail + wExtra + 1))
  goN1 0 pN1 (List.replicate (mc + 1) 0) (SCALE_160 * tailN1)

def mkBoostMat1DFrom (mc : Nat) (bd : List Nat × Nat) : List (List Nat × Nat) :=
  (List.range (mc + 1)).map fun m => mkBoostMat1DRow mc m bd.1 bd.2

def stepBoostMat1D (mat : List (List Nat × Nat)) (gIn : List Nat) : List Nat :=
  mat.map fun (mRow, tVal) => div160 (zipDotTail mRow gIn (SCALE_160 * tVal))

private theorem stepBoostMat1D_le_scale (mat : List (List Nat × Nat)) (gIn : List Nat) :
    ∀ x ∈ stepBoostMat1D mat gIn, x ≤ SCALE_160 := by
  intro x hx
  simp only [stepBoostMat1D, List.mem_map] at hx
  rcases hx with ⟨⟨mRow, tVal⟩, _, rfl⟩
  exact div160_le_scale _

private theorem stepBoosted1D_goN1_le_row (mc m : Nat) (gIn : List Nat) (hAll : ∀ x ∈ gIn, x ≤ SCALE_160) :
    ∀ (n1 : Nat) (ps : List Nat) (accE : Nat) (accM : List Nat) (accT : Nat),
      accM.length = mc + 1 →
      SCALE_160 * accE ≤ zipDotTail accM gIn 0 + SCALE_160 * accT →
      stepBoosted1D.goN1 gIn m n1 ps accE ≤
        let res := mkBoostMat1DRow.goN1 mc m n1 ps accM accT
        div160 (zipDotTail res.1 gIn (SCALE_160 * res.2)) := by
  intro n1 ps
  induction ps generalizing n1 with
  | nil =>
    intro accE accM accT _ hinv
    simp only [stepBoosted1D.goN1, mkBoostMat1DRow.goN1]
    apply div160_mono
    have h1 : zipDotTail accM gIn 0 ≤ zipDotTail (accM.map fun x => SCALE_160 * divCeil160 x) gIn 0 :=
      zipDotTail_mono_left (listLe_map_scale_divCeil160 accM) gIn le_rfl
    have h2 : accT ≤ SCALE_160 * divCeil160 accT := le_scale_mul_divCeil160 accT
    have h3 : zipDotTail (accM.map fun x => SCALE_160 * divCeil160 x) gIn 0 + SCALE_160 * (SCALE_160 * divCeil160 accT) =
        SCALE_160 * zipDotTail (accM.map divCeil160) gIn (SCALE_160 * divCeil160 accT) := by
      have hmap : (accM.map fun x => SCALE_160 * divCeil160 x) = (accM.map divCeil160).map (SCALE_160 * ·) := by
        simp [List.map_map, Function.comp_def]
      rw [hmap, zipDotTail_scale_left, ← zipDotTail_add_acc]
      simp
    have h4 : SCALE_160 * accE ≤ SCALE_160 * zipDotTail (accM.map divCeil160) gIn (SCALE_160 * divCeil160 accT) := by
      rw [← h3]
      exact Nat.le_trans hinv (Nat.add_le_add h1 (Nat.mul_le_mul_left SCALE_160 h2))
    exact Nat.le_of_mul_le_mul_left h4 scale_160_pos
  | cons pn1 ps' ih =>
    intro accE accM accT hlen hinv
    simp only [stepBoosted1D.goN1, mkBoostMat1DRow.goN1]
    by_cases hp0 : (pn1 == 0) = true
    · simp only [hp0, ↓reduceIte]
      exact ih (n1 + 1) accE accM accT hlen hinv
    · simp only [hp0, Bool.false_eq_true, ↓reduceIte]
      generalize wloc160Pair m n1 = wp
      rcases wp with ⟨wrow, wtail⟩
      set wHead := wrow.take (mc + 1)
      set wExtra := listSum (wrow.drop (mc + 1)) 0
      set fval := div160 (zipDotTail wrow gIn (SCALE_160 * wtail))
      apply ih (n1 + 1) (accE + fval * pn1) (vecAddScaled accM wHead pn1) (accT + pn1 * (wtail + wExtra + 1))
      · rw [vecAddScaled_length, hlen]
      · have hwh_len : wHead.length ≤ accM.length := by
          rw [hlen]; exact List.length_take_le _ _
        have hdot_le : zipDotTail wrow gIn (SCALE_160 * wtail) ≤
            zipDotTail wHead gIn 0 + SCALE_160 * (wtail + wExtra) := by
          have h1 := zipDotTail_le_take_drop (mc + 1) wrow gIn hAll (SCALE_160 * wtail)
          rw [show SCALE_160 * wtail + SCALE_160 * wExtra = 0 + SCALE_160 * (wtail + wExtra) by
                rw [Nat.zero_add, Nat.mul_add]] at h1
          rwa [zipDotTail_add_acc] at h1
        have hf_le : SCALE_160 * fval ≤ zipDotTail wHead gIn 0 + SCALE_160 * (wtail + wExtra + 1) := by
          have h1 : SCALE_160 * fval ≤ zipDotTail wrow gIn (SCALE_160 * wtail) + SCALE_160 := scale_mul_div160_le (zipDotTail wrow gIn (SCALE_160 * wtail))
          have h2 : SCALE_160 * (wtail + wExtra + 1) = SCALE_160 * (wtail + wExtra) + SCALE_160 := by
            rw [Nat.mul_add, Nat.mul_one]
          rw [h2, ← Nat.add_assoc]
          exact Nat.le_trans h1 (Nat.add_le_add_right hdot_le SCALE_160)
        have hpf_le : SCALE_160 * (fval * pn1) ≤
            pn1 * zipDotTail wHead gIn 0 + SCALE_160 * (pn1 * (wtail + wExtra + 1)) := by
          have h1 := Nat.mul_le_mul_left pn1 hf_le
          rw [Nat.mul_add] at h1
          have hL : SCALE_160 * (fval * pn1) = pn1 * (SCALE_160 * fval) := by
            rw [Nat.mul_comm fval pn1, Nat.mul_left_comm]
          have hR : pn1 * (SCALE_160 * (wtail + wExtra + 1)) = SCALE_160 * (pn1 * (wtail + wExtra + 1)) := by
            rw [Nat.mul_left_comm]
          rw [hL, ← hR]; exact h1
        have hvec := zipDotTail_vecAddScaled accM wHead gIn pn1 hwh_len 0
        rw [Nat.mul_add, Nat.mul_add, ← hvec]
        calc SCALE_160 * accE + SCALE_160 * (fval * pn1)
            ≤ (zipDotTail accM gIn 0 + SCALE_160 * accT) +
              (pn1 * zipDotTail wHead gIn 0 + SCALE_160 * (pn1 * (wtail + wExtra + 1))) :=
                Nat.add_le_add hinv hpf_le
          _ = zipDotTail accM gIn 0 + pn1 * zipDotTail wHead gIn 0 +
              (SCALE_160 * accT + SCALE_160 * (pn1 * (wtail + wExtra + 1))) := by ac_rfl

private theorem listLe_map_range (n : Nat) (f g : Nat → Nat) (h : ∀ k < n, f k ≤ g k) :
    listLe ((List.range n).map f) ((List.range n).map g) := by
  have haux : ∀ (xs : List Nat), (∀ k ∈ xs, f k ≤ g k) → listLe (xs.map f) (xs.map g) := by
    intro xs hxs
    induction xs with
    | nil => trivial
    | cons x xs ih =>
      exact ⟨hxs x (by simp), ih fun k hk => hxs k (by simp [hk])⟩
  exact haux (List.range n) fun k hk => h k (List.mem_range.mp hk)

private theorem stepBoosted1D_mono (ctx : Mat1D160) {g1 g2 : List Nat} (hg : listLe g1 g2) (n1Det n2Bin8 : Nat) :
    listLe (stepBoosted1D ctx g1 n1Det n2Bin8) (stepBoosted1D ctx g2 n1Det n2Bin8) := by
  unfold stepBoosted1D
  dsimp only
  generalize stepBoosted1D.go64 ctx n1Det (binomPtsPow2 n2Bin8 3) 0 ctx.p64 (List.replicate (ctx.n1c + 1) 0) (SCALE_160 * ctx.tail64) = bd
  rcases bd with ⟨pN1, tailN1⟩
  apply listLe_map_range
  intro m _
  have hgo : ∀ n1 ps {a1 a2}, a1 ≤ a2 →
      stepBoosted1D.goN1 g1 m n1 ps a1 ≤ stepBoosted1D.goN1 g2 m n1 ps a2 := by
    intro n1 ps
    induction ps generalizing n1 with
    | nil => intro a1 a2 ha; exact div160_mono ha
    | cons pn1 ps' ih =>
      intro a1 a2 ha
      simp only [stepBoosted1D.goN1]
      split_ifs
      · exact ih (n1 + 1) ha
      · generalize wloc160Pair m n1 = wp
        rcases wp with ⟨wrow, wtail⟩
        apply ih (n1 + 1)
        apply Nat.add_le_add ha
        apply Nat.mul_le_mul_right pn1
        exact div160_mono (zipDotTail_mono_right wrow hg le_rfl)
  exact hgo 0 _ le_rfl

theorem stepBoosted1D_le_mat (ctx : Mat1D160) (gIn : List Nat) (hAll : ∀ x ∈ gIn, x ≤ SCALE_160)
    (n1Det n2Bin8 : Nat) (bd : List Nat × Nat) (hbd : boostDist1D ctx n1Det n2Bin8 = bd)
    (mat : List (List Nat × Nat)) (hmat : mkBoostMat1DFrom ctx.mc bd = mat) :
    listLe (stepBoosted1D ctx gIn n1Det n2Bin8) (stepBoostMat1D mat gIn) := by
  subst hmat
  unfold stepBoosted1D stepBoostMat1D mkBoostMat1DFrom
  rw [List.map_map]
  dsimp only
  have hbd' : stepBoosted1D.go64 ctx n1Det (binomPtsPow2 n2Bin8 3) 0 ctx.p64 (List.replicate (ctx.n1c + 1) 0) (SCALE_160 * ctx.tail64) = bd := hbd
  rw [hbd']
  apply listLe_map_range
  intro m _
  dsimp only [Function.comp_def, mkBoostMat1DRow]
  apply stepBoosted1D_goN1_le_row ctx.mc m gIn hAll 0 bd.1 (SCALE_160 * bd.2) (List.replicate (ctx.mc + 1) 0) (SCALE_160 * bd.2)
  · simp
  · rw [zipDotTail_replicate_zero, Nat.zero_add]

def evalSeg1D160Mat (ctx : Mat1D160) (p512 : List Nat) (g1Vecs : List (List Nat))
    (matTop : List (List Nat × Nat)) (kMid : Nat) (hasLeaf : Bool) (mB : Nat) : Nat :=
  if kMid == 0 && !hasLeaf then SCALE_160
  else
    let gInit := if hasLeaf then ctx.gLeaf else List.replicate (ctx.mc + 1) SCALE_160
    let gTop :=
      if kMid == 0 then gInit
      else
        let g1 := if kMid ≥ 2 then g1Vecs.getD (kMid - 2) [] else gInit
        stepBoostMat1D matTop g1
    div160 (zipDotTail p512 (gTop.drop mB) 0)

def evalSegIso160Mat (ctx : Mat1D160) (p512 : List Nat)
    (g1_0 g1_1 : List (List Nat)) (mat00 mat10 : List (List Nat × Nat))
    (kMid : Nat) (hasLeaf : Bool) : Nat :=
  if kMid == 0 && !hasLeaf then SCALE_160
  else
    let s001 := evalSeg1D160Mat ctx p512 g1_1 mat00 kMid hasLeaf 0
    let s010 := evalSeg1D160Mat ctx p512 g1_0 mat10 kMid hasLeaf 0
    let s100 := evalSeg1D160Mat ctx p512 g1_0 mat00 kMid hasLeaf 1
    min SCALE_160 (divCeilPow2 (56 * s001 + 7 * s010 + s100) 6)

private theorem nat_min_le_left (c : Nat) {a b : Nat} (h : a ≤ b) : min c a ≤ min c b := by omega
private theorem nat_max_le {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) : max a1 b1 ≤ max a2 b2 := by omega
private theorem nat_max_le_left (c : Nat) {a b : Nat} (h : a ≤ b) : max c a ≤ max c b := by omega
private theorem nat_max_le_right (c : Nat) {a b : Nat} (h : a ≤ b) : max a c ≤ max b c := by omega

private theorem divCeilPow2_mono {a b : Nat} (sh : Nat) (h : a ≤ b) :
    divCeilPow2 a sh ≤ divCeilPow2 b sh := by
  unfold divCeilPow2; split_ifs
  · exact h
  · simp only [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right (by omega)

private theorem add160_mono {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    add160 a1 b1 ≤ add160 a2 b2 := by
  unfold add160; exact nat_min_le_left _ (Nat.add_le_add ha hb)

private theorem mul160_mono {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    mul160 a1 b1 ≤ mul160 a2 b2 :=
  div160_mono (Nat.mul_le_mul ha hb)

private theorem foldl_mono {α : Type} (xs : List α) (f g : Nat → α → Nat)
    (hf : ∀ a1 a2 x, a1 ≤ a2 → f a1 x ≤ f a2 x)
    (hfg : ∀ a x, f a x ≤ g a x) :
    ∀ a b, a ≤ b → xs.foldl f a ≤ xs.foldl g b := by
  induction xs with
  | nil => intro a b hab; exact hab
  | cons x xs ih =>
    intro a b hab
    exact ih (f a x) (g b x) (Nat.le_trans (hf a b x hab) (hfg b x))

private theorem iterMat1D_le_scale (ctx : Mat1D160) (g0 : List Nat) (h0 : ∀ x ∈ g0, x ≤ SCALE_160) :
    ∀ k x, x ∈ iterMat1D ctx k g0 → x ≤ SCALE_160 := by
  intro k
  induction k generalizing g0 with
  | zero => intro x hx; exact h0 x hx
  | succ k' ih =>
    apply ih
    intro x hx
    unfold stepMat1D at hx
    have hgo : ∀ ms ts, x ∈ stepMat1D.go g0 ms ts → x ≤ SCALE_160 := by
      intro ms
      induction ms with
      | nil => intro ts h; simp [stepMat1D.go] at h
      | cons mRow ms ih' =>
        intro ts h
        cases ts with
        | nil => simp [stepMat1D.go] at h
        | cons t ts =>
          simp only [stepMat1D.go, List.mem_cons] at h
          rcases h with rfl | htl
          · exact div160_le_scale _
          · exact ih' ts htl
    exact hgo ctx.matM ctx.vecT hx

private theorem gleaf160_le_scale (m : Nat) : gleaf160 m ≤ SCALE_160 := by
  unfold gleaf160
  have hall : Wloc.gleaf160List.all (fun x => decide (x ≤ SCALE_160)) = true := by decide +kernel
  rw [List.getD_eq_getElem?_getD]
  cases h : Wloc.gleaf160List[m]? with
  | none => exact le_rfl
  | some v =>
    have hv := List.all_eq_true.mp hall v (List.mem_of_getElem? h)
    exact of_decide_eq_true hv

private theorem gInit_le_scale (ctx : Mat1D160) (hctx : mkMat1D160 ctx.q 20 16 = ctx) (hasLeaf : Bool) :
    ∀ x ∈ (if hasLeaf then ctx.gLeaf else List.replicate (ctx.mc + 1) SCALE_160), x ≤ SCALE_160 := by
  cases hasLeaf with
  | false => intro x hx; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_replicate] at hx; exact le_of_eq hx.2
  | true =>
    intro x hx
    simp only [↓reduceIte] at hx
    have hgl : ctx.gLeaf = (List.range (ctx.mc + 1)).map gleaf160 := by rw [← hctx]; rfl
    rw [hgl, List.mem_map] at hx
    rcases hx with ⟨m, _, rfl⟩
    exact gleaf160_le_scale m

theorem evalSeg1D160_le_mat (ctx : Mat1D160) (hctx : mkMat1D160 ctx.q 20 16 = ctx)
    (p512 : List Nat) (iterVecs g1Vecs : List (List Nat))
    (hasLeaf : Bool) (n1B n2B : Nat)
    (bdN2 bdN1 : List Nat × Nat) (matN2 matN1 : List (List Nat × Nat))
    (hch : checkIterChain ctx (if hasLeaf then ctx.gLeaf else List.replicate (ctx.mc + 1) SCALE_160) iterVecs = true)
    (hlen : 15 ≤ iterVecs.length)
    (hbdN2 : boostDist1D ctx 0 n2B = bdN2) (hmatN2 : mkBoostMat1DFrom ctx.mc bdN2 = matN2)
    (hbdN1 : boostDist1D ctx n1B 0 = bdN1) (hmatN1 : mkBoostMat1DFrom ctx.mc bdN1 = matN1)
    (hg1 : iterVecs.map (stepBoostMat1D matN2) = g1Vecs)
    (kMid : Nat) (hk : kMid < 16) (mB : Nat) :
    evalSeg1D160 ctx p512 kMid hasLeaf mB n1B n2B ≤
      evalSeg1D160Mat ctx p512 g1Vecs matN1 kMid hasLeaf mB := by
  unfold evalSeg1D160 evalSeg1D160Mat
  by_cases h0 : (kMid == 0 && !hasLeaf) = true
  · simp [h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    apply div160_mono
    apply zipDotTail_mono_right p512 _ le_rfl
    apply listLe_drop
    by_cases hk0 : (kMid == 0) = true
    · simp only [hk0, ↓reduceIte]; exact listLe_refl _
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
      have hgInit := gInit_le_scale ctx hctx hasLeaf
      by_cases hk2 : kMid ≥ 2
      · simp only [hk2, ↓reduceIte]
        have hlt : kMid - 2 < iterVecs.length := by omega
        have hiter := checkIterChain_sound ctx _ iterVecs hch (kMid - 2) hlt
        have hg2_sc : ∀ x ∈ iterVecs.getD (kMid - 2) [], x ≤ SCALE_160 := by
          rw [← hiter]; exact iterMat1D_le_scale ctx _ hgInit (kMid - 2)
        have hget : g1Vecs.getD (kMid - 2) [] = stepBoostMat1D matN2 (iterVecs.getD (kMid - 2) []) := by
          rw [← hg1]; simp [List.getD_eq_getElem?_getD, hlt]
        have hg1_le : listLe (stepBoosted1D ctx (iterMat1D ctx (kMid - 2) (if hasLeaf then ctx.gLeaf else List.replicate (ctx.mc + 1) SCALE_160)) 0 n2B) (g1Vecs.getD (kMid - 2) []) := by
          rw [hiter, hget]
          exact stepBoosted1D_le_mat ctx _ hg2_sc 0 n2B bdN2 hbdN2 matN2 hmatN2
        have hg1_sc : ∀ x ∈ g1Vecs.getD (kMid - 2) [], x ≤ SCALE_160 := by
          rw [hget]; exact stepBoostMat1D_le_scale matN2 _
        exact listLe_trans
          (stepBoosted1D_mono ctx hg1_le n1B 0)
          (stepBoosted1D_le_mat ctx _ hg1_sc n1B 0 bdN1 hbdN1 matN1 hmatN1)
      · simp only [hk2, ↓reduceIte]
        exact stepBoosted1D_le_mat ctx _ hgInit n1B 0 bdN1 hbdN1 matN1 hmatN1

theorem evalSegIso160_le_mat (ctx : Mat1D160) (hctx : mkMat1D160 ctx.q 20 16 = ctx)
    (p512 : List Nat) (iterVecs g1_0 g1_1 : List (List Nat)) (hasLeaf : Bool)
    (bd00 bd01 bd10 : List Nat × Nat) (mat00 mat01 mat10 : List (List Nat × Nat))
    (hch : checkIterChain ctx (if hasLeaf then ctx.gLeaf else List.replicate (ctx.mc + 1) SCALE_160) iterVecs = true)
    (hlen : 15 ≤ iterVecs.length)
    (hbd00 : boostDist1D ctx 0 0 = bd00) (hmat00 : mkBoostMat1DFrom ctx.mc bd00 = mat00)
    (hbd01 : boostDist1D ctx 0 1 = bd01) (hmat01 : mkBoostMat1DFrom ctx.mc bd01 = mat01)
    (hbd10 : boostDist1D ctx 1 0 = bd10) (hmat10 : mkBoostMat1DFrom ctx.mc bd10 = mat10)
    (hg1_0 : iterVecs.map (stepBoostMat1D mat00) = g1_0)
    (hg1_1 : iterVecs.map (stepBoostMat1D mat01) = g1_1)
    (kMid : Nat) (hk : kMid < 16) :
    evalSegIso160 ctx p512 kMid hasLeaf ≤
      evalSegIso160Mat ctx p512 g1_0 g1_1 mat00 mat10 kMid hasLeaf := by
  unfold evalSegIso160 evalSegIso160Mat
  by_cases h0 : (kMid == 0 && !hasLeaf) = true
  · simp [h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have h1 := evalSeg1D160_le_mat ctx hctx p512 iterVecs g1_1 hasLeaf 0 1 bd01 bd00 mat01 mat00 hch hlen hbd01 hmat01 hbd00 hmat00 hg1_1 kMid hk 0
    have h2 := evalSeg1D160_le_mat ctx hctx p512 iterVecs g1_0 hasLeaf 1 0 bd00 bd10 mat00 mat10 hch hlen hbd00 hmat00 hbd10 hmat10 hg1_0 kMid hk 0
    have h3 := evalSeg1D160_le_mat ctx hctx p512 iterVecs g1_0 hasLeaf 0 0 bd00 bd00 mat00 mat00 hch hlen hbd00 hmat00 hbd00 hmat00 hg1_0 kMid hk 1
    apply nat_min_le_left
    exact divCeilPow2_mono 6 (by omega)

def tripleLeP (a b : Nat × Nat × Nat) : Prop :=
  a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2

theorem tripleLe_of_le {a b c : Nat × Nat × Nat} (hab : tripleLeP a b) (hbc : tripleLe b c = true) :
    tripleLe a c = true := by
  simp only [tripleLe, Bool.and_eq_true, decide_eq_true_eq] at hbc ⊢
  exact ⟨⟨Nat.le_trans hab.1 hbc.1.1, Nat.le_trans hab.2.1 hbc.1.2⟩, Nat.le_trans hab.2.2 hbc.2⟩

private theorem foldl_mono' {α : Type} {xs : List α} {f g : Nat → α → Nat} {a b : Nat}
    (hab : a ≤ b)
    (hf : ∀ a1 a2 x, a1 ≤ a2 → f a1 x ≤ f a2 x)
    (hfg : ∀ a x, f a x ≤ g a x) :
    xs.foldl f a ≤ xs.foldl g b :=
  foldl_mono xs f g hf hfg a b hab

private theorem foldl_mono_self {α : Type} {xs : List α} {f : Nat → α → Nat} {a b : Nat}
    (hab : a ≤ b) (hf : ∀ a1 a2 x, a1 ≤ a2 → f a1 x ≤ f a2 x) :
    xs.foldl f a ≤ xs.foldl f b :=
  foldl_mono xs f f hf (fun _ _ => le_rfl) a b hab

private theorem ubPair_mono (n k : Nat) {l1 l2 r1 r2 : List Nat} {acc1 acc2 : Nat}
    (hl : listLe l1 l2) (hr : listLe r1 r2) (hacc : acc1 ≤ acc2) :
    (List.range n).foldl (fun acc a => max acc (mul160 (l1.getD a SCALE_160) (r1.getD (k - a) SCALE_160))) acc1 ≤
    (List.range n).foldl (fun acc a => max acc (mul160 (l2.getD a SCALE_160) (r2.getD (k - a) SCALE_160))) acc2 := by
  apply foldl_mono' hacc
  · intro _ _ _ h; exact nat_max_le_right _ h
  · intro _ _; exact nat_max_le_left _ (mul160_mono (listLe_getD hl _ _) (listLe_getD hr _ _))

private theorem ubTriple_mono (n k : Nat) {l1 l2 m1 m2 r1 r2 : List Nat} {acc1 acc2 : Nat}
    (hl : listLe l1 l2) (hm : listLe m1 m2) (hr : listLe r1 r2) (hacc : acc1 ≤ acc2) :
    (List.range n).foldl (fun acc a =>
      (List.range (n - a)).foldl (fun acc2 b =>
        max acc2 (mul160 (mul160 (l1.getD a SCALE_160) (m1.getD b SCALE_160)) (r1.getD (k - a - b) SCALE_160))) acc) acc1 ≤
    (List.range n).foldl (fun acc a =>
      (List.range (n - a)).foldl (fun acc2 b =>
        max acc2 (mul160 (mul160 (l2.getD a SCALE_160) (m2.getD b SCALE_160)) (r2.getD (k - a - b) SCALE_160))) acc) acc2 := by
  apply foldl_mono' hacc
  · intro _ _ a h
    exact foldl_mono_self h (fun _ _ _ h' => nat_max_le_right _ h')
  · intro acc a
    apply foldl_mono' le_rfl
    · intro _ _ _ h'; exact nat_max_le_right _ h'
    · intro _ _
      exact nat_max_le_left _ (mul160_mono (mul160_mono (listLe_getD hl _ _) (listLe_getD hm _ _)) (listLe_getD hr _ _))

private theorem ubQuad_mono (n k : Nat) {l1 l2 m1 m2 n1 n2 r1 r2 : List Nat} {acc1 acc2 : Nat}
    (hl : listLe l1 l2) (hm : listLe m1 m2) (hn : listLe n1 n2) (hr : listLe r1 r2) (hacc : acc1 ≤ acc2) :
    (List.range n).foldl (fun acc a =>
      (List.range (n - a)).foldl (fun acc2 b =>
        (List.range (n - a - b)).foldl (fun acc3 c =>
          max acc3 (mul160 (mul160 (mul160 (l1.getD a SCALE_160) (m1.getD b SCALE_160)) (n1.getD c SCALE_160))
            (r1.getD (k - a - b - c) SCALE_160))) acc2) acc) acc1 ≤
    (List.range n).foldl (fun acc a =>
      (List.range (n - a)).foldl (fun acc2 b =>
        (List.range (n - a - b)).foldl (fun acc3 c =>
          max acc3 (mul160 (mul160 (mul160 (l2.getD a SCALE_160) (m2.getD b SCALE_160)) (n2.getD c SCALE_160))
            (r2.getD (k - a - b - c) SCALE_160))) acc2) acc) acc2 := by
  apply foldl_mono' hacc
  · intro _ _ a h
    apply foldl_mono_self h
    intro _ _ b h'
    exact foldl_mono_self h' (fun _ _ _ h'' => nat_max_le_right _ h'')
  · intro acc a
    apply foldl_mono' le_rfl
    · intro _ _ b h'
      exact foldl_mono_self h' (fun _ _ _ h'' => nat_max_le_right _ h'')
    · intro acc2 b
      apply foldl_mono' le_rfl
      · intro _ _ _ h''; exact nat_max_le_right _ h''
      · intro _ _
        exact nat_max_le_left _ (mul160_mono (mul160_mono (mul160_mono (listLe_getD hl _ _) (listLe_getD hm _ _)) (listLe_getD hn _ _)) (listLe_getD hr _ _))

private theorem ubQuint_mono (n k : Nat) {l1 l2 m1 m2 n1 n2 o1 o2 r1 r2 : List Nat} {acc1 acc2 : Nat}
    (hl : listLe l1 l2) (hm : listLe m1 m2) (hn : listLe n1 n2) (ho : listLe o1 o2) (hr : listLe r1 r2) (hacc : acc1 ≤ acc2) :
    (List.range n).foldl (fun acc a =>
      (List.range (n - a)).foldl (fun acc2 b =>
        (List.range (n - a - b)).foldl (fun acc3 c =>
          (List.range (n - a - b - c)).foldl (fun acc4 d =>
            max acc4 (mul160 (mul160 (mul160 (mul160 (l1.getD a SCALE_160) (m1.getD b SCALE_160))
              (n1.getD c SCALE_160)) (o1.getD d SCALE_160)) (r1.getD (k - a - b - c - d) SCALE_160))) acc3) acc2) acc) acc1 ≤
    (List.range n).foldl (fun acc a =>
      (List.range (n - a)).foldl (fun acc2 b =>
        (List.range (n - a - b)).foldl (fun acc3 c =>
          (List.range (n - a - b - c)).foldl (fun acc4 d =>
            max acc4 (mul160 (mul160 (mul160 (mul160 (l2.getD a SCALE_160) (m2.getD b SCALE_160))
              (n2.getD c SCALE_160)) (o2.getD d SCALE_160)) (r2.getD (k - a - b - c - d) SCALE_160))) acc3) acc2) acc) acc2 := by
  apply foldl_mono' hacc
  · intro _ _ a h
    apply foldl_mono_self h
    intro _ _ b h'
    apply foldl_mono_self h'
    intro _ _ c h''
    exact foldl_mono_self h'' (fun _ _ _ h''' => nat_max_le_right _ h''')
  · intro acc a
    apply foldl_mono' le_rfl
    · intro _ _ b h'
      apply foldl_mono_self h'
      intro _ _ c h''
      exact foldl_mono_self h'' (fun _ _ _ h''' => nat_max_le_right _ h''')
    · intro acc2 b
      apply foldl_mono' le_rfl
      · intro _ _ c h''
        exact foldl_mono_self h'' (fun _ _ _ h''' => nat_max_le_right _ h''')
      · intro acc3 c
        apply foldl_mono' le_rfl
        · intro _ _ _ h'''; exact nat_max_le_right _ h'''
        · intro _ _
          exact nat_max_le_left _ (mul160_mono (mul160_mono (mul160_mono (mul160_mono (listLe_getD hl _ _) (listLe_getD hm _ _)) (listLe_getD hn _ _)) (listLe_getD ho _ _)) (listLe_getD hr _ _))

private theorem ub3b_mono {topS1 topS2 midIso1 midIso2 botIso1 botIso2 midB2_1 midB2_2 botB2_1 botB2_2 : List Nat} {acc1 acc2 : Nat}
    (htop : listLe topS1 topS2) (hmidIso : listLe midIso1 midIso2) (hbotIso : listLe botIso1 botIso2)
    (hmidB2 : listLe midB2_1 midB2_2) (hbotB2 : listLe botB2_1 botB2_2) (hacc : acc1 ≤ acc2) :
    (List.range 9).foldl (fun acc a =>
      (List.range (9 - a)).foldl (fun acc2 b =>
        let v1 := mul160 (mul160 (topS1.getD a SCALE_160) (midB2_1.getD b SCALE_160)) (botIso1.getD (8 - a - b) SCALE_160)
        let v2 := mul160 (mul160 (topS1.getD a SCALE_160) (midIso1.getD b SCALE_160)) (botB2_1.getD (8 - a - b) SCALE_160)
        max acc2 (max v1 v2)) acc) acc1 ≤
    (List.range 9).foldl (fun acc a =>
      (List.range (9 - a)).foldl (fun acc2 b =>
        let v1 := mul160 (mul160 (topS2.getD a SCALE_160) (midB2_2.getD b SCALE_160)) (botIso2.getD (8 - a - b) SCALE_160)
        let v2 := mul160 (mul160 (topS2.getD a SCALE_160) (midIso2.getD b SCALE_160)) (botB2_2.getD (8 - a - b) SCALE_160)
        max acc2 (max v1 v2)) acc) acc2 := by
  apply foldl_mono' hacc
  · intro _ _ a h
    exact foldl_mono_self h (fun _ _ _ h' => nat_max_le_right _ h')
  · intro acc a
    apply foldl_mono' le_rfl
    · intro _ _ _ h'; exact nat_max_le_right _ h'
    · intro _ _
      exact nat_max_le_left _ (nat_max_le
      (mul160_mono (mul160_mono (listLe_getD htop _ _) (listLe_getD hmidB2 _ _)) (listLe_getD hbotIso _ _))
      (mul160_mono (mul160_mono (listLe_getD htop _ _) (listLe_getD hmidIso _ _)) (listLe_getD hbotB2 _ _)))

private theorem ub4b_mono {topS1 topS2 midIso1 midIso2 botIso1 botIso2 midB2_1 midB2_2 botB2_1 botB2_2 : List Nat} {acc1 acc2 : Nat}
    (htop : listLe topS1 topS2) (hmidIso : listLe midIso1 midIso2) (hbotIso : listLe botIso1 botIso2)
    (hmidB2 : listLe midB2_1 midB2_2) (hbotB2 : listLe botB2_1 botB2_2) (hacc : acc1 ≤ acc2) :
    (List.range 6).foldl (fun acc a =>
      (List.range (6 - a)).foldl (fun acc2 b =>
        (List.range (6 - a - b)).foldl (fun acc3 c =>
          let d := 5 - a - b - c
          let v1 := mul160 (mul160 (mul160 (topS1.getD a SCALE_160) (midB2_1.getD b SCALE_160)) (midIso1.getD c SCALE_160)) (botIso1.getD d SCALE_160)
          let v2 := mul160 (mul160 (mul160 (topS1.getD a SCALE_160) (midIso1.getD b SCALE_160)) (midB2_1.getD c SCALE_160)) (botIso1.getD d SCALE_160)
          let v3 := mul160 (mul160 (mul160 (topS1.getD a SCALE_160) (midIso1.getD b SCALE_160)) (midIso1.getD c SCALE_160)) (botB2_1.getD d SCALE_160)
          max acc3 (max v1 (max v2 v3))) acc2) acc) acc1 ≤
    (List.range 6).foldl (fun acc a =>
      (List.range (6 - a)).foldl (fun acc2 b =>
        (List.range (6 - a - b)).foldl (fun acc3 c =>
          let d := 5 - a - b - c
          let v1 := mul160 (mul160 (mul160 (topS2.getD a SCALE_160) (midB2_2.getD b SCALE_160)) (midIso2.getD c SCALE_160)) (botIso2.getD d SCALE_160)
          let v2 := mul160 (mul160 (mul160 (topS2.getD a SCALE_160) (midIso2.getD b SCALE_160)) (midB2_2.getD c SCALE_160)) (botIso2.getD d SCALE_160)
          let v3 := mul160 (mul160 (mul160 (topS2.getD a SCALE_160) (midIso2.getD b SCALE_160)) (midIso2.getD c SCALE_160)) (botB2_2.getD d SCALE_160)
          max acc3 (max v1 (max v2 v3))) acc2) acc) acc2 := by
  apply foldl_mono' hacc
  · intro _ _ a h
    apply foldl_mono_self h
    intro _ _ b h'
    exact foldl_mono_self h' (fun _ _ _ h'' => nat_max_le_right _ h'')
  · intro acc a
    apply foldl_mono' le_rfl
    · intro _ _ b h'
      exact foldl_mono_self h' (fun _ _ _ h'' => nat_max_le_right _ h'')
    · intro acc2 b
      apply foldl_mono' le_rfl
      · intro _ _ _ h''; exact nat_max_le_right _ h''
      · intro _ _
        exact nat_max_le_left _ (nat_max_le
        (mul160_mono (mul160_mono (mul160_mono (listLe_getD htop _ _) (listLe_getD hmidB2 _ _)) (listLe_getD hmidIso _ _)) (listLe_getD hbotIso _ _))
        (nat_max_le
          (mul160_mono (mul160_mono (mul160_mono (listLe_getD htop _ _) (listLe_getD hmidIso _ _)) (listLe_getD hmidB2 _ _)) (listLe_getD hbotIso _ _))
          (mul160_mono (mul160_mono (mul160_mono (listLe_getD htop _ _) (listLe_getD hmidIso _ _)) (listLe_getD hmidIso _ _)) (listLe_getD hbotB2 _ _))))

theorem evalUpwardBody_mono (q : Nat)
    {topS1 topS2 botN2_1 botN2_2 midIso1 midIso2 botIso1 botIso2
     midB2_1 midB2_2 botB2_1 botB2_2 midB3_1 midB3_2 botB3_1 botB3_2 midB4_1 midB4_2 botB4_1 botB4_2 : List Nat}
    (htop : listLe topS1 topS2) (hbotN2 : listLe botN2_1 botN2_2)
    (hmidIso : listLe midIso1 midIso2) (hbotIso : listLe botIso1 botIso2)
    (hmidB2 : listLe midB2_1 midB2_2) (hbotB2 : listLe botB2_1 botB2_2)
    (hmidB3 : listLe midB3_1 midB3_2) (hbotB3 : listLe botB3_1 botB3_2)
    (hmidB4 : listLe midB4_1 midB4_2) (hbotB4 : listLe botB4_1 botB4_2) :
    tripleLeP
      (evalUpwardBody q topS1 botN2_1 midIso1 botIso1 midB2_1 botB2_1 midB3_1 botB3_1 midB4_1 botB4_1)
      (evalUpwardBody q topS2 botN2_2 midIso2 botIso2 midB2_2 botB2_2 midB3_2 botB3_2 midB4_2 botB4_2) := by
  unfold evalUpwardBody tripleLeP
  dsimp only
  refine ⟨le_rfl, ?_, ?_⟩
  · apply foldl_mono' le_rfl
    · intro _ _ _ ha; exact add160_mono ha le_rfl
    · intro _ _
      exact add160_mono le_rfl (mul160_mono le_rfl (nat_min_le_left _ (divCeilPow2_mono 6
      (Nat.mul_le_mul_left 7 (mul160_mono (listLe_getD htop _ _) (listLe_getD hbotN2 _ _))))))
  · refine add160_mono (add160_mono ?_ ?_) (add160_mono (add160_mono ?_ ?_) (add160_mono ?_ le_rfl))
    · exact add160_mono (add160_mono le_rfl (add160_mono (mul160_mono le_rfl (ubPair_mono 14 13 htop hbotB3 le_rfl)) le_rfl)) le_rfl
    · refine add160_mono le_rfl (add160_mono ?_ ?_)
      · exact add160_mono
          (add160_mono (mul160_mono le_rfl (ubPair_mono 14 13 htop hbotB2 le_rfl))
            (mul160_mono le_rfl (ubPair_mono 12 11 htop hbotB4 (ubTriple_mono 11 10 htop hmidB4 hbotB4 le_rfl))))
          (add160_mono (mul160_mono le_rfl (ubPair_mono 10 9 htop hbotB4 (ubTriple_mono 9 8 htop hmidB4 hbotB4 (ubQuad_mono 8 7 htop hmidB4 hmidB4 hbotB4 le_rfl)))) le_rfl)
      · exact add160_mono
          (add160_mono (mul160_mono le_rfl (ubPair_mono 13 12 htop hbotB3 le_rfl))
            (mul160_mono le_rfl (ubPair_mono 10 9 htop hbotB4 (ubTriple_mono 9 8 htop hmidB4 hbotB4 (ubQuad_mono 8 7 htop hmidB4 hmidB4 hbotB4 le_rfl)))))
          le_rfl
    · exact mul160_mono le_rfl (ubPair_mono 12 11 htop hbotB2 (ubTriple_mono 11 10 htop hmidIso hbotIso le_rfl))
    · exact mul160_mono le_rfl (ubPair_mono 10 9 htop hbotB3 (ub3b_mono htop hmidIso hbotIso hmidB2 hbotB2 (ubQuad_mono 8 7 htop hmidIso hmidIso hbotIso le_rfl)))
    · exact mul160_mono le_rfl (ubPair_mono 8 7 htop hbotB3 (ubTriple_mono 7 6 htop hmidB3 hbotB3 (ub4b_mono htop hmidIso hbotIso hmidB2 hbotB2 (ubQuint_mono 5 4 htop hmidIso hmidIso hmidIso hbotIso le_rfl))))

theorem evalUpwardQ160_fastMat (q : Nat) (hq : q ≤ 84)
    (ctx : Mat1D160) (hctx : mkMat1D160 q 20 16 = ctx) (hctxq : ctx.q = q)
    (p512 : List Nat) (hp512 : binomPtsPow2 q 9 = p512)
    (iterLeaf iterMid : List (List Nat))
    (hLeafCh : checkIterChain ctx ctx.gLeaf iterLeaf = true)
    (hLeafLen : 15 ≤ iterLeaf.length)
    (hMidCh : checkIterChain ctx (List.replicate (ctx.mc + 1) SCALE_160) iterMid = true)
    (hMidLen : 15 ≤ iterMid.length)
    (bd00 bd01 bd02 bd03 bd10 bd20 bd30 bd40 : List Nat × Nat)
    (hbd00 : boostDist1D ctx 0 0 = bd00) (hbd01 : boostDist1D ctx 0 1 = bd01)
    (hbd02 : boostDist1D ctx 0 2 = bd02) (hbd03 : boostDist1D ctx 0 3 = bd03)
    (hbd10 : boostDist1D ctx 1 0 = bd10) (hbd20 : boostDist1D ctx 2 0 = bd20)
    (hbd30 : boostDist1D ctx 3 0 = bd30) (hbd40 : boostDist1D ctx 4 0 = bd40)
    (mat00 mat01 mat02 mat03 mat10 mat20 mat30 mat40 : List (List Nat × Nat))
    (hmat00 : mkBoostMat1DFrom ctx.mc bd00 = mat00) (hmat01 : mkBoostMat1DFrom ctx.mc bd01 = mat01)
    (hmat02 : mkBoostMat1DFrom ctx.mc bd02 = mat02) (hmat03 : mkBoostMat1DFrom ctx.mc bd03 = mat03)
    (hmat10 : mkBoostMat1DFrom ctx.mc bd10 = mat10) (hmat20 : mkBoostMat1DFrom ctx.mc bd20 = mat20)
    (hmat30 : mkBoostMat1DFrom ctx.mc bd30 = mat30) (hmat40 : mkBoostMat1DFrom ctx.mc bd40 = mat40)
    (f1Vecs g1L0 g1L1 g1L2 g1L3 g1M0 g1M1 g1M2 g1M3 : List (List Nat))
    (hf1   : iterMid.map (fun g2 => (List.range (ctx.q + 1)).map fun v0 => evalRow01Local v0 (bin8_84.getD v0 []) g2) = f1Vecs)
    (hg1L0 : iterLeaf.map (stepBoostMat1D mat00) = g1L0)
    (hg1L1 : iterLeaf.map (stepBoostMat1D mat01) = g1L1)
    (hg1L2 : iterLeaf.map (stepBoostMat1D mat02) = g1L2)
    (hg1L3 : iterLeaf.map (stepBoostMat1D mat03) = g1L3)
    (hg1M0 : iterMid.map  (stepBoostMat1D mat00) = g1M0)
    (hg1M1 : iterMid.map  (stepBoostMat1D mat01) = g1M1)
    (hg1M2 : iterMid.map  (stepBoostMat1D mat02) = g1M2)
    (hg1M3 : iterMid.map  (stepBoostMat1D mat03) = g1M3)
    (topS botN2 midIso botIso midB2 botB2 midB3 botB3 midB4 botB4 : List Nat)
    (htopS   : (List.range 16).map (fun l => evalTop1D160Fast ctx bin8_84 f1Vecs l) = topS)
    (hbotN2  : (List.range 16).map (fun l => evalSeg1D160Mat ctx p512 g1L1 mat00 l true  0) = botN2)
    (hmidIso : (List.range 16).map (fun l => evalSegIso160Mat ctx p512 g1M0 g1M1 mat00 mat10 l false) = midIso)
    (hbotIso : (List.range 16).map (fun l => evalSegIso160Mat ctx p512 g1L0 g1L1 mat00 mat10 l true)  = botIso)
    (hmidB2  : (List.range 16).map (fun l => evalSeg1D160Mat ctx p512 g1M2 mat20 l false 2) = midB2)
    (hbotB2  : (List.range 16).map (fun l => evalSeg1D160Mat ctx p512 g1L2 mat20 l true  2) = botB2)
    (hmidB3  : (List.range 16).map (fun l => evalSeg1D160Mat ctx p512 g1M3 mat30 l false 3) = midB3)
    (hbotB3  : (List.range 16).map (fun l => evalSeg1D160Mat ctx p512 g1L3 mat30 l true  3) = botB3)
    (hmidB4  : (List.range 16).map (fun l => evalSeg1D160Mat ctx p512 g1M2 mat40 l false 4) = midB4)
    (hbotB4  : (List.range 16).map (fun l => evalSeg1D160Mat ctx p512 g1L2 mat40 l true  4) = botB4)
    (bound : Nat × Nat × Nat)
    (hres : tripleLe (evalUpwardBody q topS botN2 midIso botIso midB2 botB2 midB3 botB3 midB4 botB4) bound = true) :
    tripleLe (evalUpwardQ160 q) bound = true := by
  have h0 : evalUpwardQ160 q = evalUpwardBody q
      ((List.range 16).map fun l => evalTop1D160 ctx (mkBinTable q 3) l)
      ((List.range 16).map fun l => evalSeg1D160 ctx p512 l true  0 0 1)
      ((List.range 16).map fun l => evalSegIso160 ctx p512 l false)
      ((List.range 16).map fun l => evalSegIso160 ctx p512 l true)
      ((List.range 16).map fun l => evalSeg1D160 ctx p512 l false 2 2 2)
      ((List.range 16).map fun l => evalSeg1D160 ctx p512 l true  2 2 2)
      ((List.range 16).map fun l => evalSeg1D160 ctx p512 l false 3 3 3)
      ((List.range 16).map fun l => evalSeg1D160 ctx p512 l true  3 3 3)
      ((List.range 16).map fun l => evalSeg1D160 ctx p512 l false 4 4 2)
      ((List.range 16).map fun l => evalSeg1D160 ctx p512 l true  4 4 2) := by
    subst hctx; subst hp512; rfl
  rw [h0]
  have hctx' : mkMat1D160 ctx.q 20 16 = ctx := hctxq ▸ hctx
  have hget : ∀ m ≤ ctx.q, (mkBinTable q 3).getD m [] = bin8_84.getD m [] := fun m hm =>
    mkBinTable_getD_eq q hq m (hctxq ▸ hm)
  have hplen : ((mkBinTable q 3).getD ctx.q []).length ≤ ctx.q + 1 := by
    rw [hctxq]; exact mkBinTable_getD_length q
  have htop_eq : ((List.range 16).map fun l => evalTop1D160 ctx (mkBinTable q 3) l) = topS := by
    rw [← htopS]
    exact List.map_congr_left fun l hl => evalTop1D160_eq_fast ctx (mkBinTable q 3) bin8_84 iterMid f1Vecs hget hplen hMidCh hMidLen hf1 l (List.mem_range.mp hl)
  apply tripleLe_of_le _ hres
  apply evalUpwardBody_mono q
  · rw [htop_eq]; exact listLe_refl _
  · rw [← hbotN2]; exact listLe_map_range 16 _ _ fun l hl => evalSeg1D160_le_mat ctx hctx' p512 iterLeaf g1L1 true 0 1 bd01 bd00 mat01 mat00 hLeafCh hLeafLen hbd01 hmat01 hbd00 hmat00 hg1L1 l hl 0
  · rw [← hmidIso]; exact listLe_map_range 16 _ _ fun l hl => evalSegIso160_le_mat ctx hctx' p512 iterMid g1M0 g1M1 false bd00 bd01 bd10 mat00 mat01 mat10 hMidCh hMidLen hbd00 hmat00 hbd01 hmat01 hbd10 hmat10 hg1M0 hg1M1 l hl
  · rw [← hbotIso]; exact listLe_map_range 16 _ _ fun l hl => evalSegIso160_le_mat ctx hctx' p512 iterLeaf g1L0 g1L1 true bd00 bd01 bd10 mat00 mat01 mat10 hLeafCh hLeafLen hbd00 hmat00 hbd01 hmat01 hbd10 hmat10 hg1L0 hg1L1 l hl
  · rw [← hmidB2]; exact listLe_map_range 16 _ _ fun l hl => evalSeg1D160_le_mat ctx hctx' p512 iterMid g1M2 false 2 2 bd02 bd20 mat02 mat20 hMidCh hMidLen hbd02 hmat02 hbd20 hmat20 hg1M2 l hl 2
  · rw [← hbotB2]; exact listLe_map_range 16 _ _ fun l hl => evalSeg1D160_le_mat ctx hctx' p512 iterLeaf g1L2 true 2 2 bd02 bd20 mat02 mat20 hLeafCh hLeafLen hbd02 hmat02 hbd20 hmat20 hg1L2 l hl 2
  · rw [← hmidB3]; exact listLe_map_range 16 _ _ fun l hl => evalSeg1D160_le_mat ctx hctx' p512 iterMid g1M3 false 3 3 bd03 bd30 mat03 mat30 hMidCh hMidLen hbd03 hmat03 hbd30 hmat30 hg1M3 l hl 3
  · rw [← hbotB3]; exact listLe_map_range 16 _ _ fun l hl => evalSeg1D160_le_mat ctx hctx' p512 iterLeaf g1L3 true 3 3 bd03 bd30 mat03 mat30 hLeafCh hLeafLen hbd03 hmat03 hbd30 hmat30 hg1L3 l hl 3
  · rw [← hmidB4]; exact listLe_map_range 16 _ _ fun l hl => evalSeg1D160_le_mat ctx hctx' p512 iterMid g1M2 false 4 2 bd02 bd40 mat02 mat40 hMidCh hMidLen hbd02 hmat02 hbd40 hmat40 hg1M2 l hl 4
  · rw [← hbotB4]; exact listLe_map_range 16 _ _ fun l hl => evalSeg1D160_le_mat ctx hctx' p512 iterLeaf g1L2 true 4 2 bd02 bd40 mat02 mat40 hLeafCh hLeafLen hbd02 hmat02 hbd40 hmat40 hg1L2 l hl 4

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardCert
