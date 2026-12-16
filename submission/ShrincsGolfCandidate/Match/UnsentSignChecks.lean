-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.UnsentBudMain

/-! Child bounds for the signing lists. Use the packed rows, with
additional tail points beyond the table and inside the 216-bucket grid.
Check both halves of each large affine tree independently. -/
namespace Next60.Cost.Fraction.Stopped
open ShrincsGolfCandidate.Match.Pair
noncomputable section
set_option maxRecDepth 150000
set_option Elab.async false
set_option maxHeartbeats 3000000

open ShrincsGolfCandidate.Match.Cost

namespace Quick
/-- The legacy 21-bit fields have 12 fewer fractional bits. Merge only
the overlapping prefix and retain the high fields of the extra row. -/
private def merge (k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun a _ => a)
    (fun _ ih a b => Nat.add (mn (Nat.mod a R) (Nat.mul (Nat.mod b 2097152) 4096))
      (Nat.mul R (fn (Nat.shiftRight a 33) fun a' => fn (Nat.shiftRight b 21) (ih a')))) k

private theorem merge_eq (k a b i : ℕ) : merge k a b / R^i % R =
    if i < k then mn (a / R^i % R) (ent b i * 4096) else a / R^i % R := by
  induction k generalizing a b i with
  | zero => rw [if_neg (Nat.not_lt_zero _)]; rfl
  | succ k ih =>
    let z := mn (a%R) (b%2097152 * 4096)
    have hz : z < R := by
      have h : z ≤ a%R := by
        unfold z mn
        cases e : Nat.ble (a%R) (b%2097152 * 4096)
        · change b%2097152 * 4096 ≤ a%R
          exact (lt_of_not_ge (fun h => by rw [Nat.ble_eq.mpr h] at e; contradiction)).le
        · exact le_rfl
      exact h.trans_lt (Nat.mod_lt _ (by decide : 0 < R))
    change (z + R * merge k (a >>> 33) (b >>> 21)) / R^i % R = _
    cases i with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz,
        if_pos (by omega), Nat.div_one, ent, pow_zero, Nat.div_one]
    | succ i =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < R),
        Nat.div_eq_of_lt hz, zero_add, ih, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      simp only [Nat.succ_lt_succ_iff, ent, @Nat.pow_succ' (2^21) i, ← Nat.div_div_eq_div_mul]
      rfl

private def blend (k : ℕ) (as : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun a as ih bs => List.rec (motive := fun _ => List ℕ) (a::as)
      (fun b bs _ => merge k a b :: ih bs) bs) as

private theorem blend_eq (k t : ℕ) (as bs : List ℕ) (ht : 0 < t) (h : bs.length ≤ as.length) :
    (blend k as bs).map (fun r => read r t) =
    tighter (as.map fun r => read r t) (if t ≤ k then bs.map fun r => ent r (t-1)*4096 else []) := by
  induction as generalizing bs with
  | nil => simp at h; subst bs; simp [blend, tighter]
  | cons a as ih =>
    cases bs with
    | nil => simp [blend, tighter]
    | cons b bs =>
      have eq : blend k (a::as) (b::bs) = merge k a b :: blend k as bs := rfl
      rw [eq, List.map_cons, ih bs (by simpa using h)]
      simp only [read, merge_eq]
      by_cases hk : t ≤ k
      · rw [if_pos hk, if_pos (show t-1 < k by omega), if_pos hk]
        rfl
      · rw [if_neg hk, if_neg (show ¬t-1 < k by omega), if_neg hk]
        cases as <;> rfl

def both (c : ℕ) (rs : List ℕ) := blend (thresholds c) rs (tab c.log2).tail.tail

theorem Columns.both {c k : ℕ} {rs : List ℕ} (a : Columns c k rs)
    (h : (tab c.log2).tail.tail.length ≤ rs.length) (h2 : 2^c.log2 = c) :
    Columns c k (Quick.both c rs) := by
  intro t ht hk
  rw [Quick.both, blend_eq _ _ _ _ ht h]
  apply (a t ht hk).tighter
  have p := legacy_ok c ht
  simp only [legacy, Nat.beq_eq.mpr h2, Bool.true_and] at p
  cases e : Nat.ble t (thresholds c)
  · rw [if_neg (fun x => by rw [Nat.ble_eq.mpr x] at e; contradiction)]
    exact Column.nil
  · rw [if_pos (Nat.le_of_ble_eq_true e)]
    rw [e] at p
    exact p

end Quick
theorem Quick.Columns.shorten {c k n : ℕ} {rs : List ℕ}
    (a : Quick.Columns c k rs) (h : n ≤ k) : Quick.Columns c n rs :=
  fun i hi hu => a i hi (hu.trans h)


namespace Quick
/-- At one length, replace an initial range of demands by a common
tail bound. Higher demands retain their previous 33-bit fields. -/
def replaceLow (x : ℕ) (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) id
    (fun _ ih r => Nat.add x (Nat.mul R (fn (Nat.shiftRight r 33) ih))) k

private theorem low_eq {x : ℕ} (hx : x < R) (k r i : ℕ) :
    replaceLow x k r / R^i % R = if i < k then x else r / R^i % R := by
  induction k generalizing r i with
  | zero => rw [if_neg (Nat.not_lt_zero _)]; rfl
  | succ k ih =>
    change (x + R * replaceLow x k (r >>> 33)) / R^i % R = _
    cases i with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, if_pos (by omega)]
    | succ i =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < R),
        Nat.div_eq_of_lt hx, zero_add, ih, Nat.shiftRight_eq_div_pow]
      simp only [Nat.succ_lt_succ_iff, ← Nat.div_div_eq_div_mul]
      rfl

def patch (n k x : ℕ) (rs : List ℕ) :=
  rs.set (2*n-2) (replaceLow x k (rs.getD (2*n-2) 0))

theorem Columns.patch {c m k n x : ℕ} {rs : List ℕ}
    (a : Columns c m rs) (h : Tail c k n x) (hx : x < R) (hn : 1 ≤ n) :
    Columns c m (Quick.patch n k x rs) := by
  intro t ht hm i hi
  simp only [Quick.patch, List.length_map, List.length_set] at hi
  have ha := a t ht hm i (by simpa using hi)
  simp only [Quick.patch, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some] at ha ⊢
  by_cases e : i = 2*n-2
  · subst i
    rw [List.getElem?_eq_getElem (by simpa using hi), Option.map_some, Option.getD_some,
        List.getElem_set_self, List.getElem?_eq_getElem hi, Option.getD_some, read, low_eq hx]
    split
    next ht' =>
      rw [show 2 + (2*n-2) = 2*n by omega, show (2*n+1)/2=n by omega, show 2*n/2=n by omega]
      refine le_trans ?_ h
      exact ShrincsGolfCandidate.Match.pr_mono fun _ H => Nat.lt_of_lt_of_le H (by omega : t ≤ k)
    · exact ha
  · rw [List.getElem?_eq_getElem (by simpa using hi), Option.map_some, Option.getD_some,
      List.getElem_set_ne (Ne.symm e)]
    exact ha
end Quick

def col216 (i : ℕ) := Triangle.extra 342 i gf216
theorem col216_ok (i : ℕ) (h : 0 < i) : Column 216 i 2 (col216 i) :=
  gf216_ok.extra_ok gf216_len h

private def rows216 :=
  (Quick.patch 314 342 262144
    (Quick.patch 301 310 262144
    (Quick.patch 287 278 262144
    (Quick.patch 272 246 262144
    (Quick.patch 263 214 4096
    (Quick.extend 342 331 1 gf216.tail))))))

private theorem columns216 : Quick.Columns 216 342 rows216 :=
  (((((((Quick.source (k:=342) (K:=342) (rs:=gf216) (by decide) col216_ok).extend
    (Quick.witness (T:=341) (mn:=38535044) (zn:=12119650) (f:=40) (e:=32) (by decide) (by decide +kernel) (by decide) : Quick.Tail 216 342 331 1)
    (by decide) (by decide) (by decide +kernel)).patch
    (Quick.witness (T:=213) (mn:=28631109) (zn:=11856542) (f:=40) (e:=20) (by decide) (by decide +kernel) (by decide) : Quick.Tail 216 214 263 4096)
    (by decide) (by decide)).patch
    (Quick.witness (T:=245) (mn:=28452572) (zn:=12581583) (f:=40) (e:=14) (by decide) (by decide +kernel) (by decide) : Quick.Tail 216 246 272 262144)
    (by decide) (by decide)).patch
    (Quick.witness (T:=277) (mn:=30155756) (zn:=12754856) (f:=40) (e:=14) (by decide) (by decide +kernel) (by decide) : Quick.Tail 216 278 287 262144)
    (by decide) (by decide)).patch
    (Quick.witness (T:=309) (mn:=31722097) (zn:=12914192) (f:=40) (e:=14) (by decide) (by decide +kernel) (by decide) : Quick.Tail 216 310 301 262144)
    (by decide) (by decide)).patch
    (Quick.witness (T:=341) (mn:=33118100) (zn:=13072499) (f:=40) (e:=14) (by decide) (by decide +kernel) (by decide) : Quick.Tail 216 342 314 262144)
    (by decide) (by decide))

theorem early_q33 : Prefix (v32.gridAt v32) e33 :=
  Quick.certify (columns216.shorten (by decide)) (by decide +kernel)

theorem early_q37 : Prefix (v36.gridAt v36) e37 :=
  Quick.certify (columns216.shorten (by decide)) (by decide +kernel)

theorem early_q42 : Prefix (v41.gridAt v41) e42 :=
  Quick.certify (columns216.shorten (by decide)) (by decide +kernel)

def col16 (i : ℕ) := Triangle.extra 228 i gf16
theorem col16_ok (i : ℕ) (h : 0 < i) : Column 16 i 2 (col16 i) :=
  gf16_ok.extra_ok gf16_len h

private def rows16 :=
  (Quick.extend 228 89 1 (Quick.both 16 gf16.tail))

private theorem columns16 : Quick.Columns 16 228 rows16 :=
  (((Quick.source (k:=228) (K:=228) (rs:=gf16) (by decide) col16_ok).both (by decide +kernel) (by decide)).extend
    (Quick.witness (T:=227) (mn:=211128659) (zn:=13510731) (f:=40) (e:=32) (by decide) (by decide +kernel) (by decide) : Quick.Tail 16 228 89 1)
    (by decide) (by decide) (by decide +kernel))

private theorem block3 : (Quick.check e3 rows16 (v2.gridAt v2) &&
    Quick.check e13 rows16 (v12.gridAt v12)) = true := by decide +kernel

theorem early_q3 : Prefix (v2.gridAt v2) e3 :=
  Quick.certify (columns16.shorten (by decide)) (Bool.and_eq_true_iff.mp block3).1

theorem early_q13 : Prefix (v12.gridAt v12) e13 :=
  Quick.certify (columns16.shorten (by decide)) (Bool.and_eq_true_iff.mp block3).2

private theorem block20 : (Quick.check e20 rows16 (v19.gridAt v19) &&
    Quick.check e26 rows16 (v2.gridAt v2)) = true := by decide +kernel

theorem early_q20 : Prefix (v19.gridAt v19) e20 :=
  Quick.certify (columns16.shorten (by decide)) (Bool.and_eq_true_iff.mp block20).1

theorem early_q26 : Prefix (v2.gridAt v2) e26 :=
  Quick.certify (columns16.shorten (by decide)) (Bool.and_eq_true_iff.mp block20).2

def col32 (i : ℕ) := Triangle.extra 360 i gf32
theorem col32_ok (i : ℕ) (h : 0 < i) : Column 32 i 2 (col32 i) :=
  gf32_ok.extra_ok gf32_len h

private def rows32 :=
  (Quick.extend 360 136 1 (Quick.both 32 gf32.tail))

private theorem columns32 : Quick.Columns 32 360 rows32 :=
  (((Quick.source (k:=360) (K:=360) (rs:=gf32) (by decide) col32_ok).both (by decide +kernel) (by decide)).extend
    (Quick.witness (T:=359) (mn:=147205588) (zn:=13497730) (f:=40) (e:=32) (by decide) (by decide +kernel) (by decide) : Quick.Tail 32 360 136 1)
    (by decide) (by decide) (by decide +kernel))

private theorem block4 : (Quick.check e4 rows32 (v3.gridAt v3) &&
    Quick.check e14 rows32 (v13.gridAt v13) &&
    Quick.check e21 rows32 (v20.gridAt v20)) = true := by decide +kernel

theorem early_q4 : Prefix (v3.gridAt v3) e4 :=
  Quick.certify (columns32.shorten (by decide)) (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp block4).1).1

theorem early_q14 : Prefix (v13.gridAt v13) e14 :=
  Quick.certify (columns32.shorten (by decide)) (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp block4).1).2

theorem early_q21 : Prefix (v20.gridAt v20) e21 :=
  Quick.certify (columns32.shorten (by decide)) (Bool.and_eq_true_iff.mp block4).2

private theorem block27 : (Quick.check e27 rows32 (v26.gridAt v26) &&
    Quick.check e43 rows32 (v42.gridAt v42)) = true := by decide +kernel

theorem early_q27 : Prefix (v26.gridAt v26) e27 :=
  Quick.certify (columns32.shorten (by decide)) (Bool.and_eq_true_iff.mp block27).1

theorem early_q43 : Prefix (v42.gridAt v42) e43 :=
  Quick.certify (columns32.shorten (by decide)) (Bool.and_eq_true_iff.mp block27).2

private theorem block38 : (Quick.check e38 rows32 (v37.gridAt v37) &&
    Quick.check e44 rows32 (v43.gridAt v43)) = true := by decide +kernel

theorem early_q38 : Prefix (v37.gridAt v37) e38 :=
  Quick.certify (columns32.shorten (by decide)) (Bool.and_eq_true_iff.mp block38).1

theorem early_q44 : Prefix (v43.gridAt v43) e44 :=
  Quick.certify (columns32.shorten (by decide)) (Bool.and_eq_true_iff.mp block38).2

def col54 (i : ℕ) := Triangle.extra 334 i gf54
theorem col54_ok (i : ℕ) (h : 0 < i) : Column 54 i 2 (col54 i) :=
  gf54_ok.extra_ok gf54_len h

private def rows54 :=
  (Quick.extend 334 168 1 gf54.tail)

private theorem columns54 : Quick.Columns 54 334 rows54 :=
  ((Quick.source (k:=334) (K:=334) (rs:=gf54) (by decide) col54_ok).extend
    (Quick.witness (T:=333) (mn:=99109280) (zn:=12940406) (f:=40) (e:=32) (by decide) (by decide +kernel) (by decide) : Quick.Tail 54 334 168 1)
    (by decide) (by decide) (by decide +kernel))

private theorem block15 : (Quick.check e15 rows54 (v14.gridAt v14) &&
    Quick.check e22 rows54 (v21.gridAt v21)) = true := by decide +kernel

theorem early_q15 : Prefix (v14.gridAt v14) e15 :=
  Quick.certify (columns54.shorten (by decide)) (Bool.and_eq_true_iff.mp block15).1

theorem early_q22 : Prefix (v21.gridAt v21) e22 :=
  Quick.certify (columns54.shorten (by decide)) (Bool.and_eq_true_iff.mp block15).2

def col60 (i : ℕ) := Triangle.extra 310 i gf60
theorem col60_ok (i : ℕ) (h : 0 < i) : Column 60 i 2 (col60 i) :=
  gf60_ok.extra_ok gf60_len h

private def rows60 :=
  (Quick.extend 310 171 1 gf60.tail)

private theorem columns60 : Quick.Columns 60 310 rows60 :=
  ((Quick.source (k:=310) (K:=310) (rs:=gf60) (by decide) col60_ok).extend
    (Quick.witness (T:=309) (mn:=88873517) (zn:=12746265) (f:=40) (e:=32) (by decide) (by decide +kernel) (by decide) : Quick.Tail 60 310 171 1)
    (by decide) (by decide) (by decide +kernel))

theorem early_q28 : Prefix (v27.gridAt v27) e28 :=
  Quick.certify (columns60.shorten (by decide)) (by decide +kernel)

def col64 (i : ℕ) := Triangle.extra 336 i gf64
theorem col64_ok (i : ℕ) (h : 0 < i) : Column 64 i 2 (col64 i) :=
  gf64_ok.extra_ok gf64_len h

private def rows64 :=
  (Quick.extend 336 182 1 gf64.tail)

private theorem columns64 : Quick.Columns 64 336 rows64 :=
  ((Quick.source (k:=336) (K:=336) (rs:=gf64) (by decide) col64_ok).extend
    (Quick.witness (T:=335) (mn:=87745617) (zn:=12833759) (f:=40) (e:=32) (by decide) (by decide +kernel) (by decide) : Quick.Tail 64 336 182 1)
    (by decide) (by decide) (by decide +kernel))

theorem early_q5 : Prefix (v4.gridAt v4) e5 :=
  Quick.certify (columns64.shorten (by decide)) (by decide +kernel)

def col512 (i : ℕ) := Triangle.extra 72 i gf512
theorem col512_ok (i : ℕ) (h : 0 < i) : Column 512 i 2 (col512 i) :=
  gf512_ok.extra_ok gf512_len h

private def rows512 :=
  (Quick.extend 72 281 1 gf512.tail)

private theorem columns512 : Quick.Columns 512 72 rows512 :=
  ((Quick.source (k:=72) (K:=72) (rs:=gf512) (by decide) col512_ok).extend
    (Quick.witness (T:=71) (mn:=11927315) (zn:=8253883) (f:=40) (e:=32) (by decide) (by decide +kernel) (by decide) : Quick.Tail 512 72 281 1)
    (by decide) (by decide) (by decide +kernel))

theorem early_q8 : Prefix (v7.gridAt v7) left0 :=
  Quick.certify (columns512.shorten (by decide)) (by decide +kernel)

theorem early_q18 : Prefix (v17.gridAt v17) left1 :=
  Quick.certify (columns512.shorten (by decide)) (by decide +kernel)

theorem early_q25 : Prefix (v17.gridAt v24) right1 :=
  Quick.certify (columns512.shorten (by decide)) (by decide +kernel)

theorem early_q31 : Prefix (v30.gridAt v30) left2 :=
  Quick.certify (columns512.shorten (by decide)) (by decide +kernel)

def col540 (i : ℕ) := Triangle.extra 70 i gf540
theorem col540_ok (i : ℕ) (h : 0 < i) : Column 540 i 2 (col540 i) :=
  gf540_ok.extra_ok gf540_len h

private def rows540 :=
  (Quick.extend 70 286 1 (Quick.extend 70 252 2097152 gf540.tail))

private theorem columns540 : Quick.Columns 540 70 rows540 :=
  (((Quick.source (k:=70) (K:=70) (rs:=gf540) (by decide) col540_ok).extend
    (Quick.witness (T:=69) (mn:=9142330) (zn:=10356722) (f:=40) (e:=11) (by decide) (by decide +kernel) (by decide) : Quick.Tail 540 70 252 2097152)
    (by decide) (by decide) (by decide +kernel)).extend
    (Quick.witness (T:=69) (mn:=11437856) (zn:=8154478) (f:=40) (e:=32) (by decide) (by decide +kernel) (by decide) : Quick.Tail 540 70 286 1)
    (by decide) (by decide) (by decide +kernel))

theorem early_q35 : Prefix (v34.gridAt v34) left4 :=
  Quick.certify (columns540.shorten (by decide)) (by decide +kernel)

theorem early_q40 : Prefix (v39.gridAt v39) left5 :=
  Quick.certify (columns540.shorten (by decide)) (by decide +kernel)

theorem early_q46 : Prefix (v45.gridAt v45) left6 :=
  Quick.certify (columns540.shorten (by decide)) (by decide +kernel)

theorem late_q8 : left0.tree.validM left0.b (v7.gridAt v7) = true := by
  apply fork_ok <;> apply Bundle.sound <;> decide +kernel

theorem late_q18 : left1.tree.validM left1.b (v17.gridAt v17) = true := by
  apply fork_ok <;> apply Bundle.sound <;> decide +kernel

theorem late_q25 : right1.tree.validM right1.b (v17.gridAt v24) = true := by
  apply fork_ok <;> apply Bundle.sound <;> decide +kernel

theorem late_q31 : left2.tree.validM left2.b (v30.gridAt v30) = true := by
  apply fork_ok <;> apply Bundle.sound <;> decide +kernel

theorem late_q34 : e34.tree.validM e34.b (v33.gridAt v33) = true := Bundle.sound (by decide +kernel)

theorem late_q35 : left4.tree.validM left4.b (v34.gridAt v34) = true := by
  apply fork_ok <;> apply Bundle.sound <;> decide +kernel

theorem late_q39 : e39.tree.validM e39.b (v38.gridAt v38) = true := Bundle.sound (by decide +kernel)

theorem late_q40 : left5.tree.validM left5.b (v39.gridAt v39) = true := by
  apply fork_ok <;> apply Bundle.sound <;> decide +kernel

theorem late_q45 : e45.tree.validM e45.b (v44.gridAt v44) = true := Bundle.sound (by decide +kernel)

theorem late_q46 : left6.tree.validM left6.b (v45.gridAt v45) = true := by
  apply fork_ok <;> apply Bundle.sound <;> decide +kernel

/-- The outstanding prefixes and affine bounds of the 38 distinct joins. -/
theorem checks : Checks where
  q3 := early_q3
  q4 := early_q4
  q5 := early_q5
  q8 := ⟨early_q8, fun _ => late_q8⟩
  q13 := early_q13
  q14 := early_q14
  q15 := early_q15
  q18 := ⟨early_q18, fun _ => late_q18⟩
  q20 := early_q20
  q21 := early_q21
  q22 := early_q22
  q25 := ⟨early_q25, fun _ => late_q25⟩
  q26 := early_q26
  q27 := early_q27
  q28 := early_q28
  q31 := ⟨early_q31, fun _ => late_q31⟩
  q33 := early_q33
  q34 := late_q34
  q35 := ⟨early_q35, fun _ => late_q35⟩
  q37 := early_q37
  q38 := early_q38
  q39 := late_q39
  q40 := ⟨early_q40, fun _ => late_q40⟩
  q42 := early_q42
  q43 := early_q43
  q44 := early_q44
  q45 := late_q45
  q46 := ⟨early_q46, fun _ => late_q46⟩

end
end Next60.Cost.Fraction.Stopped

namespace Next60.Cost

theorem ht : ∀ i, i < 3 → HTList i := ht_of_checks Fraction.Stopped.checks
theorem fp : ∀ i, i < 3 → FPrice i := fp_of_checks Fraction.Stopped.checks

end Next60.Cost
