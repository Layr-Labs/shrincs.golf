import ShrincsGolfCandidate.Match.UnsentBounds60
import ShrincsGolfCandidate.Match.UnsentSignChecks
import ShrincsGolfCandidate.Match.UnsentKeyChecks

/-! ### Sparse top tree
The deep and shallow branches use separate envelopes. Both rates have the
same eighteen distinct internal shapes below the root. The root needs just
one match, so its tail uses ur without the offer tilt. -/
namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

def shapeTop0 := Shp.tip 5
def shapeTop1 := Shp.join 0 12 shapeTop0 shapeTop0
def shapeTop2 := Shp.join 0 114 shapeTop1 shapeTop1
def shapeTop3 := Shp.join 4 120 shapeTop2 shapeTop2
def shapeTop4 := Shp.join 4 158 shapeTop3 shapeTop3
def shapeTop5 := Shp.join 5 208 shapeTop4 shapeTop4
def shapeTop6 := Shp.join 5 546 shapeTop5 shapeTop5
def shapeTop7 := Shp.join 7 1501 shapeTop6 shapeTop6
def shapeTop8 := Shp.join 8 7260 shapeTop7 shapeTop7
def shapeTop9 := Shp.join 0 120 shapeTop1 shapeTop1
def shapeTop10 := Shp.join 4 158 shapeTop3 shapeTop9
def shapeTop11 := Shp.join 5 208 shapeTop4 shapeTop10
def shapeTop12 := Shp.join 5 546 shapeTop5 shapeTop11
def shapeTop13 := Shp.join 4 158 shapeTop9 shapeTop9
def shapeTop14 := Shp.join 5 208 shapeTop13 shapeTop13
def shapeTop15 := Shp.join 5 546 shapeTop14 shapeTop14
def shapeTop16 := Shp.join 7 1501 shapeTop12 shapeTop15
def shapeTop17 := Shp.join 7 1501 shapeTop15 shapeTop15
def shapeTop18 := Shp.join 8 7260 shapeTop16 shapeTop17

theorem shape3 : tr 3 = .join 19 1 shapeTop8 shapeTop18 := by rfl

def topStep (s : ℕ) := cond (Nat.blt s 2000) 1
  (cond (Nat.blt s 3000) 3 (cond (Nat.blt s 4500) 11 149))

theorem top_join {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ} {zn price : ℕ}
    (hz : 1 ≤ z) (hu : z * S ≤ zn)
    (bal : BalAt π res (.join 19 1 shapeTop8 shapeTop18))
    {A B : List ℕ} (a : Tb A) (d : Tb B) (la : 7260 < A.length) (ld : 7260 < B.length)
    (ba : Bd π res z shapeTop8 A) (bd : Bd π res z shapeTop18 B)
    {f g : ℕ → ℕ} (mf : Major 7260 A f) (mg : Major 7260 B g)
    (ok : sparseTest zn 14520 f g topStep (ur (2^19)) 1441 price = true) :
    Mo π res z (.join 19 1 shapeTop8 shapeTop18) 1 ≤ price / S := by
  refine (join_rhs hz a.1 d.1 la ld 19 1 1 shapeTop8 shapeTop18 bal.1 rfl (by decide) ba bd).trans ?_
  refine sparse_ok hz hu mf mg (by decide) (by decide) a.1 d.1 la ld
    (pr2_le 19 1 0) (pr2_anti 19 1) ?_ ok
  intro s _
  simpa only [Kadd] using ur_ok 19 s

/-! Top tree at the signing rate. -/

theorem troot0 : sparseTest 18446798701602677395 14520 signTop8face signTop18face topStep (ur (2^19)) 1441 topLimit = true := by decide +kernel

theorem signTop8_major : Major 7260 signTop8 signTop8face := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 2501
  · exact segment_ok signTop8mono1 i hi a
  by_cases b : i < 5001
  · exact segment_ok signTop8mono2501 i (by omega) b
  · exact segment_ok signTop8mono5001 i (by omega) he

theorem signTop18_major : Major 7260 signTop18 signTop18face := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 2501
  · exact segment_ok signTop18mono1 i hi a
  by_cases b : i < 5001
  · exact segment_ok signTop18mono2501 i (by omega) b
  · exact segment_ok signTop18mono5001 i (by omega) he

theorem signTop_bound {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ}
    (hz : 1 ≤ z) (hu : z * S ≤ (18446798701602677395 : ℕ))
    (bal : BalAt π res (.join 19 1 shapeTop8 shapeTop18)) :
    Mo π res z (.join 19 1 shapeTop8 shapeTop18) 1 ≤ topLimit / S := by
  have bal8 := bal.2.1
  have bal18 := bal.2.2
  have bal16 := bal18.2.1
  have bal17 := bal18.2.2
  have bal15 := bal17.2.1
  have bal12 := bal16.2.1
  have bal14 := bal15.2.1
  have bal13 := bal14.2.1
  have bal9 := bal13.2.1
  have bal5 := bal12.2.1
  have bal11 := bal12.2.2
  have bal4 := bal11.2.1
  have bal10 := bal11.2.2
  have bal3 := bal10.2.1
  have bal1 := bal9.2.1
  have bal7 := bal8.2.1
  have bal6 := bal7.2.1
  have bal2 := bal3.2.1

  have len : 5 < t0.length := by rw [t0,List.length_replicate]; decide
  have bd0 : Bd π res z shapeTop0 t0 := by
    intro j hj
    rw [shapeTop0, Mo_tip, t0_get j (le_trans hj (by decide)), div_self S_pos.ne']
  have v1 : Bounds 0 5 12 z signTop0 signTop0 signTop1 := zeroRow_ok hz hu t0_tb t0_tb (by decide) len len
  have bd1 := v1.join hz t0_tb t0_tb len len rfl rfl bal1 bd0 bd0
  have v2 : Bounds 0 12 114 z signTop1 signTop1 signTop2 := zeroRow_ok hz hu v1.1 v1.1 (by decide) v1.2.1 v1.2.1
  have bd2 := v2.join hz v1.1 v1.1 v1.2.1 v1.2.1 rfl rfl bal2 bd1 bd1
  have v3 : Bounds 4 114 120 z signTop2 signTop2 signTop3 := by
    refine curve_ok hz hu v2.1 v2.1 (by decide) v2.2.1 v2.2.1 signTop3h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop3cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop3cdf33 i (by omega) h33
    exact segment_ok signTop3cdf65 i (by omega) (by omega)
  have bd3 := v3.join hz v2.1 v2.1 v2.2.1 v2.2.1 rfl rfl bal3 bd2 bd2
  have v4 : Bounds 4 120 158 z signTop3 signTop3 signTop4 := by
    refine curve_ok hz hu v3.1 v3.1 (by decide) v3.2.1 v3.2.1 signTop4h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop4cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop4cdf33 i (by omega) h33
    exact segment_ok signTop4cdf65 i (by omega) (by omega)
  have bd4 := v4.join hz v3.1 v3.1 v3.2.1 v3.2.1 rfl rfl bal4 bd3 bd3
  have v5 : Bounds 5 158 208 z signTop4 signTop4 signTop5 := by
    refine curve_ok hz hu v4.1 v4.1 (by decide) v4.2.1 v4.2.1 signTop5h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop5cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop5cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop5cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop5cdf97 i (by omega) h97
    exact segment_ok signTop5cdf129 i (by omega) (by omega)
  have bd5 := v5.join hz v4.1 v4.1 v4.2.1 v4.2.1 rfl rfl bal5 bd4 bd4
  have v6 : Bounds 5 208 546 z signTop5 signTop5 signTop6 := by
    refine curve_ok hz hu v5.1 v5.1 (by decide) v5.2.1 v5.2.1 signTop6h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop6cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop6cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop6cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop6cdf97 i (by omega) h97
    exact segment_ok signTop6cdf129 i (by omega) (by omega)
  have bd6 := v6.join hz v5.1 v5.1 v5.2.1 v5.2.1 rfl rfl bal6 bd5 bd5
  have v7 : Bounds 7 546 1501 z signTop6 signTop6 signTop7 := by
    refine curve_ok hz hu v6.1 v6.1 (by decide) v6.2.1 v6.2.1 signTop7h_ok ?_
    intro i hi he
    exact segment_ok signTop7cdf1 i (by omega) (by omega)
  have bd7 := v7.join hz v6.1 v6.1 v6.2.1 v6.2.1 rfl rfl bal7 bd6 bd6
  have v8 : Bounds 8 1501 7260 z signTop7 signTop7 signTop8 := by
    refine curve_ok hz hu v7.1 v7.1 (by decide) v7.2.1 v7.2.1 signTop8h_ok ?_
    intro i hi he
    exact segment_ok signTop8cdf1 i (by omega) (by omega)
  have bd8 := v8.join hz v7.1 v7.1 v7.2.1 v7.2.1 rfl rfl bal8 bd7 bd7
  have v9 : Bounds 0 12 120 z signTop1 signTop1 signTop9 := zeroRow_ok hz hu v1.1 v1.1 (by decide) v1.2.1 v1.2.1
  have bd9 := v9.join hz v1.1 v1.1 v1.2.1 v1.2.1 rfl rfl bal9 bd1 bd1
  have v10 : Bounds 4 120 158 z signTop3 signTop9 signTop10 := by
    refine curve_ok hz hu v3.1 v9.1 (by decide) v3.2.1 v9.2.1 signTop10h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop10cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop10cdf33 i (by omega) h33
    exact segment_ok signTop10cdf65 i (by omega) (by omega)
  have bd10 := v10.join hz v3.1 v9.1 v3.2.1 v9.2.1 rfl rfl bal10 bd3 bd9
  have v11 : Bounds 5 158 208 z signTop4 signTop10 signTop11 := by
    refine curve_ok hz hu v4.1 v10.1 (by decide) v4.2.1 v10.2.1 signTop11h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop11cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop11cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop11cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop11cdf97 i (by omega) h97
    exact segment_ok signTop11cdf129 i (by omega) (by omega)
  have bd11 := v11.join hz v4.1 v10.1 v4.2.1 v10.2.1 rfl rfl bal11 bd4 bd10
  have v12 : Bounds 5 208 546 z signTop5 signTop11 signTop12 := by
    refine curve_ok hz hu v5.1 v11.1 (by decide) v5.2.1 v11.2.1 signTop12h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop12cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop12cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop12cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop12cdf97 i (by omega) h97
    exact segment_ok signTop12cdf129 i (by omega) (by omega)
  have bd12 := v12.join hz v5.1 v11.1 v5.2.1 v11.2.1 rfl rfl bal12 bd5 bd11
  have v13 : Bounds 4 120 158 z signTop9 signTop9 signTop13 := by
    refine curve_ok hz hu v9.1 v9.1 (by decide) v9.2.1 v9.2.1 signTop13h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop13cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop13cdf33 i (by omega) h33
    exact segment_ok signTop13cdf65 i (by omega) (by omega)
  have bd13 := v13.join hz v9.1 v9.1 v9.2.1 v9.2.1 rfl rfl bal13 bd9 bd9
  have v14 : Bounds 5 158 208 z signTop13 signTop13 signTop14 := by
    refine curve_ok hz hu v13.1 v13.1 (by decide) v13.2.1 v13.2.1 signTop14h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop14cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop14cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop14cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop14cdf97 i (by omega) h97
    exact segment_ok signTop14cdf129 i (by omega) (by omega)
  have bd14 := v14.join hz v13.1 v13.1 v13.2.1 v13.2.1 rfl rfl bal14 bd13 bd13
  have v15 : Bounds 5 208 546 z signTop14 signTop14 signTop15 := by
    refine curve_ok hz hu v14.1 v14.1 (by decide) v14.2.1 v14.2.1 signTop15h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok signTop15cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok signTop15cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok signTop15cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok signTop15cdf97 i (by omega) h97
    exact segment_ok signTop15cdf129 i (by omega) (by omega)
  have bd15 := v15.join hz v14.1 v14.1 v14.2.1 v14.2.1 rfl rfl bal15 bd14 bd14
  have v16 : Bounds 7 546 1501 z signTop12 signTop15 signTop16 := by
    refine curve_ok hz hu v12.1 v15.1 (by decide) v12.2.1 v15.2.1 signTop16h_ok ?_
    intro i hi he
    exact segment_ok signTop16cdf1 i (by omega) (by omega)
  have bd16 := v16.join hz v12.1 v15.1 v12.2.1 v15.2.1 rfl rfl bal16 bd12 bd15
  have v17 : Bounds 7 546 1501 z signTop15 signTop15 signTop17 := by
    refine curve_ok hz hu v15.1 v15.1 (by decide) v15.2.1 v15.2.1 signTop17h_ok ?_
    intro i hi he
    exact segment_ok signTop17cdf1 i (by omega) (by omega)
  have bd17 := v17.join hz v15.1 v15.1 v15.2.1 v15.2.1 rfl rfl bal17 bd15 bd15
  have v18 : Bounds 8 1501 7260 z signTop16 signTop17 signTop18 := by
    refine curve_ok hz hu v16.1 v17.1 (by decide) v16.2.1 v17.2.1 signTop18h_ok ?_
    intro i hi he
    exact segment_ok signTop18cdf1 i (by omega) (by omega)
  have bd18 := v18.join hz v16.1 v17.1 v16.2.1 v17.2.1 rfl rfl bal18 bd16 bd17
  exact top_join hz hu bal v8.1 v18.1 v8.2.1 v18.2.1 bd8 bd18
    signTop8_major signTop18_major troot0

/-! Top tree at the key generation rate. -/

theorem troot1 : sparseTest 18447261662779191468 14520 keyTop8face keyTop18face topStep (ur (2^19)) 1441 keyLimit = true := by decide +kernel

theorem keyTop8_major : Major 7260 keyTop8 keyTop8face := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 2501
  · exact segment_ok keyTop8mono1 i hi a
  by_cases b : i < 5001
  · exact segment_ok keyTop8mono2501 i (by omega) b
  · exact segment_ok keyTop8mono5001 i (by omega) he

theorem keyTop18_major : Major 7260 keyTop18 keyTop18face := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 2501
  · exact segment_ok keyTop18mono1 i hi a
  by_cases b : i < 5001
  · exact segment_ok keyTop18mono2501 i (by omega) b
  · exact segment_ok keyTop18mono5001 i (by omega) he

theorem keyTop_bound {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ}
    (hz : 1 ≤ z) (hu : z * S ≤ (18447261662779191468 : ℕ))
    (bal : BalAt π res (.join 19 1 shapeTop8 shapeTop18)) :
    Mo π res z (.join 19 1 shapeTop8 shapeTop18) 1 ≤ keyLimit / S := by
  have bal8 := bal.2.1
  have bal18 := bal.2.2
  have bal16 := bal18.2.1
  have bal17 := bal18.2.2
  have bal15 := bal17.2.1
  have bal12 := bal16.2.1
  have bal14 := bal15.2.1
  have bal13 := bal14.2.1
  have bal9 := bal13.2.1
  have bal5 := bal12.2.1
  have bal11 := bal12.2.2
  have bal4 := bal11.2.1
  have bal10 := bal11.2.2
  have bal3 := bal10.2.1
  have bal1 := bal9.2.1
  have bal7 := bal8.2.1
  have bal6 := bal7.2.1
  have bal2 := bal3.2.1

  have len : 5 < t0.length := by rw [t0,List.length_replicate]; decide
  have bd0 : Bd π res z shapeTop0 t0 := by
    intro j hj
    rw [shapeTop0, Mo_tip, t0_get j (le_trans hj (by decide)), div_self S_pos.ne']
  have v1 : Bounds 0 5 12 z keyTop0 keyTop0 keyTop1 := zeroRow_ok hz hu t0_tb t0_tb (by decide) len len
  have bd1 := v1.join hz t0_tb t0_tb len len rfl rfl bal1 bd0 bd0
  have v2 : Bounds 0 12 114 z keyTop1 keyTop1 keyTop2 := zeroRow_ok hz hu v1.1 v1.1 (by decide) v1.2.1 v1.2.1
  have bd2 := v2.join hz v1.1 v1.1 v1.2.1 v1.2.1 rfl rfl bal2 bd1 bd1
  have v3 : Bounds 4 114 120 z keyTop2 keyTop2 keyTop3 := by
    refine curve_ok hz hu v2.1 v2.1 (by decide) v2.2.1 v2.2.1 keyTop3h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop3cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop3cdf33 i (by omega) h33
    exact segment_ok keyTop3cdf65 i (by omega) (by omega)
  have bd3 := v3.join hz v2.1 v2.1 v2.2.1 v2.2.1 rfl rfl bal3 bd2 bd2
  have v4 : Bounds 4 120 158 z keyTop3 keyTop3 keyTop4 := by
    refine curve_ok hz hu v3.1 v3.1 (by decide) v3.2.1 v3.2.1 keyTop4h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop4cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop4cdf33 i (by omega) h33
    exact segment_ok keyTop4cdf65 i (by omega) (by omega)
  have bd4 := v4.join hz v3.1 v3.1 v3.2.1 v3.2.1 rfl rfl bal4 bd3 bd3
  have v5 : Bounds 5 158 208 z keyTop4 keyTop4 keyTop5 := by
    refine curve_ok hz hu v4.1 v4.1 (by decide) v4.2.1 v4.2.1 keyTop5h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop5cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop5cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop5cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop5cdf97 i (by omega) h97
    exact segment_ok keyTop5cdf129 i (by omega) (by omega)
  have bd5 := v5.join hz v4.1 v4.1 v4.2.1 v4.2.1 rfl rfl bal5 bd4 bd4
  have v6 : Bounds 5 208 546 z keyTop5 keyTop5 keyTop6 := by
    refine curve_ok hz hu v5.1 v5.1 (by decide) v5.2.1 v5.2.1 keyTop6h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop6cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop6cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop6cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop6cdf97 i (by omega) h97
    exact segment_ok keyTop6cdf129 i (by omega) (by omega)
  have bd6 := v6.join hz v5.1 v5.1 v5.2.1 v5.2.1 rfl rfl bal6 bd5 bd5
  have v7 : Bounds 7 546 1501 z keyTop6 keyTop6 keyTop7 := by
    refine curve_ok hz hu v6.1 v6.1 (by decide) v6.2.1 v6.2.1 keyTop7h_ok ?_
    intro i hi he
    exact segment_ok keyTop7cdf1 i (by omega) (by omega)
  have bd7 := v7.join hz v6.1 v6.1 v6.2.1 v6.2.1 rfl rfl bal7 bd6 bd6
  have v8 : Bounds 8 1501 7260 z keyTop7 keyTop7 keyTop8 := by
    refine curve_ok hz hu v7.1 v7.1 (by decide) v7.2.1 v7.2.1 keyTop8h_ok ?_
    intro i hi he
    exact segment_ok keyTop8cdf1 i (by omega) (by omega)
  have bd8 := v8.join hz v7.1 v7.1 v7.2.1 v7.2.1 rfl rfl bal8 bd7 bd7
  have v9 : Bounds 0 12 120 z keyTop1 keyTop1 keyTop9 := zeroRow_ok hz hu v1.1 v1.1 (by decide) v1.2.1 v1.2.1
  have bd9 := v9.join hz v1.1 v1.1 v1.2.1 v1.2.1 rfl rfl bal9 bd1 bd1
  have v10 : Bounds 4 120 158 z keyTop3 keyTop9 keyTop10 := by
    refine curve_ok hz hu v3.1 v9.1 (by decide) v3.2.1 v9.2.1 keyTop10h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop10cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop10cdf33 i (by omega) h33
    exact segment_ok keyTop10cdf65 i (by omega) (by omega)
  have bd10 := v10.join hz v3.1 v9.1 v3.2.1 v9.2.1 rfl rfl bal10 bd3 bd9
  have v11 : Bounds 5 158 208 z keyTop4 keyTop10 keyTop11 := by
    refine curve_ok hz hu v4.1 v10.1 (by decide) v4.2.1 v10.2.1 keyTop11h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop11cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop11cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop11cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop11cdf97 i (by omega) h97
    exact segment_ok keyTop11cdf129 i (by omega) (by omega)
  have bd11 := v11.join hz v4.1 v10.1 v4.2.1 v10.2.1 rfl rfl bal11 bd4 bd10
  have v12 : Bounds 5 208 546 z keyTop5 keyTop11 keyTop12 := by
    refine curve_ok hz hu v5.1 v11.1 (by decide) v5.2.1 v11.2.1 keyTop12h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop12cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop12cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop12cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop12cdf97 i (by omega) h97
    exact segment_ok keyTop12cdf129 i (by omega) (by omega)
  have bd12 := v12.join hz v5.1 v11.1 v5.2.1 v11.2.1 rfl rfl bal12 bd5 bd11
  have v13 : Bounds 4 120 158 z keyTop9 keyTop9 keyTop13 := by
    refine curve_ok hz hu v9.1 v9.1 (by decide) v9.2.1 v9.2.1 keyTop13h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop13cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop13cdf33 i (by omega) h33
    exact segment_ok keyTop13cdf65 i (by omega) (by omega)
  have bd13 := v13.join hz v9.1 v9.1 v9.2.1 v9.2.1 rfl rfl bal13 bd9 bd9
  have v14 : Bounds 5 158 208 z keyTop13 keyTop13 keyTop14 := by
    refine curve_ok hz hu v13.1 v13.1 (by decide) v13.2.1 v13.2.1 keyTop14h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop14cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop14cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop14cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop14cdf97 i (by omega) h97
    exact segment_ok keyTop14cdf129 i (by omega) (by omega)
  have bd14 := v14.join hz v13.1 v13.1 v13.2.1 v13.2.1 rfl rfl bal14 bd13 bd13
  have v15 : Bounds 5 208 546 z keyTop14 keyTop14 keyTop15 := by
    refine curve_ok hz hu v14.1 v14.1 (by decide) v14.2.1 v14.2.1 keyTop15h_ok ?_
    intro i hi he
    by_cases h1 : i < 33
    · exact segment_ok keyTop15cdf1 i (by omega) h1
    by_cases h33 : i < 65
    · exact segment_ok keyTop15cdf33 i (by omega) h33
    by_cases h65 : i < 97
    · exact segment_ok keyTop15cdf65 i (by omega) h65
    by_cases h97 : i < 129
    · exact segment_ok keyTop15cdf97 i (by omega) h97
    exact segment_ok keyTop15cdf129 i (by omega) (by omega)
  have bd15 := v15.join hz v14.1 v14.1 v14.2.1 v14.2.1 rfl rfl bal15 bd14 bd14
  have v16 : Bounds 7 546 1501 z keyTop12 keyTop15 keyTop16 := by
    refine curve_ok hz hu v12.1 v15.1 (by decide) v12.2.1 v15.2.1 keyTop16h_ok ?_
    intro i hi he
    exact segment_ok keyTop16cdf1 i (by omega) (by omega)
  have bd16 := v16.join hz v12.1 v15.1 v12.2.1 v15.2.1 rfl rfl bal16 bd12 bd15
  have v17 : Bounds 7 546 1501 z keyTop15 keyTop15 keyTop17 := by
    refine curve_ok hz hu v15.1 v15.1 (by decide) v15.2.1 v15.2.1 keyTop17h_ok ?_
    intro i hi he
    exact segment_ok keyTop17cdf1 i (by omega) (by omega)
  have bd17 := v17.join hz v15.1 v15.1 v15.2.1 v15.2.1 rfl rfl bal17 bd15 bd15
  have v18 : Bounds 8 1501 7260 z keyTop16 keyTop17 keyTop18 := by
    refine curve_ok hz hu v16.1 v17.1 (by decide) v16.2.1 v17.2.1 keyTop18h_ok ?_
    intro i hi he
    exact segment_ok keyTop18cdf1 i (by omega) (by omega)
  have bd18 := v18.join hz v16.1 v17.1 v16.2.1 v17.2.1 rfl rfl bal18 bd16 bd17
  exact top_join hz hu bal v8.1 v18.1 v8.2.1 v18.2.1 bd8 bd18
    keyTop8_major keyTop18_major troot1

end
end Next60.Cost.Fraction
