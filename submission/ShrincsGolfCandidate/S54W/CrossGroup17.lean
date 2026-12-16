-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.SynGroup17
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Local11
open P512G P512S Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)
noncomputable section
def unit16 {Z : Type} [Fintype Z] [DecidableEq Z] (dg : Rank → ℕ → ℕ) (M : Finset Z) (l : Lf) (r : Z → Lf) :=
  (c1 dg M l r : ℚ) / (Fintype.card Rank : ℚ) ^ (M.card+1)
variable (dg : Rank → ℕ → ℕ)
def KW16 (q : ℕ) (y z : ℚ) (K : Tb3) : Prop := ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16) (x : ℕ),
  Fintype.card Z ≤ q → x ≤ Fintype.card Z → (umean (Z → L16) fun r => if hs univ {l} r = x then
    unit16 dg M l r * (y ^ hs univ {l + 8} r * z ^ (Fintype.card Z - x - hs univ {l + 8} r)) else 0) ≤ K M.card (Fintype.card Z - M.card) x
/-- One target; weight `kh` at `l + 8` and `m + 8`, `kb` at `m`. -/
def KP16 (q : ℕ) (kh kb : ℚ) (K : L16 → Tb3) : Prop := ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (M : Finset Z) (l m : L16) (x : ℕ), m ≠ l → m ≠ l + 8 →
  Fintype.card Z ≤ q → x ≤ Fintype.card Z → (umean (Z → L16) fun r => if hs univ {l} r = x then
    unit16 dg M l r * (kh ^ (hs univ {l + 8} r + hs univ {m + 8} r) * kb ^ hs univ {m} r) else 0) ≤ K (dx l m) M.card (Fintype.card Z - M.card) x

variable {dg : Rank → ℕ → ℕ} {cp : List ℕ} {N : T4} {G : List (List (List ℕ))} {B : ℕ} {T : List (List ℕ)}
theorem kw16 (hc : CdOk dg cp N) (grid : grT N cp 1 = G) {y z : ℚ} {Y Z' : ℕ} (y0 : 0 ≤ y) (z0 : 0 ≤ z) (hy : y ≤ Y / 1024) (hz : z ≤ Z' / 1024) (ck : chO 8 29 28 512 1 B P64 Q40 (wY Y Z') G T = true) : KW16 dg 28 y z (t3 8 T) := fun Z _ _ M l x hq hx => by
  rw [← card0] at ck
  have := fin1 hc (tg1 hc) grid (by norm_num) (by rw [pow_one]) (by norm_num) (by norm_num) Q40_pos ck M hq (fun _ => by omega) hx (sg_aut id (fun _ _ => rfl) l) (o8 l y z) (o8_nonneg l y0 z0)
    (o8_le hy hz) (fun r => unit16 dg M l r) fun r => by rw [s1_0]; exact le_rfl
  rw [s1_0] at this
  refine Eq.trans_le ?_ this
  congr 1; funext r
  split_ifs with c
  · rw [o8_prod, c]
  · rfl

theorem kp16 (hc : CdOk dg cp N) (grid : grT N cp 1 = G) {κ k : ℚ} {Y K : ℕ} (κ0 : 0 ≤ κ) (k0 : 0 ≤ k) (hy : κ ≤ Y / 1024) (hk : k ≤ K / 1024) {TT : Lf → List (List ℕ)} (ck : ∀ e, e ≠ 0 → e ≠ 8 → chO 8 29 28 512 1 B P64 Q40 (wX (rA e).val Y K) G (TT (rA e)) = true) :
    KP16 dg 28 κ k (fun e => t3 8 (TT (rA e))) := fun Z _ _ M l m x h1 h2 hq hx => by
  have ck := ck (dx l m) (fun h => h1 ((dxc l m).2.2.2.1.mp h)) (fun h => h2 ((dxc l m).2.2.2.2.mp h))
  rw [← card0] at ck
  have := fin1 hc (tg1 hc) grid (by norm_num) (by rw [pow_one]) (by norm_num) (by norm_num) Q40_pos ck M hq (fun _ => by omega) hx (sA_aut (dx l m) l) (oX l m κ k) (oX_nonneg l m κ0 k0)
    (oX_le h1 h2 hy hk) (fun r => unit16 dg M l r) fun r => by rw [sA_0]; exact le_rfl
  rw [sA_0] at this
  simp only [oX_prod] at this; exact this

clit wuH4 := gnO 8 29 28 512 1 Head1.wide P64 Q40 (wX 4 1229 3994) Head1.local1
theorem wideH4eq : P512K.r3 wuH4 = Wide.KHr4 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit wuH2 := gnO 8 29 28 512 1 Head1.wide P64 Q40 (wX 2 1229 3994) Head1.local1
theorem wideH2eq : P512K.r3 wuH2 = Wide.KHr2 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit wuH1 := gnO 8 29 28 512 1 Head1.wide P64 Q40 (wX 1 1229 3994) Head1.local1
theorem wideH1eq : P512K.r3 wuH1 = Wide.KHr1 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit wuH12 := gnO 8 29 28 512 1 Head1.wide P64 Q40 (wX 12 1229 3994) Head1.local1
theorem wideH12eq : P512K.r3 wuH12 = Wide.KHr12 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit wuH10 := gnO 8 29 28 512 1 Head1.wide P64 Q40 (wX 10 1229 3994) Head1.local1
theorem wideH10eq : P512K.r3 wuH10 = Wide.KHr10 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit wuH9 := gnO 8 29 28 512 1 Head1.wide P64 Q40 (wX 9 1229 3994) Head1.local1
theorem wideH9eq : P512K.r3 wuH9 = Wide.KHr9 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
noncomputable def SH16 : Lf → P512K.T2 := farBook13 (fun
  | 4 => Split.uH4
  | 2 => Split.uH2
  | 1 => Split.uH1
  | 12 => Split.uH12
  | 10 => Split.uH10
  | 9 => Split.uH9
  | _ => [])
def WH16 : Lf → P512K.T2 := farBook13 (fun
  | 4 => wuH4
  | 2 => wuH2
  | 1 => wuH1
  | 12 => wuH12
  | 10 => wuH10
  | 9 => wuH9
  | _ => [])
clit wuD4 := gnO 8 29 28 512 1 Head1.wide P64 Q40 (wX 4 1229 1229) Head1.local1
theorem wideD4eq : P512K.r3 wuD4 = Wide.KDr4 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit wuD2 := gnO 8 29 28 512 1 Head1.wide P64 Q40 (wX 2 1229 1229) Head1.local1
theorem wideD2eq : P512K.r3 wuD2 = Wide.KDr2 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
clit wuD1 := gnO 8 29 28 512 1 Head1.wide P64 Q40 (wX 1 1229 1229) Head1.local1
theorem wideD1eq : P512K.r3 wuD1 = Wide.KDr1 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
def wuD12 := wuD4
theorem wideD12eq : P512K.r3 wuD12 = Wide.KDr12 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
def wuD10 := wuD2
theorem wideD10eq : P512K.r3 wuD10 = Wide.KDr10 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
def wuD9 := wuD1
theorem wideD9eq : P512K.r3 wuD9 = Wide.KDr9 := eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ (by decide +kernel)
noncomputable def SD16 : Lf → P512K.T2 := farBook13 (fun
  | 4 => Split.uD4
  | 2 => Split.uD2
  | 1 => Split.uD1
  | 12 => Split.uD12
  | 10 => Split.uD10
  | 9 => Split.uD9
  | _ => [])
def WD16 : Lf → P512K.T2 := farBook13 (fun
  | 4 => wuD4
  | 2 => wuD2
  | 1 => wuD1
  | 12 => wuD12
  | 10 => wuD10
  | 9 => wuD9
  | _ => [])
-- Swapping e and e+8 leaves both D weights at 1229. Check that the
-- stored D rows agree, then check the common D and both distinct H rows
-- against the same grid. The three grids are handled independently.
private noncomputable def hdCell (B : ℕ) (g : List (List (List ℕ))) (T : Lf → P512K.T2)
    (k : ℕ) (e : Lf) :=
  chO 8 29 28 512 1 B P64 Q40 (wX e.val 1229 k) g (T e)

private noncomputable def hdPair (B : ℕ) (g : List (List (List ℕ))) (H D : Lf → P512K.T2)
    (i j : Lf) : Bool :=
  eqL Nat.beq (wX j.val 1229 1229) (wX i.val 1229 1229) &&
  eqL (eqL Nat.beq) (D j) (D i) &&
  fL3 g fun grid =>
    hdCell B grid H 3994 i && hdCell B grid H 3994 j && hdCell B grid D 1229 i

private theorem hdPair_ok {B : ℕ} {g : List (List (List ℕ))} {H D : Lf → P512K.T2}
    {i j : Lf} (h : hdPair B g H D i j = true) :
    (hdCell B g H 3994 i = true ∧ hdCell B g D 1229 i = true) ∧
    (hdCell B g H 3994 j = true ∧ hdCell B g D 1229 j = true) := by
  simp only [hdPair, fL3_eq, Bool.and_eq_true] at h
  obtain ⟨⟨hw, ht⟩, ⟨hi, hj⟩, hd⟩ := h
  refine ⟨⟨hi, hd⟩, hj, ?_⟩
  unfold hdCell
  rw [eqL_eq (fun _ _ => Nat.eq_of_beq_eq_true) _ _ hw,
      eqL_eq (eqL_eq fun _ _ => Nat.eq_of_beq_eq_true) _ _ ht]
  exact hd

private theorem hdRows {B : ℕ} {g : List (List (List ℕ))} {H D : Lf → P512K.T2}
    (h4 : hdPair B g H D 4 12 = true) (h2 : hdPair B g H D 2 10 = true)
    (h1 : hdPair B g H D 1 9 = true) (e : Lf) (h0 : e ≠ 0) (h8 : e ≠ 8) :
    hdCell B g H 3994 (rA e) = true ∧ hdCell B g D 1229 (rA e) = true := by
  rcases rA_cs e h0 h8 with h|h|h|h|h|h <;> rw [h]
  exacts [(hdPair_ok h4).1, (hdPair_ok h2).1, (hdPair_ok h1).1,
          (hdPair_ok h4).2, (hdPair_ok h2).2, (hdPair_ok h1).2]

private theorem rawHD (e : Lf) (h0 : e ≠ 0) (h8 : e ≠ 8) :
    hdCell Split.big Split.g0 SH16 3994 (rA e) = true ∧
    hdCell Split.big Split.g0 SD16 1229 (rA e) = true := by
  refine hdRows ?_ ?_ ?_ e h0 h8 <;> decide +kernel

private theorem synHD (e : Lf) (h0 : e ≠ 0) (h8 : e ≠ 8) :
    hdCell Split.big Split.g1 SH16 3994 (rA e) = true ∧
    hdCell Split.big Split.g1 SD16 1229 (rA e) = true := by
  refine hdRows ?_ ?_ ?_ e h0 h8 <;> decide +kernel

private theorem wideHD (e : Lf) (h0 : e ≠ 0) (h8 : e ≠ 8) :
    hdCell Head1.wide Head1.local1 WH16 3994 (rA e) = true ∧
    hdCell Head1.wide Head1.local1 WD16 1229 (rA e) = true := by
  refine hdRows ?_ ?_ ?_ e h0 h8 <;> decide +kernel

theorem rawH16 : KP16 (digits15 16 false) 28 (1229/1024) (3994/1024)
    (fun e => t3 8 (SH16 (rA e))) := by
  refine kp16 (B := Split.big) (Y := 1229) (K := 3994) (TT := SH16)
    cdRaw Split.grid0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro e h0 h8
  exact (rawHD e h0 h8).1
theorem synH16 : KP16 (digits15 16 true) 28 (1229/1024) (3994/1024)
    (fun e => t3 8 (SH16 (rA e))) := by
  refine kp16 (B := Split.big) (Y := 1229) (K := 3994) (TT := SH16)
    cdSynth Split.grid1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro e h0 h8
  exact (synHD e h0 h8).1
theorem wideH16 : KP16 (digits15 32 false) 28 (1229/1024) (3994/1024)
    (fun e => t3 8 (WH16 (rA e))) := by
  refine kp16 (B := Head1.wide) (Y := 1229) (K := 3994) (TT := WH16)
    cd1 Head1.grid1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro e h0 h8
  exact (wideHD e h0 h8).1
theorem rawD16 : KP16 (digits15 16 false) 28 (1229/1024) (1229/1024)
    (fun e => t3 8 (SD16 (rA e))) := by
  refine kp16 (B := Split.big) (Y := 1229) (K := 1229) (TT := SD16)
    cdRaw Split.grid0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro e h0 h8
  exact (rawHD e h0 h8).2
theorem synD16 : KP16 (digits15 16 true) 28 (1229/1024) (1229/1024)
    (fun e => t3 8 (SD16 (rA e))) := by
  refine kp16 (B := Split.big) (Y := 1229) (K := 1229) (TT := SD16)
    cdSynth Split.grid1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro e h0 h8
  exact (synHD e h0 h8).2
theorem wideD16 : KP16 (digits15 32 false) 28 (1229/1024) (1229/1024)
    (fun e => t3 8 (WD16 (rA e))) := by
  refine kp16 (B := Head1.wide) (Y := 1229) (K := 1229) (TT := WD16)
    cd1 Head1.grid1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro e h0 h8
  exact (wideHD e h0 h8).2
theorem rawW0weight {y z : ℚ} (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (hy : y ≤ 1292/1024) (hz : z ≤ 1024/1024) : KW16 (digits15 16 false) 28 y z (t3 8 Split.uW0) :=
  kw16 cdRaw Split.grid0 y0 z0 (by norm_num at hy ⊢; exact hy) (by norm_num at hz ⊢; exact hz) Split.uW0k0
theorem synW0weight {y z : ℚ} (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (hy : y ≤ 1292/1024) (hz : z ≤ 1024/1024) : KW16 (digits15 16 true) 28 y z (t3 8 Split.uW0) :=
  kw16 cdSynth Split.grid1 y0 z0 (by norm_num at hy ⊢; exact hy) (by norm_num at hz ⊢; exact hz) Split.uW0k1
theorem wideW0weight {y z : ℚ} (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (hy : y ≤ 1292/1024) (hz : z ≤ 1024/1024) : KW16 (digits15 32 false) 28 y z (t3 8 Head1.uW0) :=
  kw16 cd1 Head1.grid1 y0 z0 (by norm_num at hy ⊢; exact hy) (by norm_num at hz ⊢; exact hz) Head1.uW0_ok
theorem rawB0weight {y z : ℚ} (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (hy : y ≤ 2640/1024) (hz : z ≤ 1058/1024) : KW16 (digits15 16 false) 28 y z (t3 8 Split.uB0) :=
  kw16 cdRaw Split.grid0 y0 z0 (by norm_num at hy ⊢; exact hy) (by norm_num at hz ⊢; exact hz) Split.uB0k0
theorem synB0weight {y z : ℚ} (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (hy : y ≤ 2640/1024) (hz : z ≤ 1058/1024) : KW16 (digits15 16 true) 28 y z (t3 8 Split.uB0) :=
  kw16 cdSynth Split.grid1 y0 z0 (by norm_num at hy ⊢; exact hy) (by norm_num at hz ⊢; exact hz) Split.uB0k1
theorem wideB0weight {y z : ℚ} (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (hy : y ≤ 2640/1024) (hz : z ≤ 1058/1024) : KW16 (digits15 32 false) 28 y z (t3 8 Head1.uB0) :=
  kw16 cd1 Head1.grid1 y0 z0 (by norm_num at hy ⊢; exact hy) (by norm_num at hz ⊢; exact hz) Head1.uB0_ok
theorem rawB1weight {y z : ℚ} (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (hy : y ≤ 3656/1024) (hz : z ≤ 1024/1024) : KW16 (digits15 16 false) 28 y z (t3 8 Split.uB1) :=
  kw16 cdRaw Split.grid0 y0 z0 (by norm_num at hy ⊢; exact hy) (by norm_num at hz ⊢; exact hz) Split.uB1k0
theorem synB1weight {y z : ℚ} (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (hy : y ≤ 3656/1024) (hz : z ≤ 1024/1024) : KW16 (digits15 16 true) 28 y z (t3 8 Split.uB1) :=
  kw16 cdSynth Split.grid1 y0 z0 (by norm_num at hy ⊢; exact hy) (by norm_num at hz ⊢; exact hz) Split.uB1k1
theorem wideB1weight {y z : ℚ} (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (hy : y ≤ 3656/1024) (hz : z ≤ 1024/1024) : KW16 (digits15 32 false) 28 y z (t3 8 Head1.uB1) :=
  kw16 cd1 Head1.grid1 y0 z0 (by norm_num at hy ⊢; exact hy) (by norm_num at hz ⊢; exact hz) Head1.uB1_ok
theorem rawF0weight {y z : ℚ} (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (hy : y ≤ 1409/1024) (hz : z ≤ 1058/1024) : KW16 (digits15 16 false) 28 y z (t3 8 Split.uF0) :=
  kw16 cdRaw Split.grid0 y0 z0 (by norm_num at hy ⊢; exact hy) (by norm_num at hz ⊢; exact hz) Split.uF0k0
theorem synF0weight {y z : ℚ} (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (hy : y ≤ 1409/1024) (hz : z ≤ 1058/1024) : KW16 (digits15 16 true) 28 y z (t3 8 Split.uF0) :=
  kw16 cdSynth Split.grid1 y0 z0 (by norm_num at hy ⊢; exact hy) (by norm_num at hz ⊢; exact hz) Split.uF0k1
theorem wideF0weight {y z : ℚ} (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (hy : y ≤ 1409/1024) (hz : z ≤ 1058/1024) : KW16 (digits15 32 false) 28 y z (t3 8 Head1.uF0) :=
  kw16 cd1 Head1.grid1 y0 z0 (by norm_num at hy ⊢; exact hy) (by norm_num at hz ⊢; exact hz) Head1.uF0_ok
theorem rawF1weight {y z : ℚ} (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (hy : y ≤ 1409/1024) (hz : z ≤ 1024/1024) : KW16 (digits15 16 false) 28 y z (t3 8 Split.uF1) :=
  kw16 cdRaw Split.grid0 y0 z0 (by norm_num at hy ⊢; exact hy) (by norm_num at hz ⊢; exact hz) Split.uF1k0
theorem synF1weight {y z : ℚ} (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (hy : y ≤ 1409/1024) (hz : z ≤ 1024/1024) : KW16 (digits15 16 true) 28 y z (t3 8 Split.uF1) :=
  kw16 cdSynth Split.grid1 y0 z0 (by norm_num at hy ⊢; exact hy) (by norm_num at hz ⊢; exact hz) Split.uF1k1
theorem wideF1weight {y z : ℚ} (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (hy : y ≤ 1409/1024) (hz : z ≤ 1024/1024) : KW16 (digits15 32 false) 28 y z (t3 8 Head1.uF1) :=
  kw16 cd1 Head1.grid1 y0 z0 (by norm_num at hy ⊢; exact hy) (by norm_num at hz ⊢; exact hz) Head1.uF1_ok
end
end Pair54.Local11
namespace Pair54.Local11
noncomputable section
set_option linter.unusedSectionVars false
open P512S Finset Function
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_sum)
variable {I : Type} [Fintype I] [DecidableEq I] {n U : ℕ}

def pr17 (U : ℕ) (s : Own1 n → Bool) (p : I → Own1 n) (t : Own1 n) (l : L16) (r : I → L16) :=
  unit16 (digits15 U (s t)) (own1 p t) l (fun i => r i.val)

theorem nn17 (s : Own1 n → Bool) (p : I → Own1 n) (t : Own1 n) (l : L16) (r : I → L16) :
    0 ≤ pr17 U s p t l r :=
  div_nonneg (by norm_cast; exact P512G.c1_nonneg _ _ _) (by positivity)
theorem dep17 (s : Own1 n → Bool) (p : I → Own1 n) (t : Own1 n) (l : L16) :
    Dep (c1G p t) (pr17 U s p t l) := by
  intro r r' f
  unfold pr17
  rw [funext (fun i : c1G p t => f i.val i.property)]

def cross17 (U : ℕ) (s : Own1 n → Bool) (Φ : (I → Owner) → Owner → Owner → ℚ)
    (p : I → Own1 n) (t t' : Own1 n) :=
  umean L16 fun l => ∑ m : L16, umean (I → L16) fun r =>
    pr17 U s p t l r * pr17 U s p t' m r * Φ (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 t' m)

theorem crossEq17 {q go g : ℕ} (d : Layout go g) (e : g * (go * 2) = U)
    (p : Fin q → Own1 (go * 2)) (t u : Own1 (go * 2)) (ne : t ≠ u) :
    upper15 d e false p t u =
      cross17 U (fun x => label (mark15 d e x)) (nextPair16 q) p t u := by
  unfold upper15 cost
  rw [switch]
  unfold cross17
  apply ShrincsGolfCandidate.CodeW.umean_congr
  intro l
  simp only [ShrincsGolfCandidate.CodeW.umean_sum, feeEq15, if_neg ne, Bool.false_eq_true, false_and, if_false]
  rfl

theorem prKW17 (s : Own1 n → Bool) {q : ℕ} {y z : ℚ} {K : Tb3} (hK : ∀ b, KW16 (digits15 U b) q y z K) (p : I → Own1 n) (t : Own1 n) (l : L16) (cq : (c1G p t).card ≤ q) {x : ℕ} (hx : x ≤ (c1G p t).card) :
    umean (I → L16) (fun r => if hs (c1G p t) {l} r = x then pr17 U s p t l r * (y ^ hs (c1G p t) {l + 8} r * z ^ ((c1G p t).card - hs (c1G p t) {l} r - hs (c1G p t) {l + 8} r)) else 0) ≤
      K (s1A p t) (s1B p t) x := by
  have := hK (s t) (c1G p t) (own1 p t) l x (by rw [cG]; exact cq) (by rw [cG]; exact hx)
  rw [← toG, card_own1, cG, cGB] at this
  refine le_trans (le_of_eq (umean_congr fun r => ?_)) this
  simp only [pr17, hs_in]
  split_ifs with h
  · rw [h]
  · rfl
theorem prKP17 (s : Own1 n → Bool) {q : ℕ} {kh kb : ℚ} {K : L16 → Tb3} (hK : ∀ b, KP16 (digits15 U b) q kh kb K) (p : I → Own1 n) (t : Own1 n) {l m : L16} (hm : m ∈ M14 l) (cq : (c1G p t).card ≤ q) {x : ℕ}
    (hx : x ≤ (c1G p t).card) : umean (I → L16) (fun r => if hs (c1G p t) {l} r = x then
      pr17 U s p t l r * (kh ^ (hs (c1G p t) {l + 8} r + hs (c1G p t) {m + 8} r) * kb ^ hs (c1G p t) {m} r) else 0) ≤ K (dx l m) (s1A p t) (s1B p t) x := by
  have := hK (s t) (c1G p t) (own1 p t) l m x (mem14 hm).1 (mem14 hm).2 (by rw [cG]; exact cq) (by rw [cG]; exact hx)
  rw [← toG, card_own1, cG, cGB] at this
  simpa only [pr17, hs_in] using this

theorem roundH17 (s : Own1 n → Bool) {q : ℕ} (hI : Fintype.card I = q) {E2 : ℕ → ℕ → ℚ} {e2 e1 kb kh : ℚ} {gs : List Fam} {Y P : Tab} {Φ : (I → Owner) → Owner → Owner → ℚ}
    (E20 : ∀ x y, x + y ≤ q → 0 ≤ E2 x y) (e20 : 0 ≤ e2) (e10 : 0 ≤ e1) (hgs : ∀ g ∈ gs, g.Ok q) (hb : YClo q kb Y) (hh : HClo q kh Y)
    (m2 : M2OK Φ fun a a' c H => E2 a a' * e2 ^ c * e1 ^ H) (m1 : M1OK q Φ (m1B gs)) (d : D0OK q Φ fun a b h a' b' h' _ => Y a b h * Y a' b' h')
    {K0 : Tb3} {KF : Fam → Tb3} {KH : L16 → Tb3} (hK0 : ∀ b, KW16 (digits15 U b) q e1 1 K0) (hKF : ∀ g ∈ gs, ∀ b, KW16 (digits15 U b) q g.be g.e0 (KF g)) (hKH : ∀ b, KP16 (digits15 U b) q kh kb KH) (hP : PrOK q (14 / 16) KH Y P)
    (p : I → Own1 n) (t t' : Own1 n) (ht : t.2.val % 4 = t'.2.val % 4) (hg : ¬ (t.1.val % 2 = t'.1.val % 2 ∧ t.2 = t'.2)) :
    cross17 U s Φ p t t' ≤ hV K0 E2 e2 e1 gs KF P (s1A p t) (s1B p t) (s1A p t') (s1B p t') ((c1L p t).card - (c1G p t).card - (c1G p t').card) (q - (c1L p t).card) := by
  have hne : t ≠ t' := fun e => hg (by rw [e]; exact ⟨rfl, rfl⟩)
  obtain ⟨Q, eL, eR, dR, eHc⟩ := partH hI p ht hg
  obtain ⟨_, _, eR', dR', _⟩ := partH hI p ht.symm fun e => hg ⟨e.1.symm, e.2.symm⟩
  rw [eHc] at eR' dR'
  have cO : (c1L p t)ᶜ.card = q - (c1L p t).card := by rw [card_compl, hI]
  have cL : (c1L p t).card ≤ q := hI ▸ card_le_univ _
  have g1 := card1G p t
  have g2 := card1G p t'
  have c := Q.card
  set G := c1G p t
  set G' := c1G p t'
  set H := c1Hc p t t'
  have cH : (c1L p t).card - G.card - G'.card = H.card := by omega
  rw [cH, ← cO]
  set O := (c1L p t)ᶜ with hO
  have cqG : G.card ≤ q := by omega
  have cqG' : G'.card ≤ q := by omega
  have q1 := nn17 (U := U) s p t
  have q2 := nn17 (U := U) s p t'
  have kb0 : 0 ≤ kb := zero_le_one.trans hb.k1
  have kh0 : 0 ≤ kh := zero_le_one.trans hh.k1
  -- next state of `t` and `t'`
  have S1 : ∀ l r, sB (fun i => nx1 (p i) (r i)) (nx1 t l) = hs G' {l} r + hs H {l} r := fun l r => by rw [(state1 p t l r).2.1, eR, hs_union dR]
  have S2 : ∀ l r, sB (fun i => nx1 (p i) (r i)) (nx1 t' l) = hs G {l} r + hs H {l} r := fun l r => by rw [(state1 p t' l r).2.1, eR', hs_union dR']
  have W : ∀ (P Q : Finset L16), Disjoint P Q → ∀ (S : Finset I) (x y z B : ℚ), ((P.card * x + Q.card * y + (16 - P.card - Q.card) * z) / 16) = B →
      umean (I → L16) (fun r => ∏ i ∈ S, w3 P Q x y z (r i)) = B ^ S.card := fun P Q h S x y z B hB => by
    simp_rw [w3_prod h]; rw [mean_w3 h, hB]
  unfold cross17
  refine (umean_mono fun l => ?_).trans_eq (umean_const L16 _)
  rw [← add_sum_erase _ _ (mem_univ l), sum15, ← add_assoc]
  unfold hV mg2
  rw [← g1, ← g2]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · -- same leaf
    let wH : (I → L16) → ℚ := fun r => ∏ i ∈ H, w3 {l} {l + 8} e2 e1 1 (r i)
    let wO : (I → L16) → ℚ := fun r => ∏ i ∈ O, w3 {l, l + 8} ∅ e1 1 1 (r i)
    have wp : ∀ r, 0 ≤ wH r * wO r := fun r => by
      simp only [wH, wO, w3_prod (d8 l), w3_prod (disjoint_empty_right _)]; positivity
    have X := expG Q.gg Q.go l l (c := fun r => pr17 U s p t l r * (e1 ^ hs G {l + 8} r * 1 ^ (G.card - hs G {l} r - hs G {l + 8} r)))
      (c' := fun r => pr17 U s p t' l r * (e1 ^ hs G' {l + 8} r * 1 ^ (G'.card - hs G' {l} r - hs G' {l + 8} r))) (R := fun r => wH r * wO r)
      (fun r r' e => by simp only [dep17 (U := U) s p t l r r' e, hs_dep G _ r r' e]) (fun r r' e => by simp only [dep17 (U := U) s p t' l r r' e, hs_dep G' _ r r' e])
      (fun r => by have := q2 l r; positivity) (fun r => by have := q1 l r; positivity) ((w_dep _ H).mul (w_dep _ O)) wp E20 (by omega)
      (fun x hx => prKW17 s hK0 p t l cqG hx) (fun x hx => prKW17 s hK0 p t' l cqG' hx)
    rw [indep (w_dep _ H) (w_dep _ O) Q.ho, W _ _ (d8 l) H e2 e1 1 ((14 + e2 + e1) / 16) (by simp; ring),
      W _ _ (disjoint_empty_right _) O e1 1 1 ((14 + 2 * e1) / 16) (by rw [card2 (p8 l).symm]; simp; ring), ← mul_assoc] at X
    refine le_trans (umean_mono fun r => ?_) X
    have := m2 (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 t' l) ((nx_low t t' l l).mpr ⟨ht, rfl⟩) (fun e => hg ((nx_eq t t' l l).mp e).1)
    obtain ⟨a1, _, a3, _⟩ := state1 p t l r
    obtain ⟨b1, _, _, _⟩ := state1 p t' l r
    have u2 := Q.all {l + 8} r
    rw [card_G, S1, a1, b1, a3, show hs G {l} r + (hs G' {l} r + hs H {l} r) - hs G {l} r - hs G' {l} r = hs H {l} r by omega] at this
    refine (mul_le_mul_of_nonneg_left this (mul_nonneg (q1 l r) (q2 l r))).trans_eq ?_
    simp only [wH, wO, w3_prod (d8 l), w3_prod (disjoint_empty_right _), one_pow, mul_one, hs_pair]
    rw [u2, show hs (c1L p t)ᶜ {l} r + (hs G {l + 8} r + hs G' {l + 8} r + (hs H {l + 8} r + hs O {l + 8} r)) =
      hs G {l + 8} r + hs G' {l + 8} r + hs H {l + 8} r + (hs O {l} r + hs O {l + 8} r) by rw [← hO]; omega, pow_add, pow_add, pow_add]
    ring
  · -- the leaf `l + 8`
    refine le_trans (umean_mono fun r => ?_) (mean_list gs (F := fun g r => pr17 U s p t l r * pr17 U s p t' (l + 8) r *
      (g.E (hs G {l} r) (hs G' {l + 8} r) * g.be ^ (hs G' {l} r + hs H {l} r + (hs G {l + 8} r + hs H {l + 8} r)) * g.e1 ^ (hs O {l} r + hs O {l + 8} r) *
        g.e0 ^ (q - (hs univ {l} r + hs univ {l + 8} r)))) fun g hgm => ?_)
    · have := m1 (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 t' (l + 8)) ((nx_last t t' l (l + 8)).mpr (by rw [p88]; simp))
        (fun e => p8 l ((nx_low t t' l (l + 8)).mp e).2.symm)
      obtain ⟨a1, _, _, a4⟩ := state1 p t l r
      obtain ⟨b1, _, _, _⟩ := state1 p t' (l + 8) r
      have u1 := Q.all {l} r
      have u2 := Q.all {l + 8} r
      rw [card_G, card_G, S1, S2, a1, b1, a4, show hs univ {l} r + hs univ {l + 8} r - (hs G {l} r + (hs G' {l} r + hs H {l} r)) -
        (hs G' {l + 8} r + (hs G {l + 8} r + hs H {l + 8} r)) = hs O {l} r + hs O {l + 8} r by omega] at this
      refine (mul_le_mul_of_nonneg_left this (mul_nonneg (q1 l r) (q2 (l + 8) r))).trans_eq ?_
      unfold m1B; rw [← List.sum_map_mul_left]
    · have ok := hgs g hgm
      have be0 := ok.be0
      have e10 := ok.e10
      have e00 := ok.e00
      let wH : (I → L16) → ℚ := fun r => ∏ i ∈ H, w3 {l, l + 8} ∅ g.be 1 g.e0 (r i)
      let wO : (I → L16) → ℚ := fun r => ∏ i ∈ O, w3 {l, l + 8} ∅ g.e1 1 g.e0 (r i)
      have wp : ∀ r, 0 ≤ wH r * wO r := fun r => by
        simp only [wH, wO, w3_prod (disjoint_empty_right _)]; positivity
      have X := expG Q.gg Q.go l (l + 8) (c := fun r => pr17 U s p t l r * (g.be ^ hs G {l + 8} r * g.e0 ^ (G.card - hs G {l} r - hs G {l + 8} r)))
        (c' := fun r => pr17 U s p t' (l + 8) r * (g.be ^ hs G' {l + 8 + 8} r * g.e0 ^ (G'.card - hs G' {l + 8} r - hs G' {l + 8 + 8} r))) (R := fun r => wH r * wO r)
        (fun r r' e => by simp only [dep17 (U := U) s p t l r r' e, hs_dep G _ r r' e]) (fun r r' e => by simp only [dep17 (U := U) s p t' (l + 8) r r' e, hs_dep G' _ r r' e])
        (fun r => by have := q2 (l + 8) r; positivity) (fun r => by have := q1 l r; positivity) ((w_dep _ H).mul (w_dep _ O)) wp ok.E0 (by omega)
        (fun x hx => prKW17 s (hKF g hgm) p t l cqG hx) (fun x hx => prKW17 s (hKF g hgm) p t' (l + 8) cqG' hx)
      rw [indep (w_dep _ H) (w_dep _ O) Q.ho, W _ _ (disjoint_empty_right _) H g.be 1 g.e0 ((14 * g.e0 + 2 * g.be) / 16) (by rw [card2 (p8 l).symm]; simp; ring),
        W _ _ (disjoint_empty_right _) O g.e1 1 g.e0 ((14 * g.e0 + 2 * g.e1) / 16) (by rw [card2 (p8 l).symm]; simp; ring), ← mul_assoc] at X
      refine le_trans (le_of_eq (umean_congr fun r => ?_)) X
      simp only [wH, wO, w3_prod (disjoint_empty_right _), hs_empty, pow_zero, mul_one, Nat.sub_zero, hs_pair, p88]
      have u1 := Q.all {l} r
      have u2 := Q.all {l + 8} r
      have b1 := hs_le G {l, l + 8} r
      have b2 := hs_le G' {l, l + 8} r
      have b3 := hs_le H {l, l + 8} r
      have b4 := hs_le O {l, l + 8} r
      rw [hs_pair] at b1 b2 b3 b4
      rw [show q - (hs univ {l} r + hs univ {l + 8} r) = (G.card - hs G {l} r - hs G {l + 8} r) + (G'.card - hs G' {l + 8} r - hs G' {l} r) +
        (H.card - (hs H {l} r + hs H {l + 8} r)) + (O.card - (hs O {l} r + hs O {l + 8} r)) by omega]
      simp only [pow_add]
      ring
  · -- 14 leaves
    obtain ⟨p0, p1⟩ := hP (s1A p t) (s1B p t) H.card (by omega)
    obtain ⟨p0', p1'⟩ := hP (s1A p t') (s1B p t') H.card (by omega)
    refine cs14 l (fun m hm => ?_) p0 p0' p1 p1'
    obtain ⟨h1, h2⟩ := mem14 hm
    rw [← g1, ← g2]
    have X := prodG Q.gg Q.go l m (c := fun r => pr17 U s p t l r * (kh ^ (hs G {l + 8} r + hs G {m + 8} r) * kb ^ hs G {m} r))
      (c' := fun r => pr17 U s p t' m r * (kh ^ (hs G' {m + 8} r + hs G' {l + 8} r) * kb ^ hs G' {l} r))
      (R := fun x z r => Zt Y H O l x r * Zt Y H O m z r)
      (fun r r' e => by simp only [dep17 (U := U) s p t l r r' e, hs_dep G _ r r' e]) (fun r r' e => by simp only [dep17 (U := U) s p t' m r r' e, hs_dep G' _ r r' e])
      (fun r => by have := q1 l r; positivity) (fun r => by have := q2 m r; positivity)
      (fun x z => by have := (Zt_dep Y H O l x).mul (Zt_dep Y H O m z); rwa [union_self] at this)
      (A := fun x => b16 (14 / 16) Y x H.card (q - s1A p t - s1B p t - H.card)) (A' := fun x => b16 (14 / 16) Y x H.card (q - s1A p t' - s1B p t' - H.card))
      (fun x hx => b16_nn (by norm_num) hb.nn (by omega)) (fun x hx => b16_nn (by norm_num) hb.nn (by omega))
      (fun x hx z hz => by
        refine (Zt_neg hb.toYOk h1 h2 (by omega) (by omega)).trans ?_
        rw [mean_Z0 Y Q.ho, mean_Z0 Y Q.ho]
        exact mul_le_mul (b16_mono (by norm_num) hb.toYOk (by omega) (by omega)) (b16_mono (by norm_num) hb.toYOk (by omega) (by omega))
          (b16_nn (by norm_num) hb.nn (by omega)) (b16_nn (by norm_num) hb.nn (by omega)))
      (fun x hx => prKP17 s hKH p t hm cqG hx) (fun x hx => prKP17 s hKH p t' ((sym14 l m).mp hm) cqG' hx)
    rw [dx_comm m l] at X
    refine le_trans (umean_mono fun r => ?_) X
    have := d (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 t' m) (fun e => by
      have := (nx_last t' t m l).mp e.symm
      simp only [mem_insert, mem_singleton] at this; tauto)
    obtain ⟨a1, _, a3, _⟩ := state1 p t l r
    obtain ⟨b1, _, b3, _⟩ := state1 p t' m r
    rw [eL] at b3
    simp only [a1, b1, a3, b3, S1, S2] at this
    -- one side
    have side : ∀ (G G' : Finset I), G.card + G'.card + H.card + O.card = q → (∀ P : Finset L16, hs univ P r = hs G P r + hs G' P r + (hs H P r + hs O P r)) → ∀ l : L16,
        0 ≤ Y (hs G {l} r) (hs G' {l} r + hs H {l} r) (hs O {l} r + hs univ {l + 8} r) ∧
        Y (hs G {l} r) (hs G' {l} r + hs H {l} r) (hs O {l} r + hs univ {l + 8} r) ≤
          kb ^ hs G' {l} r * kh ^ (hs G {l + 8} r + hs G' {l + 8} r) * Zt Y H O l (hs G {l} r) r := fun G G' c al l => by
      have b1 := hs_le G {l, l + 8} r
      have b2 := hs_le G' {l, l + 8} r
      have b3 := hs_le H {l, l + 8} r
      have b4 := hs_le O {l, l + 8} r
      rw [hs_pair] at b1 b2 b3 b4
      have u2 := al {l + 8}
      refine ⟨hb.nn _ _ _ (by omega), ?_⟩
      have := bh_add hb hh (x := hs G {l} r) (j := hs H {l} r) (k := hs H {l + 8} r + hs O {l, l + 8} r) (hs G' {l} r) (hs G {l + 8} r + hs G' {l + 8} r) (by rw [hs_pair]; omega)
      refine le_trans (le_of_eq ?_) this
      rw [hs_pair, u2]; congr 1 <;> omega
    obtain ⟨n1, v1⟩ := side G G' c (fun P => Q.all P r) l
    obtain ⟨n2, v2⟩ := side G' G (by omega) (fun P => by rw [Q.all P r, add_comm (hs G P r)]) m
    have := this.trans (mul_le_mul v1 v2 n2 (n1.trans v1))
    refine (mul_le_mul_of_nonneg_left this (mul_nonneg (q1 l r) (q2 m r))).trans_eq ?_
    simp only [pow_add]; ring
theorem roundD17 (s : Own1 n → Bool) {q : ℕ} (hI : Fintype.card I = q) {kh : ℚ} {gs : List Fam} {Y P : Tab} {Φ : (I → Owner) → Owner → Owner → ℚ}
    (hgs : ∀ g ∈ gs, g.Ok q) (hY : YOk q Y) (hh : HClo q kh Y) (m1 : M1OK q Φ (m1B gs)) (d : D0OK q Φ fun a b h a' b' h' _ => Y a b h * Y a' b' h')
    {KF : Fam → Tb3} {KD : L16 → Tb3} (hKF : ∀ g ∈ gs, ∀ b, KW16 (digits15 U b) q g.e1 g.e0 (KF g)) (hKD : ∀ b, KP16 (digits15 U b) q kh kh KD) (hP : PrOK q ((12 + 2 * kh) / 16) KD Y P)
    (p : I → Own1 n) (t t' : Own1 n) (ht : t.2.val % 4 ≠ t'.2.val % 4) :
    cross17 U s Φ p t t' ≤ dV gs KF P (s1A p t) (s1B p t) (s1H p t) (s1A p t') (s1B p t') (s1H p t') (q - (c1L p t).card - (c1L p t').card) := by
  have hne : t ≠ t' := fun e => ht (by rw [e])
  have dL : Disjoint (c1L p t) (c1L p t') := by
    rw [disjoint_left]; intro i; rw [m1L, m1L]; intro a b; exact ht (a.symm.trans b)
  have s1 := c1G_sub p t
  have s2 := c1G_sub p t'
  have g1 := card1G p t
  have g2 := card1G p t'
  have l1 := card1L p t
  have l2 := card1L p t'
  have cH : (c1L p t \ c1G p t).card = s1H p t := card_sdiff_of_subset s1
  have cH' : (c1L p t' \ c1G p t').card = s1H p t' := card_sdiff_of_subset s2
  let C := (c1L p t ∪ c1L p t')ᶜ
  have cC : C.card = q - (c1L p t).card - (c1L p t').card := by
    simp only [C]; rw [card_compl, hI, card_union_of_disjoint dL, Nat.sub_sub]
  have cq : (c1L p t).card + (c1L p t').card ≤ q := by rw [← card_union_of_disjoint dL, ← hI]; exact card_le_univ _
  have al : ∀ (P : Finset L16) r, hs univ P r = hs (c1G p t) P r + hs (c1L p t \ c1G p t) P r + (hs (c1G p t') P r + hs (c1L p t' \ c1G p t') P r) + hs C P r := fun P r => by
    rw [← compl_hs s1, ← compl_hs s2, ← hs_union dL, ← hs_union disjoint_compl_right, union_compl]
  have co : ∀ (P : Finset L16) r, hs (c1L p t)ᶜ P r = hs (c1G p t') P r + hs (c1L p t' \ c1G p t') P r + hs C P r := fun P r => by
    have a := compl_hs (subset_univ (c1L p t)) P r
    rw [← compl_eq_univ_sdiff, al, compl_hs s1 P r] at a; omega
  have co' : ∀ (P : Finset L16) r, hs (c1L p t')ᶜ P r = hs (c1G p t) P r + hs (c1L p t \ c1G p t) P r + hs C P r := fun P r => by
    have a := compl_hs (subset_univ (c1L p t')) P r
    rw [← compl_eq_univ_sdiff, al, compl_hs s2 P r] at a; omega
  have gg : Disjoint (c1G p t) (c1G p t') := disjoint_of_subset_left s1 (disjoint_of_subset_right s2 dL)
  have hh' : Disjoint (c1L p t \ c1G p t) (c1L p t' \ c1G p t') := disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset dL)
  have hC : Disjoint ((c1L p t \ c1G p t) ∪ (c1L p t' \ c1G p t')) C := by
    rw [disjoint_left]; intro i; simp only [C, mem_union, mem_sdiff, mem_compl]; tauto
  have go : Disjoint (c1G p t ∪ c1G p t') (((c1L p t \ c1G p t) ∪ (c1L p t' \ c1G p t')) ∪ C) := by
    have dl := disjoint_left.mp dL
    rw [disjoint_left]; intro i; have := @dl i; have := @s1 i; have := @s2 i
    simp only [C, mem_union, mem_sdiff, mem_compl]; tauto
  rw [← cC, ← cH, ← cH']
  have st := fun l r => state1 p t l r
  have st' := fun l r => state1 p t' l r
  have hdis : Disjoint (c1L p t \ c1G p t) C := disjoint_of_subset_left subset_union_left hC
  have hdis' : Disjoint (c1L p t' \ c1G p t') C := disjoint_of_subset_left subset_union_right hC
  unfold cross17
  refine (umean_mono fun l => ?_).trans_eq (umean_const L16 _)
  set G := c1G p t
  set G' := c1G p t'
  set H := c1L p t \ G
  set H' := c1L p t' \ G'
  have cqG : G.card ≤ q := by omega
  have cqG' : G'.card ≤ q := by omega
  have q1 := nn17 (U := U) s p t
  have q2 := nn17 (U := U) s p t'
  have kh0 : 0 ≤ kh := zero_le_one.trans hh.k1
  rw [← add_sum_erase _ _ (mem_univ l), sum15, ← add_assoc]
  unfold dV mg2
  rw [← g1, ← g2]
  refine add_le_add ?_ ?_
  · -- the leaves `l` and `l + 8`
    have W : ∀ (P Q : Finset L16), Disjoint P Q → ∀ (S : Finset I) (x y z B : ℚ), ((P.card * x + Q.card * y + (16 - P.card - Q.card) * z) / 16) = B →
        umean (I → L16) (fun r => ∏ i ∈ S, w3 P Q x y z (r i)) = B ^ S.card := fun P Q h S x y z B hB => by
      simp_rw [w3_prod h]; rw [mean_w3 h, hB]
    have two : ∀ m : L16, ({m, m + 8} : Finset L16) = {l, l + 8} → umean (I → L16) (fun r => pr17 U s p t l r * pr17 U s p t' m r * Φ (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 t' m)) ≤
        (gs.map fun g => (∑ x ∈ range (G.card + 1), ∑ z ∈ range (G'.card + 1), KF g (s1A p t) (s1B p t) x * KF g (s1A p t') (s1B p t') z * g.E x z) *
          ((14 * g.e0 + g.be + g.e1) / 16) ^ (H.card + H'.card) * ((14 * g.e0 + 2 * g.e1) / 16) ^ C.card).sum := fun m hm => by
      have sw : ∀ (S : Finset I) (r : I → L16), hs S {m} r + hs S {m + 8} r = hs S {l} r + hs S {l + 8} r := fun S r => by rw [← hs_pair, ← hs_pair, hm]
      refine le_trans (umean_mono fun r => ?_) (mean_list gs (F := fun g r => pr17 U s p t l r * pr17 U s p t' m r *
        (g.E (hs G {l} r) (hs G' {m} r) * g.be ^ (hs H {l} r + hs H' {m} r) * g.e1 ^ (hs G {l + 8} r + hs H {l + 8} r + (hs G' {m + 8} r + hs H' {m + 8} r) + hs C {l, l + 8} r) *
          g.e0 ^ (q - (hs univ {l} r + hs univ {l + 8} r)))) fun g hgm => ?_)
      · have := m1 (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 t' m) ((nx_last t t' l m).mpr (by rw [hm]; simp)) (fun e => ht ((nx_low t t' l m).mp e).1)
        obtain ⟨a1, a2, _, a4⟩ := st l r
        obtain ⟨b1, b2, _, _⟩ := st' m r
        have u1 := al {l} r
        have u2 := al {l + 8} r
        have w1 := sw G' r
        have w2 := sw H' r
        rw [card_G, card_G, a1, a2, b1, b2, a4, show hs univ {l} r + hs univ {l + 8} r - (hs G {l} r + hs H {l} r) - (hs G' {m} r + hs H' {m} r) =
          hs G {l + 8} r + hs H {l + 8} r + (hs G' {m + 8} r + hs H' {m + 8} r) + hs C {l, l + 8} r by rw [hs_pair]; omega] at this
        refine (mul_le_mul_of_nonneg_left this (mul_nonneg (q1 l r) (q2 m r))).trans_eq ?_
        unfold m1B; rw [← List.sum_map_mul_left]
      · have ok := hgs g hgm
        have be0 := ok.be0
        have e10 := ok.e10
        have e00 := ok.e00
        let wH : (I → L16) → ℚ := fun r => ∏ i ∈ H, w3 {l} {l + 8} g.be g.e1 g.e0 (r i)
        let wH' : (I → L16) → ℚ := fun r => ∏ i ∈ H', w3 {m} {m + 8} g.be g.e1 g.e0 (r i)
        let wC : (I → L16) → ℚ := fun r => ∏ i ∈ C, w3 {l, l + 8} ∅ g.e1 1 g.e0 (r i)
        have wp : ∀ r, 0 ≤ wH r * wH' r * wC r := fun r => by
          simp only [wH, wH', wC, w3_prod (d8 l), w3_prod (d8 m), w3_prod (disjoint_empty_right _)]; positivity
        have X := expG gg go l m (c := fun r => pr17 U s p t l r * (g.e1 ^ hs G {l + 8} r * g.e0 ^ (G.card - hs G {l} r - hs G {l + 8} r)))
          (c' := fun r => pr17 U s p t' m r * (g.e1 ^ hs G' {m + 8} r * g.e0 ^ (G'.card - hs G' {m} r - hs G' {m + 8} r))) (R := fun r => wH r * wH' r * wC r)
          (fun r r' e => by simp only [dep17 (U := U) s p t l r r' e, hs_dep G _ r r' e]) (fun r r' e => by simp only [dep17 (U := U) s p t' m r r' e, hs_dep G' _ r r' e])
          (fun r => by have := q2 m r; positivity) (fun r => by have := q1 l r; positivity) (((w_dep _ H).mul (w_dep _ H')).mul (w_dep _ C)) wp ok.E0 (by omega)
          (fun x hx => prKW17 s (hKF g hgm) p t l cqG hx) (fun x hx => prKW17 s (hKF g hgm) p t' m cqG' hx)
        rw [indep ((w_dep _ H).mul (w_dep _ H')) (w_dep _ C) hC, indep (w_dep _ H) (w_dep _ H') hh', W _ _ (d8 l) H g.be g.e1 g.e0 ((14 * g.e0 + g.be + g.e1) / 16) (by simp; ring),
          W _ _ (d8 m) H' g.be g.e1 g.e0 ((14 * g.e0 + g.be + g.e1) / 16) (by simp; ring),
          W _ _ (disjoint_empty_right _) C g.e1 1 g.e0 ((14 * g.e0 + 2 * g.e1) / 16) (by rw [card2 (p8 l).symm]; simp; ring), ← pow_add, ← mul_assoc] at X
        refine le_trans (le_of_eq (umean_congr fun r => ?_)) X
        simp only [wH, wH', wC, w3_prod (d8 l), w3_prod (d8 m), w3_prod (disjoint_empty_right _), hs_empty, pow_zero, mul_one, Nat.sub_zero]
        have u1 := al {l} r
        have u2 := al {l + 8} r
        have w1 := sw G' r
        have w2 := sw H' r
        have b1 := hs_le G {l, l + 8} r
        have b2 := hs_le G' {l, l + 8} r
        have b3 := hs_le H {l, l + 8} r
        have b4 := hs_le H' {l, l + 8} r
        have b5 := hs_le C {l, l + 8} r
        have b6 := hs_pair C l r
        rw [hs_pair] at b1 b2 b3 b4
        rw [show q - (hs univ {l} r + hs univ {l + 8} r) = (G.card - hs G {l} r - hs G {l + 8} r) + (G'.card - hs G' {m} r - hs G' {m + 8} r) +
          (H.card - hs H {l} r - hs H {l + 8} r) + (H'.card - hs H' {m} r - hs H' {m + 8} r) + (C.card - hs C {l, l + 8} r) by omega]
        simp only [pow_add]
        ring
    rw [two_mul]
    exact add_le_add (two l rfl) (two (l + 8) (by rw [p88, pair_comm]))
  · -- 14 leaves
    obtain ⟨p0, p1⟩ := hP (s1A p t) (s1B p t) H.card (by omega)
    obtain ⟨p0', p1'⟩ := hP (s1A p t') (s1B p t') H'.card (by omega)
    refine cs14 l (fun m hm => ?_) p0 p0' p1 p1'
    obtain ⟨h1, h2⟩ := mem14 hm
    obtain ⟨h1', h2'⟩ := mem14 ((sym14 l m).mp hm)
    have γ0 : 0 ≤ (12 + 2 * kh) / 16 := by positivity
    rw [← g1, ← g2]
    have X := prodG gg go l m (c := fun r => pr17 U s p t l r * (kh ^ (hs G {l + 8} r + hs G {m + 8} r) * kh ^ hs G {m} r))
      (c' := fun r => pr17 U s p t' m r * (kh ^ (hs G' {m + 8} r + hs G' {l + 8} r) * kh ^ hs G' {l} r))
      (R := fun x z r => kh ^ hs H {m, m + 8} r * Zt Y H C l x r * (kh ^ hs H' {l, l + 8} r * Zt Y H' C m z r))
      (fun r r' e => by simp only [dep17 (U := U) s p t l r r' e, hs_dep G _ r r' e]) (fun r r' e => by simp only [dep17 (U := U) s p t' m r r' e, hs_dep G' _ r r' e])
      (fun r => by have := q1 l r; positivity) (fun r => by have := q2 m r; positivity)
      (fun x z r r' e => by
        have e1 : ∀ i ∈ H, r i = r' i := fun i hi => e i (mem_union_left _ (mem_union_left _ hi))
        have e2 : ∀ i ∈ H', r i = r' i := fun i hi => e i (mem_union_left _ (mem_union_right _ hi))
        have e3 : ∀ i ∈ C, r i = r' i := fun i hi => e i (mem_union_right _ hi)
        simp only [Zt, hs_dep H _ r r' e1, hs_dep H' _ r r' e2, hs_dep C _ r r' e3])
      (A := fun x => b16 ((12 + 2 * kh) / 16) Y x H.card (q - s1A p t - s1B p t - H.card)) (A' := fun x => b16 ((12 + 2 * kh) / 16) Y x H'.card (q - s1A p t' - s1B p t' - H'.card))
      (fun x hx => b16_nn γ0 hY.nn (by omega)) (fun x hx => b16_nn γ0 hY.nn (by omega))
      (fun x hx z hz => by
        refine (neg5 hY hh' hC h1 h2 kh0 (by omega) (by omega)).trans ?_
        rw [mean_Zt Y hdis h1 h2, mean_Zt Y hdis' h1' h2']
        exact mul_le_mul (b16_mono γ0 hY (by omega) (by omega)) (b16_mono γ0 hY (by omega) (by omega)) (b16_nn γ0 hY.nn (by omega)) (b16_nn γ0 hY.nn (by omega)))
      (fun x hx => prKP17 s hKD p t hm cqG hx) (fun x hx => prKP17 s hKD p t' ((sym14 l m).mp hm) cqG' hx)
    rw [dx_comm m l] at X
    refine le_trans (umean_mono fun r => ?_) X
    have := d (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 t' m) (fun e => by
      have := (nx_last t' t m l).mp e.symm
      simp only [mem_insert, mem_singleton] at this; tauto)
    obtain ⟨a1, a2, a3, _⟩ := st l r
    obtain ⟨b1, b2, b3, _⟩ := st' m r
    simp only [a1, a2, a3, b1, b2, b3] at this
    -- one side: the other target's classes `G'`, `H'` cost `kh` at `l` and `l + 8`
    have side : ∀ (G H G' H' : Finset I), G.card + H.card + (G'.card + H'.card) + C.card ≤ q → ∀ (l : L16) (o : ℕ), o = hs G' {l} r + hs H' {l} r + hs C {l} r →
        hs univ {l + 8} r = hs G {l + 8} r + hs H {l + 8} r + (hs G' {l + 8} r + hs H' {l + 8} r) + hs C {l + 8} r →
        0 ≤ Y (hs G {l} r) (hs H {l} r) (o + hs univ {l + 8} r) ∧ Y (hs G {l} r) (hs H {l} r) (o + hs univ {l + 8} r) ≤
          kh ^ (hs G {l + 8} r + (hs G' {l} r + hs G' {l + 8} r) + hs H' {l, l + 8} r) * Zt Y H C l (hs G {l} r) r := fun G H G' H' c l o ho u2 => by
      have b1 := hs_le G {l, l + 8} r
      have b2 := hs_le G' {l, l + 8} r
      have b3 := hs_le H {l, l + 8} r
      have b4 := hs_le H' {l, l + 8} r
      have b5 := hs_le C {l, l + 8} r
      rw [hs_pair] at b1 b2 b3 b4 b5
      refine ⟨hY.nn _ _ _ (by omega), ?_⟩
      have := h_add hh (a := hs G {l} r) (b := hs H {l} r) (h := hs H {l + 8} r + hs C {l, l + 8} r) (hs G {l + 8} r + (hs G' {l} r + hs G' {l + 8} r) + hs H' {l, l + 8} r)
        (by rw [hs_pair, hs_pair]; omega)
      refine le_trans (le_of_eq ?_) this
      rw [hs_pair, hs_pair, u2, ho]; congr 1; omega
    obtain ⟨n1, v1⟩ := side G H G' H' (by omega) l _ (co {l} r) (al {l + 8} r)
    obtain ⟨n2, v2⟩ := side G' H' G H (by omega) m _ (co' {m} r) (by rw [al {m + 8} r]; omega)
    have := this.trans (mul_le_mul v1 v2 n2 (n1.trans v1))
    refine (mul_le_mul_of_nonneg_left this (mul_nonneg (q1 l r) (q2 m r))).trans_eq ?_
    simp only [pow_add]; ring
open Row P512K P512P P512V
theorem pay17 {q U go g : ℕ} (d' : Layout go g) (e : g * (go * 2) = U)
    {e2 e1 kb kh : ℚ} {Y : Tab} {gs : List Fam} {E2 : ℕ → ℕ → ℚ}
    (hgs : ∀ g ∈ gs, g.Ok q) (hm : M1OK q (nextPair16 q) (m1B gs))
    (E20 : ∀ x y, x + y ≤ q → 0 ≤ E2 x y) (e20 : 0 ≤ e2) (e10 : 0 ≤ e1) (m2 : M2OK (nextPair16 q) fun a a' c H => E2 a a' * e2 ^ c * e1 ^ H)
    (hb : YClo q kb Y) (hh : HClo q kh Y) (d : D0OK q (nextPair16 q) fun a b h a' b' h' _ => Y a b h * Y a' b' h')
    {K0 : Tb3} {KFH KFD : Fam → Tb3} {KH KD : L16 → Tb3}
    (hK0 : ∀ b, KW16 (digits15 U b) q e1 1 K0)
    (hKFH : ∀ g ∈ gs, ∀ b, KW16 (digits15 U b) q g.be g.e0 (KFH g))
    (hKFD : ∀ g ∈ gs, ∀ b, KW16 (digits15 U b) q g.e1 g.e0 (KFD g))
    (hKH : ∀ b, KP16 (digits15 U b) q kh kb KH) (hKD : ∀ b, KP16 (digits15 U b) q kh kh KD)
    {X : R1T} (hX : X.Ok q) (hPH : PrOK q (14 / 16) KH Y X.PH) (hPD : PrOK q ((12 + 2 * kh) / 16) KD Y X.PD) {f0 : Fm0} {fh fd : Fam → Fm0}
    (lH : X.fH = f0 :: gs.map fh) (lD : X.fD = gs.map fd) (d0 : Dom q f0 (mg2 K0 E2) ((14 + e2 + e1) / 16) ((14 + 2 * e1) / 16))
    (dH : ∀ g ∈ gs, Dom q (fh g) (mg2 (KFH g) g.E) ((14 * g.e0 + 2 * g.be) / 16) ((14 * g.e0 + 2 * g.e1) / 16))
    (dD : ∀ g ∈ gs, Dom q (fd g) (fun a b a' b' => 2 * mg2 (KFD g) g.E a b a' b') ((14 * g.e0 + g.be + g.e1) / 16) ((14 * g.e0 + 2 * g.e1) / 16)) :
    HD16 q d' e X := by
  have hI := Fintype.card_fin q
  have okH : ∀ f ∈ X.fH, f.Ok q := fun f hf => hX.f 0 f (by simpa [R1T.fs] using hf)
  have okD : ∀ f ∈ X.fD, f.Ok q := fun f hf => hX.f 1 f (by simpa [R1T.fs] using hf)
  refine ⟨fun p t t' ht hg => ?_, fun p t t' ht => ?_⟩
  · rw [crossEq17 d' e p t t' (fun r => hg (by rw [r]; exact ⟨rfl,rfl⟩))]
    refine (roundH17 (U := U) (fun x => label (mark15 d' e x)) hI E20 e20 e10 hgs hb hh m2 hm d hK0 hKFH hKH hPH p t t' ht hg).trans ?_
    obtain ⟨a1, a2, a3, a4⟩ := stF hg p
    have : Nonempty (Own1 (go * 2)) := ⟨t⟩
    have s := nc_sum (clF t t') univ p
    rw [card_univ, hI] at s
    have g1 := card1G p t
    have g2 := card1G p t'
    have cq : s1A p t + s1B p t + s1A p t' + s1B p t' ≤ q := by omega
    unfold hV
    rw [lH, List.map_cons, List.sum_cons, List.map_map]
    refine add_le_add (add_le_add (d0.le (okH f0 (by simp [lH])) (by positivity) (by positivity) cq _ _) (List.sum_le_sum fun g hgm => ?_)) le_rfl
    have ok := hgs g hgm
    have := ok.be0; have := ok.e10; have := ok.e00
    exact (dH g hgm).le (okH _ (by rw [lH]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hgm))) (by positivity) (by positivity) cq _ _
  · rw [crossEq17 d' e p t t' (fun r => ht (by rw [r]))]
    refine (roundD17 (U := U) (fun x => label (mark15 d' e x)) hI hgs hb.toYOk hh hm d hKFD hKD hPD p t t' ht).trans ?_
    obtain ⟨a1, a2, a3, a4⟩ := stF (fun h => ht (by rw [h.2])) p
    have : Nonempty (Own1 (go * 2)) := ⟨t⟩
    have s := nc_sum (clF t t') univ p
    rw [card_univ, hI] at s
    have g1 := card1G p t
    have g2 := card1G p t'
    have cq : s1A p t + s1B p t + s1A p t' + s1B p t' ≤ q := by omega
    unfold dV
    rw [lD, List.map_map, ← List.sum_map_mul_left]
    refine add_le_add (List.sum_le_sum fun g hgm => ?_) le_rfl
    have ok := hgs g hgm
    have := ok.be0; have := ok.e10; have := ok.e00
    refine le_trans (le_of_eq ?_) ((dD g hgm).le (okD _ (by rw [lD]; exact List.mem_map_of_mem hgm)) (by positivity) (by positivity) cq _ _)
    ring

open P512G (t3 get P64 rd)
structure Inputs17 where
  tab : ℕ → P512K.T2
  H : L16 → Tb3
  D : L16 → Tb3
def Inputs17.k (L : Inputs17) (i : ℕ) := t3 8 (L.tab i)
def Dominates17 (T : P512K.T2) (K : P512K.T3) : Prop :=
  ∀ a b y, a+b ≤ 28 → y ≤ a+b → rd 8 P64 T a b y ≤ rd3 K a b y
structure Local17 (U : ℕ) (L : Inputs17) (c : Cut) : Prop where
  height : ∀ i, i < 5 → Dominates17 (L.tab i) (get [] c.A.K i)
  h : Gd Rw1 E14 L.H c.B.KH
  d : Gd Rw1 E14 L.D c.B.KD
  kh : ∀ b, KP16 (digits15 U b) 28 (1229/1024) (3994/1024) L.H
  kd : ∀ b, KP16 (digits15 U b) 28 (1229/1024) (1229/1024) L.D
  w0 : ∀ {y z : ℚ}, 0 ≤ y → 0 ≤ z → y ≤ 1292/1024 → z ≤ 1024/1024 → ∀ b, KW16 (digits15 U b) 28 y z (L.k 0)
  w1 : ∀ {y z : ℚ}, 0 ≤ y → 0 ≤ z → y ≤ 2640/1024 → z ≤ 1058/1024 → ∀ b, KW16 (digits15 U b) 28 y z (L.k 1)
  w2 : ∀ {y z : ℚ}, 0 ≤ y → 0 ≤ z → y ≤ 3656/1024 → z ≤ 1024/1024 → ∀ b, KW16 (digits15 U b) 28 y z (L.k 2)
  w3 : ∀ {y z : ℚ}, 0 ≤ y → 0 ≤ z → y ≤ 1409/1024 → z ≤ 1058/1024 → ∀ b, KW16 (digits15 U b) 28 y z (L.k 3)
  w4 : ∀ {y z : ℚ}, 0 ≤ y → 0 ≤ z → y ≤ 1409/1024 → z ≤ 1024/1024 → ∀ b, KW16 (digits15 U b) 28 y z (L.k 4)
theorem forms17 {q U : ℕ} {L : Inputs17} {c : Cut} (hq : q ≤ 28) (hl : Local17 U L c) : (∀ a b a' b', a + b + a' + b' ≤ q → mg2 (L.k 0) (E2 c.S) a b a' b' ≤ forms q c 0 a b a' b') ∧ (∀ a b a' b', a + b + a' + b' ≤ q → mg2 (L.k 1) (G1 c.S).E a b a' b' ≤ forms q c 1 a b a' b') ∧
    (∀ a b a' b', a + b + a' + b' ≤ q → mg2 (L.k 2) (G2 c.S).E a b a' b' ≤ forms q c 2 a b a' b') ∧ (∀ a b a' b', a + b + a' + b' ≤ q → 2 * mg2 (L.k 3) (G1 c.S).E a b a' b' ≤ forms q c 3 a b a' b') ∧
    ∀ a b a' b', a + b + a' + b' ≤ q → 2 * mg2 (L.k 4) (G2 c.S).E a b a' b' ≤ forms q c 4 a b a' b' := by
  have g : ∀ {T i}, Dominates17 T (get [] c.A.K i) → ∀ a b a' b', a + b + a' + b' ≤ q → mg2 (t3 8 T) (Ei c.S i) a b a' b' ≤ forms q c i a b a' b' := fun {T i} hK a b a' b' h => by
    refine mgR_ge hq (KR_nn c.A i) (Ei_nn c.S i) (fun a b y h hy => ?_) h
    obtain ⟨u, v⟩ := t3_s 8 T a b y
    refine ⟨u, ?_⟩
    unfold KR; rw [le_div_iff₀ (by positivity), v]; exact_mod_cast hK a b y h hy
  have two : ∀ (K : Tb3) (E : ℕ → ℕ → ℚ) (a b a' b' : ℕ), 2 * mg2 K E a b a' b' = mg2 K (fun x y => 2 * E x y) a b a' b' := fun K E a b a' b' => by
    unfold mg2; simp only [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine ⟨g (i := 0) (hl.height 0 (by decide)), g (i := 1) (hl.height 1 (by decide)), g (i := 2) (hl.height 2 (by decide)), fun a b a' b' h => ?_, fun a b a' b' h => ?_⟩
  · rw [two]; exact g (i := 3) (hl.height 3 (by decide)) a b a' b' h
  · rw [two]; exact g (i := 4) (hl.height 4 (by decide)) a b a' b' h

theorem lower17 {q : ℕ} (hq : q ≤ 28) {U : ℕ} {y z : ℚ} {K : Tb3}
    (h : ∀ b, KW16 (digits15 U b) 28 y z K) :
    ∀ b, KW16 (digits15 U b) q y z K :=
  fun b Z _ _ M l x c => h b Z M l x (c.trans hq)

theorem attach17 {q U go g : ℕ} {L : Inputs17} {c : Cut}
    (lay : Layout go g) (e : g * (go * 2) = U)
    (hq : q ≤ 28) (hL : Local17 U L c) (h : StOk q c.S c.B c.C)
    (wo : WtOk c.S) (hG : G1 c.S ≠ G2 c.S)
    (inv : InvP q PDW.KT c.S (nextPair16 q) (nextOwn16 q))
    (ok : (hand q c).X.Ok q) : HD16 q lay e (hand q c).X := by
  let S := c.S
  let D := hand q c
  have hI := Fintype.card_fin q
  have : DecidableEq Fam := Classical.decEq _
  obtain ⟨v0,v1,v2,v3,v4⟩ := forms17 hq hL
  obtain ⟨⟨b1, b2, b3, b4, b5⟩, ⟨g1, g2, g3', g4, g5⟩, m1, m2, m3, y1, k1, k2, k3, k4, k5⟩ := h.a
  have pB : 2 ^ 64 * 8 ^ 28 * 16 ^ 28 < 2 ^ 272 := by norm_num
  have pD : 2 ^ 64 * 8 ^ 28 * 16794 ^ 28 < 2 ^ 544 := by norm_num
  have pH := stP_ok (e := S.eY) (γ := 14 / 16) hq h.H hL.h (by norm_num) fun x H O hx => stB_ok h.bH b5 hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) pB hx
  have pD := stP_ok (e := S.eY) (γ := (12 + 2 * (1229 / 1024)) / 16) hq h.D hL.d (by norm_num) fun x H O hx => stB_ok h.bD b5 hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) pD hx
  have ry : ∀ a b k, a+b+k ≤ q → _ ≤ D.Y a b k := ckG_q g5 _
  have c16 : (0 : ℚ) < 2 ^ 16 := by positivity
  have dv : ∀ {a b : ℕ}, a ≤ b → (a : ℚ) / 2 ^ 16 ≤ b / 2 ^ 16 := fun h => div_le_div_of_nonneg_right (by exact_mod_cast h) c16.le
  have e2 := dv wo.e2; have e1 := dv wo.e1
  have b1 := dv wo.b1; have f1 := dv wo.f1; have o1 := dv wo.o1
  have b2 := dv wo.b2; have f2 := dv wo.f2; have o2 := dv wo.o2
  norm_num at e2 e1 b1 f1 o1 b2 f2 o2
  have nn : ∀ a : ℕ, (0 : ℚ) ≤ a / 65536 := fun a => by positivity
  have g1b : (G1 S).be = S.n1.be / 65536 := by norm_num [G1, famQ]
  have g1f : (G1 S).e1 = S.n1.e1 / 65536 := by norm_num [G1, famQ]
  have g1o : (G1 S).e0 = S.n1.e0 / 65536 := by norm_num [G1, famQ]
  have g2b : (G2 S).be = S.n2.be / 65536 := by norm_num [G2, famQ]
  have g2f : (G2 S).e1 = S.n2.e1 / 65536 := by norm_num [G2, famQ]
  have g2o : (G2 S).e0 = S.n2.e0 / 65536 := by norm_num [G2, famQ]
  have both : ∀ {P : Fam → Prop}, P (G1 S) → P (G2 S) → ∀ g ∈ [G1 S, G2 S], P g := fun h1 h2 g hg => by
    rcases List.mem_pair.mp hg with rfl | rfl
    exacts [h1, h2]
  have i2 : In2 q (1229/1024) (k1Q PDW.KT) D.W D.G [F1 S,F2 S] (D.u S) [G1 S,G2 S] (nextPair16 q) := by
    refine PWL.in2_of hI inv (ckG_q g1 _) (ckG_q g2 _) (ckM_ok m1 _) (ckM_ok m2 _)
      (ckH_ok k1 (by norm_num) (by norm_num) _) (ckH_ok k2 (by norm_num) (by norm_num) _) wo.p ?_
    intro f hf
    obtain ⟨u1,u2⟩ := u_eq D S rfl rfl
    rcases List.mem_pair.mp hf with rfl|rfl
    · change (F1 S).u ≤ D.u S (F1 S) ∧ (F1 S).v ≤ _ * D.u S (F1 S)
      rw [u1]; exact fU_ok _ _
    · change (F2 S).u ≤ D.u S (F2 S) ∧ (F2 S).v ≤ _ * D.u S (F2 S)
      rw [u2]; exact fU_ok _ _
  let pk (A B : Tb3) (g : Fam) : Tb3 := if g = G1 S then A else B
  have pk1 : ∀ A B, pk A B (G1 S) = A := fun A B => if_pos rfl
  have pk2 : ∀ A B, pk A B (G2 S) = B := fun A B => if_neg hG.symm
  let fm (A B : Fm0) (g : Fam) : Fm0 := if g = G1 S then A else B
  have fm1 : ∀ A B, fm A B (G1 S) = A := fun A B => if_pos rfl
  have fm2 : ∀ A B, fm A B (G2 S) = B := fun A B => if_neg hG.symm
  refine pay17 lay e (e2 := S.e2 / 65536) (e1 := S.e1 / 65536) (kb := 3994 / 1024) (kh := 1229 / 1024) (Y := D.Y) (E2 := E2 S)
    (K0 := L.k 0) (KFH := pk (L.k 1) (L.k 2)) (KFD := pk (L.k 3) (L.k 4)) (KH := L.H) (KD := L.D)
    (f0 := ⟨D.V0, 3431 / 1024, 1233 / 1024, 1058 / 1024⟩) (fh := fm ⟨D.V1, 4, 1256 / 1024, 1102 / 1024⟩ ⟨D.V2, 4, 1353 / 1024, 1073 / 1024⟩) (fd := fm ⟨D.V3, 4, 1179 / 1024, 1102 / 1024⟩ ⟨D.V4, 4, 1213 / 1024, 1073 / 1024⟩)
    i2.hg i2.m (fun x y _ => by unfold E2; positivity) (nn _) (nn _) (fun p t t' h h' => ?_)
    (ckB_ok m3 y1 (by norm_num) (by norm_num) _) (ckH_ok k5 (by norm_num) (by norm_num) _)
    (fun p t t' h => ?_) (lower17 hq (hL.w0 (nn _) zero_le_one (by linarith) (by norm_num))) ?_ ?_
    (fun b Z _ _ M l m x a b' c => hL.kh b Z M l m x a b' (c.trans hq))
    (fun b Z _ _ M l m x a b' c => hL.kd b Z M l m x a b' (c.trans hq))
    ok pH.1 pD.1 ?_ ?_ ?_ ?_ ?_
  · refine (inv.m2 p t t' h h').trans (le_of_eq ?_)
    unfold m2E E2; norm_num [S]
  · refine (inv.dY p t t' h).trans ?_
    exact mul_le_mul (ry _ _ _ (st_le hI p t)) (ry _ _ _ (st_le hI p t')) (tabN_nn _ _ _ _ _) ((tabN_nn _ _ _ _ _).trans (ry _ _ _ (st_le hI p t)))
  · refine both ?_ ?_
    · rw [pk1, g1b, g1o]; exact lower17 hq (hL.w1 (nn _) (nn _) (by linarith) (by linarith))
    · rw [pk2, g2b, g2o]; exact lower17 hq (hL.w2 (nn _) (nn _) (by linarith) (by linarith))
  · refine both ?_ ?_
    · rw [pk1, g1f, g1o]; exact lower17 hq (hL.w3 (nn _) (nn _) (by linarith) (by linarith))
    · rw [pk2, g2f, g2o]; exact lower17 hq (hL.w4 (nn _) (nn _) (by linarith) (by linarith))
  · change _ = _ :: [fm _ _ (G1 S), fm _ _ (G2 S)]; rw [fm1, fm2]; rfl
  · change _ = [fm _ _ (G1 S), fm _ _ (G2 S)]; rw [fm1, fm2]; rfl
  · exact ⟨v0, by dsimp only; linarith, by dsimp only; linarith⟩
  · refine both ?_ ?_
    · rw [pk1, fm1, g1b, g1f, g1o]; exact ⟨v1, by dsimp only; linarith, by dsimp only; linarith⟩
    · rw [pk2, fm2, g2b, g2f, g2o]; exact ⟨v2, by dsimp only; linarith, by dsimp only; linarith⟩
  · refine both ?_ ?_
    · rw [pk1, fm1, g1b, g1f, g1o]; exact ⟨v3, by dsimp only; linarith, by dsimp only; linarith⟩
    · rw [pk2, fm2, g2b, g2f, g2o]; exact ⟨v4, by dsimp only; linarith, by dsimp only; linarith⟩

open P512G (eqL cnd e3_eq)
theorem each17 {α : Type} (z : α) {f : α → α → Bool} (h0 : f z z = true)
    (a b : List α) (h : eqL f a b = true) (j : ℕ) : f (get z a j) (get z b j) = true := by
  induction a generalizing b j with
  | nil => cases b with
    | nil => simpa [P512G.get_eq] using h0
    | cons => exact absurd h Bool.false_ne_true
  | cons x a ih => cases b with
    | nil => exact absurd h Bool.false_ne_true
    | cons y b =>
      change cond (f x y) (eqL f a b) false = true at h
      cases j with
      | zero => exact (cnd h).1
      | succ j => exact ih b (cnd h).2 j

theorem raised17 {k : ℕ} {T : T2} {K R : P512K.T3} (pos : 0 < k)
    (exactK : rH k T = K) (up : Split.raises K R = true) : Dominates17 T R := by
  intro a b y hab hy
  refine ((rH_ok pos exactK).ge a b y hab hy).trans ?_
  unfold Split.raises at up
  rw [rd3_eq,rd3_eq,rw3,rw3]
  have u := each17 [] (by rfl) _ _ up (min a 8)
  have v := each17 [] (by rfl) _ _ u (a+b-min a 8)
  exact Nat.le_of_ble_eq_true (each17 0 (by rfl) _ _ v y)
noncomputable def splitTabs17 (i : ℕ) := get [] [Split.uW0,Split.uB0,Split.uB1,Split.uF0,Split.uF1] i
def broadTabs17 (i : ℕ) := get [] [Head1.uW0,Head1.uB0,Head1.uB1,Head1.uF0,Head1.uF1] i
theorem raisedAll17 (q : ℕ) (lo : 2 ≤ q) (hi : q ≤ 28) (i : ℕ) (hi' : i < 5) :
    Dominates17 (splitTabs17 i) (get [] (selected q 0).A.K i) := by
  interval_cases i
  · refine raised17 (by decide) Split.Kh0_eq ?_
    interval_cases q
    · exact Split.Test2.up0
    · exact Split.Test3.up0
    · exact Split.Test4.up0
    · exact Split.Test5.up0
    · exact Split.Test6.up0
    · exact Split.Test7.up0
    · exact Split.Test8.up0
    · exact Split.Test9.up0
    · exact Split.Test10.up0
    · exact Split.Test11.up0
    · exact Split.Test12.up0
    · exact Split.Test13.up0
    · exact Split.Test14.up0
    · exact Split.Test15.up0
    · exact Split.Test16.up0
    · exact Split.Test17.up0
    · exact Split.Test18.up0
    · exact Split.Test19.up0
    · exact Split.Test20.up0
    · exact Split.Test21.up0
    · exact Split.Test22.up0
    · exact Split.Test23.up0
    · exact Split.Test24.up0
    · exact Split.Test25.up0
    · exact Split.Test26.up0
    · exact Split.Test27.up0
    · exact Split.up0
  · refine raised17 (by decide) Split.Kh1_eq ?_
    interval_cases q
    · exact Split.Test2.up1
    · exact Split.Test3.up1
    · exact Split.Test4.up1
    · exact Split.Test5.up1
    · exact Split.Test6.up1
    · exact Split.Test7.up1
    · exact Split.Test8.up1
    · exact Split.Test9.up1
    · exact Split.Test10.up1
    · exact Split.Test11.up1
    · exact Split.Test12.up1
    · exact Split.Test13.up1
    · exact Split.Test14.up1
    · exact Split.Test15.up1
    · exact Split.Test16.up1
    · exact Split.Test17.up1
    · exact Split.Test18.up1
    · exact Split.Test19.up1
    · exact Split.Test20.up1
    · exact Split.Test21.up1
    · exact Split.Test22.up1
    · exact Split.Test23.up1
    · exact Split.Test24.up1
    · exact Split.Test25.up1
    · exact Split.Test26.up1
    · exact Split.Test27.up1
    · exact Split.up1
  · refine raised17 (by decide) Split.Kh2_eq ?_
    interval_cases q
    · exact Split.Test2.up2
    · exact Split.Test3.up2
    · exact Split.Test4.up2
    · exact Split.Test5.up2
    · exact Split.Test6.up2
    · exact Split.Test7.up2
    · exact Split.Test8.up2
    · exact Split.Test9.up2
    · exact Split.Test10.up2
    · exact Split.Test11.up2
    · exact Split.Test12.up2
    · exact Split.Test13.up2
    · exact Split.Test14.up2
    · exact Split.Test15.up2
    · exact Split.Test16.up2
    · exact Split.Test17.up2
    · exact Split.Test18.up2
    · exact Split.Test19.up2
    · exact Split.Test20.up2
    · exact Split.Test21.up2
    · exact Split.Test22.up2
    · exact Split.Test23.up2
    · exact Split.Test24.up2
    · exact Split.Test25.up2
    · exact Split.Test26.up2
    · exact Split.Test27.up2
    · exact Split.up2
  · refine raised17 (by decide) Split.Kh3_eq ?_
    interval_cases q
    · exact Split.Test2.up3
    · exact Split.Test3.up3
    · exact Split.Test4.up3
    · exact Split.Test5.up3
    · exact Split.Test6.up3
    · exact Split.Test7.up3
    · exact Split.Test8.up3
    · exact Split.Test9.up3
    · exact Split.Test10.up3
    · exact Split.Test11.up3
    · exact Split.Test12.up3
    · exact Split.Test13.up3
    · exact Split.Test14.up3
    · exact Split.Test15.up3
    · exact Split.Test16.up3
    · exact Split.Test17.up3
    · exact Split.Test18.up3
    · exact Split.Test19.up3
    · exact Split.Test20.up3
    · exact Split.Test21.up3
    · exact Split.Test22.up3
    · exact Split.Test23.up3
    · exact Split.Test24.up3
    · exact Split.Test25.up3
    · exact Split.Test26.up3
    · exact Split.Test27.up3
    · exact Split.up3
  · refine raised17 (by decide) Split.Kh4_eq ?_
    interval_cases q
    · exact Split.Test2.up4
    · exact Split.Test3.up4
    · exact Split.Test4.up4
    · exact Split.Test5.up4
    · exact Split.Test6.up4
    · exact Split.Test7.up4
    · exact Split.Test8.up4
    · exact Split.Test9.up4
    · exact Split.Test10.up4
    · exact Split.Test11.up4
    · exact Split.Test12.up4
    · exact Split.Test13.up4
    · exact Split.Test14.up4
    · exact Split.Test15.up4
    · exact Split.Test16.up4
    · exact Split.Test17.up4
    · exact Split.Test18.up4
    · exact Split.Test19.up4
    · exact Split.Test20.up4
    · exact Split.Test21.up4
    · exact Split.Test22.up4
    · exact Split.Test23.up4
    · exact Split.Test24.up4
    · exact Split.Test25.up4
    · exact Split.Test26.up4
    · exact Split.Test27.up4
    · exact Split.up4
theorem wk0eq17 : rH 3431 Head1.uW0 = Wide.Kh0 := e3_eq _ _ (by decide +kernel)
theorem wk1eq17 : rH 4096 Head1.uB0 = Wide.Kh1 := e3_eq _ _ (by decide +kernel)
theorem wk2eq17 : rH 4096 Head1.uB1 = Wide.Kh2 := e3_eq _ _ (by decide +kernel)
theorem wk3eq17 : rH 4096 Head1.uF0 = Wide.Kh3 := e3_eq _ _ (by decide +kernel)
theorem wk4eq17 : rH 4096 Head1.uF1 = Wide.Kh4 := e3_eq _ _ (by decide +kernel)
theorem wideAll17 (i : ℕ) (hi : i < 5) :
    Dominates17 (broadTabs17 i) (get [] Wide.L0r.K i) := by
  interval_cases i
  · exact (rH_ok (by decide) wk0eq17).ge
  · exact (rH_ok (by decide) wk1eq17).ge
  · exact (rH_ok (by decide) wk2eq17).ge
  · exact (rH_ok (by decide) wk3eq17).ge
  · exact (rH_ok (by decide) wk4eq17).ge
open Window
theorem different17 {q : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) :
    G1 (selected q 0).S ≠ G2 (selected q 0).S := by
  apply Dif.ne
  interval_cases q <;> decide +kernel
noncomputable def splitInputs17 : Inputs17 :=
  ⟨splitTabs17,fun e => t3 8 (SH16 (P512G.rA e)),fun e => t3 8 (SD16 (P512G.rA e))⟩
theorem splitLocal17 {q : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) :
    Local17 16 splitInputs17 (selected q 0) := by
  have B := split13 lo hi
  refine ⟨raisedAll17 q lo hi,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [B]; exact gd14 Split.uH4 Split.uH2 Split.uH1 Split.uH12 Split.uH10 Split.uH9 ⟨Split.KHr4_eq.symm,Split.KHr2_eq.symm,Split.KHr1_eq.symm,Split.KHr12_eq.symm,Split.KHr10_eq.symm,Split.KHr9_eq.symm⟩
  · rw [B]; exact gd14 Split.uD4 Split.uD2 Split.uD1 Split.uD12 Split.uD10 Split.uD9 ⟨Split.KDr4_eq.symm,Split.KDr2_eq.symm,Split.KDr1_eq.symm,Split.KDr12_eq.symm,Split.KDr10_eq.symm,Split.KDr9_eq.symm⟩
  · intro b
    cases b
    · exact rawH16
    · exact synH16
  · intro b
    cases b
    · exact rawD16
    · exact synD16
  · intro y z hy hz uy uz b
    cases b
    · exact rawW0weight hy hz uy uz
    · exact synW0weight hy hz uy uz
  · intro y z hy hz uy uz b
    cases b
    · exact rawB0weight hy hz uy uz
    · exact synB0weight hy hz uy uz
  · intro y z hy hz uy uz b
    cases b
    · exact rawB1weight hy hz uy uz
    · exact synB1weight hy hz uy uz
  · intro y z hy hz uy uz b
    cases b
    · exact rawF0weight hy hz uy uz
    · exact synF0weight hy hz uy uz
  · intro y z hy hz uy uz b
    cases b
    · exact rawF1weight hy hz uy uz
    · exact synF1weight hy hz uy uz
def broadInputs17 : Inputs17 :=
  ⟨broadTabs17,fun e => t3 8 (WH16 (P512G.rA e)),fun e => t3 8 (WD16 (P512G.rA e))⟩
theorem broadLocal17 {q i : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3) (ne : i ≠ 0) :
    Local17 (owners i) broadInputs17 (selected q i) := by
  have w : owners i ≠ 16 := by interval_cases i <;> first | contradiction | decide
  have we (s : Bool) : digits15 (owners i) s = digits15 32 false := by
    simp only [digits15,book,w,if_false,if_true,Nat.one_ne_zero,show (32 : ℕ) ≠ 16 by decide]
  have z : (selected q i).A = Wide.L0r ∧ (selected q i).B = Wide.Lcr := by
    interval_cases i
    · contradiction
    all_goals interval_cases q <;> exact ⟨rfl,rfl⟩
  have B := z.2
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [z.1]; exact wideAll17
  · rw [B]; exact gd14 wuH4 wuH2 wuH1 wuH12 wuH10 wuH9 ⟨wideH4eq.symm,wideH2eq.symm,wideH1eq.symm,wideH12eq.symm,wideH10eq.symm,wideH9eq.symm⟩
  · rw [B]; exact gd14 wuD4 wuD2 wuD1 wuD12 wuD10 wuD9 ⟨wideD4eq.symm,wideD2eq.symm,wideD1eq.symm,wideD12eq.symm,wideD10eq.symm,wideD9eq.symm⟩
  · intro b
    rw [we]; exact wideH16
  · intro b
    rw [we]; exact wideD16
  · intro y z hy hz uy uz b
    rw [we]; exact wideW0weight hy hz uy uz
  · intro y z hy hz uy uz b
    rw [we]; exact wideB0weight hy hz uy uz
  · intro y z hy hz uy uz b
    rw [we]; exact wideB1weight hy hz uy uz
  · intro y z hy hz uy uz b
    rw [we]; exact wideF0weight hy hz uy uz
  · intro y z hy hz uy uz b
    rw [we]; exact wideF1weight hy hz uy uz

theorem splitHD17 {q : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) :
    HD16 (U := 16) q layout16 rfl (hand q (selected q 0)).X :=
  attach17 layout16 rfl hi (splitLocal17 lo hi) (cuts (i := 0) lo hi (by decide)).1
    (weights13 lo hi) (different17 lo hi) (current16 lo hi) (closed lo hi (by decide))

theorem broadHD17 {q i : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3) (ne : i ≠ 0) :
    HD16 q (layout lo hi route) (shape lo hi route) (hand q (selected q i)).X := by
  have eq : (selected q i).S = (selected q 0).S := by
    interval_cases i <;> interval_cases q <;> rfl
  refine attach17 _ _ hi (broadLocal17 lo hi route ne) (cuts lo hi route).1 ?_ ?_ ?_ (closed lo hi route)
  · rw [eq]; exact weights13 lo hi
  · rw [eq]; exact different17 lo hi
  · rw [eq]; exact current16 lo hi

open Loss (units)
def WideU17 (q i : ℕ) (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3) : Prop :=
  let X := (hand q (selected q i)).X
  ∀ (p : Fin q → Own1 ((selected q i).groups * 2)) t t',
    t.1.val % 2 = t'.1.val % 2 ∧ t.2 = t'.2 → t ≠ t' →
    upper15 (layout lo hi route) (shape lo hi route) false p t t' ≤
      X.U (s1A p t) (s1A p t') ((c1G p t).card - s1A p t - s1A p t') (s1H p t)

theorem splitRaw17 {q : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) :
    PairLe (owners 0) q (units 320 (source7 0 q).raw) := by
  have sm := splitOwn16 lo hi (link16 far17 opp16)
  have hd := splitHD17 lo hi
  exact raw16_15 lo hi (four15 hi _ ⟨fun p t => (sm p t).1,fun p t => (sm p t).2,hd.h,hd.d⟩)

theorem wideRaw17 {q i : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3) (ne : i ≠ 0)
    (hu : WideU17 q i lo hi route) :
    PairLe (owners i) q (units 320 (source7 i q).raw) := by
  have hw : owners i ≠ 16 := by interval_cases i <;> first | contradiction | decide
  have sm := wideOwn16 lo hi route ne (broad16 hw wide17)
  have hd := broadHD17 lo hi route ne
  exact pair12 lo hi route (suffix15 (End15.moments hi) _ _ _
    ⟨fun p t => (sm p t).1,fun p t => (sm p t).2,hu,hd.h,hd.d⟩)
def Remaining17 : Prop :=
  ∀ i, ∀ hi : i < 3, ∀ j, ∀ hj : j < 28,
    let U := owners i
    let s := source7 i (j+1)
    marginal U (j+1) 1 ≤ units 200 s.mean ∧ marginal U (j+1) 2 ≤ units 232 s.sec ∧
    Marginal.Bins (coverage (U := U) (q := j+1)) s.bins (Marginal.uniform _) ∧
    (∀ lo : 2 ≤ j+1, i ≠ 0 → WideU17 (j+1) i lo hj hi) ∧
    Counts s.fork (forkShare : Cost U (j+1)) ∧
    Counts s.next2 (earlyShare : Cost U (j+1)) ∧
    Counts s.next3 (lateShare : Cost U (j+1))



theorem remaining17 (h : Remaining17) : Row.Gates := by
  apply gates17
  intro i hi j hj
  obtain ⟨m,v,b,s,f,e,t⟩ := h i hi j hj
  refine ⟨m,v,b,fun lo => ?_,f,e,t⟩
  by_cases eq : i = 0
  · rw [if_pos eq]; exact splitHD17 lo hj
  · rw [if_neg eq]; exact ⟨broadHD17 lo hj hi eq,s lo eq⟩
end
end Pair54.Local11
