-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4Tiers
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.ThinningB1
import Std
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SheetReserve
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
section
namespace A156.C4
private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d:=by grind
private theorem rat_le_trans {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c:=by grind
private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c:=by grind
private theorem rat_mul_zero_drop {a b x y : Rat} : a * 0 + b * 0 + x + y=x + y:=by grind
private theorem rat_tail_reassoc (n u m f r p : Rat) :
  (1 / 80) * ((n * (u / m)) / f * (r / p)) =
  (n * u * r) / (p * 80 * f * m):=by
 simp only [Rat.div_def,Rat.inv_mul_rev]
 grind
private theorem rat_tail_mul_share (fp sl y a b p f y80 : Rat) :
  (fp * sl / y) * (a * b / (p * 80 * f * y80)) =
  (fp * sl * a * b) / (p * 80 * f * (y80 * y)):=by
 simp only [Rat.div_def,Rat.inv_mul_rev]
 grind
private theorem rat_mul_add_le {z s x y b c : Rat}
    (hz : 0 ≤ z) (hx : s * x ≤ b) (hy : s * y ≤ c) :
    z * s * (x + y) ≤ z * b + z * c:=by
  have h1 : s * (x + y) ≤ b + c:=by rw [Rat.mul_add]; exact rat_add_le_add hx hy
  have h2:=rat_mul_le_mul_of_nonneg_left hz h1
  rw [Rat.mul_add z b c] at h2
  rw [Rat.mul_assoc]
  exact h2
private theorem rat_z_sum3 (z a b c d : Rat) :
  z * (a / d) + z * (b / d) + z * (c / d)=z * ((a + b + c) / d):=by
 simp only [Rat.div_def]
 grind
private theorem rat_add3_le_pair {a1 a2 a3 l1 l2 l3 t1 t2 t3 L T : Rat}
    (h1 : a1 ≤ l1 + t1) (h2 : a2 ≤ l2 + t2) (h3 : a3 ≤ l3 + t3)
    (hl : l1 + l2 + l3=L) (ht : t1 + t2 + t3=T) :
    a1 + a2 + a3 ≤ L + T:=by grind
def classExtraCharge (S : Rat) (eligPos : Owner→ Nat)
  (extra : Owner→ Nat→ Rat) (u : Owner) : Rat :=
 Z_A150 * ((eligPos u : Rat) * (u.slot : Rat) / (Y0 : Rat)) *
  sumRange (fun q=>binomPMF N_pad ((u.slot : Rat) / S) q * extra u q) (N_pad + 1)
def totalExtraCharge (S : Rat) (eligPos : Owner→ Nat)
  (extra : Owner→ Nat→ Rat) : Rat :=
 classExtraCharge S eligPos extra .u16 +
 classExtraCharge S eligPos extra .u32 +
 classExtraCharge S eligPos extra .u64
def maskExtraCharge {Pos : Type} (E : List Pos) (ownerOf : Pos→ Owner)
    (S : Rat) (extraPos : Pos→ Nat→ Rat) : Rat :=
  ratSum (E.map fun p =>
    Z_A150 * ((ownerOf p).slot : Rat) / (Y0 : Rat) *
      sumRange (fun q=>binomPMF N_pad (((ownerOf p).slot : Rat) / S) q * extraPos p q)
        (N_pad + 1))
private theorem z_a150_nonneg : 0 ≤ Z_A150:=by
 have h : Z_A150=0x12feb25a0b32f38b84f6d515ef42a0e4f7 / 4194304:=frozen_params_ok.2.2.2.2.2.1
 rw [h]
 decide +kernel
private theorem tier_massFloor_pos (t : Tier) : 0 < t.massFloor:=by
 have h:=frozen_params_ok
 cases t <;> simp only [Tier.massFloor] <;> omega
private theorem tier_massFloor_le_Y0 (t : Tier) : t.massFloor ≤ Y0:=by
 have h:=frozen_params_ok
 cases t <;> simp only [Tier.massFloor] <;> omega
private theorem Y2_le_tier_massFloor (t : Tier) : Y2 ≤ t.massFloor:=by
 have h:=frozen_params_ok
 cases t <;> simp only [Tier.massFloor] <;> omega
private theorem Y0_pos : 0 < Y0:=by
 have h:=frozen_params_ok
 omega
private theorem owner_slot_pos (u : Owner) : 0 < u.slot:=by
 cases u <;> decide
private theorem owner_slot_le_36 (u : Owner) : u.slot ≤ 36:=by
 cases u <;> decide
private theorem colsTable_length (u : Owner) : (colsTable u).length=78:=by
 have h:=tables_shape_and_pos
 cases u
 · exact h.1
 · exact h.2.1
 · exact h.2.2.1
private theorem rowSums_length (u : Owner) : (rowSums u).length=78:=by
 unfold rowSums
 rw [List.length_map,colsTable_length]
private theorem pricesTable_length (t : Tier) (u : Owner) : (pricesTable t u).length=78:=by
 have h:=tables_shape_and_pos
 cases t <;> cases u
 · exact h.2.2.2.2.2.2.1
 · exact h.2.2.2.2.2.2.2.1
 · exact h.2.2.2.2.2.2.2.2.1
 · exact h.2.2.2.2.2.2.2.2.2.1
 · exact h.2.2.2.2.2.2.2.2.2.2.1
 · exact h.2.2.2.2.2.2.2.2.2.2.2.1
private theorem list_getD_mem_of_lt {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) (d : α) :
    xs.getD i d ∈ xs:=by
  induction xs generalizing i with
  | nil=>simp at hi
  | cons x xs ih =>
    cases i with
    | zero=>exact List.mem_cons_self
    | succ i =>
      simp only [List.getD_cons_succ]
      exact List.mem_cons_of_mem x (ih (by simp at hi; omega))
private theorem colsTable_row_length (u : Owner) {q : Nat} (hlo : 2 ≤ q) (hhi : q < 80) :
    ((colsTable u).getD (q - 2) []).length=11:=by
  have hall : (colsTable u).all (fun r=>r.length == 11)=true:=by
    have h:=tables_shape_and_pos
    cases u
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
  have hmem : (colsTable u).getD (q - 2) [] ∈ colsTable u :=
    list_getD_mem_of_lt (colsTable u) (by rw [colsTable_length]; omega) []
  have hb:=List.all_eq_true.mp hall _ hmem
  exact beq_iff_eq.mp hb
theorem colUpper_sum_eq_rowUpper (u : Owner) {q : Nat} (hlo : 2 ≤ q) (hhi : q < 80) :
    ratSum (selectedCols.map (colUpper u q))=rowUpper u q:=by
  unfold colUpper rowUpper rowSums
  have hlen:=colsTable_row_length u hlo hhi
  rw [ratSum_selectedCols_eq_rowSum hlen]
  have hidx : q - 2 < (colsTable u).length:=by rw [colsTable_length]; omega
  have hmap : ((colsTable u).map List.sum).getD (q - 2) 0 =
      ((colsTable u).getD (q - 2) []).sum:=by
    have haux : ∀ (xs : List (List Nat)) (i : Nat),i < xs.length→
        (xs.map List.sum).getD i 0=(xs.getD i []).sum:=by
      intro xs
      induction xs with
      | nil=>intro i hi; simp at hi
      | cons x xs ih =>
        intro i hi
        cases i with
        | zero=>rfl
        | succ i =>
          simp only [List.map_cons,List.getD_cons_succ]
          exact ih i (by simp at hi; omega)
    exact haux (colsTable u) (q - 2) hidx
  rw [hmap]
private def tierMassIdx (idx : Nat) : Nat :=
 match idx with
 | 0=>Y0
 | 1=>Y1
 | _=>Y2
private theorem tierMassIdx_pos (idx : Nat) : 0 < tierMassIdx idx:=by
 have h:=frozen_params_ok
 cases idx with
 | zero=>simp [tierMassIdx]; omega
 | succ k =>
  cases k with
  | zero=>simp [tierMassIdx]; omega
  | succ _=>simp [tierMassIdx]; omega
private theorem tierMassIdx_slot_lt (u : Owner) (idx : Nat) : u.slot < tierMassIdx idx:=by
 have h1:=frozen_params_ok
 have h2:=interval_and_tail_ok
 have h3:=owner_slot_le_36 u
 cases idx with
 | zero=>simp [tierMassIdx]; omega
 | succ k =>
  cases k with
  | zero=>simp [tierMassIdx]; omega
  | succ _=>simp [tierMassIdx]; omega
private theorem ex_floor_bound (u : Owner) (idx : Nat) (hidx : idx ≤ 2) :
   ((exM u idx : Rat) / ((2 ^ 80 : Nat) : Rat)) ≤
   ((N_pad - 128 : Nat) : Rat) * ((u.slot : Rat) / (tierMassIdx idx : Rat)):=by
 have hnat : exM u idx * tierMassIdx idx ≤ (N_pad - 128) * u.slot * 2 ^ 80:=by
   have h:=ex_floors_ok
   match u,idx with
   | .u16,0=>exact h.1
   | .u16,1=>exact h.2.1
   | .u16,2=>exact h.2.2.1
   | .u32,0=>exact h.2.2.2.1
   | .u32,1=>exact h.2.2.2.2.1
   | .u32,2=>exact h.2.2.2.2.2.1
   | .u64,0=>exact h.2.2.2.2.2.2.1
   | .u64,1=>exact h.2.2.2.2.2.2.2.1
   | .u64,2=>exact h.2.2.2.2.2.2.2.2
   | _,_ + 3=>omega
 have hrat : (exM u idx : Rat) * (tierMassIdx idx : Rat) ≤
     ((N_pad - 128 : Nat) : Rat) * (u.slot : Rat) * ((2 ^ 80 : Nat) : Rat):=by
   have h:=Rat.natCast_le_natCast.mpr hnat
   simp only [Rat.natCast_mul] at h
   exact h
 have hden_pos : (0 : Rat) < ((2 ^ 80 : Nat) : Rat) * (tierMassIdx idx : Rat) :=
   Rat.mul_pos (by decide +kernel) (Rat.natCast_pos.mpr (tierMassIdx_pos idx))
 have hm:=rat_mul_le_mul_of_nonneg_right (rat_inv_nonneg_of_pos hden_pos) hrat
 have h280_ne : ((2 ^ 80 : Nat) : Rat) ≠ 0:=by decide +kernel
 have hY_ne : (tierMassIdx idx : Rat) ≠ 0:=rat_ne_zero_of_pos (Rat.natCast_pos.mpr (tierMassIdx_pos idx))
 have hL : (exM u idx : Rat) * (tierMassIdx idx : Rat) *
     (((2 ^ 80 : Nat) : Rat) * (tierMassIdx idx : Rat))⁻¹ =
     (exM u idx : Rat) / ((2 ^ 80 : Nat) : Rat):=by
   simp only [Rat.div_def,Rat.inv_mul_rev]
   calc (exM u idx : Rat) * (tierMassIdx idx : Rat) *
         ((tierMassIdx idx : Rat)⁻¹ * ((2 ^ 80 : Nat) : Rat)⁻¹)
       = (exM u idx : Rat) * ((tierMassIdx idx : Rat) * (tierMassIdx idx : Rat)⁻¹) *
         ((2 ^ 80 : Nat) : Rat)⁻¹ := by grind
     _=(exM u idx : Rat) * 1 * ((2 ^ 80 : Nat) : Rat)⁻¹ := by rw [Rat.mul_inv_cancel _ hY_ne]
     _=(exM u idx : Rat) * ((2 ^ 80 : Nat) : Rat)⁻¹ := by grind
 have hR : ((N_pad - 128 : Nat) : Rat) * (u.slot : Rat) * ((2 ^ 80 : Nat) : Rat) *
     (((2 ^ 80 : Nat) : Rat) * (tierMassIdx idx : Rat))⁻¹ =
     ((N_pad - 128 : Nat) : Rat) * ((u.slot : Rat) / (tierMassIdx idx : Rat)):=by
   simp only [Rat.div_def,Rat.inv_mul_rev]
   calc ((N_pad - 128 : Nat) : Rat) * (u.slot : Rat) * ((2 ^ 80 : Nat) : Rat) *
         ((tierMassIdx idx : Rat)⁻¹ * ((2 ^ 80 : Nat) : Rat)⁻¹)
       = ((N_pad - 128 : Nat) : Rat) * ((u.slot : Rat) * (tierMassIdx idx : Rat)⁻¹) *
         (((2 ^ 80 : Nat) : Rat) * ((2 ^ 80 : Nat) : Rat)⁻¹):=by grind
     _=((N_pad - 128 : Nat) : Rat) * ((u.slot : Rat) * (tierMassIdx idx : Rat)⁻¹) * 1:=by
         rw [Rat.mul_inv_cancel _ h280_ne]
     _=_:=by grind
 rw [hL,hR] at hm
 exact hm
private theorem ex_taylor89_bound (u : Owner) (idx : Nat) (hidx : idx ≤ 2) :
  1 / taylorSum 89 ((exM u idx : Rat) / ((2 ^ 80 : Nat) : Rat)) ≤
  (exR u idx : Rat) / ((2 ^ 160 : Nat) : Rat):=by
 apply taylorCheck_sound (by decide)
 have h:=ex_taylor89_ok
 match u,idx with
 | .u16,0=>exact h.1
 | .u16,1=>exact h.2.1
 | .u16,2=>exact h.2.2.1
 | .u32,0=>exact h.2.2.2.1
 | .u32,1=>exact h.2.2.2.2.1
 | .u32,2=>exact h.2.2.2.2.2.1
 | .u64,0=>exact h.2.2.2.2.2.2.1
 | .u64,1=>exact h.2.2.2.2.2.2.2.1
 | .u64,2=>exact h.2.2.2.2.2.2.2.2
 | _,_ + 3=>omega
private theorem binomPMF_endpoint_taylor (u : Owner) (idx : Nat) (hidx : idx ≤ 2)
   {q : Nat} (hq : q ≤ 128) :
   binomPMF N_pad ((u.slot : Rat) / (tierMassIdx idx : Rat)) q ≤
   (((N_pad : Rat) * ((u.slot : Rat) / (tierMassIdx idx : Rat))) ^ q / (natFact q : Rat)) *
     ((exR u idx : Rat) / ((2 ^ 160 : Nat) : Rat)):=by
 have hY_pos : (0 : Rat) < (tierMassIdx idx : Rat):=Rat.natCast_pos.mpr (tierMassIdx_pos idx)
 have hl0 : 0 ≤ (u.slot : Rat) / (tierMassIdx idx : Rat):=by
   rw [Rat.div_def]
   exact Rat.mul_nonneg Rat.natCast_nonneg (rat_inv_nonneg_of_pos hY_pos)
 have hl1 : (u.slot : Rat) / (tierMassIdx idx : Rat) ≤ 1:=by
   apply (rat_div_le_one_iff hY_pos).mpr
   exact Rat.natCast_le_natCast.mpr (Nat.le_of_lt (tierMassIdx_slot_lt u idx))
 have hx0 : 0 ≤ (exM u idx : Rat) / ((2 ^ 80 : Nat) : Rat):=by
   rw [Rat.div_def]
   exact Rat.mul_nonneg Rat.natCast_nonneg (rat_inv_nonneg_of_pos (by decide +kernel))
 exact binomPMF_le_taylor_majorant hq (by decide) hl0 hl1 hx0
   (ex_floor_bound u idx hidx) (ex_taylor89_bound u idx hidx)
private theorem prices_endpoint_check_0 (t : Tier) (u : Owner) :
   pricesCheck N_pad u.slot Y0 (exR u 0) (pricesTable t u)=true:=by
 have h:=prices_endpoints_ok
 cases t <;> cases u <;> simp only [Owner.slot,pricesTable]
 · exact h.1
 · exact h.2.2.1
 · exact h.2.2.2.2.1
 · exact h.2.2.2.2.2.2.1
 · exact h.2.2.2.2.2.2.2.2.1
 · exact h.2.2.2.2.2.2.2.2.2.2.1
private theorem prices_endpoint_check_t (t : Tier) (u : Owner) :
   pricesCheck N_pad u.slot t.massFloor (exR u t.idx) (pricesTable t u)=true:=by
 have h:=prices_endpoints_ok
 cases t <;> cases u <;> simp only [Owner.slot,Tier.massFloor,Tier.idx,pricesTable]
 · exact h.2.1
 · exact h.2.2.2.1
 · exact h.2.2.2.2.2.1
 · exact h.2.2.2.2.2.2.2.1
 · exact h.2.2.2.2.2.2.2.2.2.1
 · exact h.2.2.2.2.2.2.2.2.2.2.2
private theorem rat_div_antitone {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b:=by
  have hc : 0 < c:=by grind
  have hcross : a * b ≤ a * c:=rat_mul_le_mul_of_nonneg_left ha hbc
  have hm:=rat_mul_le_mul_of_nonneg_right (rat_inv_nonneg_of_pos (Rat.mul_pos hb hc)) hcross
  have hb_ne : b ≠ 0:=rat_ne_zero_of_pos hb
  have hc_ne : c ≠ 0:=rat_ne_zero_of_pos hc
  have hL : a * b * (b * c)⁻¹ = a / c:=by
    simp only [Rat.div_def,Rat.inv_mul_rev]
    calc a * b * (c⁻¹ * b⁻¹) = a * (b * b⁻¹) * c⁻¹ := by grind
      _=a * 1 * c⁻¹ := by rw [Rat.mul_inv_cancel _ hb_ne]
      _=a * c⁻¹ := by grind
  have hR : a * c * (b * c)⁻¹ = a / b:=by
    simp only [Rat.div_def,Rat.inv_mul_rev]
    calc a * c * (c⁻¹ * b⁻¹) = a * (c * c⁻¹) * b⁻¹ := by grind
      _=a * 1 * b⁻¹ := by rw [Rat.mul_inv_cancel _ hc_ne]
      _=a * b⁻¹ := by grind
  rw [hL,hR] at hm
  exact hm
private theorem interval_floor_nat_lo (u : Owner) :
   u.intervalFloor * Y0 ≤ N_pad * u.slot:=by
 have h:=interval_and_tail_ok
 cases u <;> simp only [Owner.intervalFloor,Owner.slot]
 · exact h.1
 · exact h.2.2.1
 · exact h.2.2.2.2.1
private theorem interval_floor_nat_hi (u : Owner) (t : Tier) :
   N_pad * u.slot ≤ (u.intervalFloor + 1) * t.massFloor:=by
 have h:=interval_and_tail_ok
 have hy:=Y2_le_tier_massFloor t
 have h1 : N_pad * u.slot ≤ (u.intervalFloor + 1) * Y2:=by
   cases u <;> simp only [Owner.intervalFloor,Owner.slot]
   · exact h.2.1
   · exact h.2.2.2.1
   · exact h.2.2.2.2.2.1
 exact Nat.le_trans h1 (Nat.mul_le_mul_left _ hy)
theorem binomPMF_le_archived_price (t : Tier) (u : Owner) {S : Rat}
    (hS_lo : (t.massFloor : Rat) ≤ S) (hS_hi : S ≤ (Y0 : Rat))
    {q : Nat} (hlo : 2 ≤ q) (hhi : q < 80) :
    binomPMF N_pad ((u.slot : Rat) / S) q ≤
    (((pricesTable t u).getD (q - 2) 0 : Nat) : Rat) / ((2 ^ 120 : Nat) : Rat):=by
  have hY0_pos : (0 : Rat) < (Y0 : Rat):=Rat.natCast_pos.mpr Y0_pos
  have hYt_pos : (0 : Rat) < (t.massFloor : Rat):=Rat.natCast_pos.mpr (tier_massFloor_pos t)
  have hS_pos : 0 < S:=by grind
  have hl_lo_pos : 0 < (u.slot : Rat) / (Y0 : Rat):=by
    rw [Rat.div_def]
    exact Rat.mul_pos (Rat.natCast_pos.mpr (owner_slot_pos u)) (Rat.inv_pos.mpr hY0_pos)
  have hl_lo_le : (u.slot : Rat) / (Y0 : Rat) ≤ (u.slot : Rat) / S :=
    rat_div_antitone Rat.natCast_nonneg hS_pos hS_hi
  have hl_hi_le : (u.slot : Rat) / S ≤ (u.slot : Rat) / (t.massFloor : Rat) :=
    rat_div_antitone Rat.natCast_nonneg hYt_pos hS_lo
  have hl_hi_lt1 : (u.slot : Rat) / (t.massFloor : Rat) < 1:=by
    have hlt : (u.slot : Rat) < (t.massFloor : Rat):=by
      have : u.slot < t.massFloor:=by
        have h1:=owner_slot_le_36 u
        have h2:=interval_and_tail_ok.2.2.2.2.2.2.2.2
        have h3:=Y2_le_tier_massFloor t
        omega
      exact Rat.natCast_lt_natCast.mpr this
    have hinv_pos : 0 < (t.massFloor : Rat)⁻¹ := Rat.inv_pos.mpr hYt_pos
    have hm : (u.slot : Rat) * (t.massFloor : Rat)⁻¹ < (t.massFloor : Rat) * (t.massFloor : Rat)⁻¹ := by
      have hdiff : 0 < ((t.massFloor : Rat) - (u.slot : Rat)) * (t.massFloor : Rat)⁻¹ :=
        Rat.mul_pos (by grind) hinv_pos
      grind
    rw [Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hYt_pos)] at hm
    rw [Rat.div_def]
    exact hm
  have hk1 : (u.intervalFloor : Rat) ≤ (N_pad : Rat) * ((u.slot : Rat) / (Y0 : Rat)):=by
    have hnat:=Rat.natCast_le_natCast.mpr (interval_floor_nat_lo u)
    rw [Rat.natCast_mul,Rat.natCast_mul] at hnat
    have hm:=rat_mul_le_mul_of_nonneg_right (rat_inv_nonneg_of_pos hY0_pos) hnat
    have hL : (u.intervalFloor : Rat) * (Y0 : Rat) * (Y0 : Rat)⁻¹ = (u.intervalFloor : Rat):=by
      rw [Rat.mul_assoc,Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hY0_pos),Rat.mul_one]
    rw [hL] at hm
    simp only [Rat.div_def]
    grind
  have hk2 : (N_pad : Rat) * ((u.slot : Rat) / (t.massFloor : Rat)) ≤ ((u.intervalFloor + 1 : Nat) : Rat):=by
    have hnat:=Rat.natCast_le_natCast.mpr (interval_floor_nat_hi u t)
    rw [Rat.natCast_mul,Rat.natCast_mul] at hnat
    have hm:=rat_mul_le_mul_of_nonneg_right (rat_inv_nonneg_of_pos hYt_pos) hnat
    have hR : ((u.intervalFloor + 1 : Nat) : Rat) * (t.massFloor : Rat) * (t.massFloor : Rat)⁻¹ =
        ((u.intervalFloor + 1 : Nat) : Rat):=by
      rw [Rat.mul_assoc,Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hYt_pos),Rat.mul_one]
    rw [hR] at hm
    simp only [Rat.div_def]
    grind
  have hB_lo : binomPMF N_pad ((u.slot : Rat) / (Y0 : Rat)) q ≤
      (((pricesTable t u).getD (q - 2) 0 : Nat) : Rat) / ((2 ^ 120 : Nat) : Rat):=by
    have h1:=binomPMF_endpoint_taylor u 0 (by decide) (by omega : q ≤ 128)
    simp only [tierMassIdx] at h1
    have h2:=pricesCheck_sound Y0_pos (prices_endpoint_check_0 t u) q hlo
      (by rw [pricesTable_length]; omega)
    grind
  have hB_hi : binomPMF N_pad ((u.slot : Rat) / (t.massFloor : Rat)) q ≤
      (((pricesTable t u).getD (q - 2) 0 : Nat) : Rat) / ((2 ^ 120 : Nat) : Rat):=by
    have ht_eq : tierMassIdx t.idx=t.massFloor:=by cases t <;> rfl
    have ht_idx : t.idx ≤ 2:=by cases t <;> decide
    have h1:=binomPMF_endpoint_taylor u t.idx ht_idx (by omega : q ≤ 128)
    rw [ht_eq] at h1
    have h2:=pricesCheck_sound (tier_massFloor_pos t) (prices_endpoint_check_t t u) q hlo
      (by rw [pricesTable_length]; omega)
    grind
  exact binomPMF_endpoint_bound (by unfold N_pad; omega) hl_lo_pos hl_lo_le hl_hi_le hl_hi_lt1
    hk1 hk2 hB_lo hB_hi
theorem archived_weight_dominates (t : Tier) (u : Owner) {S : Rat} {eligPos : Nat}
    (hS_lo : (t.massFloor : Rat) ≤ S) (hS_hi : S ≤ (Y0 : Rat))
    (hPos : eligPos ≤ u.fullPos) {q : Nat} (hlo : 2 ≤ q) (hhi : q < 80) :
    0 ≤ ((eligPos : Rat) * (u.slot : Rat) / (Y0 : Rat)) * binomPMF N_pad ((u.slot : Rat) / S) q ∧
    ((eligPos : Rat) * (u.slot : Rat) / (Y0 : Rat)) * binomPMF N_pad ((u.slot : Rat) / S) q ≤
      archivedWeight t u q:=by
  have hY0_pos : (0 : Rat) < (Y0 : Rat):=Rat.natCast_pos.mpr Y0_pos
  have hYt_pos : (0 : Rat) < (t.massFloor : Rat):=Rat.natCast_pos.mpr (tier_massFloor_pos t)
  have hS_pos : 0 < S:=by grind
  have hl0 : 0 ≤ (u.slot : Rat) / S:=by
    rw [Rat.div_def]
    exact Rat.mul_nonneg Rat.natCast_nonneg (rat_inv_nonneg_of_pos hS_pos)
  have hl1 : (u.slot : Rat) / S ≤ 1:=by
    have hle : (u.slot : Rat) / S ≤ (u.slot : Rat) / (t.massFloor : Rat) :=
      rat_div_antitone Rat.natCast_nonneg hYt_pos hS_lo
    have hlt : (u.slot : Rat) / (t.massFloor : Rat) ≤ 1:=by
      apply (rat_div_le_one_iff hYt_pos).mpr
      have : u.slot ≤ t.massFloor:=by
        have h1:=owner_slot_le_36 u
        have h2:=interval_and_tail_ok.2.2.2.2.2.2.2.2
        have h3:=Y2_le_tier_massFloor t
        omega
      exact Rat.natCast_le_natCast.mpr this
    grind
  have hpmf_nn : 0 ≤ binomPMF N_pad ((u.slot : Rat) / S) q:=binomPMF_nonneg N_pad hl0 hl1 q
  have hshare_nn : 0 ≤ (eligPos : Rat) * (u.slot : Rat) / (Y0 : Rat):=by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
      (rat_inv_nonneg_of_pos hY0_pos)
  have hshare_le : (eligPos : Rat) * (u.slot : Rat) / (Y0 : Rat) ≤
      (u.fullPos : Rat) * (u.slot : Rat) / (t.massFloor : Rat):=by
    have hnum_le : (eligPos : Rat) * (u.slot : Rat) ≤ (u.fullPos : Rat) * (u.slot : Rat) :=
      rat_mul_le_mul_of_nonneg_right Rat.natCast_nonneg (Rat.natCast_le_natCast.mpr hPos)
    have h1 : (eligPos : Rat) * (u.slot : Rat) / (Y0 : Rat) ≤
        (u.fullPos : Rat) * (u.slot : Rat) / (Y0 : Rat):=by
      rw [Rat.div_def,Rat.div_def]
      exact rat_mul_le_mul_of_nonneg_right (rat_inv_nonneg_of_pos hY0_pos) hnum_le
    have h2 : (u.fullPos : Rat) * (u.slot : Rat) / (Y0 : Rat) ≤
        (u.fullPos : Rat) * (u.slot : Rat) / (t.massFloor : Rat) :=
      rat_div_antitone (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) hYt_pos
        (Rat.natCast_le_natCast.mpr (tier_massFloor_le_Y0 t))
    grind
  have hpmf_le:=binomPMF_le_archived_price t u hS_lo hS_hi hlo hhi
  constructor
  · exact Rat.mul_nonneg hshare_nn hpmf_nn
  · unfold archivedWeight
    exact rat_mul_le_mul_both hshare_nn hshare_le hpmf_nn hpmf_le
theorem archived_class_low_eq_natDot (t : Tier) (u : Owner) :
  sumIco (fun q=>archivedWeight t u q * rowUpper u q) 2 80 =
  (((u.fullPos * u.slot * natDot (rowSums u) (pricesTable t u) : Nat) : Rat) /
   (((2 ^ 420 : Nat) : Rat) * (t.massFloor : Rat))):=by
 have hpow420 : ((2 ^ 420 : Nat) : Rat)=((2 ^ 120 : Nat) : Rat) * ((2 ^ 300 : Nat) : Rat):=by
  rw [← Rat.natCast_mul,← Nat.pow_add]
 have hcongr :
   sumIco (fun q=>archivedWeight t u q * rowUpper u q) 2 80 =
   sumIco (fun q =>
    ((u.fullPos : Rat) * (u.slot : Rat) / (((2 ^ 420 : Nat) : Rat) * (t.massFloor : Rat))) *
    ((((rowSums u).getD (q - 2) 0 : Nat) : Rat) *
     (((pricesTable t u).getD (q - 2) 0 : Nat) : Rat))) 2 80:=by
  unfold sumIco
  apply sumRange_congr
  intro k _
  unfold archivedWeight rowUpper
  rw [hpow420]
  simp only [Rat.div_def,Rat.inv_mul_rev]
  grind
 rw [hcongr,sumIco_mul_left]
 have hlen : (rowSums u).length=(pricesTable t u).length:=by
  rw [rowSums_length,pricesTable_length]
 have h80 : (80 : Nat)=2 + (rowSums u).length:=by rw [rowSums_length]
 rw [h80,sumIco_getD_mul_eq_natDot (rowSums u) (pricesTable t u) 2 hlen]
 simp only [Rat.natCast_mul,Rat.div_def]
 grind
theorem class_tail_sum_le (t : Tier) (u : Owner) {S : Rat}
    (hS_lo : (t.massFloor : Rat) ≤ S)
    {f : Nat→ Rat} (hf : ∀ q,80 ≤ q→ q ≤ N_pad→ f q ≤ lastEdgeCap q) :
    sumIco (fun q=>binomPMF N_pad ((u.slot : Rat) / S) q * f q) 80 (N_pad + 1) ≤
    (((N_pad * u.slot) ^ 80 * exR u t.idx : Nat) : Rat) /
      (((2 ^ 160 : Nat) : Rat) * 80 * (natFact 80 : Rat) * (t.massFloor : Rat) ^ 80):=by
  have hYt_pos : (0 : Rat) < (t.massFloor : Rat):=Rat.natCast_pos.mpr (tier_massFloor_pos t)
  have hY2_pos : (0 : Rat) < (Y2 : Rat):=Rat.natCast_pos.mpr (by have:=frozen_params_ok; omega)
  have hS_pos : 0 < S:=by grind
  have hl_pos : 0 < (u.slot : Rat) / S:=by
    rw [Rat.div_def]
    exact Rat.mul_pos (Rat.natCast_pos.mpr (owner_slot_pos u)) (Rat.inv_pos.mpr hS_pos)
  have hl_le_t : (u.slot : Rat) / S ≤ (u.slot : Rat) / (t.massFloor : Rat) :=
    rat_div_antitone Rat.natCast_nonneg hYt_pos hS_lo
  have hl_le_hi : (u.slot : Rat) / S ≤ (36 : Rat) / (Y2 : Rat):=by
    have h1 : (u.slot : Rat) / (t.massFloor : Rat) ≤ (36 : Rat) / (t.massFloor : Rat):=by
      rw [Rat.div_def,Rat.div_def]
      exact rat_mul_le_mul_of_nonneg_right (rat_inv_nonneg_of_pos hYt_pos)
        (Rat.natCast_le_natCast.mpr (owner_slot_le_36 u))
    have h2 : (36 : Rat) / (t.massFloor : Rat) ≤ (36 : Rat) / (Y2 : Rat) :=
      rat_div_antitone (by decide +kernel) hY2_pos
        (Rat.natCast_le_natCast.mpr (Y2_le_tier_massFloor t))
    grind
  have hl_hi_lt1 : (36 : Rat) / (Y2 : Rat) < 1:=by
    have hlt : (36 : Rat) < (Y2 : Rat):=Rat.natCast_lt_natCast.mpr interval_and_tail_ok.2.2.2.2.2.2.2.2
    have hinv_pos : 0 < (Y2 : Rat)⁻¹ := Rat.inv_pos.mpr hY2_pos
    have hm : (36 : Rat) * (Y2 : Rat)⁻¹ < (Y2 : Rat) * (Y2 : Rat)⁻¹ := by
      have : 0 < ((Y2 : Rat) - 36) * (Y2 : Rat)⁻¹ := Rat.mul_pos (by grind) hinv_pos
      grind
    rw [Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hY2_pos)] at hm
    rw [Rat.div_def]
    exact hm
  have hl_t_lt1 : (u.slot : Rat) / (t.massFloor : Rat) < 1:=by
    have h1 : (u.slot : Rat) / (t.massFloor : Rat) ≤ (36 : Rat) / (Y2 : Rat):=by
      have ha : (u.slot : Rat) / (t.massFloor : Rat) ≤ (36 : Rat) / (t.massFloor : Rat):=by
        rw [Rat.div_def,Rat.div_def]
        exact rat_mul_le_mul_of_nonneg_right (rat_inv_nonneg_of_pos hYt_pos)
          (Rat.natCast_le_natCast.mpr (owner_slot_le_36 u))
      have hb : (36 : Rat) / (t.massFloor : Rat) ≤ (36 : Rat) / (Y2 : Rat) :=
        rat_div_antitone (by decide +kernel) hY2_pos
          (Rat.natCast_le_natCast.mpr (Y2_le_tier_massFloor t))
      grind
    grind
  have hpeak80 : (N_pad : Rat) * ((u.slot : Rat) / (t.massFloor : Rat)) ≤ (80 : Rat):=by
    have hnat : N_pad * u.slot ≤ 80 * t.massFloor:=by
      have h1 : N_pad * u.slot ≤ N_pad * 36:=Nat.mul_le_mul_left _ (owner_slot_le_36 u)
      have h2:=interval_and_tail_ok.2.2.2.2.2.2.2.1
      have h3 : 80 * Y2 ≤ 80 * t.massFloor:=Nat.mul_le_mul_left _ (Y2_le_tier_massFloor t)
      omega
    have hrat:=Rat.natCast_le_natCast.mpr hnat
    rw [Rat.natCast_mul,Rat.natCast_mul] at hrat
    have hm:=rat_mul_le_mul_of_nonneg_right (rat_inv_nonneg_of_pos hYt_pos) hrat
    have hR : ((80 : Nat) : Rat) * (t.massFloor : Rat) * (t.massFloor : Rat)⁻¹ = (80 : Rat):=by
      rw [Rat.mul_assoc,Rat.mul_inv_cancel _ (rat_ne_zero_of_pos hYt_pos),Rat.mul_one]
      rfl
    rw [hR] at hm
    simp only [Rat.div_def]
    grind
  let A : Rat :=
    (((N_pad : Rat) * ((u.slot : Rat) / (t.massFloor : Rat))) ^ 80 / (natFact 80 : Rat)) *
      ((exR u t.idx : Rat) / ((2 ^ 160 : Nat) : Rat))
  have hA_nn : 0 ≤ A:=by
    apply Rat.mul_nonneg
    · rw [Rat.div_def]
      apply Rat.mul_nonneg
      · exact rat_pow_nonneg (Rat.mul_nonneg Rat.natCast_nonneg
          (by rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (rat_inv_nonneg_of_pos hYt_pos))) 80
      · exact rat_inv_nonneg_of_pos (Rat.natCast_pos.mpr (natFact_pos 80))
    · rw [Rat.div_def]
      exact Rat.mul_nonneg Rat.natCast_nonneg (rat_inv_nonneg_of_pos (by decide +kernel))
  have hp80 : binomPMF N_pad ((u.slot : Rat) / S) 80 ≤ A:=by
    have hinc := binomPMF_mono_inc (by unfold N_pad; omega : 80 ≤ N_pad)
      hl_pos hl_le_t hl_t_lt1 hpeak80
    have ht_eq : tierMassIdx t.idx=t.massFloor:=by cases t <;> rfl
    have ht_idx : t.idx ≤ 2:=by cases t <;> decide
    have htay:=binomPMF_endpoint_taylor u t.idx ht_idx (by decide : 80 ≤ 128)
    rw [ht_eq] at htay
    grind
  have hratio_le :
      ((N_pad - 80 : Nat) : Rat) / ((80 + 1 : Nat) : Rat) *
        (((36 : Rat) / (Y2 : Rat)) / (1 - (36 : Rat) / (Y2 : Rat))) ≤ 1 / 5:=by
    decide +kernel
  have hstep : ∀ q,80 ≤ q→ q < N_pad→
      binomPMF N_pad ((u.slot : Rat) / S) (q + 1) ≤
      (1 / 5) * binomPMF N_pad ((u.slot : Rat) / S) q:=fun q hq _ =>
    binomPMF_succ_ratio_le hq (by grind) hl_le_hi hl_hi_lt1 hratio_le (by decide +kernel)
  have htail := last_edge_tail_bound (N := N_pad) (by unfold N_pad; omega) hA_nn hp80
    (fun q _ _=>binomPMF_nonneg N_pad (by grind) (by grind) q) hstep hf
  have hA_eq :
      (1 / 80) * A =
      (((N_pad * u.slot) ^ 80 * exR u t.idx : Nat) : Rat) /
        (((2 ^ 160 : Nat) : Rat) * 80 * (natFact 80 : Rat) * (t.massFloor : Rat) ^ 80):=by
    dsimp only [A]
    rw [Rat.natCast_mul,rat_natCast_pow (N_pad * u.slot) 80,Rat.natCast_mul,
        rat_mul_pow,rat_mul_pow,rat_div_pow]
    exact rat_tail_reassoc _ _ _ _ _ _
  rw [hA_eq] at htail
  exact htail
theorem classExtraCharge_le (t : Tier) (u : Owner) {S : Rat} {eligPos : Nat}
    {extra : Nat→ Rat}
    (hS_lo : (t.massFloor : Rat) ≤ S) (hS_hi : S ≤ (Y0 : Rat))
    (hPos : eligPos ≤ u.fullPos)
    (hBase0 : extra 0=0)
    (hBase1 : extra 1=0)
    (hLow : ∀ q,2 ≤ q→ q < 80→ 0 ≤ extra q∧extra q ≤ rowUpper u q)
    (hTail : ∀ q,80 ≤ q→ q ≤ N_pad→ extra q ≤ lastEdgeCap q) :
    Z_A150 * ((eligPos : Rat) * (u.slot : Rat) / (Y0 : Rat)) *
      sumRange (fun q=>binomPMF N_pad ((u.slot : Rat) / S) q * extra q) (N_pad + 1) ≤
    Z_A150 * (((u.fullPos * u.slot * natDot (rowSums u) (pricesTable t u) : Nat) : Rat) /
      (((2 ^ 420 : Nat) : Rat) * (t.massFloor : Rat))) +
    Z_A150 * (((u.fullPos * u.slot * (N_pad * u.slot) ^ 80 * exR u t.idx : Nat) : Rat) /
      (((2 ^ 160 : Nat) : Rat) * 80 * (natFact 80 : Rat) * (t.massFloor : Rat) ^ 81)):=by
  rw [sumRange_split_two_eighty _ N_pad (by unfold N_pad; omega)]
  rw [hBase0,hBase1,rat_mul_zero_drop]
  have hY0_pos : (0 : Rat) < (Y0 : Rat):=Rat.natCast_pos.mpr Y0_pos
  have hYt_pos : (0 : Rat) < (t.massFloor : Rat):=Rat.natCast_pos.mpr (tier_massFloor_pos t)
  have hshare_nn : 0 ≤ (eligPos : Rat) * (u.slot : Rat) / (Y0 : Rat):=by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
      (rat_inv_nonneg_of_pos hY0_pos)
  have hshare_le : (eligPos : Rat) * (u.slot : Rat) / (Y0 : Rat) ≤
      (u.fullPos : Rat) * (u.slot : Rat) / (t.massFloor : Rat):=by
    have hnum_le : (eligPos : Rat) * (u.slot : Rat) ≤ (u.fullPos : Rat) * (u.slot : Rat) :=
      rat_mul_le_mul_of_nonneg_right Rat.natCast_nonneg (Rat.natCast_le_natCast.mpr hPos)
    have h1 : (eligPos : Rat) * (u.slot : Rat) / (Y0 : Rat) ≤
        (u.fullPos : Rat) * (u.slot : Rat) / (Y0 : Rat):=by
      rw [Rat.div_def,Rat.div_def]
      exact rat_mul_le_mul_of_nonneg_right (rat_inv_nonneg_of_pos hY0_pos) hnum_le
    have h2 : (u.fullPos : Rat) * (u.slot : Rat) / (Y0 : Rat) ≤
        (u.fullPos : Rat) * (u.slot : Rat) / (t.massFloor : Rat) :=
      rat_div_antitone (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) hYt_pos
        (Rat.natCast_le_natCast.mpr (tier_massFloor_le_Y0 t))
    grind
  have hlow_part :
      ((eligPos : Rat) * (u.slot : Rat) / (Y0 : Rat)) *
        sumIco (fun q=>binomPMF N_pad ((u.slot : Rat) / S) q * extra q) 2 80 ≤
      (((u.fullPos * u.slot * natDot (rowSums u) (pricesTable t u) : Nat) : Rat) /
        (((2 ^ 420 : Nat) : Rat) * (t.massFloor : Rat))):=by
    rw [← sumIco_mul_left]
    have hrew :
        sumIco (fun q=>((eligPos : Rat) * (u.slot : Rat) / (Y0 : Rat)) *
          (binomPMF N_pad ((u.slot : Rat) / S) q * extra q)) 2 80 =
        sumIco (fun q=>(((eligPos : Rat) * (u.slot : Rat) / (Y0 : Rat)) *
          binomPMF N_pad ((u.slot : Rat) / S) q) * extra q) 2 80:=by
      unfold sumIco
      apply sumRange_congr
      intro _ _
      grind
    rw [hrew,← archived_class_low_eq_natDot]
    exact sumIco_weighted_le_both
      (fun q hlo hhi=>archived_weight_dominates t u hS_lo hS_hi hPos hlo hhi)
      (fun q hlo hhi=>hLow q hlo hhi)
  have htail_part :
      ((eligPos : Rat) * (u.slot : Rat) / (Y0 : Rat)) *
        sumIco (fun q=>binomPMF N_pad ((u.slot : Rat) / S) q * extra q) 80 (N_pad + 1) ≤
      (((u.fullPos * u.slot * (N_pad * u.slot) ^ 80 * exR u t.idx : Nat) : Rat) /
        (((2 ^ 160 : Nat) : Rat) * 80 * (natFact 80 : Rat) * (t.massFloor : Rat) ^ 81)):=by
    have ht1:=class_tail_sum_le t u hS_lo hTail
    have hstep1:=rat_mul_le_mul_of_nonneg_left hshare_nn ht1
    have ht_rhs_nn : 0 ≤ (((N_pad * u.slot) ^ 80 * exR u t.idx : Nat) : Rat) /
        (((2 ^ 160 : Nat) : Rat) * 80 * (natFact 80 : Rat) * (t.massFloor : Rat) ^ 80):=by
      rw [Rat.div_def]
      apply Rat.mul_nonneg Rat.natCast_nonneg
      apply rat_inv_nonneg_of_pos
      apply Rat.mul_pos
      · apply Rat.mul_pos
        · exact Rat.mul_pos (by decide +kernel) (by decide +kernel)
        · exact Rat.natCast_pos.mpr (natFact_pos 80)
      · exact rat_pow_pos hYt_pos 80
    have hstep2:=rat_mul_le_mul_of_nonneg_right ht_rhs_nn hshare_le
    have hcomb :
        ((u.fullPos : Rat) * (u.slot : Rat) / (t.massFloor : Rat)) *
          ((((N_pad * u.slot) ^ 80 * exR u t.idx : Nat) : Rat) /
            (((2 ^ 160 : Nat) : Rat) * 80 * (natFact 80 : Rat) * (t.massFloor : Rat) ^ 80)) =
        (((u.fullPos * u.slot * (N_pad * u.slot) ^ 80 * exR u t.idx : Nat) : Rat) /
          (((2 ^ 160 : Nat) : Rat) * 80 * (natFact 80 : Rat) * (t.massFloor : Rat) ^ 81)):=by
      have hpow81 : (t.massFloor : Rat) ^ 81=(t.massFloor : Rat) ^ 80 * (t.massFloor : Rat) :=
        Rat.pow_succ (t.massFloor : Rat) 80
      rw [hpow81,
          Rat.natCast_mul ((N_pad * u.slot) ^ 80) (exR u t.idx),
          Rat.natCast_mul (u.fullPos * u.slot * (N_pad * u.slot) ^ 80) (exR u t.idx),
          Rat.natCast_mul (u.fullPos * u.slot) ((N_pad * u.slot) ^ 80),
          Rat.natCast_mul u.fullPos u.slot]
      exact rat_tail_mul_share _ _ _ _ _ _ _ _
    rw [hcomb] at hstep2
    exact rat_le_trans hstep1 hstep2
  exact rat_mul_add_le z_a150_nonneg hlow_part htail_part
theorem tier_frozen_total_le (t : Tier) :
   tierLowBound t + tierTailBound t ≤ t.displayUp18∧t.displayUp18 < t.alloc:=by
 constructor
 · unfold tierLowBound tierTailBound Z_A150 Tier.displayUp18
   cases t
   · exact cleared_total_le (tier_massFloor_pos .strong) tier1_total_nat_ok
   · exact cleared_total_le (tier_massFloor_pos .weak) tier2_total_nat_ok
 · cases t
   · exact frozen_params_ok.2.2.2.2.2.2.1
   · exact frozen_params_ok.2.2.2.2.2.2.2
theorem totalExtraCharge_le_row (t : Tier) {S : Rat} {eligPos : Owner→ Nat}
    {extra : Owner→ Nat→ Rat}
    (hS_lo : (t.massFloor : Rat) ≤ S) (hS_hi : S ≤ (Y0 : Rat))
    (hPos : ∀ u : Owner,eligPos u ≤ u.fullPos)
    (hBase0 : ∀ u : Owner,extra u 0=0)
    (hBase1 : ∀ u : Owner,extra u 1=0)
    (hLow : ∀ u : Owner,∀ q,2 ≤ q→ q < 80→ 0 ≤ extra u q∧extra u q ≤ rowUpper u q)
    (hTail : ∀ u : Owner,∀ q,80 ≤ q→ q ≤ N_pad→ extra u q ≤ lastEdgeCap q) :
    totalExtraCharge S eligPos extra ≤ tierLowBound t + tierTailBound t ∧
    totalExtraCharge S eligPos extra ≤ t.displayUp18 ∧
    totalExtraCharge S eligPos extra < t.alloc:=by
  have h16:=classExtraCharge_le t .u16 hS_lo hS_hi (hPos .u16)
    (hBase0 .u16) (hBase1 .u16) (hLow .u16) (hTail .u16)
  have h32:=classExtraCharge_le t .u32 hS_lo hS_hi (hPos .u32)
    (hBase0 .u32) (hBase1 .u32) (hLow .u32) (hTail .u32)
  have h64:=classExtraCharge_le t .u64 hS_lo hS_hi (hPos .u64)
    (hBase0 .u64) (hBase1 .u64) (hLow .u64) (hTail .u64)
  have hlow_sum :
      Z_A150 * (((Owner.u16.fullPos * Owner.u16.slot *
        natDot (rowSums .u16) (pricesTable t .u16) : Nat) : Rat) /
        (((2 ^ 420 : Nat) : Rat) * (t.massFloor : Rat))) +
      Z_A150 * (((Owner.u32.fullPos * Owner.u32.slot *
        natDot (rowSums .u32) (pricesTable t .u32) : Nat) : Rat) /
        (((2 ^ 420 : Nat) : Rat) * (t.massFloor : Rat))) +
      Z_A150 * (((Owner.u64.fullPos * Owner.u64.slot *
        natDot (rowSums .u64) (pricesTable t .u64) : Nat) : Rat) /
        (((2 ^ 420 : Nat) : Rat) * (t.massFloor : Rat))) =
      tierLowBound t:=by
    unfold tierLowBound tierLowNum
    rw [Rat.natCast_add,Rat.natCast_add]
    exact rat_z_sum3 _ _ _ _ _
  have htail_sum :
      Z_A150 * (((Owner.u16.fullPos * Owner.u16.slot *
        (N_pad * Owner.u16.slot) ^ 80 * exR .u16 t.idx : Nat) : Rat) /
        (((2 ^ 160 : Nat) : Rat) * 80 * (natFact 80 : Rat) * (t.massFloor : Rat) ^ 81)) +
      Z_A150 * (((Owner.u32.fullPos * Owner.u32.slot *
        (N_pad * Owner.u32.slot) ^ 80 * exR .u32 t.idx : Nat) : Rat) /
        (((2 ^ 160 : Nat) : Rat) * 80 * (natFact 80 : Rat) * (t.massFloor : Rat) ^ 81)) +
      Z_A150 * (((Owner.u64.fullPos * Owner.u64.slot *
        (N_pad * Owner.u64.slot) ^ 80 * exR .u64 t.idx : Nat) : Rat) /
        (((2 ^ 160 : Nat) : Rat) * 80 * (natFact 80 : Rat) * (t.massFloor : Rat) ^ 81)) =
      tierTailBound t:=by
    unfold tierTailBound tierTailNum
    rw [Rat.natCast_add,Rat.natCast_add]
    exact rat_z_sum3 _ _ _ _ _
  have htot : totalExtraCharge S eligPos extra ≤ tierLowBound t + tierTailBound t:=by
    unfold totalExtraCharge classExtraCharge
    exact rat_add3_le_pair h16 h32 h64 hlow_sum htail_sum
  have hf:=tier_frozen_total_le t
  exact ⟨htot,rat_le_trans htot hf.1,rat_lt_of_le_of_lt (rat_le_trans htot hf.1) hf.2⟩
private theorem ratSum_partition_owner {Pos : Type} (E : List Pos) (ownerOf : Pos→ Owner)
    (f : Pos→ Rat) :
    ratSum (E.map f) =
    ratSum ((E.filter fun p=>ownerOf p == .u16).map f) +
    ratSum ((E.filter fun p=>ownerOf p == .u32).map f) +
    ratSum ((E.filter fun p=>ownerOf p == .u64).map f):=by
  induction E with
  | nil=>simp [ratSum]; grind
  | cons p ps ih =>
    simp only [List.map_cons,ratSum,List.filter_cons]
    cases ownerOf p <;> simp only [beq_self_eq_true,if_true,List.map_cons,ratSum] <;> grind
theorem per_position_extra_bound {Pos : Type} (t : Tier) (E : List Pos) (ownerOf : Pos→ Owner)
    {S : Rat} {extraPos : Pos→ Nat→ Rat}
    (hS_lo : (t.massFloor : Rat) ≤ S) (hS_hi : S ≤ (Y0 : Rat))
    (hPos : ∀ u : Owner,(E.filter fun p=>ownerOf p == u).length ≤ u.fullPos)
    (hBase0 : ∀ p ∈ E,extraPos p 0=0)
    (hBase1 : ∀ p ∈ E,extraPos p 1=0)
    (hLow : ∀ p ∈ E,∀ q,2 ≤ q→ q < 80→
      0 ≤ extraPos p q∧extraPos p q ≤ rowUpper (ownerOf p) q)
    (hTail : ∀ p ∈ E,∀ q,80 ≤ q→ q ≤ N_pad→ extraPos p q ≤ lastEdgeCap q) :
    maskExtraCharge E ownerOf S extraPos ≤ t.displayUp18 ∧
    maskExtraCharge E ownerOf S extraPos < t.alloc:=by
  let satExtra : Owner → Nat → Rat := fun u q =>
    if q < 2 then 0 else if q < 80 then rowUpper u q else lastEdgeCap q
  let eligPos : Owner→ Nat:=fun u=>(E.filter fun p=>ownerOf p == u).length
  have hY0_pos : (0 : Rat) < (Y0 : Rat):=Rat.natCast_pos.mpr Y0_pos
  have hYt_pos : (0 : Rat) < (t.massFloor : Rat):=Rat.natCast_pos.mpr (tier_massFloor_pos t)
  have hS_pos : 0 < S:=by grind
  have hclass_le : ∀ u : Owner,
      ratSum ((E.filter fun p=>ownerOf p == u).map fun p =>
        Z_A150 * ((ownerOf p).slot : Rat) / (Y0 : Rat) *
          sumRange (fun q=>binomPMF N_pad (((ownerOf p).slot : Rat) / S) q * extraPos p q)
            (N_pad + 1)) ≤
      classExtraCharge S eligPos satExtra u:=by
    intro u
    have hcoeff_nn : 0 ≤ Z_A150 * (u.slot : Rat) / (Y0 : Rat):=by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.mul_nonneg z_a150_nonneg Rat.natCast_nonneg)
        (rat_inv_nonneg_of_pos hY0_pos)
    have hl0 : 0 ≤ (u.slot : Rat) / S:=by
      rw [Rat.div_def]
      exact Rat.mul_nonneg Rat.natCast_nonneg (rat_inv_nonneg_of_pos hS_pos)
    have hl1 : (u.slot : Rat) / S ≤ 1:=by
      have h1:=rat_div_antitone Rat.natCast_nonneg hYt_pos hS_lo (a:=(u.slot : Rat))
      have h2 : (u.slot : Rat) / (t.massFloor : Rat) ≤ 1:=by
        apply (rat_div_le_one_iff hYt_pos).mpr
        have : u.slot ≤ t.massFloor:=by
          have ha:=owner_slot_le_36 u
          have hb:=interval_and_tail_ok.2.2.2.2.2.2.2.2
          have hc:=Y2_le_tier_massFloor t
          omega
        exact Rat.natCast_le_natCast.mpr this
      grind
    have hpoint : ∀ p ∈ E.filter (fun p=>ownerOf p == u),
        Z_A150 * ((ownerOf p).slot : Rat) / (Y0 : Rat) *
          sumRange (fun q=>binomPMF N_pad (((ownerOf p).slot : Rat) / S) q * extraPos p q)
            (N_pad + 1) ≤
        Z_A150 * (u.slot : Rat) / (Y0 : Rat) *
          sumRange (fun q=>binomPMF N_pad ((u.slot : Rat) / S) q * satExtra u q) (N_pad + 1):=by
      intro p hp
      have hp_mem : p ∈ E:=(List.mem_filter.mp hp).1
      have hp_u : ownerOf p=u:=beq_iff_eq.mp (List.mem_filter.mp hp).2
      rw [hp_u]
      apply rat_mul_le_mul_of_nonneg_left hcoeff_nn
      apply sumRange_le
      intro q hq
      apply rat_mul_le_mul_of_nonneg_left (binomPMF_nonneg N_pad hl0 hl1 q)
      dsimp only [satExtra]
      by_cases hq2 : q < 2
      · rw [if_pos hq2]
        have hcases : q=0∨q=1:=by omega
        rcases hcases with rfl | rfl
        · rw [hBase0 p hp_mem]; exact Rat.le_refl
        · rw [hBase1 p hp_mem]; exact Rat.le_refl
      · rw [if_neg hq2]
        by_cases hq80 : q < 80
        · rw [if_pos hq80]
          have h:=(hLow p hp_mem q (by omega) hq80).2
          rw [hp_u] at h
          exact h
        · rw [if_neg hq80]
          exact hTail p hp_mem q (by omega) (by omega)
    have hsum_le:=ratSum_map_le (E.filter fun p=>ownerOf p == u) _ _ hpoint
    rw [ratSum_map_const] at hsum_le
    unfold classExtraCharge
    dsimp only [eligPos]
    have heq :
        ((E.filter fun p=>ownerOf p == u).length : Rat) *
          (Z_A150 * (u.slot : Rat) / (Y0 : Rat) *
            sumRange (fun q=>binomPMF N_pad ((u.slot : Rat) / S) q * satExtra u q)
              (N_pad + 1)) =
        Z_A150 * (((E.filter fun p=>ownerOf p == u).length : Rat) * (u.slot : Rat) / (Y0 : Rat)) *
          sumRange (fun q=>binomPMF N_pad ((u.slot : Rat) / S) q * satExtra u q)
            (N_pad + 1):=by
      simp only [Rat.div_def]
      grind
    rw [heq] at hsum_le
    exact hsum_le
  have hpart : maskExtraCharge E ownerOf S extraPos ≤ totalExtraCharge S eligPos satExtra:=by
    unfold maskExtraCharge totalExtraCharge
    rw [ratSum_partition_owner E ownerOf]
    exact rat_add_le_add (rat_add_le_add (hclass_le .u16) (hclass_le .u32)) (hclass_le .u64)
  have hsat:=totalExtraCharge_le_row t (S:=S) (eligPos:=eligPos) (extra:=satExtra)
    hS_lo hS_hi hPos
    (fun _=>rfl) (fun _=>rfl)
    (fun u q hlo hhi=>by
      dsimp only [satExtra]
      rw [if_neg (by omega),if_pos hhi]
      exact ⟨by unfold rowUpper; rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (rat_inv_nonneg_of_pos (Rat.natCast_pos.mpr (Nat.pow_pos (a:=2) (n:=300) (by decide)))),Rat.le_refl⟩)
    (fun u q hlo _=>by
      dsimp only [satExtra]
      rw [if_neg (by omega),if_neg (by omega)]
      exact Rat.le_refl)
  exact ⟨rat_le_trans hpart hsat.2.1,rat_lt_of_le_of_lt hpart hsat.2.2⟩
def satExtra (u : Owner) (q : Nat) : Rat :=
 if q < 2 then 0 else if q < 80 then rowUpper u q else lastEdgeCap q
end A156.C4
end
section
namespace A156.Bill17.Count
inductive Kind where
 | first | bulk | end_
 deriving DecidableEq,Repr
def kind (k : Nat) : Kind:=if k=0 then .end_ else if k=12 then .first else .bulk
def table (tabs : WordTables) : Kind→ WordTable
 | .first=>tabs.first
 | .bulk=>tabs.bulk
 | .end_=>tabs.end_
theorem kind_table (tabs : WordTables) (k : Nat) :
   table tabs (kind k)=stepKind tabs k:=by
 unfold kind stepKind
 split
 · rfl
 · split <;> rfl
def matchRow (r : RawWordRow) (n k h i : Nat) (inc carry gap : Bool) : Bool :=
 Nat.beq r.n n && Nat.beq r.k k && Nat.beq r.h h && Nat.beq r.i i &&
 ((!Nat.beq r.inc 0) == inc) && ((!Nat.beq r.carry 0) == carry) &&
 ((!Nat.beq r.gap 0) == gap)
def moment (wt : WordTable) (n k h i : Nat) (inc carry gap tilted : Bool) : Nat :=
 (wt.rows.map fun r ↦
  if matchRow r n k h i inc carry gap then (if tilted then r.tilt else r.base) else 0).sum
abbrev Counter:=Kind→ Nat→ Nat→ Nat→ Nat→ Bool→ Bool→ Bool→ Bool→ Nat
def Certified (tabs : WordTables) (eval : Counter) : Prop :=
 ∀ (u : Kind) (n k h i : Nat) (inc carry gap tilted : Bool),
  n+k≤6→ h≤3→ i≤6→
  eval u n k h i inc carry gap tilted ≤ moment (table tabs u) n k h i inc carry gap tilted
end A156.Bill17.Count
end
section
namespace A156.Rounds
def bound (S M a : Nat) : Nat→ Nat
 | 0=>S*a/M + 1
 | n+1 => let b := bound S M a n
          b*b/S + 1
theorem square {S z x y w : Nat} (hs : 0 < S)
    (h : S*y ≤ z*x) (h' : S*w ≤ z*y) :
    S*w ≤ (z*z/S + 1)*x:=by
  apply Nat.le_of_mul_le_mul_left _ hs
  calc
    _ ≤ S*(z*y):=Nat.mul_le_mul_left _ h'
    _=z*(S*y):=by ac_rfl
    _ ≤ z*(z*x):=Nat.mul_le_mul_left _ h
    _=z*z*x:=(Nat.mul_assoc ..).symm
    _ ≤ S*(z*z/S + 1)*x:=Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_mul_div_succ _ hs))
    _=_:=Nat.mul_assoc ..
theorem blocks {S M a N : Nat} (hs : 0 < S) (hm : 0 < M) (m : Nat→ Nat)
    (step : ∀ j < N,M * m (j+1) ≤ a * m j) (d i : Nat) (hi : i + 2^d ≤ N) :
    S * m (i + 2^d) ≤ bound S M a d * m i:=by
  induction d generalizing i with
  | zero =>
    rw [Nat.pow_zero] at hi ⊢
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      _=S*(M*m (i+1)):=by ac_rfl
      _ ≤ S*(a*m i):=Nat.mul_le_mul_left _ (step i hi)
      _=S*a*m i:=(Nat.mul_assoc ..).symm
      _ ≤ M*(S*a/M + 1)*m i:=Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_mul_div_succ _ hm))
      _=_:=by rw [bound,Nat.mul_assoc]
  | succ d ih =>
    rw [Nat.pow_succ,Nat.mul_two,← Nat.add_assoc] at hi ⊢
    exact square hs (ih i (Nat.le_of_add_right_le hi)) (ih (i + 2^d) hi)
theorem survive {S M a d t : Nat} (hs : 0 < S) (hm : 0 < M) (m : Nat→ Nat)
    (step : ∀ j < 2^d,M * m (j+1) ≤ a * m j)
    (price : 2^t * bound S M a d ≤ S) :
    2^t * m (2^d) ≤ m 0:=by
  have b:=blocks hs hm m step d 0 (by simp)
  rw [Nat.zero_add] at b
  apply Nat.le_of_mul_le_mul_left _ hs
  calc
    _=2^t * (S * m (2^d)):=by ac_rfl
    _ ≤ 2^t * (bound S M a d * m 0):=Nat.mul_le_mul_left _ b
    _=_:=(Nat.mul_assoc ..).symm
    _ ≤ S * m 0:=Nat.mul_le_mul_right _ price
end A156.Rounds
end
section
namespace A156.Digest
abbrev B₁ : Nat:=38495658240
abbrev B₂ : Nat:=19770609664
abbrev B₃ : Nat:=1301467648
abbrev Q₁ : Nat:=29949390
abbrev Q₂ : Nat:=29157459
abbrev Q₃ : Nat:=885862592
abbrev T : Nat:=114447
abbrev K : Nat:=231819481980
abbrev J : Nat:=9719153
structure Cell where
 r₁ : Fin B₁
 r₂ : Fin B₂
 r₃ : Fin B₃
 trit : Fin 3
 carry : Fin T
structure Limbs where
 f₁ : Nat
 f₂ : Nat
 f₃ : Nat
def gate (v : Limbs) : Nat:=v.f₁ / B₁ * Q₃ + v.f₃ / B₃
def Accepted (c : Cell) (v : Limbs) : Prop :=
 v.f₁ < 2 ^ 60∧v.f₂ < 2 ^ 59∧v.f₃ < 2 ^ 60 ∧
 v.f₁ / B₁ < Q₁ ∧ v.f₂ / B₂ < Q₂ ∧ v.f₃ / B₃ < Q₃ ∧
 v.f₁ % B₁ = c.r₁.val∧v.f₂ % B₂ = c.r₂.val∧v.f₃ % B₃ = c.r₃.val ∧
 gate v < K * T∧gate v % T=c.carry.val∧v.f₂ / B₂ % 3=c.trit.val
abbrev Fiber (c : Cell):={v : Limbs // Accepted c v}
abbrev Index:=Fin K × Fin J
def fill (c : Cell) (i : Index) : Limbs :=
 let g:=T * i.1.val + c.carry.val
 ⟨B₁ * (g / Q₃) + c.r₁.val,B₂ * (3 * i.2.val + c.trit.val) + c.r₂.val,
  B₃ * (g % Q₃) + c.r₃.val⟩
theorem fill_accepted (c : Cell) (i : Index) : Accepted c (fill c i):=by
 have ik : i.1.val < 231819481980:=i.1.isLt
 have ij : i.2.val < 9719153:=i.2.isLt
 have ic : c.carry.val < 114447:=c.carry.isLt
 have ia : c.r₁.val < 38495658240:=c.r₁.isLt
 have ib : c.r₂.val < 19770609664:=c.r₂.isLt
 have id : c.r₃.val < 1301467648:=c.r₃.isLt
 unfold Accepted gate
 dsimp [fill,B₁,B₂,B₃,T,K,Q₁,Q₂,Q₃]
 omega
def toFiber (c : Cell) (i : Index) : Fiber c:=⟨fill c i,fill_accepted c i⟩
def toIndex (c : Cell) (x : Fiber c) : Index:=by
 have hx:=x.property
 unfold Accepted at hx
 refine (⟨gate x.val / T,?_⟩,⟨x.val.f₂ / B₂ / 3,?_⟩)
 all_goals dsimp [T,Q₂,J,K,B₂] at *; omega
theorem index_fill (c : Cell) (i : Index) : toIndex c (toFiber c i)=i:=by
 have ic : c.carry.val < 114447:=c.carry.isLt
 have ia : c.r₁.val < 38495658240:=c.r₁.isLt
 have ib : c.r₂.val < 19770609664:=c.r₂.isLt
 have id : c.r₃.val < 1301467648:=c.r₃.isLt
 apply Prod.ext <;> apply Fin.ext
 all_goals
  dsimp [toIndex,toFiber,gate,fill,B₁,B₂,B₃,T,Q₃]
  omega
theorem fill_index (c : Cell) (x : Fiber c) : toFiber c (toIndex c x)=x:=by
 obtain ⟨⟨u,v,w⟩,hx⟩:=x
 apply Subtype.ext
 unfold Accepted gate at hx
 dsimp [toIndex,toFiber,gate,fill,B₁,B₂,B₃,T,Q₃]
 congr 1
 all_goals
  dsimp [B₁,B₂,B₃,T,K,Q₁,Q₂,Q₃] at hx
  omega
end A156.Digest
end
section
namespace A156.Geometry
def norm (i s : Nat) : Nat:=(1027 * 2 ^ i * s) % 2053
def unnorm (i x : Nat) : Nat:=(2 * 1027 ^ i * x) % 2053
def entry (owner leaf : Nat) : Nat:=(2 * (64 * owner + leaf)) % 2053
def physical (i s : Nat) (b : Fin 2) : Nat :=
 (s + b.val * 1027 ^ i) % 2053
def normalized (_i x : Nat) (b : Fin 2) : Nat:=(2 * x + b.val) % 2053
theorem inverse_power (i : Nat) : (2 * 1027) ^ i % 2053=1:=by
 rw [Nat.pow_mod,show 2 * 1027 % 2053=1 by decide,Nat.one_pow]
theorem cancel (i s : Nat) : (2 * 1027) ^ i * s % 2053=s % 2053:=by
 rw [Nat.mul_mod,inverse_power,Nat.one_mul,Nat.mod_mod]
theorem inverse (i s : Nat) : unnorm i (norm i s)=s % 2053:=by
 unfold unnorm norm
 rw [Nat.mul_mod_mod,← cancel (i + 1) s]
 congr 1
 rw [Nat.pow_succ,Nat.mul_pow]
 ac_rfl
theorem same_site (i s t : Nat) : norm i s=norm i t ↔ s % 2053=t % 2053:=by
 constructor
 · intro h
   rw [← inverse i s,← inverse i t,h]
 · intro h
   unfold norm
   rw [← Nat.mul_mod_mod,h,Nat.mul_mod_mod]
theorem start (o l : Nat) : norm 0 (entry o l)=(64 * o + l) % 2053:=by
 unfold entry norm
 rw [Nat.pow_zero,Nat.mul_one,Nat.mul_mod_mod,← Nat.mul_assoc,Nat.mul_comm 1027 2]
 exact cancel 1 _
theorem step (i s : Nat) (b : Fin 2) :
  norm (i + 1) (physical i s b)=normalized i (norm i s) b:=by
 have h : 1027 * 2 ^ (i + 1) * (s + b.val * 1027 ^ i) =
   2 * (1027 * 2 ^ i * s) + (2 * 1027) ^ (i + 1) * b.val:=by
  rw [Nat.mul_add,Nat.pow_succ,Nat.pow_succ,Nat.mul_pow]
  congr 1 <;> ac_rfl
 unfold norm physical normalized
 rw [Nat.mul_mod_mod,h,Nat.add_mod,cancel,Nat.add_mod (2 * (_ % 2053)),
  Nat.mul_mod_mod]
abbrev Child:=Nat→ Nat→ Fin 2→ Nat
abbrev Sites:=Nat→ Nat→ Prop
def raw (child : Child) (P E : Sites) : Nat→ Nat→ Nat→ Prop
 | 0,i,x=>P i x
 | n + 1,i,x =>
  P i x ∨ ∀ b,E i (child i x b)∨raw child P E n (i + 1) (child i x b)
end A156.Geometry
end
section
namespace A156.Partition
open A156.Geometry
structure Mark where
 owner : Nat
 leaf : Fin 64
 site : Nat→ Nat
 path : Nat→ Fin 2
 rootRank : Nat→ Nat
 rank : Nat→ Nat
 bottom : Fin 2→ Nat
 bounded : ∀ i,site i < 2053
 start : site 0=(64 * owner + leaf.val) % 2053
 follow : ∀ i,site (i+1)=normalized i (site i) (path i)
def sib (h : Mark) (e : Nat) : Nat :=
 (2 * h.site e + (1 - (h.path e).val)) % 2053
abbrev Tape (q : Nat):=Fin q→ Mark
variable {q : Nat} (H : Tape q) (t : Mark)
def P (i y : Nat) : Prop := ∃ j,(H j).site i=y
def E (i y : Nat) : Prop := ∃ j,sib (H j) i=y
def R:=raw normalized (P H) (E H)
def Private : Prop :=
 ∀ k,∃ j,(H j).site 38=t.site 38∧t.bottom k ≤ (H j).bottom k
def RingD (e : Nat) : Prop :=
 P H (e+1) (sib t e) ∨ ∃ j,sib (H j) e=sib t e∧t.rank e ≤ (H j).rank e
def Repair (e k : Nat) : Prop:=R H k (e+1) (sib t e)
def RingT (e : Nat) : Prop:=RingD H t e∨Repair H t e (37-e)
def branch (l : Fin 64) (d : Nat) : Nat:=l.val / 2^(5-d)
def window (l : Fin 64) (d : Nat) (a : Fin 64) : Prop :=
 a.val / 2^(6-d)=l.val / 2^(6-d)∧branch a d ≠ branch l d
def Occupied (d : Nat) : Prop :=
 ∃ j,(H j).owner=t.owner∧window t.leaf d (H j).leaf
def RootD (d : Nat) : Prop :=
 Occupied H t d ∨
 ∃ j,(H j).owner=t.owner∧branch (H j).leaf d=branch t.leaf d ∧
  t.rootRank d ≤ (H j).rootRank d
def AtLeaf (l : Fin 64) : Nat:=(64 * t.owner + l.val) % 2053
def Whole (d : Nat) : Prop := ∀ l,window t.leaf d l→ R H 38 0 (AtLeaf t l)
def RootT (d : Nat) : Prop:=RootD H t d∨Whole H t d
def RootOK : Prop := ∀ d,d < 6→ RootD H t d
def RingOK : Prop := ∀ e,e < 38→ RingT H t e
def Direct : Prop:=Private H t∧RootOK H t ∧ ∀ e,e < 38→ RingD H t e
def Full : Prop:=Private H t∧(∀ d,d < 6→ RootT H t d)∧RingOK H t
def Extra : Prop:=Full H t ∧ ¬Direct H t
theorem direct_full : Direct H t→ Full H t:=by
 rintro ⟨p,a,b⟩
 exact ⟨p,fun d hd ↦ .inl (a d hd),fun e he ↦ .inl (b e he)⟩
theorem empty (h : Full (q:=0) (fun i ↦ Fin.elim0 i) t) : False:=by
 obtain ⟨j,_⟩:=h.1 0
 exact Fin.elim0 j
theorem raw_mono {n k i x : Nat} (hn : n ≤ k) (h : R H n i x) : R H k i x:=by
  induction n generalizing i x k with
  | zero =>
    cases k with
    | zero=>exact h
    | succ k=>exact .inl h
  | succ n ih =>
    cases k with
    | zero=>omega
    | succ k =>
      rcases h with a | b
      · exact .inl a
      · exact .inr fun bit ↦ (b bit).imp_right (ih (by omega))
theorem one_children (h : Mark) (i y : Nat)
   (hy : (sib h i=y∨h.site (i+1)=y)) :
   (2*h.site i)%2053=y∨(2*h.site i+1)%2053=y:=by
 rw [h.follow i] at hy
 unfold sib normalized at hy
 have bit : ∀ b : Fin 2,b.val=0∨b.val=1:=by decide
 rcases bit (h.path i) with z | z
 · simp only [z,Nat.add_zero,Nat.sub_zero] at hy
   exact hy.symm
 · simp only [z,Nat.sub_self,Nat.add_zero] at hy
   exact hy
theorem twice_unique {x y : Nat} (hx : x < 2053) (hy : y < 2053)
    (e : (2*x)%2053=(2*y)%2053) : x=y:=by
  have undo (z : Nat) : (1027 * ((2*z)%2053)) % 2053=z%2053:=by
    rw [Nat.mul_mod_mod,← Nat.mul_assoc,Nat.mul_comm 1027 2]
    exact cancel 1 _
  have eq:=congrArg (fun r ↦ (1027*r)%2053) e
  change (1027 * ((2*x)%2053)) % 2053=(1027 * ((2*y)%2053)) % 2053 at eq
  rwa [undo,undo,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at eq
theorem one_raw (H : Tape 1) (n i x : Nat) (hx : x < 2053)
   (h : R H n i x) : (H 0).site i=x:=by
 have lone : ∀ j : Fin 1,j=0:=by decide
 induction n generalizing i x with
 | zero =>
   obtain ⟨j,hj⟩:=h
   rwa [lone j] at hj
 | succ n ih =>
   rcases h with ⟨j,hj⟩ | b
   · rwa [lone j] at hj
   have both (bit : Fin 2) :=
     one_children (H 0) i (normalized i x bit) (by
       rcases b bit with ⟨j,hj⟩ | z
       · exact .inl (by rwa [lone j] at hj)
       · exact .inr (ih _ _ (Nat.mod_lt _ (by decide)) z))
   have a:=both 0
   have c:=both 1
   simp only [normalized,Fin.val_zero,Fin.val_one,Nat.add_zero] at a c
   rcases a with a | a
   · exact twice_unique ((H 0).bounded i) hx a
   obtain ⟨k,l,ha⟩:=Nat.mod_eq_mod_iff.mp a
   rcases c with c | c <;>
     obtain ⟨u,v,hc⟩:=Nat.mod_eq_mod_iff.mp c <;> omega
theorem same_owner_injective (l a : Fin 64)
  (e : AtLeaf t l=AtLeaf t a) : l=a:=by
 unfold AtLeaf at e
 apply Fin.ext
 omega
def flipLeaf (d : Nat) (l : Fin 64) : Fin 64 :=
 ⟨(l.val ^^^ 2^(5-d))%64,Nat.mod_lt _ (by decide)⟩
theorem has_leaf (d : Nat) (hd : d < 6) (l : Fin 64) : window l d (flipLeaf d l):=by
 have law : ∀ j : Fin 6,∀ a : Fin 64,
   (flipLeaf j.val a).val / 2^(6-j.val)=a.val / 2^(6-j.val) ∧
   branch (flipLeaf j.val a) j.val ≠ branch a j.val:=by
  unfold branch
  decide +kernel
 exact law ⟨d,hd⟩ l
theorem top_two (l : Fin 64) :
   ∃ a b : Fin 64,a ≠ b∧window l 0 a∧window l 0 b:=by
 by_cases h : l.val < 32
 · refine ⟨32,33,by decide,?_,?_⟩ <;> simp [window,branch] <;> omega
 · refine ⟨0,1,by decide,?_,?_⟩ <;> simp [window,branch] <;> omega
theorem one_full (H : Tape 1) (h : Full H t) : Direct H t:=by
 have lone : ∀ j : Fin 1,j=0:=by decide
 have matchLeaf (d) (w : Whole H t d) (l) (hw : window t.leaf d l) :
     (H 0).site 0=AtLeaf t l :=
   one_raw H 38 0 _ (Nat.mod_lt _ (by decide)) (w l hw)
 have same : (H 0).owner=t.owner:=by
   rcases h.2.1 0 (by decide) with (⟨j,o,_⟩ | ⟨j,o,_⟩) | w
   · rwa [lone j] at o
   · rwa [lone j] at o
   · obtain ⟨a,b,ne,ha,hb⟩:=top_two t.leaf
     exact False.elim (ne (same_owner_injective t a b
       ((matchLeaf 0 w a ha).symm.trans (matchLeaf 0 w b hb))))
 refine ⟨h.1,?_,?_⟩
 · intro d hd
   rcases h.2.1 d hd with ok | w
   · exact ok
   have hw:=has_leaf d hd t.leaf
   have eq:=matchLeaf d w _ hw
   rw [(H 0).start,same] at eq
   have hl:=same_owner_injective t (H 0).leaf _ eq
   exact .inl ⟨0,same,hl.symm ▸ hw⟩
 · intro e he
   rcases h.2.2 e he with ok | z
   · exact ok
   exact .inl ⟨0,one_raw H _ _ _ (Nat.mod_lt _ (by decide)) z⟩
end A156.Partition
end
section
noncomputable section
namespace A156.Tail
open A156.C4
open scoped Classical
theorem ind_and (P Q : Prop) : ind (P∧Q)=ind P * ind Q:=by
 by_cases p : P <;> simp [ind,p,Rat.one_mul,Rat.zero_mul]
namespace Mean
variable {A : Type} (a : Mean A)
def iid : (q : Nat)→ Mean (Fin q→ A)
 | 0=>point (fun i ↦ Fin.elim0 i)
 | q+1=>a.bind fun x ↦ (iid q).bind fun xs ↦ point (Fin.cases x xs)
theorem iid_one {q : Nat} (i : Fin q) (f : A→ Rat) :
    (a.iid q).run (fun h ↦ f (h i))=a.run f:=by
  induction q with
  | zero=>exact Fin.elim0 i
  | succ q ih =>
    cases i using Fin.cases with
    | zero=>simp only [iid,bind,point,Fin.cases_zero,Mean.const]
    | succ i=>simp only [iid,bind,point,Fin.cases_succ,Mean.const,ih i]
theorem iid_two {q : Nat} (i j : Fin q) (ne : i ≠ j) (f g : A→ Rat) :
    (a.iid q).run (fun h ↦ f (h i) * g (h j))=a.run f * a.run g:=by
  induction q with
  | zero=>exact Fin.elim0 i
  | succ q ih =>
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact False.elim (ne rfl)
    · simp only [iid,bind,point,Fin.cases_zero,Fin.cases_succ,Mean.scale,
        Mean.iid_one,Mean.right]
    · simp only [iid,bind,point,Fin.cases_zero,Fin.cases_succ,Mean.right,
        Mean.iid_one,Mean.scale]
    · rename_i i j
      have h:=ih i j (fun e ↦ ne (congrArg Fin.succ e))
      simp only [iid,bind,point,Fin.cases_succ,h,Mean.const]
theorem pair {q : Nat} (i j : Fin q) (ne : i ≠ j) (P Q : A→ Prop) :
    (a.iid q).prob (fun h ↦ P (h i)∧Q (h j))=a.prob P * a.prob Q:=by
  simp only [prob,ind_and]
  exact a.iid_two i j ne (fun x ↦ ind (P x)) (fun x ↦ ind (Q x))
end Mean
end A156.Tail
end
end
section
namespace A156.Frozen
def big (parts : List Nat) : Nat :=
 parts.foldl (fun x y ↦ x * 10^54 + y) 0
def s : Rat:=412 * 22 * 42
def n : Rat:=2^40 + 2^31 + 2^20
def z : Rat:=0x12feb25a0b32f38b84f6d515ef42a0e4f7 / 4194304
def Y0 : Rat:=2826625351680
def Y1 : Rat:=2826571050756
def Y2 : Rat:=2787157849860
def ratio : Rat:=231819481980 / 240304369818
def strike : Rat:=128 / 152 + 1 / 2^52
def price : Rat:=1803447120 / 2^34
def gs : Rat:=4967 / 100000
def gw : Rat:=1 / 5
def capMean : Rat :=
 ((big
   [0x1b936bb13ebb1e92310760344227e7dca1fa2600d2,
    0x3e6299d95935e4d2c175aec1143d81631b2047bbefd1d,
    0x9dd04f9005a6d32bf3be2e895ca17feac062c8a5db610,
    0x4e8463cf872cac1ad67c340350a085d0bbfa831d21957,
    0x49d0c88cb10cfc96d545634ac88acf3bb08fddff95b06,
    0x1ba0c399d70bf984a8099a1db930893088bb5bad5e207]) : Nat) /
 ((big
   [0x5816ab1c023338bd1747005029efd5c7cf90409929,
    0x58bc4422c26ece955aee4cbde60b9033da395ffe9ad23,
    0x79f42dffc1ff65e53e8785cb38e9bae5e77fdac1957d5,
    0x57d391a0afe21a877b2600abaa67a194cc600d9fa0292,
    0x1fb04a7b817053a6a07df81ea187a0f1e12fd74dbbd61,
    0x313b4f26d266499f4f05b9a71c8b255c0000000000000]) : Nat)
def feeBase : Rat :=
 ((big
   [0x1b9390da0059b486eeae132359685ea1928d305625,
    0x78b96187fd527921450a7288e49ac0d50b1e32e9390c9,
    0x583e1b5a646bc1a3566c7313e72df30e8232636da69a6,
    0x3d8b15a47c84d1e786ca7c92a3ec592b6976226968933,
    0x7b1ce5d17df60abc68aee294a7a016f31bc5770749bc0,
    0x700cfbb31cbea5090d01f334dd27c50888bb5bad5e207]) : Nat) /
 ((big
   [0x5816ab1c023338bd1747005029efd5c7cf90409929,
    0x58bc4422c26ece955aee4cbde60b9033da395ffe9ad23,
    0x79f42dffc1ff65e53e8785cb38e9bae5e77fdac1957d5,
    0x57d391a0afe21a877b2600abaa67a194cc600d9fa0292,
    0x1fb04a7b817053a6a07df81ea187a0f1e12fd74dbbd61,
    0x313b4f26d266499f4f05b9a71c8b255c0000000000000]) : Nat)
def ms : Rat :=
 (0xa0cf5532cb47b9e0b0670c9 : Nat) /
 (0x200000000000000000000000 : Nat)
def mw : Rat :=
 (0x2c6c2de7d388d660b68359d : Nat) /
 (0x80000000000000000000000 : Nat)
def loss : Rat :=
 ((big
   [7,0x106fe74de71169d47a839e875a3822411eaf784cca50b,
    0x65fa4fe8491f5c8839be8f2b498d2f92649181d974a3e,
    0x7c83b83f0e454821461efa5fcd2b6a96e18c718a6b109,
    0x2f64d4582d31afe6303ee2b1fe0b73535bcfd46f3a9b3,
    0x70dc13f26edef96046c691d78e29483c5b274d9b115b9,
    0x74540a605f3f72a48a3f1580951d06bebd4a264c55800,
    0x9223a6059d429b5f00574a281aafb1c6967516606555f,
    0x547f4eda18147d4bb05a0e675719f51a184d23234210d,
    0x7794f9e64c88155d2ddd9d0f244567030c298f4520f45,
    0x2f254866094ade899181c27dd020700824a78d6e99584,
    0x27760e6f0017a4f16081cbdbc6ceecfba32a5f8e6f6c0,
    0x43efa5f7c3fbdf902a1dda0de8bc79f0421f6b10c2403,
    0x61bab54f6fed5fbfd2013cced1be04d4783ac2ec28049,
    0x1c0cce2ca0368972e6617ce88f13f2717230f47ec197d,
    0x3c65a65ee01d36cc16865343c5e8938925432554e0d8b,
    0x462edbd18082b5aaae39608721e7ff6ce75b04628e2cf,
    0x432a106dd055ed27ef07980ae5d900767a3cadf54daa7,
    0x849b966e48556716e5825f74dc2e050e46384408c73ba,
    0x566ea5b8a9c6a841adac583450a926348b2c71290999d,
    0x4215def26f150067cce0e5841aefccf55d88a84f62270,
    0x6cff03d427064752f4f4ed666fb28e161225fede39662,
    0x58f4c684b9110c8a4e33a99b7e2e8bea42a6dd7a36788,
    0x7e02ee002a44d1024d2977e959ea1c9d697b09d52fa92,
    0x6f7dfc5ced51128961319b33185d4c7c48424e4af3b27,
    0x3a4b16f739a4c8b497088b44a2717432b2a6725032d60,
    0xa18d00f862b1b4fb9a66bee6dbcd635bfa44fa0e19d93,
    0x837c2f637c7c7502c02c35eb75d36e4c27e5df7dadcda,
    0xfb8fb167dd393304c7cb65e92f0a842e241287ed051c,
    0xa6b17344039c4799d2380730a8546c95f8d127567c470,
    0x21585c927caeb83b4becd8dcc0c72dd2b75366574f185,
    0x958a6f1cb6a6200483d4b7d02428b0c05da989c020fe,
    0x259e137d17ff93ed25dddbbfc826b8b35bd00c14b2c2d,
    0x311378ede4c5bf2e01d9a43917ccb395992ad95352d14,
    0xd9f22805ae8dc0ff099d8558772dd9e7184c872d28d,
    0x6aaf844e7c55060edcc3668f821044afcd8194b530fd7]) : Nat) /
 ((big
   [5071,0x4dc42647f36b1181df57320466b2a0dbedd99a9e417a,
    0x9a6393ec1196913f6b5f5f3691e9f930afc0a345d73ae,
    0x5344fad7f4e67c08e074c708d229c3bf5fbe9ed39a39e,
    0x6c90ecaa850787fe12faf91f98f3d10a2769195875fdd,
    0x8d50a326a89120ea82dd171d0e38164c2bdc1b50ccd6a,
    0x628f588d4ff77565db716c9453b0f0dd31db3b227cca7,
    0x822670ba5f10979173d28b31486c247c4db6f247aab47,
    0x31eceb6976ae4e1e0c0f928149e91d6f2e1932a019762,
    0x727ebe01e9f2e648bc03d1562a6f2f30994f3fb999aaa,
    0x24d1928b53f2265768a148810db8ed31910bdb22bd84b,
    0x59a6f57938705db41bd1fe8ac0ee09a8c712e95bf1910,
    0x7a1d4c011c82c597850e1309f9fbceee435f9748b7031,
    0x2efae2f531f37172f40c0b239da5aee4e9b2794d9fde0,
    0x312ed44b9875ccc61f4d94fe0a3b479ded7dc4aa8636,
    0xa2e5c838876b2edf3c83d4a66c12d1844a9b25dc5e310,
    0x2dc66bf5dc8d90911c6f5c8cdf15845ec0bc945fae844,
    0x219b123c73fd0b3b5b6fb08dc31f722f8b170349e98b1,
    0x1f408be4cca9bc09b78f7e5a3175ad9a170e6c3199d0f,
    0x1d7b7fa8e402d03b9ef4d86dfaee840ab01b0c1806dec,
    0x5d756ebbb4f65b60d8c3292f33d3d2e221c6cfe90b001,
    0x727effa2c1fd8ad673428192c25b05ea6e9522fae19cd,
    0x8b80c6cddd3662a93c8847cd529bdf3d4d2e2d6c3e75e,
    0x5998449acd9f58c076f8df8f2078fae227af8a8c308c2,
    0x93bad145e76e5e1adbd53b17d318608f51681bb65ea45,
    0x88aa4e176e62f67668397bbc7765022ae474f43f46551,
    0x3f025cab4306c6e01a092dab8de3bb2d538f2687eb2c8,
    0x3349e39aa3e6a126cf221315e57be783f64f464de5ab2,
    0x656c1c0372906cfb7c8c2a393baa1002a1b55bb358bd7,
    0x18c85505da0298be9dff3b51f490e31662b203ef6a52f,
    0xa67240e75dc5877120ba865197f397c598702318d4278,
    0x386000e14b2007480b275731de63020c30f0894ae50e1,
    0x48e5667757484c3f2516c68e984cbfefa0b385be6f388,
    0x946342702f9def9ec814e5076e712bc9bd5a545d65125,
    0x181172dbf54f857c766bfdfc677f8a9d1f4339a7e9085,
    0x5c89bd9cfce4f6a0bb4c3bad7d2ff04c0000000000000]) : Nat)
def foreignHalf : Rat :=
 ((big
   [7140497177341,0x579209df9877188a2c0f4ab9e2c23ca1f4eb29e8213b3,
    0x93f38d6a4a10652411743f73c186e7697bf8cb21c7a2,
    0x8ee77c5d381d8adf60bf0db5a7390e7e642e943a19170,
    0x373f948b620722e8ac5e40d81f764bf449b4cbd23db1b,
    0x4f4a81013802ea2fda6c8b3766629f15241cf9c63c6c8,
    0x8ab73b1d4f636e6e28476c16685511e1d38c2068262c2,
    0x228234c12246c342d3192051cb905033d21b3595e451b,
    0x983fc792abe3f1b0a8758a362cd45f6e8b0e4a9120063,
    0x61cd25ace8baad7167c9c0cd99b1c46c979a03f6a5114,
    0x2a37a037ae2842bd497279ecbe7054a1bb95f7e2d715c,
    0x2c127caed3dd8da9c39a12df9827a5345b991fdadf281,
    0x2b513140e9f2ef9f0b03bbcf825702f5345c7274f7f32,
    0xaa039672a8800a645ca94a3d5588f8eebed2c83967b8,
    0x77a05f099bfe03e4781540e2b79cd44e756eb29b53de1,
    0x3b33ab4c303c542900ab9ac47983dd4bf622548f37002,
    0x648358d3efee58a0c3feb2a346c69acb4cd885eca0a09,
    0x2d57d00343efdd0949e83708473511f866e34d1192f0c,
    0x34a701ec1a040741d2ba85dd19e3fe618c508dbabdc2e,
    0x122285958c5f1d4fa9f49a626481d5aa03eff01b82de9,
    0x9a977c5eb4ede28c00ebb81eef7e46adc16c0e740840d,
    0x35e9d9cce1a25677e245546ec7614c734e4ab95faae48,
    0x7297f6b2252e67828de7b5187716673d7f20342ea8701,
    0x64b4233181366e69685b00c01299b9004a5ddaf2a725a,
    0x4f562a8a57a793cbd32e238cb4ac1f4a71b6446be8e30,
    0x934f461b6480054f16ff3d880e92776d89d4a6f57d87f,
    0x5ec95129d516e9f4713ff7ce7ae75fb7ecaea6f640551,
    0x833156411b81cfd50c2340f3b506d6055d4bb821ff41e,
    0x72d72c4b79a625851f67283794dfb67c6e4bfa86cee0c,
    0x3b188ed06328630321a9ce037daf431a00f3cbd0e1968,
    0x84f1f6e95aab19080cc3e5cc61a820a644e54e488dfce,
    0x71fd635dc89c5d4ef998b41e2a4e987b2bca44559ce0c,
    0x193801c60e3cfad28a3d9fe5735df51e509a08c211663]) : Nat) /
 ((big
   [559168100900674,0x549763361ee0f24c76da094472ca5acf36e3fcc1e8cf2,
    0x221d882ea8e32cb015edeaee6ec4afdfeb51468baa63f,
    0x3c6091090c849e06cf12a082ec4511737dc4f89ba538b,
    0x571a2af6c0b0818b213effc0fc3b3a676ff4f166bd080,
    0x81278630f002eb216e13ca8995a3466ffaaf5bcec5204,
    0x64f795b5c101411816042b947e63d4931cd52942f0bde,
    0x5d215e0ebab1c905d138fa95e261821fb50bcff53f063,
    0x9400b7238c44982dc0aa1a00169ffadebc8c730c623b8,
    0x39e48132b212bb6e9159def5f557f83e6e80a14c303dc,
    0xa650e1644329c80546a2f9a25df35396843687f1820ea,
    0x14e7a7e965144000726b8b1ee96a575e0e2d03cd4aa06,
    0x81aca6606b60d896290310556c22cdc1285eca6c7206d,
    0x62e0c7c3b6a36dce24e1dea0eab4755f71b09de36e3da,
    0xa64afade82b06805cb51119ab1b335ce46a8dff9d347b,
    0x39dd3e0fa9ccd868aa95247d2f4e74c251f3e3e26d7fc,
    0xa00508f27efa17a2f20fe85ef7391f40d42fd7503647d,
    0x579f6285fcfc4009cd8594db9ceaab351378a729d549c,
    0x5efb588c0e4874f9a84f98f67ea34dfe96884ac7526ee,
    0x5bde4989b22b3c88ecd74fcd7ecc42a35c127a2f9bdc4,
    0xdd588bf0781e0a619fa683653d6b3f94c8e470b54ad9,
    0x610fb5f3731831717089f0bdf1aa39060be19643c4efa,
    0xa0062bd9d56274ad274fa18cb97599ac53871a0912b1,
    0x232231a6d59a1d313c36eabd63fc3e76f118bcd5f169,
    0x5e8852b577a41c22ad1ecdb8316cc5edc7a14f65baaf,
    0xa477f11c9a4d3ab44b5b4c874b8180af956931494f860,
    0x5484df790133fe7d89effbcae7882bcee1013c408e711,
    0x5f5cf2cf8cde5657a8570dbd596cbc2c3773883f0e945,
    0x4258b289d2b5a717a4260036de45598e69f6837a5fb8b,
    0xc8ee9675e4e7f3d8404b1dfae356b1180c10dcdf45c9,
    0xa4848476e3de114cc9dcef4640ed3590be51216bb85ac,
    0x4b2d5252831cdbd3691cd2ef0c792a00c90c91a61a768,
    0x790ab9128031ac9987b5ce0190854d600000000000000]) : Nat)
def foreignRoot : Rat :=
 ((big
   [4123166942821,0x65b51b2e6506298cd67b847e954ea3f0a395b8a2593b7,
    0x10f79e5eeb49e44f8e68d29e8a0539cb7d389a731e95b,
    0x77a05d13a4fb6117b946a3c94204dadb74953119505dc,
    0x2ad7388cdd9836b13441e86d07fbdd530a87c6ba10a91,
    0x9f8e372c8fbeffe9412f32d7db80d138ca5c78b4493a0,
    0x946bfd99b7f19c674b9e77e4342099c61af66d0687232,
    0x425d4a3a855be11637189344e739713c4919671922382,
    0x23cb6f197eb77616e5347caf46058d5acd0c6702437ed,
    0x879a34c79f1e79d6285231cbff9be319c06189b704dbe,
    0x36f072de52f2154169b8ba46bd8979d8386da9b7d5370,
    0x2fb261888cfcab0c17f46d93291b6f6159c36fe4e6190,
    0x8dbd59f482922d63dc6aebff0c0e0ebec2d6cdcb89262,
    0x8c77b8eaae576a390594a234d52471e9a225fe5663519,
    0x3b11cc369115cabc45200aa802ee9f9abc5f5a7f8f33a,
    0x1283abd6b9800ca86d2b261a81e95d123cd1ffe937963,
    0x2101b2a0f0d64252e5229abf28f2093ed8d69ea8da297,
    0x65b0c34a781d55ce98c4b00303a67b34b844659dd013b,
    0x32fcf04c6cda208c5d21790f36c3c3fce7f37d3b38ac7,
    0x8bfbb9450bf48cdc86a5123f45359bb065f9686308997,
    0x2ab2f624bad50d5589f59603d097197ea690a5ce54875,
    0x44068ba6dece07ff85396ff17904d40ab8489669380f3,
    0xe469c1d3faf40d4ab9175995d9e26a981efe43ea5d2f,
    0x15618f2ec4306057dd3e49b3981103f7308337d97e27b,
    0x40e93dfdd664401cb5843a1d0c64bffb7e78eebae0467,
    0x8052d56d4fae8a75cfc6b728e0e84ec5ffbea30f78a0c,
    0x4df314a8bb53d28335c51ccf4856d6250f6a14edccea2,
    0x1a32e5142223b453006df366dcf4c154ddf8ad1453c33,
    0x3ebaee85c04239925643c612855dfdc747986ee385d55,
    0x383bdf5a20e4484e9708cf5d1aa93516e15f30b6cac6,
    0x592cff0213ca311340a1adf6260fd56c18b22cd8ed69e,
    0x240210c2c1e8ba419fd637d5110b7a401ca6e2223d13b,
    0x96cedbe626e45a81509cf38a258a5b6bc1075b4fd677f]) : Nat) /
 ((big
   [0x7f23de0187d0a,0x44514572ee6f08ea84703a50c59b8f4db8ff307a33c8,
    0x887620baa38cb2c057b7abb9bb12bf7fad451a2ea98fd,
    0x4a7607e38bc40bc9a2b9f15551ac6ca9f713e26e94e2e,
    0xe503359b6252d8951dadd97321d3755bfd3c59af4203,
    0xf796401cd206790eb9d780338558e53eabd6f3b14812,
    0x45c5de55b7682bbd24ef8ce53abfa0047354a50bc2f7a,
    0x266cffb99e2a4b7411c2c8eacab65636d42f3fd4fc18f,
    0x5ade27cc3e271bc235f6b5dd3c48600ef231cc3188ee1,
    0x4085c88a21fc8168abd6eb2175f807d5ba028530c0f73,
    0xa41ed0cf19bbdb204dda34665995c2ee10da1fc6083a8,
    0x539e9fa594510001c9ae2c7ba5a95d7838b40f352a81b,
    0x118de4bfba981d63d75a8f329253ab98a17b29b1c81b6,
    0x3d6aa68d8df0de9560665916ec022335c6c2778db8f6b,
    0xa40736b817d65b2260929447a8954bcd1aa37fe74d1ed,
    0x4068bbfe00e4f55110c4013e5dd1f9e547cf8f89b5ff3,
    0x8aef6f0808fd1996fb8def58beacf19750bf5d40d91f6,
    0x10651196a754278402f53201b4dafa8c4de29ca755272,
    0x2dd4e9aeec84fb436e1d426d3bbd85b25a212b1d49bba,
    0x2160ada57c101980803c1dc93c6158457049e8be6f710,
    0x375622fc1e07829867e9a0d94f5acfe532391c2d52b66,
    0x36265f4c7fc3ed228f06a18b07d931d02f86590f13be8,
    0x28018af675589d2b49d3e8632e5d666b14e1c68244ac4,
    0x8c88c69b566874c4f0dbaaf58ff0f9dbc462f357c5a4,
    0x17a214ad5de90708ab47b36e0c5b317b71e853d96eabf,
    0x9cbb0fb07649a5dc60bb7ffa0fce775255a4c5253e182,
    0x3fb0562b8332152f49ecdbedf50fcf38404f10239c46,
    0x2f5b52bce6dc80bb6e3b1588a6e33e68ddce20fc3a515,
    0x62568de6a488300cf707702519ad8d15a7da0de97ee2c,
    0x323ba59d7939fcf61012c77eb8d5ac4603043737d1727,
    0x9ced5d199c8d003e5ac20af5e57d4ad6f94485aee16b1,
    0x85a90d09662502fc0ae2bb05d27ccedf2432469869da2,
    0x96126bc8b429d9c2ebb61699834583380000000000000]) : Nat)
def margin : Rat:=strike / ratio - capMean + price
theorem margin_pos : 0 < margin := by decide +kernel
def dot (p w : List Nat) : Nat :=
 ((p.zip w).map (fun t ↦ t.1*t.2)).sum
def density : Rat:=1 + 1/2^80
def factor : Rat:=density * (1 + 5/2^24)
def add : Rat:=2^127 * (density*4/(s*2^160) + 1/(s*2^145))
def hit : Rat:=strike * (foreignHalf / 2 + foreignRoot)
def raw (mu gap y : Rat) : Rat :=
 let a:=Y0*(mu+gap)/(y*z)
 a*(a+36/y)
def small (g beta : Rat) : Rat :=
 1/2^12 + 1/(s*2^240) + (2^173*beta/(s*n)) * raw ms g Y1
def large (g : Rat) : Rat :=
 (1+2^31)/2^70 + 1/2^336 + 2^132 * raw ms g Y1
def rate (g beta : Rat) : Rat :=
 add + factor * (strike + ratio*(price+g+loss) + hit + max (small g beta) (large g))
theorem paid :
  0 < hit∧hit < 6930000000000000/10^18 ∧
  2^173 * (2:Rat)^21 / (s*n)=2^174/(s*1050625) ∧
  raw mw gw Y2 < 5 * raw ms gs Y1∧ratio*(mw+gw) < 2*strike ∧
  small gs (2^21) > large gs:=by
 decide +kernel
def alt : Rat:=4983 / 100000
end A156.Frozen
end

