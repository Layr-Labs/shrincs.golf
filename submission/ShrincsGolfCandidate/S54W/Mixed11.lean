-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Books11
import ShrincsGolfCandidate.S54W.Mixed
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Mix11
open P512G hiding card0
open Finset Pair54.Local11
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_mono)
attribute [local instance 10] Classical.propDecidable
local notation "vf" => get (0 : ℕ)
set_option linter.unusedVariables false
set_option linter.unusedTactic false
section
variable {V : Type} [Fintype V] {dg eg : V → ℕ → ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
noncomputable def pairSum (dg eg : V → ℕ → ℕ) (c e : ℕ → ℕ) (S : List ℕ)
    (a a' b : ℕ) (K L : Finset ℕ) (s : List ℕ) : ℤ :=
  gS dg c S s a K * gS eg e S s a' L * (∑ k ∈ range 5, xS S s k) ^ b
theorem avoid {c ec : ℕ → ℕ} (hdg : ∀ v, ∀ k < 4, dg v k ≤ c k) (heg : ∀ v, ∀ k < 4, eg v k ≤ ec k) {M M' : Finset Z} (dj : Disjoint M M') (W : List ℕ) :
    ∑ r : Z → Lf, c1 dg M 0 r * c1 eg M' 0 r * ∏ i, (wf W (r i) : ℤ) = ∑ K ∈ (range 4).powerset, ∑ L ∈ (range 4).powerset, (-1) ^ (K.card + L.card) *
      ∑ B0 ∈ PB (K ∪ L) 0, ∑ B1 ∈ PB (K ∪ L) 1, ∑ B2 ∈ PB (K ∪ L) 2, ∑ B3 ∈ PB (K ∪ L) 3, sgB (K ∪ L) 0 B0 * sgB (K ∪ L) 1 B1 * sgB (K ∪ L) 2 B2 * sgB (K ∪ L) 3 B3 *
        pairSum dg eg c ec (swL W 0) M.card M'.card (Fintype.card Z - M.card - M'.card) K L [∑ x ∈ B0, wf W x, ∑ x ∈ B1, wf W x, ∑ x ∈ B2, wf W x, ∑ x ∈ B3, wf W x] := by
  have e : ∀ r : Z → Lf, c1 dg M 0 r * c1 eg M' 0 r * ∏ i, (wf W (r i) : ℤ) = ∑ K ∈ (range 4).powerset, ∑ L ∈ (range 4).powerset, (-1) ^ (K.card + L.card) *
      (ind (nfl (K ∪ L) r) * (bt dg c M K r * bt eg ec M' L r * ∏ i, (wf W (r i) : ℤ))) := fun r => by
    rw [c1_eq hdg M r, c1_eq heg M' r, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun K _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun L _ => ?_
    rw [← nfl_un, pow_add]; ring
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun K hK => ?_
  rw [sum_comm]
  refine sum_congr rfl fun L hL => ?_
  rw [← mul_sum]
  congr 1
  have hU : K ∪ L ⊆ range 4 := union_subset (mem_powerset.mp hK) (mem_powerset.mp hL)
  simp_rw [nfl_sum hU, sum_mul]
  rw [sum_comm]; refine sum_congr rfl fun B0 h0 => ?_
  rw [sum_comm]; refine sum_congr rfl fun B1 h1 => ?_
  rw [sum_comm]; refine sum_congr rfl fun B2 h2 => ?_
  rw [sum_comm]; refine sum_congr rfl fun B3 h3 => ?_
  simp_rw [mul_assoc (sgB (K ∪ L) 0 B0 * sgB (K ∪ L) 1 B1 * sgB (K ∪ L) 2 B2 * sgB (K ∪ L) 3 B3)]
  rw [← mul_sum]
  congr 1
  have o := fun w y => one3 dj W (fun k => nv dg c (thr c K (dg w)) k) (fun k => nv eg ec (thr ec L (eg y)) k) (B := fun j => if j = 0 then B0 else if j = 1 then B1 else if j = 2 then B2 else B3) fun j hj => by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    exacts [PB_sub h0, PB_sub h1, PB_sub h2, PB_sub h3]
  simp only [if_true, one_ne_zero, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, show (3 : ℕ) ≠ 2 by norm_num] at o
  unfold pairSum gS
  rw [sum_mul_sum, sum_mul]
  simp_rw [sum_mul, ← o]
  simp_rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset (Z → Lf)))]
  refine sum_congr rfl fun r _ => ?_
  simp_rw [← mul_sum, ← sum_mul]
  unfold bt
  rw [sum_mul_sum]
end

theorem cardRank : Fintype.card Rank = 512 := Fintype.card_fin 512
abbrev Block := List (List ℕ)
abbrev Data := List Block
def both (A : ℕ) (G H : Data) (W : List ℕ) : List (Block × Block) :=
  fL (swL W 0) fun S => fm (fun U => mp (fun r => (tJ A G S U r,tJ A H S U r))
    (fL (sI U) fun As => CBJ W As)) (List.range 16)
def rows (PR : Data) (K : List (Block × Block)) (a a' s : ℕ) : List (List ℕ) := mp (fun t => fL (get [] t.1 0) fun h =>
  [Nat.mul (get 0 h 1) (an (fun ij => Nat.mul (get 0 (get [] t.1 (Nat.succ (get 0 ij 0))) a) (get 0 (get [] t.2 (Nat.succ (get 0 ij 1))) a')) (get [] PR (Nat.add (Nat.mul 16 (Nat.mod (Nat.add s (get 0 h 0)) 2)) (get 0 h 3))) 0), get 0 h 2]) K

section
variable {V : Type} [Fintype V] {dg eg : V → ℕ → ℕ} {cp ep : List ℕ} {NT ET : T4}
    (h : CdOk dg cp NT) (g : CdOk eg ep ET)
include h g
theorem value {A : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] {M M' : Finset Z} (dj : Disjoint M M') (ha : M.card < A) (ha' : M'.card < A) (W : List ℕ) :
    (vJ (rows PRg (both A (grT NT cp 1) (grT ET ep 1) W) M.card M'.card 0) (Fintype.card Z - M.card - M'.card) : ℤ) - vJ (rows PRg (both A (grT NT cp 1) (grT ET ep 1) W) M.card M'.card 1) (Fintype.card Z - M.card - M'.card) =
      ∑ r : Z → Lf, c1 dg M 0 r * c1 eg M' 0 r * ∏ i, (wf W (r i) : ℤ) := by
  generalize hb : Fintype.card Z - M.card - M'.card = b
  have hp : ∀ s, (vJ (rows PRg (both A (grT NT cp 1) (grT ET ep 1) W) M.card M'.card s) b : ℤ) = ∑ U ∈ range 16, ((CBJ W (sI U)).map fun r => (vf r 1 : ℤ) *
      ((((get [] PRg (16 * ((s + vf r 0) % 2) + U)).map fun ij => (vf (gJ A (grT NT cp 1) (swL W 0) U r (vf ij 0)) M.card : ℤ) * vf (gJ A (grT ET ep 1) (swL W 0) U r (vf ij 1)) M'.card).sum) * (∑ k ∈ range 5, xS (swL W 0) r.tail.tail k) ^ b)).sum := fun s => by
    unfold vJ rows both
    rw [an_eq, zero_add, fL_eq, mp_eq, List.map_map, fm_eq, Nat.cast_list_sum, List.map_map, flat_sum, sumR]
    refine sum_congr rfl fun U hU => ?_
    rw [fL_eq, mp_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    simp only [Function.comp, tJ, fL_eq]
    generalize hL : get [] PRg (16 * ((s + vf r 0) % 2) + U) = L
    have bd : ∀ ij ∈ L, vf ij 0 < 16 ∧ vf ij 1 < 16 := by
      have q : ∀ u < 32, ∀ ij ∈ get [] PRg u, vf ij 0 < 16 ∧ vf ij 1 < 16 := by decide +kernel
      rw [← hL]; exact q _ (by have := mem_range.mp hU; omega)
    have p1 : ∀ H H' : List ℕ, ∀ ij ∈ L, Nat.mul (vf (get [] (H :: tab 16 (gJ A (grT NT cp 1) (swL W 0) U r)) (Nat.succ (vf ij 0))) M.card)
        (vf (get [] (H' :: tab 16 (gJ A (grT ET ep 1) (swL W 0) U r)) (Nat.succ (vf ij 1))) M'.card) =
        vf (gJ A (grT NT cp 1) (swL W 0) U r (vf ij 0)) M.card * vf (gJ A (grT ET ep 1) (swL W 0) U r (vf ij 1)) M'.card   := fun H H' ij hij => by
      change vf (get [] (tab 16 (gJ A (grT NT cp 1) (swL W 0) U r)) (vf ij 0)) M.card * vf (get [] (tab 16 (gJ A (grT ET ep 1) (swL W 0) U r)) (vf ij 1)) M'.card = _
      rw [get_tab [] _ (bd ij hij).1, get_tab [] _ (bd ij hij).2]
    change ((vf r 1 * an _ (get [] PRg (16 * ((s + vf r 0) % 2) + U)) 0 * (an (fun k => Nat.sub (get 0 (swL W 0) k) (get 0 (List.tail (List.tail r)) k)) (List.range 5) 0) ^ b : ℕ) : ℤ) = _
    rw [hL, an_eq, an_eq, zero_add, zero_add, List.map_congr_left (p1 _ _), sumR]
    unfold xS
    push_cast [Nat.cast_list_sum, List.map_map]
    rw [mul_assoc]; rfl
  have q1 : ∀ U ∈ range 16, ∀ r ∈ CBJ W (sI U), ∀ s < 2, ((get [] PRg (16 * s + U)).map fun ij => (vf (gJ A (grT NT cp 1) (swL W 0) U r (vf ij 0)) M.card : ℤ) * vf (gJ A (grT ET ep 1) (swL W 0) U r (vf ij 1)) M'.card).sum =
      ∑ i ∈ range 16, ∑ j ∈ range 16, if uix i j = 16 * s + U then gS dg (vf cp) (swL W 0) r.tail.tail M.card (sI i).toFinset * gS eg (vf ep) (swL W 0) r.tail.tail M'.card (sI j).toFinset else 0 := fun U hU r _ s hs => by
    have hU := mem_range.mp hU
    rw [PR_sum (fun i j => (vf (gJ A (grT NT cp 1) (swL W 0) U r i) M.card : ℤ) * vf (gJ A (grT ET ep 1) (swL W 0) U r j) M'.card) (by omega)]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    split_ifs with c
    · obtain ⟨l1, l2⟩ := lor_ok i (mem_range.mp hi) j (mem_range.mp hj)
      rw [c, show (16 * s + U) % 16 = U by omega] at l1 l2
      rw [gJ_eq h ha _ r (mem_range.mp hi) l1, gJ_eq g ha' _ r (mem_range.mp hj) l2]
    · rfl
  have q2 : ∀ U ∈ range 16, ∀ r ∈ CBJ W (sI U), (vf r 1 : ℤ) * (((get [] PRg (16 * ((0 + vf r 0) % 2) + U)).map fun ij => (vf (gJ A (grT NT cp 1) (swL W 0) U r (vf ij 0)) M.card : ℤ) * vf (gJ A (grT ET ep 1) (swL W 0) U r (vf ij 1)) M'.card).sum * (∑ k ∈ range 5, xS (swL W 0) r.tail.tail k) ^ b) -
      (vf r 1 : ℤ) * (((get [] PRg (16 * ((1 + vf r 0) % 2) + U)).map fun ij => (vf (gJ A (grT NT cp 1) (swL W 0) U r (vf ij 0)) M.card : ℤ) * vf (gJ A (grT ET ep 1) (swL W 0) U r (vf ij 1)) M'.card).sum * (∑ k ∈ range 5, xS (swL W 0) r.tail.tail k) ^ b) =
      ∑ s ∈ range 2, (-1) ^ s * ∑ i ∈ range 16, ∑ j ∈ range 16, if uix i j = 16 * s + U then (-1 : ℤ) ^ vf r 0 * ((vf r 1 : ℤ) * pairSum dg eg (vf cp) (vf ep) (swL W 0) M.card M'.card b (sI i).toFinset (sI j).toFinset r.tail.tail) else 0 := fun U hU r hr => by
    have f : ∀ s, (∑ i ∈ range 16, ∑ j ∈ range 16, if uix i j = 16 * s + U then (-1 : ℤ) ^ vf r 0 * ((vf r 1 : ℤ) * pairSum dg eg (vf cp) (vf ep) (swL W 0) M.card M'.card b (sI i).toFinset (sI j).toFinset r.tail.tail) else 0) =
        (-1 : ℤ) ^ vf r 0 * ((vf r 1 : ℤ) * ((∑ i ∈ range 16, ∑ j ∈ range 16, if uix i j = 16 * s + U then gS dg (vf cp) (swL W 0) r.tail.tail M.card (sI i).toFinset * gS eg (vf ep) (swL W 0) r.tail.tail M'.card (sI j).toFinset else 0) * (∑ k ∈ range 5, xS (swL W 0) r.tail.tail k) ^ b)) := fun s => by
      simp only [sum_mul, mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split_ifs
      · rfl
      · simp
    rw [rg2, f, f, ← q1 U hU r hr 0 (by norm_num), ← q1 U hU r hr 1 (by norm_num)]
    rcases Nat.mod_two_eq_zero_or_one (vf r 0) with c | c
    · rw [show (0 + vf r 0) % 2 = 0 by omega, show (1 + vf r 0) % 2 = 1 by omega, neg_one_pow_eq_pow_mod_two (n := vf r 0), c]; ring
    · rw [show (0 + vf r 0) % 2 = 1 by omega, show (1 + vf r 0) % 2 = 0 by omega, neg_one_pow_eq_pow_mod_two (n := vf r 0), c]; ring
  have q3 : (vJ (rows PRg (both A (grT NT cp 1) (grT ET ep 1) W) M.card M'.card 0) b : ℤ) - vJ (rows PRg (both A (grT NT cp 1) (grT ET ep 1) W) M.card M'.card 1) b = ∑ U ∈ range 16, ∑ s ∈ range 2, (-1 : ℤ) ^ s * ∑ i ∈ range 16, ∑ j ∈ range 16, if uix i j = 16 * s + U then
      ((CBJ W (sI U)).map fun r => (-1 : ℤ) ^ vf r 0 * ((vf r 1 : ℤ) * pairSum dg eg (vf cp) (vf ep) (swL W 0) M.card M'.card b (sI i).toFinset (sI j).toFinset r.tail.tail)).sum else 0 := by
    rw [hp, hp, ← sum_sub_distrib]
    refine sum_congr rfl fun U hU => ?_
    rw [map_sub_sum, List.map_congr_left (q2 U hU), sum_map_comm']
    refine sum_congr rfl fun s _ => ?_
    rw [List.sum_map_mul_left, sum_map_comm']
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sum_map_comm']
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · rfl
    · simp
  rw [q3]
  have r1 := rix fun u => (-1 : ℤ) ^ (u / 16) * ∑ i ∈ range 16, ∑ j ∈ range 16, if uix i j = u then
      ((CBJ W (sI (u % 16))).map fun r => (-1 : ℤ) ^ vf r 0 * ((vf r 1 : ℤ) * pairSum dg eg (vf cp) (vf ep) (swL W 0) M.card M'.card b (sI i).toFinset (sI j).toFinset r.tail.tail)).sum else 0
  beta_reduce at r1
  have r2 : ∀ U ∈ range 16, ∀ s ∈ range 2, (-1 : ℤ) ^ s * (∑ i ∈ range 16, ∑ j ∈ range 16, if uix i j = 16 * s + U then
      ((CBJ W (sI U)).map fun r => (-1 : ℤ) ^ vf r 0 * ((vf r 1 : ℤ) * pairSum dg eg (vf cp) (vf ep) (swL W 0) M.card M'.card b (sI i).toFinset (sI j).toFinset r.tail.tail)).sum else 0) =
      (-1 : ℤ) ^ ((16 * s + U) / 16) * ∑ i ∈ range 16, ∑ j ∈ range 16, if uix i j = 16 * s + U then
      ((CBJ W (sI ((16 * s + U) % 16))).map fun r => (-1 : ℤ) ^ vf r 0 * ((vf r 1 : ℤ) * pairSum dg eg (vf cp) (vf ep) (swL W 0) M.card M'.card b (sI i).toFinset (sI j).toFinset r.tail.tail)).sum else 0 := fun U hU s _ => by
    have := mem_range.mp hU
    rw [show (16 * s + U) / 16 = s by omega, show (16 * s + U) % 16 = U by omega]
  rw [sum_congr rfl fun U hU => sum_congr rfl (r2 U hU), r1, avoid (c := vf cp) (ec := vf ep) h.le g.le dj W, hb, sI_sum]
  simp only [mul_sum (s := range 16)]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm, sI_sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨u1, u2, u3⟩ := uix_ok i (mem_range.mp hi) j (mem_range.mp hj)
  simp only [mul_ite, mul_zero]
  rw [sum_ite_eq, if_pos (mem_range.mpr u1), u3, ← neg_one_pow_eq_pow_mod_two, u2, CBJ_ok W (sI (uix i j % 16)) (pairSum dg eg (vf cp) (vf ep) (swL W 0) M.card M'.card b (sI i).toFinset (sI j).toFinset)]
end
theorem projected {A a a' s : ℕ} (ha : a < A) (ha' : a' < A) (hs : s < 2) (t u2 : Block) (he : get [] u2 0 = get [] t 0) (ht : t.length = 17) (hU : vf (get [] t 0) 3 < 16) :
    zdJ (get [] (prJ A PIg t) (Nat.succ (Nat.add (Nat.mul A s) a))) (get [] (prJ A PIg u2) (Nat.succ (Nat.add (Nat.mul A 2) a'))) 0 =
      vf (get [] t 0) 1 * ((get [] PRg (16 * ((s + vf (get [] t 0) 0) % 2) + vf (get [] t 0) 3)).map fun ij => vf (get [] t (vf ij 0 + 1)) a * vf (get [] u2 (vf ij 1 + 1)) a').sum := by
  have tl : t.tail.length = 16 := by rw [List.length_tail, ht]
  have g0 : ∀ (a i : ℕ), i < 16 → vf (mp (fun l => get 0 l a) t.tail) i = vf (get [] t (i + 1)) a := fun a i hi => by
    rw [get_mp [] 0 _ _ (by omega)]; cases t <;> rfl
  have fl : ∀ (f : ℕ → List (List ℕ)), (∀ s, (f s).length = A) → ∀ s < 2, ∀ a < A, get [] (fm f (List.range 2)) (A * s + a) = get [] (f s) a ∧ (fm f (List.range 2)).length = A * 2 := fun f hf s hs a ha => by
    have e : fm f (List.range 2) = f 0 ++ f 1 := by rw [fm_eq]; simp [List.range_succ]
    rw [e, List.length_append, hf, hf, get_eq, get_eq]
    refine ⟨?_, by ring⟩
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl
    · rw [mul_zero, zero_add, List.getD_append _ _ _ _ (by rw [hf]; exact ha)]
    · rw [List.getD_append_right _ _ _ _ (by rw [hf]; omega), hf]; congr 1; omega
  have tb : ∀ {f : ℕ → List ℕ}, (tab A f).length = A := by simp [tab, mp_eq]
  generalize hh : get [] t 0 = h at *
  have u32 : 16 * ((s + vf h 0) % 2) + vf h 3 < 32 := by omega
  generalize hu : 16 * ((s + vf h 0) % 2) + vf h 3 = u at *
  unfold prJ
  rw [he,hh]
  simp only [fLL_eq, fL_eq]
  change zdJ (get [] (app _ _) (A * s + a)) (get [] (app _ _) (A * 2 + a')) 0 = _
  obtain ⟨f1, f2⟩ := fl (fun s => tab A fun a => mp (fun j => Nat.mul (get 0 h 1) (an (get 0 (mp (fun l => get 0 l a) t.tail)) (get [] (get [] PIg (Nat.add (Nat.mul 16 (Nat.mod (Nat.add s (get 0 h 0)) 2)) (get 0 h 3))) j) 0)) (sbU (get 0 h 3))) (fun _ => tb) s hs a ha
  rw [app_get, app_get, f2, show (fm (fun s => tab A fun a => mp (fun j => Nat.mul (get 0 h 1) (an (get 0 (mp (fun l => get 0 l a) u2.tail)) (get [] (get [] PIg (Nat.add (Nat.mul 16 (Nat.mod (Nat.add s (get 0 h 0)) 2)) (get 0 h 3))) j) 0)) (sbU (get 0 h 3))) (List.range 2)).length = A * 2 by simp [fm_eq,List.range_succ, tb,mul_two], if_pos (by nlinarith), if_neg (by omega), f1, Nat.add_sub_cancel_left, get_tab [] _ ha, get_tab [] _ ha']
  change zdJ (mp (fun j => Nat.mul (get 0 h 1) (an _ (get [] (get [] PIg (16 * ((s + vf h 0) % 2) + vf h 3)) j) 0)) _) _ 0 = _
  rw [hu, zdJ_mp, zero_add]
  have sU : ∀ f : ℕ → ℕ, ((sbU (vf h 3)).map f).sum = ∑ j ∈ range 16, if Nat.lor j (vf h 3) = vf h 3 then f j else 0 := fun f => by
    unfold sbU
    rw [fm_eq, flat_sum, sumR]
    exact sum_congr rfl fun j _ => by rw [cond_beq]; split_ifs <;> simp
  rw [sU]
  zify
  rw [List.map_map, show (Nat.cast ∘ fun ij => vf (get [] t (vf ij 0 + 1)) a * vf (get [] u2 (vf ij 1 + 1)) a' : List ℕ → ℤ) = fun ij => (vf (get [] t (vf ij 0 + 1)) a : ℤ) * vf (get [] u2 (vf ij 1 + 1)) a' from funext fun _ => Nat.cast_mul _ _,
    PR_sum (fun i j => (vf (get [] t (i + 1)) a : ℤ) * vf (get [] u2 (j + 1)) a') u32, sum_comm, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.mp hj
  by_cases c : Nat.lor j (vf h 3) = vf h 3
  · rw [if_pos (congrArg _ c), an_eq, zero_add]
    unfold PIg
    rw [get_tab [] _ u32, get_tab [] _ hj, Nat.mul_eq, Nat.cast_mul, Nat.cast_list_sum, List.map_map, fm_eq, flat_sum, sumR, mul_assoc, sum_mul]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [cond_beq]
    split_ifs
    · rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; simp only [Function.comp]; rw [g0 a i (mem_range.mp hi)]
    · simp
  · rw [if_neg fun h => c (by exact_mod_cast h)]; symm
    refine mul_eq_zero_of_right _ (sum_eq_zero fun i hi => if_neg fun e => c ?_)
    have := (lor_ok i (mem_range.mp hi) j hj).2
    rwa [e, show u % 16 = vf h 3 by omega] at this

def composite (p : Block × Block) : Block :=
  (prJ 8 PIg p.1).take 17 ++ (prJ 8 PIg p.2).drop 17

theorem join (G H : Data) (W : List ℕ) :
    Split.stitch (mp (prJ 8 PIg) (KJ 8 G W)) (mp (prJ 8 PIg) (KJ 8 H W)) =
    mp composite (both 8 G H W) := by
  have e : (both 8 G H W).map Prod.fst = KJ 8 G W ∧
      (both 8 G H W).map Prod.snd = KJ 8 H W := by
    simp only [both, KJ, fL_eq, fm_eq, mp_eq, List.map_flatMap, List.map_map,Function.comp_def]
    exact ⟨trivial,trivial⟩
  rw [← e.1, ← e.2]
  simp only [Split.stitch,mp_eq,List.map_map,List.zipWith_map,List.zipWith_self]
  rfl

theorem firstPart (p : Block × Block) {i : ℕ} (hi : i < 17) :
    get [] (composite p) i = get [] (prJ 8 PIg p.1) i := by
  have l : (prJ 8 PIg p.1).length = 25 := by
    simp [prJ,fL_eq,app_eq,fm_eq,List.range_succ,tab,mp_eq,fLL_eq]
  rw [composite,get_eq,List.getD_append _ _ _ _ (by simp [l,hi])]
  simp [get_eq,List.getD_eq_getElem?_getD,hi]
theorem secondPart (p : Block × Block) {i : ℕ} (hi : 17 ≤ i) :
    get [] (composite p) i = get [] (prJ 8 PIg p.2) i := by
  have l : (prJ 8 PIg p.1).length = 25 := by
    simp [prJ,fL_eq,app_eq,fm_eq,List.range_succ,tab,mp_eq,fLL_eq]
  rw [composite,get_eq,List.getD_append_right _ _ _ _ (by simp [l,hi])]
  simp [get_eq,List.getD_eq_getElem?_getD,List.getElem?_drop,l,Nat.add_sub_of_le hi]

theorem matching (G H : Data) (W : List ℕ) (p : Block × Block) (hp : p ∈ both 8 G H W) :
    get [] p.2 0 = get [] p.1 0 ∧ p.1.length = 17 ∧ vf (get [] p.1 0) 3 < 16 := by
  unfold both at hp
  rw [fL_eq, fm_eq] at hp
  obtain ⟨U, hU, hp⟩ := List.mem_flatMap.mp hp
  rw [mp_eq] at hp
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
  simp only [tJ,fL_eq]
  exact ⟨rfl,by simp [tab,mp_eq],List.mem_range.mp hU⟩

theorem fast {a a' s : ℕ} (ha : a < 8) (ha' : a' < 8) (hs : s < 2) (G H : Data) (W : List ℕ) (b : ℕ) :
    vJ (lF 8 (GPJ (mp composite (both 8 G H W))) a a' s) b = vJ (rows PRg (both 8 G H W) a a' s) b := by
  unfold vJ lF rows
  rw [an_eq, an_eq]
  congr 1
  generalize hΓ : GPJ (mp composite (both 8 G H W)) = Γ
  rw [mp_eq, mp_eq, List.map_map, List.map_map]
  subst hΓ
  have e := (GPJ_ok (mp composite (both 8 G H W)) (fun t => zdJ (get [] t (Nat.succ (Nat.add (Nat.mul 8 s) a))) (get [] t (Nat.succ (Nat.add (Nat.mul 8 2) a'))) 0) b).1
  unfold gvJ at e
  refine Eq.trans ?_ (e.trans ?_)
  · refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
    simp only [Function.comp, an_eq, zero_add]; rfl
  · rw [mp_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp, fL_eq]
    obtain ⟨he,hl,hu⟩ := matching G H W t ht
    rw [firstPart t (by simp only [Nat.succ_eq_add_one,Nat.add_eq,Nat.mul_eq]; omega),
      secondPart t (by simp only [Nat.succ_eq_add_one,Nat.add_eq,Nat.mul_eq]; omega),
      projected ha ha' hs t.1 t.2 he hl hu, an_eq, zero_add]
    have hdr : vf (get [] (composite t) 0) 0 = vf (get [] t.1 0) 2 := by
      rw [firstPart t (by decide)]; unfold prJ; rw [fL_eq, fL_eq]; rfl
    rw [hdr]; rfl

section
variable {dg eg : Rank → ℕ → ℕ} {cp ep : List ℕ} {NT ET : T4}
    (h : CdOk dg cp NT) (g : CdOk eg ep ET)
include h g
open Split (big wt uJ uJb)
theorem ordered {G H : Data} (hG : grT NT cp 1 = G) (hH : grT ET ep 1 = H)
    (ck : Split.rowsOK (Split.stitch (Split.project G) (Split.project H)))
    {Z : Type} [Fintype Z] [DecidableEq Z] {M M' : Finset Z} (dj : Disjoint M M') (hs : Fintype.card Z ≤ 28) (ha : M.card < 8) (ha' : M'.card ≤ M.card) (hb : Fintype.card Z - M.card - M'.card < 29) {x : ℕ} (hx : x ≤ Fintype.card Z) :
    (∑ r : Z → Lf, if ht 0 r = x then c1 dg M 0 r * c1 eg M' 0 r * ∏ i, (wf wt (r i) : ℤ) else 0) * Q40 ≤
      ((get 0 (get [] (get [] uJ M.card) M'.card) (Fintype.card Z - M.card - M'.card) / P64 ^ x % P64 : ℕ) : ℤ) * ((Fintype.card Rank : ℤ) ^ (M.card + M'.card + 2) * 16384 ^ Fintype.card Z) := by
  subst hG
  subst hH
  have c0 : ok0 (Nat.mul 2 8) (Fintype.card Rank) 28 big 0 wt = true := by
    rw [cardRank]; decide +kernel
  have Ms : M.card + M'.card ≤ Fintype.card Z := by rw [← card_union_of_disjoint dj]; exact card_le_univ _
  have n0 : ∀ r : Z → Lf, 0 ≤ c1 dg M 0 r * c1 eg M' 0 r := fun r => mul_nonneg (c1_nonneg M 0 r) (c1_nonneg M' 0 r)
  have le : ∀ r : Z → Lf, c1 dg M 0 r * c1 eg M' 0 r ≤ (Fintype.card Rank : ℤ) ^ (M.card + M'.card + 2) := fun r =>
    (mul_le_mul (c1_le M 0 r) (c1_le M' 0 r) (c1_nonneg M' 0 r) (by positivity)).trans_eq (by ring)
  obtain ⟨w0,w1,c0⟩ := ok0_w c0
  have c3 := ck M.card (by omega) M'.card ha'
  unfold Split.project at c3
  rw [← PI_eq, join, fLL_eq, fLL_eq] at c3
  have c3 := al_ok c3 (Fintype.card Z - M.card - M'.card) (cols_mem hb (by simp only [Nat.add_eq]; omega))
  rw [fN_eq, fN_eq, fast ha (lt_of_le_of_lt ha' ha) (by norm_num),
    fast ha (lt_of_le_of_lt ha' ha) (by norm_num)] at c3
  have t := value h g dj ha (lt_of_le_of_lt ha' ha) (mk wt 16 big 1)
  have t0 : 0 ≤ ∑ r : Z → Lf, c1 dg M 0 r * c1 eg M' 0 r * ∏ i, (wf (mk wt 16 big 1) (r i) : ℤ) := sum_nonneg fun r _ => mul_nonneg (n0 r) (prod_nonneg fun i _ => by positivity)
  have ms : Nat.add (Nat.add M.card M'.card) (Fintype.card Z - M.card - M'.card) = Fintype.card Z := by simp only [Nat.add_eq]; omega
  rw [ms, ← cardRank] at c3
  generalize vJ (rows PRg (both 8 (grT NT cp 1) (grT ET ep 1) (mk wt 16 big 1)) M.card M'.card 0) (Fintype.card Z - M.card - M'.card) = N0 at t c3
  generalize vJ (rows PRg (both 8 (grT NT cp 1) (grT ET ep 1) (mk wt 16 big 1)) M.card M'.card 1) (Fintype.card Z - M.card - M'.card) = N1 at t c3
  have t : ((Nat.sub N0 N1 : ℕ) : ℤ) = ∑ r : Z → Lf, c1 dg M 0 r * c1 eg M' 0 r * ∏ i, (wf (mk wt 16 big 1) (r i) : ℤ) := by rw [Nat.sub_eq]; omega
  have k := ck1_ok c3 x (Nat.lt_succ_of_le hx)
  have g : ∀ r : Z → Lf, (((c1 dg M 0 r * c1 eg M' 0 r).toNat : ℕ) : ℤ) = c1 dg M 0 r * c1 eg M' 0 r := fun r => Int.toNat_of_nonneg (n0 r)
  rw [mul_comm Q40, ← mul_assoc, slot1 wt w0 (G := Fintype.card Rank ^ (M.card + M'.card + 2)) (fun r => (c1 dg M 0 r * c1 eg M' 0 r).toNat) (fun r => by have := le r; zify; rw [g]; exact this)
    (ok0_ok c0 (Nat.pow_le_pow_right (Nat.le_of_ble_eq_true (cnd (cnd c0).2).1) (by simp only [Nat.mul_eq]; omega)) hs) (by zify; rw [t]; exact sum_congr rfl fun r _ => by rw [g])] at k
  have k : ((_ : ℕ) : ℤ) ≤ ((_ : ℕ) : ℤ) := Int.ofNat_le.mpr k
  refine Eq.trans_le ?_ (k.trans_eq ?_)
  · push_cast; refine congrArg (fun v : ℤ => v * (Q40 : ℤ)) ?_; exact sum_congr rfl fun r _ => by split_ifs; exacts [by rw [g], rfl]
  · simp only [Nat.mul_eq, Nat.pow_eq, Nat.add_eq]; push_cast; rfl
end

noncomputable section
open Split (big wt uJ uJb)
def dg (s : Bool) := digits (if s then Row.synth else Row.raw)
variable {Z : Type} [Fintype Z] [DecidableEq Z]
theorem cells (s t : Bool) {M M' : Finset Z} (dj : Disjoint M M') (hq : Fintype.card Z ≤ 28)
    (ha : M.card < 8) (ha' : M'.card ≤ M.card) (hb : Fintype.card Z - M.card - M'.card < 29)
    {x : ℕ} (hx : x ≤ Fintype.card Z) :
    (∑ r : Z → Lf, if ht 0 r = x then c1 (dg s) M 0 r * c1 (dg t) M' 0 r * ∏ i, (wf wt (r i) : ℤ) else 0) * Q40 ≤
      ((get 0 (get [] (get [] uJ M.card) M'.card) (Fintype.card Z - M.card - M'.card) / P64 ^ x % P64 : ℕ) : ℤ) *
        ((Fintype.card Rank : ℤ) ^ (M.card + M'.card + 2) * 16384 ^ Fintype.card Z) := by
  have self (G : Data) : Split.stitch G G = G := by
    simp [Split.stitch,List.zipWith_self]
  cases s <;> cases t
  · exact ordered cdRaw cdRaw Split.grid0 Split.grid0 (by rw [self]; exact Split.ordered00) dj hq ha ha' hb hx
  · exact ordered cdRaw cdSynth Split.grid0 Split.grid1 Split.ordered01 dj hq ha ha' hb hx
  · exact ordered cdSynth cdRaw Split.grid1 Split.grid0 Split.ordered10 dj hq ha ha' hb hx
  · exact ordered cdSynth cdSynth Split.grid1 Split.grid1 (by rw [self]; exact Split.ordered11) dj hq ha ha' hb hx

def mass (s : Bool) (M : Finset Z) (l : Lf) (r : Z → Lf) : ℚ :=
  (c1 (dg s) M l r : ℚ) / (Fintype.card Rank : ℚ) ^ (M.card + 1)

theorem nonneg (s : Bool) (M : Finset Z) (l : Lf) (r : Z → Lf) : 0 ≤ mass s M l r :=
  div_nonneg (by norm_cast; exact c1_nonneg M l r) (by positivity)
theorem unit (s : Bool) (M : Finset Z) (l : Lf) (r : Z → Lf) : mass s M l r ≤ 1 := by
  unfold mass
  rw [div_le_one (by positivity)]
  exact_mod_cast c1_le (dg := dg s) M l r

theorem mixed (s t : Bool) {M M' : Finset Z} (dj : Disjoint M M') (hZ : Fintype.card Z ≤ 28)
    {x : ℕ} (hx : x ≤ Fintype.card Z) (l : Lf) :
    umean (Z → Lf) (fun r => if P512S.hs univ {l} r = x then
      mass s M l r * mass t M' l r * (1382/1024)^P512S.hs univ {l+8} r else 0) ≤
      jT 8 29 uJ uJb M.card M'.card (Fintype.card Z - M.card - M'.card) x := by
  let σ := sg id (fun _ _ => rfl) l
  have hσ : Aut σ := sg_aut id (fun _ _ => rfl) l
  have e : σ 0 = l := s1_0 l
  let ω := o8 l (1382/1024) 1
  have ω0 : ∀ x, 0 ≤ ω x := o8_nonneg _ (by norm_num) zero_le_one
  have hω : ∀ x, ω (σ x) ≤ wf wt x / 1024 := by
    rw [Split.wt_eq]
    exact o8_le (by norm_num) (by norm_num)
  suffices umean (Z → Lf) (fun r => if P512S.hs univ {σ 0} r = x then
      mass s M l r * mass t M' l r * ∏ i, ω (r i) else 0) ≤
      jT 8 29 uJ uJb M.card M'.card (Fintype.card Z - M.card - M'.card) x by
    simpa only [e,ω,o8_prod,one_pow,mul_one] using this
  have c0 : (0 : ℚ) < Fintype.card Rank := by exact_mod_cast Fintype.card_pos
  have pw : ∀ r : Z → Lf, 0 ≤ ∏ i : Z, ω (r i) := fun r => prod_nonneg fun i _ => ω0 _
  have Ms : M.card + M'.card ≤ Fintype.card Z := by rw [← card_union_of_disjoint dj]; exact card_le_univ _
  have ex : ∀ (s t : Bool) {M M' : Finset Z}, Disjoint M M' → M.card < 8 → M'.card ≤ M.card → Fintype.card Z - M.card - M'.card < 29 →
      umean (Z → Lf) (fun r => if P512S.hs univ {σ 0} r = x then mass s M l r * mass t M' l r * ∏ i, ω (r i) else 0) ≤ ((get 0 (get [] (get [] uJ M.card) M'.card) (Fintype.card Z - M.card - M'.card) / P64 ^ x % P64 : ℕ) : ℚ) / Q40 := fun s t {M M'} dj ha ha' hn => by
    have cn : ((Fintype.card Rank : ℚ) ^ (M.card + M'.card + 2)).num = (Fintype.card Rank : ℤ) ^ (M.card + M'.card + 2) := by rw [show (Fintype.card Rank : ℚ) ^ (M.card + M'.card + 2) = ((Fintype.card Rank ^ (M.card + M'.card + 2) : ℕ) : ℚ) by push_cast; rfl, Rat.num_natCast]; push_cast; rfl
    refine to_mean σ wt ω ω0 hω (fun r => P512S.hs univ {σ 0} r = x) (fun r => mass s M l r * mass t M' l r) (fun r => c1 (dg s) M 0 r * c1 (dg t) M' 0 r) (c := (Fintype.card Rank : ℚ) ^ (M.card + M'.card + 2)) (by positivity) (fun r => mul_nonneg (c1_nonneg M 0 r) (c1_nonneg M' 0 r)) (fun r => ?_) Q40_pos ?_ (by rw [cn]; push_cast; rfl)
    · rw [← e]
      unfold mass
      rw [c1_aut hσ, c1_aut hσ, div_mul_div_comm, ← pow_add,
        show M.card + 1 + (M'.card + 1) = M.card + M'.card + 2 by ring]
      rw [Int.cast_mul]
    rw [cn]
    simp only [hs_ht, ht_perm]
    exact cells s t dj hZ ha ha' hn hx

  have on : ∀ (s t : Bool) (M M' : Finset Z),
      umean (Z → Lf) (fun r => if P512S.hs univ {σ 0} r = x then
        mass s M l r * mass t M' l r * ∏ i, ω (r i) else 0) ≤
        t3 8 uJb M.card (Fintype.card Z - M.card) x := by
    intro s t M M'
    refine le_trans (b := umean (Z → Lf) (fun r => if P512S.hs univ {σ 0} r = x then
      mass s M l r * ∏ i, ω (r i) else 0)) (umean_mono fun r => ?_) ?_
    · split
      · exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (nonneg s M l r) (unit t M' l r)) (pw r)
      · exact le_rfl
    cases s
    · have cb := Split.fallback0
      rw [← cardRank] at cb
      exact fin1 cdRaw (tg1 cdRaw) Split.grid0 (by norm_num) (by rw [pow_one])
        (by norm_num) (by norm_num) Q40_pos cb M hZ (fun _ => by omega) hx hσ ω ω0 hω
        (mass false M l) (fun r => by rw [e]; exact le_rfl)
    · have cb := Split.fallback1
      rw [← cardRank] at cb
      exact fin1 cdSynth (tg1 cdSynth) Split.grid1 (by norm_num) (by rw [pow_one])
        (by norm_num) (by norm_num) Q40_pos cb M hZ (fun _ => by omega) hx hσ ω ω0 hω
        (mass true M l) (fun r => by rw [e]; exact le_rfl)
  have sw : (fun r : Z → Lf => if P512S.hs univ {σ 0} r = x then
      mass s M l r * mass t M' l r * ∏ i, ω (r i) else 0) =
      fun r => if P512S.hs univ {σ 0} r = x then
        mass t M' l r * mass s M l r * ∏ i, ω (r i) else 0 :=
    funext fun r => by rw [mul_comm (mass s M l r)]
  unfold jT
  split_ifs with h1 h2
  · rcases le_total M'.card M.card with h | h
    · rw [max_eq_left h, min_eq_right h]; exact ex s t dj h1.1 h h1.2.2
    · rw [max_eq_right h, min_eq_left h, sw, Nat.sub_right_comm]; exact ex t s dj.symm h1.2.1 h (by omega)
  · have := on s t M M'; rwa [show Fintype.card Z - M.card = M'.card + (Fintype.card Z - M.card - M'.card) by omega] at this
  · rw [sw]; have := on t s M' M; rwa [show Fintype.card Z - M'.card = M.card + (Fintype.card Z - M.card - M'.card) by omega] at this
end

end Pair54.Mix11
