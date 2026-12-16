-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import Mathlib.Data.List.GetD
import ShrincsGolfCandidate.Match.SkelCodec
import ShrincsGolfCandidate.Match.OfferCaps
import ShrincsGolfCandidate.S2795.BudVSkip

/-! The first cut digits have one fewer choice. Count the accepted ranks by
transport to the three-tier fold, avoiding a second polynomial evaluation. -/

namespace ShrincsGolfCandidate.S2769.Bud

open ShrincsGolfCandidate.S2795 (cntW unrankHalf)
open ShrincsGolfCandidate.S2795.WotsCode (find find_succ find_bij HalfOK unrankHalf_bij)
open ShrincsGolfCandidate.S2795.Budgets.SignV (card_low_carry)
open ShrincsGolfCandidate.S54F
open Finset

def CutOK (w cut k s : Nat) (v : List Nat) : Prop :=
  v.length = k ∧ (∀ i < k, v.getD i 0 < w - if i < cut then 1 else 0) ∧ v.sum = s

theorem findCut_eq (w cut k s : Nat) : ∀ fuel d r, findCut w cut k s fuel d r =
    find (fun d => if d ≤ s then cntCut w cut k (s-d) else 0) fuel d r
  | 0, _, _ => rfl
  | f+1, d, r => by simp only [findCut, find, findCut_eq w cut k s f]

theorem splitCut_eq (l : Nat) : ∀ fuel s r, splitCut l fuel s r =
    find (fun d => cntCut (htW l) (htCut l) (htLeft l) d * cntW (htW l) (htRight l) (htV l-d)) fuel s r
  | 0, _, _ => rfl
  | f+1, s, r => by simp only [splitCut, find, splitCut_eq l f]

theorem unrankCut_bij (w : Nat) : ∀ cut k s, cut ≤ k →
    Set.BijOn (unrankCut w cut k s) (Set.Iio (cntCut w cut k s)) {v | CutOK w cut k s v}
  | 0, k, s, _ => by
    have eq : {v | CutOK w 0 k s v} = {v | HalfOK w k s v} := by
      ext v
      simp only [Set.mem_ofPred, CutOK, HalfOK, Nat.not_lt_zero, if_false, Nat.sub_zero]
      refine and_congr_right fun hv => and_congr_left fun _ => ⟨?_, ?_⟩
      · intro h d hd
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
        simpa only [List.getD_eq_getElem _ _ hi] using h i (by omega)
      · intro h i hi
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact h _ (List.getElem_mem _)
    rw [eq, cntCut, show unrankCut w 0 k s = unrankHalf w k s from rfl]
    exact unrankHalf_bij w k s
  | cut+1, 0, _, h => by omega
  | cut+1, k+1, s, h => by
    let C := fun d => if d ≤ s then cntCut w cut k (s-d) else 0
    have F := find_bij C (w-1)
    have hc (x : Nat × Nat) : x.2 < C x.1 ↔ x.1 ≤ s ∧ x.2 < cntCut w cut k (s-x.1) := by
      unfold C; split_ifs with h <;> simp [h]
    have ih := fun t => unrankCut_bij w cut k t (by omega)
    rw [cntCut]
    have hu (r : Nat) : unrankCut w (cut+1) (k+1) s r =
        (find C (w-1) 0 r).1 :: unrankCut w cut k (s-(find C (w-1) 0 r).1) (find C (w-1) 0 r).2 := by
      simp only [unrankCut, findCut_eq, C]
    generalize find C (w-1) 0 = f at F hu
    refine ⟨fun r hr => ?_, fun r hr t ht e => ?_, fun v hv => ?_⟩
    · obtain ⟨a,b⟩ := F.1 hr
      obtain ⟨b,c⟩ := (hc _).mp b
      obtain ⟨d,e,g⟩ := (ih _).1 c
      rw [hu]
      refine ⟨by simp [d], ?_, by rw [List.sum_cons,g]; omega⟩
      rintro (_|i) hi
      · simpa using a
      · simpa using e i (by omega)
    · have h1 := ((hc _).mp (F.1 hr).2).2
      have h2 := ((hc _).mp (F.1 ht).2).2
      rw [hu, hu, List.cons.injEq] at e
      obtain ⟨e1,e2⟩ := e
      rw [← e1] at h2 e2
      exact F.2.1 hr ht (Prod.ext e1 ((ih _).2.1 h1 h2 e2))
    · obtain ⟨a,b,c⟩ := hv
      obtain ⟨d,t,rfl⟩ := List.exists_cons_of_length_eq_add_one a
      rw [List.sum_cons] at c
      have ht : CutOK w cut k (s-d) t :=
        ⟨by simpa using a, fun i hi => by simpa using b (i+1) (by omega), by omega⟩
      obtain ⟨j,hj,ej⟩ := (ih _).2.2 ht
      obtain ⟨i,hi,ei⟩ := F.2.2 (show (d,j) ∈ _ from
        ⟨by simpa using b 0 (by omega), (hc (d,j)).mpr ⟨by simp only; omega,hj⟩⟩)
      exact ⟨i,hi,by rw [hu,ei,ej]⟩

def splitTotal (l : Nat) := ∑ d ∈ range (htV l+1),
  cntCut (htW l) (htCut l) (htLeft l) d * cntW (htW l) (htRight l) (htV l-d)

theorem wots_cut {l : Nat} (hl : l < 4) (v : List Nat) :
    WotsOK l v ↔ CutOK (htW l) (htCut l) (htL l) (htV l) v := by
  have P : (Fold.row l).size = htL l ∧ (Fold.row l).target = htV l ∧
      (Fold.row l).width = fun i => htW l - if i < htCut l then 1 else 0 := by
    interval_cases l <;> exact ⟨rfl,rfl,rfl⟩
  rw [WotsOK, Row.Valid, P.1, P.2.1, P.2.2, CutOK]
  refine and_congr_right fun hv => ?_
  rw [ShrincsGolfCandidate.S2795.Scheme.Counts.sum_getD _ _ hv]

theorem splitCut_bij {l : Nat} (hl : l < 4) :
    Set.BijOn (unrankWots l) (Set.Iio (splitTotal l)) {v | WotsOK l v} := by
  let w := htW l
  let h := htLeft l
  let g := htRight l
  let V := htV l
  let t := htCut l
  have hc : t ≤ h := by unfold t h; interval_cases l <;> decide
  have eL : htL l = h + g := by unfold h g htLeft htRight; omega
  have left := fun d => unrankCut_bij w t h d hc
  have F := (find_bij (fun d => cntCut w t h d * cntW w g (V-d)) (V+1)).congr
    (f₂ := splitCut l V 0) fun r hr => by
      rw [splitCut_eq, find_succ _ V _ _ (by simpa only [Nat.zero_add, Set.mem_Iio] using hr)]
  rw [show {v | WotsOK l v} = {v | CutOK w t (htL l) V v} from Set.ext (wots_cut hl)]
  unfold unrankWots
  change Set.BijOn (fun r => let x := splitCut l V 0 r
      unrankCut w t h x.1 (x.2 / cntW w g (V - x.1)) ++ unrankHalf w g (V - x.1) (x.2 % cntW w g (V - x.1))) _ _
  generalize splitCut l V 0 = f at F
  have pos : ∀ {x : Nat × Nat}, x.2 < cntCut w t h x.1 * cntW w g (V - x.1) → 0 < cntW w g (V - x.1) := fun {x} hx =>
    Nat.pos_of_ne_zero fun h0 => by rw [h0] at hx; simp at hx
  refine ⟨fun r hr => ?_, fun r hr r' hr' e => ?_, fun v hv => ?_⟩
  · obtain ⟨h1, h2⟩ := F.1 hr
    obtain ⟨a, b, c⟩ := (left _).1 (Set.mem_Iio.2 ((Nat.div_lt_iff_lt_mul (pos h2)).2 h2))
    obtain ⟨a', b', c'⟩ := (unrankHalf_bij w g _).1 (Set.mem_Iio.2 (Nat.mod_lt (f r).2 (pos h2)))
    refine ⟨by simp only [List.length_append, a, a', eL], fun i hi => ?_,
      by simp only [List.sum_append, c, c']; omega⟩
    rw [eL] at hi
    dsimp only
    by_cases H : i < h
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      exact b i H
    · rw [List.getD_append_right _ _ _ _ (by omega), if_neg (by omega), Nat.sub_zero,
        List.getD_eq_getElem _ _ (by omega)]
      exact b' _ (List.getElem_mem _)
  · obtain ⟨h1, h2⟩ := F.1 hr
    obtain ⟨h1', h2'⟩ := F.1 hr'
    have p := pos h2
    have p' := pos h2'
    have u := Set.mem_Iio.2 ((Nat.div_lt_iff_lt_mul p).2 h2)
    have u' := Set.mem_Iio.2 ((Nat.div_lt_iff_lt_mul p').2 h2')
    have q := Set.mem_Iio.2 (Nat.mod_lt (f r).2 p)
    have q' := Set.mem_Iio.2 (Nat.mod_lt (f r').2 p')
    obtain ⟨e1, e2⟩ := List.append_inj e (((left _).1 u).1.trans ((left _).1 u').1.symm)
    have e0 : (f r).1 = (f r').1 := by
      rw [← ((left _).1 u).2.2, ← ((left _).1 u').2.2, e1]
    rw [← e0] at e1 e2 u' q'
    have a := (left _).2.1 u u' e1
    have b := (unrankHalf_bij w g _).2.1 q q' e2
    refine F.2.1 hr hr' (Prod.ext e0 ?_)
    rw [← Nat.div_add_mod (f r).2 (cntW w g (V - (f r).1)), a, b, Nat.div_add_mod]
  · obtain ⟨h1, h2, h3⟩ := hv
    rw [eL] at h1 h2
    have hs : (v.take h).sum + (v.drop h).sum = V := by rw [← List.sum_append, List.take_append_drop, h3]
    have ok : CutOK w t h (v.take h).sum (v.take h) := by
      refine ⟨by simp [h1],fun i hi => ?_,rfl⟩
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, if_true]
        using h2 i (by omega)
    obtain ⟨i,hi,ei⟩ := (left _).2.2 ok
    obtain ⟨j, hj, ej⟩ := (unrankHalf_bij w g (V - (v.take h).sum)).2.2
      (show v.drop h ∈ {v | HalfOK w g _ v} from ⟨by simp [h1], fun x hx => by
        obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hx
        rw [List.length_drop] at hk
        have he := h2 (h+k) (by omega)
        rw [if_neg (show ¬h+k < t by omega), Nat.sub_zero,
          List.getD_eq_getElem _ _ (by omega)] at he
        rw [List.getElem_drop]
        exact he, by omega⟩)
    rw [Set.mem_Iio] at hi hj
    have hR : 0 < cntW w g (V - (v.take h).sum) := by omega
    obtain ⟨r, hr, e⟩ := F.2.2 (show ((v.take h).sum, cntW w g (V - (v.take h).sum) * i + j) ∈ _ from ⟨by simp only; omega, by
      calc _ < cntW w g (V - (v.take h).sum) * (i + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hi⟩)
    refine ⟨r, hr, ?_⟩
    simp only [e]
    rw [Nat.mul_add_div hR, Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, ei, ej, List.take_append_drop]


private def pack (r : Row) (v : List Nat) : r.Vec := fun i => v.getD i 0

private theorem unpack (r : Row) (v : List Nat) (hv : v.length = r.size) :
    List.ofFn (pack r v) = v := by
  apply List.ext_getElem (by simp [hv])
  intro i hi hj
  rw [List.getElem_ofFn]
  exact List.getD_eq_getElem _ _ hj

private theorem vector (r : Row) (v : List Nat) (hv : v.length = r.size) :
    r.vec (pack r v) = fun i => v.getD i 0 := by
  funext i
  by_cases hi : i < r.size
  · simp [Row.vec, pack, hi]
  · simp [Row.vec, List.getD_eq_getElem?_getD, hi, List.getElem?_eq_none (show v.length ≤ i by omega)]

private theorem word_count (l : Fin 4) (P : List Nat → Prop) [DecidablePred P]
    (T : Finset (package91 l).Vec)
    (ht : ∀ w, w ∈ T ↔ WotsOK l (List.ofFn w) ∧ P (List.ofFn w)) :
    ((range (splitTotal l)).filter fun i => P (unrankWots l i)).card = T.card := by
  let r := package91 l
  have h := splitCut_bij l.isLt
  have len {i} (hi : i < splitTotal l) : (unrankWots l i).length = r.size :=
    ((wotsOK_iff l _).mp (h.1 hi)).1
  refine card_bij (fun i _ => pack r (unrankWots l i)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    have H := mem_range.mp a
    rw [ht, unpack r _ (len H)]
    exact ⟨h.1 H,b⟩
  · intro i hi j hj e
    have a := mem_range.mp (mem_filter.mp hi).1
    have b := mem_range.mp (mem_filter.mp hj).1
    exact h.2.1 a b ((unpack r _ (len a)).symm.trans ((congrArg List.ofFn e).trans (unpack r _ (len b))))
  · intro w hw
    obtain ⟨a,b⟩ := (ht w).mp hw
    obtain ⟨i,hi,ei⟩ := h.2.2 a
    refine ⟨i, mem_filter.mpr ⟨mem_range.mpr hi,ei.symm ▸ b⟩, ?_⟩
    exact List.ofFn_injective ((unpack r _ (len hi)).trans ei)

private theorem list_vec (r : Row) (w : r.Vec) :
    (fun i => (List.ofFn w).getD i 0) = r.vec w := by
  have h := vector r (List.ofFn w) (List.length_ofFn)
  rwa [show pack r (List.ofFn w) = w from List.ofFn_injective
    (unpack r _ List.length_ofFn), eq_comm] at h

theorem N_HTX_eq {l : Nat} (hl : l < 4) : N_HTX l = splitTotal l := by
  let i : Fin 4 := ⟨l,hl⟩
  have h := word_count i (fun _ => True) (package91 i).totalWords (by
    intro w
    rw [Row.totalWords, mem_filter, Row.mem_box, wotsOK_iff, list_vec, Row.Valid,
      List.length_ofFn, and_true, eq_self, true_and]
    rfl)
  simp only [filter_true,card_range] at h
  exact (Match2769.Offers.parameters l hl).2.1.symm.trans ((Match2769.Offers.rule_counts i).1.symm.trans h.symm)

theorem unrankWots_bij {l : Nat} (hl : l < 4) :
    Set.BijOn (unrankWots l) (Set.Iio (N_HTX l)) {v | WotsOK l v} := by
  rw [N_HTX_eq hl]
  exact splitCut_bij hl

theorem unrankWots_ok {l r : Nat} (hl : l < 4) (hr : r < N_HTX l) : WotsOK l (unrankWots l r) := (unrankWots_bij hl).1 hr

theorem unrankWots_inj {l r r' : Nat} (hl : l < 4) (hr : r < N_HTX l) (hr' : r' < N_HTX l) (h : unrankWots l r = unrankWots l r') : r = r' :=
  (unrankWots_bij hl).2.1 hr hr' h

theorem ranks_skip {l : Nat} (hl : l < 4) :
    ((range (N_HTX l)).filter fun r => skipOK l (unrankWots l r) = true).card = N_SKIP l := by
  let i : Fin 4 := ⟨l,hl⟩
  rw [N_HTX_eq hl]
  refine (word_count i (fun v => skipOK i v = true) (package91 i).goodWords ?_).trans
    ((Match2769.Offers.rule_counts i).2.trans (Match2769.Offers.parameters l hl).2.2.1)
  intro w
  rw [Row.mem_good, wotsOK_iff, skipOK_iff, list_vec, List.length_ofFn, eq_self, true_and]
  rfl

theorem hWotsX_eq (u : BitVec 256) : hWotsX u = u.toNat % 2 ^ 144 := by rw [hWotsX, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem carry_room : ∀ l < 4, K_HIT_144 * htCarryT l * N_HTX l ≤ 2 ^ 144 := by decide +kernel

theorem target_iff (l t : Nat) (u : BitVec 256) (v : List Nat) : decodeHWotsTarget l t u = some v ↔
    hWotsX u < K_HIT_144 * htCarryT l * N_HTX l ∧ hWotsX u / N_HTX l % htCarryT l = t ∧ unrankWots l (hWotsX u % N_HTX l) = v := by
  unfold decodeHWotsTarget decodeHWots
  dsimp only
  split_ifs with h
  · dsimp only; split_ifs with h' <;> simp [h, h']
  · simp [h]

theorem target_ok {l t : Nat} (hl : l < 4) {u : BitVec 256} {v : List Nat} (h : decodeHWotsTarget l t u = some v) : WotsOK l v := by
  obtain ⟨h1, -, rfl⟩ := (target_iff l t u v).mp h
  exact unrankWots_ok hl (Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1))

/-- Answers that decode, for the signer's carry, to a word with property `p`. -/
theorem card_target {l t : Nat} (hl : l < 4) (ht : t < htCarryT l) (p : List Nat → Prop) [DecidablePred p]
    [DecidablePred fun u : BitVec 256 => ∃ v, decodeHWotsTarget l t u = some v ∧ p v] :
    (Finset.univ.filter fun u : BitVec 256 => ∃ v, decodeHWotsTarget l t u = some v ∧ p v).card =
      K_HIT_144 * ((Finset.range (N_HTX l)).filter fun r => p (unrankWots l r)).card * 2 ^ 112 := by
  rw [← card_low_carry (carry_room l hl) ht fun r => p (unrankWots l r)]
  refine congrArg Finset.card (Finset.filter_congr fun u _ => ?_)
  simp only [target_iff]
  constructor
  · rintro ⟨v, ⟨h1, h2, rfl⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨_, ⟨h1, h2, rfl⟩, h3⟩

end ShrincsGolfCandidate.S2769.Bud
