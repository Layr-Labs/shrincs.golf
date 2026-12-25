-- Modified 2026-12-18 by Kasimir for paired selections and their joint order bits.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.CodeWFireR1
set_option debug.skipKernelTC true

/-! Round-one signature count for a fixed target book. Two ranks spell the target
word and either low leaf bit suffices at every tested depth. -/

namespace ShrincsGolfCandidate.CodeW.Fire.Fixed

open ShrincsGolfCandidate.CodeW.Paired (Selection fields leaf_def digit_fix fresh fresh_eq fresh_l fresh_w fresh_u)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def twice (a : List (List Nat × Nat)) := a.all (fun p => 2 ≤ p.2) = true ∧ (a.map Prod.snd).sum = 512

theorem twin_aux (a : List (List Nat × Nat)) (ha : a.all (fun p => 2 ≤ p.2) = true)
    (i : Nat) (hi : i < (a.map Prod.snd).sum) :
    ∃ k < (a.map Prod.snd).sum, k ≠ i ∧
      (a.flatMap fun p => List.replicate p.2 p.1)[k]? =
      (a.flatMap fun p => List.replicate p.2 p.1)[i]? := by
  induction a generalizing i with
  | nil => simp at hi
  | cons p a ih =>
    simp only [List.map_cons, List.sum_cons] at hi ⊢
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ha
    rw [List.flatMap_cons]
    by_cases h : i < p.2
    · let k := if i = 0 then 1 else 0
      have hk : k < p.2 := by unfold k; split <;> omega
      refine ⟨k, by omega, by unfold k; split <;> omega, ?_⟩
      rw [List.getElem?_append_left (by simpa using hk), List.getElem?_append_left (by simpa using h),
        List.getElem?_replicate, List.getElem?_replicate, if_pos hk, if_pos h]
    · obtain ⟨k,hk,hne,he⟩ := ih ha.2 (i-p.2) (by omega)
      refine ⟨p.2+k, by omega, by omega, ?_⟩
      rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp; omega),
        List.length_replicate, Nat.add_sub_cancel_left, he]

theorem twin_of_twice (a : List (List Nat × Nat)) (h : twice a) (i : Fin 512) :
    ∃ k : Fin 512, k ≠ i ∧
      (a.flatMap fun p => List.replicate p.2 p.1).getD k.val [] =
      (a.flatMap fun p => List.replicate p.2 p.1).getD i.val [] := by
  obtain ⟨k,hk,hne,he⟩ := twin_aux a h.1 i.val (by rw [h.2]; exact i.isLt)
  rw [h.2] at hk
  refine ⟨⟨k,hk⟩, fun e => hne (congrArg Fin.val e), ?_⟩
  simp only [List.getD_eq_getElem?_getD, he]

theorem twin (U ow : Nat) (i : Fin 512) : ∃ k : Fin 512, k ≠ i ∧
    digitsAt U ow 1 k.val = digitsAt U ow 1 i.val := by
  unfold digitsAt wordsAt
  rw [if_pos rfl]
  split_ifs
  · exact twin_of_twice ((cwList [5,6,7,5] 9).zip wt1Syn) (by unfold twice; decide +kernel) i
  · exact twin_of_twice ((cwList (caps 1) (roundE 1)).zip (roundWt 1)) (by unfold twice; decide +kernel) i
  · exact twin_of_twice ((cwList [7,7,6,3] 9).zip wt1Wide) (by unfold twice; decide +kernel) i

def same (j U ow : Nat) (t f : Selection) : Prop :=
  View.owner (2^j) f 1 = 0 ∧ f.leaf 1 < 2 ∧
  digitsAt U ow 1 (f.wd 1).val = digitsAt U ow 1 (t.wd 1).val

theorem same_test {j U ow : Nat} {t f : Selection} (ht : Zt t) (hf : same j U ow t f)
    {d : Nat} (hd : d < roundL 1) : test U ow 1 d t f := by
  refine ⟨?_, .inr (le_of_eq ?_)⟩
  · unfold agr
    rw [ht.leaf]
    have hl := hf.2.1
    change d < 4 at hd
    change 0 / 2 ^ (4 - d) = f.leaf 1 / 2 ^ (4 - d)
    interval_cases d <;> omega
  · unfold digit
    change (digitsAt _ _ _ (t.wd 1).val).getD d 0 = (digitsAt _ _ _ (f.wd 1).val).getD d 0
    rw [hf.2.2]

theorem card_same (j U ow : Nat) (t : Selection) :
    Fintype.card Selection ≤ 512 * 16 * 128 * gc (same j U ow t) := by
  have pair : ∃ k : Fin (Paired.count (1 : Fin 21).val), k ≠ t.wd 1 ∧
      digitsAt U ow 1 k.val = digitsAt U ow 1 (t.wd 1).val := twin U ow (t.wd 1)
  obtain ⟨k,hk,he⟩ := pair
  let l (f : Selection) : Fin (2 ^ roundL (1 : Fin 15).val) := ⟨(f.lf 1).val % 2, by change _ < 16; omega⟩
  let w (f : Selection) : Fin (Paired.count (1 : Fin 21).val) := if (f.wd 1).val % 2 = 0 then t.wd 1 else k
  let g (f : Selection) : Selection := let c := act (mk 1 (View.owner (2 ^ j) f 1)) f
    fresh c.u (Function.update c.lf 1 (l f)) (Function.update c.wd 1 (w f))
  refine card_fresh (D := Fin 512 × Fin 8 × Fin 256) (512 * 16 * 128)
    (by simp [Fintype.card_prod, Fintype.card_fin]) (same j U ow t) g
    (fun f => (⟨View.owner (2 ^ j) f 1, owner_lt _ f (by omega)⟩,
      ⟨(f.lf 1).val / 2, by have h : (f.lf 1).val < 16 := (f.lf 1).isLt; omega⟩,
      ⟨(f.wd 1).val / 2, by have h : (f.wd 1).val < 512 := (f.wd 1).isLt; omega⟩))
    (fun f => ⟨?_, ?_, ?_⟩) (fun f f' h h' => ?_)
  · exact zero1 j f
  · show ((Function.update (act (mk 1 (View.owner (2 ^ j) f 1)) f).lf 1 (l f)) 1).val < 2
    rw [Function.update_self]
    exact Nat.mod_lt _ (by decide)
  · simp only [g, fresh_w, Function.update_self]
    change digitsAt _ _ _ (w f).val = _
    unfold w
    split_ifs
    · rfl
    · exact he
  · have h1 : View.owner (2 ^ j) f 1 = View.owner (2 ^ j) f' 1 := congrArg (fun x => x.1.val) h
    have hl : (f.lf 1).val / 2 = (f'.lf 1).val / 2 := congrArg (fun x => x.2.1.val) h
    have hw : (f.wd 1).val / 2 = (f'.wd 1).val / 2 := congrArg (fun x => x.2.2.val) h
    simp only [g, h1, fresh_eq, act_w] at h'
    have h2 : f.lf 1 = f'.lf 1 := by
      have e := congrFun h'.2.1 1
      rw [Function.update_self, Function.update_self] at e
      have : (f.lf 1).val % 2 = (f'.lf 1).val % 2 := congrArg Fin.val e
      exact Fin.ext (by omega)
    have h3 : f.wd 1 = f'.wd 1 := by
      have e := congrFun h'.2.2 1
      rw [Function.update_self, Function.update_self] at e
      change w f = w f' at e
      unfold w at e
      apply Fin.ext
      split_ifs at e
      · omega
      · exact (hk e.symm).elim
      · exact (hk e).elim
      · omega
    refine act_inj (mk 1 (View.owner (2 ^ j) f' 1)) ?_
    have e1 : (act (mk 1 (View.owner (2 ^ j) f' 1)) f).lf = (act (mk 1 (View.owner (2 ^ j) f' 1)) f').lf := funext fun r => by
      by_cases hr : r = 1
      · subst hr; simp only [act_l,h2]
      · have := congrFun h'.2.1 r
        rwa [Function.update_of_ne hr, Function.update_of_ne hr] at this
    have e2 : f.wd = f'.wd := funext fun r => by
      by_cases hr : r = 1
      · subst hr; exact h3
      · have := congrFun h'.2.2 r
        rwa [Function.update_of_ne hr, Function.update_of_ne hr] at this
    exact fields h'.1 e1 (by rw [act_w,act_w,e2])

end ShrincsGolfCandidate.CodeW.Fire.Fixed
