import ShrincsGolfCandidate.Caps2833.Logical.Digits
import ShrincsGolfCandidate.Caps2833.WotsRank.Layers

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Security.RankBinding
open WotsRank Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def rankOf : List Nat → Nat → List Nat → Nat
 | _::tail, mass, d::ds =>
    weightBefore (fun i => ways tail (mass-i)) d + rankOf tail (mass-d) ds
 | _, _, _ => 0

theorem rankOf_unrank (fuel : Nat) (caps : List Nat) (mass rank : Nat)
    (bound : ∀ c ∈ caps, c < 2^fuel) (inside : rank < ways caps mass) :
    rankOf caps mass (unrank fuel caps mass rank)=rank := by
  induction caps generalizing mass rank with
  | nil =>
    simp only [ways] at inside
    split at inside <;> simp only [unrank,rankOf] <;> omega
  | cons cap tail ih =>
    let w := fun d => ways tail (mass-d)
    let p := weightBefore w
    let d := search p rank fuel 0 (min cap mass)
    have less : min cap mass < 2^fuel :=
      Nat.lt_of_le_of_lt (Nat.min_le_left ..) (bound cap (List.mem_cons_self ..))
    have top : rank < p (min cap mass+1) := inside
    obtain ⟨_,_,left,right⟩ := search_interval p rank fuel 0 (min cap mass)
      (Nat.zero_le _) (by simpa using less) (Nat.zero_le _) top
    change p d ≤ rank at left
    change rank < p d + ways tail (mass-d) at right
    change p d + rankOf tail (mass-d) (unrank fuel tail (mass-d) (rank-p d))=rank
    rw [ih _ _ (fun c h => bound c (List.mem_cons_of_mem _ h)) (by omega)]
    omega

private theorem eq_of_dominated (xs ys : List Nat) (len : xs.length=ys.length)
    (sum : xs.sum=ys.sum) (below : ∀ i : Nat, (xs[i]?).getD 0 ≤ (ys[i]?).getD 0) : xs=ys := by
  have sum_le (as bs : List Nat) (same : as.length=bs.length)
      (le : ∀ i : Nat, (as[i]?).getD 0 ≤ (bs[i]?).getD 0) : as.sum≤bs.sum := by
    induction as generalizing bs with
    | nil => simp
    | cons x xs ih =>
      cases bs with
      | nil => simp at same
      | cons y ys =>
        have head := le 0
        simp only [List.getElem?_cons_zero,Option.getD_some] at head
        have tail := ih ys (by simpa using same) (fun i => le (i+1))
        simpa only [List.sum_cons] using Nat.add_le_add head tail
  induction xs generalizing ys with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have head := below 0
      simp only [List.getElem?_cons_zero,Option.getD_some] at head
      have ht : xs.length=ys.length := by simpa using len
      have lo : ∀ i : Nat, (xs[i]?).getD 0 ≤ (ys[i]?).getD 0 := fun i=>below (i+1)
      have st := sum_le xs ys ht lo
      simp only [List.sum_cons] at sum
      have hd : x=y := by omega
      rw [hd,ih ys ht (by omega) lo]

theorem count_exact (s : Bool) (l : Fin 4) :
    ways (params s l.val).caps (params s l.val).weight=(params s l.val).words := by
   cases s
   · fin_cases l
     · exact layerCount0
     · exact layerCount1
     · exact layerCount2
     · exact layerCount3
   · fin_cases l
     · exact layerCount4
     · exact layerCount5
     · exact layerCount6
     · exact layerCount7

theorem dominated (s : Bool) (l : Fin 4) (a b : Nat)
    (ha : a<(params s l.val).words) (hb : b<(params s l.val).words)
    (le : ∀ i : Fin (params s l.val).len,
      digits (params s l.val) a i.val ≤ digits (params s l.val) b i.val) : a=b := by
  let z:=params s l.val
  have capBound : ∀ c ∈ z.caps, c<2^7 := by
    intro c hc
    have hm : z.maxCap<2^7 := by cases s <;> fin_cases l <;> decide
    simp only [Layer.caps,List.mem_append,List.mem_replicate] at hc
    rcases hc with h|h <;> omega
  let row := fun n => unrank 7 z.caps z.weight n
  have av : a<ways z.caps z.weight := by rwa [count_exact s l]
  have bv : b<ways z.caps z.weight := by rwa [count_exact s l]
  obtain ⟨_,la,sa⟩:=unrank_valid 7 z.caps z.weight a capBound av
  obtain ⟨_,lb,sb⟩:=unrank_valid 7 z.caps z.weight b capBound bv
  have al : (row a).length=z.len := la.trans (layerFacts s l).2.2.2.2.2.1
  have bl : (row b).length=z.len := lb.trans (layerFacts s l).2.2.2.2.2.1
  have eq : row a=row b := eq_of_dominated _ _ (la.trans lb.symm) (sa.trans sb.symm) (by
    intro i
    by_cases inside : i<z.len
    · exact le ⟨i,inside⟩
    · change ((row a)[i]?).getD 0 ≤ ((row b)[i]?).getD 0
      rw [List.getElem?_eq_none (show (row a).length ≤ i by omega)]
      exact Nat.zero_le _)
  have both := congrArg (rankOf z.caps z.weight) eq
  exact (rankOf_unrank 7 _ _ a capBound av).symm.trans (both.trans (rankOf_unrank 7 _ _ b capBound bv))

#print axioms dominated
end ShrincsGolfCandidate.Caps2833.Security.RankBinding
