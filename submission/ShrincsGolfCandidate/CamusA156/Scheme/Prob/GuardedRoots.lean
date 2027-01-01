-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SamplingFiber
import Std
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
section
namespace A156.GuardedRoots
open A156.Fts
def goRange (hi : Nat) (f : Nat→ List (List Nat)→ List (List Nat))
  (acc : List (List Nat)) : List (List Nat) :=
 match hi with
 | 0=>f 0 acc
 | n + 1=>goRange n f (f (n + 1) acc)
theorem goRange_eq_flatMap (hi : Nat) (g : Nat→ List (List Nat)) (acc : List (List Nat)) :
  goRange hi (fun j a=>g j ++ a) acc=((List.range (hi + 1)).flatMap g) ++ acc:=by
 induction hi generalizing acc with
 | zero =>
  simp [goRange]
 | succ n ih =>
  simp only [goRange]
  rw [ih (g (n + 1) ++ acc)]
  have hr : List.range (n + 1 + 1)=List.range (n + 1) ++ [n + 1]:=List.range_succ
  rw [hr,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
theorem goRange_congr (hi : Nat) {f₁ f₂ : Nat→ List (List Nat)→ List (List Nat)}
    (h : ∀ j ≤ hi,∀ acc,f₁ j acc=f₂ j acc) (acc : List (List Nat)) :
    goRange hi f₁ acc=goRange hi f₂ acc:=by
  induction hi generalizing acc with
  | zero=>exact h 0 (Nat.le_refl 0) acc
  | succ n ih =>
    simp only [goRange]
    rw [h (n + 1) (Nat.le_refl _) acc]
    exact ih (fun j hj=>h j (by omega)) _
theorem lexWords_ten (s : Nat) :
   lexWords [10] s=if s ≤ 10 then [[s]] else []:=by
 have haux : ∀ (m : Nat),m ≤ s + 1→
     ((List.range m).flatMap fun j=>(if s - j=0 then [[]] else []).map (j :: ·)) =
       if s < m then [[s]] else []:=by
   intro m hm
   induction m with
   | zero=>simp
   | succ m ih =>
     rw [List.range_succ,List.flatMap_append,ih (by omega)]
     simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
     by_cases hsm : s=m
     · subst hsm
       simp
     · have hlt : ¬ (s < m) := by omega
       have hlt' : ¬ (s < m + 1) := by omega
       have hsub : ¬ (s - m=0):=by omega
       simp [hlt,hlt',hsub]
 have hle : min 10 s + 1 ≤ s + 1:=by omega
 have heq:=haux (min 10 s + 1) hle
 simpa [lexWords,show s < min 10 s + 1 ↔ s ≤ 10 by omega] using heq
theorem list_filter_flatMap {α β : Type} (xs : List α) (f : α → List β) (p : β → Bool) :
    (xs.flatMap f).filter p=xs.flatMap (fun x=>(f x).filter p):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.filter_append,ih]
theorem list_filter_map {α β : Type} (xs : List α) (f : α → β) (p : β → Bool) :
    (xs.map f).filter p=(xs.filter (fun x=>p (f x))).map f:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.filter_cons]
    cases p (f x) <;> simp [ih]
theorem list_map_flatMap {α β γ : Type} (xs : List α) (f : α → List β) (g : β → γ) :
    (xs.flatMap f).map g=xs.flatMap (fun x=>(f x).map g):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.map_append,ih]
def fastRootFull (g : Nat) : List (List Nat) :=
 goRange 10 (fun a acc =>
  let s1:=16 - a
  goRange (min 10 s1) (fun b acc =>
   let s2:=s1 - b
   goRange (min 10 s2) (fun c acc =>
    let s3:=s2 - c
    goRange (min 10 s3) (fun d acc =>
     let s4:=s3 - d
     goRange (min 10 s4) (fun e acc =>
      let f:=s4 - e
      if f ≤ 10 && (b + d + f) % 2 == g % 2 then [a,b,c,d,e,f] :: acc else acc) acc) acc) acc) acc) []
def fastBook (g : Fin 2) : List (List Nat) :=
 pickSorted (if g.val=0 then 9441 else 9396) 0 0 (fastRootFull g.val)
theorem fastRootFull_eq (g : Nat) : fastRootFull g=rootFullList g:=by
 have step5 : ∀ (a b c d s4 : Nat) (acc : List (List Nat)),
     goRange (min 10 s4) (fun e acc =>
       let f:=s4 - e
       if f ≤ 10 && (b + d + f) % 2 == g % 2 then [a,b,c,d,e,f] :: acc else acc) acc =
     ((List.range (min 10 s4 + 1)).flatMap fun e =>
       if s4 - e ≤ 10 && (b + d + (s4 - e)) % 2 == g % 2 then [[a,b,c,d,e,s4 - e]] else []) ++ acc:=by
   intro a b c d s4 acc
   have hc : goRange (min 10 s4) (fun e acc =>
         let f:=s4 - e
         if f ≤ 10 && (b + d + f) % 2 == g % 2 then [a,b,c,d,e,f] :: acc else acc) acc =
       goRange (min 10 s4) (fun e acc =>
         (if s4 - e ≤ 10 && (b + d + (s4 - e)) % 2 == g % 2 then [[a,b,c,d,e,s4 - e]] else []) ++ acc) acc:=by
     apply goRange_congr
     intro e _ acc'
     dsimp only
     split <;> rfl
   rw [hc,goRange_eq_flatMap]
 unfold fastRootFull
 have h4 : ∀ (a b c s3 : Nat) (acc : List (List Nat)),
     goRange (min 10 s3) (fun d acc =>
       let s4:=s3 - d
       goRange (min 10 s4) (fun e acc =>
         let f:=s4 - e
         if f ≤ 10 && (b + d + f) % 2 == g % 2 then [a,b,c,d,e,f] :: acc else acc) acc) acc =
     ((List.range (min 10 s3 + 1)).flatMap fun d =>
       (List.range (min 10 (s3 - d) + 1)).flatMap fun e =>
         if s3 - d - e ≤ 10 && (b + d + (s3 - d - e)) % 2 == g % 2
         then [[a,b,c,d,e,s3 - d - e]] else []) ++ acc:=by
   intro a b c s3 acc
   rw [goRange_congr _ (fun d _ acc' => step5 a b c d (s3 - d) acc'), goRange_eq_flatMap]
 have h3 : ∀ (a b s2 : Nat) (acc : List (List Nat)),
     goRange (min 10 s2) (fun c acc =>
       let s3:=s2 - c
       goRange (min 10 s3) (fun d acc =>
         let s4:=s3 - d
         goRange (min 10 s4) (fun e acc =>
           let f:=s4 - e
           if f ≤ 10 && (b + d + f) % 2 == g % 2 then [a,b,c,d,e,f] :: acc else acc) acc) acc) acc =
     ((List.range (min 10 s2 + 1)).flatMap fun c =>
       (List.range (min 10 (s2 - c) + 1)).flatMap fun d =>
         (List.range (min 10 (s2 - c - d) + 1)).flatMap fun e =>
           if s2 - c - d - e ≤ 10 && (b + d + (s2 - c - d - e)) % 2 == g % 2
           then [[a,b,c,d,e,s2 - c - d - e]] else []) ++ acc:=by
   intro a b s2 acc
   rw [goRange_congr _ (fun c _ acc' => h4 a b c (s2 - c) acc'), goRange_eq_flatMap]
 have h2 : ∀ (a s1 : Nat) (acc : List (List Nat)),
     goRange (min 10 s1) (fun b acc =>
       let s2:=s1 - b
       goRange (min 10 s2) (fun c acc =>
         let s3:=s2 - c
         goRange (min 10 s3) (fun d acc =>
           let s4:=s3 - d
           goRange (min 10 s4) (fun e acc =>
             let f:=s4 - e
             if f ≤ 10 && (b + d + f) % 2 == g % 2 then [a,b,c,d,e,f] :: acc else acc) acc) acc) acc) acc =
     ((List.range (min 10 s1 + 1)).flatMap fun b =>
       (List.range (min 10 (s1 - b) + 1)).flatMap fun c =>
         (List.range (min 10 (s1 - b - c) + 1)).flatMap fun d =>
           (List.range (min 10 (s1 - b - c - d) + 1)).flatMap fun e =>
             if s1 - b - c - d - e ≤ 10 && (b + d + (s1 - b - c - d - e)) % 2 == g % 2
             then [[a,b,c,d,e,s1 - b - c - d - e]] else []) ++ acc:=by
   intro a s1 acc
   rw [goRange_congr _ (fun b _ acc' => h3 a b (s1 - b) acc'), goRange_eq_flatMap]
 rw [goRange_congr _ (fun a _ acc' => h2 a (16 - a) acc'), goRange_eq_flatMap, List.append_nil]
 have hlex : ∀ (c : Nat) (cs : List Nat) (s : Nat),
     lexWords (c :: cs) s=(List.range (min c s + 1)).flatMap fun j=>(lexWords cs (s - j)).map (j :: ·) :=
   fun _ _ _=>rfl
 unfold rootFullList
 rw [hlex,list_filter_flatMap]
 have h10 : min 10 16=10:=by decide
 rw [h10]
 congr 1; funext a
 rw [list_filter_map,hlex,list_filter_flatMap,list_map_flatMap]
 congr 1; funext b
 rw [list_filter_map,List.map_map,hlex,list_filter_flatMap,list_map_flatMap]
 congr 1; funext c
 rw [list_filter_map,List.map_map,hlex,list_filter_flatMap,list_map_flatMap]
 congr 1; funext d
 rw [list_filter_map,List.map_map,hlex,list_filter_flatMap,list_map_flatMap]
 congr 1; funext e
 rw [lexWords_ten]
 by_cases hf : 16 - a - b - c - d - e ≤ 10
 · simp only [hf,if_true,decide_true,Bool.true_and,List.map_cons,List.map_nil,
     List.filter_cons,List.filter_nil,guardWord,List.getD_eq_getElem?_getD,
     List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
   by_cases hp : ((b + d + (16 - a - b - c - d - e)) % 2 == g % 2)=true
   · simp [hp]
   · simp [hp]
 · simp [hf]
theorem fastBook_eq (g : Fin 2) : fastBook g=bookList g:=by
 unfold fastBook bookList
 rw [fastRootFull_eq]
def addTreeAll : (k : Nat)→ DTree k→ DTree k→ DTree k
 | 0,v1,v2=>v1 + v2
 | _ + 1,none,t2=>t2
 | _ + 1,t1,none=>t1
 | k + 1,some c1,some c2 =>
  some ⟨addTreeAll k c1.v0 c2.v0,addTreeAll k c1.v1 c2.v1,addTreeAll k c1.v2 c2.v2,
     addTreeAll k c1.v3 c2.v3,addTreeAll k c1.v4 c2.v4,addTreeAll k c1.v5 c2.v5,
     addTreeAll k c1.v6 c2.v6,addTreeAll k c1.v7 c2.v7,addTreeAll k c1.v8 c2.v8,
     addTreeAll k c1.v9 c2.v9,addTreeAll k c1.v10 c2.v10⟩
def sumChildren (k : Nat) (cs : Vec11 (DTree k)) : DTree k :=
 addTreeAll k cs.v0 (addTreeAll k cs.v1 (addTreeAll k cs.v2 (addTreeAll k cs.v3
  (addTreeAll k cs.v4 (addTreeAll k cs.v5 (addTreeAll k cs.v6 (addTreeAll k cs.v7
   (addTreeAll k cs.v8 (addTreeAll k cs.v9 cs.v10)))))))))
def dropHead : (k : Nat)→ DTree (k + 1)→ DTree k
 | k,none=>zeroTree k
 | k,some cs=>sumChildren k cs
def dropLast0 : DTree 1→ DTree 0
 | none=>0
 | some cs =>
  sumLeaf cs.v0 * powB 0 + sumLeaf cs.v1 * powB 1 + sumLeaf cs.v2 * powB 2 +
  sumLeaf cs.v3 * powB 3 + sumLeaf cs.v4 * powB 4 + sumLeaf cs.v5 * powB 5 +
  sumLeaf cs.v6 * powB 6 + sumLeaf cs.v7 * powB 7 + sumLeaf cs.v8 * powB 8 +
  sumLeaf cs.v9 * powB 9 + sumLeaf cs.v10 * powB 10
def dropAt : (k : Nat)→ Nat→ DTree (k + 1)→ DTree k
 | 0,pos,t=>if pos=0 then dropHead 0 t else dropLast0 t
 | k + 1,pos,t =>
  match pos with
  | 0=>dropHead (k + 1) t
  | pos' + 1 =>
   match t with
   | none=>none
   | some cs =>
    some ⟨dropAt k pos' cs.v0, dropAt k pos' cs.v1, dropAt k pos' cs.v2, dropAt k pos' cs.v3,
       dropAt k pos' cs.v4, dropAt k pos' cs.v5, dropAt k pos' cs.v6, dropAt k pos' cs.v7,
       dropAt k pos' cs.v8, dropAt k pos' cs.v9, dropAt k pos' cs.v10⟩
def dropCoord {α : Type} : Nat→ List α → List α
  | _,[]=>[]
  | 0,_ :: xs=>xs
  | pos + 1,x :: xs=>x :: dropCoord pos xs
def marg : Nat→ (List Nat→ Nat)→ List Nat→ Nat
 | 0,f,u=>((List.range 11).map (fun d=>f (d :: u))).sum
 | pos + 1,f,d :: ds=>marg pos (fun rest=>f (d :: rest)) ds
 | _ + 1,_,[]=>0
theorem sem_addTreeAll : ∀ (k : Nat) {t1 t2 : DTree k} {f1 f2 : List Nat→ Nat},
    Sem t1 f1→ Sem t2 f2→
    (∀ u,ValidCoord k u→ f1 u + f2 u < B)→
    Sem (addTreeAll k t1 t2) (fun u=>f1 u + f2 u)
  | 0,v1,v2,f1,f2,⟨_,hv1⟩,⟨_,hv2⟩,hlt=>by
    dsimp only [addTreeAll,Sem]
    refine ⟨fun d hd=>hlt [d] ((validCoord_zero_iff _).mpr ⟨d,hd,rfl⟩),?_⟩
    rw [hv1,hv2,pack_add]
  | k + 1,none,t2,f1,f2,h0,ht2,_=>by
    dsimp only [addTreeAll]
    refine sem_congr ht2 fun u hu => ?_
    obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff k u).mp hu
    rw [h0 d ds hd hds,Nat.zero_add]
  | k + 1,some c1,none,f1,f2,ht1,h0,_=>by
    dsimp only [addTreeAll]
    refine sem_congr ht1 fun u hu => ?_
    obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff k u).mp hu
    rw [h0 d ds hd hds,Nat.add_zero]
  | k + 1,some c1,some c2,f1,f2,hn1,hn2,hlt=>by
    dsimp only [addTreeAll,Sem]
    intro d hd
    have hc : d=0∨d=1∨d=2∨d=3∨d=4∨d=5 ∨
        d=6∨d=7∨d=8∨d=9∨d=10:=by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact sem_addTreeAll k (hn1 _ hd) (hn2 _ hd)
        (fun ds hds=>hlt (_ :: ds) ((validCoord_succ_iff k _).mpr ⟨_,ds,hd,hds,rfl⟩))
theorem f_le_boxSum (k : Nat) (f : List Nat→ Nat) {u : List Nat} (hu : ValidCoord k u) :
    f u ≤ boxSum k f:=by
  unfold boxSum
  have hmem : u ∈ box k:=(mem_box_iff k u).mpr hu
  have hle : ∀ (xs : List (List Nat)),u ∈ xs→ f u ≤ (xs.map f).sum:=by
    intro xs hux
    induction xs with
    | nil=>cases hux
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp hux with rfl | hr
      · omega
      · have:=ih hr; omega
  exact hle (box k) hmem
theorem sem_dropHead (k : Nat) {t : DTree (k + 1)} {f : List Nat→ Nat}
    (ht : Sem t f) (hmass : boxSum (k + 1) f < B) :
    Sem (dropHead k t) (marg 0 f):=by
  cases t with
  | none =>
    dsimp only [dropHead]
    refine sem_congr (sem_zero k) fun u hu => ?_
    dsimp only [marg]
    have hz : ∀ j ≤ 10,f (j :: u)=0:=fun j hj=>ht j u hj hu
    simp [List.range_succ, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide),
      hz 3 (by decide),hz 4 (by decide),hz 5 (by decide),hz 6 (by decide),
      hz 7 (by decide),hz 8 (by decide),hz 9 (by decide),hz 10 (by decide)]
  | some cs =>
    dsimp only [dropHead,sumChildren]
    have hMsum : boxSum k (fun u=>f (0 :: u)) + boxSum k (fun u=>f (1 :: u)) +
        boxSum k (fun u=>f (2 :: u)) + boxSum k (fun u=>f (3 :: u)) +
        boxSum k (fun u=>f (4 :: u)) + boxSum k (fun u=>f (5 :: u)) +
        boxSum k (fun u=>f (6 :: u)) + boxSum k (fun u=>f (7 :: u)) +
        boxSum k (fun u=>f (8 :: u)) + boxSum k (fun u=>f (9 :: u)) +
        boxSum k (fun u=>f (10 :: u))=boxSum (k + 1) f:=by
      rw [boxSum_succ]
      simp [List.range_succ,Nat.add_assoc]
    have hpt : ∀ (j : Nat) (u : List Nat),ValidCoord k u→
        f (j :: u) ≤ boxSum k (fun ds=>f (j :: ds)) :=
      fun j u hu=>f_le_boxSum k (fun ds=>f (j :: ds)) hu
    have h9 := sem_addTreeAll k (ht 9 (by decide)) (ht 10 (by decide)) fun u hu => by
      have:=hpt 9 u hu; have:=hpt 10 u hu; omega
    have h8 := sem_addTreeAll k (ht 8 (by decide)) h9 fun u hu => by
      have:=hpt 8 u hu; have:=hpt 9 u hu; have:=hpt 10 u hu; omega
    have h7 := sem_addTreeAll k (ht 7 (by decide)) h8 fun u hu => by
      have:=hpt 7 u hu; have:=hpt 8 u hu; have:=hpt 9 u hu; have:=hpt 10 u hu; omega
    have h6 := sem_addTreeAll k (ht 6 (by decide)) h7 fun u hu => by
      have:=hpt 6 u hu; have:=hpt 7 u hu; have:=hpt 8 u hu; have:=hpt 9 u hu
      have:=hpt 10 u hu; omega
    have h5 := sem_addTreeAll k (ht 5 (by decide)) h6 fun u hu => by
      have:=hpt 5 u hu; have:=hpt 6 u hu; have:=hpt 7 u hu; have:=hpt 8 u hu
      have:=hpt 9 u hu; have:=hpt 10 u hu; omega
    have h4 := sem_addTreeAll k (ht 4 (by decide)) h5 fun u hu => by
      have:=hpt 4 u hu; have:=hpt 5 u hu; have:=hpt 6 u hu; have:=hpt 7 u hu
      have:=hpt 8 u hu; have:=hpt 9 u hu; have:=hpt 10 u hu; omega
    have h3 := sem_addTreeAll k (ht 3 (by decide)) h4 fun u hu => by
      have:=hpt 3 u hu; have:=hpt 4 u hu; have:=hpt 5 u hu; have:=hpt 6 u hu
      have:=hpt 7 u hu; have:=hpt 8 u hu; have:=hpt 9 u hu; have:=hpt 10 u hu; omega
    have h2 := sem_addTreeAll k (ht 2 (by decide)) h3 fun u hu => by
      have:=hpt 2 u hu; have:=hpt 3 u hu; have:=hpt 4 u hu; have:=hpt 5 u hu
      have:=hpt 6 u hu; have:=hpt 7 u hu; have:=hpt 8 u hu; have:=hpt 9 u hu
      have:=hpt 10 u hu; omega
    have h1 := sem_addTreeAll k (ht 1 (by decide)) h2 fun u hu => by
      have:=hpt 1 u hu; have:=hpt 2 u hu; have:=hpt 3 u hu; have:=hpt 4 u hu
      have:=hpt 5 u hu; have:=hpt 6 u hu; have:=hpt 7 u hu; have:=hpt 8 u hu
      have:=hpt 9 u hu; have:=hpt 10 u hu; omega
    have h0 := sem_addTreeAll k (ht 0 (by decide)) h1 fun u hu => by
      have:=hpt 0 u hu; have:=hpt 1 u hu; have:=hpt 2 u hu; have:=hpt 3 u hu
      have:=hpt 4 u hu; have:=hpt 5 u hu; have:=hpt 6 u hu; have:=hpt 7 u hu
      have:=hpt 8 u hu; have:=hpt 9 u hu; have:=hpt 10 u hu; omega
    refine sem_congr h0 fun u _ => ?_
    dsimp only [marg]
    simp [List.range_succ]
theorem sem_dropLast0 {t : DTree 1} {f : List Nat→ Nat}
    (ht : Sem t f) (hmass : boxSum 1 f < B) :
    Sem (dropLast0 t) (marg 1 f):=by
  cases t with
  | none =>
    dsimp only [dropLast0,Sem]
    refine ⟨fun d hd => ?_,?_⟩
    · have hz : ∀ j ≤ 10,f [d,j]=0:=fun j hj =>
        ht d [j] hd ((validCoord_zero_iff _).mpr ⟨j,hj,rfl⟩)
      have h0 : marg 1 f [d]=0:=by
        dsimp only [marg]
        simp [List.range_succ, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide),
          hz 3 (by decide),hz 4 (by decide),hz 5 (by decide),hz 6 (by decide),
          hz 7 (by decide),hz 8 (by decide),hz 9 (by decide),hz 10 (by decide)]
      rw [h0]; decide
    · exact pack_zero.symm.trans (pack_congr fun d hd=>by
        have hz : ∀ j ≤ 10,f [d,j]=0:=fun j hj =>
          ht d [j] hd ((validCoord_zero_iff _).mpr ⟨j,hj,rfl⟩)
        dsimp only [marg]
        simp [List.range_succ, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide),
          hz 3 (by decide),hz 4 (by decide),hz 5 (by decide),hz 6 (by decide),
          hz 7 (by decide),hz 8 (by decide),hz 9 (by decide),hz 10 (by decide)])
  | some cs =>
    have hslice : ∀ d ≤ 10,sum11 (fun j=>f [d,j]) < B:=by
      intro d hd
      have hle:=boxSum_slice_le 0 f hd
      rw [boxSum_zero] at hle
      exact Nat.lt_of_le_of_lt hle hmass
    have hslot : ∀ d ≤ 10,sumLeaf (cs.get d)=marg 1 f [d]:=by
      intro d hd
      have ⟨_,hv⟩:=ht d hd
      rw [hv,sumLeaf_pack (fun j=>f [d,j]) (hslice d hd),sum11_eq_range]
      rfl
    dsimp only [dropLast0,Sem]
    refine ⟨fun d hd => ?_,?_⟩
    · rw [← hslot d hd]
      have ⟨_,hv⟩:=ht d hd
      rw [hv,sumLeaf_pack _ (hslice d hd)]
      exact hslice d hd
    · dsimp only [Pack]
      have s0:=hslot 0 (by decide)
      have s1:=hslot 1 (by decide)
      have s2:=hslot 2 (by decide)
      have s3:=hslot 3 (by decide)
      have s4:=hslot 4 (by decide)
      have s5:=hslot 5 (by decide)
      have s6:=hslot 6 (by decide)
      have s7:=hslot 7 (by decide)
      have s8:=hslot 8 (by decide)
      have s9:=hslot 9 (by decide)
      have s10:=hslot 10 (by decide)
      simp only [Vec11.get] at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
      rw [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10]
theorem marg_zero_of_all_zero (k : Nat) : ∀ (p : Nat) (g : List Nat→ Nat),
   p ≤ k + 1→ (∀ u,ValidCoord (k + 1) u→ g u=0)→
   ∀ u,ValidCoord k u→ marg p g u=0:=by
 induction k with
 | zero =>
   intro p g hp hg u hu
   obtain ⟨a,ha,rfl⟩:=(validCoord_zero_iff u).mp hu
   cases p with
   | zero =>
     dsimp only [marg]
     have hzero : ∀ j ∈ List.range 11,g [j,a]=0:=by
       intro j hj; rw [List.mem_range] at hj
       exact hg [j,a] ((validCoord_succ_iff 0 _).mpr ⟨j,[a],by omega,(validCoord_zero_iff _).mpr ⟨a,ha,rfl⟩,rfl⟩)
     have aux : ∀ xs : List Nat,(∀ j ∈ xs,g [j,a]=0)→ (xs.map (fun j=>g [j,a])).sum=0:=by
       intro xs hxs; induction xs with | nil=>rfl | cons x xs ih=>simp [hxs x List.mem_cons_self,ih fun y hy=>hxs y (List.mem_cons_of_mem x hy)]
     exact aux (List.range 11) hzero
   | succ p' =>
     have hp0 : p' = 0 := by omega
     subst hp0
     dsimp only [marg]
     have hzero : ∀ j ∈ List.range 11,g [a,j]=0:=by
       intro j hj; rw [List.mem_range] at hj
       exact hg [a,j] ((validCoord_succ_iff 0 _).mpr ⟨a,[j],ha,(validCoord_zero_iff _).mpr ⟨j,by omega,rfl⟩,rfl⟩)
     have aux : ∀ xs : List Nat,(∀ j ∈ xs,g [a,j]=0)→ (xs.map (fun j=>g [a,j])).sum=0:=by
       intro xs hxs; induction xs with | nil=>rfl | cons x xs ih=>simp [hxs x List.mem_cons_self,ih fun y hy=>hxs y (List.mem_cons_of_mem x hy)]
     exact aux (List.range 11) hzero
 | succ k ihk =>
   intro p g hp hg u hu
   cases p with
   | zero =>
     dsimp only [marg]
     have hzero : ∀ j ∈ List.range 11,g (j :: u)=0:=by
       intro j hj; rw [List.mem_range] at hj
       exact hg (j :: u) ((validCoord_succ_iff (k + 1) _).mpr ⟨j,u,by omega,hu,rfl⟩)
     have aux : ∀ xs : List Nat,(∀ j ∈ xs,g (j :: u)=0)→ (xs.map (fun j=>g (j :: u))).sum=0:=by
       intro xs hxs; induction xs with | nil=>rfl | cons x xs ih=>simp [hxs x List.mem_cons_self,ih fun y hy=>hxs y (List.mem_cons_of_mem x hy)]
     exact aux (List.range 11) hzero
   | succ p' =>
     obtain ⟨a,as,ha,has,rfl⟩:=(validCoord_succ_iff k u).mp hu
     dsimp only [marg]
     exact ihk p' (fun rest => g (a :: rest)) (by omega)
       (fun rest hrest=>hg (a :: rest) ((validCoord_succ_iff (k + 1) _).mpr ⟨a,rest,ha,hrest,rfl⟩))
       as has
theorem sem_dropAt (k : Nat) : ∀ (pos : Nat) {t : DTree (k + 1)} {f : List Nat→ Nat},
    pos ≤ k + 1→ Sem t f→ boxSum (k + 1) f < B→
    Sem (dropAt k pos t) (marg pos f):=by
  induction k with
  | zero =>
    intro pos t f hpos ht hmass
    cases pos with
    | zero =>
      dsimp only [dropAt]
      rw [if_pos rfl]
      exact sem_dropHead 0 ht hmass
    | succ pos' =>
      have hp : pos' = 0 := by omega
      subst hp
      dsimp only [dropAt]
      exact sem_dropLast0 ht hmass
  | succ k ih =>
    intro pos t f hpos ht hmass
    cases pos with
    | zero =>
      dsimp only [dropAt]
      exact sem_dropHead (k + 1) ht hmass
    | succ pos' =>
      cases t with
      | none =>
        dsimp only [dropAt,Sem]
        intro d ds hd hds
        dsimp only [marg]
        exact marg_zero_of_all_zero k pos' (fun rest => f (d :: rest)) (by omega)
          (fun rest hrest=>ht d rest hd hrest) ds hds
      | some cs =>
        dsimp only [dropAt,Sem]
        intro d hd
        have hlt : boxSum (k + 1) (fun rest=>f (d :: rest)) < B :=
          Nat.lt_of_le_of_lt (boxSum_slice_le (k + 1) f hd) hmass
        have hc : d=0∨d=1∨d=2∨d=3∨d=4∨d=5 ∨
            d=6∨d=7∨d=8∨d=9∨d=10:=by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ih pos' (by omega) (ht _ hd) hlt
def histOf (ws : List (List Nat)) (u : List Nat) : Nat :=
 (ws.filter (fun w=>w == u)).length
theorem marg_add (pos : Nat) (f g : List Nat→ Nat) (u : List Nat) :
  marg pos (fun x=>f x + g x) u=marg pos f u + marg pos g u:=by
 induction pos generalizing f g u with
 | zero =>
  dsimp only [marg]
  have aux : ∀ (xs : List Nat) (h1 h2 : Nat→ Nat),
    (xs.map (fun d=>h1 d + h2 d)).sum=(xs.map h1).sum + (xs.map h2).sum:=by
   intro xs h1 h2
   induction xs with
   | nil=>rfl
   | cons x xs ih=>simp only [List.map_cons,List.sum_cons,ih]; omega
  exact aux (List.range 11) (fun d=>f (d :: u)) (fun d=>g (d :: u))
 | succ pos ih =>
  cases u with
  | nil=>rfl
  | cons d ds=>exact ih (fun rest=>f (d :: rest)) (fun rest=>g (d :: rest)) ds
theorem marg_zero (pos : Nat) (u : List Nat) :
  marg pos (fun _=>0) u=0:=by
 induction pos generalizing u with
 | zero =>
  dsimp only [marg]
  decide
 | succ pos ih =>
  cases u with
  | nil=>rfl
  | cons _ ds=>exact ih ds
theorem marg_point : ∀ (pos : Nat) {w u : List Nat},
    (∀ x ∈ w,x ≤ 10)→
    w.length=u.length + 1→
    pos ≤ u.length→
    marg pos (fun v=>if w=v then 1 else 0) u=if dropCoord pos w=u then 1 else 0
  | 0,w,u,hw,hlen,_=>by
    cases w with
    | nil=>simp at hlen
    | cons a as =>
      have ha : a ≤ 10:=hw a List.mem_cons_self
      dsimp only [marg,dropCoord]
      have hmem : a ∈ List.range 11:=List.mem_range.mpr (by omega)
      have hsum : ∀ (xs : List Nat),xs.Nodup→
          (xs.map (fun d=>if a :: as=d :: u then (1 : Nat) else 0)).sum =
            if a ∈ xs∧as=u then 1 else 0:=by
        intro xs hnd
        induction xs with
        | nil=>simp
        | cons x xs ih =>
          obtain ⟨hxnot,hndxs⟩:=List.nodup_cons.mp hnd
          simp only [List.map_cons,List.sum_cons,ih hndxs]
          by_cases hax : a=x
          · subst hax
            by_cases has : as=u <;> simp [hxnot,has]
          · simp [hax]
      rw [hsum (List.range 11) (List.nodup_range (n:=11))]
      simp only [hmem,true_and]
      rfl
  | pos + 1,w,u,hw,hlen,hpos=>by
    cases w with
    | nil=>simp at hlen
    | cons a as =>
      cases u with
      | nil=>simp at hpos
      | cons b bs =>
        dsimp only [marg,dropCoord]
        by_cases hab : a=b
        · subst hab
          have hcongr : (fun rest=>if a :: as=a :: rest then (1 : Nat) else 0) =
              (fun rest=>if as=rest then 1 else 0):=by
            funext rest; simp
          rw [hcongr]
          have ih:=marg_point pos (w:=as) (u:=bs)
            (fun x hx=>hw x (List.mem_cons_of_mem a hx)) (by simpa using hlen) (by simp at hpos; omega)
          rw [ih]
          by_cases hdeq : dropCoord pos as=bs <;> simp [hdeq]
        · have hcongr : (fun rest=>if a :: as=b :: rest then (1 : Nat) else 0)=fun _=>0:=by
            funext rest; simp [hab]
          rw [hcongr,marg_zero]
          simp [hab]
theorem marg_histOf (k pos : Nat) (ws : List (List Nat))
   (hws : ∀ w ∈ ws,ValidCoord (k + 1) w) (hpos : pos ≤ k + 1)
   {u : List Nat} (hu : ValidCoord k u) :
   marg pos (histOf ws) u=histOf (ws.map (dropCoord pos)) u:=by
 induction ws with
 | nil =>
   have h0 : histOf []=fun _=>0:=funext fun _=>rfl
   rw [h0,marg_zero]
   rfl
 | cons w ws ih =>
   have hw:=hws w List.mem_cons_self
   have hrest : ∀ x ∈ ws,ValidCoord (k + 1) x:=fun x hx=>hws x (List.mem_cons_of_mem w hx)
   have hsplit : histOf (w :: ws)=fun v=>histOf ws v + (if w=v then 1 else 0):=by
     funext v
     unfold histOf
     simp only [List.filter_cons]
     by_cases heq : w=v
     · subst heq; simp
     · simp [heq]
   rw [hsplit,marg_add,ih hrest,
       marg_point pos hw.2 (by rw [hw.1,hu.1]) (by rw [hu.1]; exact hpos)]
   unfold histOf
   simp only [List.map_cons,List.filter_cons]
   by_cases heq : dropCoord pos w=u
   · subst heq; simp
   · simp [heq]
theorem dropCoord_map {α : Type} (pos : Nat) (f : α → Nat) (xs : List α) :
    dropCoord pos (xs.map f)=(dropCoord pos xs).map f:=by
  induction pos generalizing xs with
  | zero =>
    cases xs with
    | nil=>rfl
    | cons _ _=>rfl
  | succ pos ih =>
    cases xs with
    | nil=>rfl
    | cons _ xs=>simp [dropCoord,ih]
theorem dropCoord_proj (pos : Nat) (idxs w : List Nat) :
  dropCoord pos (proj idxs w)=proj (dropCoord pos idxs) w:=by
 unfold proj
 exact dropCoord_map pos (fun i=>w.getD i 0) idxs
theorem sem_dropAt_proj (g : Fin 2) (k pos : Nat) (idxs : List Nat) {t : DTree (k + 1)}
    (hlen : idxs.length=k + 2) (hidx : ∀ i ∈ idxs,i < 6) (hpos : pos ≤ k + 1)
    (ht : Sem t (histOf ((bookList g).map (proj idxs)))) :
    Sem (dropAt k pos t) (histOf ((bookList g).map (proj (dropCoord pos idxs)))):=by
  let ws:=(bookList g).map (proj idxs)
  have hws_valid : ∀ u ∈ ws,ValidCoord (k + 1) u:=by
    intro u hu
    rw [List.mem_map] at hu
    obtain ⟨w,hw,rfl⟩:=hu
    obtain ⟨_,_,hwbd⟩:=bookList_mem_spec hw
    exact validCoord_proj (k + 1) idxs w hlen hidx hwbd
  have hbox : boxSum (k + 1) (histOf ws)=ws.length:=by
    have h:=boxSum_filter_eq (k + 1) ws hws_valid (fun _=>true)
    have hft : ws.filter (fun _=>true)=ws:=by
      induction ws with | nil=>rfl | cons _ _ ih=>simp [ih]
    have h'' : boxSum (k + 1) (fun u => (ws.filter (fun w => w == u)).length) = ws.length := by
      simpa [hft] using h
    exact h''
  have hlenB : boxSum (k + 1) (histOf ws) < B:=by
    rw [hbox]
    simp only [ws,List.length_map,bookList_length]
    decide
  have hsem:=sem_dropAt k pos hpos ht hlenB
  refine sem_congr hsem fun u hu => ?_
  rw [marg_histOf k pos ws hws_valid hpos hu]
  have hmap : ws.map (dropCoord pos)=(bookList g).map (proj (dropCoord pos idxs)):=by
    simp only [ws,List.map_map]
    apply List.map_congr_left
    intro w _
    exact dropCoord_proj pos idxs w
  rw [hmap]
theorem boxSum_zero_fn (k : Nat) : boxSum k (fun _=>0)=0:=by
 unfold boxSum
 have aux : ∀ xs : List (List Nat),(xs.map (fun _=>(0 : Nat))).sum=0:=by
  intro xs; induction xs with | nil=>rfl | cons _ xs ih=>simp [ih]
 exact aux (box k)
theorem box_nodup (k : Nat) : (box k).Nodup:=by
 have nodup_map : ∀ {α β : Type} {f : α → β} {xs : List α},
     (∀ a b,f a=f b→ a=b)→ xs.Nodup→ (xs.map f).Nodup:=by
   intro α β f xs hinj hxs
   induction xs with
   | nil=>exact List.nodup_nil
   | cons a xs ih =>
     obtain ⟨hanot,hndxs⟩:=List.nodup_cons.mp hxs
     refine List.nodup_cons.mpr ⟨?_,ih hndxs⟩
     intro hmem
     rw [List.mem_map] at hmem
     obtain ⟨b,hb,hab⟩:=hmem
     exact hanot (hinj b a hab ▸ hb)
 have nodup_append : ∀ {α : Type} {xs ys : List α},
     xs.Nodup→ ys.Nodup→ (∀ a ∈ xs,a ∉ ys)→ (xs ++ ys).Nodup:=by
   intro α xs ys hxs hys hdisj
   induction xs with
   | nil=>simpa using hys
   | cons a xs ih =>
     obtain ⟨hanot,hndxs⟩:=List.nodup_cons.mp hxs
     refine List.nodup_cons.mpr ⟨?_,ih hndxs (fun b hb=>hdisj b (List.mem_cons_of_mem a hb))⟩
     intro hmem
     rcases List.mem_append.mp hmem with h1 | h2
     · exact hanot h1
     · exact hdisj a List.mem_cons_self h2
 induction k with
 | zero =>
   exact nodup_map (fun a b h=>by simpa using h) (List.nodup_range (n:=11))
 | succ n ihn =>
   have hfm : ∀ (ds : List Nat),ds.Nodup→
       (ds.flatMap (fun d=>(box n).map (fun rest=>d :: rest))).Nodup:=by
     intro ds hds
     induction ds with
     | nil=>exact List.nodup_nil
     | cons d ds ihd =>
       obtain ⟨hdnot,hndds⟩:=List.nodup_cons.mp hds
       rw [List.flatMap_cons]
       refine nodup_append (nodup_map (fun a b h=>by simpa using h) ihn) (ihd hndds) ?_
       intro u hu1 hu2
       rw [List.mem_map] at hu1
       rw [List.mem_flatMap] at hu2
       obtain ⟨_,_,rfl⟩:=hu1
       obtain ⟨d',hd',hu2'⟩:=hu2
       rw [List.mem_map] at hu2'
       obtain ⟨_,_,heq⟩:=hu2'
       exact hdnot ((List.cons.inj heq).1 ▸ hd')
   exact hfm (List.range 11) (List.nodup_range (n:=11))
theorem boxSum_mul_histOf (k : Nat) (ws : List (List Nat))
   (hws : ∀ w ∈ ws,ValidCoord k w) (phi : List Nat→ Nat) :
   boxSum k (fun u=>histOf ws u * phi u)=(ws.map phi).sum:=by
 induction ws with
 | nil =>
   have h0 : ∀ u,ValidCoord k u→ histOf [] u * phi u=0:=fun _ _=>Nat.zero_mul _
   exact (boxSum_congr k h0).trans (boxSum_zero_fn k)
 | cons w ws ih =>
   have hw:=hws w List.mem_cons_self
   have hrest : ∀ x ∈ ws,ValidCoord k x:=fun x hx=>hws x (List.mem_cons_of_mem w hx)
   have hstep : ∀ u,ValidCoord k u→
       histOf (w :: ws) u * phi u=histOf ws u * phi u + (if w=u then phi u else 0):=by
     intro u _
     unfold histOf
     simp only [List.filter_cons]
     by_cases heq : w=u
     · subst heq
       simp only [beq_self_eq_true,if_true,List.length_cons]
       rw [Nat.add_mul,Nat.one_mul]
     · simp [heq]
   rw [boxSum_congr k hstep,boxSum_add,ih hrest]
   have hunit : boxSum k (fun u=>if w=u then phi u else 0)=phi w:=by
     have hgen : ∀ (xs : List (List Nat)),xs.Nodup→
         (xs.map (fun u=>if w=u then phi u else 0)).sum=if w ∈ xs then phi w else 0:=by
       intro xs hnd
       induction xs with
       | nil=>simp
       | cons x xs ihx =>
         obtain ⟨hxnot,hndxs⟩:=List.nodup_cons.mp hnd
         simp only [List.map_cons,List.sum_cons,ihx hndxs]
         by_cases hwx : w=x
         · subst hwx; simp [hxnot]
         · simp [hwx]
     rw [boxSum,hgen (box k) (box_nodup k),if_pos ((mem_box_iff k w).mpr hw)]
   rw [hunit]
   simp only [List.map_cons,List.sum_cons]
   omega
end A156.GuardedRoots
end
section
namespace A156.RootProj
open A156.GuardedRoots A156.Fts
def natAbsDiff (a b : Nat) : Nat :=
 if a ≤ b then b - a else a - b
theorem natAbsDiff_eq_int (a b : Nat) :
  natAbsDiff a b=Int.natAbs ((a : Int) - (b : Int)):=by
 unfold natAbsDiff
 split <;> omega
theorem natAbsDiff_zero_right (a : Nat) : natAbsDiff a 0=a:=by
 unfold natAbsDiff; split <;> omega
theorem natAbsDiff_zero_left (b : Nat) : natAbsDiff 0 b=b:=by
 unfold natAbsDiff; split <;> omega
def max11 (f : Nat→ Nat) : Nat :=
 max (f 0) (max (f 1) (max (f 2) (max (f 3) (max (f 4)
  (max (f 5) (max (f 6) (max (f 7) (max (f 8) (max (f 9) (f 10))))))))))
private theorem le_max_r1 {a b c : Nat} (h : a ≤ c) : a ≤ max b c :=
  Nat.le_trans h (Nat.le_max_right b c)
theorem le_max11 (f : Nat→ Nat) {d : Nat} (hd : d ≤ 10) : f d ≤ max11 f:=by
  unfold max11
  match d with
  | 0=>exact Nat.le_max_left _ _
  | 1=>exact le_max_r1 (Nat.le_max_left _ _)
  | 2=>exact le_max_r1 (le_max_r1 (Nat.le_max_left _ _))
  | 3=>exact le_max_r1 (le_max_r1 (le_max_r1 (Nat.le_max_left _ _)))
  | 4=>exact le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (Nat.le_max_left _ _))))
  | 5=>exact le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (Nat.le_max_left _ _)))))
  | 6=>exact le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (Nat.le_max_left _ _))))))
  | 7=>exact le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (Nat.le_max_left _ _)))))))
  | 8=>exact le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (Nat.le_max_left _ _))))))))
  | 9=>exact le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (Nat.le_max_left _ _)))))))))
  | 10=>exact le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (le_max_r1 (Nat.le_max_right _ _)))))))))
  | n + 11=>exfalso; omega
def maxLeafVal (x : Nat) : Nat :=
 max11 (fun d=>unpack x d)
def maxLeafDiff (x y : Nat) : Nat :=
 max11 (fun d=>natAbsDiff (unpack x d) (unpack y d))
def maxTreeVal : (k : Nat)→ DTree k→ Nat
 | 0,v=>maxLeafVal v
 | _ + 1,none=>0
 | k + 1,some cs=>max11 (fun d=>maxTreeVal k (cs.get d))
def maxDiffTree : (k : Nat)→ DTree k→ DTree k→ Nat
 | 0,v0,v1=>maxLeafDiff v0 v1
 | _ + 1,none,none=>0
 | k + 1,some c0,none=>maxTreeVal (k + 1) (some c0)
 | k + 1,none,some c1=>maxTreeVal (k + 1) (some c1)
 | k + 1,some c0,some c1=>max11 (fun d=>maxDiffTree k (c0.get d) (c1.get d))
theorem sem_le_maxTreeVal : ∀ (k : Nat) {t : DTree k} {f : List Nat→ Nat},
    Sem t f→ ∀ u,ValidCoord k u→ f u ≤ maxTreeVal k t
  | 0,v,f,⟨hbd,hv⟩,u,hu=>by
    obtain ⟨d,hd,rfl⟩:=(validCoord_zero_iff u).mp hu
    dsimp only [maxTreeVal,maxLeafVal]
    have hup : unpack v d=f [d]:=by rw [hv]; exact unpack_pack (fun j=>f [j]) hbd hd
    rw [← hup]
    exact le_max11 (fun j=>unpack v j) hd
  | k + 1,none,f,h0,u,hu=>by
    obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff k u).mp hu
    rw [h0 d ds hd hds]
    exact Nat.zero_le _
  | k + 1,some cs,f,hnode,u,hu=>by
    obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff k u).mp hu
    exact Nat.le_trans (sem_le_maxTreeVal k (hnode d hd) ds hds) (le_max11 (fun j=>maxTreeVal k (cs.get j)) hd)
theorem sem_maxDiffTree : ∀ (k : Nat) {t0 t1 : DTree k} {f0 f1 : List Nat→ Nat},
    Sem t0 f0→ Sem t1 f1→ ∀ u,ValidCoord k u→
      natAbsDiff (f0 u) (f1 u) ≤ maxDiffTree k t0 t1
  | 0,v0,v1,f0,f1,⟨hbd0,hv0⟩,⟨hbd1,hv1⟩,u,hu=>by
    obtain ⟨d,hd,rfl⟩:=(validCoord_zero_iff u).mp hu
    dsimp only [maxDiffTree,maxLeafDiff]
    have hup0 : unpack v0 d=f0 [d]:=by rw [hv0]; exact unpack_pack (fun j=>f0 [j]) hbd0 hd
    have hup1 : unpack v1 d=f1 [d]:=by rw [hv1]; exact unpack_pack (fun j=>f1 [j]) hbd1 hd
    rw [← hup0,← hup1]
    exact le_max11 (fun j=>natAbsDiff (unpack v0 j) (unpack v1 j)) hd
  | k + 1,none,none,f0,f1,h0,h1,u,hu=>by
    obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff k u).mp hu
    rw [h0 d ds hd hds,h1 d ds hd hds]
    exact Nat.zero_le _
  | k + 1,some c0,none,f0,f1,h0,h1,u,hu=>by
    obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff k u).mp hu
    rw [h1 d ds hd hds,natAbsDiff_zero_right]
    exact sem_le_maxTreeVal (k + 1) h0 (d :: ds) hu
  | k + 1,none,some c1,f0,f1,h0,h1,u,hu=>by
    obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff k u).mp hu
    rw [h0 d ds hd hds,natAbsDiff_zero_left]
    exact sem_le_maxTreeVal (k + 1) h1 (d :: ds) hu
  | k + 1,some c0,some c1,f0,f1,hn0,hn1,u,hu=>by
    obtain ⟨d,ds,hd,hds,rfl⟩:=(validCoord_succ_iff k u).mp hu
    exact Nat.le_trans (sem_maxDiffTree k (hn0 d hd) (hn1 d hd) ds hds)
      (le_max11 (fun j=>maxDiffTree k (c0.get j) (c1.get j)) hd)
def hist4 (g : Fin 2) : DTree 3 :=
 buildHist 3 ((fastBook g).map (proj [0,1,2,3]))
def evalGuardFrom4 (h4_0 h4_1 : DTree 3) : List Nat :=
 let h3_0:=dropAt 2 3 h4_0
 let h3_1:=dropAt 2 3 h4_1
 let h2_0:=dropAt 1 2 h3_0
 let h2_1:=dropAt 1 2 h3_1
 let h1_0:=dropAt 0 1 h2_0
 let h1_1:=dropAt 0 1 h2_1
 let d1:=maxDiffTree 0 (suffixTree 0 16 h1_0) (suffixTree 0 16 h1_1)
 let d2:=maxDiffTree 1 (suffixTree 1 16 h2_0) (suffixTree 1 16 h2_1)
 let d3:=maxDiffTree 2 (suffixTree 2 16 h3_0) (suffixTree 2 16 h3_1)
 let d4:=maxDiffTree 3 (suffixTree 3 16 h4_0) (suffixTree 3 16 h4_1)
 [0,d1,d2,d3,d4]
def evalGuardBounds : List Nat :=
 evalGuardFrom4 (hist4 0) (hist4 1)
def guardBound (d : Nat) : Nat :=
 ([0,25,40,42,69]).getD d 0
def guardEps : Nat :=
 32 * guardBound 0 + 16 * guardBound 1 + 8 * guardBound 2 + 4 * guardBound 3 + 2 * guardBound 4
end A156.RootProj
end
section
namespace A156.RootProj
open A156.GuardedRoots
def beqVec11 {α : Type} (eq : α → α → Bool) (a b : Vec11 α) : Bool :=
  eq a.v0 b.v0 && eq a.v1 b.v1 && eq a.v2 b.v2 && eq a.v3 b.v3 &&
  eq a.v4 b.v4 && eq a.v5 b.v5 && eq a.v6 b.v6 && eq a.v7 b.v7 &&
  eq a.v8 b.v8 && eq a.v9 b.v9 && eq a.v10 b.v10
theorem beqVec11_eq {α : Type} {eq : α → α → Bool} (heq : ∀ x y,eq x y=true→ x=y)
    (a b : Vec11 α) (h : beqVec11 eq a b=true) : a=b:=by
  cases a; cases b
  simp only [beqVec11,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩:=h
  rw [heq _ _ h0,heq _ _ h1,heq _ _ h2,heq _ _ h3,heq _ _ h4,heq _ _ h5,
      heq _ _ h6,heq _ _ h7,heq _ _ h8,heq _ _ h9,heq _ _ h10]
def beqTree : (k : Nat)→ DTree k→ DTree k→ Bool
 | 0,a,b=>a == b
 | _ + 1,none,none=>true
 | _ + 1,some _,none=>false
 | _ + 1,none,some _=>false
 | k + 1,some a,some b=>beqVec11 (beqTree k) a b
theorem beqTree_eq : ∀ (k : Nat) (a b : DTree k),beqTree k a b=true→ a=b
 | 0,a,b,h=>beq_iff_eq.mp h
 | _ + 1,none,none,_=>rfl
 | _ + 1,some _,none,h=>by simp [beqTree] at h
 | _ + 1,none,some _,h=>by simp [beqTree] at h
 | k + 1,some a,some b,h=>congrArg some (beqVec11_eq (beqTree_eq k) a b h)
private def litH4_0_a0_b0 : DTree 1:=some ⟨0x4000c004001400500100040010003000c003,0x30008004000c00500100040010003000c002,0x30008004000c004001400500100040010003,0x200040030008004000c00500100040010003,0x20004003000c003000c00500100050014004,0x1000400100080030008004000c0040014004,0x1000400100080030008004000c0050010005,0x40020008002000c0030010004,0x1000400200040030008004000c005,0x100040020004003000c003,0x40020008002000c003⟩
private def litH4_0_a0_b1 : DTree 1:=some ⟨0x3000c004001000400180040010004000c003,0x2000c0020010003001000500100030010002,0x1000c003000c003001400400140050010003,0x10008001000c003000c00300140040010004,0x10004002000c002001000300100050014004,0x40010004002000c00200100030010005,0x40010008001000c00200100030014004,0x40010004002000c0020010003,0x40000008002000c0020010003,0x400100080020008003,0x40010008001000c002⟩
private def litH4_0_a0_b2 : DTree 1:=some ⟨0x2000c0030010004001400500100040010003,0x100080030008004000c0040014004000c004,0x200040030008004000c00500100050010005,0x1000400100080030008004000c0040014004,0x1000400100080030008004000c0040014005,0x100040020008002000c0030010004,0x1000400100080030008004000c004,0x1000400200040030008004,0x100040020008002000c003,72057594574831618,72061992352907267⟩
private def litH4_0_a0_b3 : DTree 1:=some ⟨0x2000c0020010003001000500140040014003,0x10004002000c002001000300100050010003,0x100080020008003000c00400100040014005,0x100080020008003000c0040010004,0x40010004002000c00200100030010005,0x400000080020008003000c004,0x400100080020008003000c004,0x40010008001000c002,0x40010004002000c002,4398046543874,268468226⟩
private def litH4_0_a0_b4 : DTree 1:=some ⟨0x100080030008004000c00400140050010005,0x100000020008002000c00300100040010005,0x100000020008002000c00300100040014005,0x100040020004003000c003000c005,0x1000000200080030008004000c004,0x1000400100080030008004,0x100040020004003000c003,4398583414786,72061992352907267,268451842,268451841⟩
private def litH4_0_a0_b5 : DTree 1:=some ⟨0x80020008003000c00400100040018004,0x40010004002000c00200100030010005,0x40010004002000c00200100030010005,0x40010004002000c0020010003,0x400000080020008003000c004,0x40010008001000c003,0x40010004002000c002,4398314962946,4398046543874,16385,16385⟩
private def litH4_0_a0_b6 : DTree 1:=some ⟨0x100040020004003000c00300100040010005,0x1000400100080030008004000c004,0x100040020008002000c0030010004,0x40020008002000c003,0x1000400100080030008004,72061992621326339,72061992621342722,268451841,16386,1,1⟩
private def litH4_0_a0_b7 : DTree 1:=some ⟨0x40010004002000c00200100030014004,0x40010004002000c0020010003,0x400000080020008003000c004,0x400100080020008003,0x40010004002000c002,4398314962946,4398046543874,16385,16385,0,0⟩
private def litH4_0_a0_b8 : DTree 1:=some ⟨0x1000400100080030008004000c004,0x1000400200040030008004,0x100040020004003000c003,4398583414786,72061992352907267,268451842,268451841,1,1,0,0⟩
private def litH4_0_a0_b9 : DTree 1:=some ⟨0x40010008001000c0020010003,0x40000008002000c002,0x400100080020008003,4398314979329,4398314979329,16385,16384,0,0,0,0⟩
private def litH4_0_a0_b10 : DTree 1:=some ⟨0x1000400100080030008004,72061992621326339,4398583414786,268451842,16386,1,1,0,0,0,0⟩
private def litH4_0_a0 : DTree 2:=some ⟨litH4_0_a0_b0,litH4_0_a0_b1,litH4_0_a0_b2,litH4_0_a0_b3,litH4_0_a0_b4,litH4_0_a0_b5,litH4_0_a0_b6,litH4_0_a0_b7,litH4_0_a0_b8,litH4_0_a0_b9,litH4_0_a0_b10⟩
private def litH4_0_a1_b0 : DTree 1:=some ⟨0x30008004000c0040014004000c0040008003,0x2000c0030010004001000600100040010003,0x200080030008004000c0040014004000c004,0x100080030008004000c00400140050010004,0x40020008002000c00300100040010005,0x100000020008002000c00300100040010006,0x100040020004003000c003000c005,0x100000020008002000c0030010004,0x1000400100080030008004,0x100040020004003000c003,72061992621342722⟩
private def litH4_0_a1_b1 : DTree 1:=some ⟨0x2000c0020010003001000500100030010002,0x20008003000c004001000400140050010003,0x100080020008003000c00400100040010004,0x10004002000c002001000300100050014004,0x40010008001000c00200100030014004,0x40010008001000c003000c0030014004,0x40010008001000c0020010003,0x40010004002000c0020010003,72066390667853827,0x40010008001000c003,4398314979329⟩
private def litH4_0_a1_b2 : DTree 1:=some ⟨0x20004003000c003000c00500100040010003,0x20008002000c003001000400100050014004,0x1000400100080030008004000c0050010004,0x1000400200040030008004000c0050010005,0x100000020008002000c0030010004,0x1000400200040030008004000c005,0x100040020008002000c003,0x100000020008002000c003,72061992352907267,72061992621326339,268435458⟩
private def litH4_0_a1_b3 : DTree 1:=some ⟨0x10008001000c003000c00300140040010004,0x10004002000c002001000300100050014004,0x40010004002000c00200100030010005,0x40010008001000c003000c0030014004,0x40010004002000c0020010003,0x40010004002000c0020010003,72066390667853827,0x40010008001000c003,4398314962946,4398314962946,16385⟩
private def litH4_0_a1_b4 : DTree 1:=some ⟨0x1000400200040030008004000c0050010004,0x1000400200040030008004000c0050010005,0x100000020008002000c0030010004,0x100040020004003000c003000c005,0x100040020008002000c003,0x100000020008002000c003,72061992352907267,72061992621326339,268451841,268451842,0⟩
private def litH4_0_a1_b5 : DTree 1:=some ⟨0x400000080020008003000c0040010005,0x40010004002000c00200100030010005,0x40000008002000c0020010003,0x100080020008003000c004,0x40010008001000c003,0x40010004002000c002,4398314962946,4398046543874,16385,16385,0⟩
private def litH4_0_a1_b6 : DTree 1:=some ⟨0x100000020008002000c0030010004,0x100040020004003000c003000c005,0x40020008002000c003,0x100000020008002000c004,72061992352907267,72061992621326339,268451841,268451842,0,1,0⟩
private def litH4_0_a1_b7 : DTree 1:=some ⟨0x100080020008003000c004,0x40010008001000c003000c004,0x40010004002000c002,0x400000080020008003,268468226,4398314979330,16384,16385,0,0,0⟩
private def litH4_0_a1_b8 : DTree 1:=some ⟨0x100040020004003000c003,0x100040020008002000c003,72057594574831618,72061992352907267,16386,268451842,1,1,0,0,0⟩
private def litH4_0_a1_b9 : DTree 1:=some ⟨0x40010008001000c002,0x40010004002000c002,268468226,4398314979330,16384,16385,0,0,0,0,0⟩
private def litH4_0_a1_b10 : DTree 1:=some ⟨72061992621326339,4398583414786,268451842,268435458,1,1,0,0,0,0,0⟩
private def litH4_0_a1 : DTree 2:=some ⟨litH4_0_a1_b0,litH4_0_a1_b1,litH4_0_a1_b2,litH4_0_a1_b3,litH4_0_a1_b4,litH4_0_a1_b5,litH4_0_a1_b6,litH4_0_a1_b7,litH4_0_a1_b8,litH4_0_a1_b9,litH4_0_a1_b10⟩
private def litH4_0_a2_b0 : DTree 1:=some ⟨0x2000c0030010004001000600100040010003,0x100080030008004000c0040014004000c004,0x100080030008004000c00400140050010005,0x40020008002000c00300100040010005,0x100000020008002000c00300100040010006,0x100040020004003000c003000c005,0x100000020008002000c0030010004,0x1000400100080030008004,0x100040020004003000c003,4398583414786,72057594574831619⟩
private def litH4_0_a2_b1 : DTree 1:=some ⟨0x2000c0020010003001000500140040010004,0x80020008003000c00400100050010003,0x100080020008003000c00400100040014005,0x400100080020008003000c0040010004,0x400000080020008003000c0040010004,0x400100080020008003000c004,0x40010008001000c003000c003,0x40010004002000c002,0x400000080020008003,268468226,4398314979330⟩
private def litH4_0_a2_b2 : DTree 1:=some ⟨0x100080030008004000c00400140050010004,0x100040020008002000c00300100040010005,0x40020008002000c00300100040010005,0x1000400200040030008004000c005,0x40020008002000c0030010004,0x1000400100080030008004,0x1000400200040030008004,72061992621342722,4398583414786,268451842,268435458⟩
private def litH4_0_a2_b3 : DTree 1:=some ⟨0x100080020008003000c00400100040014005,0x100080020008003000c0040010004,0x40010004002000c00200100030010005,0x400000080020008003000c004,0x400100080020008003000c004,0x40010008001000c002,0x40010004002000c002,4398046543874,268468226,16385,16385⟩
private def litH4_0_a2_b4 : DTree 1:=some ⟨0x1000400200040030008004000c0050010005,0x100000020008002000c0030010004,0x100040020004003000c003000c005,0x100040020008002000c003,0x100000020008002000c003,72061992352907267,72061992621326339,268451841,268451842,0,1⟩
private def litH4_0_a2_b5 : DTree 1:=some ⟨0x40010004002000c00200100030010005,0x400000080020008003000c004,0x100080020008003000c004,0x40010008001000c003,0x40010004002000c002,4398046543874,268468226,16385,16385,0,0⟩
private def litH4_0_a2_b6 : DTree 1:=some ⟨0x100000020008002000c0030010004,0x1000400100080030008004,0x1000400200040030008004,72061992621342722,72057594574831618,268451842,268451841,1,1,0,0⟩
private def litH4_0_a2_b7 : DTree 1:=some ⟨0x40010004002000c0020010003,72066390667853827,0x40010008001000c003,4398314979329,4398314962946,16385,1,0,0,0,0⟩
private def litH4_0_a2_b8 : DTree 1:=some ⟨0x1000400100080030008004,72061992621326339,72061992621326339,268451841,268451842,0,1,0,0,0,0⟩
private def litH4_0_a2_b9 : DTree 1:=some ⟨0x400100080020008003,4398314979329,4398314979329,16385,16384,0,0,0,0,0,0⟩
private def litH4_0_a2_b10 : DTree 1:=some ⟨72061992352907267,16386,268451842,1,1,0,0,0,0,0,0⟩
private def litH4_0_a2 : DTree 2:=some ⟨litH4_0_a2_b0,litH4_0_a2_b1,litH4_0_a2_b2,litH4_0_a2_b3,litH4_0_a2_b4,litH4_0_a2_b5,litH4_0_a2_b6,litH4_0_a2_b7,litH4_0_a2_b8,litH4_0_a2_b9,litH4_0_a2_b10⟩
private def litH4_0_a3_b0 : DTree 1:=some ⟨0x20008002000c003001000400100040010003,0x20008002000c003001000400100060010004,0x100040020004003000c003000c0050010004,0x100040020004003000c00300100040010005,0x1000400100080030008004000c004,0x100040020008002000c0030010004,0x40020008002000c003,0x1000400100080030008004,72061992621326339,72061992621342722,268451841⟩
private def litH4_0_a3_b1 : DTree 1:=some ⟨0x100080020008003000c00400100040014003,0x10008001000c002001000300140040014004,0x40010008001000c00200100030014004,0x400100080020008003000c0040010004,0x40010008001000c003000c003,0x40010004002000c0020010003,0x400000080020008003,0x400100080020008003,4398314979329,4398314979329,16385⟩
private def litH4_0_a3_b2 : DTree 1:=some ⟨0x100040020004003000c003000c0050010004,0x100040020008002000c00300100040010005,0x1000400100080030008004000c004,0x100040020008002000c0030010004,0x100000020008002000c003,0x1000400100080030008004,72061992621326339,72061992621342722,268451841,16386,1⟩
private def litH4_0_a3_b3 : DTree 1:=some ⟨0x40010004002000c00200100030010005,0x40010008001000c00200100030014004,0x40010004002000c0020010003,0x40010004002000c0020010003,0x400100080020008003,0x40010008001000c002,4398314962946,4398314962946,16385,16385,0⟩
private def litH4_0_a3_b4 : DTree 1:=some ⟨0x1000400100080030008004000c004,0x100040020008002000c0030010004,0x100000020008002000c003,0x1000400100080030008004,72061992621326339,72061992621342722,268451841,16386,1,1,0⟩
private def litH4_0_a3_b5 : DTree 1:=some ⟨0x400000080020008003000c004,0x100080020008003000c004,0x40010008001000c003,0x40010004002000c002,4398046543874,268468226,16385,16385,0,0,0⟩
private def litH4_0_a3_b6 : DTree 1:=some ⟨0x100040020008002000c003,0x100000020008002000c003,72061992352907267,72061992621326339,268435458,268451842,1,0,0,0,0⟩
private def litH4_0_a3_b7 : DTree 1:=some ⟨0x40010008001000c003,0x40010004002000c002,4398314962946,4398046543874,16385,16385,0,0,0,0,0⟩
private def litH4_0_a3_b8 : DTree 1:=some ⟨4398583414786,72057594574831619,268451842,268451841,1,1,0,0,0,0,0⟩
private def litH4_0_a3_b9 : DTree 1:=some ⟨4398314962946,4398314962946,16385,16385,0,0,0,0,0,0,0⟩
private def litH4_0_a3_b10 : DTree 1:=some ⟨268451841,16386,1,1,0,0,0,0,0,0,0⟩
private def litH4_0_a3 : DTree 2:=some ⟨litH4_0_a3_b0,litH4_0_a3_b1,litH4_0_a3_b2,litH4_0_a3_b3,litH4_0_a3_b4,litH4_0_a3_b5,litH4_0_a3_b6,litH4_0_a3_b7,litH4_0_a3_b8,litH4_0_a3_b9,litH4_0_a3_b10⟩
private def litH4_0_a4_b0 : DTree 1:=some ⟨0x20004003000c003000c00500100050014004,0x1000400100080030008004000c0040014004,0x1000400100080030008004000c0050010005,0x40020008002000c0030010004,0x1000400200040030008004000c005,0x100040020004003000c003,0x40020008002000c003,72061992352907267,72061992621326339,268435458,268451842⟩
private def litH4_0_a4_b1 : DTree 1:=some ⟨0x10004002000c002001000300100050014004,0x40010008001000c00200100030014004,0x40010008001000c003000c0030014004,0x40010008001000c0020010003,0x40010004002000c0020010003,72066390667853827,0x40010008001000c003,4398314979329,4398314962946,16385,1⟩
private def litH4_0_a4_b2 : DTree 1:=some ⟨0x40020008002000c00300100040010006,0x1000400200040030008004000c005,0x100000020008002000c0030010004,0x1000400100080030008004,0x1000400200040030008004,72061992621342722,72057594574831618,268451842,268451841,1,1⟩
private def litH4_0_a4_b3 : DTree 1:=some ⟨0x40010008001000c003000c0040010004,0x40010008001000c0020010003,0x40010004002000c0020010003,0x400000080020008003,0x400100080020008003,4398314979329,4398314962946,16385,1,0,0⟩
private def litH4_0_a4_b4 : DTree 1:=some ⟨0x1000400200040030008004000c005,0x100040020008002000c003,0x40020008002000c003,72061992352907267,72061992621326339,268435458,268451842,1,0,0,0⟩
private def litH4_0_a4_b5 : DTree 1:=some ⟨0x400100080020008003000c004,0x40010008001000c002,0x400000080020008003,268468226,4398314979330,16384,16385,0,0,0,0⟩
private def litH4_0_a4_b6 : DTree 1:=some ⟨0x100040020004003000c003,4398583414786,72061992352907267,268451842,268451841,1,1,0,0,0,0⟩
private def litH4_0_a4_b7 : DTree 1:=some ⟨0x40010004002000c002,4398046543874,268468226,16385,16385,0,0,0,0,0,0⟩
private def litH4_0_a4_b8 : DTree 1:=some ⟨72061992621342722,268451841,16386,1,1,0,0,0,0,0,0⟩
private def litH4_0_a4_b9 : DTree 1:=some ⟨4398046543874,16385,16385,0,0,0,0,0,0,0,0⟩
private def litH4_0_a4_b10 : DTree 1:=some ⟨268451841,1,1,0,0,0,0,0,0,0,0⟩
private def litH4_0_a4 : DTree 2:=some ⟨litH4_0_a4_b0,litH4_0_a4_b1,litH4_0_a4_b2,litH4_0_a4_b3,litH4_0_a4_b4,litH4_0_a4_b5,litH4_0_a4_b6,litH4_0_a4_b7,litH4_0_a4_b8,litH4_0_a4_b9,litH4_0_a4_b10⟩
private def litH4_0_a5_b0 : DTree 1:=some ⟨0x1000400100080030008004000c0040014004,0x1000400200040030008004000c0050010005,0x40020008002000c0030010004,0x1000400200040030008004000c005,0x100040020008002000c003,0x40020008002000c003,72061992352907267,72061992621326339,268435458,268451842,1⟩
private def litH4_0_a5_b1 : DTree 1:=some ⟨0x100080020008003000c0040010004,0x40010004002000c00200100030010005,0x400000080020008003000c004,0x400100080020008003000c004,0x40010008001000c002,0x40010004002000c002,4398046543874,268468226,16385,16385,0⟩
private def litH4_0_a5_b2 : DTree 1:=some ⟨0x100000020008002000c0030010004,0x1000400200040030008004000c005,0x100040020008002000c003,0x100000020008002000c003,72061992352907267,72061992621326339,268435458,268451842,1,0,0⟩
private def litH4_0_a5_b3 : DTree 1:=some ⟨0x400100080020008003000c004,0x40010008001000c003000c003,0x40010004002000c002,72066390667853827,4398314979330,4398314979329,1,16385,0,0,0⟩
private def litH4_0_a5_b4 : DTree 1:=some ⟨0x1000400200040030008004,0x100040020008002000c003,72057594574831618,72061992352907267,268451842,268451841,1,1,0,0,0⟩
private def litH4_0_a5_b5 : DTree 1:=some ⟨0x40010004002000c002,0x400000080020008003,268468226,4398314979330,16384,16385,0,0,0,0,0⟩
private def litH4_0_a5_b6 : DTree 1:=some ⟨72061992621326339,72061992621342722,268451841,16386,1,1,0,0,0,0,0⟩
private def litH4_0_a5_b7 : DTree 1:=some ⟨4398046543874,268468226,16385,16385,0,0,0,0,0,0,0⟩
private def litH4_0_a5_b8 : DTree 1:=some ⟨268435458,268451842,1,0,0,0,0,0,0,0,0⟩
private def litH4_0_a5_b9 : DTree 1:=some ⟨16385,16385,0,0,0,0,0,0,0,0,0⟩
private def litH4_0_a5_b10 : DTree 1:=some ⟨1,1,0,0,0,0,0,0,0,0,0⟩
private def litH4_0_a5 : DTree 2:=some ⟨litH4_0_a5_b0,litH4_0_a5_b1,litH4_0_a5_b2,litH4_0_a5_b3,litH4_0_a5_b4,litH4_0_a5_b5,litH4_0_a5_b6,litH4_0_a5_b7,litH4_0_a5_b8,litH4_0_a5_b9,litH4_0_a5_b10⟩
private def litH4_0_a6_b0 : DTree 1:=some ⟨0x100040020008002000c00300100040010005,0x1000400100080030008004000c004,0x40020008002000c0030010004,0x100000020008002000c004,0x1000400100080030008004,72061992621326339,4398583414786,268451842,268435458,1,1⟩
private def litH4_0_a6_b1 : DTree 1:=some ⟨0x40010008001000c00200100030014004,0x40010004002000c0020010003,0x40010004002000c0020010003,0x400100080020008003,0x40010008001000c002,4398314962946,4398314962946,16385,16385,0,0⟩
private def litH4_0_a6_b2 : DTree 1:=some ⟨0x1000400100080030008004000c004,0x100040020004003000c003,0x100040020008002000c003,72057594574831618,72061992352907267,16386,268451842,1,1,0,0⟩
private def litH4_0_a6_b3 : DTree 1:=some ⟨0x40010008001000c003000c003,0x40010004002000c002,72066390667853827,4398314979330,4398314979329,1,16385,0,0,0,0⟩
private def litH4_0_a6_b4 : DTree 1:=some ⟨0x1000400200040030008004,72061992621342722,4398583414786,268451842,268435458,1,1,0,0,0,0⟩
private def litH4_0_a6_b5 : DTree 1:=some ⟨0x400000080020008003,268468226,4398314979330,16384,16385,0,0,0,0,0,0⟩
private def litH4_0_a6_b6 : DTree 1:=some ⟨72061992621326339,268451841,268451842,0,1,0,0,0,0,0,0⟩
private def litH4_0_a6_b7 : DTree 1:=some ⟨4398314979330,16384,16385,0,0,0,0,0,0,0,0⟩
private def litH4_0_a6_b8 : DTree 1:=some ⟨16386,1,1,0,0,0,0,0,0,0,0⟩
private def litH4_0_a6_b9 : DTree 1:=some ⟨16385,0,0,0,0,0,0,0,0,0,0⟩
private def litH4_0_a6_b10 : DTree 1:=some ⟨1,0,0,0,0,0,0,0,0,0,0⟩
private def litH4_0_a6 : DTree 2:=some ⟨litH4_0_a6_b0,litH4_0_a6_b1,litH4_0_a6_b2,litH4_0_a6_b3,litH4_0_a6_b4,litH4_0_a6_b5,litH4_0_a6_b6,litH4_0_a6_b7,litH4_0_a6_b8,litH4_0_a6_b9,litH4_0_a6_b10⟩
private def litH4_0_a7_b0 : DTree 1:=some ⟨0x1000400100080030008004000c004,0x100040020008002000c0030010004,0x40020008002000c003,0x1000400100080030008004,72061992621326339,72061992621342722,268451841,16386,1,1,0⟩
private def litH4_0_a7_b1 : DTree 1:=some ⟨0x100080020008003000c004,0x400100080020008003000c004,0x40010008001000c002,0x40010004002000c002,4398046543874,268468226,16385,16385,0,0,0⟩
private def litH4_0_a7_b2 : DTree 1:=some ⟨0x100040020004003000c003,0x40020008002000c003,72061992352907267,72061992621326339,268435458,268451842,1,0,0,0,0⟩
private def litH4_0_a7_b3 : DTree 1:=some ⟨0x40010008001000c003,0x40010004002000c002,4398046543874,268468226,16385,16385,0,0,0,0,0⟩
private def litH4_0_a7_b4 : DTree 1:=some ⟨72061992621342722,72057594574831618,268451842,268451841,1,1,0,0,0,0,0⟩
private def litH4_0_a7_b5 : DTree 1:=some ⟨4398314962946,4398046543874,16385,16385,0,0,0,0,0,0,0⟩
private def litH4_0_a7_b6 : DTree 1:=some ⟨268451841,268451842,0,1,0,0,0,0,0,0,0⟩
private def litH4_0_a7_b7 : DTree 1:=some ⟨16385,16385,0,0,0,0,0,0,0,0,0⟩
private def litH4_0_a7_b8 : DTree 1:=some ⟨1,0,0,0,0,0,0,0,0,0,0⟩
private def litH4_0_a7 : DTree 2:=some ⟨litH4_0_a7_b0,litH4_0_a7_b1,litH4_0_a7_b2,litH4_0_a7_b3,litH4_0_a7_b4,litH4_0_a7_b5,litH4_0_a7_b6,litH4_0_a7_b7,litH4_0_a7_b8,none,none⟩
private def litH4_0_a8_b0 : DTree 1:=some ⟨0x1000400200040030008004000c005,0x100040020008002000c003,0x40020008002000c003,72061992352907267,72061992621326339,268435458,268451842,1,0,0,0⟩
private def litH4_0_a8_b1 : DTree 1:=some ⟨0x400100080020008003000c004,0x40010008001000c002,0x400000080020008003,268468226,4398314979330,16384,16385,0,0,0,0⟩
private def litH4_0_a8_b2 : DTree 1:=some ⟨0x100040020004003000c003,4398583414786,72061992352907267,268451842,268451841,1,1,0,0,0,0⟩
private def litH4_0_a8_b3 : DTree 1:=some ⟨0x40010004002000c002,4398046543874,268468226,16385,16385,0,0,0,0,0,0⟩
private def litH4_0_a8_b4 : DTree 1:=some ⟨72061992621342722,268451841,16386,1,1,0,0,0,0,0,0⟩
private def litH4_0_a8_b5 : DTree 1:=some ⟨4398046543874,16385,16385,0,0,0,0,0,0,0,0⟩
private def litH4_0_a8_b6 : DTree 1:=some ⟨268451841,1,1,0,0,0,0,0,0,0,0⟩
private def litH4_0_a8_b7 : DTree 1:=some ⟨16385,0,0,0,0,0,0,0,0,0,0⟩
private def litH4_0_a8_b8 : DTree 1:=some ⟨1,0,0,0,0,0,0,0,0,0,0⟩
private def litH4_0_a8 : DTree 2:=some ⟨litH4_0_a8_b0,litH4_0_a8_b1,litH4_0_a8_b2,litH4_0_a8_b3,litH4_0_a8_b4,litH4_0_a8_b5,litH4_0_a8_b6,litH4_0_a8_b7,litH4_0_a8_b8,none,none⟩
private def litH4_0_a9_b0 : DTree 1:=some ⟨0x100000020008002000c003,0x1000400100080030008004,72061992621326339,4398583414786,268451842,268435458,1,1,0,0,0⟩
private def litH4_0_a9_b1 : DTree 1:=some ⟨72066390667853827,0x40010008001000c003,4398314979329,4398314962946,16385,1,0,0,0,0,0⟩
private def litH4_0_a9_b2 : DTree 1:=some ⟨72061992352907267,72061992621326339,268435458,268451842,1,0,0,0,0,0,0⟩
private def litH4_0_a9_b3 : DTree 1:=some ⟨4398314979330,4398314979329,16385,16384,0,0,0,0,0,0,0⟩
private def litH4_0_a9_b4 : DTree 1:=some ⟨268451842,268451841,1,1,0,0,0,0,0,0,0⟩
private def litH4_0_a9_b5 : DTree 1:=some ⟨16385,16384,0,0,0,0,0,0,0,0,0⟩
private def litH4_0_a9_b6 : DTree 1:=some ⟨1,1,0,0,0,0,0,0,0,0,0⟩
private def litH4_0_a9 : DTree 2:=some ⟨litH4_0_a9_b0,litH4_0_a9_b1,litH4_0_a9_b2,litH4_0_a9_b3,litH4_0_a9_b4,litH4_0_a9_b5,litH4_0_a9_b6,none,none,none,none⟩
private def litH4_0_a10_b0 : DTree 1:=some ⟨0x100040020004003000c003,4398583414786,72061992352907267,268451842,268451841,1,1,0,0,0,0⟩
private def litH4_0_a10_b1 : DTree 1:=some ⟨0x40010004002000c002,4398046543874,268468226,16385,16385,0,0,0,0,0,0⟩
private def litH4_0_a10_b2 : DTree 1:=some ⟨72061992621342722,268451841,16386,1,1,0,0,0,0,0,0⟩
private def litH4_0_a10_b3 : DTree 1:=some ⟨4398046543874,16385,16385,0,0,0,0,0,0,0,0⟩
private def litH4_0_a10_b4 : DTree 1:=some ⟨268451841,1,1,0,0,0,0,0,0,0,0⟩
private def litH4_0_a10_b5 : DTree 1:=some ⟨16385,0,0,0,0,0,0,0,0,0,0⟩
private def litH4_0_a10 : DTree 2:=some ⟨litH4_0_a10_b0,litH4_0_a10_b1,litH4_0_a10_b2,litH4_0_a10_b3,litH4_0_a10_b4,litH4_0_a10_b5,none,none,none,none,none⟩
def litH4_0 : DTree 3:=some ⟨litH4_0_a0,litH4_0_a1,litH4_0_a2,litH4_0_a3,litH4_0_a4,litH4_0_a5,litH4_0_a6,litH4_0_a7,litH4_0_a8,litH4_0_a9,litH4_0_a10⟩
private def litH4_1_a0_b0 : DTree 1:=some ⟨0x3000c004001000400140030010002000c002,0x200100030014004001400400140030010002,0x1000c002001000300140040010004000c003,0x20008003000c004001000400140050010004,0x10008001000c003000c00300140040010004,0x100080020008003000c00400100050014004,0x100080020008003000c0040010004,0x400000080020008003000c0040010005,0x400100080020008003000c004,0x40010008001000c003000c003,0x40010004002000c002⟩
private def litH4_1_a0_b1 : DTree 1:=some ⟨0x2000c00300100040010005000c0040008003,0x30008004000c00500100050010005000c004,0x200040030008004000c00500100040010003,0x200040030008004000c00500100050014004,0x40020008002000c00300100040014004,0x40020008002000c00300100040010006,0x1000400100080030008004000c005,0x100040020008002000c0030010004,0x40020008002000c003,0x1000000200080030008004,72061992352907267⟩
private def litH4_1_a0_b2 : DTree 1:=some ⟨0x1000c003000c00400100040010004000c003,0x20008003000c004001000400180040010004,0x100080020008003000c00400100040014003,0x10004002000c002001000300100050014004,0x40000008002000c00200100030010005,0x40010004002000c00200100030010005,0x100080020008003000c004,0x400100080020008003000c004,0x40010004002000c002,72066390667853827,4398314979330⟩
private def litH4_1_a0_b3 : DTree 1:=some ⟨0x20004003000c00300100040010005000c003,0x20004003000c003001000400100050014004,0x1000400100080030008004000c0040014004,0x1000000200080030008004000c0040014005,0x100040020004003000c003000c005,0x40020008002000c0030010004,0x1000000200080030008004,0x1000400100080030008004,72061992621326339,72061992621342722,268451841⟩
private def litH4_1_a0_b4 : DTree 1:=some ⟨0x10008001000c003000c00400100040014003,0x8002000c002001000300100050014004,0x40000008002000800300100030010005,0x40010004002000c00200100030010005,0x100080020008003000c004,0x40010008001000c003000c004,0x40010004002000c002,72066390667853827,4398314979330,4398314979329,16385⟩
private def litH4_1_a0_b5 : DTree 1:=some ⟨0x100040020004003000c00300100040010004,0x100040020004003000c003000c0050010005,0x40020008002000c0030010004,0x1000400100080030008004000c005,0x100040020004003000c003,0x100040020008002000c003,4398583414786,72061992352907267,268451842,268451841,1⟩
private def litH4_1_a0_b6 : DTree 1:=some ⟨0x40010008001000c003000c0030014004,0x40010008001000c003000c0040010004,0x40010004002000c0020010003,0x40000008002000c0020010003,0x400100080020008003,0x40010004002000c002,4398314962946,4398046543874,16385,16385,0⟩
private def litH4_1_a0_b7 : DTree 1:=some ⟨0x40020008002000c0030010004,0x1000400100080030008004000c005,0x100040020004003000c003,0x100040020008002000c003,72057594574831618,72061992352907267,268451842,268451841,1,1,0⟩
private def litH4_1_a0_b8 : DTree 1:=some ⟨0x40010004002000c0020010003,0x4000000800200080030010003,0x400100080020008003,0x40010004002000c002,4398314962946,268468226,16385,16385,0,0,0⟩
private def litH4_1_a0_b9 : DTree 1:=some ⟨0x100040020008002000c003,0x40020008002000c003,72057594574831619,72061992352907267,16386,268451842,1,1,0,0,0⟩
private def litH4_1_a0_b10 : DTree 1:=some ⟨0x40010004002000c002,0x400000080020008003,4398314979330,4398314979329,1,16385,0,0,0,0,0⟩
private def litH4_1_a0 : DTree 2:=some ⟨litH4_1_a0_b0,litH4_1_a0_b1,litH4_1_a0_b2,litH4_1_a0_b3,litH4_1_a0_b4,litH4_1_a0_b5,litH4_1_a0_b6,litH4_1_a0_b7,litH4_1_a0_b8,litH4_1_a0_b9,litH4_1_a0_b10⟩
private def litH4_1_a1_b0 : DTree 1:=some ⟨0x3000c004001000500140040010004000c003,0x20008003000c004001000500100030010002,0x2000c0020010003001400400140040014003,0x8002000c002001000300100050010003,0x10008001000c003000c00300140040014005,0x40010008001000c003000c0030014004,0x40010008001000c003000c0040010004,0x40010004002000c0020010003,0x40000008002000c0020010003,0x400100080020008003,0x40010004002000c002⟩
private def litH4_1_a1_b1 : DTree 1:=some ⟨0x2000c0030010004001000500140040010003,0x20008002000c00300100040010005000c004,0x20008002000c003001000400100060010004,0x1000400100080030008004000c0050010004,0x1000400100080030008004000c0040014005,0x100040020004003000c0030010004,0x1000000200080030008004000c004,0x1000400100080030008004,0x1000400200040030008004,72061992621342722,4398583414786⟩
private def litH4_1_a1_b2 : DTree 1:=some ⟨0x20008003000c004001000400140050010004,0x10008001000c003000c00300140040010004,0x80020008003000c00400100050014004,0x100080020008003000c0040010005,0x40000008002000800300100030010005,0x400100080020008003000c004,0x40010008001000c003000c003,0x40010004002000c002,0x400100080020008003,4398314979329,4398314979329⟩
private def litH4_1_a1_b3 : DTree 1:=some ⟨0x20008002000c003001000400100050014004,0x1000400100080030008004000c0040014004,0x1000400100080030008004000c0040014005,0x100040020004003000c003000c005,0x100000020008002000c0030010004,0x1000400100080030008004,0x1000400100080030008004,72061992621326339,72061992621342722,268451841,16386⟩
private def litH4_1_a1_b4 : DTree 1:=some ⟨0x10008001000c003000c00300140040014005,0x40010008001000c00200100030014004,0x40010008001000c003000c0040010004,0x40010004002000c0020010003,0x4000000800200080030010003,0x400100080020008003,0x40010004002000c002,4398314962946,268468226,16385,16385⟩
private def litH4_1_a1_b5 : DTree 1:=some ⟨0x1000400200040030008004000c0050010005,0x40020008002000c0030010004,0x1000400100080030008004000c005,0x1000400200040030008004,0x100040020004003000c003,4398583414786,72057594574831619,268451842,268451841,1,1⟩
private def litH4_1_a1_b6 : DTree 1:=some ⟨0x40010008001000c003000c0030014004,0x40010004002000c0020010003,0x400000080020008003000c004,0x400100080020008003,0x40010004002000c002,4398314962946,268468226,16385,16385,0,0⟩
private def litH4_1_a1_b7 : DTree 1:=some ⟨0x40020008002000c0030010004,0x1000000200080030008004,0x1000400100080030008004,72061992621326339,72061992621342722,268451841,268451842,0,1,0,0⟩
private def litH4_1_a1_b8 : DTree 1:=some ⟨0x400100080020008003000c004,0x40010008001000c002,0x40010004002000c002,268468226,4398314979330,16384,16385,0,0,0,0⟩
private def litH4_1_a1_b9 : DTree 1:=some ⟨0x100040020004003000c003,72061992621342722,4398583414786,268451842,268435458,1,1,0,0,0,0⟩
private def litH4_1_a1_b10 : DTree 1:=some ⟨72066390667853827,4398314979330,4398314979329,1,16385,0,0,0,0,0,0⟩
private def litH4_1_a1 : DTree 2:=some ⟨litH4_1_a1_b0,litH4_1_a1_b1,litH4_1_a1_b2,litH4_1_a1_b3,litH4_1_a1_b4,litH4_1_a1_b5,litH4_1_a1_b6,litH4_1_a1_b7,litH4_1_a1_b8,litH4_1_a1_b9,litH4_1_a1_b10⟩
private def litH4_1_a2_b0 : DTree 1:=some ⟨0x1000c002001000300140040010004000c003,0x20008003000c004001000400140050010004,0x10008001000c003000c00300140040010004,0x100080020008003000c00400100050014004,0x100080020008003000c0040010004,0x40000008002000800300100030010005,0x400100080020008003000c004,0x40010008001000c003000c003,0x40010004002000c002,0x400100080020008003,4398314979329⟩
private def litH4_1_a2_b1 : DTree 1:=some ⟨0x200040030008004000c00500100040010003,0x20004003000c003000c00500100050014004,0x100000020008002000c00300100040014004,0x40020008002000c00300100040010006,0x1000400100080030008004000c005,0x100040020008002000c0030010004,0x40020008002000c003,0x1000400100080030008004,72061992352907267,72061992621326339,268451841⟩
private def litH4_1_a2_b2 : DTree 1:=some ⟨0x10008001000c002001000300140040010004,0x100080020008003000c00400100040018004,0x100080020008003000c0040010004,0x400000080020008003000c0040010005,0x400100080020008003000c004,0x40010008001000c0020010003,0x40000008002000c002,0x400100080020008003,4398314979329,4398314962946,16385⟩
private def litH4_1_a2_b3 : DTree 1:=some ⟨0x1000400200040030008004000c0050010004,0x1000400100080030008004000c0050010005,0x100040020008002000c0030010004,0x1000400100080030008004000c004,0x1000400100080030008004,0x100040020004003000c003,72061992621342722,72057594574831618,268451842,268435458,1⟩
private def litH4_1_a2_b4 : DTree 1:=some ⟨0x40010004002000c00200100030014004,0x40010008001000c00200100030014004,0x40010004002000c0020010003,0x100080020008003000c004,0x40010008001000c003,0x40010004002000c002,4398046543874,4398314979330,16384,16385,0⟩
private def litH4_1_a2_b5 : DTree 1:=some ⟨0x100040020008002000c0030010004,0x1000400100080030008004000c004,0x1000400200040030008004,0x100040020004003000c003,72061992621342722,72057594574831618,268451842,268451841,1,1,0⟩
private def litH4_1_a2_b6 : DTree 1:=some ⟨0x40010004002000c0020010003,0x100080020008003000c004,0x40010008001000c003,0x40010004002000c002,268468226,4398314979330,16384,16385,0,0,0⟩
private def litH4_1_a2_b7 : DTree 1:=some ⟨0x100040020004003000c003,0x100040020008002000c003,4398583414786,72061992352907267,268451842,268451841,1,1,0,0,0⟩
private def litH4_1_a2_b8 : DTree 1:=some ⟨0x40010004002000c002,0x400100080020008003,4398314979329,4398314979329,16385,16384,0,0,0,0,0⟩
private def litH4_1_a2_b9 : DTree 1:=some ⟨72061992352907267,72061992621326339,268435458,268451842,1,1,0,0,0,0,0⟩
private def litH4_1_a2_b10 : DTree 1:=some ⟨4398314979329,4398314979329,16385,16384,0,0,0,0,0,0,0⟩
private def litH4_1_a2 : DTree 2:=some ⟨litH4_1_a2_b0,litH4_1_a2_b1,litH4_1_a2_b2,litH4_1_a2_b3,litH4_1_a2_b4,litH4_1_a2_b5,litH4_1_a2_b6,litH4_1_a2_b7,litH4_1_a2_b8,litH4_1_a2_b9,litH4_1_a2_b10⟩
private def litH4_1_a3_b0 : DTree 1:=some ⟨0x20008003000c004001000400180040010004,0x10008001000c003000c00400100040014003,0x8002000c002001000300100050014004,0x40000008002000800300100030010005,0x40010004002000c00200100030010005,0x100080020008003000c004,0x40010008001000c003000c004,0x40010004002000c002,72066390667853827,4398314979330,4398314979329⟩
private def litH4_1_a3_b1 : DTree 1:=some ⟨0x20008002000c003001000400100060010004,0x1000400100080030008004000c0050010004,0x1000400100080030008004000c0050010005,0x100040020008002000c0030010004,0x1000000200080030008004000c004,0x1000400100080030008004,0x1000400200040030008004,72061992621342722,4398583414786,268451842,268435458⟩
private def litH4_1_a3_b2 : DTree 1:=some ⟨0x10008001000c003000c00400100040014005,0x40010008001000c003000c0040010004,0x400100080020008003000c0040010004,0x40010008001000c0020010003,0x40010004002000c0020010003,0x400100080020008003,0x40010008001000c002,4398314962946,4398046543874,16385,16385⟩
private def litH4_1_a3_b3 : DTree 1:=some ⟨0x100040020004003000c003000c0050010005,0x40020008002000c0030010004,0x1000400100080030008004000c005,0x100040020004003000c003,0x100040020008002000c003,4398583414786,72061992352907267,268451842,268451841,1,1⟩
private def litH4_1_a3_b4 : DTree 1:=some ⟨0x400100080020008003000c0040010004,0x40010008001000c0020010003,0x40010004002000c0020010003,0x400100080020008003,0x40010008001000c002,4398314962946,4398046543874,16385,16385,0,0⟩
private def litH4_1_a3_b5 : DTree 1:=some ⟨0x100000020008002000c0030010004,0x1000400100080030008004,0x1000400200040030008004,72061992621326339,4398583414786,268451842,16386,1,1,0,0⟩
private def litH4_1_a3_b6 : DTree 1:=some ⟨0x100080020008003000c004,0x40010008001000c003,0x40010004002000c002,4398046543874,268468226,16385,16385,0,0,0,0⟩
private def litH4_1_a3_b7 : DTree 1:=some ⟨0x100040020004003000c003,72061992621342722,72057594574831618,268451842,268451841,1,1,0,0,0,0⟩
private def litH4_1_a3_b8 : DTree 1:=some ⟨0x400000080020008003,268468226,4398314979330,16384,16385,0,0,0,0,0,0⟩
private def litH4_1_a3_b9 : DTree 1:=some ⟨72061992621326339,268435458,268451842,1,0,0,0,0,0,0,0⟩
private def litH4_1_a3_b10 : DTree 1:=some ⟨4398314979330,1,16385,0,0,0,0,0,0,0,0⟩
private def litH4_1_a3 : DTree 2:=some ⟨litH4_1_a3_b0,litH4_1_a3_b1,litH4_1_a3_b2,litH4_1_a3_b3,litH4_1_a3_b4,litH4_1_a3_b5,litH4_1_a3_b6,litH4_1_a3_b7,litH4_1_a3_b8,litH4_1_a3_b9,litH4_1_a3_b10⟩
private def litH4_1_a4_b0 : DTree 1:=some ⟨0x10008001000c003000c00300140040010004,0x80020008003000c00400100050014004,0x100080020008003000c0040010005,0x40000008002000c00200100030010005,0x400100080020008003000c004,0x40010008001000c003000c003,0x40010004002000c002,0x400100080020008003,4398314979329,4398314979329,16385⟩
private def litH4_1_a4_b1 : DTree 1:=some ⟨0x100040020004003000c003000c0050010004,0x1000400200040030008004000c0050010005,0x40020008002000c0030010004,0x1000400100080030008004000c005,0x1000400200040030008004,0x100040020004003000c003,4398583414786,72057594574831619,268451842,268451841,1⟩
private def litH4_1_a4_b2 : DTree 1:=some ⟨0x40010008001000c00200100030014004,0x40010008001000c003000c0030014004,0x40010004002000c0020010003,0x400000080020008003000c004,0x40010008001000c003,0x40010004002000c002,4398046543874,268468226,16385,16385,0⟩
private def litH4_1_a4_b3 : DTree 1:=some ⟨0x40020008002000c0030010004,0x1000400100080030008004000c005,0x100040020004003000c003,0x100040020008002000c003,4398583414786,72061992352907267,268451842,268451841,1,1,0⟩
private def litH4_1_a4_b4 : DTree 1:=some ⟨0x40010004002000c0020010003,0x100080020008003000c004,0x40010008001000c003,0x40010004002000c002,4398046543874,268468226,16385,16385,0,0,0⟩
private def litH4_1_a4_b5 : DTree 1:=some ⟨0x100040020004003000c003,0x100040020008002000c003,72057594574831618,72061992352907267,268451842,268451841,1,1,0,0,0⟩
private def litH4_1_a4_b6 : DTree 1:=some ⟨0x40010004002000c002,72066390667853827,4398314979330,4398314979329,16385,16384,0,0,0,0,0⟩
private def litH4_1_a4_b7 : DTree 1:=some ⟨72061992352907267,72061992621326339,268435458,268451842,1,0,0,0,0,0,0⟩
private def litH4_1_a4_b8 : DTree 1:=some ⟨4398314979330,4398314979329,16385,16384,0,0,0,0,0,0,0⟩
private def litH4_1_a4_b9 : DTree 1:=some ⟨268451842,268451841,1,1,0,0,0,0,0,0,0⟩
private def litH4_1_a4_b10 : DTree 1:=some ⟨16385,16384,0,0,0,0,0,0,0,0,0⟩
private def litH4_1_a4 : DTree 2:=some ⟨litH4_1_a4_b0,litH4_1_a4_b1,litH4_1_a4_b2,litH4_1_a4_b3,litH4_1_a4_b4,litH4_1_a4_b5,litH4_1_a4_b6,litH4_1_a4_b7,litH4_1_a4_b8,litH4_1_a4_b9,litH4_1_a4_b10⟩
private def litH4_1_a5_b0 : DTree 1:=some ⟨0x10008001000c003000c00400100040014005,0x40010008001000c003000c0040010004,0x400100080020008003000c0040010004,0x40010008001000c0020010003,0x40010004002000c0020010003,0x400100080020008003,0x40010008001000c002,4398314962946,4398046543874,16385,16385⟩
private def litH4_1_a5_b1 : DTree 1:=some ⟨0x100040020004003000c003000c0050010005,0x40020008002000c0030010004,0x1000400100080030008004000c005,0x100040020004003000c003,0x100040020008002000c003,4398583414786,72061992352907267,268451842,268451841,1,1⟩
private def litH4_1_a5_b2 : DTree 1:=some ⟨0x400100080020008003000c0040010004,0x40010008001000c0020010003,0x40010004002000c0020010003,0x400100080020008003,0x40010008001000c002,4398314962946,4398046543874,16385,16385,0,0⟩
private def litH4_1_a5_b3 : DTree 1:=some ⟨0x100000020008002000c0030010004,0x1000400100080030008004,0x1000400200040030008004,72061992621326339,4398583414786,268451842,16386,1,1,0,0⟩
private def litH4_1_a5_b4 : DTree 1:=some ⟨0x100080020008003000c004,0x40010008001000c003,0x40010004002000c002,4398046543874,268468226,16385,16385,0,0,0,0⟩
private def litH4_1_a5_b5 : DTree 1:=some ⟨0x100040020004003000c003,72061992621342722,72057594574831618,268451842,268451841,1,1,0,0,0,0⟩
private def litH4_1_a5_b6 : DTree 1:=some ⟨0x400000080020008003,268468226,4398314979330,16384,16385,0,0,0,0,0,0⟩
private def litH4_1_a5_b7 : DTree 1:=some ⟨72061992621326339,268435458,268451842,1,0,0,0,0,0,0,0⟩
private def litH4_1_a5_b8 : DTree 1:=some ⟨4398314979330,1,16385,0,0,0,0,0,0,0,0⟩
private def litH4_1_a5_b9 : DTree 1:=some ⟨268451842,0,1,0,0,0,0,0,0,0,0⟩
private def litH4_1_a5_b10 : DTree 1:=some ⟨16385,0,0,0,0,0,0,0,0,0,0⟩
private def litH4_1_a5 : DTree 2:=some ⟨litH4_1_a5_b0,litH4_1_a5_b1,litH4_1_a5_b2,litH4_1_a5_b3,litH4_1_a5_b4,litH4_1_a5_b5,litH4_1_a5_b6,litH4_1_a5_b7,litH4_1_a5_b8,litH4_1_a5_b9,litH4_1_a5_b10⟩
private def litH4_1_a6_b0 : DTree 1:=some ⟨0x40010008001000c00200100030014004,0x40010008001000c003000c0030014004,0x40010004002000c0020010003,0x100080020008003000c004,0x40010008001000c003,0x40010004002000c002,4398046543874,268468226,16385,16385,0⟩
private def litH4_1_a6_b1 : DTree 1:=some ⟨0x40020008002000c0030010004,0x1000400100080030008004000c005,0x1000400200040030008004,0x100040020004003000c003,4398583414786,72057594574831619,268451842,268451841,1,1,0⟩
private def litH4_1_a6_b2 : DTree 1:=some ⟨0x40010004002000c0020010003,0x100080020008003000c004,0x40010008001000c003,0x40010004002000c002,4398046543874,268468226,16385,16385,0,0,0⟩
private def litH4_1_a6_b3 : DTree 1:=some ⟨0x100040020004003000c003,0x100040020008002000c003,72057594574831618,72061992352907267,268451842,268451841,1,1,0,0,0⟩
private def litH4_1_a6_b4 : DTree 1:=some ⟨0x40010004002000c002,72066390667853827,4398314979330,4398314979329,16385,16384,0,0,0,0,0⟩
private def litH4_1_a6_b5 : DTree 1:=some ⟨72061992352907267,72061992621326339,268435458,268451842,1,0,0,0,0,0,0⟩
private def litH4_1_a6_b6 : DTree 1:=some ⟨4398314979330,4398314979329,16385,16384,0,0,0,0,0,0,0⟩
private def litH4_1_a6_b7 : DTree 1:=some ⟨268451842,268451841,1,1,0,0,0,0,0,0,0⟩
private def litH4_1_a6_b8 : DTree 1:=some ⟨16385,16384,0,0,0,0,0,0,0,0,0⟩
private def litH4_1_a6_b9 : DTree 1:=some ⟨1,1,0,0,0,0,0,0,0,0,0⟩
private def litH4_1_a6 : DTree 2:=some ⟨litH4_1_a6_b0,litH4_1_a6_b1,litH4_1_a6_b2,litH4_1_a6_b3,litH4_1_a6_b4,litH4_1_a6_b5,litH4_1_a6_b6,litH4_1_a6_b7,litH4_1_a6_b8,litH4_1_a6_b9,none⟩
private def litH4_1_a7_b0 : DTree 1:=some ⟨0x40010004002000c00200100030014004,0x40000008002000c0020010003,0x400100080020008003000c004,0x40010008001000c002,0x40010004002000c002,268468226,4398314979330,16384,16385,0,0⟩
private def litH4_1_a7_b1 : DTree 1:=some ⟨0x100040020008002000c0030010004,0x40020008002000c003,0x1000000200080030008004,72061992352907267,72061992621326339,268435458,268451842,1,0,0,0⟩
private def litH4_1_a7_b2 : DTree 1:=some ⟨0x40010008001000c003000c004,0x40010004002000c002,72066390667853827,4398314979330,4398314979329,1,16385,0,0,0,0⟩
private def litH4_1_a7_b3 : DTree 1:=some ⟨0x1000400100080030008004,72061992621326339,72061992621342722,268451841,16386,1,1,0,0,0,0⟩
private def litH4_1_a7_b4 : DTree 1:=some ⟨0x400100080020008003,4398314979329,4398314979329,16385,1,0,0,0,0,0,0⟩
private def litH4_1_a7_b5 : DTree 1:=some ⟨72061992352907267,268451842,268451841,1,1,0,0,0,0,0,0⟩
private def litH4_1_a7_b6 : DTree 1:=some ⟨4398314962946,16385,1,0,0,0,0,0,0,0,0⟩
private def litH4_1_a7_b7 : DTree 1:=some ⟨268451842,1,1,0,0,0,0,0,0,0,0⟩
private def litH4_1_a7_b8 : DTree 1:=some ⟨16384,0,0,0,0,0,0,0,0,0,0⟩
private def litH4_1_a7_b9 : DTree 1:=some ⟨1,0,0,0,0,0,0,0,0,0,0⟩
private def litH4_1_a7 : DTree 2:=some ⟨litH4_1_a7_b0,litH4_1_a7_b1,litH4_1_a7_b2,litH4_1_a7_b3,litH4_1_a7_b4,litH4_1_a7_b5,litH4_1_a7_b6,litH4_1_a7_b7,litH4_1_a7_b8,litH4_1_a7_b9,none⟩
private def litH4_1_a8_b0 : DTree 1:=some ⟨0x100080020008003000c004,0x40010008001000c003000c004,0x40010004002000c002,72066390667853827,4398314979330,4398314979329,16385,16384,0,0,0⟩
private def litH4_1_a8_b1 : DTree 1:=some ⟨0x1000400100080030008004,0x1000400200040030008004,72061992621342722,4398583414786,268451842,268435458,1,1,0,0,0⟩
private def litH4_1_a8_b2 : DTree 1:=some ⟨72066390667853827,0x40010008001000c003,4398314962946,4398314962946,16385,16385,0,0,0,0,0⟩
private def litH4_1_a8_b3 : DTree 1:=some ⟨4398583414786,72061992352907267,268451842,268451841,1,1,0,0,0,0,0⟩
private def litH4_1_a8_b4 : DTree 1:=some ⟨4398314979329,4398314962946,16385,16385,0,0,0,0,0,0,0⟩
private def litH4_1_a8_b5 : DTree 1:=some ⟨268451841,16386,1,1,0,0,0,0,0,0,0⟩
private def litH4_1_a8_b6 : DTree 1:=some ⟨16385,16385,0,0,0,0,0,0,0,0,0⟩
private def litH4_1_a8_b7 : DTree 1:=some ⟨1,0,0,0,0,0,0,0,0,0,0⟩
private def litH4_1_a8 : DTree 2:=some ⟨litH4_1_a8_b0,litH4_1_a8_b1,litH4_1_a8_b2,litH4_1_a8_b3,litH4_1_a8_b4,litH4_1_a8_b5,litH4_1_a8_b6,litH4_1_a8_b7,none,none,none⟩
private def litH4_1_a9_b0 : DTree 1:=some ⟨0x400100080020008003000c004,0x40010004002000c002,72066390667853827,4398314979330,4398314979329,1,16385,0,0,0,0⟩
private def litH4_1_a9_b1 : DTree 1:=some ⟨0x1000400100080030008004,72061992621326339,72061992621342722,268451841,16386,1,1,0,0,0,0⟩
private def litH4_1_a9_b2 : DTree 1:=some ⟨0x400100080020008003,4398314979329,4398314979329,16385,16384,0,0,0,0,0,0⟩
private def litH4_1_a9_b3 : DTree 1:=some ⟨72061992352907267,268451842,268451841,1,1,0,0,0,0,0,0⟩
private def litH4_1_a9_b4 : DTree 1:=some ⟨4398314979329,16385,1,0,0,0,0,0,0,0,0⟩
private def litH4_1_a9_b5 : DTree 1:=some ⟨268451842,1,1,0,0,0,0,0,0,0,0⟩
private def litH4_1_a9_b6 : DTree 1:=some ⟨16384,0,0,0,0,0,0,0,0,0,0⟩
private def litH4_1_a9_b7 : DTree 1:=some ⟨1,0,0,0,0,0,0,0,0,0,0⟩
private def litH4_1_a9 : DTree 2:=some ⟨litH4_1_a9_b0,litH4_1_a9_b1,litH4_1_a9_b2,litH4_1_a9_b3,litH4_1_a9_b4,litH4_1_a9_b5,litH4_1_a9_b6,litH4_1_a9_b7,none,none,none⟩
private def litH4_1_a10_b0 : DTree 1:=some ⟨0x400100080020008003,0x40010008001000c002,4398314962946,4398046543874,16385,16385,0,0,0,0,0⟩
private def litH4_1_a10_b1 : DTree 1:=some ⟨4398583414786,72057594574831619,268451842,268451841,1,1,0,0,0,0,0⟩
private def litH4_1_a10_b2 : DTree 1:=some ⟨4398314962946,4398046543874,16385,16385,0,0,0,0,0,0,0⟩
private def litH4_1_a10_b3 : DTree 1:=some ⟨268451841,268451842,0,1,0,0,0,0,0,0,0⟩
private def litH4_1_a10_b4 : DTree 1:=some ⟨16385,16385,0,0,0,0,0,0,0,0,0⟩
private def litH4_1_a10_b5 : DTree 1:=some ⟨1,0,0,0,0,0,0,0,0,0,0⟩
private def litH4_1_a10 : DTree 2:=some ⟨litH4_1_a10_b0,litH4_1_a10_b1,litH4_1_a10_b2,litH4_1_a10_b3,litH4_1_a10_b4,litH4_1_a10_b5,none,none,none,none,none⟩
def litH4_1 : DTree 3:=some ⟨litH4_1_a0,litH4_1_a1,litH4_1_a2,litH4_1_a3,litH4_1_a4,litH4_1_a5,litH4_1_a6,litH4_1_a7,litH4_1_a8,litH4_1_a9,litH4_1_a10⟩
end A156.RootProj
end
section
namespace A156.RootProj
theorem hist4_zero_eq : hist4 0=litH4_0 :=
 beqTree_eq 3 (hist4 0) litH4_0 (by decide +kernel)
end A156.RootProj
end
section
namespace A156.RootProj
theorem hist4_one_eq : hist4 1=litH4_1 :=
 beqTree_eq 3 (hist4 1) litH4_1 (by decide +kernel)
end A156.RootProj
end
section
namespace A156.RootProj
theorem evalGuardLit_eq : evalGuardFrom4 litH4_0 litH4_1=[0,25,40,42,69]:=by
 decide +kernel
theorem evalGuardBounds_eq : evalGuardBounds=[0,25,40,42,69]:=by
 unfold evalGuardBounds
 rw [hist4_zero_eq,hist4_one_eq]
 exact evalGuardLit_eq
end A156.RootProj
end
section
namespace A156.Root17.Hist1D
open A156.GuardedRoots
def hist1DPack (ws : List (List Nat)) (d : Nat) : Nat :=
 ws.foldl (fun acc w=>acc + powB (w.getD d 0)) 0
def hist1DTripleFast (ws : List (List Nat)) : Nat × Nat × Nat :=
 ws.foldl (fun (a3,a4,a5) w =>
  match w with
  | [_,_,_,x3,x4,x5]=>(a3 + powB x3,a4 + powB x4,a5 + powB x5)
  | _=>(a3,a4,a5)) (0,0,0)
def litHist1D (g : Fin 2) (d : Nat) : Nat :=
 if g.val=0 then
  if d=3 then 0x5e02240e204941b608f83130f444d217cc725
  else if d=4 then 0x5c02340da04bc1bd090c3050f744e81710730
  else 0x6102340d404cc1ae08f43110f584f3172072e
 else
  if d=3 then 0x56024c0c104f41ae095c3000f3c4e918546f7
  else if d=4 then 0x5802500cf04d419e09742f60fbc4e118106fb
  else 0x5502680d5051019c09183070f904d01810707
theorem hist1DTriple_g0_verified :
  hist1DTripleFast (fastBook 0)=(litHist1D 0 3,litHist1D 0 4,litHist1D 0 5):=by
 decide +kernel
end A156.Root17.Hist1D
end
section
namespace A156.Root17.Hist1D
open A156.GuardedRoots
theorem hist1DTriple_g1_verified :
  hist1DTripleFast (fastBook 1)=(litHist1D 1 3,litHist1D 1 4,litHist1D 1 5):=by
 decide +kernel
end A156.Root17.Hist1D
end
section
namespace A156.Sampling
structure Enumeration (α : Type) (n : Nat) where
 read : Fin n→ α
 write : α → Fin n
 read_write : ∀ x,read (write x)=x
 write_read : ∀ x,write (read x)=x
def base (n : Nat) : Enumeration (Fin n) n:=⟨id,id,fun _=>rfl,fun _=>rfl⟩
def together {α β : Type} {n m : Nat} (s : Enumeration α n) (t : Enumeration β m) :
    Enumeration (α × β) (n*m) where
  read x:=(s.read (splitPair x).1,t.read (splitPair x).2)
  write x:=packPair (s.write x.1,t.write x.2)
  read_write x:=by
    simp only [split_pack,s.read_write,t.read_write]
  write_read x:=by
    simp only [s.write_read,t.write_read]
    exact pack_split x
def allIndices (p : Position) : Enumeration (Local p × Fin (count p)) (total p) :=
 together (together (base _) (together (base _) (together (base _)
  (together (base _) (base _))))) (base _)
def visit (target : Target) (p : Position) (i : Fin (total p)) : Answer :=
 localAnswer target p ((allIndices p).read i)
theorem exact_position (keep : Mask) (target : Target) (p : Position) :
   (∀ i j,visit target p i=visit target p j→ i=j) ∧
   (∀ a,(Pass keep target a∧(readDraw a).pos=p) ↔
     keep p ∧ ∃ i : Fin (total p),visit target p i=a):=by
 let e:=allIndices p
 constructor
 · intro i j h
   have hi : e.read i=e.read j:=localAnswer_inj target p _ _ h
   rw [← e.write_read i,hi,e.write_read]
 · intro a
   rw [at_position]
   constructor
   · rintro ⟨m,x,rfl⟩
     refine ⟨m,e.write x,?_⟩
     change localAnswer target p (e.read (e.write x))=_
     rw [e.read_write]
   · rintro ⟨m,i,rfl⟩
     exact ⟨m,e.read i,rfl⟩
def eligible (n00 n01 n10 n11 : Nat):=n00*25+n01*30+n10*30+n11*36
def unitMass:=16 * (Digest.K*Digest.J) * 2^44 * 8112 * 52^12 * 178
end A156.Sampling
namespace A156.Sampling
open A156.Digest
theorem decoder_cut (z : Answer) (t : Fin T) :
   let a:=fields z.toNat
   Cut t a ↔ a.v.f₁ < Q₁*B₁ ∧ a.v.f₂ < Q₂*B₂ ∧ a.v.f₃ < Q₃*B₃ ∧
     gate a.v < K*T∧gate a.v % T=t.val:=by
 dsimp only [Cut]
 obtain ⟨_,h1,h2,h3⟩:=field_bounds z
 rw [Nat.div_lt_iff_lt_mul (by decide : 0 < B₁),
   Nat.div_lt_iff_lt_mul (by decide : 0 < B₂),
   Nat.div_lt_iff_lt_mul (by decide : 0 < B₃)]
 simp only [h1,h2,h3,true_and]
theorem sum_position (ps : List Position) :
  (ps.map total).sum=(ps.map slots).sum * unitMass:=by
 induction ps with
 | nil=>simp
 | cons p ps ih =>
  simp only [List.map_cons,List.sum_cons,ih,Nat.add_mul]
  rw [position_mass]
  rfl
end A156.Sampling
end
section
namespace A156.MatchCheck
def S : Nat:=2 ^ 160
def D : Nat:=4096
def expU (x : Nat) : Nat→ Nat→ Nat→ Nat
 | 0,_,t=>2 * t
 | f + 1,j,t=>t + expU x f (j + 1) (t * x / (S * (j + 1)) + 1)
def phiU (mn zn g : Nat) : Nat→ Nat→ Nat→ Nat→ Nat
 | 0,_,a,y=>2 * (a * expU y g 0 S / S + 1)
 | f + 1,k,a,y=>(a * expU y g 0 S / S + 1) +
   phiU mn zn g f (k + 1) (a * mn / (D * (k + 1)) + 1) (y * zn / D + 1)
def powU : Nat→ Nat→ Nat
 | 0,x=>x
 | b + 1,x=>powU b (x * x / S + 1)
def exL (ln : Nat) : Nat→ Nat→ Nat→ Nat
 | 0,_,t=>t
 | f + 1,j,t=>t + exL ln f (j + 1) (t * ln / (D * (j + 1)))
def check (b n T mn zn f e : Nat) : Bool :=
 let L:=exL (2 ^ b * mn) n 0 S
 Nat.ble (powU b (phiU mn zn f f 0 S (S * mn / D + 1)) * S * D ^ T * 2 ^ (e + 10))
  (1023 * zn ^ T * (L * L)) && Nat.ble 1 L && Nat.ble 1 zn && Nat.ble zn D &&
  Nat.ble (2 * mn) ((f + 1) * D)
theorem one {mn zn g t k a y amount cost : Nat}
    (term : a * expU y g 0 S / S + 1=amount)
    (tail : phiU mn zn g t (k+1) (a*mn / (D*(k+1))+1) (y*zn / D+1)=cost) :
    phiU mn zn g (t+1) k a y=amount + cost:=by
  rw [phiU,term,tail]
theorem close {b n T mn zn f e p : Nat}
    (phi : phiU mn zn f f 0 S (S * mn / D + 1)=p)
    (ok : (let L := exL (2 ^ b * mn) n 0 S
           Nat.ble (powU b p * S * D ^ T * 2 ^ (e + 10)) (1023 * zn ^ T * (L * L)) &&
             Nat.ble 1 L && Nat.ble 1 zn && Nat.ble zn D && Nat.ble (2 * mn) ((f + 1) * D))=true) :
    check b n T mn zn f e=true:=by
  unfold check
  rw [phi]
  exact ok
end A156.MatchCheck
end


namespace A156.MatchCheck
section
set_option autoImplicit false
set_option maxHeartbeats 600000
/-- Once an upper Taylor coefficient is one and the ratio is below one, the
    remaining coefficients all round to one, including the doubled last term. -/
private theorem expU_unit (x : Nat) (f j : Nat) (h : x < S * (j+1)) :
    expU x f j 1 = f + 2 := by
  induction f generalizing j with
  | zero => rfl
  | succ f ih =>
    rw [expU, Nat.one_mul, Nat.div_eq_of_lt h, Nat.zero_add,
        ih (j+1) (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left S (Nat.le_succ _)))]
    omega

noncomputable def expFast (x f : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun _ t => Nat.mul 2 t)
    (fun i r j t =>
      cond (Nat.beq t 1 && Nat.blt x (Nat.mul S (Nat.succ j)))
        (Nat.add i 3)
        (Nat.add t (r (Nat.succ j)
          (Nat.succ (Nat.div (Nat.mul t x) (Nat.mul S (Nat.succ j))))))) f

theorem expFast_eq (x f j t : Nat) : expFast x f j t = expU x f j t := by
  induction f generalizing j t with
  | zero => rfl
  | succ f ih =>
    change cond (Nat.beq t 1 && Nat.blt x (S * (j+1))) (f+3)
      (t + expFast x f (j+1) (t*x/(S*(j+1))+1)) = _
    cases h : (Nat.beq t 1 && Nat.blt x (S * (j+1))) with
    | true =>
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
      rw [h.1, expU_unit x _ _ h.2]
      rfl
    | false =>
      rw [expU, ih]
      rfl

noncomputable def phiFast (mn zn g f : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat)
    (fun _ a y => Nat.mul 2 (Nat.succ (Nat.div (Nat.mul a (expFast y g 0 S)) S)))
    (fun _ r k a y =>
      Nat.add (Nat.succ (Nat.div (Nat.mul a (expFast y g 0 S)) S))
        (r (Nat.succ k)
          (Nat.succ (Nat.div (Nat.mul a mn) (Nat.mul D (Nat.succ k))))
          (Nat.succ (Nat.div (Nat.mul y zn) D)))) f
theorem phiFast_eq (mn zn g f k a y : Nat) : phiFast mn zn g f k a y = phiU mn zn g f k a y := by
  induction f generalizing k a y with
  | zero =>
    change 2 * (a * expFast y g 0 S / S + 1) = _
    rw [expFast_eq]
    rfl
  | succ f ih =>
    change a * expFast y g 0 S / S + 1 +
      phiFast mn zn g f (k+1) (a*mn/(D*(k+1))+1) (y*zn/D+1) = _
    rw [expFast_eq, ih]
    rfl

noncomputable def checkFast (b n T mn zn f e : Nat) : Bool :=
 let L:=exL (2 ^ b * mn) n 0 S
 Nat.ble (powU b (phiFast mn zn f f 0 S (S * mn / D + 1)) * S * D ^ T * 2 ^ (e + 10))
  (1023 * zn ^ T * (L * L)) && Nat.ble 1 L && Nat.ble 1 zn && Nat.ble zn D &&
  Nat.ble (2 * mn) ((f + 1) * D)
theorem checkFast_eq (b n T mn zn f e : Nat) : checkFast b n T mn zn f e = check b n T mn zn f e := by
  unfold checkFast check
  rw [phiFast_eq]
end
end A156.MatchCheck

