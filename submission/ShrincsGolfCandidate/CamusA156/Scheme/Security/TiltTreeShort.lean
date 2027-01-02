-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.VirtualMatcher
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TiltLower
import ShrincsGolfCandidate.CamusA156.Scheme.Security.VirtualPushforward
import ShrincsGolfCandidate.CamusA156.Scheme.Security.StoppedPrefix
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 1000000
section
set_option Elab.async false
namespace A156.Tilt
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open Shp
theorem j0 : rtU 0x1000031af0c2a227b 0x1000031af0c2a2293 (J 0) (full 200 v7) (full 200 v7)=true:=by decide +kernel
theorem j1 : rtU 0x1000031af0c2a227b 0x1000031af0c2a2293 (J 1) (full 200 v14) (full 200 v20)=true:=by decide +kernel
theorem j2 : rtU 0x1000031af0c2a227b 0x1000031af0c2a2293 (J 2) (full 200 v26) (full 200 v26)=true:=by decide +kernel
end A156.Tilt
end
section
set_option Elab.async false
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Sampling A156.Window
open ShrincsGolfCandidate.Match
open ShrincsGolfCandidate.Match.Caps
theorem top_s3_0 : jt (1/2^126) 16 2574 1 ≤ 1/2^140 :=
 jt_le _ (by positivity) le_rfl 16 2574 1 140 (by decide) (by decide)
   (Caps.ckRoot_sound 16 2574 0xf623dfc89656ff05 140 (by decide +kernel))
   (Caps.ckRoot_sound 16 2572 0xf625cc133857a3a1 100 (by decide +kernel))
theorem top_s3_1 : jt (1/2^126) 6 492 2574 ≤ 1/2^140 :=
 jt_le _ (by positivity) le_rfl 6 492 2574 140 (by decide) (by decide)
   (Num.check_sound 6 492 2573 70832 3605 63 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_1))
   (Num.check_sound 6 490 2573 70832 3605 63 100 (checker _ _ _ _ _ _ _ MatchCheck.s3_1_two))
theorem top_s3_2 : jt (1/2^126) 5 200 492 ≤ 1/2^140 :=
 jt_le _ (by positivity) le_rfl 5 200 492 140 (by decide) (by decide)
   (Num.check_sound 5 200 491 59083 3320 57 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_2))
   (Num.check_sound 5 198 491 59083 3320 57 100 (checker _ _ _ _ _ _ _ MatchCheck.s3_2_two))
theorem top_s3_3 : jt (1/2^126) 3 105 200 ≤ 1/2^140 :=
 jt_le _ (by positivity) le_rfl 3 105 200 140 (by decide) (by decide)
   (Num.check_sound 3 105 199 119467 3558 88 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_3))
   (Num.check_sound 3 103 199 119467 3558 88 100 (checker _ _ _ _ _ _ _ MatchCheck.s3_3_two))
theorem top_s3_4 : jt (1/2^126) 3 95 105 ≤ 1/2^140 :=
 jt_le _ (by positivity) le_rfl 3 95 105 140 (by decide) (by decide)
   (Num.check_sound 3 95 104 105033 3433 81 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_4))
   (Num.check_sound 3 93 104 105033 3433 81 100 (checker _ _ _ _ _ _ _ MatchCheck.s3_4_two))
theorem top_s3_5 : jt (1/2^126) 3 94 95 ≤ 1/2^140 :=
 jt_le _ (by positivity) le_rfl 3 94 95 140 (by decide) (by decide)
   (Num.check_sound 3 94 94 103552 3416 80 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_5))
   (Num.check_sound 3 92 94 103552 3416 80 100 (checker _ _ _ _ _ _ _ MatchCheck.s3_5_two))
theorem top_s3_6 : jt (1/2^126) 3 94 94 ≤ 1/2^140 :=
 jt_le _ (by positivity) le_rfl 3 94 94 140 (by decide) (by decide)
   (Num.check_sound 3 94 93 103552 3416 80 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_6))
   (Num.check_sound 3 92 93 103552 3416 80 100 (checker _ _ _ _ _ _ _ MatchCheck.s3_6_two))
theorem top_s3_z94 : jt (1/2^126) 0 11 94 ≤ 1/2^200 :=
 jt_zero _ (by positivity) le_rfl 11 94 (by decide) (by decide) (by decide) (by decide)
theorem top_price : errF (1/2^126) (shape (Frozen.htShape 3)) ≤ 0x66000000000000067 / 2^200:=by
 rw [exact_3]
 exact errF_le _ [(16,2574,1,0x1000000000000000),(6,492,2574,0x1000000000000000),(5,200,492,0x1000000000000000),(3,105,200,0x1000000000000000),(3,95,105,0x1000000000000000),(3,94,95,0x1000000000000000),(3,94,94,0x1000000000000000),(0,11,94,1)] (by
  simp only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true]
  refine ⟨(top_s3_0).trans (by norm_num),(top_s3_1).trans (by norm_num),(top_s3_2).trans (by norm_num),(top_s3_3).trans (by norm_num),(top_s3_4).trans (by norm_num),(top_s3_5).trans (by norm_num),(top_s3_6).trans (by norm_num),(top_s3_z94).trans (by norm_num)⟩) _ 0x66000000000000067 (by decide +kernel)
theorem top_full (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 3)) =>
   ¬ Fulln A (shape (Frozen.htShape 3)) o) ≤ 1/2^133 :=
 (full_fail A _ share_merkle _ price_3.1 price_3.2.1).trans (top_price.trans (by norm_num))
end A156.Virtual
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Window A156.Sampling A156.Frequency A156.Supply A156.Support
open A156.Frozen (Tr Cursor ownerShape ownerLog htShape lower)
open ShrincsGolfCandidate.Match
open scoped Classical
abbrev Oracle (t : Tr):=Shp.Orc Node Answer (shape t)
def Law (xs : List World) (t : Tr) (o : World→ Oracle t) :=
 ∀ P : Oracle t→ Prop,(mass xs (fun g=>P (o g)) : ℝ)=xs.length * pr P
def Healthy (t : Tr) (o : Oracle t):=Goodn (project 120) residue (shape t) o
def SupplyBridge (xs : List World) (t : Tr) (c : Cursor) (N : Nat) : Prop :=
 ∃ o : World→ Oracle t,Law xs t o ∧
  ∀ g ∈ xs,Healthy t (o g)→ ∀ i < N,(cursorPair c g i).isSome=true
theorem law_dyadic {xs : List World} {t : Tr} {o : World→ Oracle t}
    (uniform : Law xs t o) (P : Oracle t→ Prop) {k : Nat} (small : pr P ≤ 1/2^k) :
    2^k * mass xs (fun g=>P (o g)) ≤ xs.length:=by
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,uniform P,mul_left_comm]
  have h : (2 : ℝ)^k * pr P ≤ 1:=by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp small
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (mul_one _).le
theorem rare_bad {xs : List World} {t : Tr} {o : World→ Oracle t}
    (uniform : Law xs t o) {k : Nat} (small : fail t ≤ 1 / 2^k) :
    2^k * mass xs (fun g => ¬ Healthy t (o g)) ≤ xs.length :=
  law_dyadic uniform (fun w => ¬ Healthy t w) small
theorem rare_top {xs : List World} {o : World→ Oracle (htShape 3)}
    (uniform : Law xs (htShape 3) o) (A : Scan (project 120) residue) :
    2^133 * mass xs (fun g => ¬ Fulln A (shape (htShape 3)) (o g)) ≤ xs.length :=
  law_dyadic uniform (fun w => ¬ Fulln A (shape (htShape 3)) w) (top_full A)
theorem owner_price (p : Position) :
   fail (ownerShape (ownerLog p)) ≤ 1/2^25:=by
 have h : ownerLog p=4∨ownerLog p=5∨ownerLog p=6:=by
   unfold ownerLog Frozen.shorten
   split <;> split <;> omega
 rcases h with h|h|h
 · rw [h]; exact ideal_4.trans (by norm_num)
 · rw [h]; exact ideal_5.trans (by norm_num)
 · rw [h]; exact ideal_6.trans (by norm_num)
def need (l : Layer) : ℕ := match l.val with
  | 0=>25
  | 1=>32
  | 2=>36
  | _=>40
theorem tree_price (l : Layer) (nz : l ≠ 0) :
   fail (htShape (lower l).val) ≤ 1/2^(need l):=by
 fin_cases l
 · exact False.elim (nz rfl)
 · exact ideal_0.trans (show (1:ℝ)/2^32 ≤ 1/2^32 by norm_num)
 · exact ideal_1.trans (show (1:ℝ)/2^36 ≤ 1/2^36 by norm_num)
 · exact ideal_2.trans (show (1:ℝ)/2^40 ≤ 1/2^40 by norm_num)
def OwnerBridge (z : World) :=
 ∀ (p : Position) (tops : List Pair),
  SupplyBridge (allTables z (privQueries p 0))
   (ownerShape (ownerLog p)) (ownerInitCursor p tops) (limit 0)
def TreeBridge (z : World) :=
 ∀ (l : Layer),l ≠ 0→ ∀ (p : Position) (rs : List Node),
  SupplyBridge (allTables z (privQueries p l))
   (htShape (lower l).val) (treeInitCursor l p rs) (limit l)
theorem owner_short {z : World} (h : OwnerBridge z) (p : Position) (tops : List Pair) :
    2^25 * mass (allTables z (privQueries p 0))
      (fun g=>cursorSupply (ownerInitCursor p tops) g (limit 0) < limit 0) ≤
      (allTables z (privQueries p 0)).length:=by
  obtain ⟨o,law,ok⟩:=h p tops
  exact shortage_bound_of_goodEvent (fun _ a=>a)
    (owner_cursorSupply_depends_only_on_private p tops _) ok (rare_bad law (owner_price p))
theorem tree_short {z : World} (h : TreeBridge z) (l : Layer) (nz : l ≠ 0)
    (p : Position) (rs : List Node) :
    2^(need l) * mass (allTables z (privQueries p l))
      (fun g=>cursorSupply (treeInitCursor l p rs) g (limit l) < limit l) ≤
      (allTables z (privQueries p l)).length:=by
  obtain ⟨o,law,ok⟩:=h l nz p rs
  exact shortage_bound_of_goodEvent (fun _ a=>a)
    (tree_cursorSupply_depends_only_on_private nz p rs _) ok (rare_bad law (tree_price l nz))
theorem sameLayer (pack : Frozen.Packer) (sk : Secret) (u : Verifier)
  (z z₀ : World) (a : Leaves.Atlas) (owner : OwnerBridge z₀) (tree : TreeBridge z₀) :
  Pools.sameLayer a (Shared.worlds pack sk u z) (Physical.view (Shared.control pack) sk) :=
 shared_sameLayer_of_fullCap pack sk u z z₀ a (owner_short owner)
  (tree_short tree 1 (by decide)) (tree_short tree 2 (by decide)) (tree_short tree 3 (by decide))
end A156.Virtual
end
end

