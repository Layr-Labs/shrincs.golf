-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.Upstream.MatchBase
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
section
section ExtractedPairLaw
open Finset BigOperators
namespace ShrincsGolfCandidate.Match
def pgf (q : ℕ) (R : Type*) [Fintype R] [DecidableEq R] (n m : ℕ) : ℕ :=
 ∑ f : Fin n→ R,∑ g : Fin m→ R,q ^ cnt f g
def zz (q : ℕ) : ℕ → ℕ → ℕ → ℕ
 | 0,n,m=>q ^ (n * m)
 | b + 1,n,m => ∑ a ∈ range (n + 1),∑ i ∈ range (m + 1),
   n.choose a * m.choose i * (zz q b a i * zz q b (n - a) (m - i))
section
variable {R : Type*} [Fintype R] [DecidableEq R]
theorem pow_cnt (q : ℕ) {n m : ℕ} (f : Fin n→ R) (g : Fin m→ R) :
    q ^ cnt f g = ∏ i,∏ j,if f i=g j then q else 1:=by
  unfold cnt
  rw [← Fintype.prod_prod_type' (f := fun i j => if f i = g j then q else 1), prod_ite]
  simp
theorem sum_left (q : ℕ) {n m : ℕ} (g : Fin m→ R) :
    ∑ f : Fin n→ R,q ^ cnt f g=(∑ r,∏ j,if r=g j then q else 1) ^ n:=by
  simp only [pow_cnt]
  rw [Fintype.sum_pow (fun r => ∏ j,if r=g j then q else 1) n]
theorem sum_right (q : ℕ) {n m : ℕ} (f : Fin n→ R) :
    ∑ g : Fin m→ R,q ^ cnt f g=(∑ r,∏ i,if f i=r then q else 1) ^ m:=by
  simp only [pow_cnt]
  rw [Fintype.sum_pow (fun r => ∏ i,if f i=r then q else 1) m]
  exact sum_congr rfl fun g _=>prod_comm
theorem pgf_congr (q : ℕ) {S : Type*} [Fintype S] [DecidableEq S] (e : R ≃ S) (n m : ℕ) :
    pgf q R n m=pgf q S n m:=by
  unfold pgf
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e) _ _ fun f => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e) _ _ fun g => ?_
  simp [cnt]
theorem pgf_sum (q : ℕ) {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (n m : ℕ) :
    pgf q (A ⊕ B) n m = ∑ a ∈ range (n + 1),∑ i ∈ range (m + 1),
      n.choose a * m.choose i * (pgf q A a i * pgf q B (n - a) (m - i)):=by
  have h1 : pgf q (A ⊕ B) n m = ∑ g : Fin m→ A ⊕ B,∑ a ∈ range (n + 1),n.choose a *
      ∑ u : Fin a→ A,∑ v : Fin (n - a)→ B,
        ∏ j,((∏ i,if Sum.inl (u i)=g j then q else 1) * ∏ i,if Sum.inr (v i)=g j then q else 1):=by
    unfold pgf
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_left,Fintype.sum_sum_type,add_pow]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_pow (fun r : A => ∏ j,if Sum.inl r=g j then q else 1) a,
      Fintype.sum_pow (fun r : B => ∏ j,if Sum.inr r=g j then q else 1) (n - a),sum_mul_sum,mul_comm]
    simp only [Nat.cast_id]
    congr 1
    refine sum_congr rfl fun u _=>sum_congr rfl fun v _ => ?_
    rw [prod_mul_distrib,prod_comm,prod_comm (s:=(univ : Finset (Fin (n - a))))]
  rw [h1,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum,sum_comm]
  have h2 : ∀ u : Fin a→ A,∑ g : Fin m→ A ⊕ B,∑ v : Fin (n - a)→ B,
        ∏ j,((∏ i,if Sum.inl (u i)=g j then q else 1) * ∏ i,if Sum.inr (v i)=g j then q else 1)
      = ∑ v : Fin (n - a)→ B,∑ i ∈ range (m + 1),
        m.choose i * ((∑ g : Fin i→ A,q ^ cnt u g) * ∑ g : Fin (m - i)→ B,q ^ cnt v g):=by
    intro u
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← Fintype.sum_pow (fun r : A ⊕ B =>
      (∏ i,if Sum.inl (u i)=r then q else 1) * ∏ i,if Sum.inr (v i)=r then q else 1) m,
      Fintype.sum_sum_type]
    simp only [Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,if_false,prod_const_one,mul_one,one_mul]
    rw [add_pow]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_right,sum_right,mul_comm]; rfl
  rw [sum_congr rfl fun u _=>h2 u]
  have h3 : ∀ u : Fin a→ A,(∑ v : Fin (n - a)→ B,∑ i ∈ range (m + 1),
        m.choose i * ((∑ g : Fin i→ A,q ^ cnt u g) * ∑ g : Fin (m - i)→ B,q ^ cnt v g))
      = ∑ i ∈ range (m + 1),m.choose i * ((∑ g : Fin i→ A,q ^ cnt u g) * pgf q B (n - a) (m - i)):=by
    intro u
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum,← mul_sum]; rfl
  rw [sum_congr rfl fun u _=>h3 u,sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum,← sum_mul,mul_assoc]; rfl
theorem pgf_eq (q : ℕ) : ∀ (b n m : ℕ),pgf q (Fin (2 ^ b)) n m=zz q b n m
 | 0,n,m=>by
  have : ∀ (f : Fin n→ Fin (2 ^ 0)) (g : Fin m→ Fin (2 ^ 0)),cnt f g=n * m:=by
   intro f g
   have : ∀ x y : Fin (2 ^ 0),x=y:=fun x y=>Subsingleton.elim (α := Fin 1) x y
   unfold cnt
   rw [filter_true_of_mem fun p _=>this _ _]; simp
  simp [pgf,this,zz]
 | b + 1,n,m=>by
  have e : Fin (2 ^ (b + 1)) ≃ Fin (2 ^ b) ⊕ Fin (2 ^ b) :=
   (finCongr (by rw [pow_succ]; omega)).trans finSumFinEquiv.symm
  rw [pgf_congr q e,pgf_sum]
  simp only [pgf_eq q b,zz]
def num (R : Type*) [Fintype R] [DecidableEq R] (n m k : ℕ) : ℕ :=
 #{p : (Fin n→ R) × (Fin m→ R) | cnt p.1 p.2=k}
theorem num_le (n m k : ℕ) : num R n m k ≤ Fintype.card R ^ (n + m):=by
 refine (card_le_univ _).trans (le_of_eq ?_)
 simp [pow_add]
theorem cnt_lt {n m : ℕ} (f : Fin n→ R) (g : Fin m→ R) : cnt f g < n * m + 1 :=
  Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))
theorem pgf_num (q n m : ℕ) : pgf q R n m = ∑ k ∈ range (n * m + 1),num R n m k * q ^ k:=by
 unfold pgf num
 rw [← Fintype.sum_prod_type' (f := fun f g => q ^ cnt f g),
  ← sum_fiberwise_of_maps_to (t:=range (n * m + 1)) (g:=fun p : (Fin n→ R) × (Fin m→ R)=>cnt p.1 p.2)
   fun p _=>mem_range.2 (cnt_lt _ _)]
 refine sum_congr rfl fun k _ => ?_
 rw [sum_congr rfl (g:=fun _=>q ^ k) fun p hp=>by rw [(mem_filter.1 hp).2],sum_const,smul_eq_mul]
theorem pT_num (n m T : ℕ) :
   pT R n m T=(∑ k ∈ range T,num R n m k : ℕ) / (Fintype.card R : ℝ) ^ (n + m):=by
 unfold pT
 rw [pr_card]
 congr 1
 · norm_cast
   rw [card_eq_sum_card_fiberwise (f:=fun p : (Fin n→ R) × (Fin m→ R)=>cnt p.1 p.2) (t:=range T)
     fun p hp=>by simpa using hp]
   refine sum_congr rfl fun k hk => ?_
   unfold num
   congr 1
   ext p
   simp only [mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
   intro h; rw [h]; exact mem_range.1 hk
 · simp [pow_add]
end
end ShrincsGolfCandidate.Match
end ExtractedPairLaw
section ExtractedPairEval
open Finset BigOperators
namespace ShrincsGolfCandidate.Match.Pair
def lowD (Y h x : ℕ) : ℕ := Nat.land x (Y ^ h - 1)
def highD (s h x : ℕ) : ℕ := Nat.shiftRight x (s * h)
theorem lowD_eq {Y s : ℕ} (hs : Y=2 ^ s) (h x : ℕ) : lowD Y h x=x % Y ^ h:=by
  subst hs; rw [lowD,← pow_mul]; exact Nat.and_two_pow_sub_one_eq_mod x _
theorem highD_eq {Y s : ℕ} (hs : Y=2 ^ s) (h x : ℕ) : highD s h x=x / Y ^ h:=by
  subst hs; rw [highD,← pow_mul]; exact Nat.shiftRight_eq_div_pow x _
def red (s Y : ℕ) (φ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
 | 0,_,x => φ (x % Y)
 | f + 1,n,x=>bif Nat.ble n 1 then φ (x % Y) else
   red s Y φ f (n / 2) (lowD Y (n / 2) x) + Y ^ (n / 2) * red s Y φ f (n - n / 2) (highD s (n / 2) x)
def bld (Y : ℕ) (g : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
 | 0,_,lo=>g lo
 | f + 1,n,lo=>bif Nat.ble n 1 then g lo else
   bld Y g f (n / 2) lo + Y ^ (n / 2) * bld Y g f (n - n / 2) (lo + n / 2)
def digs (s Y : ℕ) : ℕ → ℕ → ℕ → List ℕ
 | 0,_,x=>[x % Y]
 | f + 1,n,x=>bif Nat.ble n 1 then [x % Y] else
   digs s Y f (n / 2) (lowD Y (n / 2) x) ++ digs s Y f (n - n / 2) (highD s (n / 2) x)
theorem dig_low (Y x h i : ℕ) (hi : i < h) : x % Y ^ h / Y ^ i % Y=x / Y ^ i % Y:=by
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_lt hi
 rw [show Y ^ (i + k + 1) = Y ^ i * (Y * Y ^ k) by ring, Nat.mod_mul_right_div_self,
   Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)]
theorem dig_high (Y x h i : ℕ) : x / Y ^ h / Y ^ i=x / Y ^ (h + i):=by
 rw [Nat.div_div_eq_div_mul,pow_add]
theorem red_eq {s Y : ℕ} (hs : Y=2 ^ s) (φ : ℕ → ℕ) : ∀ f n x,0 < n→ n ≤ 2 ^ f→
    red s Y φ f n x = ∑ i ∈ range n,φ (x / Y ^ i % Y) * Y ^ i
  | 0,n,x,h0,h=>by
    obtain rfl : n=1:=by simp at h; omega
    simp [red]
  | f + 1,n,x,h0,h=>by
    rw [red]
    by_cases h1 : n ≤ 1
    · obtain rfl : n = 1 := by omega
      simp [show Nat.ble 1 1=true from rfl]
    · rw [Bool.eq_false_iff.2 fun h => h1 (Nat.le_of_ble_eq_true h), cond_false, lowD_eq hs, highD_eq hs, red_eq hs φ f _ _ (by omega) (by rw [pow_succ] at h; omega),
        red_eq hs φ f _ _ (by omega) (by rw [pow_succ] at h; omega)]
      conv_rhs=>rw [show n=n / 2 + (n - n / 2) by omega,sum_range_add]
      rw [mul_sum]
      congr 1
      · exact sum_congr rfl fun i hi=>by rw [dig_low _ _ _ _ (mem_range.1 hi)]
      · exact sum_congr rfl fun i _=>by rw [dig_high,pow_add]; ring
theorem bld_eq (Y : ℕ) (g : ℕ → ℕ) : ∀ f n lo,0 < n→ n ≤ 2 ^ f→
   bld Y g f n lo = ∑ i ∈ range n,g (lo + i) * Y ^ i
 | 0,n,lo,h0,h=>by
   obtain rfl : n=1:=by simp at h; omega
   simp [bld]
 | f + 1,n,lo,h0,h=>by
   rw [bld]
   by_cases h1 : n ≤ 1
   · obtain rfl : n = 1 := by omega
     simp [show Nat.ble 1 1=true from rfl]
   · rw [Bool.eq_false_iff.2 fun h => h1 (Nat.le_of_ble_eq_true h), cond_false, bld_eq Y g f _ _ (by omega) (by rw [pow_succ] at h; omega),
       bld_eq Y g f _ _ (by omega) (by rw [pow_succ] at h; omega)]
     conv_rhs=>rw [show n=n / 2 + (n - n / 2) by omega,sum_range_add]
     rw [mul_sum]
     congr 1
     exact sum_congr rfl fun i _=>by rw [pow_add,add_assoc]; ring
theorem digs_eq {s Y : ℕ} (hs : Y=2 ^ s) : ∀ f n x,0 < n→ n ≤ 2 ^ f→
    digs s Y f n x=(List.range n).map fun i=>x / Y ^ i % Y
  | 0,n,x,h0,h=>by
    obtain rfl : n=1:=by simp at h; omega
    simp [digs]
  | f + 1,n,x,h0,h=>by
    rw [digs]
    by_cases h1 : n ≤ 1
    · obtain rfl : n = 1 := by omega
      simp [show Nat.ble 1 1=true from rfl]
    · rw [Bool.eq_false_iff.2 fun h => h1 (Nat.le_of_ble_eq_true h), cond_false, lowD_eq hs, highD_eq hs, digs_eq hs f _ _ (by omega) (by rw [pow_succ] at h; omega),
        digs_eq hs f _ _ (by omega) (by rw [pow_succ] at h; omega)]
      conv_rhs=>rw [show n=n / 2 + (n - n / 2) by omega,List.range_add,List.map_append,List.map_map]
      congr 1
      · exact List.map_congr_left fun i hi=>dig_low _ _ _ _ (List.mem_range.1 hi)
      · exact List.map_congr_left fun i _=>by simp [dig_high]
theorem sum_lt (Y : ℕ) (c : ℕ → ℕ) (hc : ∀ i,c i < Y) : ∀ L,∑ i ∈ range L,c i * Y ^ i < Y ^ L
 | 0=>by simp
 | L + 1=>by
  rw [sum_range_succ,pow_succ]
  have:=sum_lt Y c hc L
  have : (c L + 1) * Y ^ L ≤ Y * Y ^ L:=Nat.mul_le_mul_right _ (hc L)
  nlinarith
theorem dig_sum (Y : ℕ) (L : ℕ) : ∀ (c : ℕ → ℕ) (_ : ∀ i,c i < Y) (i : ℕ),i < L→
   (∑ i ∈ range L,c i * Y ^ i) / Y ^ i % Y=c i:=by
 induction L with
 | zero=>intro c _ i h; omega
 | succ L ih =>
   intro c hc i h
   have e : ∑ i ∈ range (L + 1),c i * Y ^ i=c 0 + Y * ∑ i ∈ range L,c (i + 1) * Y ^ i:=by
     rw [sum_range_succ',mul_sum,add_comm]
     congr 1
     · simp
     · exact sum_congr rfl fun i _=>by ring
   have hY : 0 < Y:=(Nat.zero_le _).trans_lt (hc 0)
   rw [e]
   cases i with
   | zero=>simp [Nat.mod_eq_of_lt (hc 0)]
   | succ i =>
     rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hY,Nat.div_eq_of_lt (hc 0),zero_add]
     exact ih (fun i=>c (i + 1)) (fun i=>hc _) i (by omega)
theorem mul_dig {S : Type*} [CommSemiring S] (N : ℕ) (s r : ℕ → S) (t : S) :
    (∑ i ∈ range N,s i * t ^ i) * (∑ i ∈ range N,r i * t ^ i)
      = ∑ k ∈ range (2 * N),(∑ i ∈ range N,∑ j ∈ range N,if i + j=k then s i * r j else 0) * t ^ k:=by
  simp_rw [sum_mul_sum,sum_mul]
  rw [sum_comm (s:=range (2 * N))]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s:=range (2 * N))]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  rw [sum_eq_single (i + j) (fun k _ hk => by rw [if_neg (Ne.symm hk), zero_mul])
    (fun h=>absurd (mem_range.2 (by omega)) h),if_pos rfl,pow_add]
  ring
section
variable (N K B s Y u : ℕ)
def inv (j : ℕ) : ℕ := u * ((N - 1).factorial / j.factorial) % B ^ K
def start : ℕ :=
 bld (Y ^ (2 * N)) (fun n=>bld Y (fun j=>B ^ (n * j) * inv N K B u n * inv N K B u j % B ^ K) 7 N 0) 7 N 0
def next (Z : ℕ) : ℕ :=
 red (s * (2 * N)) (Y ^ (2 * N)) (fun r=>red s Y (fun c=>c % B ^ K) 7 N r) 7 N (lowD (Y ^ (2 * N)) N (Z * Z))
def Holds (b Z : ℕ) : Prop := ∃ e : ℕ → ℕ → ℕ,(∀ n j,e n j < B ^ K) ∧
 (∀ n < N,∀ j < N,(e n j * n.factorial * j.factorial : ZMod (B ^ K))=zz B b n j) ∧
 Z = ∑ n ∈ range N,(∑ j ∈ range N,e n j * Y ^ j) * (Y ^ (2 * N)) ^ n
variable {N K B s Y u}
theorem inv_mul (hu : u * (N - 1).factorial % B ^ K=1) {j : ℕ} (hj : j < N) :
    (inv N K B u j : ZMod (B ^ K)) * j.factorial=1:=by
  unfold inv
  rw [ZMod.natCast_mod,← Nat.cast_mul,mul_assoc,
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega)),← ZMod.natCast_mod,hu,Nat.cast_one]
theorem start_holds (hB : 0 < B) (hN : 0 < N) (hN7 : N ≤ 2 ^ 7) (hu : u * (N - 1).factorial % B ^ K=1) :
   Holds N K B Y 0 (start N K B Y u):=by
 refine ⟨fun n j=>B ^ (n * j) * inv N K B u n * inv N K B u j % B ^ K,
   fun n j=>Nat.mod_lt _ (by positivity),fun n hn j hj => ?_,?_⟩
 · have h1:=inv_mul hu hn
   have h2:=inv_mul hu hj
   rw [ZMod.natCast_mod,zz]
   push_cast
   linear_combination (B : ZMod (B ^ K)) ^ (n * j) * (inv N K B u j * j.factorial) * h1
     + (B : ZMod (B ^ K)) ^ (n * j) * h2
 · simp only [start,bld_eq _ _ 7 N _ hN hN7,zero_add]
theorem next_holds (hs : Y=2 ^ s) (hB : 0 < B) (hN : 0 < N) (hN7 : N ≤ 2 ^ 7) (hu : u * (N - 1).factorial % B ^ K=1)
   (hY : N ^ 4 * (B ^ K * B ^ K) < Y) {b Z : ℕ} (h : Holds N K B Y b Z) :
   Holds N K B Y (b + 1) (next N K B s Y Z):=by
 obtain ⟨e,he,hz,rfl⟩:=h
 have hP : 0 < B ^ K:=by positivity
 set c : ℕ → ℕ → ℕ := fun n j => ∑ a ∈ range N, ∑ a' ∈ range N, if a + a' = n then
   (∑ i ∈ range N, ∑ i' ∈ range N, if i + i' = j then e a i * e a' i' else 0) else 0 with hc
 have hcY : ∀ n j,c n j < Y:=by
   intro n j
   refine lt_of_le_of_lt ?_ hY
   have h1 : ∀ a a', (∑ i ∈ range N, ∑ i' ∈ range N, if i + i' = j then e a i * e a' i' else 0)
       ≤ N * (N * (B ^ K * B ^ K)):=by
     intro a a'
     refine (sum_le_card_nsmul _ _ (N * (B ^ K * B ^ K)) fun i _ => ?_).trans (by simp)
     refine (sum_le_card_nsmul _ _ (B ^ K * B ^ K) fun i' _ => ?_).trans (by simp)
     split_ifs
     · exact Nat.mul_le_mul (he _ _).le (he _ _).le
     · exact Nat.zero_le _
   refine (sum_le_card_nsmul _ _ (N * (N * (N * (B ^ K * B ^ K)))) fun a _ => ?_).trans
     (le_of_eq (by simp; ring))
   refine (sum_le_card_nsmul _ _ (N * (N * (B ^ K * B ^ K))) fun a' _ => ?_).trans (by simp)
   split_ifs
   · exact h1 a a'
   · exact Nat.zero_le _
 have hsq : (∑ n ∈ range N,(∑ j ∈ range N,e n j * Y ^ j) * (Y ^ (2 * N)) ^ n)
     * (∑ n ∈ range N,(∑ j ∈ range N,e n j * Y ^ j) * (Y ^ (2 * N)) ^ n)
     = ∑ n ∈ range (2 * N),(∑ j ∈ range (2 * N),c n j * Y ^ j) * (Y ^ (2 * N)) ^ n:=by
   rw [mul_dig]
   refine sum_congr rfl fun n _ => ?_
   congr 1
   simp only [hc,sum_mul]
   rw [sum_comm (s:=range (2 * N))]
   refine sum_congr rfl fun a _ => ?_
   rw [sum_comm (s:=range (2 * N))]
   refine sum_congr rfl fun a' _ => ?_
   split_ifs
   · rw [← sum_mul,mul_dig]
   · simp
 refine ⟨fun n j=>c n j % B ^ K,fun n j=>Nat.mod_lt _ hP,fun n hn j hj => ?_,?_⟩
 ·
   have key : ∀ (m : ℕ) (_ : m < N) (F : ℕ → ℕ → ZMod (B ^ K)),
       (∑ a ∈ range N, ∑ a' ∈ range N, if a + a' = m then F a a' else 0)
         = ∑ a ∈ range (m + 1),F a (m - a):=by
     intro m hm F
     rw [← sum_subset (range_subset_range.2 (show m + 1 ≤ N by omega))]
     · refine sum_congr rfl fun a ha => ?_
       rw [mem_range] at ha
       rw [sum_eq_single (m - a) (fun k _ hk => if_neg (by omega))
         (fun h=>absurd (mem_range.2 (by omega)) h),if_pos (by omega)]
     · intro a _ ha
       rw [mem_range] at ha
       exact sum_eq_zero fun a' _ => if_neg (by omega)
   have un : ∀ m < N,IsUnit (m.factorial : ZMod (B ^ K)):=fun m hm =>
     IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (inv_mul hu hm))
   rw [ZMod.natCast_mod,hc]
   push_cast
   rw [key n hn fun a a' => ∑ i ∈ range N, ∑ i' ∈ range N, if i + i' = j then (e a i * e a' i' : ZMod (B ^ K)) else 0]
   simp only [key j hj,zz,sum_mul,Nat.cast_sum]
   refine sum_congr rfl fun a ha=>sum_congr rfl fun i hi => ?_
   rw [mem_range] at ha hi
   have h1:=hz a (by omega) i (by omega)
   have h2:=hz (n - a) (by omega) (j - i) (by omega)
   have h3 : (n.choose a * a.factorial * (n - a).factorial : ZMod (B ^ K))=n.factorial:=by
     exact_mod_cast congrArg (Nat.cast (R:=ZMod (B ^ K))) (Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ n))
   have h4 : (j.choose i * i.factorial * (j - i).factorial : ZMod (B ^ K))=j.factorial:=by
     exact_mod_cast congrArg (Nat.cast (R:=ZMod (B ^ K))) (Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ j))
   push_cast
   rw [← h1,← h2,← h3,← h4]
   ring
 · have hX : 0 < Y ^ (2 * N):=pow_pos ((Nat.zero_le _).trans_lt (hcY 0 0)) _
   unfold next
   have hs' : Y ^ (2 * N) = 2 ^ (s * (2 * N)) := by rw [hs, ← pow_mul]
   rw [red_eq hs' _ 7 N _ hN hN7, lowD_eq hs', hsq]
   refine sum_congr rfl fun n hn => ?_
   rw [mem_range] at hn
   rw [dig_low _ _ _ _ hn,dig_sum (Y ^ (2 * N)) (2 * N) (fun n => ∑ j ∈ range (2 * N),c n j * Y ^ j)
     (fun n=>sum_lt Y (c n) (hcY n) _) n (by omega),red_eq hs _ 7 N _ hN hN7]
   congr 1
   refine sum_congr rfl fun j hj => ?_
   rw [mem_range] at hj
   rw [dig_sum Y (2 * N) (c n) (hcY n) j (by omega)]
theorem Holds.read (hs : Y=2 ^ s) (hY : B ^ K ≤ Y) (hN : 0 < N) (hN7 : N ≤ 2 ^ 7) {b Z : ℕ} (h : Holds N K B Y b Z) {n j : ℕ}
    (hn : n < N) (hj : j < N) :
    ((digs (s * (2 * N)) (Y ^ (2 * N)) 7 N Z).getD n 0 / Y ^ j % Y) * n.factorial * j.factorial % B ^ K=zz B b n j % B ^ K:=by
  obtain ⟨e,he,hz,rfl⟩:=h
  have heY : ∀ n j,e n j < Y:=fun n j=>(he n j).trans_le hY
  have hY0 : 0 < Y:=(Nat.zero_le _).trans_lt (heY 0 0)
  rw [digs_eq (show Y ^ (2 * N) = 2 ^ (s * (2 * N)) by rw [hs, ← pow_mul]) 7 N _ hN hN7, List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_map, List.getElem_range,
    dig_sum (Y ^ (2 * N)) N (fun n => ∑ j ∈ range N,e n j * Y ^ j)
      (fun n=>(sum_lt Y (e n) (heY n) N).trans_le (Nat.pow_le_pow_right hY0 (by omega))) n hn,
    dig_sum Y N (e n) (heY n) j hj]
  have:=hz n hn j hj
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 (by push_cast; exact this)
theorem read_sq (hs : Y=2 ^ s) (hB : 0 < B) (hY : B ^ K ≤ Y) (hN : 0 < N) (hN7 : N ≤ 2 ^ 7) {b Z : ℕ}
    (h : Holds N K B Y b (next N K B s Y Z)) {n j : ℕ} (hn : n < N) (hj : j < N) :
    ((digs (s * (2 * N)) (Y ^ (2 * N)) 7 N (lowD (Y ^ (2 * N)) N (Z * Z))).getD n 0 / Y ^ j % Y) * n.factorial
      * j.factorial % B ^ K=zz B b n j % B ^ K:=by
  have hs' : Y ^ (2 * N) = 2 ^ (s * (2 * N)) := by rw [hs, ← pow_mul]
  have hP : 0 < B ^ K:=by positivity
  have hY0 : 0 < Y:=hP.trans_le hY
  rw [← h.read hs hY hN hN7 hn hj]
  simp only [digs_eq hs' 7 N _ hN hN7]
  rw [List.getD_eq_getElem _ _ (by simpa using hn),List.getD_eq_getElem _ _ (by simpa using hn)]
  simp only [List.getElem_map,List.getElem_range]
  have hc : ∀ r j,r / Y ^ j % Y % B ^ K < Y:=fun r j=>(Nat.mod_lt _ hP).trans_le hY
  conv_rhs =>
    rw [next, red_eq hs' _ 7 N _ hN hN7]
    simp only [red_eq hs _ 7 N _ hN hN7]
  generalize lowD (Y ^ (2 * N)) N (Z * Z)=S
  rw [dig_sum (Y ^ (2 * N)) N
      (fun n => ∑ j ∈ range N,(S / (Y ^ (2 * N)) ^ n % Y ^ (2 * N)) / Y ^ j % Y % B ^ K * Y ^ j)
      (fun n=>(sum_lt Y _ (hc _) N).trans_le (Nat.pow_le_pow_right hY0 (by omega))) n hn,
    dig_sum Y N _ (hc _) j hj]
  simp [Nat.mul_mod]
theorem dig_num {b n j k : ℕ} (hB : (2 ^ b) ^ (n + j) < B) (hk : k < K) :
    zz B b n j % B ^ K / B ^ k % B=num (Fin (2 ^ b)) n j k:=by
  have h0 : ∀ i,n * j + 1 ≤ i→ num (Fin (2 ^ b)) n j i=0:=by
    intro i hi
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun p _ h => ?_)
    have:=cnt_lt p.1 p.2
    omega
  rw [dig_low _ _ _ _ hk,← pgf_eq,pgf_num,
    sum_subset (range_subset_range.2 (show n * j + 1 ≤ n * j + 1 + K by omega)) fun i _ hi => by
      rw [h0 i (by simpa using hi),zero_mul]]
  exact dig_sum B _ _ (fun i=>(num_le n j i).trans_lt (by simpa using hB)) k (by omega)
end
def scan (B C : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
 | 0,_,_,_=>true
 | k + 1,w,acc,r=>Nat.ble ((acc + w % B) * 2 ^ 20) (r % 2 ^ 21 * C) && scan B C k (w / B) (acc + w % B) (r / 2 ^ 21)
theorem scan_sound (B C : ℕ) : ∀ k w acc r,scan B C k w acc r=true→ ∀ T < k,
  (acc + ∑ i ∈ range (T + 1),w / B ^ i % B) * 2 ^ 20 ≤ r / (2 ^ 21) ^ T % 2 ^ 21 * C
 | 0,_,_,_,_,T,hT=>by omega
 | k + 1,w,acc,r,h,T,hT=>by
  rw [scan,Bool.and_eq_true] at h
  cases T with
  | zero=>simpa using Nat.le_of_ble_eq_true h.1
  | succ T =>
   have:=scan_sound B C k _ _ _ h.2 T (by omega)
   rw [sum_range_succ']
   simp only [Nat.div_div_eq_div_mul,← pow_succ'] at this
   refine le_trans (le_of_eq ?_) this
   simp; ring
def rows (N K B Y b : ℕ) (d : List ℕ) : ℕ → List ℕ → Bool
 | _,[]=>true
 | t,r :: l=>Nat.blt t (2 * N - 1) && Nat.blt ((2 ^ b) ^ t) B &&
   scan B ((2 ^ b) ^ t) K ((d.getD ((t + 1) / 2) 0 / Y ^ (t / 2) % Y) * ((t + 1) / 2).factorial
    * (t / 2).factorial % B ^ K) 0 r && rows N K B Y b d (t + 1) l
def tabs (N K B s Y : ℕ) : ℕ → ℕ → List (List ℕ)→ Bool
 | _,_,[]=>true
 | b,Z,l :: ls=>rows N K B Y (b + 1) (digs (s * (2 * N)) (Y ^ (2 * N)) 7 N (lowD (Y ^ (2 * N)) N (Z * Z))) 0 l &&
   tabs N K B s Y (b + 1) (next N K B s Y Z) ls
def check (N K B s Y u : ℕ) (ls : List (List ℕ)) : Bool :=
 Nat.beq Y (2 ^ s) && Nat.blt 0 B && Nat.blt 0 N && Nat.ble N 128 && Nat.beq (u * (N - 1).factorial % B ^ K) 1 &&
  Nat.blt (N ^ 4 * (B ^ K * B ^ K)) Y && tabs N K B s Y 0 (start N K B Y u) ls
def ent (r T : ℕ) : ℕ := r / (2 ^ 21) ^ T % 2 ^ 21
theorem rows_sound {N K B s Y b Z : ℕ} (hs : Y=2 ^ s) (hB : 0 < B) (hY : B ^ K ≤ Y) (hN : 0 < N) (hN7 : N ≤ 2 ^ 7) (h : Holds N K B Y b (next N K B s Y Z)) :
    ∀ (l : List ℕ) (t : ℕ),rows N K B Y b (digs (s * (2 * N)) (Y ^ (2 * N)) 7 N (lowD (Y ^ (2 * N)) N (Z * Z))) t l=true→
      ∀ i (hi : i < l.length),∀ T < K,
        pT (Fin (2 ^ b)) ((t + i + 1) / 2) ((t + i) / 2) (T + 1) ≤ (ent l[i] T : ℝ) / 2 ^ 20
  | [],_,_,i,hi,_,_=>by simp at hi
  | r :: l,t,hr,i,hi,T,hT=>by
    simp only [rows,Bool.and_eq_true] at hr
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=hr
    cases i with
    | succ i =>
      have:=rows_sound hs hB hY hN hN7 h l (t + 1) h4 i (by simpa using hi) T hT
      simpa [add_assoc,add_comm 1 i] using this
    | zero =>
      have h1:=Nat.le_of_ble_eq_true h1
      have h2 : (2 ^ b) ^ t < B:=Nat.le_of_ble_eq_true h2
      have e : (t + 1) / 2 + t / 2=t:=by omega
      have s:=scan_sound _ _ _ _ _ _ h3 T hT
      rw [read_sq hs hB hY hN hN7 h (by omega) (by omega), zero_add,
        sum_congr rfl fun k hk=>dig_num (by rw [e]; exact h2) (by rw [mem_range] at hk; omega)] at s
      simp only [add_zero,List.getElem_cons_zero]
      rw [pT_num,e,div_le_div_iff₀ (by simp) (by positivity)]
      simp only [Fintype.card_fin]
      exact_mod_cast s
theorem tabs_sound {N K B s Y u : ℕ} (hs : Y=2 ^ s) (hB : 0 < B) (hN : 0 < N) (hN7 : N ≤ 2 ^ 7) (hu : u * (N - 1).factorial % B ^ K=1)
    (hY : N ^ 4 * (B ^ K * B ^ K) < Y) : ∀ (ls : List (List ℕ)) (b Z : ℕ),Holds N K B Y b Z→
      tabs N K B s Y b Z ls=true→ ∀ j (hj : j < ls.length) i (hi : i < ls[j].length),∀ T < K,
        pT (Fin (2 ^ (b + j + 1))) ((i + 1) / 2) (i / 2) (T + 1) ≤ (ent ls[j][i] T : ℝ) / 2 ^ 20
  | [],_,_,_,_,j,hj,_,_,_,_=>by simp at hj
  | l :: ls,b,Z,h,ht,j,hj,i,hi,T,hT=>by
    simp only [tabs,Bool.and_eq_true] at ht
    have hn:=next_holds hs hB hN hN7 hu hY h
    have hP : 0 < B ^ K:=by positivity
    cases j with
    | zero =>
      have hY' : B ^ K ≤ Y := by
        have : 1 * (1 * B ^ K) ≤ N ^ 4 * (B ^ K * B ^ K) :=
          Nat.mul_le_mul (Nat.pos_of_ne_zero (by positivity)) (Nat.mul_le_mul_right _ hP)
        omega
      simpa using rows_sound hs hB hY' hN hN7 hn l 0 ht.1 i hi T hT
    | succ j =>
      have:=tabs_sound hs hB hN hN7 hu hY ls (b + 1) _ hn ht.2 j (by simpa using hj) i hi T hT
      rw [show b + (j + 1) + 1=b + 1 + j + 1 by ring]
      exact this
theorem check_sound {N K B s Y u : ℕ} {ls : List (List ℕ)} (h : check N K B s Y u ls=true) (j : ℕ)
    (hj : j < ls.length) (i : ℕ) (hi : i < ls[j].length) (T : ℕ) (hT : T < K) :
    pT (Fin (2 ^ (j + 1))) ((i + 1) / 2) (i / 2) (T + 1) ≤ (ent ls[j][i] T : ℝ) / 2 ^ 20:=by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩:=h
  have hs:=Nat.eq_of_beq_eq_true h0
  have hB:=Nat.le_of_ble_eq_true h1
  have hN:=Nat.le_of_ble_eq_true h2
  have hN7:=Nat.le_of_ble_eq_true h3
  have hu:=Nat.eq_of_beq_eq_true h4
  have:=tabs_sound hs hB hN hN7 hu (Nat.le_of_ble_eq_true h5) ls 0 _ (start_holds hB hN hN7 hu) h6 j hj i hi T hT
  rw [show 0 + j + 1=j + 1 by omega] at this
  exact this
end ShrincsGolfCandidate.Match.Pair
end ExtractedPairEval
section ExtractedPairStop
open Finset BigOperators
namespace ShrincsGolfCandidate.Match.Pair
section
variable {R : Type*} [Fintype R] [DecidableEq R]
def cntP {n m : ℕ} (t : ℕ) (f : Fin n→ R) (g : Fin m→ R) : ℕ :=
  #{p : Fin n × Fin m | (p.1.1 < (t + 1) / 2∧p.2.1 < t / 2)∧f p.1=g p.2}
def used (N T : ℕ) (p : (Fin ((N + 1) / 2)→ R) × (Fin (N / 2)→ R)) : ℕ :=
 #{t ∈ range N | cntP t p.1 p.2 < T}
omit [Fintype R] in
theorem cntP_mono {n m : ℕ} {s t : ℕ} (h : s ≤ t) (f : Fin n→ R) (g : Fin m→ R) : cntP s f g ≤ cntP t f g:=by
  refine card_le_card fun p hp => ?_
  simp only [mem_filter,mem_univ,true_and] at hp ⊢
  exact ⟨⟨by omega,by omega⟩,hp.2⟩
omit [Fintype R] in
theorem cntP_eq {n m t : ℕ} (hn : (t + 1) / 2 ≤ n) (hm : t / 2 ≤ m) (f : Fin n→ R) (g : Fin m→ R) :
    cntP t f g=cnt (fun i=>f (Fin.castLE hn i)) (fun j=>g (Fin.castLE hm j)):=by
  unfold cntP cnt
  symm
  refine card_bij (fun p _=>(Fin.castLE hn p.1,Fin.castLE hm p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter,mem_univ,true_and] at hp ⊢
    exact ⟨⟨p.1.2,p.2.2⟩,hp⟩
  · intro p _ q _ h
    simpa [Prod.ext_iff,Fin.ext_iff] using h
  · intro p hp
    simp only [mem_filter,mem_univ,true_and] at hp
    exact ⟨(⟨p.1.1,hp.1.1⟩,⟨p.2.1,hp.1.2⟩),by simpa using hp.2,rfl⟩
theorem ex_pre [Nonempty R] {k n : ℕ} (h : k ≤ n) (F : (Fin k→ R)→ ℝ) :
    𝔼 f : Fin n→ R,F (fun i=>f (Fin.castLE h i)) = 𝔼 f,F f :=
  ex_pull (V:=R) id (fun r=>by simp [filter_eq']) _ (Fin.castLE_injective h) F
theorem pr_cntP [Nonempty R] {n m t T : ℕ} (hn : (t + 1) / 2 ≤ n) (hm : t / 2 ≤ m) :
    pr (fun p : (Fin n→ R) × (Fin m→ R)=>cntP t p.1 p.2 < T)=pT R ((t + 1) / 2) (t / 2) T:=by
  unfold pT pr
  rw [ex_prod,ex_prod]
  simp only [cntP_eq hn hm]
  rw [← ex_pre hn]
  refine expect_congr rfl fun f _ => ?_
  convert ex_pre hm fun g=>if cnt (fun i=>f (Fin.castLE hn i)) g < T then (1 : ℝ) else 0
theorem pT_congr {S : Type*} [Fintype S] [DecidableEq S] (h : Fintype.card R=Fintype.card S) (n m T : ℕ) :
    pT R n m T=pT S n m T:=by
  have e:=Fintype.equivOfCardEq h
  refine Eq.trans ?_ (pr_equiv ((Equiv.arrowCongr (Equiv.refl (Fin n)) e).prodCongr (Equiv.arrowCongr (Equiv.refl (Fin m)) e))
    (fun p : (Fin n→ S) × (Fin m→ S)=>cnt p.1 p.2 < T))
  exact pr_congr fun p=>by simp [cnt]
end
end ShrincsGolfCandidate.Match.Pair
end ExtractedPairStop
section ExtractedPairTab
namespace ShrincsGolfCandidate.Match.Pair
def tab2 : List ℕ := [
 0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000,
 0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000c0000,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001e000090000,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007e0003f00016800054000,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001fe000ff0007b000378000f600033000,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000ffc007fe003ff001f6800f48007020024f000858001a400,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007ff803ffc01ffe00ff3007f5003f1801e2400e160053b80162c0049e000e700,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007ffe03fff01fff80fffc07fce03fe701fdb80fd5c07c4a03be501a3280ad9402aea00bb5002328007140,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007fff83fffc1fffe0ffff07ff803ff901ffc80ffa807f6b03f9781f6740f77a073d40343b014508061680178980624c011be003b70,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000ffffc7fffe3ffff1ffff8ffffc7ffc23ffe11fff08ffe587fe003fe4c1fe900fdd107e2d03e22c1e0cc0df1d05fd8a247f50b12282bd4c0bf4602e6b007f9801ca4,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001ffffefffff7ffffbffffdffffefffed7ffef3fff79fffbcfff847ff24bff925ffa1cff8d67f8603fa141f94dcf9f8a7a029ba58ada89b0b24be411c313e618568aa173a305ef0816be403db600eaf,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001fffeeffff77fffbbfffddfffb8fffa67ffb1bffd8dffdb8ffcc07fcfdbfe7edfdbf0fe47a7e670be7445e7b3cee5066c552b149d5285706e3561df4e0a19b023b5e0b80302c2680a1f401b300070e,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007ffffbffff9ffffcffffe7ffff3fffd9fffb6fffdb7ffe93ffee9ffe90ffe9b7feeb3ff6bdff336ff4dc7f7783f963df8914fa4db7afefbb5569c1fbece09055516201800ae870340270fb8084a22c121ce059a8014d5804c7000cee00393,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000ffffe7fffcbfffcdfffe6ffff37fff2bffeb9ffeeefff627ffa2bff8d9ff984ffaf97fc353fcf5dfcebcfd94b7e4cd3e4451e96e8eda5970057b3f469675f288d5230d6d9066044dd8217f49077e901e3ec08abe029530093b8020f0005b4001b9,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001ffffaffffd7fffebffff5ffff4fffef7ffef3fff41fff92fffc57ffa9bffb51ffcccffdd57fe283fe58dfe9daff08e7f2c13f4dadf6ff2f92f47a0013b241dc3fecd00de5c0d9a56e38d57d24a0e71917a0779502594c0bec90341300f0bc041a00134000440000f3c002b6000de,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007ffffbffffdffffefffff7ffff3fffe5fffe8ffff47fff73fffb9fffa0fffae7ffbc3ffd8dffe44ffe8f7fe86bff059ff4c2ff7f57f7f2bfa371fb5dafccf87cf5dbddee9e3040ebaea6e0f9b3a75d6429099c9333dd893c97c64e7c249250a245038fcc10374059560148e00712801db200885001d5800678001360006c,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001ffffeffffd7fffe3ffff1ffff6ffffa7fff7bfff89fffacfffd07ffe03ffe61ffe74ffed97ff293ff7c5ff93cffa307fb7ebfcecdfdb12fe2117e76b3eee71f25bcf577977e5f39ef41b7c3ec8e26591f7251b14dbf464e5281b8a9894c203251e0fbb104f4c81a02c07d6e02631009ec00353400d82003e3000d58002f80009400036,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007ffffbffffdffffefffff7ffffbffff1ffff0ffff37fff83fffc1fffd2fffd57ffd6bffe6dffee4fff3d7ff82bff7e9ffa90ffc207fd19bfe015fe5fefec187f1f73f5939f7d3cf9d827b7cfbc8e2dd7bb4e2bca6a10eb064a552144893ea3444d12ae60673b624ac80cc51842348151ee070760237c00b0b8039d600f2e0048c8017e0005ee001af0005b000144000440001b,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001ffffeffffe7fffe3ffff1ffff6ffffa7fffb3fffadfffbefffd87ffe63fff05fff30fff457ff7ebffaf9ffc44ffd6f7fde33fe6edfeec6ff4197f6bc3f9091fb260fc4dc7d4b63e0ff5e7efcef13d73ebfb70ba59c0fcba1944f8682043a0c4b52468641925a09159c3156410f1205e3f81cdd009cf60347c00f90805434018520072e00218800adc002a8000c300029000094000220000e,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000007ffffbffffdffffefffff7ffff3ffff1fffeeffff67fff9bfffbdfffd2fffe37ffe2bffeb5fff24fff7e7ff9e3ffbe5ffc5cffda57fe56bfee7dff282ff6ad7f8593fb685fc610fd7547e11fbec26def5d0f545077df8ba6f85bcf14d60fa5f713ab9b11199b0746da2954e9088a85522221d7b0b235040e08150ee07f5d023ee80d788042d6016f80067f8026a40098e0033e000ed0004c00012600054000118000400001000007,
 0x800004000020000100000800004000020000100000800004000020000100000800003ffffdffffcffffd7fffe3ffff1ffff6ffff97fffa3fffadfffc6fffdd7ffe9bfff15fff52fff7c7ff9c3ffc09ffd54ffe407feabbff059ff516ff8c47fad9bfc4adfd5b0fe1f47eb36bf1589f5146f88937aca6bc2e7dd5d96e311a6b8c6b242256cf309bdfd402a3194bd8958f23815914b5e073ba82a1b80f2710523981c8480a07e0338b0115700604c01de800a0e0030f001030004740017b0006a8002240008400026000080000200000800004,
 0x8000040000200001000008000040000200000fffff7ffffbffffdffffeffffe7fffebfffe9fffeeffff47fff9bfffc1fffd0fffdf7ffe3bffee1fff4afff867ffb13ffc45ffd5effe167fec93ff395ff6a2ff9607fb733fceb1fddeefe7767ef363f4281f7c18fa5787be9b3d3da1e1d9aea451714ab36262d946a8b939e516d4218838d74ba542ea1f0678bb1304631e186b30905e0352041218206650023c500c9180423a0159f007db80284800cba0044400164000664001fc000a60002e0000ec0003a00010000038000100000400002,
 0x8000040000200001000007ffffbffff9ffffaffffd7fffe3fffedffff2ffff77fff83fffa1fffc6fffdd7ffe93fff15fff4afff7a7ffa83ffc71ffdc4ffe777fee2bff355ff768ffa9f7fc4ebfd559fe1fafec647f28cbf6a81f9790fb75e7cfa6bdea25e89d8f03a4756b738abd9b16becc8ab5d914a9ca511d78071aea2d14b119a4c6805e276bc0ed190552181f1760b69204160817170081ee02d62010220055a401ce600a33003658011b40058400200000930002f0000e60004a0001480006c0001a00008000018000080000200001,
 0x7ffffbffffdffffcffffd7fffd3fffe1fffecffff47fff83fffb1fffc6fffd67ffe03ffee1fff40fff8f7ffaa3ffc49ffd56ffe6c7fedebff4e5ff7f2ffaa97fc133fda71fe512fef237f2fdbf7a05fa59efc6f27d342be4235ec98cf3c2b76d4b3a5851c03dad88b063c322ea90d47bb092647374d19746288c7b43930f13ee08807e82d748125dc06040825b180d3e2053cd019dc809e340376601477006318026bc00bd00048e0016580078000258000e80003980014c0006400020000090000300000c00003000010000040000200001,
 0x7fffdbfffe5fffeaffff07fff5bfff99fffc0fffd97ffe43ffec9fff2afff6c7ffa73ffc91ffda0ffe5c7fedfbff41dff85cffb137fc8bbfdb69fe774fef157f5233f8f45faeecfc9be7dcaabe8399f01bef52c978cecbb49d5ce460dec3f6a4fcb210856dbe8a43e64730c1ccb50b8bd2495fa1c4358b0b7042d2e18e7b097c803967414ecc078ba02dd201077805fb80229d00bab8045940195000832002de8010ac00570001f10009a80034400118000610001a0000940002c0000f000040000180000600002000008000040000200001,
 0x7fff4bfff81fffa8fffca7ffddbffeadfff30fff647ff9a3ffbadffd3affe547fee73ff3d5ff78affab57fc6fbfdb81fe8befef0e7f5253f8ef9fb3bafceca7de96be9921f15d8f672b798f63bc53dd47bce2f2a6d61db416e182d1eb15434efd8a18de0de7f65942622b958dc33c573982119b0c99104d7dc1ca1a0af0b042f981795008d960355f0130f007214027f800dd400527801e8400a2000369001460006d800260000cc000410001680007e000260000b80004000014000070000200000c0000400001000008000040000200001,
 0x7ffd73ffe61ffef6fff5b7ff993ffbd1ffd08ffe077fec73ff331ff802ffacd7fc51bfd9d9fe7acff04c7f5c53f9101fb638fd0977e1533eb8c9f287cf74cb7a2d83c429dd9c64e65966fc0035b32194970bcbed55db5259881015706aacb2a7a590e8a86c40829cc210763867520262260ecd605b5d021cac0cf3604d2401c0080a7f403fe6016ef0084400308001118006400024e000c7800458001930008a00031800100000580001c8000a800034000120000500001c0000a00003000010000040000200001000008000040000200001,
 0x7ff7d3ffafdffcb0ffe077fe90bff1ddff642ffa3d7fc1fbfd9f9fe508fef437f4a8bf91f5fb3f6fd1cb7dee83ec561f281ef795b7a4af3c8e71d955ce8ea8708053684619b076c4d09580d1a8adbd12d7c7773c2f100942d7c779c632f72131eb87cfac2e6bc1356406cf602cd7810570067ca024fc00f46c052000214100ba60049fc019a8009f40034f8014a80070a002d6000e580055c001ca000b30003800015800068000260000c80004c00016000080000280000c0000400002000008000040000200001000008000040000200001,
 0x7fe7f3ff0a1ff5eaff9677fbd83fd539fe4f0fee827f4743f8a51fb440fcf097e09ebebef1f2d50f79a07aaed3c8345dcefae9cf6718f0b6f7b9a5f9cc6e365cc68aa5dcd29672804533602b95db6c8ed1a39d2416a5609128c3a09a1649308c6603787414dba081e603248812f18074d202c46010b70062840255c00dff00541801f2400b0a0041e0017d8008c80033a0012500064000248000d20004b000190000900002e00011000060000200000a00004000010000080000200001000008000040000200001000008000040000200001,
 0x7fb353fcf29fe0fcfec907f363bf7d8dfad94fcbc37de2dbea72df25d8f730d7a73d3c82addbf6ee973b71e3736f3d1a681ac90995d9f02b0c093490084a8938683179668984c43e594196b389f2284010819c1d09f3983f530190c809a1703b8e01719408fd003729014f9007ff40310001271006e28029e800fc8005cc0022e800d280047c001af000a98003a8001500007b0002a8000f40005c0001f0000b00003c00014000080000300000c0000400002000008000040000200001000008000040000200001000008000040000200001,
 0x7f252bf7641fa62efc7257dcaebe9515f1a2cf6fbf7a3f33c6dc9dc04ee918771d5bb73b2da79d2c999e5ef57ab9af13bede8b3a73a99498bb7ca544642b781b67c0b28c046aac1c5e20b74f8482681c85e0b4e20464301bdd80acba0422101a1080a1fc03cfe01786009420036500149800806002f88011d4006d200280000eb800578001f2000c300048800184000900003600012000070000280000e0000480001c0000a00004000018000080000200001000008000040000200001000008000040000200001000008000040000200001,
 0x7d6393e6cd1f0160f6983797483c2a75d8f26e8c92707b9b6f7b5a3288c9e0f5ce8e2b982d37c548e5b33933d193744a4a8c46cde1b4b08bb36048d8e1f44a0ba3904e0ac1e78e0cf4d049d281efe80c18404f3701c5900be60045be01d4700a998043100192c00a7a0037b8017700089e0036a001308007a8002b4001170005e800244000d4000580001b0000ac0003c000170000780003000010000060000200000c0000400002000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x79458bbdcd1d6c22e655f7065bb67611a15bcc67025d73faaf081389288b0df3b03299140ca93aa45afa1d1560be9884ce561f8570cead05240420d020d619054a68220840d97c053a1021bc80d804052100207f00ce2804ee801f0c00bfb00490001cac00b2c0041b001938009e0003bc001670008700032c0012c000730002900010000060000220000c0000480001a0000a000038000140000800003000010000080000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x6ee68b568059a2fcc2efc5a90829d1fd2f15484b54397fd9864b4a1d2643f911c8990baac44c9881f9b50cae28534f82236e0d5ab057208238080e05a05afa023bb80df4c059f00246100e0e8056c0022d400d750055300214c00c9a004f8001f0800bb800474001bf000aa8004180018a00093000388001500007e0002f00011800070000280000e000058000200000c000040000180000c0000400001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x58b39a8b7b522f90807de37aca976e809df2042b9c1b7ce8b85404cef01edbc0cc4f05452021ea80def505a3a823d2c0e94405f65025cf80f0a0060de0261f00f4a8062c8025ce00f0c0060400255400ed6005b70023a000df80057a0021a000cd8004fc001ea000be000488001b8000a800040000178000900003600015000080000300001000006000028000100000600002000010000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x328119677d48f6983f6f9197d48afb784639a1eae80bd6a051c6c2052a0daa8055a40251580ddac05f4d024dd80fa300607a0287a00f2000663802700010930062700294400f440066c0026a000fc8005e200276000e480060000228000e00005300022c000c4000500001d8000b8000440001c000098000400001800009000030000140000800003000010000080000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x185ef8a498c435ac1c2d10bcbc04c5b81fba20d136054c6822f480e56a05cba0254a00f470062800282c010498066300295e010a6006a2002b04011020069d002a9001138006ae0029d0010c80066c002900010700063000268000f40005d000248000e400056000220000d00004c0001e0000c0000480001c0000a00004000018000080000400002000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0xac9d8465f81d2880c1c204f51820b800d64c05752023e780ea1405e860267000fb800649402928010d40067b802a4c0116a006cd002bd8011b4006e8002bd0011e0006ec002bc001160006b8002c000114000660002880010400062000280000f80005c000240000e000058000200000c000050000200000c0000400002000010000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x496081e9a40cb1a052560220a00e1ec05a34024f300f538062840280e0107800695802a8801140006d3002d200124400710002e400128000740002f00012e000760002dc00128000750002e800128000700002c0001180006c0002a00011000068000280001000006000028000100000600003000010000080000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x1e4700cc7c052a80240100d65005d780256000fd30060c80298801022006f00029f801198006f8002fd0011700076c002ec0013c000738003100012c0007e0002f0001340007800033000120000780002e00013000070000300001200007000028000140000800003000010000080000400001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001]
def tab3 : List ℕ := [
 0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000,
 0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000e0000,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001f8000c4000,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007fc003fe001d500096800,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001ffe00fff007f5003ec801a4e0073f00,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000fffe07fff03fff81ff540ff2c07ddd03ae981555c04f220,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007fffe3ffff1ffff8fff8c7ff9c3ff7a1fdef0fd6887a14634d4710b998368ec,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007fff23fff91fff58ffe5c7fe27bfd1bdf95bef7c1f706bfab0b7cbb98e21d57,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007ffff3ffff1ffff8ffff47ffd0bffe3dffd06ffb5e7f96bbf68c9f0542eb744622dc216d308126a155e4,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000fffff7fffb3fffbdfffd2fffa27ff6c3ff835ff440ff1387ea48be3431da142d179f4d9af974cb4505140c56c,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007ffff3ffff9ffffaffff77ffef3fff1dfff2affeb77fe703fe6b5fddc2fd6357c7fbbbe7b1b2278af1663a1b60fc9d031e84074df,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000ffffe7fffc3fffe1fffdefffd47ffc8bffd01ffc68ffbe17fb433faf11f9b78f8ba677628b70de96d58c83a742727b09b81c1c7360402a,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007ffffbffffdffffaffff77fff53fff95fff7efff6d7ff653ff699ff530ff4d77f3493f2935f06caef5b06eb8e2fa97d1ec005dcee1999205f0c81069602444,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001ffffeffffd7fffe3fffedfffe2fffdd7ffe13ffe6dffe2cffe2d7fe32bfe1cdfe0b2fe0317ddb4bdcc69db124dc4d85f94c25380cca0b23c7c70f4b8035a1808ce60133a,
 0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800003ffffdffff8ffff77fff93fffadfff96fff9c7ffab3ffb05ffaaeffb0b7fb02bfb03dfb042fb0d57af88bb2049b65f4c03024c75a1b237487be225faf0910281e7c404d1a00a83,
 0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800003ffffdffffeffffe7fffebfffe1fffe0fffe67ffeabffec1ffeb0ffee87fefc3ff075ff0caff2007f204bf2ef1f332cf3fb6749d9b5f38d788fe980a636a4611e0ec5328015f7f04fcc010368027ae00571,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007ffffbffff5ffff6ffff97fff9bfff9dfffa4fffb87ffbf3ffc41ffc84ffd097fd303fd659fd930fdc307de2c3e1361e364ae6ab16a173ae6fdd2c8086ee6624ef50b573031e8c0ca1d02c2c008c34014ea002e8,
 0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800003ffffdffffeffffd7fffd3fffddfffe4fffe97ffea3ffec9ffefafff2b7ff39bff515ff68aff7877f836bf9121f9b40fa58d7af7e3b93c5c347ace392596c7a42848d656048c8a16cc8069f501bcec06caf016fe00479c00a740017b,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000fffff7ffff3ffff5ffff6ffff77fff7bfff9dfffaefffba7ffc13ffcc1ffd4cffdb07fded3fe3e9fe77afea437eccebef5c9f1520f375c754f9b7373d9076cacd8f45a2e19fc108f11e2df610dae583d0f00f73e03ad700c2400255c0055e000c7,
 0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800003ffffdffffcffffc7fffd3fffddfffdefffe27ffe8bffee1fff0afff307ff4f3ff719ff86eff9927fa713fb63dfbf48fc9017d109bd89d1dee56e54526aa0f2fe0c945aee829c53056090dea4571741ad0807a12820ec80814c01e2000616001290002a200064,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001ffffefffff7fffebfffedffff0ffff47fff73fff8dfff9cfffb17ffc23ffce9ffd5effdd97fe3abfe8f5fec78fefc87f26a3f4b35f6740f82b9798a43ad09dbe500cdf4f5b3aa268010f442a5ac4b1fa108a724033c880f58204399811c7c0442800fa50031c0009740015400034,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000fffff7ffffbffff9ffffaffffb7fffbbfffc9fffd4fffdf7ffe5bffea9ffeeafff287ff54bff749ff8d6ffa437fb573fc309fcdd2fd7117de9ebe4b91ea156ee9f7726cdb5aff986a46aa74246c261bbfeca3afa392f812fc985faec1cbd8083c00234580917c02224007bf0018500049c000a40001a,
 0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800003ffffdffffcffffd7fffe3fffe9fffecffff07fff3bfff69fff8afffa67ffb7bffc6dffd32ffdd37fe403fe999fee0cff1c97f47fbf6c8df8962fa1d47b4dbbc55b1d2b0addd0266d152e244d3d49c81fa5326e89287e46798e22b1b0b0af83621c0fc32046960127f804b240115a003e8000c2800250000520000e,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001ffffefffff7ffff3ffff1ffff4ffff87fffa3fffb5fffc4fffd27ffdd3ffe5dffebcfff067ff3a3ff681ff896ffa3b7fb62bfc699fd27efdc6a7e3bfbe9fc5eebf4f2c4575dc0b87a65a78ecc19b4551e4a402d4e711858e3e2041a8b52343c65a139580601601cd74082b6023dd0093b80251400870001e40005d80011c0002800007,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000fffff7ffffbffff9ffffaffffc7fffcbfffd9fffe2fffe97ffef3fff35fff60fff897ffa63ffbc1ffcb8ffd7b7fe0cbfe835fed80ff1ab7f4d33f76b9f94fcfadbb7c0a83cff11dbc26e54016c90732465d6939e9c69140d9519bab49bfcc38a1013beb06a880227a20ad610341380f47c043ea01260004aa0012900042e000ef0002e00008c0001400004,
 0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800003ffffdffffcffffd7fffe3fffe9ffff0ffff37fff63fff8dfffacfffc27ffd13ffdc9ffe58ffec47ff11bff4b5ff768ff9757fb053fc36dfd18efdc837e5163eb879f087cf468b77672b9b719b7d7ecd5fb5d683a9204516d2c715f82c3bd1092285f8522147c0b37b83a8981283a05a8b01ac6807b3c021a800901002420008f0001fe00072000160000440000a00002,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001ffffefffff7ffff3ffff5ffff6ffff97fffabfffc1fffd0fffdd7ffe6bffed9fff24fff5e7ff86bffa61ffbd2ffce47fda83fe3e9fead2ff01e7f4043f7025f9378faf2c7c3a93d3691df504e866c6f315344cc9809daabce84a24d9ed400c52124beab1c2e98a1c143842613093063a801fdcc09d3802f6a00dc2003e7c010da004790011c800460000f8000380000b0000240000600001,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000fffff7ffffbffff9ffffaffffb7fffcbfffd9fffe4fffeb7fff13fff51fff7efffa37ffbc3ffcedffdbaffe557fec33ff189ff53cff80d7fa0fbfb9f9fcb9afd96a7e345beae71f070af4bac77cceba2e85be3b2d2d1b6162cabf701328dc81b5734a3594bee07d87a2e6671074785bfcc1eefc0a3d50344001074804f54017b4006c3001e5c0081c0022300087000214000760001b000050000100000400001,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000007ffffbffffdffffcffffd7fffe3fffe9fffeeffff37fff6bfff99fffb4fffca7ffd8bffe3dffeb8fff147ff54bff839ffa4cffbd97fcf5bfdc81fe5d4fecdc7f1eebf5b8df877cfa8897c0693d2575df62ee8fd86ffb0350df58a90eb34034f21aa1d5f8dfcd65989022a758d063c4c19e1b0e50960c832f2410ca40570601b598087380285200be40035a000ef0003f60010a00041000100000380000d000028000080000200001,
 0x800004000020000100000800004000020000100000800004000020000100000800003ffffdffffeffffe7fffebffff1ffff4ffff87fffa3fffbdfffcefffdd7ffe73ffee9fff36fff707ff993ffb65ffcb0ffd9e7fe483fec1dff19aff5967f8743fa861fc084fd21b7dee6be8329eefdef3ea4777d1ba1271bec6ad3e0562bbd2d05fd3ff3a89eee399fc17551092b583804d14d2d078df42ac900ed130506f81aaac08a6802c0000dad00426c013aa005bc00199800718001de0007d0001e8000780001a00006000018000040000200001,
 0x80000400002000010000080000400002000010000080000400001ffffefffff7ffff3ffff5ffff8ffffa7fffc3fffd5fffe0fffea7fff03fff4dfff80fffa77ffc13ffd39ffe04ffe987feffbff495ff7d2ffa2b7fbcebfd001fdd8cfe7567ee4c3f35e9f6fa2f99a87b79cbcd3d9dca4ce7aa76f71ab4ea018b590b4ebf50caaa318acecbbe60f1e2695c0ef35c5a56a215670c06a843f8c1785607ff502a7e80de70046ec01656006d48020f8009a6002cb000c600036c000e60003c0000e80003c0000e00003000010000040000200001,
 0x8000040000200001000008000040000200000fffff7ffffbffff9ffffaffffc7fffd3fffe1fffeaffff07fff53fff85fffaafffc47ffd63ffe2dffeb6fff1a7ff5d3ff8ddffaf0ffc717fd773fe369feba0ff19e7f5bc3f8c45fad96fc60b7d6f9be35d1ebe9ef2280766fab98689ba19ad1ef161e982ce4bd40e128c2d43b40e9881689cea43dab6177ab08d130336bc128ef067f60243240c3a4041a801566806edc022ce00ae300347800fc400492001510005c8001980006c0001c0000700001c0000600002000008000040000200001,
 0x8000040000200001000007ffffbffffdffffcffffd7fffe3fffe9ffff0ffff57fff83fffadfffc4fffd77ffe43ffec9fff26fff697ff973ffb75ffcceffdc67fe6fbfee81ff3b4ff7607f9ec3fbbddfd00efde617e8693ef8adf482cf80aa7a813bc3ce1d715ee48016db8434086d84accb21684fd4122eb28ede6862ba727f430fca3061a3024f470db4304fe8c1c94a0a0df0379b812f7c065480217600acc00373c01136005520019880079c00232000a10002c0000c4000340000e000038000100000400001000008000040000200001,
 0x7ffffbffffdffffeffffe7fffebffff1ffff4ffff87fffabfffc1fffd4fffe27ffebbfff21fff66fff967ffb73ffcddffdd4ffe807fef63ff475ff7fcffa6d7fc1fbfd4d5fe1f2feb0f7f1723f5e55f8fc8fb2717ca9e3db5c1e708aef1c274a8ab87851b0f32ccd505f6fa2ba86538c4888d173a611184a4c9e07c3edd51879a8958f83813a14a63077c002aba00efd2052fe01c4e8097cc032380105c0053c801a800083600282000c0000390001060004b0001480005c0001800006000018000080000200001000008000040000200001,
 0x7ffff3ffff5ffff6ffffa7fffbbfffd1fffe0fffea7fff13fff5dfff92fffb57ffcd3ffdd1ffe80ffefa7ff4bbff845ffaaeffc587fd793fe425fecc2ff2bb7f6d53f9af1fba42fd0197df183e97c1f0a66f599478fadbb4e2dce292df4466ac35b269b5770b4ab4ea4ca77218864e54005fb80271258fa14c6216c25c130e4960551cc1f2c20b42d0401f01680407c7a02a9800e4c004c20018dc0080c0028c800cd8003f0001340005b8001b00007c000230000980002c0000c00003000010000040000200001000008000040000200001,
 0x7fffcbfffddfffe6fffef7fff4bfff85fffacfffc77ffd9bffe61ffee6fff417ff7dbffa7dffc36ffd6f7fe3d3fecd1ff2d0ff7047f9d23fbcb1fd1b6fe0817ea67bf15d9f6022f94457b70e3cf4c9df68aea8b771e0936e105a220cc4e245b195a9848127c20815dc371581711ac9683e3c9ac17c9e09400438296152a007cae02db34105b605d830209900b59003dc2014f7006f08024c400bde003d200133000608001d40008f0002a8000c80003a00010000048000140000600002000008000040000200001000008000040000200001,
 0x7fff73fffa1fffc0fffd57ffe33ffec9fff2efff737ffa13ffc01ffd4affe2b7fec23ff28dff6dcff9cf7fbc9bfd241fe0e6feaea7f1aebf64ddf9700fb9397d0593e0159eab14f1dfb76afe39e959c0e06d78a8665e52ffd09626b4a0bb6477c19f247cd478258cba246450ea5405cb7c241bb0dd87053c081f3b20b7fd042d70180600884402fd40108d805aec01eb200a4c003640011cc005b6001d3000928002dc000de00043000140000600001c000080000280000c0000400001000008000040000200001000008000040000200001,
 0x7ffe93fff09fff5cfff927ffb6bffcedffdf0ffe9e7ff12bff601ff944ffb777fcf2bfdf15fe9caff1067f5e8bf934dfb6eefcee97df1bbea075f15ecf64bc7998bbbccf1d43c8e3b986de84b48c698d66cb953655160a660c10fc7675eb33223d14ec8c893923747f15ee388924034d541416c078a602cc041067005f160221880c160043c60178600812802bd000eb8004e20019a800854002aa000d900043800150000660001f0000900002c0000c00004000010000080000200001000008000040000200001000008000040000200001,
 0x7ffc73ffda1ffe6affef27ff4c3ff881ffafeffca77fdc23fe805fefeeff5427f8cdbfb2f1fcc70fdd977e909bf0b89f5d9cf94877b91fbd17d5e19beec49e734dcb7e3e5adeeeccac36047bacac514674e92834408eb9be994bd7084ef94206008d0fb8531762096d0c9c084d1e81d20c0ae02040458177f4087da030b00113e8060d80219a00b95003ee8015400071200257000c30003f400142000660001f80009c000300000f000048000140000600002000008000040000200001000008000040000200001000008000040000200001,
 0x7ff70bffa15ffc0effd647fe433fed9dff3b4ff7dc7fa90bfc66dfd998fe69b7ef0fbf4d51f896cfb2137cc85bde699e9faef1c2a76c4d3a1969c3b60da1d2683fcb162d971032aa4264d1b0a27054f0c8867d0e2bc45123ee4772a43041513213878bd42eb4c11fcd06cc30290840f2ce059cf0209400bd0c0434a017fc0085d802ed40101000582001da0009fc0034a001170005a0001d0000940002f0000e80004800016000070000200000c0000400001000008000040000200001000008000040000200001000008000040000200001,
 0x7fea53ff1b5ff68eff9c47fbe0bfd46dfe332fecff7f372bf7bbdfa8defc6bf7da773e778df0004f59e3794a6bbaff1d3e9ce40af6e67d3508ed93c40bdfb358412a867dd2341a810cc383549811a4a23ec4354d1b8980b1db046e0c1be6a0add8842f9c1984e09a29039a281559407d5a02da601071805e300215c00bbc004148016a0007b8002a0000e18004b80018c000830002a0000d80004400016000070000240000a00003000010000080000200001000008000040000200001000008000040000200001000008000040000200001,
 0x7fcb53fdd69fe948ff1147f6363f9949fbcbcfd4027e343bed475f3d60f81eb7aea13cbb59de908eabf4729463796b1ac620cc8cd60ac92d27a14cf5a972c34390d9db5d4cda6a5797024bf78f339063502280e00ff70064af0274840f2bf05cdc82333c0d38404ecd01d1b80aa8403dfa01655007fb002d5000ff00058f001ed000a940039a001370006880022c000b60003c00013800064000200000a000030000100000600002000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x7f84ebfafb9fcba4fdded7e9d73f19e5f6ae6f9fb07c1f23d82d5e68a6efccf75bfeb98e25bf992d81d767840311e3170e34ab0594e31a233a24fa07c6d2ff2ef7e93e9a8852c436f80166a28908dc39a5e16c1408e4a8371c81527a080cd0309981233006c20027dc00e930054b401e7c00aea003de8015d8007a0002a7000e9000500001b00009200030800104000540001c000090000300001000005000018000080000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x7ee193f47a1f8894fb3667ce9cbe07f1ebd0af338477e25bae8a5ccdbee05366c651b40c5d8bcfcba86c56b7127e49920aa68117e38aa8989c5ca7e1846fb81d7638c29144eed61fe1b0caac05057c1f5140c33a04ad581caf80ad22041610184a8090b4034f801374007058028ac00e7c0052c001d0800a3c0038a0013a0006b80024c000c60004300016000078000260000d000040000180000800002000010000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x7d89f3e6d89effacf5d587991e3bf401d7720e6bce705e43665d5a2564c76e65e2b0abfacd44b2493d95426089d6228cd34858571258b48fc324689d62af23117358705242cc9011b3e06efc02b28010a7206607026c980ea60057d4020bb00c1a004730019fa0096f0036500137c006ec00273000db8004cc001a800093000320001100005c0001f0000a80003800012000060000200000c0000400001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x7ab5e3cacdddeb46eb40b732633816cdb2978d10a463c0b2f2a216127aa35e74a9d621a138ef3d868ed12d6d3936c088342436d6516ab30946b43c3081831609a3683cf8c17eca094fa0399a816204086ee033210134080732c02ad200fd3005cf0021ec00c4e0046f00197000910003340012100065000230000c2000430001700007c0002a0000e000050000180000800003000010000080000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x7569839794dc000ad90d268784b1e5e97a032b1390522ad25a4c5106da799a035966975194a05dc4427a1ca6c0beb984e9842019b0cfeb8538102146c0d286052af8204000c7d004cef01d6e00b2f40439c019690097b80385c014ce007a3002c9001030005d600219000bf8004400017e000870002f0001040005a0001f0000a80003800014000070000280000c0000400002000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x6be55b3f3518cb5abc06c5819ea8ee012c04a882953ccfa1aed1cbbb78513032290f0ea37061ada28984109f386cad82bc8a11a0206fe682c6c81165206d1302a27010538063c00263200e6b0057540209c00c3800482001ac0009c6003950014b800784002b0000f7000578001f0000ae0003d00015000078000280000e0000500001c0000a00003000010000080000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x5d762abdb9d45e1c95adf43f1c9e774cd7ffa5e9bb28f89918f18773003214314db9089d543874016f470944603b6e017aae095da03aed0170a408f48037610154900824403186012be0070d802a4800fbe005d800227000ca80049e001ae0009b8003800014000072000288000e4000500001c0000a00003800014000070000280000c0000400002000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x49c9d2180ccf093e6ab6b2ed1d1453088bb563b756191358a7b54458f21ca1a0bb1c84bed81e9c00c41b04e1381ee640c28204c2101da280b790046b801b1c00a57003ecc017b6008eb003560013e00075e002b8000ff8005d800220000c500047000198000920003400012800068000240000d000048000180000a00003000010000080000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x34bf2972ce4a14c2457c81da6e0c8bec543dc2311c0e7ed05f34026cde0fb8d0654e8288b41023e0663f0284180fc60062640262a00ebb805a9c022a400d31004ff801e3000b560043e0019400095c0037400145000770002b4000fc0005b000208000bc00042000180000880003000012000060000200000c0000400002000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x21e068e85706246c2973611436072e202f2ba135ec07db0032fe8147180835503410814b140820003327013e4807c3002fd20127e00710802b50010660063c00257000e2000542001f7000b980045000194000950003600013c00072000290000e8000540001e0000b000040000180000800003000010000080000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x1458a88858438b4c1770a09a1603eecc198f00a53a0426581a8e40a91e042f901a6980a5ec040d40193d009c8003c6401736008e400363001498007ca002ef0011a00069800274000e9000560001fc000ba00044000190000900003400013000070000280000e000050000200000c0000400002000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0xb5df04af081eb460c83d05132820c340d2880542a0217d80d454053c8020ea00ce180505801f2e00c0f004a5801c8800ae800428001938009880039800159000810003000011e0006a000270000e4000540001f0000b0000400001800009000030000140000600003000010000080000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x6204827e3c1027006835029d6810b8006a7c02a37010ab0068e40291a0100b0063d8026b000eee005bf00234000d7800520001f2000bc000470001aa0009f0003b800160000840003000012000068000260000e000050000200000c00004000018000080000400001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x32378144d0081e603415014a9008394033cc01478007ff8032380137c00798002ed001220006f0002ab0010380063400258000e400055800204000c0000480001b0000a00003a00016000080000300001200007000028000100000600002000010000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x195f80a2380409a019a300a22803fec0191c009d4003d58017e00094000393001608008780033e0013d000788002dc0011400068000270000ec00058000210000c8000480001c0000a000040000180000800003000010000080000400001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0xc55004e5801f0200c3a004cf001e2c00bc800498001c9000b0c00444001a5000a18003dc0017a000900003680014c0007c0002f0001180006c000280000f000058000200000c000050000200000c0000400002000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x5f380259c00ecc005d000246800e340058800225000d4800520001fa000c20004a0001c4000ac00042000190000980003800015000080000300001200007000028000100000600002000010000080000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x2c8801194006dc002b10010c00068800286000fb00060800254000e400058000218000cc0004e0001e0000b0000440001a0000a000038000180000800003000018000080000400001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001]
def tab4 : List ℕ := [
 0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000,
 0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000f0000,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001fe000e1000,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007ff803ffc01f4a00c5d00,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001fffe0ffff07fe903fd681e5be0adf70,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000fffff7ffffbffffdfff4afff1e7fb9abf3dedc819e8f9c1,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000ffffd7fffd3fffbdffdd8ffd087f50d3e1179a55f476ab9,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001ffffeffff27fff23ffe55ff976ff5f77e2f4bb977573dd45c33a,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007ffffbffffdffff4fffda7ffcfbffa41ff09cfe6947c13cb8365542d0247c94,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007fffdbfffe5fffcafff967ff61bfedadfda06fbfaf77d4f3314c909e2e34ad3,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000ffffd7fff9bfffa9fff5effef87fe57bfd2e9fae56f794f71c2ead6bd0d7f6226ca3,
 0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800003ffffdffffaffff57ffef3ffee5ffe2affd447fb98bf91b5f4d46ef19368771268398a610c1b005,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007ffff3ffff1fffeefffe27ffd7bffd11ffb7aff97c7f60abf1755ea758e2e485db121ffa547e65012e4a,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000ffffe7fffd3fffd5fffc4fffb07ff9a3ff821ff4aaff0407e99c3e1a55d7aaed07c35058b1934185b22c0c8a1,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001ffffcffffa7fff93fff89fff68fff427ff12bfed5dfe684fde417d35dbc7d0dbd312bada84339f938554414e008616,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007ffffbffff9ffff2ffff07ffee3ffec1ffe7affe2f7fdc43fd3a5fc698fb86f7a8a039bb21969a4a041c3579e0e58202c6f20554f,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000ffffe7fffebfffe5fffdefffda7ffd63ffd05ffc7effbe97fb0f3fa089f8b82f77ac7663535f94969afa85d0d29a130a684c1e29a036c0,
 0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800003ffffdffffcffffc7fffbbfffb5fffa8fffa37ff993ff8d1ff7c8ff69b7f500bf3455f1790f032e6fb9fb0bb9d33c4c6a4be1ec69872d4c1380c02192,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007ffffbffff9ffff6ffff57fff53fff45fff36fff2a7ff16bff005fee28fec157e9943e75a5e5b22e57376707b2ac8ecfe94e526fd1660504e9200c9fe014cc,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001ffffefffff7fffebfffe5fffe4fffe57ffe4bffe39ffe22ffe0c7fde7bfdc11fd8fcfd5e87d2f3bd1741d1e94d542e5b823a3e4a4c859c3cc160f79d0333fc07cfa00c5a,
 0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800003ffffdffffcffffc7fffc3fffc1fffc0fffc27ffc13ffc01ffbdeffbba7fb843fb4d9fb0fefae367ad37bafca9b64eec12444ee5d1d3d6499ba02bf090a95502150c04da60076c,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007ffffbffff5ffff6ffff67fff63fff69fff6afff6e7ff6e3ff6d9ff6b6ff6927f65c3f6349f61f6f64a676c8637b09d8f67aa7f3f40e8e96a8c4702761e41306e7c014b7c02e440044b,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001ffffeffffe7fffebfffe5fffe8fffe87ffe9bffea9ffeb4ffebc7fec13fec51fec66fec897ecacbed0f1edc6eef10a70efd335c6d61a508d91a33d29911c4850348148f0047a280ce3801bc000283,
 0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800003ffffdffffcffffb7fffbbfffc1fffc4fffc87ffcbbffce9ffd0cffd297fd403fd559fd68cfd8007d9b9bdc249df5d2e3894686b02daaf52bbc471b64275af0c4b1036a860d57a02c78807b28010040016b,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000fffff7ffff3ffff5ffff4ffff57fff63fff71fff7afff847ff8d3ff949ff9a4ff9fb7fa463fa921fade4fb3597b9a7bc14a1ca236d3ef85df0b275b90f600c58a061d1ff08a7bc24b9c0897301b8c8049d000954000d0,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001ffffeffffe7fffe3fffe1fffe4fffe67ffe93ffeb5ffed0ffeea7ff003ff135ff238ff3307f417bf5041f5f80f703378268b96391aabfebedbe511d82061ecc035441b761486385d04017984054d401066002a9c0053e00074,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007ffffbffff9ffffaffffa7fffb3fffb9fffbefffc77ffcd3ffd29ffd6effdad7fde1bfe111fe3bcfe6477e8b9beb33dedb9af059d7308035b1c58331ca6aaa43c4619caac91cae2f8480e2de03d97c0f0700342c009c68018bc002fa00041,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001ffffefffff7fffebfffedffff0ffff27fff43fff59fff6cfff7f7ff8ebff9b5ffa60ffaf87fb7c3fbf4dfc638fccd67d333bd97c9dfaa6e5b6c6b714b0a64151caa8b28335f21138c3c6944c20c0f095b70270cc092f601ede0059e000de0001a200024,
 0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800003ffffdffffcffffd7fffd3fffd5fffdcfffe17ffe5bffe91ffec2ffeeb7ff0dbff2adff442ff5a57f6e0bf801df90c2fa0807af653bd94dcae0ed711b61c91aac0cd1d0567052a2996d0e66204a35416274061718188a005974012440033e0007d8000e800014,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000fffff7ffff3ffff5ffff6ffff77fff93fffa1fffaefffba7ffc4bffcd5ffd46ffda57fdf5bfe3b1fe76cfeabc7edb23f0639f2d9ef51fb7734cb918c1ac46cc317155a67a3f540e550a564cf1e84c0a1b4831f020e55b03cd080ed200347000a6e001cf00044c0007e0000b,
 0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800003ffffdffffeffffe7fffe3fffe5fffeafffed7fff03fff2dfff4efff6a7ff813ff945ffa42ffb187fbcdbfc6a5fcf24fd6ab7dd593e3579e8b50ed7fa71b5b3554a1855ecab9f64888f9d3640b267c404c415cd306efe82104c09280025a2008e9801eba005fa001040002600004600006,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007ffffbffff9ffffaffffa7fffb3fffc1fffccfffd57ffdcbffe2dffe78ffeb97feedbff191ff3d6ff5c07f760bf8c75f9fe2fb0e27bfbe3ccc19d8088e1aec69bbdb03e7954b56908b53a984169854841da2da3b0edcb048d9414ebc059df016698052b001166003500008d8001480002600004,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001ffffeffffe7fffebfffedffff0ffff37fff5bfff79fff90fffa47ffb4bffc19ffcc6ffd527fdc63fe261fe75efeb977ef29bf238df4d7af717e7903fbaa51dc0096d1bb25fb12aa4cb5201be7582b2db9610ec1c5f0f21f9ab09ed502f0d80d19c036b400d4b802fec009e0001d90004e0000b40001400002,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007ffffbffffdffffaffffc7fffcbfffd5fffdcfffe37ffe8bffed1fff0afff377ff5c3ff7a1ff920ffa5c7fb5e3fc345fce64fd7bb7df943e6329ebc26f069a744243763219def6bc8f5534cba37fcce86665af7b21f720c12f84142414ebf065a201d2d807e46020190079d801ae00056e00100000298000600000c00001,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001ffffefffff7ffff3ffff1ffff4ffff67fff8bfff9dfffb2fffc17ffcdbffd79ffdf6ffe5a7feaabfeeb1ff1f2ff49b7f6c8bf894dfa10afb4bc7c50a3d2829dd89ae67766d903b313a973baea426b4606c9cbd90b4f60441f0187bb8864242bd020d99a0401d811e7c04b8c012c40045c000f1c003000008c000168000340000600001,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007ffffbffffdffffcffffd7fffdbfffddfffe4fffea7ffef3fff29fff54fff777ff933ffa91ffba8ffc847fd34bfdc25fe34cfe91b7edd43f1b01f4d5af76657979e3b24bdc769ad7d5a644c52d7de140b6488b0b3823c16280c86256309ac10d7085932c1c2d8087c8026e780a96c02ba400a9d0026b00083c0019e0004a0000c00001c0000400001,
 0x80000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400002000010000080000400001ffffefffff7ffff3ffff5ffff6ffff87fffa3fffb5fffc4fffd17ffdbbffe35ffe94ffee17ff1cbff4bdff70eff8e77fa603fb8ddfc7fcfd42a7ddf73e5da5ec2b2f13287527eb83abda91d8c4f8059197a72f210afd86dbe82b6d190839c606dc21bf00b50503a1b411d5e053b0017650063a0019220060000158000484000e000028000068000100000200001,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000007ffffbffffdffffcffffd7fffdbfffe5fffeafffef7fff2bfff59fff7efff9a7ffb13ffc21ffcf8ffd9f7fe223fe88dfed98ff1967f4bf3f7429f941afad7e7c198bd1715ddd28e762e6ea88b415198080aad3da4bec42040acd3dea53e451ffc10bbafc42288166750748502456c0adc0031b600d958038a400e060034a000ba0002680007600015000038000080000200001,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000fffff7ffff3ffff5ffff8ffff97fffb3fffc1fffcefffda7ffe33ffe9dffeecfff2a7ff5abff7f5ff9beffb237fc383fd109fdba4fe3f87ea81befa51f3abaf6d0779404bb1f9dc8b0ed9a53660b62ee68550d6a9327a3e5f1999594a22fc3dfe016d66081ad02c4ea0e922049bc0166b0068b001d4f007d9802024007d4001cf0006500014c000400000b000020000040000200001,
 0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000800004000020000100000800003ffffdffffcffffd7fffe3fffe9fffecffff17fff4bfff75fff96fffae7ffc1bffd05ffdb4ffe3b7fea3bfef39ff312ff60e7f85dbfa295fb8e0fca367d7a5be2095ea052f01c974b4f3820c1aa18cc6d085ae9ea89b5d1a8c47751230d1413527c763de2bac90f91f855b501c70c0919d02ce500d54c03ce8010b6004650011b00043e000f8000358000ac0002200006000010000040000200001,
 0x8000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200000fffff7ffff3ffff5ffff8ffffa7fffbbfffc9fffd6fffe07ffe7bffed9fff1efff547ff7dbff9c9ffb40ffc607fd3b3fde35fe644fec777f13b3f4e5df7b62f9de17b82d3cc195db0cae62516e41d34163583056b01fc4e4c021e86ce452c5d35924dc18e1bc85394a1deda0a5c483779411efc059a401b06807dc00233a0097f002750009c00024e000850001c80005c0001200003000008000040000200001,
 0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000800003ffffdffffcffffd7fffe3fffe9fffeeffff27fff5bfff85fffa2fffba7ffcb3ffd85ffe20ffe957feedbff301ff62aff88f7fa61bfbc49fcd2cfda0b7e3d4beb425f0df6f517e783d83a9061c4208d7966654e72ec6f95292895a344073a1affb8afb6c4554a1a84289d3b83872e13a19069c88227fc0ae3c0353800fb70047bc013be0053c0015580053800138000460000f0000300000a00002000008000040000200001,
 0x80000400002000010000080000400002000010000080000400002000010000080000400001ffffefffff7ffff3ffff5ffff8ffffa7fffbbfffcdfffd8fffe27ffea3ffef9fff3afff6d7ff91bffad5ffc20ffd177fdd0bfe5c1fec54ff14b7f509bf7dd9f9ff4fb99f7ccdd3db391e5dd0edae7735c8b76f25a4eb0c4c1f5a57e28a3111dc6a7a7883315714b658827f031e201280f86a918253780c9c50425081523c0688601f4d009130028bc00b08002e3000ba0002d0000a6000250000800001c0000600001000008000040000200001,
 0x8000040000200001000008000040000200001000008000040000200001000007ffffbffffdffffcffffd7fffe3fffe9fffeeffff37fff63fff8dfffaafffc07ffd0bffdcdffe5effec97ff18bff539ff7f6ffa047fb8d3fcb2dfd8e8fe3317eadfbf09adf4de0f80617a58abc0afdd4504e25756c38e3311c57b94cad2464d5b0a1c6ece62fa5f804268d58f223c5c642224350c590045324178ce07ca10280b80c7fc03c9a011d200514801670005fe0018c000628001780005600013000040000100000400001000008000040000200001,
 0x80000400002000010000080000400002000010000080000400001ffffefffff7ffff3ffff5ffff8ffffa7fffbbfffcdfffd8fffe37ffeb3fff09fff4afff7a7ff9d3ffb71ffca0ffd817fe27bfea31fefe4ff4217f7473f99c9fb57cfc9fe7d9203e4409ec630f24b5768bc399309bb426d2dd862f0d2dae2d4b3ec930a93fce51b05dcb27f447c681c18b8ab4703f81a16eab080c582c0480ea4804bd9017e380751c022e000a17002d5800c5c00342000d5000348000c80002e0000a000020000080000200001000008000040000200001,
 0x8000040000200001000008000040000200001000007ffffbffffdffffcffffd7fffe3fffe9fffeeffff27fff63fff8dfffacfffc27ffd33ffdf1ffe7effee57ff30bff679ff902ffadf7fc3e3fd401fdfe2fe8a47ef143f3ce9f7450f9cc17ba1ebcf4edde798e93a770c3bb5f9cd98600be5905741fa7413114bda773b13229714969483d063368513899073c5c29c900eb2f050a281af2c08c6e02c9300dc8804268013760058d0018980069c001ba000700001b8000680001800005000018000040000200001000008000040000200001,
 0x80000400002000010000080000400001ffffefffff7ffff3ffff5ffff8ffff97fffb3fffc9fffd8fffe37ffeb3fff0dfff4efff7f7ffa23ffbbdffce4ffdbc7fe593fecbdff1faff5cf7f89c3faa85fc272fd3e57e094be9c6df068ef52b1788e83af2d5c9e88dc5aa68e70314dd56d43ea64604a446207e30de7b65d07225fa30f21545e19423afb0d34484c4801ae08093e3031a28104280532a019f1007e400257400ad20030c000d580038c000ea0003b0000e8000380000c00003000010000040000200001000008000040000200001,
 0x8000040000200001000007ffffbffffdffffcffffd7fffdbfffe5fffecffff27fff5bfff89fffaafffc27ffd33ffdf9ffe88ffef17ff3bbff71dff992ffb597fca2bfd925fe400febe47f19cbf5c01f8bd2fae3e7c6e73d87b9e4ed4edaab73bea37ecb9ac30aca8e55e887ab70f539e5a8b14a3c5e519a3f4aa59e451ee1b6538a9b0c4029c17b36088d803041410a080599701d7b8097b802faa00ea100462801484005da001a1000710001dc0007a0001e0000780001c0000600002000008000040000200001000008000040000200001,
 0x800003ffffdffffefffff7ffff3ffff5ffff6ffff97fffb3fffc5fffd6fffe17ffea3fff05fff4afff7e7ffa2bffbd1ffcfcffdd57fe70bfee0dff31aff6bf7f960bfb459fca2cfd9e07e521bed2edf2ea4f6fa279d643bd5e9d3842e2b286cfa7b3d90185e16b4acf5267ba4edc903c6a6fea22f32e9379647db8831993132190737342a9520f5ce056bf01df400a1e6035850114f0057a001b1e008340026d000b380032a000df0003c0000fc0004000010000040000100000400001000008000040000200001000008000040000200001,
 0x7ffffbffff9ffffaffffc7fffdbfffe1fffeaffff07fff4bfff81fffa4fffbe7ffd13ffde9ffe82ffeef7ff3d3ff74dff9c8ffb8e7fcd3bfdbd1fe642fedbc7f315bf6e79f9a06fb8f47ced6bde3f9e908af087c75b27b93959b9abcd30e763bca2e86fd563aa9ac8f44c5d1dfaf0ccf5a55c69232480e1794587c421fc90cc7204b4081b1f20992b034f4011eec05f2e01eee009d800311800efa004790014e8005f8001aa000740001f0000800002000008000020000080000200001000008000040000200001000008000040000200001,
 0x7fffebffff1ffff4ffff87fffa3fffbdfffd0fffde7ffe83ffef1fff40fff777ff9f3ffbb1ffcf0ffdd37fe743fee71ff38aff72b7f9c1bfb989fce74fdd4d7e7cfbef3b5f4732f81a77aa573c67a1d9c7ae6e746fbb9359a759748abf22e587f2285c5921ae27fa61373261767349b9643f55b1941189dd3c3c64816a4b0851d82ff1410ed405dc201fd380a98403754011b60058e801b580083e0026f000b4000330000e20003d000100000440001200004000010000040000200001000008000040000200001000008000040000200001,
 0x7fffd3fffddfffe6fffee7fff33fff71fff9afffb87ffcd3ffdc5ffe6cffee27ff363ff715ff9b4ffb8e7fcdd3fdca9fe728fee957f3d3bf7861fa1fcfbf2c7d392be1c4deb978f258f76f543a140dc2b3ed8dea6760230bd5d6b19aa6b4f4b5cb2180d8ea19c645962a32091660c708882c99911547869a7c277be0e79a0534d81d67c0a2fc0376d012800060fc01f30009d80030c800ed00046a0014a0005e8001a8000740001f000088000240000a00002000008000040000200001000008000040000200001000008000040000200001,
 0x7fff93fffb1fffc8fffd97ffe53ffed1fff2afff6a7ff973ffb65ffcc2ffdb97fe673fee0dff368ff72f7f9d6bfbb41fd038fdee87e92e3f0581f5526f8c417b22ebcc20dddc0ae9a08718d7b6c9b5a3496c685e5ce8baaea91389ea8c1ba3dbf09abc58b5dcc4be221f1158c7ad84eb341e7070b8e1044e5819358090f103328011bd0060ac0205b00aa40037000117400571001aa8008040025e000af000320000e00003c00010000048000140000600001000008000040000200001000008000040000200001000008000040000200001,
 0x7fff13fff59fff8afffae7ffc73ffd81ffe42ffec87ff26bff67dff95cffb5d7fcc4bfdbfdfe6f8feea67f4023f7bddfa560fc2297d609be3b61ed114f36ef77bc13a9e49c88d2dcb8a69d7db2469179f50af6b050507243ae9015f8705f23036f145208868f636ae815d1a088ca434a4613e6d0764802b2e00f7e80577401e5580a58c0378601250005f0801e5000982002ee000e300043c0013c0005b0001980007400020000080000280000c0000400001000008000040000200001000008000040000200001000008000040000200001,
 0x7ffe0bffea1fff0cfff577ff8a3ffae1ffc72ffd877fe483fece9ff2c2ff6d57f9aa3fba19fcff2fdf147e98a3f0c01f5b3cf916f7b652bcf4a9e013eeb47d72b16b78d21ab3a2cb8935ffb32cbe25497789585542d7b9d68e0cb9fe569ef243628edfe4600e0261860ed9285b058224940cb3604a0981a898095be033f8011bf805f7401f9400a480034b8010a000528001930007900023c000a60002f0000d80003c0001000005000018000080000200001000008000040000200001000008000040000200001000008000040000200001,
 0x7ffbdbffd21ffe04ffea07ff0cbff57dff8bcffafb7fc89bfd9d9fe5c6fee057f3b4bf79fdfa50efc2957d6bd3e4731edba8f3f997826ebaecf9cc088df1a56b6b633497d84050b57c453dc2263d1d1303879c28350f096bf04996e83f9a719ec30a6380418161964409aeb03a2141577607cdb02caf80fbfc0577601de600a1100356c011740059d001c78008e0002ba000d30003f0001280005600018000070000200000800002000010000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x7ff77bffa21ffbf4ffd387fe163feaf9ff190ff61c7f93d3fb635fcdcefddfa7e9083f0909f5ae6f92477b78fbd0871e123eec1e57350bb7fe09b0080ceb0a61fb82df89d5525c9c3e5469751f6f70dc9ba5f41b2879f90ec186f5d42d10c11f198708042b644107a4062958244f40d2ca04b5b01a8c0093780327801106005a9001dac009960030d000f50004bc001720006f000210000980002c0000d000038000100000400001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x7fee73ff3fdff7c6ffa617fc29bfd625fe388fecb07f2ef3f7311fa15cfc0bc7d5ecbe42d9edb8af413b7848b3b0cb1cda90e054e6c4b833e1a98a384b96085637fa79ec11f8b280a2d38b7998a24ca892246fa51d6b68c01104d27c1e84d0be38848fe81b9900a48603c6b815e0407cf202bfd00f458053b001c440096b0031880100c005220019e00081000278000c000039000110000500001600007000020000080000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x7fdcd3fe811fefbcff4f97f889bfaf65fc9c0fdb9c7e7afbefd3df54bcf8f4c7b64c3d0235e127eec4a17384bb82c81b24fcd0577631c1aeb4515c76aa0a2549221a0db98e8ef465ba22bc5c928dc47bef832f6914a47883cb833d201414b07aba82e390112ae064a10245e00cf80049040195b008b0802f0800fb40052d001af0008a8002be000db0004380014c000640001e000088000280000c00004000010000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x7fb9cbfd09dfe01afea947f1a83f66e1f9a38fbca77d3a8be2f7ded1bcf3ca8782b2bb0489cdbb4e09aa6c974b421c18d370bb72d5791828756927870853603b3f199fca4b3c9e4c9f6202e30d51bc56ed022f300dda20569e42162a0cb1804c2f81c3400a4e003b790152d8077280296000e31004ce8019b800880002c6000e480048c0016e00072000230000a8000320000f000048000140000600002000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x7f782bfa53dfc388fd7da7e5733ee849f48baf88957b2a93ce3f1e039eebded735b5b821f5b2726d0b8f637f9af046d600a6a2ff94a9b5a1bb9cf0e846a1982e16e13be30856a8378eb16cfc093c803b03e173fa0909503775c14ffc07d9902e5c810e6c06162022a500c2d0043a801738007e0002a3800dfc004940017b00079000264000c00003b000120000580001a000080000280000c0000400001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x7efca3f54b1f8f4afb62b7cfe03e0cd5ebe58f321777d22bad7a9cc668e00716c6153415618d71cbbf29580b628d2612b7c287b4c3cbb81ad4a0bb26a507e82226d8e4b045e6a22674d0f74b062168266780ed8805aac8223040cbc004afd01b46009cdc037bc01394006cc80255c00cae004420016980076c00268000c60003f00013c000620001e0000900002c0000e00004000018000080000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x7e230bec91df3658f7de87ac923cad81de5eeeae3172dab37e321b0a52cff88633c1aef5ed60550a39344b213221d4cf4e2c6c8112f768947e088bb4e3abf11861089fc504099819c9e0a2a903f564185d20942b037a8814aac0796402c1000fd10059d401f8a00af5003c3801478006e20024a000c10003ec0014400067000208000a40003200010000050000180000800002000010000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x7ca613dd961ea0acf2148773caba8669c9b62dea5c6bb29b3c3158b2c2bb09e57bd828c2f92bd5a885363d43b9b339cbeda852a472354c0ee9b4636f428eae10a0a86ac9c2a58410979066cd0275a00ee4a0592e0210280c1600460c0191a008e70031fc0115c005f800208000af0003a60013400064800208000a600035000108000540001a000080000280000c0000400001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x7a3c5bc5d01db8aae95367202b37712dacfdace27d625e22e91015da5ca28a34acbaa20cb8f53946d1832ff3f94d2548ee0a3c85a195268a7728445ee1b95b0affb8455cc1b0760a6a603f83817f2408eea034c101345806f80027e800e24004f6001b940097c0033b001170005d4001ee000a20003480010c000560001b0000880002c0000e00004000018000080000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x7665d3a0ecdc5a06dc7596a8d6332d6d8689cb8d1656b80a8508928e8e873da3ceda1b2378bf29e532ac23c068f2f8065f962a4b31156287064c2d06411d5f06fce02b554109e0064e5025e500e170052fc01e3f00aea803e700161c007c1002b1800ed40050e001b500092800308000fe000530001b0000880002c0000e000048000180000800002000010000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x70ce9b6ca99a778ccb4b060eb22dda25582eca004149ad42193f8f23ea6c06c2fa1614c2b08f1c03cf1919a760aace04645e1c96f0b80e0494201cd940b3df0456001a7d00a03603bfa0163c0082a402f86011210061d8022a000c2400438001740007f0002ae000e60004c800194000840002b0000e00004800016000070000280000c0000400001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x68ee73254457f952b555f5504ba781e122f64849903bccc9aae38bc5f8523352377b0f21d0662422a9d311957072d682e600128850754602dea811cc606d510298f80fa7005d700228b00ca780498401a740096f003560012b4006800023e000c40004240016400077000278000d00004400016000070000240000c00004000018000080000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x5ee38acd351500ea9c17647d46a0bb94ec3e6697442e9219458288ca703c1d5196a18aa108465ec1cd030bad184af041dc2c0bb42048ef01c2380ac180412e018770091a0035b4013a20071e0028ec00e9600528001ce800a0c003760012f0006700022c000ba0003d00014000068000220000b000038000140000600002000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x52a9a265bb51a3348085539f3b99dd90b6cb44fe42228c50ec8446423029f471165b0724142e6de12aeb0771f02f05c1263a0720402bc9010aac064a0025a600df700523401dfe00ada003e5801630007d8002bf000f4800548001ce0009d0003500011c0005e0001f0000a00003400012000060000200000c0000400001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x454d69f8b50e380a6587e2cda7939cd087cde3a2b818a998a59c444d001c4fb0b89104a7c81dc7e0bcc404a1b81cd640b1fa04412019d0809b5c039f401572007df802de001094005f20021d800bf40043000175000810002c4000f0000510001b80009000030000100000580001c0000a00003000010000080000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x3774318bb8caec044c678211260e2c506038a286de10d2a06ef002d4b61252e0758782eb301264c072ee02c8181117c0682c0275e00ec28057d80206e00be1004520018f0008f00032d0011f00064c00230000c20004280016c0007a000290000e0000480001800008000028000100000600002000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x2a901129b9080e5e374451778189df2841d081b2be0b1da8481cc1cfbc0b8c80490281c9bc0b1e80449801a3d809f5c03c080167200854003118011f40068500259800d74004c8001b00009780034c0012400064000228000bc0003e00015000070000240000c00004000018000080000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x1f2050d58785ab38262c50feb906948c2b22a11854070e602d17811dce0705002bca810f1006814027a900f01005a280219c00c7200493001ab8009b00037d0013f80071800282000e10004e8001b0000960003300011800060000200000b000038000140000600002000010000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x15ea4893a883da24198110a76c0441e41b7ce0b00c045ea01b8d00ac62042e9019c8009dc803bec0169a008770032600129c006d40027d800e6c00530001db000a90003b80014e00075000288000e00004c0001a0000900003000010000060000200000c0000400001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0xec1b861c502826c105b4069c382a69810e0a06aa8029d101046c064a6026a100eb900592c0218800c87004a6001b6c00a0c003a80015280079c002b8000f7000578001ec000ac0003b00014800070000260000d000048000180000800003000010000080000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x9a1f03edc0197100a38304132819cec0a24a03f570188d00973c039d6015f90084b0031c40128c006df00287800ecc00562001f2000b30004000016c000800002d0000fc000580001e0000a80003800014000070000280000c0000400002000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x60bf826ea00f8a60629a026d580f30c05e720247600dfc0055480204e00c290048c801b1000a02003ad001580007d0002d2001030005c800210000ba00041000170000800002c0000f0000580001c0000a00004000018000080000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x3b498178d8094b403a4c016b5808ca403618014ae007dc002f80011d6006a900278800e980055c001f4000b580041800178000870003000011000060000210000b8000400001600008000030000100000600002000010000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x232000dcbc056280216d00ce4004f1001e2200b6b0044d0019c80099c0038f001500007b0002ce001040005e00021c000c000045000188000880003000011000060000200000c00004000018000080000400001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x1470007f2403124012e300738002be4010960063c00255000de000522001e4000b100040800176000870003080011400062000230000c8000440001800009000030000100000600002000010000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0xb8c80472c01b4400a64003f08017c4008ea003530013c00074c002ae000fb0005b800214000c0000450001880008c0003200012000060000240000c00004000018000080000400001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x67080275c00ef6005a800221000cc0004c0001c3000a68003d000166000820002f00011000062000230000c8000480001a00009000030000140000600002000010000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x38000153c0080200302001200006b00027a000ea000560001f4000b600042000180000880003200012000068000240000c00005000018000080000400001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x1e2800b5c0044200197000970003800014a000790002c0001000005e000220000c0000440001a00009000030000140000600003000010000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0xfe0005f000236000d20004d8001c8000a80003d000168000800002e00011000060000240000c000050000180000c0000400001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x85000318001260006c000280000ec000560001f0000b8000400001800009000030000140000600003000010000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x440001940009600037000140000740002c00010000058000200000c00004000018000080000400001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x230000d00004c0001c0000a00003c0001600008000030000100000600002000010000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,
 0x11800068000260000e000050000200000c00004000018000080000400001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001]
def u45 : ℕ :=
 0x55a9d261c2885be5e42e15f000fdd35b84fb3171495da9e8ddeac128c98bc48d3b6fe12ce6ce84570f2a29716ca2278e38419f5f0aca4e78376a64afc9e9f4b5096ce013cbfdbdde137bb5b8e366d85cd5bd0117d904468765dc88a8a0dab20a5af7460f860fb890a17294e584781d3573a93d068d93e3bddfe4e725a2985a16b7da97a9d8fd04a1fc93c0b0e16f6cd4ddc5f1d913d0185afb9cb02672aa47f0cd532e12c4f01613552d68368c9cca6b58f8563ca180c6a00ab5e17bd2366b43b2b491e6c8909d5cc2906ca1f9e59562aa59862b3926fe825a974596af288bc7af0ccca05554f6acc3ec616f6f4627516ff4fc8461483467e071fc82157056d14d258458b5c56ab818152668655bd21955ee641c7215488f1bdf352816ef92a6b649628fabea4db39d9543118edb70251c66ee5a22e8f057b0ec6d1b50a30b4afc06cc87f4767996c4f4dfdf5473a3b52fe4f8a6a3e8658974dc9f8c9e12e4acecb865b6bd620846892ce81b8dfae4bb47ee6b8398bbed5a8b773edba4ee9a4fa3423d6a477d5b61c65f26a55ed467a3581cf0c9c76b3a0cab740dc2a867c4505c108d5ebfdfedaea4c48583e8d79db47f093e8e9efae900e41700cf04a563b545366eac18f7f0454b2a7b733412484d62da4b65030927adb0581e1e806f246cdb4b08a63b779eef20271baa79ce767fab2479318ee78d07588b0ce9455f3988fe830abe5dc0be9ba2ed84dec201d812f55fd58c3b328f2ed7fc3d3b697b91f9ee35fc026199266d420b7f16fc2620130fe500335c48a38c72fffb3a522d7bde140b2484fe325f9cd6ad55f029ed928d8bc771330c77005d8d034c0e582f069660cdc18920b185bac54ade31c6d7097501409583bc231e909713cb4b6185ef02b10757c6e5e79a095655067bfaaf9fe4240628c0630fcb183f35f18d4dea9713c2e288e3c62dbe6df255a649b0e585e954cd4b8c93dc045e0fe9930b9ff70db34d3e2d960439d2c092c57ad39348ba57dee97437af34515853a81f4c73cab3077bc4e94c2ac29cd6768ff0eb8c797d2b1a1ff25a72b047c19130133a4eee63e669be1e4bfa79f7861f8b0c16ee76699f861d1d09734f1e64c00cb4a4fd1508567aeeaa13d3181d325d1e944fe76c2a250b0627386774b6e72af8acf4c39740857194f17f45e96c07d6b28350f430c9b71afd74222cd110296c41030fcdc7432c5fd2404a059af697a91cff233215b72e4b8cd868a642f1262c3a46fa5a8b58062b0fb7d1cbae797175fb38a09832cdab3b010140703ee4eb1c28fe5d14fa94187b7111525aa89eec4b4977d8baee48adcdc379455febcedc900d2e8447a0059b9836ff261426a88f09baea268cf30b622b745b897e03b61dc3f67a2fd329fa674f7e429e855f225eff3014a12e6ef00cb1d3ca739389194da79ebde76e9296ee2ae296dd3eefe9e93fc8902f805a0e2ab034563314db3ef20ccb7f93ae37aa01f79aa9d997ae39ab6ea91af9b280e6faf2c5da8a5bef12ccbebcdd81f3439e007a6513c4aa23e63b384e90717a6c2a96dec9660dbd18295340c2e59f5e4a1125e496629b38e73200a9657c697ead853754c38e71bb33f1b096c5c36d115ab7cc5e247ddc7653b9c5bf029cc80e533927c2282b7e5cb819958a2d97a1ba24e252f9d8101384a4ddb7a51f01c8817117b450923fdd0b0db5ebd40d4355214e40c70ec32b7ade115e40a4427018b05bfe058ea57e4242de021322d716fde169625c571e5be9af78fb636c041e88984e1df11e7f496565992cc9a584d4049e22a8effacdc8cfc315ec9edbd2e074b336af568e262521c6f677a612bd9215f2c913ea1c92cbcfb62d7e456cd5de992c30a609b080868b5e61d8c0d34cff9946ef1bcdb1344c0b542225978ef85b2bf8a4515739ffa08ddd44a5b54bded058a95086aea13501461cb13bf47483cdc5a0c86527f7ff8e881bb01779cc8ed19385647b83092d6cc06949633619e834059f891a2dc7ae311076947938967336f7d51213fafd5e91d1176153bcb6d75b3f5c5a4e6c641512335928ee991de6be43815b941711aeb05b0a6856696d142ba6be80984c29222510210ab1f4fe60aa433c90288ce4f9ee70848539f4259ae51826cd5d507775988c5f7c7c8df8c5eb7af4db66e493fce0ca65b322ad71a53335aad4bdd4c29b6d957ef89d8883aa743310edcf373dfc196aed1311f645b267b91adcfae356a1b9ac09282ccb4d2cc47b03e75305c57e0e6e693e07be67b0deca887bfcb3dbaa0c7ff70e7911caababbb9df1d7a0f742b2ff4636e33ef3bd309f85dd4d55553e92d1fef98abd709d0eedaf238352d45a18c507c779699a2fca9c639d7f82acbdb2b1fa31786446247f0349b1e01395e385a5f4f16085b251cee8677083858dc3ebd2ab22607c6e4b15eb444dd9d0703293d10b237b7b7480a5a7ad6aae331469d66d1cf904901d3c5825c8f81b148a0c69e4b07b2421c4728f75034893a1d3174a30a6b00a95605cb0b20b7b73db19cd64958ac6feb0af3d1e2660491d7a2961f9aca81ed7c320d101d8c3ca3ecfa4293f679e38879e3a16820f093603cf376db9c7b0fe04eedd6e75072ecb0d2d931e7b6501c26a198e9736d91ee403a9ab4c8d2bbcb55241fc51e1349bde179234a06b488b261c4eb791055975ff74fe59699efb03f749a61232ff6f46b0cac6ef058efbf57cf92358bc0b5d87b227bc16a8d5448548b275918e656e31325900cef753f4971aa65b0cf8e113cfe5560fae3899dfbff87bdb3faaf32bc94a5fca45cdb9d382c7a7afcab49d6784aad772f507db5564c505af4f8b2cddb6e6874d8381911a06df245a206858de4fa8a2a8afaf66da54dec076cc4c8ddb942e4715cbdba583bfa6a374d46239d3ab28c7993307b440fe04c3995cb0c32b41d6b28480c810bcbbc8fd5005c9f18b8a69eb083f881ae619f2a7634f02f1ef88a2ba3a4d9f9e0fc6a820e8bd8d382780d8466beb46b8fb8ec3ae5a94ded803d06bab98c0ab669baf4513eb6a3716145afeb4690b4bde9988dbb8f93a4a821faa5229a79d56cca341063e5398c0793e45b1b5a0b21eeaa19a418a3f3f3adde7d0f4c58c08f38948db02ff5fc69384c1754f95d6788c2e0624cb5023ed9e8079b54ef9e255d4f5952ff57ca2ac033ed39a94805f7b562d01f8c9d5a37a1ea695c3370925a98b4b737a60da3dda30d0382cc76f9bbc8acafc6eec90340ded7f7eeb2ba3d0ce4cdd357faf06b85e41d7645f510167866c82e96318d7afc8383fb6e7a55cdc95ddd651bb5b71469698b343b697a3cc3f18b012b5581818cdb2f30e9b8294bd8a64e6a91a5a3925978599605508f067c566dc680035ec84814aa523824bfa13bac00b538e9038db884ae1e5afad2edae1e701a7e5a21fdca4e464e86c2ded04abffcac6ec1fec2e904192022e9d3d9c64fbdcaca5c4a81856f17f9aa7115b6bdcaf796b188fa303afc7fa4b5c4e2e1f916fdaf08754fb3a9198c874b7c833f258853577bf58866b8de3d36184a5b08c76dfc42e251ca42ab397d1a913cfe22acbac32597d587b34a397b5b2469c3be7317a4a6f1549a73aa96ad907300d96bf7214ae1961890395e14eec76152f187437247cabdea1c47028cdaaddca57fac2e6a1a5f006c1577bd54c9dbab4374724d874fb273fa3819b0770457335055bd637c3ad2c0cbb925adc1249d1e8977c18e9d45f38c7230c90a924064c2edaa09b0090d76977756b51472666f2328d3944bf9e5e11b325ae4209e117c9b2e176d0452ec041d31b389543f452930171ef2d655a1036737d5a73a5bcecb85c02ba05519efe22961e66a6e56d9cd6033b72c3e43aad2ee64d161514790af44a7db14720c8f5d84d4744a85be8f17eb25eb670516f1d64d84f81006d8944d9a60a7ce632d64e0f396ea82adb776b47c7637cd7ef79b0747e9d8a55d7701e3b9031e5ff4f51037458f912905fdfaec8d3b2fbe23eb7fbb911fda4a1c88d8245a538be3826da8e85645db2b7497b594ad60c542afa35ae6a681bce79ccbf79af87fa4f18c62d8a26bedb8184aa37cbc824c455fde1400e7a005eebfd5d46b47a6bfab61245a6105861326265172856504dde09772f85efe5e83a95fe6bddb7f722f3370a7a45cf632d6bf24a9bccc50565370f980517ae822afb784a73bee79b115fd8d87943a93dbd591edb39a3244e94bb103fd0496f116d8ae9b7151286029c2c0c37db6b5fe5ec2c59a8d0ad2124dbf58701c024f84ccf4d7487a0147fe96b72675ae5c3d820ad2691253566b5ac34e39cc28a7fc32d681e6328ac817b10c5b3b71a4aa72a4255091243fd06609c59352dd72d2963f2e0aed554eff54d0089a7e8618aed5fafcc72c67c6febfd731b19332a8b3f0f7ec34ce5d6d84d8ab90df843b9ea442fc4ef08786a54feecbfa52db5acb299d6a273e9fa483087eb9e40ef1c17744c88431fe775211846d16b66689a82d20f787a265c37e8d4de35dc8f3f34bc807931ebcbf0246070692e131245a61348788a6d4f8c4dd011a67ead3598509581d5ee5df5a6dc1aee42e5e518158a0ddb1a209f94355571f3d31bcea722636d5682be662ef02a4fd9b0845629d6ccf3a8a9b0335fcb61fa1c35ccd1808cf92cc095ef01d4cf6052a81c9b311136b1307b20c271715f7220e1e6ff9032b241204e30f6a0d149a4602bdfca9bc6693643158d9ff8c30fea5f83e0bb54d0810d0e622c51620cbf517c6a36361d19c7ce9c5024d791d236152ca881b1b0f8d62e027822d09b5dd1fcceab1947acbf9c3a4786b649e0e708dcf21f81f265fd6ba77d2474d49bd7fa441859bff32efb645edbcbf4411a20487a24b83696a3bbf791a7f419ebc03cb6df74f922df1a141ee9e3e22d8f0bd07e67ba6f39ecfed8f15da69582f7db44d87049c3d8ba9bbccc640c5e2869ef45533836e33461b1d91f20c18bf072f501454424d40561bacdfc72c9a84122d4a0bb26344abf5328e24303e934a5985eacd539d4d18fb37e7d62979cb6df3b6e533bfc1dc5ddfb3657526ca307319aaf50f66eb77dc37a3e0856ec84
set_option maxRecDepth 100000 in
theorem tab_ok : check 46 80 (2 ^ 360 + 1) 57640 (2 ^ 57640) u45 [[],tab2,tab3,tab4]=true:=by decide +kernel
end ShrincsGolfCandidate.Match.Pair
end ExtractedPairTab
section ExtractedPairUse
open Finset BigOperators
namespace ShrincsGolfCandidate.Match.Pair
def tab : ℕ → List ℕ
 | 2=>tab2 | 3=>tab3 | 4=>tab4 | _=>[]
section
variable {R : Type*} [Fintype R] [DecidableEq R]
theorem pair_law {b : ℕ} (hR : Fintype.card R=2 ^ b) {t : ℕ} (ht : t < (tab b).length) {T : ℕ} (hT : T < 80) :
    pT R ((t + 1) / 2) (t / 2) (T + 1) ≤ (ent (tab b)[t] T : ℝ) / 2 ^ 20:=by
  rw [pT_congr (S:=Fin (2 ^ b)) (by simpa using hR)]
  match b,ht with
  | 0,h | 1,h | _ + 5,h=>simp [tab] at h
  | 2,h=>exact check_sound tab_ok 1 (by simp) t h T hT
  | 3,h=>exact check_sound tab_ok 2 (by simp) t h T hT
  | 4,h=>exact check_sound tab_ok 3 (by simp) t h T hT
theorem pT_anti [Nonempty R] {s t : ℕ} (h : s ≤ t) (T : ℕ) :
    pT R ((t + 1) / 2) (t / 2) T ≤ pT R ((s + 1) / 2) (s / 2) T:=by
  rw [← pr_cntP (n:=(t + 1) / 2) (m:=t / 2) le_rfl le_rfl,
    ← pr_cntP (n:=(t + 1) / 2) (m:=t / 2) (t:=s) (by omega) (by omega)]
  exact pr_mono fun p hp=>(cntP_mono h _ _).trans_lt hp
end
end ShrincsGolfCandidate.Match.Pair
end ExtractedPairUse
section BirchFourth
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Finset BigOperators
namespace ShrincsGolfCandidate.Match.Fourth

variable {R : Type*} [Fintype R] [Nonempty R]
/-- The fourth central moment for independent centered draws from a finite type. -/
theorem iid_fourth (h : R → ℝ) (h0 : 𝔼 r, h r = 0) : ∀ n : ℕ,
    𝔼 f : Fin n → R, (∑ i, h (f i)) ^ 4 =
      n * (𝔼 r, h r ^ 4) + 3*n*((n:ℝ)-1)*(𝔼 r,h r ^ 2)^2
  | 0 => by simp
  | n+1 => by
    obtain ⟨a,b⟩ := iid_sq h h0 n
    have ih := iid_fourth h h0 n
    have split : 𝔼 f : Fin (n+1) → R, (∑ i, h (f i)) ^ 4 =
        𝔼 x : R, 𝔼 f : Fin n → R, (h x + ∑ i,h (f i)) ^ 4 := by
      rw [← ex_equiv (Fin.consEquiv fun _ : Fin (n + 1) => R),ex_prod]
      refine expect_congr rfl fun x _ => expect_congr rfl fun f _ => ?_
      rw [Fin.sum_univ_succ]
      simp [Fin.consEquiv]
    let m₃ := 𝔼 f : Fin n → R, (∑ i,h (f i)) ^ 3
    have step : ∀ x : R, 𝔼 f : Fin n → R, (h x + ∑ i,h (f i)) ^ 4 =
         h x ^ 4 + h x ^ 2 * (6*n*(𝔼 r,h r ^ 2)) + h x * (4*m₃) +
         (n * (𝔼 r,h r ^ 4) + 3*n*((n:ℝ)-1)*(𝔼 r,h r ^ 2)^2) := by
      intro x
      have expn (u v : ℝ) : (u+v)^4 = u^4 + (4*u^3)*v + (6*u^2)*v^2 +
          (4*u)*v^3 + v^4 := by ring
      simp only [expn (h x),expect_add_distrib,Fintype.expect_const,← mul_expect,a,b,ih]
      unfold m₃
      ring
    rw [split]
    simp only [step,expect_add_distrib,Fintype.expect_const,← expect_mul,h0]
    push_cast
    ring

variable [DecidableEq R]
noncomputable def kernel (r x : R) : ℝ :=
  (if x=r then 1 else 0) - 1 / Fintype.card R
noncomputable def q (R : Type*) [Fintype R] : ℝ :=
  1 / (Fintype.card R : ℝ) * (1-1/Fintype.card R)

lemma cent (r : R) : 𝔼 x, kernel r x = 0 := by
  simp only [kernel]
  rw [expect_sub_distrib,ex_hit,Fintype.expect_const,sub_self]
omit [Nonempty R] in
lemma symm (r x : R) : kernel r x = kernel x r := by
  unfold kernel
  simp only [eq_comm]
lemma cent' (x : R) : 𝔼 r, kernel r x = 0 := by
  simp only [symm _ x]
  exact cent x
lemma square (r : R) : 𝔼 x, kernel r x ^ 2 = q R := by
  have eq (x : R) : kernel r x ^ 2 =
      (1-2/(Fintype.card R:ℝ)) * (if x=r then (1:ℝ) else 0) + 1/(Fintype.card R:ℝ)^2 := by
    simp only [kernel]
    split_ifs <;> ring
  simp only [eq]
  rw [expect_add_distrib,← mul_expect,ex_hit,Fintype.expect_const]
  unfold q
  ring
lemma square' (x : R) : 𝔼 r, kernel r x ^ 2 = q R := by
  simp only [symm _ x]
  exact square x
lemma fourth (r : R) : 𝔼 x, kernel r x ^ 4 ≤ q R := by
  rw [← square r]
  apply expect_le_expect
  intro x _
  have one : (1:ℝ) ≤ Fintype.card R := by exact_mod_cast Fintype.card_pos (α:=R)
  have h : (0:ℝ) ≤ 1/Fintype.card R := by positivity
  have h' : (1:ℝ)/Fintype.card R ≤ 1 := by exact one_div_le_one_div_of_le zero_lt_one one |>.trans (by norm_num)
  have hh : -1 ≤ kernel r x ∧ kernel r x ≤ 1 := by unfold kernel; split_ifs <;> constructor <;> linarith
  have m : kernel r x ^ 2 ≤ 1 := by nlinarith [hh.1,hh.2]
  nlinarith [mul_nonneg (sq_nonneg (kernel r x)) (sub_nonneg.mpr m)]

variable {m : ℕ}

noncomputable def col (g : Fin m → R) (r : R) : ℝ := ∑ j,kernel r (g j)
noncomputable def varCol (g : Fin m → R) : ℝ := 𝔼 r, (col g r)^2

lemma col_cent (g : Fin m → R) : 𝔼 r, col g r = 0 := by
  unfold col
  rw [expect_sum_comm]
  simp [cent']

lemma var_mean (m : ℕ) : 𝔼 g : Fin m → R, varCol g = m * q R := by
  unfold varCol col
  rw [expect_comm]
  have e (r : R) : 𝔼 g : Fin m → R, (∑ j, kernel r (g j)) ^ 2 = m * q R := by
    rw [(iid_sq (kernel r) (cent r) m).2,square]
  simp only [e,Fintype.expect_const]

lemma col_cov (g : Fin m → R) (x : R) :
    𝔼 r, (col g r * kernel r x) = col g x / Fintype.card R := by
  have sp (r : R) : col g r * kernel r x =
      (if r=x then col g x else 0) - col g r * (1/Fintype.card R) := by
    unfold kernel
    by_cases h : x=r
    · subst r; simp; ring
    · simp [h, Ne.symm h]
  simp only [sp]
  rw [expect_sub_distrib,← expect_mul,col_cent,zero_mul,sub_zero,
    Fintype.expect_eq_sum_div_card]
  simp

lemma var_step (g : Fin m → R) (x : R) :
    varCol (Fin.cons x g : Fin (m+1) → R) =
    varCol g + q R + (2/(Fintype.card R : ℝ)) * col g x := by
  have sp (r : R) : col (Fin.cons x g : Fin (m+1) → R) r ^ 2 =
      col g r ^ 2 + kernel r x ^ 2 + 2 * (col g r * kernel r x) := by
    have e : col (Fin.cons x g : Fin (m+1) → R) r = kernel r x + col g r := by
      unfold col
      rw [Fin.sum_univ_succ]
      simp
    rw [e]
    ring
  unfold varCol
  simp only [sp]
  rw [expect_add_distrib,expect_add_distrib,← mul_expect,square',col_cov]
  ring

lemma var_sq (m : ℕ) :
    𝔼 g : Fin m → R, varCol g ^ 2 =
      ((m:ℝ)*q R)^2 + 2*m*((m:ℝ)-1)*q R/(Fintype.card R:ℝ)^2 := by
  induction m with
  | zero => simp [varCol,col]
  | succ m ih =>
    let c := (Fintype.card R : ℝ)
    have split : 𝔼 g : Fin (m+1) → R, varCol g ^ 2 =
        𝔼 g : Fin m → R, 𝔼 x : R, (varCol g + q R + (2/c)*col g x)^2 := by
      rw [← ex_equiv (Fin.consEquiv fun _ : Fin (m + 1) => R),ex_prod,expect_comm]
      refine expect_congr rfl fun g _ => expect_congr rfl fun x _ => ?_
      change varCol (Fin.cons x g : Fin (m+1) → R) ^ 2 = _
      rw [var_step]
    have step (g : Fin m → R) :
        𝔼 x, (varCol g + q R + (2/c)*col g x)^2 =
        varCol g ^ 2 + (2*q R + 4/c^2) * varCol g + (q R)^2 := by
      have e (x : R) : (varCol g + q R + (2/c)*col g x)^2 =
          (varCol g + q R)^2 + (4*(varCol g + q R)/c)*col g x + (4/c^2)*col g x ^ 2 := by ring
      simp only [e,expect_add_distrib,Fintype.expect_const,← mul_expect,col_cent]
      unfold varCol
      ring
    rw [split]
    simp only [step]
    rw [expect_add_distrib,expect_add_distrib,← mul_expect,Fintype.expect_const,ih,var_mean]
    unfold c
    push_cast
    ring

omit [DecidableEq R] in
lemma q_nonneg : 0 ≤ q R := by
  have one : (1:ℝ) ≤ Fintype.card R := by exact_mod_cast Fintype.card_pos (α:=R)
  have h : (1:ℝ)/Fintype.card R ≤ 1 := (one_div_le_one_div_of_le zero_lt_one one).trans (by norm_num)
  exact mul_nonneg (by positivity) (sub_nonneg.mpr h)

lemma col_fourth (m : ℕ) :
    𝔼 g : Fin m → R, 𝔼 r, (col g r)^4 ≤ m*q R + 3*((m:ℝ)*q R)^2 := by
  rw [expect_comm]
  have hc : 𝔼 _ : R, ((m:ℝ)*q R + 3*((m:ℝ)*q R)^2) = m*q R + 3*((m:ℝ)*q R)^2 := Fintype.expect_const _
  rw [← hc]
  apply expect_le_expect
  intro r _
  unfold col
  rw [iid_fourth (kernel r) (cent r),square]
  nlinarith [mul_le_mul_of_nonneg_left (fourth r) (Nat.cast_nonneg (α:=ℝ) m),
       mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sq_nonneg (q R))]

theorem cnt_fourth (n m : ℕ) :
    𝔼 p : (Fin n → R) × (Fin m → R), ((cnt p.1 p.2 : ℝ) - n*m/Fintype.card R)^4 ≤
    n*m*q R + 3*(n*m*q R)^2 + 6*(n*m:ℝ)^2*q R/(Fintype.card R:ℝ)^2 := by
  let c := (Fintype.card R : ℝ)
  have repr (p : (Fin n → R) × (Fin m → R)) :
      (cnt p.1 p.2 : ℝ) - n*m/Fintype.card R = ∑ i,col p.2 (p.1 i) := by
    have e : (cnt p.1 p.2 : ℝ) = ∑ i,∑ j,if p.2 j=p.1 i then (1 : ℝ) else 0 := by
      rw [← Fintype.sum_prod_type' (f := fun i j => if p.2 j = p.1 i then (1 : ℝ) else 0), sum_boole]
      simp only [cnt,eq_comm]
    simp only [col,kernel,sum_sub_distrib,e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  simp only [repr]
  rw [ex_prod,expect_comm]
  have e (g : Fin m → R) :
      𝔼 f : Fin n → R, (∑ i,col g (f i))^4 =
       n*(𝔼 r, (col g r)^4) + (3*n*((n:ℝ)-1))*varCol g ^2 :=
    iid_fourth (col g) (col_cent g) n
  simp only [e]
  rw [expect_add_distrib,← mul_expect,← mul_expect,var_sq]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (col_fourth (R:=R) m)
    (Nat.cast_nonneg n)) _).trans ?_
  have hq : 0 ≤ q R := q_nonneg
  have hnm : 0 ≤ (n:ℝ)*((n:ℝ)-1) := by
    cases n with
    | zero => simp
    | succ n => push_cast; simp; positivity
  have h₁ : 0 ≤ 6*(n:ℝ)*m^2*q R/c^2 := by positivity
  have h₂ : 0 ≤ 6*((n:ℝ)*(n-1))*m*q R/c^2 := by positivity
  unfold c at h₁ h₂
  apply sub_nonneg.mp
  convert add_nonneg h₁ h₂ using 1
  ring

/-- Cantelli's inequality applied to the squared deviation. This is most
    useful beyond the central band of the original variance estimate. -/
theorem tail (n m T : ℕ) (μ v a : ℝ)
    (hμ : μ = n*m/Fintype.card R)
    (hv : v = n*m*q R)
    (ha : a = v * (2*v + 1 + 6*n*m/(Fintype.card R:ℝ)^2))
    (hT : (T:ℝ)-1 < μ) (hvT : v < (μ-T+1)^2) :
    pT R n m T ≤ a / (a + ((μ-T+1)^2 - v)^2) := by
  let Y := fun p : (Fin n → R) × (Fin m → R) => ((cnt p.1 p.2:ℝ)-μ)^2 - v
  have v0 : 0 ≤ v := by
    rw [hv]
    have := q_nonneg (R:=R)
    positivity
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have h2 := (cnt_var (R:=R) n m).2
  rw [← hμ] at h2
  have e : μ*(1-1/Fintype.card R) = v := by rw [hμ,hv,q]; ring
  rw [e] at h2
  have h4 := cnt_fourth (R:=R) n m
  rw [← hμ] at h4
  have yc : 𝔼 p, Y p = 0 := by
    unfold Y
    rw [expect_sub_distrib,h2,Fintype.expect_const,sub_self]
  have ys : 𝔼 p, Y p ^ 2 ≤ a := by
    have split (p : (Fin n → R) × (Fin m → R)) :
        Y p ^ 2 = ((cnt p.1 p.2:ℝ)-μ)^4 - (2*v)*((cnt p.1 p.2:ℝ)-μ)^2 + v^2 := by
      unfold Y
      ring
    simp only [split]
    rw [expect_add_distrib,expect_sub_distrib,← mul_expect,h2,Fintype.expect_const]
    refine (add_le_add_left (sub_le_sub h4 le_rfl) _).trans ?_
    rw [ha,hv]
    exact le_of_eq (by ring)
  let d := (μ-T+1)^2 - v
  have hd : 0 < d := sub_pos.mpr hvT
  have hd' : 0 < d + a / d := by positivity
  have core : pT R n m T ≤ 𝔼 p, ((a/d)^2 + (2*(a/d))*Y p + Y p^2)/(d+a/d)^2 := by
    refine ex_le_ex fun p => ?_
    have e : (a/d)^2 + (2*(a/d))*Y p + Y p^2 = (Y p + a/d)^2 := by ring
    rw [e]
    split_ifs with h
    · rw [le_div_iff₀ (by positivity), one_mul]
      have hcnt : (cnt p.1 p.2:ℝ)+1 ≤ T := by exact_mod_cast h
      have hy : d ≤ Y p := by
        unfold d Y
        rw [← neg_sq ((cnt p.1 p.2:ℝ)-μ)]
        exact sub_le_sub (pow_le_pow_left₀ (by linarith : 0 ≤ μ-T+1)
          (by linarith : μ-T+1 ≤ -((cnt p.1 p.2:ℝ)-μ)) 2) le_rfl
      exact pow_le_pow_left₀ hd'.le (by linarith) 2
    · positivity
  refine core.trans ?_
  rw [← expect_div,expect_add_distrib,expect_add_distrib,← mul_expect,yc,Fintype.expect_const]
  refine (div_le_div_of_nonneg_right (add_le_add_right ys _) (by positivity)).trans ?_
  change _ ≤ a/(a+d^2)
  have dn : a+d^2 ≠ 0 := by positivity
  apply le_of_eq
  field_simp
  ring

end ShrincsGolfCandidate.Match.Fourth


end BirchFourth
section ExtractedCostEval
open Finset BigOperators
namespace ShrincsGolfCandidate.Match.Cost
open Shp Pair
noncomputable def fn {β : Type} (n : ℕ) (k : ℕ → β) : β := Nat.rec (motive:=fun _ => β) (k 0) (fun m _=>k m) (Nat.add n 1)
theorem fn_eq {β : Type} (n : ℕ) (k : ℕ → β) : fn n k=k n:=rfl
def S : ℕ := 0x10000000000000000
def W : ℕ := 4294967296
inductive Pl
 | nil
 | cons (p g : ℕ) (t : Pl)
def up (a b : ℕ) : ℕ := Nat.succ (Nat.div (Nat.mul a b) S)
noncomputable def pts (key : ℕ → ℕ → ℕ) (z : ℕ) (Bs : List ℕ) : ℕ → ℕ → ℕ → List ℕ → Pl :=
 List.rec (motive:=fun _ => ℕ → ℕ → ℕ → List ℕ → Pl) (fun _ _ _ _ => .nil)
  (fun b _ ih j x a As=>fn (up (up x a) b) fun g=>fn (key j j) fun p => .cons p g
   (List.rec (motive := fun _ => Pl) .nil (fun a' as _ => fn (up x z) fun x => fn (up (up x a') b) fun g =>
    fn (key (Nat.succ j) j) fun p => .cons p g (fn (up x z) fun x => fn (Nat.succ j) fun j => ih j x a' as)) As)) Bs
noncomputable def thin (D : ℕ) (l : Pl) : ℕ → ℕ → Pl :=
 Pl.rec (motive:=fun _ => ℕ → ℕ → Pl) (fun _ _ => .nil)
  (fun p g _ ih s n => fn (Nat.succ s) fun s' => cond (Nat.beq s n)
   (.cons p g (fn (Nat.add s' (Nat.div s D)) fun n => ih s' n)) (ih s' n)) l
noncomputable def dropP (X : ℕ) (l : Pl) : Pl :=
 Pl.rec (motive:=fun _=>Pl) .nil (fun p g t ih=>cond (Nat.ble p X) ih (.cons p g t)) l
noncomputable def lastG (l : Pl) : ℕ → ℕ :=
 Pl.rec (motive:=fun _ => ℕ → ℕ) (fun d=>d) (fun _ g _ ih _=>ih g) l
noncomputable def headP (l : Pl) : ℕ := Pl.rec (motive:=fun _ => ℕ) S (fun p _ _ _=>p) l
noncomputable def one (v g q acc : ℕ) (k : ℕ → ℕ → ℕ) : ℕ :=
 fn v fun v=>cond (Nat.blt v q) (fn (Nat.add acc (Nat.mul g (Nat.sub q v))) fun acc=>k v acc) (k q acc)
noncomputable def run (u : ℕ → ℕ) (gE : ℕ) (l : Pl) : ℕ → ℕ → ℕ :=
 Pl.rec (motive:=fun _ => ℕ → ℕ → ℕ) (fun q acc=>Nat.add acc (Nat.mul q gE)) (fun p g _ ih q acc=>one (u p) g q acc ih) l
noncomputable def run1 (u : ℕ → ℕ) (gE pc : ℕ) (cs l : Pl) : ℕ → ℕ → ℕ :=
 Pl.rec (motive:=fun _ => ℕ → ℕ → ℕ) (run u gE cs)
  (fun p g _ ih q acc=>cond (Nat.blt p pc) (one (u p) g q acc ih) (run u gE cs q acc)) l
noncomputable def run0 (u : ℕ → ℕ) (gE pc T : ℕ) (cs : Pl) (rs : List ℕ) : Pl→ ℕ → ℕ → ℕ :=
 List.rec (motive:=fun _=>Pl→ ℕ → ℕ → ℕ) (run1 u gE pc cs)
  (fun r _ ih l=>Pl.rec (motive:=fun _ => ℕ → ℕ → ℕ) (run u gE cs)
   (fun p g t _ q acc=>cond (Nat.blt p pc)
    (one (u p) g q acc fun q acc=>one (Nat.mul (ent r T) 4096) g q acc (ih t)) (run u gE cs q acc)) l) rs
noncomputable def cheb (X c1 p : ℕ) : ℕ := cond (Nat.ble p X) W
 (fn (Nat.mul p c1) fun v=>fn (Nat.sub p X) fun d=>Nat.succ (Nat.div (Nat.mul v W) (Nat.add v (Nat.mul d d))))
noncomputable def feeFour (X c1 p : ℕ) : ℕ :=
  fn (Nat.mul p c1) fun v =>
  fn (Nat.sub p X) fun d =>
  fn (Nat.mul d d) fun D =>
  cond (Nat.ble D v) W
   (fn (Nat.succ c1) fun c =>
    fn (Nat.mul v (Nat.add (Nat.add (Nat.mul 2 v) (Nat.mul 6 p)) (Nat.mul c c))) fun a =>
    fn (Nat.sub D v) fun u =>
    Nat.succ (Nat.div (Nat.mul a W) (Nat.add a (Nat.mul u u))))
noncomputable def jointFee (X c1 p : ℕ) : ℕ :=
  fn (cheb X c1 p) fun l => fn (feeFour X c1 p) fun r =>
  cond (Nat.ble l r) l r
noncomputable def cells (c gE D M : ℕ) (rs : List ℕ) (G : Pl) (vs : List ℕ) : ℕ → ℕ → Pl→ Pl→ Bool :=
 List.rec (motive:=fun _ => ℕ → ℕ → Pl→ Pl→ Bool) (fun _ _ _ _=>true)
  (fun v _ ih T pv l cs=>fn (Nat.mul (Nat.pred T) c) fun X=>fn (Nat.add X (Nat.add (Nat.div X 8) (Nat.add (Nat.mul 16 c) M))) fun thr =>
   (fun (l cs : Pl)=>fn (headP cs) fun pc =>
    cond (Nat.ble pv v) (cond (Nat.ble
     (cond (Nat.ble T 80) (run0 (jointFee X (Nat.pred c)) gE pc (Nat.pred T) cs rs G W 0) (run1 (jointFee X (Nat.pred c)) gE pc cs l W 0))
     (Nat.mul v W)) (fn (Nat.add T (cond (Nat.blt T D) 1 (Nat.div T D))) fun T=>ih T v l cs) false) false)
    (dropP X l) (dropP thr cs)) vs
def expd (D : ℕ) : List ℕ → ℕ → ℕ → List ℕ
 | [],_,_=>[]
 | v :: vs,T,k=>List.replicate k v ++ expd D vs (T + (if T < D then 1 else T / D)) (if T < D then 1 else T / D)
def full (D : ℕ) (vs : List ℕ) : List ℕ := S :: expd D vs 1 1
def prow (b : ℕ) : List ℕ := (tab b).tail.tail
noncomputable def grid (key : ℕ → ℕ → ℕ) (z C : ℕ) (A B : List ℕ) : Pl :=
 pts key z (B.tail.take C) 1 (up z z) (A.getD 1 0) (A.tail.tail.take (C - 1))
noncomputable def lev (z b C : ℕ) (A B vs : List ℕ) : Bool :=
 Nat.blt C A.length && Nat.blt C B.length && Nat.blt 0 C &&
   (fun G => fn (lastG G 0) fun gE => cells (2 ^ b) gE 200 (match b with | 4 => 2026 | 3 => 901 | 2 => 401 | _ => 0)
     (prow b) G vs 1 S G (thin 48 G 2 2)) (grid Nat.mul z C A B)
end ShrincsGolfCandidate.Match.Cost
end ExtractedCostEval
section ExtractedCostSound
open Finset BigOperators
namespace ShrincsGolfCandidate.Match.Cost
open Shp Pair
theorem S_pos : (0 : ℝ) < S:=by norm_num [S]
theorem W_pos : (0 : ℝ) < W:=by norm_num [W]
theorem up_ge {x y : ℝ} {a b : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : x * S ≤ a) (hb : y * S ≤ b) : x * y * S ≤ up a b:=by
  have h1 : (a * b : ℝ) ≤ S * (up a b : ℕ):=by
    have : a * b < S * (a * b / S + 1):=Nat.lt_mul_div_succ _ (by decide)
    exact_mod_cast this.le
  have h2 : x * S * (y * S) ≤ a * b:=mul_le_mul ha hb (mul_nonneg hy S_pos.le) (Nat.cast_nonneg _)
  have : S * (x * y * S) ≤ (S : ℝ) * (up a b : ℕ):=by nlinarith
  exact le_of_mul_le_mul_left this S_pos
section pts
variable (key : ℕ → ℕ → ℕ) (E : ℕ) (G P : ℕ → ℝ)
def Ky (s : ℕ) : ℕ := key ((s + 1) / 2) (s / 2)
def Okp : ℕ → Pl→ Prop
 | _,.nil=>True
 | p0,.cons p g t=>(∃ s ≤ E,p=Ky key s∧G s * S ≤ g)∧p0 < p∧Okp p t
def Sq : ℕ → Pl→ Prop
 | t,.nil=>t=E + 1
 | t,.cons p g l=>t ≤ E∧p=Ky key t∧G t * S ≤ g∧Sq (t + 1) l
noncomputable def Dd (s : ℕ) : ℝ := ∑ t ∈ Ico s E,P t * (G (t + 1) - G t)
def Inv (R s q acc : ℕ) : Prop:=(acc : ℝ) + W * S * (Dd E G P s + q / W * G s) ≤ R
variable {key E G P}
theorem Okp.mono {p0 p1 : ℕ} (h : p0 ≤ p1) : ∀ {l},Okp key E G p1 l→ Okp key E G p0 l
  | .nil,_=>trivial
  | .cons _ _ _,⟨a,b,c⟩=>⟨a,h.trans_lt b,c⟩
theorem ok_head {p0 p : ℕ} : ∀ {l},Okp key E G p0 l→ p < headP l→ Okp key E G p l
  | .nil,_,_=>trivial
  | .cons _ _ _,⟨a,_,c⟩,h=>⟨a,h,c⟩
theorem dropP_ok (X : ℕ) : ∀ {l p0},Okp key E G p0 l→ Okp key E G p0 (dropP X l)
  | .nil,_,_=>trivial
  | .cons p g t,p0,h=>by
    change Okp key E G p0 (cond (Nat.ble p X) (dropP X t) (.cons p g t))
    cases Nat.ble p X
    · exact h
    · exact dropP_ok X (h.2.2.mono h.2.1.le)
theorem Sq.okp (hK : ∀ s,2 ≤ s→ Ky key s < Ky key (s + 1)) : ∀ {l t p0},2 ≤ t→ p0 < Ky key t→ Sq key E G t l→ Okp key E G p0 l
  | .nil,_,_,_,_,_=>trivial
  | .cons _ _ _,t,_,ht,hp,⟨a,b,c,d⟩=>⟨⟨t,a,b,c⟩,b ▸ hp,Sq.okp hK (by omega) (b ▸ hK t ht) d⟩
theorem thin_ok (hK : ∀ s,2 ≤ s→ Ky key s < Ky key (s + 1)) (D : ℕ) : ∀ {l t p0} (n : ℕ),2 ≤ t→ p0 < Ky key t→
    Sq key E G t l→ Okp key E G p0 (thin D l t n)
  | .nil,_,_,_,_,_,_=>trivial
  | .cons p g l,t,p0,n,ht,hp,⟨a,b,c,d⟩=>by
    change Okp key E G p0 (cond (Nat.beq t n) (.cons p g (thin D l (t + 1) (t + 1 + t / D))) (thin D l (t + 1) n))
    cases Nat.beq t n
    · exact thin_ok hK D n (by omega) (hp.trans (hK t ht)) d
    · exact ⟨⟨t,a,b,c⟩,b ▸ hp,thin_ok hK D _ (by omega) (b ▸ hK t ht) d⟩
theorem lastG_ok : ∀ {l t} (d : ℕ),Sq key E G t l→ (G E * S ≤ d∧t=E + 1∨t ≤ E)→ G E * S ≤ lastG l d
  | .nil, t, d, h, h' => by
    have : t=E + 1:=h
    rcases h' with h' | h'
    · exact h'.1
    · omega
  | .cons p g l,t,d,⟨a,_,c,e⟩,_=>by
    refine lastG_ok (l:=l) g e ?_
    by_cases ht : t=E
    · subst ht; exact Or.inl ⟨c,rfl⟩
    · exact Or.inr (by omega)
variable (hG : ∀ t < E,G t ≤ G (t + 1)) (hP : ∀ s t,s ≤ t→ P t ≤ P s)
include hG hP in
theorem Dd_step {s s' : ℕ} (h : s ≤ s') (hs' : s' ≤ E) {c : ℝ} (hc : P s ≤ c) :
    Dd E G P s ≤ c * (G s' - G s) + Dd E G P s' := by
  unfold Dd
  rw [← sum_Ico_consecutive _ h hs']
  refine add_le_add_left ?_ _
  rw [← sum_Ico_sub G h,mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [mem_Ico] at ht
  exact mul_le_mul_of_nonneg_right ((hP s t ht.1).trans hc) (sub_nonneg.2 (hG t (by omega)))
include hG hP in
theorem one_ok {s s' v g q acc : ℕ} {k : ℕ → ℕ → ℕ} (h : s ≤ s') (hs' : s' ≤ E) (hq : P s ≤ q / W) (hv : P s' ≤ v / W)
    (hg : G s' * S ≤ g) (hk : ∀ s'' q' acc' : ℕ, s'' ≤ s' → P s'' ≤ q' / W → Inv E G P (k q' acc') s'' q' acc') :
    Inv E G P (one v g q acc k) s q acc:=by
  have e : one v g q acc k=cond (Nat.blt v q) (k v (acc + g * (q - v))) (k q acc):=rfl
  rw [e]
  cases hb : Nat.blt v q
  · exact hk s q acc h hq
  · have hvq : v < q:=Nat.le_of_ble_eq_true hb
    have h1 := hk s' v (acc + g * (q - v)) le_rfl hv
    have h2 := Dd_step hG hP h hs' hq
    unfold Inv at h1 ⊢
    refine le_trans ?_ h1
    have w:=W_pos
    have h3 : W * S * Dd E G P s ≤ W * S * (q / W * (G s' - G s) + Dd E G P s') :=
      mul_le_mul_of_nonneg_left h2 (by have:=S_pos; positivity)
    have h4 : (W : ℝ) * S * (q / W * (G s' - G s) + Dd E G P s') = q * (G s' * S) - q * (G s * S) + W * S * Dd E G P s' := by
      field_simp
    have h5 : (W : ℝ) * S * (q / W * G s)=q * (G s * S):=by field_simp
    have h6 : (W : ℝ) * S * (v / W * G s') = v * (G s' * S) := by field_simp
    have h7 : ((q : ℝ) - v) * (G s' * S) ≤ (q - v) * g :=
      mul_le_mul_of_nonneg_left hg (sub_nonneg.2 (by exact_mod_cast hvq.le))
    rw [mul_add,mul_add,h5,h6]
    push_cast [Nat.cast_sub hvq.le]
    nlinarith
variable {u : ℕ → ℕ} {gE : ℕ} (hu : ∀ s ≤ E,P s ≤ u (Ky key s) / W) (hE : G E * S ≤ gE)
  (hK' : ∀ s t, Ky key s < Ky key t → s ≤ t)
include hG hP hu hE hK' in
theorem run_ok : ∀ (l : Pl) (p0 s q acc : ℕ),Okp key E G p0 l→ Ky key s ≤ p0→ s ≤ E→ P s ≤ q / W→
   Inv E G P (run u gE l q acc) s q acc
 | .nil,p0,s,q,acc,_,_,hs,hq=>by
   have h:=Dd_step hG hP hs le_rfl hq
   have e : run u gE .nil q acc=acc + q * gE:=rfl
   have e2 : Dd E G P E=0:=by simp [Dd]
   have w:=W_pos
   rw [e2,add_zero] at h
   unfold Inv
   rw [e]; push_cast
   have h3 : (W : ℝ) * S * (Dd E G P s + q / W * G s) ≤ W * S * (q / W * G E) :=
     mul_le_mul_of_nonneg_left (by linarith) (by have:=S_pos; positivity)
   have h4 : (W : ℝ) * S * (q / W * G E)=q * (G E * S):=by field_simp
   have h5 : (q : ℝ) * (G E * S) ≤ q * gE:=mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
   linarith
 | .cons p g t,p0,s,q,acc,⟨⟨s',a,b,c⟩,d,e⟩,hp,hs,hq=>by
   have hss : s ≤ s' := hK' s s' (by rw [← b]; omega)
   refine one_ok hG hP (s' := s') hss a hq (by rw [b]; exact hu s' a) c fun s'' q' acc' h1 h2 => ?_
   by_cases h3 : Ky key s'' ≤ p
   · exact run_ok t p s'' q' acc' e h3 (by omega) h2
   · exact absurd (hK' s' s'' (by rw [← b]; omega)) (by
       intro h4
       have : s'' = s' := by omega
       exact h3 (by rw [this,b]))
include hG hP hu hE hK' in
theorem run1_ok (cs : Pl) : ∀ (l : Pl) (p0 s q acc : ℕ),Okp key E G p0 l→ Okp key E G p0 cs→ Ky key s ≤ p0→ s ≤ E→
   P s ≤ q / W→ Inv E G P (run1 u gE (headP cs) cs l q acc) s q acc
 | .nil, p0, s, q, acc, _, hc, hp, hs, hq => run_ok hG hP hu hE hK' cs p0 s q acc hc hp hs hq
 | .cons p g t,p0,s,q,acc,⟨⟨s',a,b,c⟩,d,e⟩,hc,hp,hs,hq=>by
   change Inv E G P (cond (Nat.blt p (headP cs)) (one (u p) g q acc (run1 u gE (headP cs) cs t)) (run u gE cs q acc)) s q acc
   cases hb : Nat.blt p (headP cs)
   · exact run_ok hG hP hu hE hK' cs p0 s q acc hc hp hs hq
   · have hc' := ok_head hc (Nat.le_of_ble_eq_true hb)
     have hss : s ≤ s' := hK' s s' (by rw [← b]; omega)
     refine one_ok hG hP (s' := s') hss a hq (by rw [b]; exact hu s' a) c fun s'' q' acc' h1 h2 => ?_
     by_cases h3 : Ky key s'' ≤ p
     · exact run1_ok cs t p s'' q' acc' e hc' h3 (by omega) h2
     · exact absurd (hK' s' s'' (by rw [← b]; omega)) (by
         intro h4
         have : s'' = s' := by omega
         exact h3 (by rw [this,b]))
def Rw (P : ℕ → ℝ) (T : ℕ) : ℕ → List ℕ → Prop
 | _,[]=>True
 | t,r :: rs=>P t ≤ (ent r T * 4096 : ℕ) / W∧Rw P T (t + 1) rs
include hG hP hu hE hK' in
theorem run0_ok (hK : ∀ s,2 ≤ s→ Ky key s < Ky key (s + 1)) (T : ℕ) (cs : Pl) : ∀ (rs : List ℕ) (l : Pl) (t p0 s q acc : ℕ),Rw P T t rs→
   2 ≤ t→ Sq key E G t l→ p0 < Ky key t→ Okp key E G p0 cs→ Ky key s ≤ p0→ s ≤ E→
   P s ≤ q / W→ Inv E G P (run0 u gE (headP cs) T cs rs l q acc) s q acc
 | [],l,t,p0,s,q,acc,_,ht,hl,hpt,hc,hp,hs,hq =>
   run1_ok hG hP hu hE hK' cs l p0 s q acc (hl.okp hK ht hpt) hc hp hs hq
 | r :: rs, .nil, t, p0, s, q, acc, _, ht, hl, hpt, hc, hp, hs, hq => run_ok hG hP hu hE hK' cs p0 s q acc hc hp hs hq
 | r :: rs,.cons p g l,t,p0,s,q,acc,hr,ht,⟨a,b,c,e⟩,hpt,hc,hp,hs,hq=>by
   change Inv E G P (cond (Nat.blt p (headP cs)) (one (u p) g q acc fun q acc=>one (ent r T * 4096) g q acc
     (run0 u gE (headP cs) T cs rs l)) (run u gE cs q acc)) s q acc
   cases hb : Nat.blt p (headP cs)
   · exact run_ok hG hP hu hE hK' cs p0 s q acc hc hp hs hq
   · have hc' := ok_head hc (Nat.le_of_ble_eq_true hb)
     have hss : s ≤ t := hK' s t (by omega)
     refine one_ok hG hP (s' := t) hss a hq (by rw [b]; exact hu t a) c fun s1 q1 acc1 h1 h2 => ?_
     refine one_ok hG hP (s' := t) h1 a h2 hr.1 c fun s2 q2 acc2 h3 h4 => ?_
     have h5 : Ky key s2 ≤ p:=by
       by_contra h
       have h6 := hK' t s2 (by omega)
       have : s2=t:=by omega
       exact h (by rw [this,b])
     exact run0_ok hK T cs rs l (t + 1) p s2 q2 acc2 hr.2 (by omega) e (b ▸ hK t ht) hc' h5 (by omega) h4
end pts
noncomputable def cost (z : ℝ) (A B : List ℕ) (s : ℕ) : ℝ :=
 z ^ s * ((A.getD ((s + 1) / 2) 0 : ℝ) / S * ((B.getD (s / 2) 0 : ℝ) / S))
theorem cost_ge {z : ℝ} (hz : 0 ≤ z) {A B : List ℕ} {s x : ℕ} (hx : z ^ s * S ≤ x) :
    cost z A B s * S ≤ up (up x (A.getD ((s + 1) / 2) 0)) (B.getD (s / 2) 0):=by
  have:=S_pos
  unfold cost
  rw [← mul_assoc]
  refine up_ge (by positivity) (by positivity) (up_ge (by positivity) (by positivity) hx ?_) ?_
  · rw [div_mul_cancel₀ _ this.ne']
  · rw [div_mul_cancel₀ _ this.ne']
theorem pts_ok (key : ℕ → ℕ → ℕ) {z : ℝ} {zn : ℕ} (hz : 0 ≤ z) (hzn : z * S ≤ zn) (A B : List ℕ) (C : ℕ) :
    ∀ (Bs : List ℕ) (j x : ℕ) (As : List ℕ),z ^ (2 * j) * S ≤ x→ Bs.length + j=C + 1→ As.length + (j + 1)=C + 1→
      (∀ i < Bs.length,Bs.getD i 0=B.getD (j + i) 0)→ (∀ i < As.length,As.getD i 0=A.getD (j + 1 + i) 0)→
      Sq key (2 * C) (cost z A B) (2 * j) (pts key zn Bs j x (A.getD j 0) As)
  | [],j,x,As,_,h1,h2,_,_=>by simp at h1; omega
  | b :: Bs,j,x,As,hx,h1,h2,hB,hA=>by
    have hb : b=B.getD j 0:=by simpa using hB 0 (by simp)
    have g1:=cost_ge (A:=A) (B:=B) hz hx
    rw [show (2 * j + 1) / 2=j by omega,show 2 * j / 2=j by omega,← hb] at g1
    simp only [List.length_cons] at h1
    refine ⟨by omega,by rw [Ky,show (2 * j + 1) / 2=j by omega,show 2 * j / 2=j by omega],g1,?_⟩
    cases As with
    | nil =>
      simp only [List.length_nil] at h2
      change 2 * j + 1=2 * C + 1
      omega
    | cons a As =>
      simp only [List.length_cons] at h2
      have ha : a=A.getD (j + 1) 0:=by simpa using hA 0 (by simp)
      have hx1 : z ^ (2 * j + 1) * S ≤ up x zn:=by
        rw [pow_succ]; exact up_ge (by positivity) hz hx hzn
      have hx2 : z ^ (2 * (j + 1)) * S ≤ up (up x zn) zn:=by
        rw [show 2 * (j + 1)=2 * j + 1 + 1 by ring,pow_succ]; exact up_ge (by positivity) hz hx1 hzn
      have g2:=cost_ge (A:=A) (B:=B) hz hx1
      rw [show (2 * j + 1 + 1) / 2=j + 1 by omega,show (2 * j + 1) / 2=j by omega,← hb,← ha] at g2
      refine ⟨by omega,by rw [Ky,show (2 * j + 1 + 1) / 2=j + 1 by omega,show (2 * j + 1) / 2=j by omega],g2,?_⟩
      have := pts_ok key hz hzn A B C Bs (j + 1) _ As hx2 (by omega) (by omega)
        (fun i hi=>by
          have:=hB (i + 1) (by simpa using hi)
          rw [List.getD_cons_succ] at this
          rw [this]; congr 1; ring)
        (fun i hi=>by
          have:=hA (i + 1) (by simpa using hi)
          rw [List.getD_cons_succ] at this
          rw [this]; congr 1; ring)
      rw [← ha] at this
      exact this
theorem grid_ok (key : ℕ → ℕ → ℕ) {z : ℝ} {zn : ℕ} (hz : 0 ≤ z) (hzn : z * S ≤ zn) {A B : List ℕ} {C : ℕ}
    (hC : 0 < C) (hA : C < A.length) (hB : C < B.length) :
    Sq key (2 * C) (cost z A B) 2 (grid key zn C A B):=by
  have t : ∀ (L : List ℕ) (k n i : ℕ),i < n→ ((L.drop k).take n).getD i 0=L.getD (k + i) 0:=by
    intro L k n i hi
    simp [List.getD_eq_getElem?_getD,hi]
  refine pts_ok key hz hzn A B C _ 1 _ _ ?_ ?_ ?_ ?_ ?_
  · rw [mul_one,pow_two]; exact up_ge hz hz hzn hzn
  · simp; omega
  · simp; omega
  · intro i hi
    rw [← List.drop_one]
    exact t B 1 C i (by simp at hi; omega)
  · intro i hi
    rw [← List.drop_one,← List.drop_one,List.drop_drop]
    exact t A 2 (C - 1) i (by simp at hi; omega)
end ShrincsGolfCandidate.Match.Cost
end ExtractedCostSound
section ExtractedCostLevel
open Finset BigOperators
namespace ShrincsGolfCandidate.Match.Cost
open Shp Pair
noncomputable def pr2 (b T s : ℕ) : ℝ := pT (Fin (2 ^ b)) ((s + 1) / 2) (s / 2) T
theorem pr2_anti (b T : ℕ) : ∀ s t,s ≤ t→ pr2 b T t ≤ pr2 b T s:=fun _ _ h=>Pair.pT_anti h T
theorem pr2_le (b T s : ℕ) : pr2 b T s ≤ 1:=pr_le_one _
theorem pr2_nonneg (b T s : ℕ) : 0 ≤ pr2 b T s:=pr_nonneg _
theorem pr2_mono (b s : ℕ) {T T' : ℕ} (h : T ≤ T') : pr2 b T s ≤ pr2 b T' s := pr_mono fun _ hp => lt_of_lt_of_le hp h
theorem Kmul_lt (s : ℕ) (h : 2 ≤ s) : Ky Nat.mul s < Ky Nat.mul (s + 1):=by
 unfold Ky
 have e : (s + 1) / 2=(s + 1 + 1) / 2∧s / 2 < (s + 1) / 2∨(s + 1) / 2 < (s + 1 + 1) / 2∧s / 2=(s + 1) / 2:=by omega
 have h1 : 0 < s / 2:=by omega
 rcases e with ⟨a,b⟩ | ⟨a,b⟩
 · rw [← a]; exact Nat.mul_lt_mul_of_pos_left b (by omega)
 · exact Nat.mul_lt_mul_of_lt_of_le a b.le (by omega)
theorem Kmul_le (s t : ℕ) (h : Ky Nat.mul s < Ky Nat.mul t) : s ≤ t:=by
 by_contra hc
 exact absurd (Nat.mul_le_mul (show (t + 1) / 2 ≤ (s + 1) / 2 by omega) (show t / 2 ≤ s / 2 by omega)) (not_le.2 h)
theorem cheb_ok (b T s : ℕ) (hT : 1 ≤ T) :
   pr2 b T s ≤ (cheb ((T - 1) * 2 ^ b) (2 ^ b - 1) (Ky Nat.mul s) : ℕ) / W:=by
 set p:=Ky Nat.mul s with hp
 set X:=(T - 1) * 2 ^ b with hX
 have e : cheb X (2 ^ b - 1) p=cond (Nat.ble p X) W (p * (2 ^ b - 1) * W / (p * (2 ^ b - 1) + (p - X) * (p - X)) + 1):=rfl
 have w:=W_pos
 rw [e]
 cases hb : Nat.ble p X
 · have hlt : X < p:=by
     by_contra h
     rw [Nat.ble_eq_true_of_le (not_lt.1 h)] at hb; cases hb
   have c0 : (0 : ℝ) < 2 ^ b:=by positivity
   have pc : (p : ℝ)=((s + 1) / 2 : ℕ) * (s / 2 : ℕ):=by rw [hp,Ky]; exact Nat.cast_mul _ _
   have Xc : (X : ℝ)=(T - 1) * 2 ^ b:=by rw [hX]; push_cast [Nat.cast_sub hT]; ring
   have hlt' : (X : ℝ) < p := by exact_mod_cast hlt
   have hc:=cantelli (R:=Fin (2 ^ b)) ((s + 1) / 2) (s / 2) T (p / 2 ^ b) (p / 2 ^ b * (1 - 1 / 2 ^ b))
     (by rw [pc]; simp) (by simp) (by rw [lt_div_iff₀ c0,← Xc]; exact hlt')
   set v : ℕ := p * (2 ^ b - 1) with hv
   set d : ℕ := p - X with hd
   have vc : (v : ℝ)=p * (2 ^ b - 1):=by
     rw [hv]; push_cast [Nat.cast_sub (Nat.one_le_two_pow (n:=b))]; ring
   have dc : (d : ℝ)=p - X:=by rw [hd,Nat.cast_sub hlt.le]
   have d0 : 0 < d * d:=Nat.mul_pos (by omega) (by omega)
   have d0' : (0 : ℝ) < v + d * d := by exact_mod_cast Nat.add_pos_right v d0
   have e1 : (p : ℝ) / 2 ^ b * (1 - 1 / 2 ^ b) / (p / 2 ^ b * (1 - 1 / 2 ^ b) + (p / 2 ^ b - T + 1) ^ 2)=v / (v + d * d):=by
     have : (p : ℝ) / 2 ^ b - T + 1=d / 2 ^ b:=by rw [dc,Xc]; field_simp; ring
     have h2 : (p : ℝ) / 2 ^ b * (1 - 1 / 2 ^ b)=v / (2 ^ b) ^ 2:=by rw [vc]; field_simp
     rw [this,h2,div_pow,← add_div,div_div_div_cancel_right₀ (by positivity),pow_two (d : ℝ)]
   rw [e1] at hc
   refine hc.trans ?_
   have h3 : v * W < (v + d * d) * (v * W / (v + d * d) + 1):=Nat.lt_mul_div_succ _ (Nat.add_pos_right v d0)
   rw [div_le_div_iff₀ d0' w]
   simp only [cond_false]
   have : ((v * W : ℕ) : ℝ) ≤ ((v + d * d) * (v * W / (v + d * d) + 1) : ℕ):=by exact_mod_cast h3.le
   push_cast at this ⊢
   linarith
 · simp only [cond_true]
   rw [div_self w.ne']
   exact pr2_le b T s
/-- A scaled form with only natural parameters in the certificate. -/
theorem feeFour_ok (b T s : ℕ) (hT : 1 ≤ T) :
   pr2 b T s ≤ (feeFour ((T - 1) * 2 ^ b) (2 ^ b - 1) (Ky Nat.mul s) : ℕ) / W := by
  let c := 2 ^ b
  let p := Ky Nat.mul s
  let X := (T - 1)*c
  let v := p * (c-1)
  let d := p-X
  let a := v * (2*v + 6*p + c*c)
  let u := d*d-v
  have c1 : 1 ≤ c := Nat.one_le_two_pow
  have eq : feeFour X (c-1) p = cond (Nat.ble (d*d) v) W
      (a*W/(a+u*u)+1) := by
    have eq1 : Nat.succ (c-1) = c := Nat.sub_add_cancel c1
    unfold feeFour
    simp only [fn_eq,eq1]
    rfl
  change pr2 b T s ≤ (feeFour X (c-1) p:ℝ) / W
  rw [eq]
  have hw := W_pos
  cases h : Nat.ble (d*d) v
  · rw [cond_false]
    have hlt : v < d*d := by
      by_contra hn
      rw [Nat.ble_eq_true_of_le (not_lt.mp hn)] at h
      cases h
    have hxp : X < p := by
      by_contra hn
      have : d = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hn)
      rw [this,Nat.mul_zero] at hlt
      omega
    have c0 : 0 < (c:ℝ) := by exact_mod_cast c1
    have pc : (p:ℝ) = ((s+1)/2 : ℕ) * (s/2 : ℕ) := Nat.cast_mul _ _
    have xc : (X:ℝ) = (T-1)*c := by unfold X; rw [Nat.cast_mul, Nat.cast_sub hT, Nat.cast_one]
    have vc : (v:ℝ) = p*(c-1) := by unfold v; rw [Nat.cast_mul,Nat.cast_sub c1,Nat.cast_one]
    have dc : (d:ℝ) = p-X := Nat.cast_sub hxp.le
    have uc : (u:ℝ) = d*d-v := by unfold u; rw [Nat.cast_sub hlt.le,Nat.cast_mul]
    have ac : (a:ℝ) = v*(2*v + 6*p + c*c) := by unfold a; push_cast; rfl
    have ed : (p:ℝ)/c-T+1 = d/c := by rw [dc,xc]; field_simp; ring
    let R := Fin c
    let n := (s+1)/2
    let m := s/2
    have eμ : (p:ℝ)/c = (n:ℝ)*m/Fintype.card R := by rw [pc]; simp [R,n,m]
    have ev : (v:ℝ)/(c:ℝ)^2 = (n:ℝ)*m*Fourth.q R := by
      rw [vc,← show (p:ℝ) = (n:ℝ)*m from pc]
      simp only [R,Fourth.q,Fintype.card_fin]
      field_simp
    have ea : (a:ℝ)/(c:ℝ)^4 = ((v:ℝ)/(c:ℝ)^2) *
        (2*((v:ℝ)/(c:ℝ)^2) + 1 + 6*(n:ℝ)*m/(Fintype.card R:ℝ)^2) := by
      rw [ac,show (p:ℝ) = (n:ℝ)*m from pc]
      simp only [R,Fintype.card_fin]
      field_simp
      ring
    have ht : (T:ℝ)-1 < p/c := by
      rw [lt_div_iff₀ c0,← xc]
      exact_mod_cast hxp
    have diff : ((p:ℝ)/c-T+1)^2 - (v:ℝ)/(c:ℝ)^2 = u/(c:ℝ)^2 := by
      rw [ed,uc]
      ring
    have u0 : 0 < u := Nat.sub_pos_of_lt hlt
    have hv : (v:ℝ)/(c:ℝ)^2 < ((p:ℝ)/c-T+1)^2 := by
      apply sub_pos.mp
      rw [diff]
      positivity
    have hj := Fourth.tail n m T _ _ _ eμ ev ea ht hv
    rw [diff] at hj
    refine hj.trans ?_
    have den : (0:ℝ) < a + (u:ℝ)^2 := by positivity
    have e : ((a:ℝ)/(c:ℝ)^4) / ((a:ℝ)/(c:ℝ)^4 + ((u:ℝ)/(c:ℝ)^2)^2) =
        a/((a:ℝ)+(u:ℝ)^2) := by
      rw [div_pow,← pow_mul,← add_div,div_div_div_cancel_right₀ (by positivity)]
    rw [e,div_le_div_iff₀ den hw]
    have h3 : a * W < (a + u*u) * (a*W/(a+u*u)+1) :=
      Nat.lt_mul_div_succ _ (Nat.add_pos_right _ (Nat.mul_pos u0 u0))
    have h4 : ((a * W : ℕ) : ℝ) ≤ ((a+u*u)*(a*W/(a+u*u)+1) : ℕ) := by exact_mod_cast h3.le
    push_cast at h4 ⊢
    linarith
  · rw [cond_true,div_self hw.ne']
    exact pr2_le b T s

theorem jointFee_ok (b T s : ℕ) (hT : 1 ≤ T) :
    pr2 b T s ≤ (jointFee ((T - 1) * 2 ^ b) (2 ^ b - 1) (Ky Nat.mul s) : ℕ) / W := by
  unfold jointFee
  simp only [fn_eq]
  cases Nat.ble (cheb ((T-1)*2^b) (2^b-1) (Ky Nat.mul s)) (feeFour ((T-1)*2^b) (2^b-1) (Ky Nat.mul s))
  · exact feeFour_ok b T s hT
  · exact cheb_ok b T s hT

theorem prow_ok (b T : ℕ) (hT : T < 80) : Rw (pr2 b (T + 1)) T 2 (prow b):=by
 have key : ∀ (rs : List ℕ) (t : ℕ), (∀ i, ∀ h : i < rs.length, ∃ h' : t + i < (tab b).length, rs[i] = (tab b)[t + i]) →
     Rw (pr2 b (T + 1)) T t rs:=by
   intro rs
   induction rs with
   | nil=>intro t _; trivial
   | cons r rs ih =>
     intro t h
     obtain ⟨h1,h2⟩:=h 0 (by simp)
     refine ⟨?_,ih (t + 1) fun i hi => ?_⟩
     · have := pair_law (R := Fin (2 ^ b)) (b := b) (by simp) h1 hT
       simp only [List.getElem_cons_zero,add_zero] at h2 this
       rw [h2]
       refine this.trans (le_of_eq ?_)
       rw [W]; push_cast
       rw [div_eq_div_iff (by norm_num) (by norm_num)]; ring
     · obtain ⟨h3, h4⟩ := h (i + 1) (by simpa using hi)
       have e : t + (i + 1)=t + 1 + i:=by ring
       refine ⟨by omega,?_⟩
       rw [List.getElem_cons_succ] at h4
       rw [h4]; congr 1
 refine key _ 2 fun i hi => ?_
 have e : prow b=(tab b).drop 2:=by rw [prow,← List.drop_one,← List.drop_one,List.drop_drop]
 have hi' : i < ((tab b).drop 2).length := by rw [← e]; exact hi
 have hl : 2 + i < (tab b).length:=by rw [List.length_drop] at hi'; omega
 refine ⟨hl,?_⟩
 simp only [e,List.getElem_drop]
def Mon (A : List ℕ) : Prop := ∀ i,i + 1 < A.length→ A.getD i 0 ≤ A.getD (i + 1) 0
noncomputable def rhs (E b : ℕ) (G : ℕ → ℝ) (T : ℕ) : ℝ := G 0 + ∑ t ∈ range E,pr2 b T t * (G (t + 1) - G t)
theorem rhs_eq (E b : ℕ) (G : ℕ → ℝ) (T : ℕ) : rhs E b G T=G 0 + Dd E G (pr2 b T) 0:=by
 rw [rhs,Dd,range_eq_Ico]
theorem rhs_mono {E b : ℕ} {G : ℕ → ℝ} (hG : ∀ t < E, G t ≤ G (t + 1)) {T T' : ℕ} (h : T ≤ T') : rhs E b G T ≤ rhs E b G T' :=
  add_le_add_right (sum_le_sum fun t ht=>mul_le_mul_of_nonneg_right (pr2_mono b t h)
    (sub_nonneg.2 (hG t (mem_range.1 ht)))) _
theorem rhs_of_inv {E b T R v : ℕ} {G : ℕ → ℝ} (h : Inv E G (pr2 b T) R 0 W 0) (hv : R ≤ v * W) : rhs E b G T ≤ v / S:=by
  have w:=W_pos
  have s:=S_pos
  unfold Inv at h
  have hv' : (R : ℝ) ≤ v * W := by exact_mod_cast hv
  rw [rhs_eq,le_div_iff₀ s]
  rw [div_self w.ne',one_mul,Nat.cast_zero,zero_add] at h
  have : W * ((G 0 + Dd E G (pr2 b T) 0) * S) ≤ W * (v : ℝ):=by nlinarith
  exact le_of_mul_le_mul_left this w
def stp2 (D T : ℕ) : ℕ := if T < D then 1 else T / D
theorem cells_ok {E b gE M D : ℕ} {G : ℕ → ℝ} {Gl : Pl} (hG : ∀ t < E,G t ≤ G (t + 1)) (hGl : Sq Nat.mul E G 2 Gl) (hE : G E * S ≤ gE) :
    ∀ (vs : List ℕ) (T pv : ℕ) (l cs : Pl) (k : ℕ),cells (2 ^ b) gE D M (prow b) Gl vs T pv l cs=true→ 1 ≤ T→ k ≤ T→
      Okp Nat.mul E G 0 l→ Okp Nat.mul E G 0 cs→ ∀ i < (expd D vs T k).length,
        rhs E b G (T - k + 1 + i) ≤ ((expd D vs T k).getD i 0 : ℝ) / S∧pv ≤ (expd D vs T k).getD i 0 ∧
        (i + 1 < (expd D vs T k).length→ (expd D vs T k).getD i 0 ≤ (expd D vs T k).getD (i + 1) 0)
  | [],_,_,_,_,_,_,_,_,_,_,i,hi=>by simp [expd] at hi
  | v :: vs,T,pv,l,cs,k,h,hT,hk,hl,hc,i,hi=>by
    set X:=(T - 1) * 2 ^ b with hX
    set thr:=X + (X / 8 + (16 * 2 ^ b + M)) with hthr
    have hstep : T + cond (Nat.blt T D) 1 (T / D)=T + stp2 D T:=by
      unfold stp2
      by_cases h : T < D
      · rw [if_pos h,show Nat.blt T D=true from Nat.ble_eq_true_of_le h]; rfl
      · rw [if_neg h, show Nat.blt T D = false from Bool.eq_false_iff.2 fun h' => h (Nat.le_of_ble_eq_true h')]; rfl
    have h' : cond (Nat.ble pv v) (cond (Nat.ble
          (cond (Nat.ble T 80) (run0 (jointFee X (2 ^ b - 1)) gE (headP (dropP thr cs)) (T - 1) (dropP thr cs) (prow b) Gl W 0)
            (run1 (jointFee X (2 ^ b - 1)) gE (headP (dropP thr cs)) (dropP thr cs) (dropP X l) W 0))
          (v * W)) (cells (2 ^ b) gE D M (prow b) Gl vs (T + cond (Nat.blt T D) 1 (T / D)) v (dropP X l) (dropP thr cs)) false) false=true:=h
    rw [hstep] at h'
    obtain ⟨h1,h2,h3⟩ : Nat.ble pv v=true∧Nat.ble
          (cond (Nat.ble T 80) (run0 (jointFee X (2 ^ b - 1)) gE (headP (dropP thr cs)) (T - 1) (dropP thr cs) (prow b) Gl W 0)
            (run1 (jointFee X (2 ^ b - 1)) gE (headP (dropP thr cs)) (dropP thr cs) (dropP X l) W 0)) (v * W)=true ∧
          cells (2 ^ b) gE D M (prow b) Gl vs (T + stp2 D T) v (dropP X l) (dropP thr cs)=true:=by
      revert h'
      generalize Nat.ble pv v=a
      generalize Nat.ble _ (v * W)=c
      cases a <;> cases c <;> simp
    have h1:=Nat.le_of_ble_eq_true h1
    have h2:=Nat.le_of_ble_eq_true h2
    have hl' := dropP_ok X hl
    have hc' := dropP_ok thr hc
    have w:=W_pos
    have q0 : pr2 b T 0 ≤ (W : ℕ) / W:=by rw [div_self w.ne']; exact pr2_le _ _ _
    have hv : rhs E b G T ≤ v / S:=by
      refine rhs_of_inv (R:=_) ?_ h2
      cases h80 : Nat.ble T 80
      · exact run1_ok hG (pr2_anti b T) (fun s _ => jointFee_ok b T s hT) hE Kmul_le _ _ 0 0 W 0 hl' hc' (by simp [Ky]) (Nat.zero_le _) q0
      · have h80:=Nat.le_of_ble_eq_true h80
        refine run0_ok hG (pr2_anti b T) (fun s _=>jointFee_ok b T s hT) hE Kmul_le Kmul_lt (T - 1) _ _ _ 2 0 0 W 0 ?_ le_rfl hGl
          (by decide) hc' (by simp [Ky]) (Nat.zero_le _) q0
        have:=prow_ok b (T - 1) (by omega)
        rwa [Nat.sub_add_cancel hT] at this
    have hs : stp2 D T ≤ T + stp2 D T:=Nat.le_add_left _ _
    have ih := cells_ok (M := M) (D := D) hG hGl hE vs (T + stp2 D T) v (dropP X l) (dropP thr cs) (stp2 D T) h3 (by omega) hs hl' hc'
    have e : expd D (v :: vs) T k=List.replicate k v ++ expd D vs (T + stp2 D T) (stp2 D T):=rfl
    rw [e] at hi ⊢
    set L:=expd D vs (T + stp2 D T) (stp2 D T)
    have left : ∀ i < k,(List.replicate k v ++ L).getD i 0=v:=fun i hi=>by
      rw [List.getD_append _ _ _ _ (by simpa using hi)]; simp [List.getD_eq_getElem?_getD,hi]
    have right : ∀ i,k ≤ i→ (List.replicate k v ++ L).getD i 0=L.getD (i - k) 0:=fun i hi=>by
      rw [List.getD_append_right _ _ _ _ (by simpa using hi)]; simp
    rw [List.length_append,List.length_replicate] at hi ⊢
    by_cases hik : i < k
    · rw [left i hik]
      refine ⟨(rhs_mono hG (by omega)).trans hv,h1,fun hi1 => ?_⟩
      by_cases h4 : i + 1 < k
      · rw [left _ h4]
      · rw [right _ (by omega)]; exact (ih (i + 1 - k) (by omega)).2.1
    · rw [right i (by omega)]
      obtain ⟨a1,a2,a3⟩:=ih (i - k) (by omega)
      refine ⟨?_,h1.trans a2,fun hi1 => ?_⟩
      · rwa [show T + stp2 D T - stp2 D T + 1 + (i - k)=T - k + 1 + i by omega] at a1
      · rw [right _ (by omega), show i + 1 - k = i - k + 1 by omega]
        exact a3 (by omega)
section
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] (π : V→ N) (res : ∀ b,N→ Fin (2 ^ b)) (z : ℝ)
def Bd (s : Shp) (A : List ℕ) : Prop := ∀ j ≤ s.cap,Mo π res z s j ≤ (A.getD j 0 : ℝ) / S
variable {π res z}
theorem cost_mono (hz : 1 ≤ z) {A B : List ℕ} (mA : Mon A) (mB : Mon B) {C : ℕ} (hA : C < A.length) (hB : C < B.length) :
    ∀ t < 2 * C,cost z A B t ≤ cost z A B (t + 1):=by
  intro t ht
  have s:=S_pos
  unfold cost
  have h1 : A.getD ((t + 1) / 2) 0 ≤ A.getD ((t + 1 + 1) / 2) 0:=by
    rcases (by omega : (t + 1 + 1) / 2=(t + 1) / 2∨(t + 1 + 1) / 2=(t + 1) / 2 + 1) with h | h
    · rw [h]
    · rw [h]; exact mA _ (by omega)
  have h2 : B.getD (t / 2) 0 ≤ B.getD ((t + 1) / 2) 0:=by
    rcases (by omega : (t + 1) / 2=t / 2∨(t + 1) / 2=t / 2 + 1) with h | h
    · rw [h]
    · rw [h]; exact mB _ (by omega)
  have h1' : (A.getD ((t + 1) / 2) 0 : ℝ) ≤ A.getD ((t + 1 + 1) / 2) 0 := by exact_mod_cast h1
  have h2' : (B.getD (t / 2) 0 : ℝ) ≤ B.getD ((t + 1) / 2) 0 := by exact_mod_cast h2
  have h3 : z ^ t ≤ z ^ (t + 1):=pow_le_pow_right₀ hz (by omega)
  gcongr
theorem join_rhs [Nonempty V] (hz : 1 ≤ z) {A B : List ℕ} (mA : Mon A) (mB : Mon B) {C : ℕ}
    (hA : C < A.length) (hB : C < B.length) (b n T : ℕ) (l r : Shp) (hb : Bal fun v=>res b (π v)) (hc : l.cap=r.cap) (hC : l.cap ≤ C)
    (hl : Bd π res z l A) (hr : Bd π res z r B) : Mo π res z (join b n l r) T ≤ rhs (2 * C) b (cost z A B) T:=by
  have hm:=cost_mono hz mA mB hA hB
  have h:=Mo_join π res z hz b n T l r hb hc (fun j=>(A.getD j 0 : ℝ) / S) (fun j=>(B.getD j 0 : ℝ) / S) hl
    (fun j hj=>hr j (by omega)) (pr2 b T) (fun s _=>le_rfl) (fun s hs=>hm s (by omega))
  refine h.trans ?_
  unfold rhs
  refine add_le_add (le_of_eq (by simp [cost])) ?_
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun t ht _ =>
    mul_nonneg (pr2_nonneg _ _ _) (sub_nonneg.2 (hm t (mem_range.1 ht)))
theorem full_ok {zn b C : ℕ} {A B vs : List ℕ} (hz : 1 ≤ z) (hzn : z * S ≤ zn) (mA : Mon A) (mB : Mon B)
    (a0 : A.getD 0 0=S) (b0 : B.getD 0 0=S) (h : lev zn b C A B vs=true) :
    (C < A.length∧C < B.length)∧Mon (full 200 vs)∧(full 200 vs).getD 0 0=S ∧
      ∀ T < (full 200 vs).length,rhs (2 * C) b (cost z A B) T ≤ ((full 200 vs).getD T 0 : ℝ) / S:=by
  simp only [lev,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=h
  have h1:=Nat.le_of_ble_eq_true h1
  have h2:=Nat.le_of_ble_eq_true h2
  have h3:=Nat.le_of_ble_eq_true h3
  have z0 : 0 ≤ z:=by linarith
  have s:=S_pos
  have hg:=grid_ok Nat.mul z0 hzn h3 h1 h2
  have hm:=cost_mono hz mA mB h1 h2
  rw [fn_eq] at h4
  have k := cells_ok hm hg (lastG_ok 0 hg (Or.inr (by omega))) vs 1 S _ _ 1 h4 le_rfl le_rfl
    (hg.okp Kmul_lt le_rfl (by decide)) (thin_ok Kmul_lt 48 2 le_rfl (by decide) hg)
  refine ⟨⟨h1,h2⟩,fun i hi => ?_,rfl,fun T hT => ?_⟩
  · simp only [full,List.length_cons] at hi ⊢
    cases i with
    | zero=>exact (k 0 (by omega)).2.1
    | succ i=>exact (k i (by omega)).2.2 (by omega)
  · simp only [full,List.length_cons] at hT ⊢
    cases T with
    | zero =>
      have : ∀ t,pr2 b 0 t=0:=fun t=>by simp [pr2,pT,pr]
      simp only [rhs,this,zero_mul,sum_const_zero,add_zero]
      rw [cost,show (0 + 1) / 2=0 from rfl,a0,b0,pow_zero,List.getD_cons_zero,div_self s.ne']
      norm_num
    | succ T =>
      have:=(k T (by omega)).1
      rw [show 1 - 1 + 1 + T=T + 1 by omega] at this
      rwa [List.getD_cons_succ]
end
end ShrincsGolfCandidate.Match.Cost
end ExtractedCostLevel
section ExtractedCostRoot
open Finset BigOperators
namespace ShrincsGolfCandidate.Match.Cost
open Shp Pair
noncomputable def pwU (x f : ℕ) : ℕ → ℕ :=
 Nat.rec (motive:=fun _ => ℕ → ℕ) (fun _=>S)
  (fun _ ih n=>fn (ih (Nat.div n 2)) fun r=>cond (Nat.beq (Nat.mod n 2) 1) (up (up r r) x) (up r r)) f
def dn (a b : ℕ) : ℕ := Nat.div (Nat.mul a b) S
noncomputable def pwL (x f : ℕ) : ℕ → ℕ :=
 Nat.rec (motive:=fun _ => ℕ → ℕ) (fun _=>S)
  (fun _ ih n=>fn (ih (Nat.div n 2)) fun r=>cond (Nat.beq (Nat.mod n 2) 1) (dn (dn r r) x) (dn r r)) f
theorem dn_le {x y : ℝ} {a b : ℕ} (hx : 0 ≤ x) (ha : a ≤ x * S) (hb : b ≤ y * S) : (dn a b : ℝ) ≤ x * y * S:=by
  have s:=S_pos
  have h1 : (S : ℝ) * (dn a b : ℕ) ≤ a * b:=by exact_mod_cast Nat.mul_div_le (a * b) S
  have h2 : (a * b : ℝ) ≤ x * S * (y * S):=mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)
  have : (S : ℝ) * (dn a b : ℕ) ≤ S * (x * y * S):=by nlinarith
  exact le_of_mul_le_mul_left this s
theorem half (n f : ℕ) (h : n < 2 ^ (f + 1)) : n / 2 < 2 ^ f∧(n % 2=1∧n=n / 2 + n / 2 + 1 ∨ ¬ n % 2=1∧n=n / 2 + n / 2):=by
 rw [pow_succ] at h; omega
theorem beq_one (n : ℕ) : (n % 2=1→ Nat.beq (n % 2) 1=true)∧(¬ n % 2=1→ Nat.beq (n % 2) 1=false) :=
 ⟨fun h => by rw [h]; rfl, fun h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')⟩
theorem pwU_ge {X : ℝ} {x : ℕ} (h0 : 0 ≤ X) (hx : X * S ≤ x) : ∀ f n,n < 2 ^ f→ X ^ n * S ≤ pwU x f n
  | 0,n,h=>by
    obtain rfl : n=0:=by simpa using h
    simp [pwU]
  | f + 1,n,h=>by
    obtain ⟨h1,h2⟩:=half n f h
    have ih:=pwU_ge h0 hx f (n / 2) h1
    have e : pwU x (f + 1) n=cond (Nat.beq (n % 2) 1) (up (up (pwU x f (n / 2)) (pwU x f (n / 2))) x) (up (pwU x f (n / 2)) (pwU x f (n / 2))):=rfl
    have u2:=up_ge (by positivity) (by positivity) ih ih
    rcases h2 with ⟨a,b⟩ | ⟨a,b⟩
    · rw [e,(beq_one n).1 a,cond_true]
      conv_lhs=>rw [b,pow_succ,pow_add]
      exact up_ge (by positivity) h0 u2 hx
    · rw [e,(beq_one n).2 a,cond_false]
      conv_lhs=>rw [b,pow_add]
      exact u2
theorem pwL_le {X : ℝ} {x : ℕ} (h0 : 0 ≤ X) (hx : x ≤ X * S) : ∀ f n,n < 2 ^ f→ (pwL x f n : ℝ) ≤ X ^ n * S
  | 0,n,h=>by
    obtain rfl : n=0:=by simpa using h
    simp [pwL]
  | f + 1,n,h=>by
    obtain ⟨h1,h2⟩:=half n f h
    have ih:=pwL_le h0 hx f (n / 2) h1
    have e : pwL x (f + 1) n=cond (Nat.beq (n % 2) 1) (dn (dn (pwL x f (n / 2)) (pwL x f (n / 2))) x) (dn (pwL x f (n / 2)) (pwL x f (n / 2))):=rfl
    have u2:=dn_le (by positivity) ih ih
    rcases h2 with ⟨a,b⟩ | ⟨a,b⟩
    · rw [e,(beq_one n).1 a,cond_true]
      conv_rhs=>rw [b,pow_succ,pow_add]
      exact dn_le (by positivity) u2 hx
    · rw [e,(beq_one n).2 a,cond_false]
      conv_rhs=>rw [b,pow_add]
      exact u2
theorem rate {z : ℝ} {Q a b : ℕ} (z0 : 0 ≤ z) (hQ : Q < 2 ^ 22) (hQ0 : Q ≠ 0) (hz : z ^ Q=2 ^ 16)
    (hb : Nat.ble (2 ^ 16 * S) (pwL b 22 Q)=true) (ha : Nat.ble (pwU a 22 Q) (2 ^ 16 * S)=true) :
    z * S ≤ b∧a ≤ z * S:=by
  have s:=S_pos
  have hb : ((2 ^ 16 * S : ℕ) : ℝ) ≤ pwL b 22 Q:=by exact_mod_cast Nat.le_of_ble_eq_true hb
  have ha : (pwU a 22 Q : ℝ) ≤ ((2 ^ 16 * S : ℕ) : ℝ):=by exact_mod_cast Nat.le_of_ble_eq_true ha
  push_cast at ha hb
  have hz : z ^ Q=65536:=by rw [hz]; norm_num
  constructor
  · have h := hb.trans (pwL_le (X := b / S) (by positivity) (by rw [div_mul_cancel₀ _ s.ne']) 22 Q hQ)
    have h:=le_of_mul_le_mul_right h s
    rw [← hz] at h
    have:=(pow_le_pow_iff_left₀ z0 (by positivity) hQ0).1 h
    rwa [le_div_iff₀ s] at this
  · have h := (pwU_ge (X := a / S) (by positivity) (by rw [div_mul_cancel₀ _ s.ne']) 22 Q hQ).trans ha
    have h:=le_of_mul_le_mul_right h s
    rw [← hz] at h
    have:=(pow_le_pow_iff_left₀ (by positivity) z0 hQ0).1 h
    rwa [div_le_iff₀ s] at this
noncomputable def ur (c s : ℕ) : ℕ := fn ((s + 1) / 2) fun n=>fn (s / 2) fun m=>cond (Nat.ble n (Nat.min c 8191))
 (Nat.succ (Nat.div (pwU (S - S * ((2 * c * m - m * m) * (c - n)) / (2 * c * c * c)) 13 n) W)) W
theorem Kadd (s : ℕ) : Ky Nat.add s=s:=by
 change (s + 1) / 2 + s / 2=s; omega
theorem bonf (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ m : ℕ,(1 - x) ^ m ≤ 1 - m * x + m ^ 2 * x ^ 2 / 2
 | 0=>by simp
 | m + 1=>by
  have ih:=bonf x h0 h1 m
  have h2 : (1 - x) ^ (m + 1) ≤ (1 - m * x + m ^ 2 * x ^ 2 / 2) * (1 - x):=by
   rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
  refine h2.trans ?_
  push_cast
  have : 0 ≤ (m : ℝ) ^ 2 * x ^ 3:=by positivity
  nlinarith [sq_nonneg x]
theorem ur_ok (b s : ℕ) : pr2 b 1 s ≤ (ur (2 ^ b) (Ky Nat.add s) : ℕ) / W:=by
 rw [Kadd]
 have w:=W_pos
 have S0:=S_pos
 set n:=(s + 1) / 2 with hn
 set m:=s / 2 with hm
 set c:=2 ^ b with hc
 have e : ur c s=cond (Nat.ble n (min c 8191)) (pwU (S - S * ((2 * c * m - m * m) * (c - n)) / (2 * c * c * c)) 13 n / W + 1) W:=rfl
 rw [e]
 cases h : Nat.ble n (min c 8191)
 · rw [cond_false,div_self w.ne']; exact pr2_le _ _ _
 · have h:=Nat.le_of_ble_eq_true h
   have hnc : n ≤ c:=h.trans (min_le_left _ _)
   have hn13 : n < 2 ^ 13:=lt_of_le_of_lt (h.trans (min_le_right _ _)) (by norm_num)
   have hmn : m ≤ n:=by omega
   have c0 : 0 < c:=by positivity
   have c0' : (0 : ℝ) < c := by exact_mod_cast c0
   have mc : (m : ℝ) ≤ c:=by exact_mod_cast hmn.trans hnc
   have nc : (n : ℝ) ≤ c:=by exact_mod_cast hnc
   set t : ℝ := 1 - m / c + m ^ 2 / (2 * c ^ 2) with ht
   have t1 : (1 - 1 / (Fintype.card (Fin (2 ^ b)) : ℝ)) ^ m ≤ t:=by
     have:=bonf (1 / c) (by positivity) (by rw [div_le_one c0']; exact_mod_cast c0) m
     simp only [Fintype.card_fin]
     refine this.trans (le_of_eq ?_)
     rw [ht]; field_simp
   have ht1 : t ≤ 1:=by
     have : (m : ℝ) ^ 2 / (2 * c ^ 2) ≤ m / c:=by
       rw [div_le_div_iff₀ (by positivity) c0']
       have : (m : ℝ) * (m * c) ≤ m * (c * c * 2):=mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
       nlinarith
     rw [ht]; linarith
   have key:=pT_one_le (R:=Fin (2 ^ b)) n m (by simpa using hnc) t ht1 t1
   simp only [Fintype.card_fin] at key
   set y : ℝ := t + (1 - t) * (n / ((2 ^ b : ℕ) : ℝ)) with hy
   have tp : 0 ≤ t:=le_trans (by
     simp only [Fintype.card_fin]
     have : 1 / ((2 ^ b : ℕ) : ℝ) ≤ 1:=by rw [div_le_one c0']; exact_mod_cast c0
     exact pow_nonneg (by linarith) _) t1
   have y0 : 0 ≤ y:=add_nonneg tp (mul_nonneg (by linarith) (by positivity))
   set d:=S * ((2 * c * m - m * m) * (c - n)) / (2 * c * c * c) with hd
   have m2 : m * m ≤ 2 * c * m:=Nat.mul_le_mul_right m (by omega)
   have dle : (d : ℝ) ≤ S * (1 - y):=by
     have h1 : (d : ℝ) ≤ ((S * ((2 * c * m - m * m) * (c - n)) : ℕ) : ℝ) / ((2 * c * c * c : ℕ) : ℝ):=Nat.cast_div_le
     refine h1.trans (le_of_eq ?_)
     push_cast [Nat.cast_sub m2,Nat.cast_sub hnc]
     rw [hy,ht,show (((2 : ℕ) ^ b : ℕ) : ℝ)=c from rfl]
     field_simp
     ring
   have hyS : y * S ≤ ((S - d : ℕ) : ℝ):=by
     have : (S : ℝ) ≤ ((S - d : ℕ) : ℝ) + d:=by exact_mod_cast (le_tsub_add : S ≤ S - d + d)
     linarith
   have hp:=pwU_ge y0 hyS 13 n hn13
   set R:=pwU (S - d) 13 n
   have h3 : R < W * (R / W + 1):=Nat.lt_mul_div_succ _ (by decide)
   have h3' : (R : ℝ) ≤ W * ((R / W + 1 : ℕ) : ℝ) := by exact_mod_cast h3.le
   have SW : (S : ℝ)=W * W:=by norm_num [S,W]
   refine key.trans ?_
   rw [cond_true,le_div_iff₀ w]
   have : y ^ n * W * W ≤ ((R / W + 1 : ℕ) : ℝ) * W:=by
     rw [mul_assoc,← SW]; linarith
   exact le_of_mul_le_mul_right this w
noncomputable def rt (z b C : ℕ) (A B : List ℕ) (R : ℕ) : Bool :=
 Nat.blt C A.length && Nat.blt C B.length && Nat.blt 0 C &&
  (fun G=>Nat.ble (run (ur (2 ^ b)) (lastG G 0) (thin 400 G 2 2) W 0) (R * W)) (grid Nat.add z C A B)
def Tb (A : List ℕ) : Prop:=Mon A∧A.getD 0 0=S
theorem rt_ok {z : ℝ} {zn b C R : ℕ} {A B : List ℕ} (hz : 1 ≤ z) (hzn : z * S ≤ zn) (hA : Tb A) (hB : Tb B)
    (h : rt zn b C A B R=true) : (C < A.length∧C < B.length)∧rhs (2 * C) b (cost z A B) 1 ≤ R / S:=by
  simp only [rt,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=h
  have h1:=Nat.le_of_ble_eq_true h1
  have h2:=Nat.le_of_ble_eq_true h2
  have h3:=Nat.le_of_ble_eq_true h3
  have w:=W_pos
  have K1 : ∀ s,2 ≤ s→ Ky Nat.add s < Ky Nat.add (s + 1):=fun s _=>by rw [Kadd,Kadd]; omega
  have hg:=grid_ok Nat.add (by linarith) hzn h3 h1 h2
  refine ⟨⟨h1,h2⟩,rhs_of_inv (R:=_) ?_ (Nat.le_of_ble_eq_true h4)⟩
  exact run_ok (cost_mono hz hA.1 hB.1 h1 h2) (pr2_anti b 1) (fun s _ => ur_ok b s) (lastG_ok 0 hg (Or.inr (by omega)))
    (fun s t h=>by rw [Kadd,Kadd] at h; exact h.le) _ 0 0 W 0 (thin_ok K1 400 2 le_rfl (by rw [Kadd]; omega) hg)
    (by rw [Kadd]) (Nat.zero_le _) (by rw [div_self w.ne']; exact pr2_le _ _ _)
abbrev Rl := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def kind (L : List Rl) : Shp→ Option ℕ
 | tip r=>if r ≤ 40 then some 0 else none
 | join b n l r => match kind L l, kind L r with
   | some i,some j=>(L.find? fun e=>e.1 == b && e.2.1 == i && e.2.2.1 == j && Nat.ble l.cap e.2.2.2.1 && Nat.ble n e.2.2.2.2.1 && l.cap == r.cap).map
       fun e=>e.2.2.2.2.2
   | _,_=>none
def t0 : List ℕ := List.replicate 41 S
theorem t0_get (j : ℕ) (hj : j ≤ 40) : t0.getD j 0=S:=by
 rw [t0,List.getD_eq_getElem _ _ (by simp; omega),List.getElem_replicate]
theorem t0_tb : Tb t0:=⟨fun i hi=>by
 have : t0.length=41:=List.length_replicate
 rw [t0_get i (by omega),t0_get (i + 1) (by omega)],t0_get 0 (by omega)⟩
section
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] {π : V→ N} {res : ∀ b,N→ Fin (2 ^ b)}
def Ok (z : ℝ) (F : ℕ → List ℕ) (e : Rl) : Prop:=(e.2.2.2.1 < (F e.2.1).length∧e.2.2.2.1 < (F e.2.2.1).length)∧e.2.2.2.2.1 < (F e.2.2.2.2.2).length ∧
 ∀ T < (F e.2.2.2.2.2).length,rhs (2 * e.2.2.2.1) e.1 (cost z (F e.2.1) (F e.2.2.1)) T ≤ ((F e.2.2.2.2.2).getD T 0 : ℝ) / S
theorem kind_ok [Nonempty V] {z : ℝ} (hz : 1 ≤ z) (F : ℕ → List ℕ) (F0 : F 0=t0) (hF : ∀ k,Mon (F k)) (L : List Rl)
    (hL : ∀ e ∈ L,Ok z F e) : ∀ (s : Shp) (k : ℕ),BalAt π res s→ kind L s=some k→ Bd π res z s (F k)
  | tip r,k,_,h=>by
    rw [kind] at h
    split_ifs at h with hr
    obtain rfl : 0=k:=by simpa using h
    intro j hj
    rw [Mo_tip,F0,t0_get j (le_trans hj hr),div_self S_pos.ne']
  | join b n l r,k,hb,h=>by
    unfold kind at h
    split at h
    · rename_i i j h1 h2
      obtain ⟨e,he,rfl⟩:=Option.map_eq_some_iff.1 h
      have m:=List.mem_of_find?_eq_some he
      have p:=List.find?_some he
      simp only [Bool.and_eq_true,beq_iff_eq] at p
      obtain ⟨⟨⟨⟨⟨p1,p2⟩,p3⟩,p4⟩,p5⟩,p6⟩:=p
      obtain ⟨⟨a1,a2⟩,a3,a4⟩:=hL e m
      have b1:=kind_ok hz F F0 hF L hL l i hb.2.1 h1
      have b2:=kind_ok hz F F0 hF L hL r j hb.2.2 h2
      rw [← p2] at b1
      rw [← p3] at b2
      intro T hT
      refine (join_rhs hz (hF _) (hF _) a1 a2 b n T l r hb.1 p6 (Nat.le_of_ble_eq_true p4) b1 b2).trans ?_
      rw [← p1]
      exact a4 T (lt_of_le_of_lt (hT.trans (Nat.le_of_ble_eq_true p5)) a3)
    · simp at h
theorem root_ok [Nonempty V] {z : ℝ} (hz : 1 ≤ z) {zn : ℕ} (hzn : z * S ≤ zn) (F : ℕ → List ℕ) (F0 : F 0=t0) (hF : ∀ k,Tb (F k)∨F k=[]) (L : List Rl)
    (hL : ∀ e ∈ L,Ok z F e) {b n C R i j : ℕ} {l r : Shp} (hb : BalAt π res (join b n l r)) (hl : kind L l=some i) (hr : kind L r=some j)
    (hc : l.cap=r.cap) (hC : l.cap ≤ C) (h : rt zn b C (F i) (F j) R=true) : Mo π res z (join b n l r) 1 ≤ R / S:=by
  have hM : ∀ k,Mon (F k):=fun k=>by
    rcases hF k with h | h
    · exact h.1
    · rw [h]; intro i hi; simp at hi
  have ne : ∀ k,C < (F k).length→ Tb (F k):=fun k hk=>by
    rcases hF k with h | h
    · exact h
    · rw [h] at hk; simp at hk
  have h' := h
  simp only [rt,Bool.and_eq_true] at h'
  obtain ⟨⟨a1,a2⟩,a3⟩:=rt_ok hz hzn (ne i (Nat.le_of_ble_eq_true h'.1.1.1)) (ne j (Nat.le_of_ble_eq_true h'.1.1.2)) h
  exact (join_rhs hz (hM i) (hM j) a1 a2 b n 1 l r hb.1 hc hC (kind_ok hz F F0 hM L hL l i hb.2.1 hl) (kind_ok hz F F0 hM L hL r j hb.2.2 hr)).trans a3
end
end ShrincsGolfCandidate.Match.Cost
end ExtractedCostRoot
end

