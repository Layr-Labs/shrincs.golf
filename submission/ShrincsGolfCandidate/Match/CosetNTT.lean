-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54F.Bind
import ShrincsGolfCandidate.S54F.Checks
import ShrincsGolfCandidate.Match.SkelSearch
import ShrincsGolfCandidate.S2795.Infra
import ShrincsGolfCandidate.Match.SkelParams
import ShrincsGolfCandidate.S2795.RedFieldLucas
import ShrincsGolfCandidate.S2795.RedBillGen
import ShrincsGolfCandidate.S2795.RedBias

/-! Prime certificate, evaluation grid and D-coordinate interpolation for package91. -/
namespace ShrincsGolfCandidate.S2769.CosetNTT
open S2795.Red OracleComp OracleSpec OracleComp.EvalDist
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
def P : Nat := P_F
def q : Nat := 2951696113234509666061

theorem prime1937659 : Nat.Prime 1937659 :=
  prime_of_lucasOk (a := 2) (qs := [2, 3, 19, 23, 739])
    (by simp only [List.forall_mem_cons]
        exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
    (by decide +kernel)

theorem prime1959689 : Nat.Prime 1959689 :=
  prime_of_lucasOk (a := 3) (qs := [2, 2, 2, 487, 503])
    (by simp only [List.forall_mem_cons]
        exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
    (by decide +kernel)

theorem primeq : Nat.Prime q :=
  prime_of_lucasOk (a := 2) (qs := [2, 2, 3, 3, 5, 7, 7, 31, 2843, 1937659, 1959689])
    (by simp only [List.forall_mem_cons]
        exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime1937659, prime1959689, by simp⟩)
    (by decide +kernel)

theorem prime3410458507 : Nat.Prime 3410458507 :=
  prime_of_lucasOk (a := 3) (qs := [2, 3, 3, 3, 3, 7, 7, 13, 33049])
    (by simp only [List.forall_mem_cons]
        exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)
    (by decide +kernel)

theorem primeP : Nat.Prime P :=
  prime_of_lucasOk (a := 3) (qs := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 3410458507, q])
    (by simp only [List.forall_mem_cons]
        exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime3410458507, primeq, by simp⟩)
    (by decide +kernel)

instance : Fact P.Prime := ⟨primeP⟩
instance : Fact q.Prime := ⟨primeq⟩

private theorem check (a n : Nat) (hn : n < 2 ^ 130) :
    (a : ZMod P) ^ n = 1 ↔ powModGo P 130 a n 1 % P = 1 := by
  have h := powModGo_cast P 130 a n 1 hn
  rw [Nat.cast_one, one_mul] at h
  rw [← h, ← Nat.cast_one (R := ZMod P), ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt primeP.one_lt]

def stride := (P-1)/q
theorem coset_order : orderOf ((2 : ZMod P)^stride) = q := by
  apply orderOf_eq_prime
  · rw [← pow_mul]
    exact (check 2 _ (by decide +kernel)).mpr (by decide +kernel)
  · exact mt (check 2 stride (by decide +kernel)).mp (by decide +kernel)

def size (l : Fin 4) := htSize l
def root (l : Fin 4) := htRoot l
theorem root_order (l : Fin 4) : orderOf (root l : ZMod P) = size l := by
  unfold root size htRoot htSize
  split
  · apply orderOf_eq_prime_pow (p := 2) (n := 9)
    · exact mt (check _ _ (by decide)).mp (by decide +kernel)
    · exact (check _ _ (by decide)).mpr (by decide +kernel)
  · apply orderOf_eq_prime_pow (p := 2) (n := 8)
    · exact mt (check _ _ (by decide)).mp (by decide +kernel)
    · exact (check _ _ (by decide)).mpr (by decide +kernel)

def D (l : Fin 4) := htCoefs l
def calls (l : Fin 4) := htCalls l
def leaves (l : Fin 4) := htN l
def chains (l : Fin 4) := htL l
def cosets (l : Fin 4) := htCosets l
abbrev Pos (l : Fin 4) := Fin (leaves l) × Fin (chains l)
abbrev Grid (l : Fin 4) := Fin (cosets l) × Fin (size l)
abbrev Coef (l : Fin 4) := Fin (D l) → Fin P

variable {l : Fin 4}
def gridValue (x : Grid l) : ZMod P := 2^x.1.val * (root l : ZMod P)^x.2.val

theorem grid_inj : Function.Injective (gridValue (l := l)) := by
  have hs : size l ∣ stride := by unfold size htSize; split <;> decide +kernel
  have hq : cosets l ≤ q := by fin_cases l <;> decide +kernel
  have ht (x : Grid l) : gridValue x ^ stride = ((2 : ZMod P)^stride)^x.1.val := by
    have e : (root l : ZMod P)^stride = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp ((root_order l).symm ▸ hs : orderOf (root l : ZMod P) ∣ stride)
    rw [gridValue, mul_pow, pow_right_comm _ _ stride, pow_right_comm _ _ stride, e, one_pow, mul_one]
  rintro ⟨j,i⟩ ⟨k,t⟩ h
  have e := congrArg (· ^ stride) h
  rw [ht,ht] at e
  have jk : j = k := Fin.ext (pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, coset_order]; exact j.isLt.trans_le hq)
    (by rw [Set.mem_Iio, coset_order]; exact k.isLt.trans_le hq) e)
  subst k
  have two : (2 : ZMod P) ≠ 0 := by
    have hn := Gen.cast_inj_of_lt (p := P) (a := 2) (b := 0) (by decide) (by decide)
    norm_num at hn
    exact hn
  have it : i = t := Fin.ext (pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, root_order]; exact i.isLt)
    (by rw [Set.mem_Iio, root_order]; exact t.isLt) (mul_left_cancel₀ (pow_ne_zero j.val two) h))
  rw [it]

def ix (x : Pos l) := x.1.val * chains l + x.2.val
def place (x : Pos l) : Grid l :=
  have hs : 0 < size l := by unfold size htSize; split <;> decide
  have h := Nat.mul_le_mul_right (chains l) x.1.isLt
  have hb : leaves l * chains l ≤ cosets l * size l := by fin_cases l <;> decide
  have hi : ix x < cosets l * size l := by unfold ix; rw [Nat.succ_mul] at h; omega
  (⟨ix x / size l, (Nat.div_lt_iff_lt_mul hs).mpr hi⟩, ⟨ix x % size l, Nat.mod_lt _ hs⟩)

theorem place_inj : Function.Injective (place (l := l)) := by
  intro x y he
  have hi : ix x = ix y := by
    have h := congrArg (fun z : Grid l => z.2.val + size l * z.1.val) he
    simpa only [place,Nat.mod_add_div] using h
  have hc : 0 < chains l := by fin_cases l <;> decide
  have rem (z : Pos l) : ix z % chains l = z.2.val := by
    rw [ix, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt z.2.isLt]
  have e := (rem x).symm.trans ((congrArg (· % chains l) hi).trans (rem y))
  unfold ix at hi
  rw [e] at hi
  exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right hc (Nat.add_right_cancel hi))) (Fin.ext e)

def pt (x : Pos l) : Nat := (gridValue (place x)).val
theorem points : Gen.Points P (pt (l := l)) where
  lt _ := ZMod.val_lt _
  inj := fun _ _ h => place_inj (grid_inj (ZMod.val_injective P h))

def start (a : Coef l) (x : Pos l) := Gen.eval pt a x
theorem vandermonde (x : Fin (D l) → Pos l) (hx : Function.Injective x) :
    Function.Bijective (fun a : Coef l => fun i => start a (x i)) := Gen.wise points x hx

theorem uniform (x : Fin (D l) → Pos l) (hx : Function.Injective x) :
    𝒮[(fun a : Coef l => fun i => start a (x i)) <$> ($ᵗ (Coef l))] = 𝒮[$ᵗ (Coef l)] :=
  Gen.starts_uniform points x hx

theorem twisted (a : Coef l) (x : Pos l) :
    ((start a x).val : ZMod P) =
    ∑ k : Fin (D l), ((root l : ZMod P)^(place x).2.val)^k.val *
      (2^((place x).1.val * k.val) * (a k).val) := by
  simp only [start, Gen.eval, Gen.polyP_cast, pt, ZMod.natCast_zmod_val, gridValue, mul_pow, pow_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end ShrincsGolfCandidate.S2769.CosetNTT

/-! Exact total variation and multiplicative bounds for one concatenated call vector. -/
namespace ShrincsGolfCandidate.S2769.CosetNTT
open S2795 S2795.Red Finset
open scoped ENNReal
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option exponentiation.threshold 100000

def N (l : Fin 4) := 2 ^ (256 * calls l)
def M (l : Fin 4) := P ^ D l
abbrev Answers (l : Fin 4) := Fin (calls l) → BitVec 256

theorem budget (l : Fin 4) : M l * 2^126 ≤ N l ∧
    2^(256 * (calls l - 1)) < M l * 2^126 ∧ D l ≤ size l ∧ calls l ≤ 315 := by
  fin_cases l <;> decide +kernel

variable {l : Fin 4}
def reduce (a : Answers l) : Coef l := Gen.digits P (D l) (joinAns (List.ofFn a))

theorem near (l : Fin 4) : Gen.Near (reduce (l := l)) (1 + ((2 ^ 126 : ℕ) : ℝ≥0∞)⁻¹) := by
  refine Gen.near_digits P _ _ (fun a : Answers l => joinAns (List.ofFn a))
    (fun a b h => List.ofFn_injective (joinAns_inj (by simp) h)) (fun a => ?_) (by positivity) ?_
  · rw [card_answers]; simpa using joinAns_lt (List.ofFn a)
  · rw [card_answers]; exact (budget l).1

private noncomputable def pack (l : Fin 4) : Answers l ≃ Fin (N l) :=
  Equiv.ofBijective (fun a => ⟨joinAns (List.ofFn a), by simpa [N] using joinAns_lt (List.ofFn a)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => List.ofFn_injective (joinAns_inj (by simp) (congrArg Fin.val h)),
        by rw [← Nat.card_eq_fintype_card,card_answers,Fintype.card_fin]; rfl⟩)

private noncomputable def coeff (l : Fin 4) : Fin (M l) ≃ Coef l :=
  Equiv.ofBijective (fun i => Gen.digits P (D l) i.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro i j h
      have e := Gen.mod_pow_eq_of_digits h
      change i.val % M l = j.val % M l at e
      rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at e
      exact Fin.ext e, by rw [Fintype.card_fin]; simp [M,Coef]⟩)

private theorem index (a : Answers l) :
    ((coeff l).symm (reduce a)).val = (pack l a).val % M l := by
  have e := Gen.mod_pow_eq_of_digits (show Gen.digits P (D l) ((coeff l).symm (reduce a)).val =
    reduce a from (coeff l).apply_symm_apply _)
  change _ % M l = _ at e
  rw [Nat.mod_eq_of_lt ((coeff l).symm (reduce a)).isLt] at e
  exact e

/-- Count a residue class by its quotient, including the last partial block. -/
private theorem residue {n m : Nat} (j : Fin m) :
    Nat.card {i : Fin n // i.val % m = j.val} = n / m + if j.val < n % m then 1 else 0 := by
  let k := n / m + if j.val < n % m then 1 else 0
  have hm := Nat.zero_lt_of_lt j.isLt
  have ok (i : Nat) : i < k ↔ j.val + m * i < n := by
    have e := Nat.mod_add_div n m
    have hr := Nat.mod_lt n hm
    rcases lt_trichotomy i (n/m) with h|h|h
    · have h' := Nat.mul_le_mul_left m h
      rw [Nat.mul_succ] at h'
      unfold k; omega
    · subst i; unfold k; split <;> omega
    · have h' := Nat.mul_le_mul_left m h
      rw [Nat.mul_succ] at h'
      unfold k; split <;> omega
  let e : {i : Fin n // i.val % m = j.val} ≃ Fin k :=
    { toFun := fun i => ⟨i.val.val / m, (ok _).mpr (by simp only [← i.property, Nat.mod_add_div]; exact i.val.isLt)⟩
      invFun := fun t => ⟨⟨j.val + m*t.val, (ok _).mp t.isLt⟩, by
        dsimp; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]⟩
      left_inv := fun i => Subtype.ext (Fin.ext (by dsimp; simp only [← i.property,Nat.mod_add_div]))
      right_inv := fun t => Fin.ext (by dsimp; rw [Nat.add_mul_div_left _ _ hm,
        Nat.div_eq_of_lt j.isLt, zero_add]) }
  exact (Nat.card_congr e).trans (Nat.card_fin k)

theorem fibre (j : Fin (M l)) :
    Nat.card {a : Answers l // reduce a = coeff l j} =
      N l / M l + if j.val < N l % M l then 1 else 0 := by
  rw [← residue (n := N l) j]
  apply Nat.card_congr
  exact (pack l).subtypeEquiv (fun a => by
    rw [← index, ← Fin.ext_iff, Equiv.symm_apply_eq])

theorem multiplicity (v : Coef l) :
    N l / M l ≤ Nat.card {a : Answers l // reduce a = v} ∧
    Nat.card {a : Answers l // reduce a = v} ≤ N l / M l + 1 := by
  obtain ⟨j,rfl⟩ := (coeff l).surjective v
  rw [fibre]; split <;> omega

/-- Total variation as the sum of positive mass excesses with a common denominator.
Natural subtraction takes the positive part before division. -/
noncomputable def tv {A B : Type} [Fintype B] (f : A → B) : ℚ :=
  (↑(∑ y : B, (Nat.card {a // f a = y} * Nat.card B - Nat.card A)) : ℚ) /
  (↑(Nat.card A * Nat.card B) : ℚ)

theorem exact_tv (l : Fin 4) :
    tv (reduce (l := l)) =
    ((↑((N l % M l) * (M l - N l % M l)) : ℚ) / ↑(N l * M l)) := by
  have hm : 0 < M l := pow_pos primeP.pos _
  have ea : Nat.card (Answers l) = N l := card_answers _
  have eb : Nat.card (Coef l) = M l := by simp [Coef,M]
  have term (j : Fin (M l)) :
      Nat.card {a : Answers l // reduce a = coeff l j} * M l - N l =
      if j.val < N l % M l then M l - N l % M l else 0 := by
    rw [fibre]
    have h := Nat.div_add_mod (N l) (M l)
    split <;> simp only [Nat.succ_mul, Nat.add_zero, Nat.mul_comm (N l / M l)] <;> omega
  rw [tv, ea, eb, ← Equiv.sum_comp (coeff l)]
  simp only [term, ← Finset.sum_filter, sum_const, smul_eq_mul, Fin.card_filter_val_lt,
    min_eq_right (Nat.mod_lt (N l) hm).le]

/-- Every read in a fresh build or an active-leaf recomputation, in call order. -/
def build (l : Fin 4) (tree : Nat) (H : Fin 4 → Nat → Nat → BitVec 256) :=
  let ids := List.ofFn (fun i : Fin (calls l) => (l,tree,i.val))
  (ids, reduce (l := l) (fun i => H l tree i.val))

theorem trace (l : Fin 4) (tree : Nat) (H : Fin 4 → Nat → Nat → BitVec 256) :
    (build l tree H).1.length = calls l ∧ (build l tree H).1.Nodup ∧
    (build l tree H).2 = Gen.digits P (D l)
      (joinAns ((build l tree H).1.map fun i => H i.1 i.2.1 i.2.2)) := by
  simp only [build, List.length_ofFn, List.nodup_ofFn, List.map_ofFn, true_and]
  exact ⟨fun i j h => Fin.ext (congrArg (fun t => t.2.2) h), rfl⟩

theorem keygen_sign_counts (tree : Nat) (H : Fin 4 → Nat → Nat → BitVec 256) :
    (build 3 tree H).1.length = 166 ∧
    ([0,1,2,3].map fun l => (build l tree H).1.length) = [147,315,141,166] ∧
    ([0,1,2,3].map fun l => (build l tree H).1.length).sum = 769 := by
  simp only [List.map_cons,List.map_nil,(trace _ _ H).1]
  decide

end ShrincsGolfCandidate.S2769.CosetNTT

namespace ShrincsGolfCandidate.S2769.CosetNTT
open ShrincsGolf S2795.Wire
set_option maxRecDepth 8192
variable {l : Fin 4}

/-- Padded input on coset j. Incrementing j multiplies cell k by 2^k. -/
def twist (a : Coef l) (j : Nat) (k : Fin (size l)) : ZMod P :=
  if h : k.val < D l then 2^(j * k.val) * (a ⟨k.val,h⟩).val else 0

theorem twist_succ (a : Coef l) (j : Nat) (k : Fin (size l)) :
    twist a (j+1) k = 2^k.val * twist a j k := by
  unfold twist
  split
  · rw [Nat.succ_mul, pow_add, mul_comm _ (2^k.val), mul_assoc]
  · rw [mul_zero]

/-- Forward transform in natural output order, with no inverse scaling. -/
def transform (l : Fin 4) (v : Fin (size l) → ZMod P) (i : Fin (size l)) : ZMod P :=
  ∑ k, ((root l : ZMod P)^i.val)^k.val * v k

theorem transform_start (a : Coef l) (x : Pos l) :
    transform l (twist a (place x).1) (place x).2 = ((start a x).val : ZMod P) := by
  rw [twisted, transform]
  symm
  let e : Fin (D l) → Fin (size l) := Fin.castLE (budget l).2.2.1
  refine Fintype.sum_of_injective e (fun _ _ h => Fin.ext (congrArg (@Fin.val (size l)) h)) _ _ ?_ ?_
  · intro k hk
    have hn : ¬ k.val < D l := fun h => hk ⟨⟨k.val,h⟩, Fin.ext rfl⟩
    rw [twist, dif_neg hn, mul_zero]
  · intro k
    rw [twist, dif_pos (show (e k).val < D l from k.isLt)]
    rfl

theorem transform_val (a : Coef l) (x : Pos l) :
    (transform l (twist a (place x).1) (place x).2).val = (start a x).val := by
  rw [transform_start, ZMod.val_natCast, Nat.mod_eq_of_lt (start a x).isLt]

/-- Put the call number in the former group field, leaving the five-bit field zero. -/
def prf (l : Fin 4) (tree : Fin (2^64)) (i : Fin (calls l)) (seed : BitVec 128) :=
  wireHtCall l tree i seed

theorem prf_inj {l' : Fin 4} {t u : Fin (2^64)} {i : Fin (calls l)} {j : Fin (calls l')}
    {s r : BitVec 128} (h : prf l t i s = prf l' u j r) :
    l = l' ∧ t = u ∧ i.val = j.val ∧ s = r := by
  obtain ⟨hl,ht,hij,hs⟩ := wireHtCall_inj (i := i.val) (j := j.val) l.isLt l'.isLt t.isLt u.isLt i.isLt j.isLt h
  exact ⟨Fin.ext hl, Fin.ext ht,hij,hs⟩

def generate (l : Fin 4) (t : Fin (2^64)) (s : BitVec 128) (h : Hash) :=
  let ids := List.ofFn fun i => prf l t i s
  (ids,reduce (l := l) (fun i => h (prf l t i s)))

theorem physical_calls (l : Fin 4) (t : Fin (2^64)) (s : BitVec 128) (h : Hash) :
    (generate l t s h).1.length = calls l ∧ (generate l t s h).1.Nodup ∧
    (generate l t s h).2 = S2795.Red.Gen.digits P (D l)
      (S2795.joinAns ((generate l t s h).1.map fun q => h q)) := by
  simp only [generate,List.length_ofFn,List.nodup_ofFn,List.map_ofFn,true_and]
  exact ⟨fun _ _ he => Fin.ext (prf_inj he).2.2.1,rfl⟩

/-- Lower tree cache hits regenerate the active leaf from the same calls.
The top is read from the full cache after its initial build. -/
def visitIds (l : Fin 4) (t : Fin (2^64)) (seed : BitVec 128) (h : Hash) (hit : Bool) :=
  if hit && l == 3 then [] else (generate l t seed h).1

theorem visit_count (l : Fin 4) (t : Fin (2^64)) (seed : BitVec 128) (h : Hash) (hit : Bool) :
    (visitIds l t seed h hit).length = if hit && l == 3 then 0 else calls l := by
  unfold visitIds; split
  · rfl
  · exact (physical_calls ..).1


open S2795.Red.Gen (polyP digits)

/-- The evaluator and grid use the same leaf-major numbering. -/
theorem point_eq (x : Pos l) : pt x = htPoint l x.1 x.2 := by
  change _ = (2^((place x).1.val) * (root l)^((place x).2.val)) % P
  rw [← ZMod.val_natCast]
  simp only [pt, gridValue, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem htPoint_inj : Function.Injective (fun x : Pos l => htPoint l x.1 x.2) :=
  fun _ _ h => points.inj (by rwa [point_eq,point_eq])

theorem polyAt_eq (x : Nat) : ∀ cs, polyAt x cs = polyP P x cs
  | [] => rfl
  | c :: cs => by rw [polyAt, polyP, polyAt_eq x cs]; rfl

theorem coefsOf_eq : ∀ n X, coefsOf n X = List.ofFn fun j => (digits P n X j).val
  | 0, _ => rfl
  | n + 1, X => by
    rw [coefsOf, coefsOf_eq n, List.ofFn_succ]
    congr 1
    · simp only [digits, Fin.val_zero, pow_zero, Nat.div_one]; rfl
    · congr 1; funext j
      simp only [digits, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]; rfl

theorem startOf_eq (x : Pos l) (X : Nat) :
    startOf l (coefsOf (htCoefs l) X) x.1 x.2 =
      BitVec.ofNat 129 (start (digits P (D l) X) x).val := by
  rw [coefsOf_eq, startOf, polyAt_eq, ← point_eq x]; rfl

theorem transform_startOf (x : Pos l) (X : Nat) :
    BitVec.ofNat 129 (transform l (twist (digits P (D l) X) (place x).1) (place x).2).val =
      startOf l (coefsOf (htCoefs l) X) x.1 x.2 := by
  rw [transform_val, startOf_eq]

end ShrincsGolfCandidate.S2769.CosetNTT

/-! An upper bound on the marked sum over admissible words using every fixed-sum word. -/
namespace ShrincsGolfCandidate.S2769.CosetNTT
open S54F Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000

def tilt (l : Fin 4) := [219729,139863,210084,185601].getD l 0
def trees (l : Fin 4) := [992*512*412,512*412,412,1].getD l 0
def den : Nat := 65536
def base : Nat := 2^544
def slot (k x : Nat) := x / base^k % base

private theorem extract {α : Type} (s : Finset α) (a : α → Nat)
    (hs : ∑ i ∈ s, a i < base) (k : Nat) (f : α → Nat) :
    slot k (∑ i ∈ s, a i * base^(f i)) = ∑ i ∈ s.filter (fun i => f i = k), a i := by
  have splitSum (s : Finset α) (f : α → Nat) :
      ∑ i ∈ s, a i * base^(f i) = (∑ i ∈ s.filter (fun i => f i = 0), a i) +
        base * ∑ i ∈ s.filter (fun i => ¬f i = 0), a i * base^(f i-1) := by
    rw [← sum_filter_add_sum_filter_not s (fun i => f i = 0), mul_sum]
    congr 1
    · exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2,pow_zero,mul_one]
    · exact sum_congr rfl fun i hi => by
        rw [mul_left_comm base, ← pow_succ', Nat.sub_add_cancel (by have := (mem_filter.mp hi).2; omega)]
  induction k generalizing s f with
  | zero =>
    have h := (sum_le_sum_of_subset (filter_subset (fun i => f i = 0) s) (f := a)).trans_lt hs
    rw [slot, splitSum s f,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  | succ k ih =>
    have h := (sum_le_sum_of_subset (filter_subset (fun i => f i = 0) s) (f := a)).trans_lt hs
    rw [slot, splitSum s f, pow_succ', ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by decide : 0 < base), Nat.div_eq_of_lt h, zero_add]
    refine (ih _ ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt hs) (fun i => f i - 1)).trans ?_
    congr 1
    ext i
    by_cases hi : i ∈ s <;> simp [hi]
    omega

def digit (r : Row) (t i j : Nat) := if r.top i - j = 0 then t else den
def mark (r : Row) (t : Nat) (w : r.Vec) := ∏ i : Fin r.size, digit r t i (w i)

def factor (t n : Nat) := den * ((base^(n-1)-1)/(base-1)) + t * base^(n-1)
def series (r : Row) (t : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => series r t i * factor t (r.width i)

private theorem factor_eq (r : Row) (t i : Nat) :
    factor t (r.width i) = ∑ j ∈ range (r.width i), digit r t i j * base^j := by
  have hw : 0 < r.width i := by have := r.shape; unfold Row.width; split <;> omega
  have he : r.width i = r.top i + 1 := by unfold Row.top; omega
  rw [factor, ← show r.top i = r.width i - 1 from rfl, he, sum_range_succ,
      ← geom_sum_mul_of_one_le (by decide : 1 ≤ base), Nat.mul_div_cancel _ (by decide : 0 < base-1),
      mul_sum]
  congr 1
  · exact sum_congr rfl fun j hj => by
      have := mem_range.mp hj
      rw [digit,if_neg (by omega)]
  · simp [digit]

private theorem box_eq (r : Row) (t : Nat) :
    ∑ w ∈ r.box r.width, mark r t w * base^r.weight w = series r t r.size := by
  have ef (n : Nat) : series r t n = ∏ i ∈ range n, factor t (r.width i) := by
    induction n with
    | zero => simp [series]
    | succ i ih => rw [series,ih,prod_range_succ]
  rw [ef, ← Fin.prod_univ_eq_prod_range (fun i => factor t (r.width i))]
  simp only [factor_eq]
  rw [prod_univ_sum (κ := fun _ => Nat) (fun i : Fin r.size => range (r.width i))
    (fun i j => digit r t i j * base^j)]
  exact sum_congr rfl fun w _ => by
    rw [Row.weight, ← Fin.sum_univ_eq_sum_range (r.vec w), ← prod_pow_eq_pow_sum, prod_mul_distrib]
    simp [mark, Row.vec]

def upper (r : Row) (t : Nat) := slot r.target (series r t r.size)
theorem marked_le (r : Row) (t : Nat) (ht : t ≤ 2^18) :
    ∑ w ∈ r.goodWords, mark r t w ≤ upper r t := by
  have hb : ∑ w ∈ r.box r.width, mark r t w < base := by
    calc
      _ ≤ ∑ _w ∈ r.box r.width, (2^18)^22 := by
        apply sum_le_sum
        intro w _
        calc
          _ ≤ ∏ _i : Fin r.size, (2^18 : Nat) := by
            apply prod_le_prod' ; intro i _; unfold digit; split
            · exact ht
            · decide
          _ = (2^18)^r.size := by simp
          _ ≤ _ := Nat.pow_le_pow_right (by decide) (by have := r.shape; unfold Row.size; omega)
      _ ≤ Row.B * (2^18)^22 := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ r.box_small.le
      _ < _ := by decide +kernel
  rw [upper, ← box_eq, extract _ _ hb]
  apply sum_le_sum_of_subset
  intro w hw
  exact (r.mem_total w).mpr ((r.mem_good w).mp hw).1

def lower (l : Fin 4) := tilt l ^ (D l - 1) * den ^ (leaves l * chains l - (D l - 1))
def good (l : Fin 4) := N_SKIP l

theorem good_eq (l : Fin 4) : (package91 l).goodWords.card = good l := by
  fin_cases l
  · exact Row.row0.2.1
  · exact Row.row1.2.1
  · exact Row.row2.2.1
  · exact Row.row3.2.1

theorem certificate (l : Fin 4) :
    trees l * 2^168 * upper (package91 l) (tilt l) ^ leaves l ≤
      good l ^ leaves l * lower l := by
  fin_cases l <;> decide +kernel

end ShrincsGolfCandidate.S2769.CosetNTT

/-! From a single marked sum to a uniform sheet of words, with a union over trees. -/
namespace ShrincsGolfCandidate.S2769.CosetNTT
open S54F Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
abbrev HTWord (l : Fin 4) := ↥(package91 l).goodWords
abbrev Leaf (l : Fin 4) := Fin (leaves l)
abbrev Sheet (l : Fin 4) := Leaf l → HTWord l
variable {l : Fin 4}

theorem size_eq (l : Fin 4) : (package91 l).size = chains l := by fin_cases l <;> decide
def depth (w : HTWord l) (i : Nat) := (package91 l).start ((package91 l).vec w.val) i
def exposed (w : Sheet l) := univ.filter fun p : Pos l => depth (w p.1) p.2 = 0

theorem maximal (w : HTWord l) (i : Fin (chains l)) :
    depth w i = 0 ↔ (package91 l).vec w.val i = (package91 l).top i := by
  have hi := ((package91 l).mem_good w.val).mp w.property
  have hb := hi.1.1 i (by rw [size_eq]; exact i.isLt)
  unfold depth Row.start Row.top
  omega

theorem zero_digit (w : HTWord l) (i : Fin (chains l))
    (hz : (package91 l).vec w.val i = 0) : 0 < depth w i := by
  have h := (package91 l).shape
  unfold depth Row.start Row.top Row.width
  rw [hz]; split <;> omega

def wt (w : HTWord l) := mark (package91 l) (tilt l) w.val
theorem wt_eq (w : HTWord l) :
    wt w = ∏ i : Fin (chains l), if depth w i = 0 then tilt l else den := by
  rw [← size_eq l]
  unfold wt mark
  apply prod_congr rfl
  intro i _
  simp [digit, depth, Row.start, Row.vec]

theorem total_wt (l : Fin 4) :
    ∑ w : Sheet l, ∏ i, wt (w i) ≤ upper (package91 l) (tilt l) ^ leaves l := by
  rw [← Fintype.prod_sum (κ := fun _ : Leaf l => HTWord l) (fun _ w => wt w)]
  have he : ∑ w : HTWord l, wt w ≤ upper (package91 l) (tilt l) := by
    unfold wt
    rw [Finset.sum_coe_sort]
    exact marked_le _ _ (by fin_cases l <;> decide)
  simpa [Leaf] using Nat.pow_le_pow_left he (leaves l)

private theorem weight_form (w : Sheet l) :
    ∏ i, wt (w i) = tilt l ^ (exposed w).card *
      den ^ (leaves l * chains l - (exposed w).card) := by
  let f (p : Pos l) := if depth (w p.1) p.2 = 0 then tilt l else den
  have h : ∏ i, wt (w i) = ∏ p : Pos l, f p := by
    rw [Fintype.prod_prod_type]; exact prod_congr rfl fun i _ => wt_eq _
  rw [h, ← prod_filter_mul_prod_filter_not univ (fun p : Pos l => depth (w p.1) p.2 = 0)]
  have a : ∏ p ∈ exposed w, f p = tilt l ^ (exposed w).card := by
    rw [← prod_const]
    apply prod_congr rfl; intro p hp; exact if_pos (mem_filter.mp hp).2
  unfold exposed at a
  rw [a]
  congr 1
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Pos l)))
    (fun p => depth (w p.1) p.2 = 0)
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hc
  unfold exposed
  rw [← hc, Nat.add_sub_cancel_left, ← prod_const]
  apply prod_congr rfl; intro p hp; exact if_neg (mem_filter.mp hp).2

theorem costly (w : Sheet l) (h : D l ≤ (exposed w).card) : lower l ≤ ∏ i, wt (w i) := by
  have hle : (exposed w).card ≤ leaves l * chains l := by
    simpa [Pos] using (card_le_univ (exposed w))
  have hd : den ≤ tilt l := by fin_cases l <;> decide
  rw [lower, weight_form]
  generalize ek : D l - 1 = k at *
  have hk : k ≤ (exposed w).card := by omega
  rw [show leaves l * chains l - k =
    ((exposed w).card - k) + (leaves l * chains l - (exposed w).card) by omega, pow_add, ← mul_assoc]
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)).trans (by rw [← pow_add, Nat.add_sub_of_le hk])

def crowded (l : Fin 4) := univ.filter fun w : Sheet l => D l ≤ (exposed w).card

/-- Cross-multiplied uniform-sheet bound, already including the union over trees. -/
theorem tail (l : Fin 4) :
    trees l * 2^168 * (crowded l).card ≤ Fintype.card (Sheet l) := by
  have pos : 0 < lower l := by
    have ht : 0 < tilt l := by fin_cases l <;> decide
    unfold lower den; positivity
  have card : Fintype.card (Sheet l) = good l ^ leaves l := by
    simp [Sheet,Leaf,HTWord,good_eq]
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [mul_assoc,card]
  refine le_trans (Nat.mul_le_mul_left _ ?_) (certificate l)
  rw [← smul_eq_mul, ← sum_const]
  exact (sum_le_sum (fun w hw => costly w (mem_filter.mp hw).2)).trans
    ((sum_le_sum_of_subset (subset_univ _)).trans (total_wt l))

end ShrincsGolfCandidate.S2769.CosetNTT

/-! First acceptance, refusal, and permutations of successful ranks in fullU. -/
namespace ShrincsGolfCandidate.S2769.CosetNTT
open S54F S2769 ShrincsGolf OracleComp OracleSpec Finset
open S2795.Scheme (evalWithAnswerFn_hQuery)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def carry (l : Fin 4) := htCarryT l
def total (l : Fin 4) := N_HTX l
theorem total_eq (l : Fin 4) : (package91 l).totalWords.card = total l := by
  fin_cases l
  · exact Row.row0.1
  · exact Row.row1.1
  · exact Row.row2.1
  · exact Row.row3.1

/-- Partition the low 144 bits by overflow, multiplicity, carry, then rank.
Refused ranks retain their identity. Any bijection within these classes works. -/
abbrev Code (l : Fin 4) := Fin (2^112) ×
  (Fin (2^144 - 124275 * carry l * total l) ⊕
    Fin 124275 × Fin (carry l) × (Fin (total l - good l) ⊕ HTWord l))
abbrev Decode (l : Fin 4) := BitVec 256 ≃ Code l

theorem code_size (l : Fin 4) : Fintype.card (Code l) = 2^256 := by
  simp only [Code,HTWord,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,Fintype.card_coe,good_eq]
  fin_cases l <;> decide +kernel

theorem exists_decode (l : Fin 4) : Nonempty (Decode l) :=
  ⟨Fintype.equivOfCardEq (by rw [code_size]; simp)⟩

variable {l : Fin 4}
abbrev Bank (l : Fin 4) := (Node × Node) → Code l

def payload (cr : Fin (carry l)) (a : Code l) : Option (HTWord l) :=
  match a.2 with
  | .inr (_,c,.inr w) => if c = cr then some w else none
  | _ => none
def skip (cr : Fin (carry l)) (a : Code l) : Bool :=
  match a.2 with
  | .inr (_,c,.inl _) => decide (c = cr)
  | _ => false
def judge (d : Decode l) (cr : Fin (carry l)) : Judge :=
  ⟨fun a => (payload cr (d a)).isSome, fun a => skip cr (d a)⟩

structure Engine (l : Fin 4) where
  cr : Fin (carry l)
  fill : Half → Half
  fuel : Nat
  init : Half

abbrev Pair := VT × VT
def key (p : Pair) : Node × Node := (p.1.val,p.2.val)

/-- First accepted pair. The bank is indexed by the pair, even on a repeated read. -/
def pick (e : Engine l) (a : Bank l) : Nat → Nat → Half → Option Pair
  | 0, _, _ => none
  | n+1, j, H =>
    let x := e.fill H
    match x.q with
    | [] => none
    | p :: ps =>
      let y := a (key p)
      if (payload e.cr y).isSome then some p
      else if skip e.cr y && j == 0 then none
      else pick e a n (if skip e.cr y then j-1 else j) { x with q := ps }

def winner (e : Engine l) (a : Bank l) := pick e a e.fuel 13 e.init
def selected (e : Engine l) (a : Bank l) :=
  (winner e a).bind fun p => payload e.cr (a (key p))

theorem accepted (e : Engine l) (a : Bank l) (n j : Nat) (H : Half) (p : Pair)
    (h : pick e a n j H = some p) : (payload e.cr (a (key p))).isSome := by
  induction n generalizing H j with
  | zero => cases h
  | succ n ih =>
    rw [pick] at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h; assumption
      · split at h
        · cases h
        · exact ih _ _ h

def machine (cr : Fin (carry l)) (h : Hash) (c : Ctx) (b n : Nat) (tl tr : Tr) (k : Nat) :
    Engine l :=
  ⟨cr,fun H => (evalWithAnswerFn h (fillM b (nextM c tl (k-1) (2*0))
    (nextM c tr (k-1) (2*0+1)) (tl.cap + tr.cap) H)).2, n, ⟨St.init tl, St.init tr, [], [], []⟩⟩
def answers (d : Decode l) (h : Hash) (c : Ctx) (k : Nat) : Bank l :=
  fun p => d (h (c.ask k 0 0 p.1 p.2))

/-- Exact execution identity for the repository's retryable search, at every hash.
No assumption on clean lists, success or independence is needed for this identity. -/
theorem full_eq (d : Decode l) (cr : Fin (carry l)) (h : Hash) (c : Ctx)
    (b n : Nat) (tl tr : Tr) (k : Nat) :
    evalWithAnswerFn h (fullU c (judge d cr) (.join b n tl tr) k) =
    winner (machine cr h c b n tl tr k) (answers d h c k) := by
  suffices hh : ∀ m j H, evalWithAnswerFn h (tryM c (judge d cr) restU b tl tr k m j H) =
      pick (machine cr h c b n tl tr k) (answers d h c k) m j H from hh n 13 _
  intro m
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro j H
    rw [S2769.tryM,evalWithAnswerFn_bind,pick]
    simp only [machine]
    generalize evalWithAnswerFn h (fillM b (nextM c tl (k - 1) (2 * 0))
      (nextM c tr (k - 1) (2 * 0 + 1)) (tl.cap + tr.cap) H) = y
    obtain ⟨ok, ⟨s,t,xs,ys,ps⟩⟩ := y
    cases ps with
    | nil => rfl
    | cons p ps =>
      dsimp only
      rw [evalWithAnswerFn_bind,evalWithAnswerFn_hQuery]
      simp only [judge, Judge.stop, Judge.left, answers, key]
      by_cases hw : (payload cr (d (h (c.ask k 0 0 p.1.val p.2.val)))).isSome = true
      · erw [if_pos hw, if_pos hw]; rfl
      · erw [if_neg hw, if_neg hw]
        by_cases hs : (skip cr (d (h (c.ask k 0 0 p.1.val p.2.val))) && j == 0) = true
        · erw [if_pos hs, if_pos hs]; rfl
        · erw [if_neg hs, if_neg hs]; exact ih _ _

def move (π : Equiv.Perm (HTWord l)) : Equiv.Perm (Code l) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
      (Equiv.sumCongr (Equiv.refl _) π))))

theorem move_law (π : Equiv.Perm (HTWord l)) (cr : Fin (carry l)) (x : Code l) :
    payload cr (move π x) = (payload cr x).map π ∧ skip cr (move π x) = skip cr x := by
  rcases x with ⟨u,v|⟨j,c,b|w⟩⟩
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · change (if c = cr then some (π w) else none) = (if c = cr then some w else none).map π ∧ _
    split <;> exact ⟨rfl,rfl⟩

def shift (π : Equiv.Perm (HTWord l)) : Equiv.Perm (Bank l) := Equiv.piCongrRight fun _ => move π
theorem same_winner (π : Equiv.Perm (HTWord l)) (e : Engine l) (a : Bank l) :
    winner e (shift π a) = winner e a := by
  suffices hh : ∀ n j H, pick e (shift π a) n j H = pick e a n j H from hh _ _ _
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro j H
    rw [pick,pick]
    dsimp only
    cases (e.fill H).q with
    | nil => rfl
    | cons p ps =>
      have h := move_law π e.cr (a (key p))
      change payload _ (shift π a (key p)) = _ ∧ skip _ (shift π a (key p)) = _ at h
      simp only [h.1,h.2,Option.isSome_map,ih]

theorem selected_moves (π : Equiv.Perm (HTWord l)) (e : Engine l) (a : Bank l) :
    selected e (shift π a) = (selected e a).map π := by
  unfold selected
  rw [same_winner]; cases winner e a with
  | none => rfl
  | some p => exact (move_law π e.cr (a (key p))).1

end ShrincsGolfCandidate.S2769.CosetNTT

/-! The joint law of successful words under conditioning on the winning pairs. -/
namespace ShrincsGolfCandidate.S2769.CosetNTT
open S54F S2769 Finset
set_option maxHeartbeats 1000000
abbrev Engines (l : Fin 4) := Leaf l → Engine l
abbrev Draw (l : Fin 4) := (Leaf l → Bank l) × Sheet l
abbrev Action (l : Fin 4) := Leaf l → Equiv.Perm (HTWord l)
variable {l : Fin 4}

/-- The extra independent word is used only to complete a failed search for the tail test.
It is never returned. -/
def padded (e : Engines l) (a : Draw l) : Sheet l :=
  fun i => (selected (e i) (a.1 i)).getD (a.2 i)
def wins (e : Engines l) (a : Draw l) := fun i => winner (e i) (a.1 i)

def changeWords (π : Action l) : Equiv.Perm (Draw l) :=
  Equiv.prodCongr (Equiv.piCongrRight fun i => shift (π i)) (Equiv.piCongrRight π)

theorem wins_fixed (π : Action l) (e : Engines l) (a : Draw l) :
    wins e (changeWords π a) = wins e a := funext fun _ => same_winner _ _ _

theorem padded_moves (π : Action l) (e : Engines l) (a : Draw l) (i : Leaf l) :
    padded e (changeWords π a) i = π i (padded e a i) := by
  change (selected (e i) (shift (π i) (a.1 i))).getD (π i (a.2 i)) = _
  rw [selected_moves, padded]
  cases selected (e i) (a.1 i) <;> rfl

/-- Fixing which pair won at *every* leaf, including all failures, leaves equal
numbers of tables for any two prescribed vectors of padded words. -/
theorem equal_fibres (e : Engines l) (S : Finset (Draw l))
    (hs : ∀ a b, wins e a = wins e b → a ∈ S → b ∈ S) (x y : Sheet l) :
    (S.filter fun a => padded e a = x).card = (S.filter fun a => padded e a = y).card := by
  classical
  suffices le : ∀ u v : Sheet l, (S.filter fun a => padded e a = u).card ≤
      (S.filter fun a => padded e a = v).card from le_antisymm (le x y) (le y x)
  intro u v
  let π : Action l := fun i => Equiv.swap (u i) (v i)
  apply card_le_card_of_injOn (changeWords π) _ (changeWords π).injective.injOn
  intro a ha
  obtain ⟨ha,h⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hs a _ (wins_fixed π e a).symm ha,
    funext fun i => by rw [padded_moves,h]; exact Equiv.swap_apply_left _ _⟩

theorem selected_tail (e : Engines l) (S : Finset (Draw l))
    (hs : ∀ a b, wins e a = wins e b → a ∈ S → b ∈ S) :
    trees l * 2^168 * (S.filter fun a => padded e a ∈ crowded l).card ≤ S.card := by
  classical
  obtain h|⟨a,_⟩ := S.eq_empty_or_nonempty
  · simp [h]
  let m := (S.filter fun b => padded e b = padded e a).card
  have count (U : Finset (Sheet l)) :
      (S.filter fun b => padded e b ∈ U).card = U.card * m := by
    rw [← sum_card_fiberwise_eq_card_filter, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun _ _ => equal_fibres e S hs _ _
  have full := count univ
  simp only [mem_univ,filter_true,card_univ] at full
  rw [count, full, ← mul_assoc]
  exact Nat.mul_le_mul_right m (tail l)

/-- Uniform 256-bit tables are equivalent to the coded tables plus the same padding. -/
def codeTables (d : Decode l) :
    ((Leaf l → (Node × Node) → BitVec 256) × Sheet l) ≃ Draw l :=
  Equiv.prodCongr (Equiv.piCongrRight fun _ => Equiv.piCongrRight fun _ => d) (Equiv.refl _)

end ShrincsGolfCandidate.S2769.CosetNTT

/-! Adaptive disclosure histories and consistency of cached outcomes. -/
namespace ShrincsGolfCandidate.S2769.CosetNTT
open S54F S2769 ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Finset
open S2795.Red S2795.Wire
open scoped ENNReal
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
variable {l : Fin 4}

theorem distinct_queries (tree : Fin (2^64)) :
    Function.Injective (fun x : Leaf l × Node × Node =>
      wireHWots l tree x.1 0 x.2.1 x.2.2) := by
  intro x y he
  have b : leaves l ≤ 4096 := by fin_cases l <;> decide
  obtain ⟨_,_,hi,_,ha,hb⟩ := wireHWots_inj (l.isLt.trans (by decide)) (l.isLt.trans (by decide))
    tree.isLt tree.isLt (x.1.isLt.trans_le b) (y.1.isLt.trans_le b) (by decide) (by decide) he
  exact Prod.ext (Fin.ext hi) (Prod.ext ha hb)

def node (u : Fin P) : Node := BitVec.ofNat 129 u.val
theorem node_inj : Function.Injective node := by
  have he (u : Fin P) : (node u).toNat = u.val := by
    rw [node,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (u.isLt.trans (by decide : P < 2^129))]
  exact fun a b h => Fin.ext (by rw [← he a,h,he])

/-- Positive-depth values are site outputs in the planted game. Depth zero
reads the field polynomial. The second argument of post counts from step one. -/
abbrev Post (l : Fin 4) := Pos l → Nat → Node
def value (post : Post l) (a : Coef l) (p : Pos l) : Nat → Node
  | 0 => node (start a p)
  | j+1 => post p j

def opening (post : Post l) (a : Coef l) (i : Leaf l) (w : HTWord l) :=
  fun c : Fin (chains l) => value post a (i,c) (depth w c)
def seeds (a : Coef l) (i : Leaf l) : Sends := fun c =>
  if h : c < chains l then node (start a (i,⟨c,h⟩)) else 0

/-- At the actual fold interface, the planted labels need to agree only at
positive steps. The initial-value identity follows from run_spec. -/
theorem fold_opening (post : Post l) (a : Coef l) (i : Leaf l) (w : HTWord l)
    (addr : Address) (h : Hash) (nonce : Nat) (hn : nonce < mNonce (package91 l).layer)
    (hpost : ∀ (c : Fin (chains l)) j, j < (package91 l).top c →
      post (i,c) j = (evalWithAnswerFn h ((package91 l).generateM addr nonce (seeds a i))).2 c (j+1)) :
    (evalWithAnswerFn h ((package91 l).signM addr nonce (seeds a i) ((package91 l).vec w.val))).map
      (fun z => fun c : Fin (chains l) => z.2 c) = some (opening post a i w) := by
  have hw := ((package91 l).mem_good w.val).mp w.property
  rw [(Row.honest hw addr nonce h (seeds a i) hn).1,Option.map_some]
  congr 1
  funext c
  have hc : c.val < (package91 l).size := by rw [size_eq]; exact c.isLt
  change (evalWithAnswerFn h ((package91 l).generateM addr nonce (seeds a i))).2 c (depth w c) =
    value post a (i,c) (depth w c)
  cases hd : depth w c with
  | zero =>
    let r := package91 l
    have hr : r.Runs addr h (fun _ => True) r.top (seeds a i) r.size
        (evalWithAnswerFn h (r.runM addr r.top (seeds a i) r.size)) :=
      Row.run_spec (fun _ _ => le_rfl) (fun _ _ => trivial)
    have h0 := (hr c hc).1
    simp only [Row.start,Nat.sub_self,seeds,dif_pos c.isLt] at h0
    simp only [Row.generateM,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    exact h0
  | succ j =>
    exact (hpost c j (by unfold depth Row.start at hd; omega)).symm

/-- The state for a fixed tree. Each index refers to the child search whose
winner supplies the word at that leaf. Cache entries are successful words. -/
abbrev Cache (l : Fin 4) := Leaf l → Option (HTWord l)
abbrev Response (l : Fin 4) := Option (HTWord l × (Fin (chains l) → Node))
structure Request (l : Fin 4) where
  leaf : Leaf l
  publish : Bool
  fresh : Bool
abbrev Event (l : Fin 4) := Request l × Response l

inductive Strategy (l : Fin 4) where
  | stop
  | visit (r : Request l) (next : Response l → Strategy l)

def look (e : Engines l) (z : Draw l) (cache : Cache l) (r : Request l) :=
  let c := if r.fresh then fun _ => none else cache
  let w := (c r.leaf).or (selected (e r.leaf) (z.1 r.leaf))
  (w, Function.update c r.leaf w)

def ValidCache (e : Engines l) (z : Draw l) (cache : Cache l) :=
  ∀ i w, cache i = some w → selected (e i) (z.1 i) = some w

theorem lookup (e : Engines l) (z : Draw l) (cache : Cache l) (r : Request l)
    (hc : ValidCache e z cache) :
    (look e z cache r).1 = selected (e r.leaf) (z.1 r.leaf) ∧
    ValidCache e z (look e z cache r).2 := by
  let c : Cache l := if r.fresh then fun _ => none else cache
  have hv : ValidCache e z c := by unfold c; split; · intro i w h; cases h
                                   exact hc
  have hw : (look e z cache r).1 = selected (e r.leaf) (z.1 r.leaf) := by
    change (c r.leaf).or _ = _
    cases he : c r.leaf with
    | none => rfl
    | some w => exact (hv _ _ he).symm
  refine ⟨hw,fun i w h => ?_⟩
  change Function.update c r.leaf (look e z cache r).1 i = some w at h
  by_cases hi : i = r.leaf
  · subst i; rwa [Function.update_self,hw] at h
  · rw [Function.update_of_ne hi] at h; exact hv _ _ h

def reply (post : Post l) (a : Coef l) (r : Request l) (w : Option (HTWord l)) : Response l :=
  if r.publish then w.map (fun v => (v,opening post a r.leaf v)) else none

def run (e : Engines l) (z : Draw l) (post : Post l) (a : Coef l) :
    Strategy l → Cache l → List (Event l)
  | .stop, _ => []
  | .visit r next, c =>
    let d := look e z c r
    let y := reply post a r d.1
    (r,y) :: run e z post a (next y) d.2

def known : List (Event l) → Finset (Pos l)
  | [] => ∅
  | (_,none) :: xs => known xs
  | (r,some (w,_)) :: xs =>
    (univ.filter fun p : Pos l => p.1 = r.leaf ∧ depth w p.2 = 0) ∪ known xs

theorem consistent (e : Engines l) (z : Draw l) (post : Post l) (a : Coef l)
    (s : Strategy l) (c : Cache l) (hc : ValidCache e z c) (r : Request l) (w : HTWord l)
    (v : Fin (chains l) → Node) (h : (r,some (w,v)) ∈ run e z post a s c) :
    selected (e r.leaf) (z.1 r.leaf) = some w ∧ v = opening post a r.leaf w := by
  induction s generalizing c with
  | stop => cases h
  | visit q next ih =>
    rw [run,List.mem_cons] at h
    obtain ⟨hw,hc'⟩ := lookup e z c q hc
    rcases h with h|h
    · obtain ⟨rfl,h⟩ := Prod.mk.inj h
      rw [hw,reply] at h
      split at h
      · obtain ⟨u,hu,he⟩ := Option.map_eq_some_iff.mp h.symm
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact ⟨hu,rfl⟩
      · cases h
    · exact ih _ _ hc' h

theorem replay (e : Engines l) (z : Draw l) (post : Post l) (a b : Coef l)
    (s : Strategy l) (c : Cache l)
    (eq : ∀ p ∈ known (run e z post a s c), start b p = start a p) :
    run e z post b s c = run e z post a s c := by
  induction s generalizing c with
  | stop => rfl
  | visit r next ih =>
    rw [run] at eq
    rw [run,run]
    have he : reply post b r (look e z c r).1 = reply post a r (look e z c r).1 := by
      unfold reply at *
      split
      · rename_i h
        rw [if_pos h] at eq
        cases hh : (look e z c r).1 with
        | none => rfl
        | some w =>
          rw [hh,Option.map_some,known] at eq
          simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
          funext i
          unfold opening
          cases hd : depth w i with
          | zero =>
            exact congrArg node (eq (r.leaf,i) (mem_union_left _
              (mem_filter.mpr ⟨mem_univ _,rfl,hd⟩)))
          | succ => rfl
      · rfl
    rw [he]
    congr 1
    apply ih
    intro p hp
    apply eq
    cases hr : reply post a r (look e z c r).1 with
    | none => rw [hr] at hp; exact hp
    | some w => rw [hr] at hp; exact mem_union_right _ hp

theorem repeated (e : Engines l) (z : Draw l) (post : Post l) (a : Coef l)
    (s : Strategy l) (c : Cache l) (hc : ValidCache e z c)
    {r t : Request l} {x y : HTWord l × (Fin (chains l) → Node)}
    (hi : r.leaf = t.leaf) (h : (r,some x) ∈ run e z post a s c)
    (k : (t,some y) ∈ run e z post a s c) : x = y := by
  obtain ⟨hx,ex⟩ := consistent e z post a s c hc r x.1 x.2 h
  obtain ⟨hy,ey⟩ := consistent e z post a s c hc t y.1 y.2 k
  rw [hi] at hx ex
  have hw := Option.some.inj (hx.symm.trans hy)
  exact Prod.ext hw (by rw [ex,ey,hw])

theorem failed (e : Engines l) (z : Draw l) (post : Post l) (a : Coef l)
    (c : Cache l) (hc : ValidCache e z c) (r : Request l)
    (h : winner (e r.leaf) (z.1 r.leaf) = none) :
    reply post a r (look e z c r).1 = none := by
  rw [(lookup e z c r hc).1,reply,selected,h]
  split <;> rfl

theorem cached (e : Engines l) (z : Draw l) (c : Cache l) (r t : Request l)
    (ht : t.fresh = false) (hi : t.leaf = r.leaf) {w : HTWord l}
    (h : (look e z c r).1 = some w) :
    (look e z c r).2 t.leaf = some w ∧ (look e z (look e z c r).2 t).1 = some w := by
  have hw : (look e z c r).2 t.leaf = some w := by
    dsimp only [look] at *
    rw [hi, Function.update_self]; exact h
  refine ⟨hw,?_⟩
  simp only [look,ht,Bool.false_eq_true,if_false] at *
  rw [hw]; rfl

theorem bounded (e : Engines l) (z : Draw l) (post : Post l) (a : Coef l)
    (s : Strategy l) (c : Cache l) (hc : ValidCache e z c) :
    known (run e z post a s c) ⊆ exposed (padded e z) := by
  induction s generalizing c with
  | stop => exact empty_subset _
  | visit r next ih =>
    rw [run]
    obtain ⟨hw,hc'⟩ := lookup e z c r hc
    cases hy : reply post a r (look e z c r).1 with
    | none => exact ih _ _ hc'
    | some x =>
      rw [known]
      apply union_subset _ (ih _ _ hc')
      rw [hw,reply] at hy
      split at hy
      · obtain ⟨u,hu,he⟩ := Option.map_eq_some_iff.mp hy
        subst x
        intro p hp
        obtain ⟨hi,hd⟩ := (mem_filter.mp hp).2
        apply mem_filter.mpr
        exact ⟨mem_univ _,by rw [hi,padded,hu]; exact hd⟩
      · cases hy

end ShrincsGolfCandidate.S2769.CosetNTT

/-! Free resets and the hidden-start price for uniform coefficient vectors. -/
namespace ShrincsGolfCandidate.S2769.CosetNTT
open S54F S2769 ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Finset
open S2795.Red
open scoped ENNReal
set_option maxHeartbeats 800000
variable {l : Fin 4} {Ω : Type}

/-- Other planted coordinates and observations are arbitrary. They can fix
the whole positive-depth tape, public reads, pair outcomes and search log.
The adaptive continuation gets exactly the words and values actually opened. -/
structure Context (l : Fin 4) (Ω : Type) where
  engines : Ω → Engines l
  bank : Ω → Draw l
  post : Ω → Post l
  strategy : Ω → Strategy l
  side : Ω → Prop

def Context.log (g : Context l Ω) (z : Ω × Coef l) :=
  run (g.engines z.1) (g.bank z.1) (g.post z.1) z.2 (g.strategy z.1) (fun _ => none)
def Seen (g : Context l Ω) (t : List (Event l)) (z : Ω × Coef l) :=
  g.side z.1 ∧ g.log z = t

/-- This is the replacement for PkE.start_resets. Only the tree-wide count
matters, and the frame may include points from any signed leaves. -/
theorem start_resets (g : Context l Ω) (t : List (Event l)) (hk : (known t).card < D l)
    (p : Pos l) (hp : p ∉ known t) :
    ∃ put, Gen.Free (Seen g t) (fun z => start z.2 p) put := by
  have hn : D l ≤ Fintype.card (Pos l) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; fin_cases l <;> decide
  obtain ⟨f,hget,hput,hid,hframe⟩ := Gen.start_free points (known t) p hp hk hn
  refine ⟨fun z u => (z.1,f z.2 u),fun z u => hget z.2 u,fun z u v =>
    Prod.ext rfl (hput z.2 u v),fun z => Prod.ext rfl (hid z.2),?_⟩
  rintro ⟨x,a⟩ u ⟨hs,rfl⟩
  exact ⟨hs,replay _ _ _ a (f a u) _ _ (hframe a u)⟩

theorem start_hidden [Finite Ω] (g : Context l Ω) (t : List (Event l))
    (ht : ∃ z, Seen g t z) (hk : (known t).card < D l)
    (p : Pos l) (hp : p ∉ known t) (x : Node) :
    Pr[fun z => node (start z.2 p) = x | Gen.unif (Seen g t) ht] ≤ 1 / (P : ℝ≥0∞) := by
  obtain ⟨_,h⟩ := start_resets g t hk p hp
  refine h.prob_le ht (A := fun y => node y = x) ?_
  rw [Gen.prob_uniform,Nat.card_fin]
  apply ENNReal.div_le_div_right
  have : Subsingleton {u // node u = x} :=
    ⟨fun a b => Subtype.ext (node_inj (a.2.trans b.2.symm))⟩
  exact_mod_cast Finite.card_le_one_iff_subsingleton.2 this

/-- Failure of the required frame size is paid once, before an adaptive strategy
can choose which leaves to request. Even the strategy and all other coordinates
can be chosen after seeing the entire word bank. -/
theorem overflow (e : Engines l) (S : Finset (Draw l))
    (hs : ∀ a b, wins e a = wins e b → a ∈ S → b ∈ S)
    (post : Draw l → Post l) (coef : Draw l → Coef l) (s : Draw l → Strategy l) :
    trees l * 2^168 * (S.filter fun z =>
      D l ≤ (known (run e z (post z) (coef z) (s z) (fun _ => none))).card).card ≤ S.card := by
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (selected_tail e S hs)
  intro z hz
  obtain ⟨hz,hk⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,mem_filter.mpr ⟨mem_univ _,hk.trans (card_le_card
    (bounded _ _ _ _ _ _ (fun i w h => by cases h)))⟩⟩

/-- Price for one guess, comparing the original and new primes without
rounding. The overflow term is separate and is not multiplied by guesses. -/
theorem ratio : (135 * 2^121 - 7 : Nat) * 2^107 ≤ P * (2^107+1) := by decide +kernel

end ShrincsGolfCandidate.S2769.CosetNTT

/-! Physical call IDs and independence of lower fills from the word-answer table. -/
namespace ShrincsGolfCandidate.S2769.CosetNTT
open S2769 ShrincsGolf OracleComp OracleSpec S2795.Wire
open S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind
  evalWithAnswerFn_congr_of_onlyQueries)
set_option maxHeartbeats 800000
variable {l : Fin 4}

def low (q : Query) := queryTag q = TAG_CIRCUIT

structure Lower (c : Ctx) : Prop where
  ask : ∀ k i n a b, low (c.ask k i n a b)
  finish : ∀ k i a, OnlyQueries low (c.finish k i a)

/-- The up-search changes only the last question. The definition is below
the scheme so the disclosure law does not import the codec. -/
def upCtx (c : Ctx) (K l tree lf : Nat) : Ctx :=
  { c with ask := fun k i n a b => if k = K then wireHWots l tree lf 0 a b else c.ask k i n a b }

private theorem fill_low {b : Nat} {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (hl : ∀ s, OnlyQueries low (nl s)) (hr : ∀ s, OnlyQueries low (nr s)) :
    ∀ n H, OnlyQueries low (fillM b nl nr n H)
  | 0, _ => trivial
  | n+1,H => by
    rw [fillM]; split_ifs
    · exact onlyQueries_pure _ _
    · refine onlyQueries_bind (hl _) fun y => ?_
      rcases y with ⟨_|x,l'⟩
      · exact onlyQueries_pure _ _
      · exact fill_low hl hr n _
    · refine onlyQueries_bind (hr _) fun y => ?_
      rcases y with ⟨_|y,r'⟩
      · exact onlyQueries_pure _ _
      · exact fill_low hl hr n _

private theorem below {c : Ctx} (hc : Lower c) (K layer tree lf : Nat) :
    ∀ t k i s, k < K → OnlyQueries low (nextM (upCtx c K layer tree lf) t k i s) := by
  have ask (k i n a b) (hk : k < K) : low ((upCtx c K layer tree lf).ask k i n a b) := by
    simp only [upCtx,if_neg hk.ne]; exact hc.ask ..
  intro t
  induction t with
  | tip r =>
    intro k i s hk
    cases s with
    | tip seen =>
      rw [nextM]; split
      · exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (ask _ _ _ _ _ hk)) fun a =>
          onlyQueries_bind (hc.finish _ _ a) fun _ => onlyQueries_pure _ _
      · exact onlyQueries_pure _ _
    | join => exact onlyQueries_pure _ _
  | join b n tl tr il ir =>
    intro k i s hk
    cases s with
    | tip => exact onlyQueries_pure _ _
    | join seen x y xs ys q =>
      rw [nextM]; split
      · refine onlyQueries_bind (fill_low (fun s => il _ _ s (by omega))
          (fun s => ir _ _ s (by omega)) _ _) fun y => ?_
        obtain ⟨ok,H⟩ := y
        dsimp only
        split
        · exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (ask _ _ _ _ _ hk)) fun a =>
            onlyQueries_bind (hc.finish _ _ a) fun _ => onlyQueries_pure _ _
        · exact onlyQueries_pure _ _
      · exact onlyQueries_pure _ _

structure Search (l : Fin 4) where
  c : Ctx
  lowCalls : Lower c
  cr : Fin (carry l)
  b : Nat
  n : Nat
  left : Tr
  right : Tr
  k : Nat
  pos : 0 < k

def Search.ctx (s : Search l) (tree : Fin (2^64)) (i : Leaf l) :=
  upCtx s.c s.k l tree i

def Search.engine (s : Search l) (tree : Fin (2^64)) (i : Leaf l) (h : Hash) :=
  machine s.cr h (s.ctx tree i) s.b s.n s.left s.right s.k

theorem Search.fixed (s : Search l) (tree : Fin (2^64)) (i : Leaf l) (h g : Hash)
    (he : ∀ q, low q → h q = g q) : s.engine tree i h = s.engine tree i g := by
  unfold engine machine
  congr 1
  funext H
  have hk : s.k - 1 < s.k := Nat.sub_lt s.pos (by decide)
  exact congrArg Prod.snd (evalWithAnswerFn_congr_of_onlyQueries
    (fill_low (fun x => below s.lowCalls _ _ _ _ _ _ _ x hk)
      (fun x => below s.lowCalls _ _ _ _ _ _ _ x hk) _ _) he)

end ShrincsGolfCandidate.S2769.CosetNTT

/-! The 144-bit partition and the selected-word bound on physical answer tables. -/
namespace ShrincsGolfCandidate.S2769.CosetNTT
open S2769 ShrincsGolf OracleComp OracleSpec S2795.Wire Finset
set_option maxHeartbeats 1000000
variable {l : Fin 4}

abbrev Rank (l : Fin 4) := Fin (total l) ≃ (Fin (total l - good l) ⊕ HTWord l)
theorem rank_exists (l : Fin 4) : Nonempty (Rank l) := by
  apply Nonempty.intro
  apply Fintype.equivOfCardEq
  simp only [HTWord,Fintype.card_fin,Fintype.card_sum,Fintype.card_coe,good_eq]
  fin_cases l <;> decide +kernel

/-- Split at 144 bits. The initial interval is read in radix total, then carry,
then 124275. Only the order of the fixed-sum words is a parameter. -/
def decode (r : Rank l) : Decode l :=
  let bits : BitVec 256 ≃ Fin (2^112 * 2^144) :=
    (show BitVec 256 ≃ Fin (2^256) from ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩).trans
      (finCongr (by decide +kernel))
  let split : Fin (2^144) ≃ Fin (124275 * (carry l * total l)) ⊕
      Fin (2^144 - 124275 * carry l * total l) :=
    (finCongr (by fin_cases l <;> decide +kernel)).trans finSumFinEquiv.symm
  let body : Fin (124275 * (carry l * total l)) ≃
      Fin 124275 × Fin (carry l) × (Fin (total l - good l) ⊕ HTWord l) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _)
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) r)))
  (bits.trans finProdFinEquiv.symm).trans (Equiv.prodCongr (Equiv.refl _)
    ((split.trans (Equiv.sumComm _ _)).trans (Equiv.sumCongr (Equiv.refl _) body)))

abbrev Raw (l : Fin 4) := Leaf l → (Node × Node) → BitVec 256
def addr (l : Fin 4) (t : Fin (2^64)) (x : Leaf l × Node × Node) :=
  wireHWots l t x.1 0 x.2.1 x.2.2
noncomputable def install (t : Fin (2^64)) (h : Hash) (a : Raw l) : Hash :=
  Function.extend (addr l t) (fun x => a x.1 x.2) (fun q => h q)

theorem read (t : Fin (2^64)) (h : Hash) (a : Raw l) (i : Leaf l) (p : Node × Node) :
    install t h a (wireHWots l t i 0 p.1 p.2) = a i p :=
  (distinct_queries t).extend_apply (fun x => a x.1 x.2) (fun q => h q) (i,p)

theorem unchanged (t : Fin (2^64)) (h : Hash) (a : Raw l) (q : Query) (hq : low q) :
    install t h a q = h q := by
  apply Function.extend_apply'
  rintro ⟨x,rfl⟩
  rw [low,addr,queryTag_wireHWots] at hq
  contradiction

def engines (t : Fin (2^64)) (h : Hash) (s : Leaf l → Search l) : Engines l := fun i =>
  (s i).engine t i h
def coded (d : Decode l) (a : Raw l) (i : Leaf l) : Bank l := fun p => d (a i p)

/-- The winning pair and the word from the accepted reread in the physical search. -/
def actual (t : Fin (2^64)) (h : Hash) (r : Rank l) (s : Search l) (i : Leaf l) :=
  let c := s.ctx t i
  let p := evalWithAnswerFn h (fullU c (judge (decode r) s.cr) (.join s.b s.n s.left s.right) s.k)
  (p,p.bind fun y => payload s.cr (decode r (h (c.ask s.k 0 0 y.1.val y.2.val))))

theorem actual_eq (t : Fin (2^64)) (h : Hash) (r : Rank l) (s : Search l) (i : Leaf l) (a : Raw l) :
    actual t (install t h a) r s i =
      (winner (s.engine t i h) (coded (decode r) a i),
       selected (s.engine t i h) (coded (decode r) a i)) := by
  have he : answers (decode r) (install t h a) (s.ctx t i) s.k = coded (decode r) a i := by
    funext p
    simp only [answers,Search.ctx,upCtx,coded]
    rw [if_pos rfl]
    exact congrArg (decode r) (read t h a i p)
  have hw : evalWithAnswerFn (install t h a)
      (fullU (s.ctx t i) (judge (decode r) s.cr) (.join s.b s.n s.left s.right) s.k) =
      winner (s.engine t i h) (coded (decode r) a i) := by
    rw [full_eq, he, ← s.fixed t i (install t h a) h (unchanged t h a)]; rfl
  dsimp only [actual]
  rw [hw]
  unfold selected
  congr 2
  funext p
  exact congrArg (payload s.cr) (congrFun he (key p))

/-- Each tree's actual search table, with a dummy coordinate for failed leaves. -/
noncomputable def complete (t : Fin (2^64)) (h : Hash) (r : Rank l)
    (s : Leaf l → Search l) (z : Raw l × Sheet l) : Sheet l :=
  fun i => (actual t (install t h z.1) r (s i) i).2.getD (z.2 i)

theorem physical_tail (t : Fin (2^64)) (h : Hash) (r : Rank l) (s : Leaf l → Search l) :
    trees l * 2^168 * (univ.filter fun z => complete t h r s z ∈ crowded l).card ≤
      Fintype.card (Raw l × Sheet l) := by
  have b := selected_tail (engines t h s) univ (fun _ _ _ _ => mem_univ _)
  let f := codeTables (decode r)
  rw [Fintype.card_congr f, ← card_univ]
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn f ?_ f.injective.injOn)) b
  intro z hz
  have hh : complete t h r s z = padded (engines t h s) (f z) := by
    funext i; rw [complete, actual_eq]; rfl
  exact mem_filter.mpr ⟨mem_univ _,hh ▸ (mem_filter.mp hz).2⟩

end ShrincsGolfCandidate.S2769.CosetNTT

/-! A direct conditional count for reduced coefficients, without a uniformity assumption. -/
namespace ShrincsGolfCandidate.S2769.CosetNTT
open S2769 S2795.Red Finset OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option maxHeartbeats 800000
variable {l : Fin 4} {Ω : Type} [Finite Ω]

def project (z : Ω × Answers l) : Ω × Coef l := (z.1,reduce z.2)
theorem lift_count (S : Ω × Coef l → Prop) :
    Nat.card {z // S z} * (N l / M l) ≤ Nat.card {x // S (project x)} ∧
    Nat.card {x // S (project x)} ≤ Nat.card {z // S z} * (N l / M l + 1) := by
  classical
  let e : {x // S (project x)} ≃
      Σ z : {z // S z}, {a : Answers l // reduce a = z.val.2} :=
    { toFun := fun x => ⟨⟨project x.val,x.property⟩,⟨x.val.2,rfl⟩⟩
      invFun := fun y => ⟨(y.1.val.1,y.2.val),by rw [project,y.2.property]; exact y.1.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨⟨o,v⟩,hs⟩,⟨a,ha⟩⟩
        change reduce a = v at ha
        subst v; rfl }
  let _ := Fintype.ofFinite {z // S z}
  rw [Nat.card_congr e,Nat.card_sigma,Nat.card_eq_fintype_card (α := {z // S z}),
    ← card_univ, ← smul_eq_mul, ← sum_const, ← smul_eq_mul, ← sum_const]
  exact ⟨sum_le_sum fun _ _ => (multiplicity _).1, sum_le_sum fun _ _ => (multiplicity _).2⟩

private theorem counting (g : Context l Ω) (t : List (Event l)) (hk : (known t).card < D l)
    (p : Pos l) (hp : p ∉ known t) (x : Node) :
    Nat.card {z // Seen g t z ∧ node (start z.2 p) = x} * P ≤ Nat.card {z // Seen g t z} := by
  obtain ⟨f,h⟩ := start_resets g t hk p hp
  rw [← Nat.card_fin P, ← Nat.card_prod]
  refine Nat.card_le_card_of_injective (fun z => ⟨f z.1.val z.2,h.mem _ _ z.1.property.1⟩) ?_
  rintro ⟨⟨a,ha,ea⟩,u⟩ ⟨⟨b,hb,eb⟩,v⟩ he
  have he' : f a u = f b v := congrArg Subtype.val he
  have hv : u = v := (h.get_put a u).symm.trans ((congrArg (fun z => start z.2 p) he').trans (h.get_put b v))
  have hs := node_inj (ea.trans eb.symm)
  refine Prod.ext (Subtype.ext ?_) hv
  calc
    a = f (f a u) (start a.2 p) := by rw [h.put_put,h.put_get]
    _ = f (f b v) (start b.2 p) := by rw [he',hs]
    _ = b := by rw [h.put_put,h.put_get]

/-- Posterior with the actual reduction of independent 256-bit answers.
The multiplicity ratio applies even for a very rare transcript. -/
theorem reduced_hidden (g : Context l Ω) (t : List (Event l))
    (ht : ∃ z, Seen g t (project z)) (hk : (known t).card < D l)
    (p : Pos l) (hp : p ∉ known t) (x : Node) :
    Pr[fun z => node (start (project z).2 p) = x |
        Gen.unif (fun z => Seen g t (project z)) ht] ≤
      (↑(2^126+1 : Nat) : ℝ≥0∞) / ↑(P * 2^126 : Nat) := by
  have hq : 2^126 ≤ N l / M l :=
    (Nat.le_div_iff_mul_le (pow_pos primeP.pos _ : 0 < M l)).mpr
      (by rw [mul_comm]; exact (budget l).1)
  have he : (N l / M l + 1) * 2^126 ≤ N l / M l * (2^126 + 1) := by
    rw [add_mul,mul_add,one_mul,mul_one]; omega
  have lo := (lift_count (Seen g t)).1
  have hi := (lift_count (fun z => Seen g t z ∧ node (start z.2 p) = x)).2
  have pos : Nonempty {z // Seen g t (project z)} := ⟨⟨_,ht.choose_spec⟩⟩
  have hP : 0 < P := primeP.pos
  rw [Gen.prob_unif, ENNReal.div_le_iff_le_mul (Or.inl (Gen.card_ne_zero' _))
    (Or.inl (ENNReal.natCast_ne_top _)), ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
  have final := calc
    _ ≤ _ := Nat.mul_le_mul_right (P*2^126) hi
    _ = _ := mul_mul_mul_comm _ _ P (2^126)
    _ ≤ _ := Nat.mul_le_mul (counting g t hk p hp x) he
    _ = (2^126+1) * (Nat.card {z // Seen g t z} * (N l / M l)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left (2^126+1) lo
  exact_mod_cast final

theorem fits_chain : (2^126+1 : ℚ) / (P * 2^126) ≤
    1 / (135 * 2^121) + 1 / 2^185 := by decide +kernel

end ShrincsGolfCandidate.S2769.CosetNTT

/-! Planted step outputs, actual fold openings and the limit of interpolation. -/
namespace ShrincsGolfCandidate.S2769.CosetNTT
open S54F S2769 ShrincsGolf OracleComp OracleSpec
set_option maxHeartbeats 800000
variable {l : Fin 4}

abbrev Site (l : Fin 4) := {x : Pos l × Nat // x.2 < (package91 l).top x.1.2}
abbrev Tape (l : Fin 4) := Site l → BitVec 256
def labels (y : Tape l) : Post l := fun p j =>
  if h : j < (package91 l).top p.2 then chainNodeOf (y ⟨(p,j),h⟩) else 0
def track (y : Tape l) (a : Coef l) (i : Leaf l) : Table := fun c =>
  if h : c < chains l then value (labels y) a (i,⟨c,h⟩) else fun _ => 0
def location (tree : Fin (2^64)) (i : Leaf l) : Address :=
  ⟨tree,⟨i.val,i.isLt.trans_le (by fin_cases l <;> decide)⟩⟩
def atStep (tree : Fin (2^64)) (y : Tape l) (a : Coef l) (s : Site l) :=
  let p := s.val.1
  let v := track y a p.1
  (package91 l).query (location tree p.1) v p.2 s.val.2 (v p.2 s.val.2)

theorem atStep_inj (tree : Fin (2^64)) (y : Tape l) (a : Coef l) :
    Function.Injective (atStep tree y a) := by
  intro x z h
  have b (p : Pos l) : p.2.val < (package91 l).size := by rw [size_eq]; exact p.2.isLt
  have he := Row.site_unique (b x.val.1) x.property (b z.val.1) z.property h
  exact Subtype.ext (Prod.ext (Prod.ext (Fin.ext (congrArg S2795.Red.Addr.i1 he))
    (Fin.ext (congrArg S2795.Red.Addr.i2 he))) (congrArg S2795.Red.Addr.step he))

noncomputable def plant (tree : Fin (2^64)) (y : Tape l) (a : Coef l) (h : Hash) : Hash :=
  Function.extend (atStep tree y a) y (fun q => h q)

theorem track_runs (tree : Fin (2^64)) (y : Tape l) (a : Coef l) (h : Hash) (i : Leaf l) :
    (package91 l).Runs (location tree i) (plant tree y a h) (fun _ => True)
      (package91 l).top (seeds a i) (package91 l).size (track y a i) := by
  intro c hc
  rw [size_eq] at hc
  refine ⟨by simp [track, Row.start,seeds,hc,value],fun j _ hj => ⟨trivial,?_⟩⟩
  let s : Site l := ⟨((i,⟨c,hc⟩),j),hj⟩
  have e : plant tree y a h (atStep tree y a s) = y s :=
    (atStep_inj tree y a).extend_apply y (fun q => h q) s
  change track y a i c (j+1) = chainNodeOf (plant tree y a h (atStep tree y a s))
  rw [e,track,dif_pos hc,value,labels,dif_pos hj]

theorem unique_run (r : Row) (addr : Address) (h : Hash) (seed : Sends)
    (v w : Table) (hv : r.Runs addr h (fun _ => True) r.top seed r.size v)
    (hw : r.Runs addr h (fun _ => True) r.top seed r.size w) :
    ∀ c < r.size, ∀ j ≤ r.top c, w c j = v c j := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro hc j hj
    induction j with
    | zero =>
      simpa only [Row.start,Nat.sub_self] using ((hw c hc).1.trans (hv c hc).1.symm)
    | succ j rec =>
      rw [((hw c hc).2 j (by simp [Row.start]) hj).2,
          ((hv c hc).2 j (by simp [Row.start]) hj).2,rec (by omega),
          Row.query_congr (w := v) _ _ (fun d hd => ih d hd (by omega) _ le_rfl)]

/-- All active-leaf recomputations with the same per-tree tape have the required
positive-step values, even when the polynomial is changed. -/
theorem planted_sign (tree : Fin (2^64)) (y : Tape l) (a : Coef l) (h : Hash)
    (i : Leaf l) (w : HTWord l) (nonce : Nat) (hn : nonce < mNonce (package91 l).layer) :
    (evalWithAnswerFn (plant tree y a h) ((package91 l).signM (location tree i) nonce
      (seeds a i) ((package91 l).vec w.val))).map (fun z => fun c : Fin (chains l) => z.2 c)
        = some (opening (labels y) a i w) := by
  refine fold_opening _ _ _ _ _ _ _ hn ?_
  intro c j hj
  let r := package91 l
  let g := plant tree y a h
  let v := evalWithAnswerFn g (r.runM (location tree i) r.top (seeds a i) r.size)
  have hv : r.Runs (location tree i) g (fun _ => True) r.top (seeds a i) r.size v :=
    Row.run_spec (fun _ _ => le_rfl) (fun _ _ => trivial)
  have hx := unique_run r _ _ _ v _ hv (track_runs tree y a h i) c.val
    (by unfold r; rw [size_eq]; exact c.isLt) (j+1) hj
  rw [track,dif_pos c.isLt,value] at hx
  simp only [Row.generateM,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  exact hx

/-- D coordinates determine all the others. This rules out a full independent
sheet of field starts for any layer of the row. -/
theorem determined (x : Fin (D l) → Pos l) (hx : Function.Injective x) (a b : Coef l)
    (h : ∀ i, start a (x i) = start b (x i)) (p : Pos l) : start a p = start b p := by
  rw [(vandermonde x hx).injective (show (fun i => start a (x i)) = fun i => start b (x i)
    from funext h)]

theorem no_full_bijection (l : Fin 4) :
    ¬ Function.Surjective (fun a : Coef l => fun p => start a p) := by
  intro h
  have hh := Fintype.card_le_of_surjective _ h
  simp only [Coef,Pos,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod] at hh
  exact (Nat.pow_lt_pow_right primeP.one_lt (show D l < leaves l * chains l by
    fin_cases l <;> decide)).not_ge hh

end ShrincsGolfCandidate.S2769.CosetNTT

/-! Per-tree bounds and the interface to the whole-signer transcript. -/
namespace ShrincsGolfCandidate.S2769.CosetNTT
open S2769 ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Finset S2795.Red
open scoped ENNReal
set_option maxHeartbeats 1000000
variable {l : Fin 4}

/-- A returned word belongs to the accepted pair of its own child search.
No restriction on visits, publish decisions or chronology. -/
def Committed (t : Fin (2^64)) (h : Hash) (r : Rank l) (s : Leaf l → Search l)
    (a : Raw l) (log : List (Event l)) : Prop :=
  ∀ q w v, (q,some (w,v)) ∈ log →
    (actual t (install t h a) r (s q.leaf) q.leaf).2 = some w

theorem committed_run (t : Fin (2^64)) (h : Hash) (r : Rank l) (s : Leaf l → Search l)
    (a : Raw l) (pad : Sheet l) (post : Post l) (b : Coef l) (plan : Strategy l) :
    Committed t h r s a (run (engines t h s) (codeTables (decode r) (a,pad)) post b plan
      (fun _ => none)) := by
  intro q w v hv
  rw [actual_eq]
  exact (consistent _ _ _ _ _ _ (fun _ _ h => by cases h) q w v hv).1

private theorem covers (t : Fin (2^64)) (h : Hash) (r : Rank l) (s : Leaf l → Search l)
    (a : Raw l) (pad : Sheet l) (log : List (Event l)) (hc : Committed t h r s a log) :
    known log ⊆ exposed (complete t h r s (a,pad)) := by
  induction log with
  | nil => exact empty_subset _
  | cons x xs ih =>
    have sub := ih (fun q w v hv => hc q w v (List.mem_cons_of_mem _ hv))
    rcases x with ⟨q,_|⟨w,v⟩⟩
    · exact sub
    · rw [known]
      apply union_subset _ sub
      intro p hp
      obtain ⟨hi,hd⟩ := (mem_filter.mp hp).2
      have hw := hc q w v (List.mem_cons_self ..)
      exact mem_filter.mpr ⟨mem_univ _,by rw [hi,complete,hw]; exact hd⟩

/-- Eliminate padding entirely. Only the true per-leaf 256-bit answer tables
are sampled. The log may depend on the whole table, even on failed paths. -/
theorem physical_overflow (t : Fin (2^64)) (h : Hash) (r : Rank l) (s : Leaf l → Search l)
    (logs : Raw l → List (Event l)) (hc : ∀ a, Committed t h r s a (logs a)) :
    trees l * 2^168 * (univ.filter fun a => D l ≤ (known (logs a)).card).card ≤
    Fintype.card (Raw l) := by
  let bad := univ.filter fun a => D l ≤ (known (logs a)).card
  have sub : bad ×ˢ (univ : Finset (Sheet l)) ⊆
      univ.filter (fun z => complete t h r s z ∈ crowded l) := by
    rintro ⟨a,pad⟩ hz
    have hbad := (mem_filter.mp (mem_product.mp hz).1).2
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,
      hbad.trans (card_le_card (covers t h r s a pad _ (hc a)))⟩⟩
  have b := (Nat.mul_le_mul_left _ (card_le_card sub)).trans (physical_tail t h r s)
  rw [card_product,card_univ,Fintype.card_prod,← mul_assoc] at b
  have hg : 0 < good l := by fin_cases l <;> decide
  exact Nat.le_of_mul_le_mul_right b (by simp [Sheet,Leaf,HTWord,good_eq]; positivity)

/-- Interface for the future whole-signer reduction. The outside coordinates
include independently sampled positive-step labels and the raw offer table.
The observer can use the outside coordinates and its adaptive history. -/
structure RowLink (l : Fin 4) (Ω : Type) where
  tree : Fin (2^64)
  rank : Rank l
  lower : Ω → Hash
  jobs : Ω → Leaf l → Search l
  raw : Ω → Raw l
  pad : Sheet l
  tape : Ω → Tape l
  visits : Ω → Strategy l
  side : Ω → Prop

def RowLink.context {Ω : Type} (b : RowLink l Ω) : Context l Ω where
  engines o := engines b.tree (b.lower o) (b.jobs o)
  bank o := codeTables (decode b.rank) (b.raw o,b.pad)
  post o := labels (b.tape o)
  strategy := b.visits
  side := b.side

/-- The outstanding whole-game obligation is a correspondence of transcript
classes. It does not assume a hit probability or an overflow estimate. -/
def TranscriptLink {Ω : Type} (b : RowLink l Ω) (log : List (Event l))
    (classOf : Ω × Answers l → Prop) : Prop :=
  ∀ z, classOf z ↔ Seen b.context log (project z)

theorem row_hidden {Ω : Type} [Finite Ω] (b : RowLink l Ω) (log : List (Event l))
    (classOf : Ω × Answers l → Prop) (link : TranscriptLink b log classOf)
    (support : ∃ z, classOf z) (hk : (known log).card < D l)
    (p : Pos l) (hp : p ∉ known log) (x : Node) :
    Pr[fun z => node (start (reduce z.2) p) = x | Gen.unif classOf support] ≤
      (↑(2^126+1 : Nat) : ℝ≥0∞) / ↑(P * 2^126 : Nat) := by
  have eq : classOf = (fun z => Seen b.context log (project z)) :=
    funext fun z => propext (link z)
  subst classOf
  exact reduced_hidden b.context log support hk p hp x

end ShrincsGolfCandidate.S2769.CosetNTT
namespace ShrincsGolfCandidate.S2769.CosetNTT
open Finset
set_option maxHeartbeats 900000
/-- Input index written to position `i` by the bit-reversed preparation pass. -/
def reverseIndex : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, i => (i % 2) * 2 ^ k + reverseIndex k (i / 2)

/-- One DIT pass. An odd half-group reads the same two operands as the even
half-group and subtracts the weighted right operand. -/
def stage {F : Type} [CommRing F] (logN : Nat) (root : F) (level : Nat) (a : Nat → F)
    (i : Nat) : F :=
  let half := 2 ^ level
  let width := 2 * half
  let j := i % half
  let left := i / width * width + j
  let y := root ^ (j * (2 ^ logN / width)) * a (left + half)
  if i % width < half then a left + y else a left - y

def passes {F : Type} [CommRing F] (logN : Nat) (root : F) (a : Nat → F) : Nat → Nat → F
  | 0 => fun i => a (reverseIndex logN i)
  | k + 1 => stage logN root k (passes logN root a k)

def dit {F : Type} [CommRing F] (logN : Nat) (root : F) (a : Nat → F) : Nat → F :=
  passes logN root a logN

variable {F : Type} [CommRing F]

private theorem split_sum (f : Nat → F) (n : Nat) :
    ∑ i ∈ range (2*n), f i =
      (∑ i ∈ range n, f (2*i)) + ∑ i ∈ range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    ring

private theorem index_even (m b : Nat) :
    reverseIndex (m+1) (2*b) = reverseIndex m b := by
  rw [reverseIndex, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide), zero_mul, zero_add]

private theorem index_odd (m b : Nat) :
    reverseIndex (m+1) (2*b+1) = 2^m + reverseIndex m b := by
  rw [reverseIndex, show (2*b+1)%2 = 1 by omega, one_mul, show (2*b+1)/2 = b by omega]

/-- At stage k each block is a transform of a strided subsequence.
The remaining m reversed bits specify the residue of its input indices. -/
theorem passes_eq (n : Nat) (w : F) (a : Nat → F) (hw : w ^ (2^(n-1)) = -1)
    (k m : Nat) (hn : n = k + m) (b j : Nat) (hj : j < 2^k) :
    passes n w a k (b * 2^k + j) =
      ∑ t ∈ range (2^k), (w ^ (j * 2^m)) ^ t * a (reverseIndex m b + 2^m * t) := by
  induction k generalizing m b j with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    simp [passes, hn]
  | succ k ih =>
    let h := 2^k
    have hp : 0 < h := by unfold h; positivity
    rw [pow_succ'] at hj ⊢
    let r := j % h
    have hr : r < h := Nat.mod_lt _ hp
    have n' : n = k + (m+1) := by omega
    have he := ih (m+1) n' (2*b) r hr
    have ho := ih (m+1) n' (2*b+1) r hr
    rw [index_even] at he
    rw [index_odd] at ho
    have hd : (b*(2*h)+j)/(2*h) = b := by
      rw [Nat.mul_comm b, Nat.mul_add_div (by omega : 0 < 2*h), Nat.div_eq_of_lt hj, add_zero]
    have hm : (b*(2*h)+j)%(2*h) = j := by
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hj]
    have ht : (b*(2*h)+j)%h = r := by
      rw [← mul_assoc, Nat.mul_add_mod']
    have hv : 2^n / (2*h) = 2^m := by
      rw [hn,pow_add, pow_succ',Nat.mul_div_cancel_left _ (by omega : 0 < 2*h)]
    have neg : w ^ (h * 2^m) = -1 := by
      rw [show h * 2^m = 2^(n-1) by rw [show n-1 = k+m by omega,pow_add]]; exact hw
    have step : w ^ (j * 2^m) = if j < h then w ^ (r * 2^m) else -(w ^ (r * 2^m)) := by
      split
      · rename_i hlt
        rw [show r = j from Nat.mod_eq_of_lt hlt]
      · have ej : j = r + h := by
          unfold r
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : j - h < h)]
          omega
        rw [ej, add_mul, pow_add, neg, mul_neg_one]
    have sq : (w ^ (j * 2^m))^2 = w ^ (r * 2^(m+1)) := by
      rw [step,pow_succ 2 m,← mul_assoc,pow_mul]; split <;> ring
    rw [passes,stage]
    rw [hm,ht,hd,hv,show b*(2*h)+r = 2*b*h+r by ring,
      show 2*b*h+r+h = (2*b+1)*h+r by ring,he,ho]
    have combine (x y : F) :
        (if j < h then x + w ^ (r * 2^m) * y else x - w ^ (r * 2^m) * y) =
        x + w ^ (j * 2^m) * y := by
      rw [step]; split <;> ring
    rw [combine, split_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun t _ => ?_
      rw [pow_mul _ 2 t, sq, pow_succ 2 m, Nat.mul_assoc]
    · refine sum_congr rfl fun t _ => ?_
      rw [pow_succ' _ (2*t), pow_mul _ 2 t, sq, ← mul_assoc, pow_succ 2 m]
      congr 2
      ring

theorem dit_eq_transform (logN : Nat) (root : F) (_hn : 0 < logN)
    (_hu : root ^ (2 ^ logN) = 1) (hh : root ^ (2 ^ (logN - 1)) = -1)
    (a : Nat → F) (i : Fin (2 ^ logN)) :
    dit logN root a i = ∑ k : Fin (2 ^ logN), root ^ (i.val * k.val) * a k := by
  have e := passes_eq logN root a hh logN 0 rfl 0 i i.isLt
  rw [Fin.sum_univ_eq_sum_range (fun k => root ^ (i.val * k) * a k)]
  simpa only [dit, zero_mul, zero_add, pow_zero, mul_one, one_mul, reverseIndex, pow_mul] using e

end ShrincsGolfCandidate.S2769.CosetNTT
namespace ShrincsGolfCandidate.S2769.CosetNTT
open ShrincsGolf Finset
set_option maxHeartbeats 1000000
variable {l : Fin 4}

/-- Fix one tree. Coordinates outside its word answers determine the lower
jobs and target carries. The visit log may still depend on the entire sample. -/
structure TreeRead (l : Fin 4) (Ω Δ : Type) where
  split : Ω ≃ Δ × Raw l
  tree : Fin (2^64)
  rank : Rank l
  lower : Δ → Hash
  jobs : Δ → Leaf l → Search l
  log : Ω → List (Event l)
  commit : ∀ d a, Committed tree (lower d) rank (jobs d) a (log (split.symm (d,a)))

variable {Ω Δ : Type} [Fintype Ω] [Fintype Δ]

def TreeRead.bad (g : TreeRead l Ω Δ) :=
  univ.filter fun z => D l ≤ (known (g.log z)).card

theorem TreeRead.bound (g : TreeRead l Ω Δ) :
    trees l * 2^168 * g.bad.card ≤ Fintype.card Ω := by
  rw [bad, card_filter, ← Equiv.sum_comp g.split.symm, Fintype.sum_prod_type, mul_sum,
    Fintype.card_congr g.split, Fintype.card_prod, ← card_univ (α := Δ),
    ← smul_eq_mul (univ : Finset Δ).card, ← sum_const]
  refine sum_le_sum fun d _ => ?_
  simpa only [card_filter] using physical_overflow g.tree (g.lower d) g.rank (g.jobs d)
    (fun a => g.log (g.split.symm (d,a))) (g.commit d)

/-- One union over trees, with no factor for the number of signatures, retries
or guesses. The splittings for separate trees need no mutual independence. -/
theorem layer_overflow [DecidableEq Ω] (g : Fin (trees l) → TreeRead l Ω Δ) :
    2^168 * (univ.biUnion fun i => (g i).bad).card ≤ Fintype.card Ω := by
  have ht : 0 < trees l := by fin_cases l <;> decide
  apply Nat.le_of_mul_le_mul_left _ ht
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [mul_sum]
  have h := sum_le_sum (s := univ) (fun i _ => (g i).bound)
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using h

/-- Two visits to one successful leaf, separated by a failed search. The
first result is cached. A subsequent empty-cache retry also replays it. -/
def revisit (i j : Leaf l) : Strategy l :=
  .visit ⟨i,true,true⟩ fun _ =>
  .visit ⟨j,true,false⟩ fun _ =>
  .visit ⟨i,true,false⟩ fun _ =>
  .visit ⟨i,true,true⟩ fun _ => .stop

theorem two_visits (e : Engines l) (z : Draw l) (post : Post l) (a : Coef l)
    (i j : Leaf l) (w : HTWord l)
    (ok : selected (e i) (z.1 i) = some w) (fail : winner (e j) (z.1 j) = none) :
    let y : Response l := some (w, opening post a i w)
    let t := run e z post a (revisit i j) (fun _ => none)
    t = [(⟨i,true,true⟩,y),(⟨j,true,false⟩,none),(⟨i,true,false⟩,y),(⟨i,true,true⟩,y)] ∧
    known t = univ.filter (fun p : Pos l => p.1 = i ∧ depth w p.2 = 0) ∧
    (known t).card < D l := by
  have hf : selected (e j) (z.1 j) = none := by rw [selected,fail]; rfl
  have ne : i ≠ j := by rintro rfl; rw [hf] at ok; contradiction
  dsimp only
  constructor
  · simp [revisit,run,reply,look,Function.update_of_ne ne,Function.update_of_ne ne.symm,ok,hf]
  · have eq : known (run e z post a (revisit i j) (fun _ => none)) =
        univ.filter (fun p : Pos l => p.1 = i ∧ depth w p.2 = 0) := by
      simp [revisit,run,reply,look,Function.update_of_ne ne,Function.update_of_ne ne.symm,ok,hf,known]
    refine ⟨eq,?_⟩
    rw [eq]
    have sub : (univ.filter (fun p : Pos l => p.1 = i ∧ depth w p.2 = 0)) ⊆
        ({i} : Finset (Leaf l)) ×ˢ (univ : Finset (Fin (chains l))) := by
      exact fun _ hp => mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp hp).2.1,mem_univ _⟩
    apply lt_of_le_of_lt (card_le_card sub)
    rw [card_product,card_singleton,one_mul,card_univ,Fintype.card_fin]
    fin_cases l <;> decide

end ShrincsGolfCandidate.S2769.CosetNTT
