-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Merger13
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Local11
open P512L P512S Finset
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
theorem upu14 : upC Window.coeff1 = true := by decide +kernel
theorem upv14 : upC Window.coeff2 = true := by decide +kernel
noncomputable def testStart14 (Q : ℕ) (S : St) : Bool :=
  cond (tabC Q S.eW Window.coeff1 S.W) (cond (tabC Q S.eY Window.coeff1 S.Y) (cond (tabC Q S.eV Window.coeff2 S.V) (cond (prC Q (Nat.add S.eE 20) 1048577 Window.coeff1 S.E) (cond (prC Q (Nat.mul 2 S.h1) 1 Window.coeff1 S.n1.E)
    (cond (Nat.ble 65536 S.e2) (cond (Nat.ble 65536 S.e1) (cond (Nat.ble 65536 S.n1.be) (cond (Nat.ble 65536 S.n1.e1) (Nat.ble 65536 S.n1.e0) false) false) false) false) false) false) false) false) false


variable {I : Type} [Fintype I] [DecidableEq I]

def cap14 (L : List ℕ) (n : ℕ) := ((nth 0 L n : ℕ) : ℚ) / 2^96
def last14 (p : I → Owner) (t u : Owner) : ℚ :=
  if t = u then cap14 Window.coeff2 (sA p t)
  else cap14 Window.coeff1 (sA p t) * cap14 Window.coeff1 (sA p u)

omit [DecidableEq I] in
theorem diff14 (p : I → Owner) {t u : Owner} (h : t ≠ u) :
    last14 p t u = cap14 Window.coeff1 (sA p t) * cap14 Window.coeff1 (sA p u) :=
  if_neg h

/-- **The start integers bound the terminal envelope** at every load `q ≤ Q ≤ 28`, for any local table `KT`. -/
theorem start14 {Q q : ℕ} (hq : q ≤ Q) (hQ : Q ≤ 28) {S : St} (c : testStart14 Q S = true) (KT : T3) (hI : Fintype.card I = q) : InvP q KT S (I := I) last14 lastO := by
  unfold testStart14 at c
  obtain ⟨cW, c⟩ := cond_tt c
  obtain ⟨cY, c⟩ := cond_tt c
  obtain ⟨cV, c⟩ := cond_tt c
  obtain ⟨cE, c⟩ := cond_tt c
  obtain ⟨cN, c⟩ := cond_tt c
  obtain ⟨c2, c⟩ := cond_tt c
  obtain ⟨c1, c⟩ := cond_tt c
  obtain ⟨n1, c⟩ := cond_tt c
  obtain ⟨n2, n3⟩ := cond_tt c
  have lq : ∀ (p : I → Owner) t, sA p t + sB p t + sH p t ≤ Q := fun p t => (lqI hI p t).trans hq
  have nn : ∀ (V : T3) (e a b h : ℕ), 0 ≤ tabQ V e a b h := fun V e a b h => tabN_nn V e a b h
  have lp : ∀ (l : List ℕ) a, 0 ≤ ((nth 0 l a : ℕ) : ℚ) / 2 ^ 96 := fun l a => by positivity
  have tab : ∀ {V : T3} {e : ℕ}, tabC Q e Window.coeff1 V = true → ∀ (p : I → Owner) {t t' : Owner}, t.2.2 ≠ t'.2.2 →
      last14 p t t' ≤ tabQ V e (sA p t) (sB p t) (sH p t) * tabQ V e (sA p t') (sB p t') (sH p t') := fun h p t t' ht => by
    rw [diff14 p fun e => ht (by rw [e])]
    have r0 := lp Window.coeff1 (sA p t')
    exact mul_le_mul (tab_ok upu14 h hQ (lq p t)) (tab_ok upu14 h hQ (lq p t')) r0 (nn _ _ _ _ _)
  have two : ∀ (p : I → Owner) {t t' : Owner}, t ≠ t' → last14 p t t' ≤ ((nth 0 Window.coeff1 (sA p t) : ℕ) : ℚ) / 2 ^ 96 * (((nth 0 Window.coeff1 (sA p t') : ℕ) : ℚ) / 2 ^ 96) := fun p t t' ht => by
    exact (diff14 p ht).le
  have sm : ∀ (p : I → Owner) {t t' : Owner}, t ≠ t' → sA p t + sA p t' ≤ Q := fun p t t' ht => by
    unfold sA
    rw [← card_union_of_disjoint (dA p ht)]
    exact (card_le_univ _).trans (hI.le.trans hq)
  have fv : ∀ (f : PD0.FamL) g a b a' b' (h C : ℕ), 0 ≤ mrg (k1Q KT) (famQ f g) a b a' b' * (famQ f g).v ^ h * (famQ f g).u ^ C := fun f g a b a' b' h C => by
    unfold mrg Fam.v Fam.u famQ k1Q kdQ; positivity
  refine ⟨fun p t t' ht => ?_, fun p t t' ht => ?_, fun p t t' ht => tab cY p ht, fun p t => ?_, fun p t => nn _ _ _ _ _, fun p t t' hg ht => ?_, fun p t t' hl hg => ?_⟩
  · refine (tab cW p ht).trans ?_
    simp only [d0B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have x := mul_nonneg (nn S.X S.eG (sA p t) (sB p t) (sH p t)) (nn S.X S.eG (sA p t') (sB p t') (sH p t'))
    have y := fv S.f1 S.g1 (sA p t) (sB p t) (sA p t') (sB p t') (sH p t + sH p t') (q - (clL p t).card - (clL p t').card)
    have z := fv S.f2 S.g2 (sA p t) (sB p t) (sA p t') (sB p t') (sH p t + sH p t') (q - (clL p t).card - (clL p t').card)
    linarith
  · refine (tab cW p ht).trans ?_
    simp only [d0B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have x := mul_nonneg (nn S.G S.eG (sA p t) (sB p t) (sH p t)) (nn S.G S.eG (sA p t') (sB p t') (sH p t'))
    linarith
  · rw [last14,if_pos rfl]
    exact tab_ok upv14 cV hQ (lq p t)
  · refine (two p ht).trans ((pr_ok cE (sm p ht)).trans ?_)
    unfold m2E
    have a := one_pw c2 ((clG p t).card - sA p t - sA p t')
    have b := one_pw c1 (sH p t)
    have z : 0 ≤ ((nth 0 (nth [] S.E (sA p t)) (sA p t') : ℕ) : ℚ) * 1048577 / 2 ^ (S.eE + 20) := by positivity
    rw [mul_assoc]
    exact le_mul_of_one_le_right z (one_le_mul_of_one_le_of_one_le a b)
  · refine (two p fun e => hg (by rw [e])).trans ((pr_ok cN (sm p fun e => hg (by rw [e]))).trans ?_)
    simp only [m1B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have y : 0 ≤ (famQ S.n2 S.h2).E (sA p t) (sA p t') * (famQ S.n2 S.h2).be ^ (sB p t + sB p t') * (famQ S.n2 S.h2).e1 ^ ((clL p t).card - (clG p t).card - (clG p t').card) *
        (famQ S.n2 S.h2).e0 ^ (q - (clL p t).card) := by unfold famQ; positivity
    refine le_add_of_le_of_nonneg ?_ y
    have a := one_pw n1 (sB p t + sB p t')
    have b := one_pw n2 ((clL p t).card - (clG p t).card - (clG p t').card)
    have d := one_pw n3 (q - (clL p t).card)
    unfold famQ
    rw [Nat.cast_one, mul_one, mul_assoc, mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le a (one_le_mul_of_one_le_of_one_le b d))

theorem starts14 {q : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) : testStart14 q (terminal13 q) = true := by
  interval_cases q <;> decide +kernel

def Continuation14 (q : ℕ) := After13 (q := q) (PWS.valP last14 lastO 12).1

theorem tail14 {q : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (h : Continuation14 q) : Tail13 q :=
  ⟨last14,lastO,start14 le_rfl hi (starts14 lo hi) PDW.KT (Fintype.card_fin q),h⟩
end
end Pair54.Local11

namespace Pair54.Local11
set_option maxHeartbeats 0
open P512G
-- Only the 29-column upper triangle is read.
def join13 (a b : ℕ) := Id.run do
  let mut out := 0
  for x in [:29] do
    for z in [:(29-x)] do
      let k := 64*(29*x+z)
      out := out + (max ((a >>> k) % 2^64) ((b >>> k) % 2^64) <<< k)
  return out
def max13 := List.zipWith (List.zipWith join13)
private theorem allRows {f : ℕ → Bool} {xs : List ℕ}
    (h : ∀ a ∈ xs, f a = true) : al f xs = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change cond (f a) (al f xs) false = true
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl



theorem cond13 {b c : Bool} (h : b = true) (h2 : c = true) : cond b c false = true := by rw [h,cond_true,h2]

theorem slices13 {e d : ℕ} (W : List ℕ) (D : T4) (T : P512K.T2)
    (base : (cond (al (fun x => Nat.ble 1 (get 0 W x)) (List.range 16))
        (ok0 16 512 28 Split.big e W) false) = true)
    (small : ∀ a, a ≤ 7 →
      (let B := Split.big
       let R := Nat.pow B 29
       let S := Nat.pow P64 29
       let W' := mk W e R B
       let U := mk W e 0 0
       fL3 (kyS 8 29 W' U d D) fun K => fL (msW W' e) fun ms =>
         fL (rowT (cc 29 28 a) a ms K) fun l => al (fun b =>
           fN (Nat.mul (Nat.pow 512 (Nat.add (Nat.mul 2 a) 2)) (Nat.pow 16384 (Nat.add a b))) fun den =>
           fN (get 0 l b) fun N => ck2 B P64 den R S (Nat.add a b) Q40 N (get 0 (get [] T a) b)) (cols 29 28 a)) = true)
    (large : (let B := Split.big
              let R := Nat.pow B 29
              let S := Nat.pow P64 29
              let W' := mk W e R B
              al (fun s => fN (Nat.pow 16384 s) fun den => fN (Nat.pow (sm W') s) fun N =>
                ck2 B P64 den R S s Q40 N (get 0 (get [] T 8) s)) (List.range 29)) = true) :
    chS 8 29 28 512 Split.big P64 Q40 W e d D T = true := by
  unfold chS
  rw [fN_eq,fN_eq,fL_eq,fL_eq,base,cond_true,fL3_eq,fL_eq]
  refine cond13 ?_ large
  apply allRows
  intro a ha
  have v := small a (by simp at ha; omega)
  dsimp only at v
  rw [fL3_eq,fL_eq] at v
  exact v


/-! ### Fast computable table builder (`gnSPairComp`) and fast kernel `chS` checker -/
open Fan
section FastChS
open P512K Finset

noncomputable section

/-! ### Fast `chS` for `Grid15` with `mkP8` + zero-exponent skip + `rwSFV2` + `dc2_5` -/

private def mkP8 (s : ℕ) : V8 :=
  fN2 s fun s1 => fN2 (Nat.mul s1 s1) fun s2 => fN2 (Nat.mul s2 s1) fun s3 =>
  fN2 (Nat.mul s2 s2) fun s4 => fN2 (Nat.mul s4 s1) fun s5 =>
  fN2 (Nat.mul s4 s2) fun s6 => fN2 (Nat.mul s4 s3) fun s7 =>
  ⟨1, s1, s2, s3, s4, s5, s6, s7⟩

private theorem mkP8_getA (s : ℕ) {e : ℕ} (he : e ≤ 7) : (mkP8 s).getA e = s ^ e := by
  unfold mkP8
  rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq]
  interval_cases e
  · change 1 = s ^ 0; ring
  · change s = s ^ 1; ring
  · change Nat.mul s s = s ^ 2; simp only [Nat.mul_eq]; ring
  · change Nat.mul (Nat.mul s s) s = s ^ 3; simp only [Nat.mul_eq]; ring
  · change Nat.mul (Nat.mul s s) (Nat.mul s s) = s ^ 4; simp only [Nat.mul_eq]; ring
  · change Nat.mul (Nat.mul (Nat.mul s s) (Nat.mul s s)) s = s ^ 5; simp only [Nat.mul_eq]; ring
  · change Nat.mul (Nat.mul (Nat.mul s s) (Nat.mul s s)) (Nat.mul s s) = s ^ 6; simp only [Nat.mul_eq]; ring
  · change Nat.mul (Nat.mul (Nat.mul s s) (Nat.mul s s)) (Nat.mul (Nat.mul s s) s) = s ^ 7; simp only [Nat.mul_eq]; ring

private def pow8 (s : ℕ) (p : V8) (e : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) (Nat.pow s e) (p.getA e) (Nat.ble e 7)

private theorem pow8_eq (s e : ℕ) : pow8 s (mkP8 s) e = s ^ e := by
  unfold pow8; rw [bool_rec_ble]
  split_ifs with h
  · exact mkP8_getA s h
  · rfl

private def evalTermS (s0 s1 s2 s3 s4 : ℕ) (p0 p1 p2 p3 p4 : V8) (g : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun c t1 _ =>
  List.rec (motive := fun _ => ℕ) c (fun e0 t2 _ =>
  List.rec (motive := fun _ => ℕ) (Nat.mul c (pow8 s0 p0 e0)) (fun e1 t3 _ =>
  List.rec (motive := fun _ => ℕ) (Nat.mul c (Nat.mul (pow8 s0 p0 e0) (pow8 s1 p1 e1))) (fun e2 t4 _ =>
  List.rec (motive := fun _ => ℕ) (Nat.mul c (Nat.mul (pow8 s0 p0 e0) (Nat.mul (pow8 s1 p1 e1) (pow8 s2 p2 e2)))) (fun e3 t5 _ =>
  List.rec (motive := fun _ => ℕ) (Nat.mul c (Nat.mul (pow8 s0 p0 e0) (Nat.mul (pow8 s1 p1 e1) (Nat.mul (pow8 s2 p2 e2) (pow8 s3 p3 e3)))))
    (fun e4 _ _ =>
      let a0 := Bool.rec (motive := fun _ => ℕ) (Nat.mul c (pow8 s0 p0 e0)) c (Nat.beq e0 0)
      let a1 := Bool.rec (motive := fun _ => ℕ) (Nat.mul a0 (pow8 s1 p1 e1)) a0 (Nat.beq e1 0)
      let a2 := Bool.rec (motive := fun _ => ℕ) (Nat.mul a1 (pow8 s2 p2 e2)) a1 (Nat.beq e2 0)
      let a3 := Bool.rec (motive := fun _ => ℕ) (Nat.mul a2 (pow8 s3 p3 e3)) a2 (Nat.beq e3 0)
      Bool.rec (motive := fun _ => ℕ) (Nat.mul a3 (pow8 s4 p4 e4)) a3 (Nat.beq e4 0))
  t5) t4) t3) t2) t1) g

private theorem evalTermS_eq (s0 s1 s2 s3 s4 : ℕ) (g : List ℕ) :
    evalTermS s0 s1 s2 s3 s4 (mkP8 s0) (mkP8 s1) (mkP8 s2) (mkP8 s3) (mkP8 s4) g =
    Nat.mul (P512G.get 0 g 0) (pwL [s0, s1, s2, s3, s4] g.tail) := by
  have hstep : ∀ (a s e : ℕ), Bool.rec (motive := fun _ => ℕ) (Nat.mul a (pow8 s (mkP8 s) e)) a (Nat.beq e 0) = a * s ^ e := by
    intro a s e; rw [bool_rec_beq, pow8_eq]; split_ifs with h
    · rw [h]; simp
    · rfl
  rcases g with _ | ⟨c, _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, t⟩⟩⟩⟩⟩⟩
  · rfl
  · change c = Nat.mul c (Nat.mul (Nat.pow s0 0) (Nat.mul (Nat.pow s1 0) (Nat.mul (Nat.pow s2 0) (Nat.mul (Nat.pow s3 0) (Nat.mul (Nat.pow s4 0) 1)))))
    simp [Nat.mul_eq, Nat.pow_eq]
  · change Nat.mul c (pow8 s0 (mkP8 s0) e0) = Nat.mul c (Nat.mul (Nat.pow s0 e0) (Nat.mul (Nat.pow s1 0) (Nat.mul (Nat.pow s2 0) (Nat.mul (Nat.pow s3 0) (Nat.mul (Nat.pow s4 0) 1)))))
    rw [pow8_eq]; simp [Nat.mul_eq, Nat.pow_eq]
  · change Nat.mul c (Nat.mul (pow8 s0 (mkP8 s0) e0) (pow8 s1 (mkP8 s1) e1)) = Nat.mul c (Nat.mul (Nat.pow s0 e0) (Nat.mul (Nat.pow s1 e1) (Nat.mul (Nat.pow s2 0) (Nat.mul (Nat.pow s3 0) (Nat.mul (Nat.pow s4 0) 1)))))
    rw [pow8_eq, pow8_eq]; simp [Nat.mul_eq, Nat.pow_eq]
  · change Nat.mul c (Nat.mul (pow8 s0 (mkP8 s0) e0) (Nat.mul (pow8 s1 (mkP8 s1) e1) (pow8 s2 (mkP8 s2) e2))) = Nat.mul c (Nat.mul (Nat.pow s0 e0) (Nat.mul (Nat.pow s1 e1) (Nat.mul (Nat.pow s2 e2) (Nat.mul (Nat.pow s3 0) (Nat.mul (Nat.pow s4 0) 1)))))
    rw [pow8_eq, pow8_eq, pow8_eq]; simp [Nat.mul_eq, Nat.pow_eq]
  · change Nat.mul c (Nat.mul (pow8 s0 (mkP8 s0) e0) (Nat.mul (pow8 s1 (mkP8 s1) e1) (Nat.mul (pow8 s2 (mkP8 s2) e2) (pow8 s3 (mkP8 s3) e3)))) = Nat.mul c (Nat.mul (Nat.pow s0 e0) (Nat.mul (Nat.pow s1 e1) (Nat.mul (Nat.pow s2 e2) (Nat.mul (Nat.pow s3 e3) (Nat.mul (Nat.pow s4 0) 1)))))
    rw [pow8_eq, pow8_eq, pow8_eq, pow8_eq]; simp [Nat.mul_eq, Nat.pow_eq]
  · unfold evalTermS; dsimp only
    rw [hstep, hstep, hstep, hstep, hstep]
    change c * s0 ^ e0 * s1 ^ e1 * s2 ^ e2 * s3 ^ e3 * s4 ^ e4 =
      Nat.mul c (Nat.mul (Nat.pow s0 e0) (Nat.mul (Nat.pow s1 e1) (Nat.mul (Nat.pow s2 e2) (Nat.mul (Nat.pow s3 e3) (Nat.mul (Nat.pow s4 e4) 1)))))
    simp only [Nat.mul_eq, Nat.pow_eq]; ring

private def evalListS (s0 s1 s2 s3 s4 : ℕ) (p0 p1 p2 p3 p4 : V8) (G : List (List ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun g _ ih acc => ih (Nat.add acc (evalTermS s0 s1 s2 s3 s4 p0 p1 p2 p3 p4 g))) G 0

private theorem evalListS_eq (s0 s1 s2 s3 s4 : ℕ) (G : List (List ℕ)) :
    evalListS s0 s1 s2 s3 s4 (mkP8 s0) (mkP8 s1) (mkP8 s2) (mkP8 s3) (mkP8 s4) G =
    an (fun g => Nat.mul (P512G.get 0 g 0) (pwL [s0, s1, s2, s3, s4] g.tail)) G 0 := by
  have hgen : ∀ (l : List (List ℕ)) (acc : ℕ),
      List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
        (fun g _ ih acc => ih (Nat.add acc (evalTermS s0 s1 s2 s3 s4 (mkP8 s0) (mkP8 s1) (mkP8 s2) (mkP8 s3) (mkP8 s4) g))) l acc =
      an (fun g => Nat.mul (P512G.get 0 g 0) (pwL [s0, s1, s2, s3, s4] g.tail)) l acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons g gs ih =>
      intro acc
      change List.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc) _ gs _ = an _ gs _
      rw [evalTermS_eq, ih]
  exact hgen G 0

private def addMulL2 (o : ℕ) (h : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun hv _ ih f =>
      List.rec (motive := fun _ => List ℕ) (hv :: ih [])
        (fun fv ft _ => fN2 (Nat.add hv (Nat.mul o fv)) fun s => s :: ih ft) f) h

private theorem addMulL2_len (o : ℕ) (h f : List ℕ) : (addMulL2 o h f).length = h.length := by
  induction h generalizing f with
  | nil => rfl
  | cons hv ht ih =>
    cases f with
    | nil => change (hv :: addMulL2 o ht []).length = _; simp [ih]
    | cons fv ft =>
      change (fN2 (Nat.add hv (Nat.mul o fv)) fun s => s :: addMulL2 o ht ft).length = _
      rw [fN2_eq]; simp [ih]

private theorem addMulL2_get (o : ℕ) (h f : List ℕ) {k : ℕ} (hk : k < h.length) :
    P512G.get 0 (addMulL2 o h f) k = P512G.get 0 h k + o * P512G.get 0 f k := by
  induction h generalizing f k with
  | nil => simp at hk
  | cons hv ht ih =>
    cases f with
    | nil =>
      change P512G.get 0 (hv :: addMulL2 o ht []) k = _
      cases k with
      | zero => simp [P512G.get]
      | succ k =>
        have hk' : k < ht.length := by simpa using hk
        exact ih [] hk'
    | cons fv ft =>
      change P512G.get 0 (fN2 (Nat.add hv (Nat.mul o fv)) fun s => s :: addMulL2 o ht ft) k = _
      rw [fN2_eq]
      cases k with
      | zero => rfl
      | succ k =>
        have hk' : k < ht.length := by simpa using hk
        exact ih ft hk'

private def accKyS (evalO : List (List ℕ) → ℕ) (F0 : List (List ℕ)) :
    List (List ℕ) → List (List (List ℕ)) → List ℕ → List ℕ → List ℕ × List ℕ :=
  List.rec (motive := fun _ => List (List ℕ) → List (List (List ℕ)) → List ℕ → List ℕ → List ℕ × List ℕ)
    (fun _ _ h0 h1 => (h0, h1))
    (fun f0 _ ih F1 Ds h0 h1 =>
      let f1 := List.rec (motive := fun _ => List ℕ) [] (fun x _ _ => x) F1
      let F1t := List.rec (motive := fun _ => List (List ℕ)) [] (fun _ t _ => t) F1
      let d := List.rec (motive := fun _ => List (List ℕ)) [] (fun x _ _ => x) Ds
      let Dst := List.rec (motive := fun _ => List (List (List ℕ))) [] (fun _ t _ => t) Ds
      fN2 (evalO d) fun o =>
      Bool.rec (motive := fun _ => List ℕ × List ℕ)
        (let h0' := addMulL2 o h0 f0
         List.rec (motive := fun _ => List ℕ × List ℕ)
           (ih F1t Dst h0' h1)
           (fun _ _ _ => ih F1t Dst h0' (addMulL2 o h1 f1)) f1)
        (ih F1t Dst h0 h1) (Nat.beq o 0)) F0

private theorem accKyS_spec (evalO : List (List ℕ) → ℕ) (F0 F1 : List (List ℕ)) (Ds : List (List (List ℕ)))
    (h0 h1 : List ℕ) {n : ℕ} (hl0 : h0.length = n) (hl1 : h1.length = n) :
    let res := accKyS evalO F0 F1 Ds h0 h1
    res.1.length = n ∧ res.2.length = n ∧ ∀ k < n,
      P512G.get 0 res.1 k = P512G.get 0 h0 k + ((List.range F0.length).map fun i => evalO (P512G.get [] Ds i) * P512G.get 0 (P512G.get [] F0 i) k).sum ∧
      P512G.get 0 res.2 k = P512G.get 0 h1 k + ((List.range F0.length).map fun i => evalO (P512G.get [] Ds i) * P512G.get 0 (P512G.get [] F1 i) k).sum := by
  induction F0 generalizing F1 Ds h0 h1 with
  | nil => exact ⟨hl0, hl1, fun k _ => ⟨(Nat.add_zero _).symm, (Nat.add_zero _).symm⟩⟩
  | cons f0 F0t ih =>
    dsimp only
    have hstep : accKyS evalO (f0 :: F0t) F1 Ds h0 h1 =
        let f1 := List.rec (motive := fun _ => List ℕ) [] (fun x _ _ => x) F1
        let F1t := List.rec (motive := fun _ => List (List ℕ)) [] (fun _ t _ => t) F1
        let d := List.rec (motive := fun _ => List (List ℕ)) [] (fun x _ _ => x) Ds
        let Dst := List.rec (motive := fun _ => List (List (List ℕ))) [] (fun _ t _ => t) Ds
        fN2 (evalO d) fun o =>
        Bool.rec (motive := fun _ => List ℕ × List ℕ)
          (let h0' := addMulL2 o h0 f0
           List.rec (motive := fun _ => List ℕ × List ℕ)
             (accKyS evalO F0t F1t Dst h0' h1)
             (fun _ _ _ => accKyS evalO F0t F1t Dst h0' (addMulL2 o h1 f1)) f1)
          (accKyS evalO F0t F1t Dst h0 h1) (Nat.beq o 0) := rfl
    rw [hstep]
    dsimp only
    rw [fN2_eq, bool_rec_beq]
    have hF0_hd : P512G.get [] (f0 :: F0t) 0 = f0 := rfl
    have hF0_tl : ∀ i, P512G.get [] (f0 :: F0t) (i + 1) = P512G.get [] F0t i := fun _ => rfl
    have hF1_hd : List.rec (motive := fun _ => List ℕ) [] (fun x _ _ => x) F1 = P512G.get [] F1 0 := by cases F1 <;> rfl
    have hF1_tl : ∀ i, P512G.get [] (List.rec (motive := fun _ => List (List ℕ)) [] (fun _ t _ => t) F1) i = P512G.get [] F1 (i + 1) := by
      intro i; cases F1 <;> rfl
    have hDs_hd : List.rec (motive := fun _ => List (List ℕ)) [] (fun x _ _ => x) Ds = P512G.get [] Ds 0 := by cases Ds <;> rfl
    have hDs_tl : ∀ i, P512G.get [] (List.rec (motive := fun _ => List (List (List ℕ))) [] (fun _ t _ => t) Ds) i = P512G.get [] Ds (i + 1) := by
      intro i; cases Ds <;> rfl
    have hrange : ∀ (g : ℕ → ℕ), ((List.range (f0 :: F0t).length).map g).sum = g 0 + ((List.range F0t.length).map fun i => g (i + 1)).sum := fun g => by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]; rfl
    split_ifs with ho
    · have hih := ih (List.rec [] (fun _ t _ => t) F1) (List.rec [] (fun _ t _ => t) Ds) h0 h1 hl0 hl1
      refine ⟨hih.1, hih.2.1, fun k hk => ?_⟩
      obtain ⟨r0, r1⟩ := hih.2.2 k hk
      rw [r0, r1, hrange, hrange]
      rw [hDs_hd] at ho
      constructor <;> simp only [hF0_hd, hF0_tl, hF1_tl, hDs_tl, ho, zero_mul, zero_add]
    · have hhl0' : (addMulL2 (evalO (List.rec [] (fun x _ _ => x) Ds)) h0 f0).length = n := by rw [addMulL2_len, hl0]
      cases hF1_eq : List.rec (motive := fun _ => List ℕ) [] (fun x _ _ => x) F1 with
      | nil =>
        have hih := ih (List.rec [] (fun _ t _ => t) F1) (List.rec [] (fun _ t _ => t) Ds) _ h1 hhl0' hl1
        refine ⟨hih.1, hih.2.1, fun k hk => ?_⟩
        obtain ⟨r0, r1⟩ := hih.2.2 k hk
        rw [r0, r1, addMulL2_get _ _ _ (by omega), hrange, hrange]
        have hF10 : P512G.get [] F1 0 = [] := by rw [← hF1_hd, hF1_eq]
        have hF10_k : P512G.get 0 (P512G.get [] F1 0) k = 0 := by rw [hF10]; rfl
        constructor
        · simp only [hF0_hd, hF0_tl, hDs_hd, hDs_tl]; exact Nat.add_assoc _ _ _
        · simp only [hF1_tl, hDs_tl, hF10_k, mul_zero, zero_add]
      | cons f1h f1t =>
        dsimp only
        have hhl1' : (addMulL2 (evalO (List.rec [] (fun x _ _ => x) Ds)) h1 (f1h :: f1t)).length = n := by rw [addMulL2_len, hl1]
        have hih := ih (List.rec [] (fun _ t _ => t) F1) (List.rec [] (fun _ t _ => t) Ds) _ _ hhl0' hhl1'
        refine ⟨hih.1, hih.2.1, fun k hk => ?_⟩
        obtain ⟨r0, r1⟩ := hih.2.2 k hk
        rw [r0, r1, addMulL2_get _ _ _ (by omega), addMulL2_get _ _ _ (by omega), hrange, hrange]
        have hF10 : P512G.get [] F1 0 = f1h :: f1t := by rw [← hF1_hd, hF1_eq]
        simp only [hF0_hd, hF0_tl, hDs_hd, hDs_tl, hF1_tl, hF10]
        exact ⟨Nat.add_assoc _ _ _, Nat.add_assoc _ _ _⟩

private def drop16 {α : Type} (l : List α) : List α :=
  Nat.rec (motive := fun _ => List α) l (fun _ ih => List.tail ih) 16

private theorem drop16_get {α : Type} (z : α) (l : List α) (i : ℕ) :
    P512G.get z (drop16 l) i = P512G.get z l (16 + i) := by
  have hdrop : ∀ (k : ℕ) (l : List α) (i : ℕ),
      P512G.get z (Nat.rec (motive := fun _ => List α) l (fun _ ih => List.tail ih) k) i = P512G.get z l (k + i) := by
    intro k
    induction k with
    | zero => intro l i; simp
    | succ k ih =>
      intro l i
      have htl : ∀ (m : List α) (j : ℕ), P512G.get z m.tail j = P512G.get z m (j + 1) := by
        intro m j; cases m <;> rfl
      change P512G.get z (Nat.rec (motive := fun _ => List α) l (fun _ ih => ih.tail) k).tail i = _
      rw [htl, ih]; congr 1; omega
  exact hdrop 16 l i

private def mkR8 (op : List ℕ → List ℕ → List ℕ) (a0 d0 a1 d1 a2 d2 : List ℕ) : List (List ℕ) :=
  fL2 (op a1 a2) fun q00 => fL2 (op a1 d2) fun q01 =>
  fL2 (op d1 a2) fun q10 => fL2 (op d1 d2) fun q11 =>
  [op a0 q00, op a0 q01, op a0 q10, op a0 q11, op d0 q00, op d0 q01, op d0 q10, op d0 q11]

private theorem mkR8_get (op : List ℕ → List ℕ → List ℕ) (a0 d0 a1 d1 a2 d2 : List ℕ) (b0 b1 b2 : Bool) :
    P512G.get [] (mkR8 op a0 d0 a1 d1 a2 d2) ((if b0 then 4 else 0) + (if b1 then 2 else 0) + (if b2 then 1 else 0)) =
    op (cond b0 d0 a0) (op (cond b1 d1 a1) (cond b2 d2 a2)) := by
  unfold mkR8; rw [fL2_eq, fL2_eq, fL2_eq, fL2_eq]
  cases b0 <;> cases b1 <;> cases b2 <;> rfl

private def interleaveF0F1 (d : ℕ) (fa fv fu : List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  let g := P512G.get []
  let F0 := List.map (fun i =>
    let b0 := Nat.beq (Nat.mod (Nat.div i 8) 2) 1
    let b1 := Nat.beq (Nat.mod (Nat.div i 4) 2) 1
    let b2 := Nat.beq (Nat.mod (Nat.div i 2) 2) 1
    let b3 := Nat.beq (Nat.mod i 2) 1
    let inD := Bool.rec (Bool.rec (Bool.rec b3 b2 (Nat.beq d 2)) b1 (Nat.beq d 1)) b0 (Nat.beq d 0)
    let m0 := Bool.rec b0 b1 (Nat.beq d 0)
    let m1 := Bool.rec b1 b2 (Nat.ble d 1)
    let m2 := Bool.rec b2 b3 (Nat.ble d 2)
    let m := Nat.add (Nat.add (Bool.rec 0 4 m0) (Bool.rec 0 2 m1)) (Bool.rec 0 1 m2)
    Bool.rec (g fa m) (g fv m) inD) (List.range 16)
  let F1 := List.map (fun i =>
    let b0 := Nat.beq (Nat.mod (Nat.div i 8) 2) 1
    let b1 := Nat.beq (Nat.mod (Nat.div i 4) 2) 1
    let b2 := Nat.beq (Nat.mod (Nat.div i 2) 2) 1
    let b3 := Nat.beq (Nat.mod i 2) 1
    let inD := Bool.rec (Bool.rec (Bool.rec b3 b2 (Nat.beq d 2)) b1 (Nat.beq d 1)) b0 (Nat.beq d 0)
    let m0 := Bool.rec b0 b1 (Nat.beq d 0)
    let m1 := Bool.rec b1 b2 (Nat.ble d 1)
    let m2 := Bool.rec b2 b3 (Nat.ble d 2)
    let m := Nat.add (Nat.add (Bool.rec 0 4 m0) (Bool.rec 0 2 m1)) (Bool.rec 0 1 m2)
    Bool.rec [] (g fu m) inD) (List.range 16)
  (F0, F1)

private def mkF0F1 (U : List ℕ) (d : ℕ) : List (List ℕ) × List (List ℕ) :=
  fL2 (aL 29 U 0 d) fun a' =>
  fL2 (uE 29 U d) fun u' =>
  fL2 (sbL 29 a' u') fun v' =>
  let k0 := Bool.rec 0 1 (Nat.beq d 0)
  let k1 := Bool.rec 1 2 (Nat.ble d 1)
  let k2 := Bool.rec 2 3 (Nat.ble d 2)
  fL2 (aL 29 U 0 k0) fun ak0 => fL2 (sbL 29 ak0 (uL 29 U 0 k0)) fun dk0 =>
  fL2 (aL 29 U 0 k1) fun ak1 => fL2 (sbL 29 ak1 (uL 29 U 0 k1)) fun dk1 =>
  fL2 (aL 29 U 0 k2) fun ak2 => fL2 (sbL 29 ak2 (uL 29 U 0 k2)) fun dk2 =>
  fLL2 (mkR8 (bcP 29) ak0 dk0 ak1 dk1 ak2 dk2) fun rs =>
  fLL2 (List.map (fun r => bcP 29 r a') rs) fun fa =>
  fLL2 (List.map (fun r => bcP 29 r v') rs) fun fv =>
  fLL2 (List.map (fun r => bcP 29 r u') rs) fun fu =>
  interleaveF0F1 d fa fv fu

private theorem cL_len (n : ℕ) (U A : List ℕ) (l k : ℕ) : (cL n U A l k).length = n := by
  unfold cL; cases memb A k <;> dsimp only [cond]
  · unfold aL tab; rw [fN_eq, mp_eq, List.length_map, List.length_range]
  · unfold sbL; rw [fL_eq, fL_eq]; unfold tab; rw [mp_eq, List.length_map, List.length_range]

private theorem rL_three (U : List ℕ) (d : ℕ) (As : List ℕ) {k0 k1 k2 : ℕ} (h : olv d = [k0, k1, k2]) :
    rL 29 U d As = bcP 29 (cL 29 U As 0 k0) (bcP 29 (cL 29 U As 0 k1) (cL 29 U As 0 k2)) := by
  unfold rL; rw [h]
  simp only [mp_eq, List.map_cons, List.map_nil]
  unfold prL; dsimp only
  rw [fL_eq, fL_eq, fL_eq, fL_eq, fL_eq, fL_eq, bcP_one_right (by norm_num) _ (cL_len 29 U As 0 k2)]

private theorem get_map_lt {α β : Type} (za : α) (zb : β) (f : α → β) (l : List α) {i : ℕ} (hi : i < l.length) :
    P512G.get zb (l.map f) i = f (P512G.get za l i) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using hi)

private theorem get_range_map {α : Type} (z : α) (f : ℕ → α) {n i : ℕ} (hi : i < n) :
    P512G.get z ((List.range n).map f) i = f i := by
  rw [get_map_lt 0 z f (List.range n) (by simpa using hi)]
  have hget : P512G.get 0 (List.range n) i = i := by
    have : ∀ m (j : ℕ), j < m → P512G.get 0 (List.range m) j = j := by
      intro m
      induction m with
      | zero => intro j hj; omega
      | succ m ih =>
        intro j hj
        rw [List.range_succ]
        have happ : ∀ (l1 l2 : List ℕ) (k : ℕ), k < l1.length → P512G.get 0 (l1 ++ l2) k = P512G.get 0 l1 k := by
          intro l1 l2
          induction l1 with
          | nil => intro k hk; simp at hk
          | cons a t ih1 => intro k hk; cases k with | zero => rfl | succ k => exact ih1 k (by simpa using hk)
        by_cases hjm : j < m
        · rw [happ _ _ j (by simpa using hjm)]; exact ih j hjm
        · have hjeq : j = m := by omega
          rw [hjeq]
          have happ2 : ∀ (l1 : List ℕ) (x : ℕ), P512G.get 0 (l1 ++ [x]) l1.length = x := by
            intro l1 x; induction l1 with | nil => rfl | cons a t ih1 => exact ih1
          have := happ2 (List.range m) m
          simpa using this
    exact this n i hi
  rw [hget]

private theorem mkF0F1_spec (U : List ℕ) {d : ℕ} (hd : d ≤ 3) :
    (mkF0F1 U d).1.length = 16 ∧ (mkF0F1 U d).2.length = 16 ∧ ∀ i < 16,
      (P512G.get [] (mkF0F1 U d).1 i =
        if memb (P512G.sI i) d = true
        then bcP 29 (rL 29 U d (P512G.sI i)) (sbL 29 (aL 29 U 0 d) (uE 29 U d))
        else bcP 29 (rL 29 U d (P512G.sI i)) (aL 29 U 0 d)) ∧
      (P512G.get [] (mkF0F1 U d).2 i =
        if memb (P512G.sI i) d = true
        then bcP 29 (rL 29 U d (P512G.sI i)) (uE 29 U d)
        else []) := by
  have hsI : ∀ i < 16, ∀ k < 4, memb (P512G.sI i) k =
      (if k = 0 then Nat.beq (Nat.mod (Nat.div i 8) 2) 1
       else if k = 1 then Nat.beq (Nat.mod (Nat.div i 4) 2) 1
       else if k = 2 then Nat.beq (Nat.mod (Nat.div i 2) 2) 1
       else Nat.beq (Nat.mod i 2) 1) := by decide
  have hmk : mkF0F1 U d =
      let k0 := Bool.rec 0 1 (Nat.beq d 0)
      let k1 := Bool.rec 1 2 (Nat.ble d 1)
      let k2 := Bool.rec 2 3 (Nat.ble d 2)
      let rs := mkR8 (bcP 29) (aL 29 U 0 k0) (sbL 29 (aL 29 U 0 k0) (uL 29 U 0 k0))
          (aL 29 U 0 k1) (sbL 29 (aL 29 U 0 k1) (uL 29 U 0 k1))
          (aL 29 U 0 k2) (sbL 29 (aL 29 U 0 k2) (uL 29 U 0 k2))
      interleaveF0F1 d
        (rs.map fun r => bcP 29 r (aL 29 U 0 d))
        (rs.map fun r => bcP 29 r (sbL 29 (aL 29 U 0 d) (uE 29 U d)))
        (rs.map fun r => bcP 29 r (uE 29 U d)) := by
    unfold mkF0F1
    rw [fL2_eq, fL2_eq, fL2_eq, fL2_eq, fL2_eq, fL2_eq, fL2_eq, fL2_eq, fL2_eq, fLL2_eq, fLL2_eq, fLL2_eq, fLL2_eq]
  rw [hmk]
  dsimp only [interleaveF0F1]
  refine ⟨by simp, by simp, fun i hi => ?_⟩
  rw [get_range_map [] _ hi, get_range_map [] _ hi]
  set k0 : ℕ := Bool.rec 0 1 (Nat.beq d 0)
  set k1 : ℕ := Bool.rec 1 2 (Nat.ble d 1)
  set k2 : ℕ := Bool.rec 2 3 (Nat.ble d 2)
  set rs := mkR8 (bcP 29) (aL 29 U 0 k0) (sbL 29 (aL 29 U 0 k0) (uL 29 U 0 k0))
      (aL 29 U 0 k1) (sbL 29 (aL 29 U 0 k1) (uL 29 U 0 k1))
      (aL 29 U 0 k2) (sbL 29 (aL 29 U 0 k2) (uL 29 U 0 k2))
  have hrslen : rs.length = 8 := by unfold rs mkR8; rw [fL2_eq, fL2_eq, fL2_eq, fL2_eq]; rfl
  set b0 := Nat.beq (Nat.mod (Nat.div i 8) 2) 1
  set b1 := Nat.beq (Nat.mod (Nat.div i 4) 2) 1
  set b2 := Nat.beq (Nat.mod (Nat.div i 2) 2) 1
  set b3 := Nat.beq (Nat.mod i 2) 1
  set inD : Bool := Bool.rec (Bool.rec (Bool.rec b3 b2 (Nat.beq d 2)) b1 (Nat.beq d 1)) b0 (Nat.beq d 0)
  set m0 : Bool := Bool.rec b0 b1 (Nat.beq d 0)
  set m1 : Bool := Bool.rec b1 b2 (Nat.ble d 1)
  set m2 : Bool := Bool.rec b2 b3 (Nat.ble d 2)
  set m : ℕ := Nat.add (Nat.add (Bool.rec 0 4 m0) (Bool.rec 0 2 m1)) (Bool.rec 0 1 m2)
  have hm_eq : m = (if m0 then 4 else 0) + (if m1 then 2 else 0) + (if m2 then 1 else 0) := by
    simp only [m, Nat.add_eq, bool_rec_eq]
  have hm8 : m < 8 := by rw [hm_eq]; cases m0 <;> cases m1 <;> cases m2 <;> norm_num
  have hget_rs : P512G.get [] rs m =
      bcP 29 (cond m0 (sbL 29 (aL 29 U 0 k0) (uL 29 U 0 k0)) (aL 29 U 0 k0))
        (bcP 29 (cond m1 (sbL 29 (aL 29 U 0 k1) (uL 29 U 0 k1)) (aL 29 U 0 k1))
          (cond m2 (sbL 29 (aL 29 U 0 k2) (uL 29 U 0 k2)) (aL 29 U 0 k2))) := by
    rw [hm_eq]; exact mkR8_get (bcP 29) _ _ _ _ _ _ m0 m1 m2
  have hfa : P512G.get [] (rs.map fun r => bcP 29 r (aL 29 U 0 d)) m = bcP 29 (P512G.get [] rs m) (aL 29 U 0 d) :=
    get_map_lt [] [] _ rs (by omega)
  have hfv : P512G.get [] (rs.map fun r => bcP 29 r (sbL 29 (aL 29 U 0 d) (uE 29 U d))) m = bcP 29 (P512G.get [] rs m) (sbL 29 (aL 29 U 0 d) (uE 29 U d)) :=
    get_map_lt [] [] _ rs (by omega)
  have hfu : P512G.get [] (rs.map fun r => bcP 29 r (uE 29 U d)) m = bcP 29 (P512G.get [] rs m) (uE 29 U d) :=
    get_map_lt [] [] _ rs (by omega)
  rw [hfa, hfv, hfu, hget_rs, bool_rec_eq, bool_rec_eq]
  have hmb0 : memb (P512G.sI i) 0 = b0 := hsI i hi 0 (by omega)
  have hmb1 : memb (P512G.sI i) 1 = b1 := hsI i hi 1 (by omega)
  have hmb2 : memb (P512G.sI i) 2 = b2 := hsI i hi 2 (by omega)
  have hmb3 : memb (P512G.sI i) 3 = b3 := hsI i hi 3 (by omega)
  dsimp only [inD, m0, m1, m2, k0, k1, k2]
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with h | h | h | h
  · simp only [h]; rw [rL_three U 0 (P512G.sI i) rfl]; unfold cL; rw [hmb0, hmb1, hmb2, hmb3]; exact ⟨rfl, rfl⟩
  · simp only [h]; rw [rL_three U 1 (P512G.sI i) rfl]; unfold cL; rw [hmb0, hmb1, hmb2, hmb3]; exact ⟨rfl, rfl⟩
  · simp only [h]; rw [rL_three U 2 (P512G.sI i) rfl]; unfold cL; rw [hmb0, hmb1, hmb2, hmb3]; exact ⟨rfl, rfl⟩
  · simp only [h]; rw [rL_three U 3 (P512G.sI i) rfl]; unfold cL; rw [hmb0, hmb1, hmb2, hmb3]; exact ⟨rfl, rfl⟩

private def mkZeros (n : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [] (fun _ ih => 0 :: ih) n

private theorem mkZeros_len (n : ℕ) : (mkZeros n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

private theorem mkZeros_get (n : ℕ) {i : ℕ} (hi : i < n) : P512G.get 0 (mkZeros n) i = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih => cases i with | zero => rfl | succ i => exact ih (by omega)

private theorem addL2_len (n : ℕ) (xs ys : List ℕ) : (addL2 n xs ys).length = n := by
  induction n generalizing xs ys with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => cases ys <;> [exact congrArg Nat.succ (ih [] []); exact congrArg Nat.succ (ih [] _)]
    | cons x xt =>
      cases ys with
      | nil => exact congrArg Nat.succ (ih xt [])
      | cons y yt => change (fN2 (Nat.add x y) fun v => v :: addL2 n xt yt).length = _; rw [fN2_eq, List.length_cons, ih]

private def rwSFV2 (n R B : ℕ) (evalO : List (List ℕ) → ℕ)
    (F0 F1 : List (List ℕ)) (Da : List (List (List ℕ))) : List ℕ :=
  fL2 (mkZeros n) fun z =>
  Prod.rec (fun h00 h01 =>
    fL2 h00 fun h00 => fL2 h01 fun h01 =>
    fL2 (itr2 B n h00) fun g0 =>
    fL2 (addL2 n g0 h01) fun g01 =>
    fL2 (itr2 R n g01) fun l0 =>
    Prod.rec (fun h10 h11 =>
      fL2 h10 fun h10 => fL2 h11 fun h11 =>
      fL2 (itr2 B n h10) fun q0 =>
      fL2 (addL2 n q0 h11) fun q01 =>
      fL2 (itr2 R n q01) fun l1 =>
      subL2 n l0 l1)
      (accKyS evalO F0 F1 (drop16 Da) z z))
    (accKyS evalO F0 F1 Da z z)

private theorem kyS_hA_eq (W' U : List ℕ) {d : ℕ} (hd : d ≤ 3) (D : T4) {a : ℕ} (ha : a < 8) {n b : ℕ} (hb : b < n) :
    let S := swL W' 0
    let s0 := P512G.get 0 S 0; let s1 := P512G.get 0 S 1; let s2 := P512G.get 0 S 2; let s3 := P512G.get 0 S 3; let s4 := P512G.get 0 S 4
    let evalO := evalListS s0 s1 s2 s3 s4 (mkP8 s0) (mkP8 s1) (mkP8 s2) (mkP8 s3) (mkP8 s4)
    let Da := P512G.get [] D a
    let pF := mkF0F1 U d
    let K := kyS 8 29 W' U d D
    (∀ s ∈ ({0, 1} : Finset ℕ),
      P512G.get 0 (hA n a s 0 K) b =
        ((List.range 16).map fun i => evalO (P512G.get [] Da (16 * s + i)) * P512G.get 0 (P512G.get [] pF.1 i) b).sum ∧
      P512G.get 0 (hA n a s 1 K) b =
        ((List.range 16).map fun i => evalO (P512G.get [] Da (16 * s + i)) * P512G.get 0 (P512G.get [] pF.2 i) b).sum ∧
      P512G.get 0 (hA n a s 2 K) b = 0 ∧
      P512G.get 0 (hA n a s 3 K) b = 0) := by
  dsimp only
  intro s hs
  have hs2 : s = 0 ∨ s = 1 := by simp at hs; exact hs
  obtain ⟨hF0len, hF1len, hFspec⟩ := mkF0F1_spec U hd
  have hS5 : swL W' 0 = [P512G.get 0 (swL W' 0) 0, P512G.get 0 (swL W' 0) 1, P512G.get 0 (swL W' 0) 2, P512G.get 0 (swL W' 0) 3, P512G.get 0 (swL W' 0) 4] := rfl
  have hoS : ∀ u, P512G.get 0 (oS 8 (swL W' 0) D u) a =
      evalListS (P512G.get 0 (swL W' 0) 0) (P512G.get 0 (swL W' 0) 1) (P512G.get 0 (swL W' 0) 2) (P512G.get 0 (swL W' 0) 3) (P512G.get 0 (swL W' 0) 4)
        (mkP8 (P512G.get 0 (swL W' 0) 0)) (mkP8 (P512G.get 0 (swL W' 0) 1)) (mkP8 (P512G.get 0 (swL W' 0) 2)) (mkP8 (P512G.get 0 (swL W' 0) 3)) (mkP8 (P512G.get 0 (swL W' 0) 4))
        (P512G.get [] (P512G.get [] D a) u) := fun u => by
    unfold oS; rw [get_tab 0 _ ha, evalListS_eq, ← hS5]
  have hsf : ∀ {α : Type} (l : List α) (f : α → List ℕ), (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := fun l f => by
    induction l <;> simp [*]
  have hkyC : ∀ (sg c : ℕ) (o F : List ℕ) (c' : ℕ),
      (if P512G.get 0 (P512G.get [] (kyC sg c o F) 0) 0 = s ∧ P512G.get 0 (P512G.get [] (kyC sg c o F) 0) 1 = c'
       then P512G.get 0 (P512G.get [] (kyC sg c o F) 1) a * P512G.get 0 (P512G.get [] (kyC sg c o F) 2) b else 0) =
      if sg % 2 = s ∧ c' = c then P512G.get 0 o a * P512G.get 0 F b else 0 := fun sg c o F c' => by
    change (if sg % 2 = s ∧ c = c' then P512G.get 0 o a * P512G.get 0 F b else 0) = _
    simp only [eq_comm (a := c)]
  have hbase : ∀ c', P512G.get 0 (hA n a s c' (kyS 8 29 W' U d D)) b =
      ((List.range 16).map fun i =>
        let o := evalListS (P512G.get 0 (swL W' 0) 0) (P512G.get 0 (swL W' 0) 1) (P512G.get 0 (swL W' 0) 2) (P512G.get 0 (swL W' 0) 3) (P512G.get 0 (swL W' 0) 4)
          (mkP8 (P512G.get 0 (swL W' 0) 0)) (mkP8 (P512G.get 0 (swL W' 0) 1)) (mkP8 (P512G.get 0 (swL W' 0) 2)) (mkP8 (P512G.get 0 (swL W' 0) 3)) (mkP8 (P512G.get 0 (swL W' 0) 4))
          (P512G.get [] (P512G.get [] D a) (16 * s + i))
        if memb (P512G.sI i) d = true then
          (if c' = 0 then o * P512G.get 0 (bcP 29 (rL 29 U d (P512G.sI i)) (sbL 29 (aL 29 U 0 d) (uE 29 U d))) b else 0) +
          (if c' = 1 then o * P512G.get 0 (bcP 29 (rL 29 U d (P512G.sI i)) (uE 29 U d)) b else 0)
        else
          if c' = 0 then o * P512G.get 0 (bcP 29 (rL 29 U d (P512G.sI i)) (aL 29 U 0 d)) b else 0).sum := fun c' => by
    rw [(hA_get n a s c' _ b hb).1]
    unfold kyS
    simp only [fL_eq, fm_eq, List.map_flatMap, hsf]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have hi16 : i < 16 := List.mem_range.mp hi
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    cases hm : memb (P512G.sI i) d
    · dsimp only [cond]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hkyC, hoS]
      rcases hs2 with rfl | rfl <;>
        simp only [Nat.zero_mod, Nat.one_mod, show (1 : ℕ) = 0 ↔ False by decide, show (0 : ℕ) = 1 ↔ False by decide,
          false_and, true_and, ↓reduceIte, Bool.false_eq_true, zero_add, add_zero, Nat.mul_eq, Nat.add_eq, mul_zero, mul_one]
    · dsimp only [cond]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hkyC, hoS]
      rcases hs2 with rfl | rfl <;>
        simp only [Nat.zero_mod, Nat.one_mod, show (1 : ℕ) = 0 ↔ False by decide, show (0 : ℕ) = 1 ↔ False by decide,
          false_and, true_and, ↓reduceIte, zero_add, add_zero, Nat.mul_eq, Nat.add_eq, mul_zero, mul_one]
  have hget_nil : P512G.get 0 [] b = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hbase 0]; refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have hi16 := List.mem_range.mp hi
    rw [(hFspec i hi16).1]; cases memb (P512G.sI i) d <;>
      simp only [↓reduceIte, Bool.false_eq_true, show (0 : ℕ) = 1 ↔ False by decide, add_zero]
  · rw [hbase 1]; refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have hi16 := List.mem_range.mp hi
    rw [(hFspec i hi16).2]; cases memb (P512G.sI i) d <;>
      simp only [↓reduceIte, Bool.false_eq_true, show (1 : ℕ) = 0 ↔ False by decide, zero_add, hget_nil, mul_zero]
  · rw [hbase 2]
    have hz16 : ((List.range 16).map fun _ => (0 : ℕ)).sum = 0 := by
      simp only [List.map_const', List.sum_replicate, smul_zero]
    refine (congrArg List.sum (List.map_congr_left (g := fun _ => 0) fun i _ => ?_)).trans hz16
    dsimp only; cases memb (P512G.sI i) d <;>
      simp only [↓reduceIte, Bool.false_eq_true, show (2 : ℕ) = 0 ↔ False by decide, show (2 : ℕ) = 1 ↔ False by decide, add_zero]
  · rw [hbase 3]
    have hz16 : ((List.range 16).map fun _ => (0 : ℕ)).sum = 0 := by
      simp only [List.map_const', List.sum_replicate, smul_zero]
    refine (congrArg List.sum (List.map_congr_left (g := fun _ => 0) fun i _ => ?_)).trans hz16
    dsimp only; cases memb (P512G.sI i) d <;>
      simp only [↓reduceIte, Bool.false_eq_true, show (3 : ℕ) = 0 ↔ False by decide, show (3 : ℕ) = 1 ↔ False by decide, add_zero]

private theorem rwSFV2_one_side (n R B : ℕ) (evalO : List (List ℕ) → ℕ) (F0 F1 : List (List ℕ)) (Ds : List (List (List ℕ)))
    (hF0 : F0.length = 16) {b : ℕ} (hb : b < n) :
    let res := accKyS evalO F0 F1 Ds (mkZeros n) (mkZeros n)
    P512G.get 0 (itr2 R n (addL2 n (itr2 B n res.1) res.2)) b =
    (∑ k ∈ range (b + 1), b.choose k * (((List.range 16).map fun i => evalO (P512G.get [] Ds i) * P512G.get 0 (P512G.get [] F0 i) k).sum * (R + B) ^ (b - k))) +
    (∑ k ∈ range (b + 1), b.choose k * (((List.range 16).map fun i => evalO (P512G.get [] Ds i) * P512G.get 0 (P512G.get [] F1 i) k).sum * R ^ (b - k))) := by
  dsimp only
  obtain ⟨hl0, hl1, hspec⟩ := accKyS_spec evalO F0 F1 Ds (mkZeros n) (mkZeros n) (mkZeros_len n) (mkZeros_len n)
  rw [itr2_eq, itr2_eq]
  have haddlen : (addL2 n (itr B n (accKyS evalO F0 F1 Ds (mkZeros n) (mkZeros n)).1) (accKyS evalO F0 F1 Ds (mkZeros n) (mkZeros n)).2).length = n :=
    addL2_len n _ _
  rw [itr_get R n _ (by omega) b hb]
  have hsum_add : ∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (addL2 n (itr B n (accKyS evalO F0 F1 Ds (mkZeros n) (mkZeros n)).1) (accKyS evalO F0 F1 Ds (mkZeros n) (mkZeros n)).2) k * R ^ (b - k)) =
      (∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (itr B n (accKyS evalO F0 F1 Ds (mkZeros n) (mkZeros n)).1) k * R ^ (b - k))) +
      (∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (accKyS evalO F0 F1 Ds (mkZeros n) (mkZeros n)).2 k * R ^ (b - k))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [addL2_get n _ _ (by omega)]; ring
  rw [hsum_add, ← itr_get R n _ (by rw [itr_len]) b hb, itr_comp R B n _ (by omega) hb, itr_get (R + B) n _ (by omega) b hb]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun k hk => ?_
    have hk' : k < n := by have := mem_range.mp hk; omega
    rw [(hspec k hk').1, mkZeros_get n hk', zero_add, hF0]
  · refine sum_congr rfl fun k hk => ?_
    have hk' : k < n := by have := mem_range.mp hk; omega
    rw [(hspec k hk').2, mkZeros_get n hk', zero_add, hF0]

private def chSRowsFast (ctx : CkCtx) (R1 B1 : ℕ) (evalO : List (List ℕ) → ℕ)
    (F0 F1 : List (List ℕ)) (D : T4) (T : List (List ℕ)) : Bool :=
  al (fun a =>
    fL2 (rwSFV2 (cc 29 28 a) R1 B1 evalO F0 F1 (P512G.get [] D a)) fun l =>
    fL2 (P512G.get [] T a) fun Ta =>
    al (fun b =>
      fN2 (Nat.add a b) fun s =>
      fN2 (Nat.add (Nat.mul 9 (Nat.add (Nat.mul 2 a) 2)) (Nat.mul 14 s)) fun dExp =>
      fN2 (P512G.get 0 l b) fun N =>
      dc2_5 ctx dExp s N (P512G.get 0 Ta b))
    (cols 29 28 a)) (List.range 8)

def chSFast (B : ℕ) (W : List ℕ) (e d : ℕ) (D : T4) (T : List (List ℕ)) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (fN2 B fun B1 => fN2 (Nat.mul B1 B1) fun B2 => fN2 (Nat.mul B2 B2) fun B4 =>
       fN2 (Nat.mul B4 B4) fun B8 => fN2 (Nat.mul B8 B8) fun B16 =>
       fN2 (Nat.mul B16 (Nat.mul B8 (Nat.mul B4 B1))) fun R1 =>
       fN2 (Nat.mul R1 R1) fun R2 => fN2 (Nat.mul R2 R2) fun R4 =>
       fN2 (Nat.mul R4 R4) fun R8 => fN2 (Nat.mul R8 R8) fun R16 =>
       fN2 (Nat.sub (Nat.shiftLeft 1 64) 1) fun m1 =>
       fN2 (Nat.sub (Nat.shiftLeft 1 128) 1) fun m2 =>
       fN2 (Nat.sub (Nat.shiftLeft 1 256) 1) fun m4 =>
       fN2 (Nat.sub (Nat.shiftLeft 1 512) 1) fun m8 =>
       fN2 (Nat.sub (Nat.shiftLeft 1 1024) 1) fun m16 =>
       fN2 (Nat.sub (Nat.shiftLeft 1 1856) 1) fun e1 =>
       fN2 (Nat.sub (Nat.shiftLeft 1 3712) 1) fun e2 =>
       fN2 (Nat.sub (Nat.shiftLeft 1 7424) 1) fun e4 =>
       fN2 (Nat.sub (Nat.shiftLeft 1 14848) 1) fun e8 =>
       fN2 (Nat.sub (Nat.shiftLeft 1 29696) 1) fun e16 =>
       let ctx : CkCtx := ⟨B1,B2,B4,B8,B16,m1,m2,m4,m8,m16,R1,R2,R4,R8,R16,e1,e2,e4,e8,e16⟩
       fL2 (P512G.mk W e R1 B1) fun W' => fL2 (P512G.mk W e 0 0) fun U =>
       fL2 (swL W' 0) fun S =>
       fN2 (P512G.get 0 S 0) fun s0 => fN2 (P512G.get 0 S 1) fun s1 => fN2 (P512G.get 0 S 2) fun s2 =>
       fN2 (P512G.get 0 S 3) fun s3 => fN2 (P512G.get 0 S 4) fun s4 =>
       fV8 (mkP8 s0) fun p0 => fV8 (mkP8 s1) fun p1 => fV8 (mkP8 s2) fun p2 =>
       fV8 (mkP8 s3) fun p3 => fV8 (mkP8 s4) fun p4 =>
       let evalO := evalListS s0 s1 s2 s3 s4 p0 p1 p2 p3 p4
       Prod.rec (fun F0 F1 =>
         fLL2 F0 fun F0 => fLL2 F1 fun F1 =>
         Bool.rec (motive := fun _ => Bool) false
           (fN2 (sm W') fun sw =>
            fL2 (powList2 sw 29 1) fun swPows =>
            fL2 (P512G.get [] T 8) fun T8 =>
            al (fun s => dc2_5 ctx (Nat.mul 14 s) s (P512G.get 0 swPows s) (P512G.get 0 T8 s)) (List.range 29))
           (chSRowsFast ctx R1 B1 evalO F0 F1 D T))
         (mkF0F1 U d))
      (ok0 16 512 28 B e W))
    (al (fun x => Nat.ble 1 (P512G.get 0 W x)) (List.range 16))

private theorem chSRows_ok {B : ℕ} {ctx : CkCtx} (hctx : CkCtxOk ctx B) {W : List ℕ} {e d : ℕ}
    (he0 : 0 < e) (he16 : e < 16) (hd : d ≤ 3) {D : T4} {T : List (List ℕ)}
    (hrows : chSRowsFast ctx (B ^ 29) B
      (let S := swL (P512G.mk W e (B ^ 29) B) 0
       let s0 := P512G.get 0 S 0; let s1 := P512G.get 0 S 1; let s2 := P512G.get 0 S 2; let s3 := P512G.get 0 S 3; let s4 := P512G.get 0 S 4
       evalListS s0 s1 s2 s3 s4 (mkP8 s0) (mkP8 s1) (mkP8 s2) (mkP8 s3) (mkP8 s4))
      (mkF0F1 (P512G.mk W e 0 0) d).1 (mkF0F1 (P512G.mk W e 0 0) d).2 D T = true) :
    al (fun a => fL (rowT (cc 29 28 a) a (msW (P512G.mk W e (Nat.pow B 29) B) e) (kyS 8 29 (P512G.mk W e (Nat.pow B 29) B) (P512G.mk W e 0 0) d D)) fun l =>
      al (fun b => fN (Nat.mul (Nat.pow 512 (Nat.add (Nat.mul 2 a) 2)) (Nat.pow 16384 (Nat.add a b))) fun den => fN (P512G.get 0 l b) fun N =>
        ck2 B P64 den (Nat.pow B 29) (Nat.pow P64 29) (Nat.add a b) Q40 N (P512G.get 0 (P512G.get [] T a) b)) (cols 29 28 a)) (List.range 8) = true := by
  set R := B ^ 29
  set S := swL (P512G.mk W e R B) 0
  set evalO := evalListS (P512G.get 0 S 0) (P512G.get 0 S 1) (P512G.get 0 S 2) (P512G.get 0 S 3) (P512G.get 0 S 4)
    (mkP8 (P512G.get 0 S 0)) (mkP8 (P512G.get 0 S 1)) (mkP8 (P512G.get 0 S 2)) (mkP8 (P512G.get 0 S 3)) (mkP8 (P512G.get 0 S 4))
  have hmsW : msW (P512G.mk W e R B) e = [R + B, R, B, 0] := by
    unfold msW P512G.mk
    rw [get_tab 0 _ (by norm_num), get_tab 0 _ he16]
    simp only [cond_beq, ↓reduceIte, if_neg (show e ≠ 0 by omega), Nat.add_eq]
  unfold chSRowsFast at hrows
  refine al_of_forall fun a ha => ?_
  have ha8 : a < 8 := List.mem_range.mp ha
  have hra := al_ok hrows a ha
  rw [fL2_eq, fL2_eq] at hra
  rw [fL_eq]
  refine al_of_forall fun b hb => ?_
  have hrb := al_ok hra b hb
  rw [fN2_eq, fN2_eq, fN2_eq] at hrb
  rw [fN_eq, fN_eq]
  have hcc_lt : b < cc 29 28 a := List.mem_range.mp hb
  have hcc_le : cc 29 28 a ≤ 29 ∧ a + b ≤ 28 := by
    unfold cc at hcc_lt ⊢; rw [cond_ble] at hcc_lt ⊢; simp only [Nat.sub_eq] at hcc_lt ⊢; split_ifs at hcc_lt ⊢ <;> omega
  have hrow_eq : P512G.get 0 (rwSFV2 (cc 29 28 a) R B evalO
      (mkF0F1 (P512G.mk W e 0 0) d).1 (mkF0F1 (P512G.mk W e 0 0) d).2 (P512G.get [] D a)) b =
      P512G.get 0 (rowT (cc 29 28 a) a (msW (P512G.mk W e R B) e) (kyS 8 29 (P512G.mk W e R B) (P512G.mk W e 0 0) d D)) b := by
    unfold rwSFV2 rowT sbL
    rw [fL2_eq]
    dsimp only
    rw [fL2_eq, fL2_eq, fL2_eq, fL2_eq, fL2_eq, fL2_eq, fL2_eq, fL2_eq, fL2_eq, fL2_eq, subL2_get _ _ _ hcc_lt, fL_eq, fL_eq, get_tab 0 _ hcc_lt, hmsW, Nat.sub_eq]
    have hF0len : (mkF0F1 (P512G.mk W e 0 0) d).1.length = 16 := (mkF0F1_spec (P512G.mk W e 0 0) hd).1
    rw [rwSFV2_one_side (cc 29 28 a) R B _ _ _ _ hF0len hcc_lt]
    rw [rwSFV2_one_side (cc 29 28 a) R B _ _ _ _ hF0len hcc_lt]
    rw [rwS_four_eq _ _ 0 _ _ _ hcc_lt, rwS_four_eq _ _ 1 _ _ _ hcc_lt]
    have hbk0 := fun (k : ℕ) (hk : k < cc 29 28 a) => kyS_hA_eq (P512G.mk W e R B) (P512G.mk W e 0 0) hd D ha8 (n := cc 29 28 a) hk 0 (by simp)
    have hbk1 := fun (k : ℕ) (hk : k < cc 29 28 a) => kyS_hA_eq (P512G.mk W e R B) (P512G.mk W e 0 0) hd D ha8 (n := cc 29 28 a) hk 1 (by simp)
    have h00 : ∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (hA (cc 29 28 a) a 0 0 (kyS 8 29 (P512G.mk W e R B) (P512G.mk W e 0 0) d D)) k * (R + B) ^ (b - k)) =
        ∑ k ∈ range (b + 1), b.choose k * (((List.range 16).map fun i => evalO (P512G.get [] (P512G.get [] D a) i) * P512G.get 0 (P512G.get [] (mkF0F1 (P512G.mk W e 0 0) d).1 i) k).sum * (R + B) ^ (b - k)) :=
      sum_congr rfl fun k hk => by rw [(hbk0 k (by have := mem_range.mp hk; omega)).1]; simp [evalO, S]
    have h01' : ∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (hA (cc 29 28 a) a 0 1 (kyS 8 29 (P512G.mk W e R B) (P512G.mk W e 0 0) d D)) k * R ^ (b - k)) =
        ∑ k ∈ range (b + 1), b.choose k * (((List.range 16).map fun i => evalO (P512G.get [] (P512G.get [] D a) i) * P512G.get 0 (P512G.get [] (mkF0F1 (P512G.mk W e 0 0) d).2 i) k).sum * R ^ (b - k)) :=
      sum_congr rfl fun k hk => by rw [(hbk0 k (by have := mem_range.mp hk; omega)).2.1]; simp [evalO, S]
    have h02 : ∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (hA (cc 29 28 a) a 0 2 (kyS 8 29 (P512G.mk W e R B) (P512G.mk W e 0 0) d D)) k * B ^ (b - k)) = 0 :=
      sum_eq_zero fun k hk => by rw [(hbk0 k (by have := mem_range.mp hk; omega)).2.2.1]; simp
    have h10 : ∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (hA (cc 29 28 a) a 1 0 (kyS 8 29 (P512G.mk W e R B) (P512G.mk W e 0 0) d D)) k * (R + B) ^ (b - k)) =
        ∑ k ∈ range (b + 1), b.choose k * (((List.range 16).map fun i => evalO (P512G.get [] (drop16 (P512G.get [] D a)) i) * P512G.get 0 (P512G.get [] (mkF0F1 (P512G.mk W e 0 0) d).1 i) k).sum * (R + B) ^ (b - k)) :=
      sum_congr rfl fun k hk => by rw [(hbk1 k (by have := mem_range.mp hk; omega)).1]; simp [drop16_get, evalO, S]
    have h11 : ∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (hA (cc 29 28 a) a 1 1 (kyS 8 29 (P512G.mk W e R B) (P512G.mk W e 0 0) d D)) k * R ^ (b - k)) =
        ∑ k ∈ range (b + 1), b.choose k * (((List.range 16).map fun i => evalO (P512G.get [] (drop16 (P512G.get [] D a)) i) * P512G.get 0 (P512G.get [] (mkF0F1 (P512G.mk W e 0 0) d).2 i) k).sum * R ^ (b - k)) :=
      sum_congr rfl fun k hk => by rw [(hbk1 k (by have := mem_range.mp hk; omega)).2.1]; simp [drop16_get, evalO, S]
    have h12 : ∑ k ∈ range (b + 1), b.choose k * (P512G.get 0 (hA (cc 29 28 a) a 1 2 (kyS 8 29 (P512G.mk W e R B) (P512G.mk W e 0 0) d D)) k * B ^ (b - k)) = 0 :=
      sum_eq_zero fun k hk => by rw [(hbk1 k (by have := mem_range.mp hk; omega)).2.2.1]; simp
    rw [h00, h01', h02, h10, h11, h12, (hbk0 b hcc_lt).2.2.2, (hbk1 b hcc_lt).2.2.2, add_zero, add_zero, add_zero, add_zero]
  have hD : 2 ^ (Nat.add (Nat.mul 9 (Nat.add (Nat.mul 2 a) 2)) (Nat.mul 14 (Nat.add a b))) =
      Nat.mul (Nat.pow 512 (Nat.add (Nat.mul 2 a) 2)) (Nat.pow 16384 (Nat.add a b)) := by
    simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, pow_add, pow_mul, show (2 : ℕ) ^ 9 = 512 by norm_num, show (2 : ℕ) ^ 14 = 16384 by norm_num]
  have hck := dc2_5_ok hctx (by simp only [Nat.add_eq]; omega) hrb
  rw [hD, hrow_eq] at hck
  exact hck

theorem chS_of_fast {B : ℕ} {W : List ℕ} {e d : ℕ} (he0 : 0 < e) (he16 : e < 16) (hd : d ≤ 3)
    {D : T4} {T : List (List ℕ)} (h : chSFast B W e d D T = true) :
    chS 8 29 28 512 B P64 Q40 W e d D T = true := by
  unfold chSFast at h
  rw [bool_rec_eq] at h
  split_ifs at h with hal1
  rw [bool_rec_eq] at h
  split_ifs at h with hok0
  rw [fN2_eq] at h
  generalize hB2d : Nat.mul B B = B2 at h; rw [fN2_eq] at h
  generalize hB4d : Nat.mul B2 B2 = B4 at h; rw [fN2_eq] at h
  generalize hB8d : Nat.mul B4 B4 = B8 at h; rw [fN2_eq] at h
  generalize hB16d : Nat.mul B8 B8 = B16 at h; rw [fN2_eq] at h
  generalize hR1d : Nat.mul B16 (Nat.mul B8 (Nat.mul B4 B)) = R1 at h; rw [fN2_eq] at h
  generalize hR2d : Nat.mul R1 R1 = R2 at h; rw [fN2_eq] at h
  generalize hR4d : Nat.mul R2 R2 = R4 at h; rw [fN2_eq] at h
  generalize hR8d : Nat.mul R4 R4 = R8 at h; rw [fN2_eq] at h
  generalize hR16d : Nat.mul R8 R8 = R16 at h; rw [fN2_eq] at h
  rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq] at h
  generalize hW'd : P512G.mk W e R1 B = W' at h; rw [fL2_eq] at h
  generalize hUd : P512G.mk W e 0 0 = U at h; rw [fL2_eq] at h
  generalize hSd : swL W' 0 = S at h; rw [fL2_eq] at h
  rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fV8_eq, fV8_eq, fV8_eq, fV8_eq, fV8_eq] at h
  dsimp only at h
  rw [fLL2_eq, fLL2_eq, bool_rec_eq] at h
  split_ifs at h with hrows
  rw [fN2_eq, fL2_eq, fL2_eq] at h
  set R := B ^ 29
  have hB2 : B2 = B ^ 2 := by rw [← hB2d]; simp only [Nat.mul_eq]; ring
  have hB4 : B4 = B ^ 4 := by rw [← hB4d, hB2]; simp only [Nat.mul_eq]; ring
  have hB8 : B8 = B ^ 8 := by rw [← hB8d, hB4]; simp only [Nat.mul_eq]; ring
  have hB16 : B16 = B ^ 16 := by rw [← hB16d, hB8]; simp only [Nat.mul_eq]; ring
  have hR_eq : R1 = R := by rw [← hR1d, hB16, hB8, hB4]; simp only [R, Nat.mul_eq]; ring
  have hR2 : R2 = R ^ 2 := by rw [← hR2d, hR_eq]; simp only [Nat.mul_eq]; ring
  have hR4 : R4 = R ^ 4 := by rw [← hR4d, hR2]; simp only [Nat.mul_eq]; ring
  have hR8 : R8 = R ^ 8 := by rw [← hR8d, hR4]; simp only [Nat.mul_eq]; ring
  have hR16 : R16 = R ^ 16 := by rw [← hR16d, hR8]; simp only [Nat.mul_eq]; ring
  have hctx : CkCtxOk ⟨B, B2, B4, B8, B16,
      Nat.sub (Nat.shiftLeft 1 64) 1, Nat.sub (Nat.shiftLeft 1 128) 1, Nat.sub (Nat.shiftLeft 1 256) 1,
      Nat.sub (Nat.shiftLeft 1 512) 1, Nat.sub (Nat.shiftLeft 1 1024) 1,
      R1, R2, R4, R8, R16,
      Nat.sub (Nat.shiftLeft 1 1856) 1, Nat.sub (Nat.shiftLeft 1 3712) 1, Nat.sub (Nat.shiftLeft 1 7424) 1,
      Nat.sub (Nat.shiftLeft 1 14848) 1, Nat.sub (Nat.shiftLeft 1 29696) 1⟩ B :=
    ⟨rfl, hB2, hB4, hB8, hB16, rfl, rfl, rfl, rfl, rfl, hR_eq, hR2, hR4, hR8, hR16, rfl, rfl, rfl, rfl, rfl⟩
  have hW' : W' = P512G.mk W e R B := by rw [← hW'd, hR_eq]
  have hU : U = P512G.mk W e 0 0 := hUd.symm
  have hS : S = swL (P512G.mk W e R B) 0 := by rw [← hSd, hW']
  rw [hS, hU] at hrows
  rw [hW'] at h
  rw [hR_eq] at hrows h hctx
  have hpart2 : al (fun s => fN (Nat.pow 16384 s) fun den => fN (Nat.pow (sm (P512G.mk W e (Nat.pow B 29) B)) s) fun N =>
      ck2 B P64 den (Nat.pow B 29) (Nat.pow P64 29) s Q40 N (P512G.get 0 (P512G.get [] T 8) s)) (List.range 29) = true := by
    refine al_of_forall fun s hs => ?_
    have hs29 : s < 29 := List.mem_range.mp hs
    have hrs := al_ok h s hs
    rw [fN_eq, fN_eq]
    have hck := dc2_5_ok hctx hs29 hrs
    have hD : 2 ^ Nat.mul 14 s = Nat.pow 16384 s := by
      simp only [Nat.mul_eq, Nat.pow_eq, pow_mul, show (2 : ℕ) ^ 14 = 16384 by norm_num]
    have hN : P512G.get 0 (powList2 (sm (P512G.mk W e R B)) 29 1) s = Nat.pow (sm (P512G.mk W e R B)) s := by
      rw [powList2_get _ _ _ hs29, one_mul]; rfl
    rw [hD, hN] at hck
    exact hck
  have hp := chSRows_ok hctx he0 he16 hd hrows
  unfold chS; rw [fN_eq, fN_eq, fL_eq, fL_eq, hal1, hok0]; dsimp only [cond]; rw [fL3_eq, fL_eq, hp, hpart2]

end
end FastChS

open P512K P512V P512S Finset

-- Evaluate each coefficient in its own radix before comparing it with the stored triangle.
def farNat14 (T : ℕ → T2) (i j k : ℕ) :=
  let v := fun e => rd 8 P64 (T e) i j k
  4*v 4 + (2*v 2 + (v 1 + (4*v 12 + (2*v 10 + v 9))))

def check14 (v : ℕ → ℕ → ℕ → ℕ) (R : T2) (i : ℕ) :=
  al (fun j =>
    let s := i + j
    let N := get 0 (get [] R i) j
    al (fun t => Nat.beq (v i j (29*t.1+t.2)) (unpack13 s N t)) (ix s))
    (List.range (29-i))

theorem coeff14 {v : ℕ → ℕ → ℕ → ℕ} {R : T2} (ok : ∀ i, i ≤ 8 → check14 v R i = true)
    (a b x z : ℕ) (hab : a+b ≤ 28) (hx : x+z ≤ a+b) :
    v (min a 8) (a+b-min a 8) (29*x+z) = unpack13 (a+b) (slots13 R a b) (x,z) := by
  have eq := al_ok (ok (min a 8) (by omega)) (a+b-min a 8) (List.mem_range.mpr (by omega))
  dsimp only at eq
  rw [show min a 8 + (a+b-min a 8) = a+b by omega] at eq
  exact Nat.eq_of_beq_eq_true (al_ok eq (x,z) (ix_mem.mpr hx))

theorem total14 {T : ℕ → T2} {R : T2} (ok : ∀ i, i ≤ 8 → check14 (farNat14 T) R i = true)
    (a b x z : ℕ) (hab : a+b ≤ 28) (hx : x+z ≤ a+b) :
    ∑ e ∈ E14, t4 8 (farBook13 T (rA e)) a b x z ≤ rate13 R a b x z := by
  unfold farBook13 rate13
  rw [s14 (fun u => t4 8 u a b x z), ← coeff14 ok a b x z hab hx]
  simp only [nsmul_eq_mul, farNat14, rd_mn, t4, Q40e]
  push_cast
  exact le_of_eq (by ring)

theorem opp14 {T R : T2} (ok : ∀ i, i ≤ 8 → check14 (rd 8 P64 T) R i = true)
    (a b x z : ℕ) (hab : a+b ≤ 28) (hx : x+z ≤ a+b) :
    t4 8 T a b x z ≤ rate13 R a b x z := by
  unfold rate13 t4
  rw [← coeff14 ok a b x z hab hx, rd_mn, Q40e]


/-! ### Fast streaming `check14` checkers for `farCheck14` and `oppCheck14` -/
section FastCheck14
noncomputable section

private def chkZ1 (m64 m144 : ℕ) (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih mc nc =>
      Bool.rec (motive := fun _ => Bool) false
        (ih (Nat.shiftRight mc 64) (Nat.shiftRight nc 144))
        (Nat.beq (Nat.land mc m64) (Nat.land nc m144))) k

private def chkX1 (m64 m144 mRow nRow : ℕ) (rem : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun r ih m n =>
      fN2 (Nat.land m mRow) fun mc =>
      fN2 (Nat.land n nRow) fun nc =>
      Bool.rec (motive := fun _ => Bool) false
        (ih (Nat.shiftRight m 1856) (Nat.shiftRight n (Nat.mul 144 (Nat.succ r))))
        (chkZ1 m64 m144 (Nat.succ r) mc nc)) rem

def check14OppFast (T R : T2) (i : ℕ) : Bool :=
  fN2 (Nat.sub (Nat.shiftLeft 1 64) 1) fun m64 =>
  fN2 (Nat.sub (Nat.shiftLeft 1 144) 1) fun m144 =>
  fN2 (Nat.sub (Nat.shiftLeft 1 1856) 1) fun mRow =>
  fN2 (Nat.sub (Nat.shiftLeft 1 4176) 1) fun nRow =>
  let Ti := P512G.get [] T (Bool.rec 8 i (Nat.ble i 7))
  let Ri := P512G.get [] R i
  al (fun j =>
    let s := Nat.add i j
    let m := P512G.get 0 Ti (Bool.rec s j (Nat.ble i 7))
    let n := P512G.get 0 Ri j
    chkX1 m64 m144 mRow nRow (Nat.succ s) m n) (List.range (Nat.sub 29 i))

private def chkZ6 (m64 m144 : ℕ) (k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ _ _ _ => true)
    (fun _ ih c4 c2 c1 c12 c10 c9 nc =>
      let lhs := Nat.add (Nat.mul 4 (Nat.land c4 m64))
        (Nat.add (Nat.mul 2 (Nat.land c2 m64))
        (Nat.add (Nat.land c1 m64)
        (Nat.add (Nat.mul 4 (Nat.land c12 m64))
        (Nat.add (Nat.mul 2 (Nat.land c10 m64)) (Nat.land c9 m64)))))
      Bool.rec (motive := fun _ => Bool) false
        (ih (Nat.shiftRight c4 64) (Nat.shiftRight c2 64) (Nat.shiftRight c1 64)
            (Nat.shiftRight c12 64) (Nat.shiftRight c10 64) (Nat.shiftRight c9 64) (Nat.shiftRight nc 144))
        (Nat.beq lhs (Nat.land nc m144))) k

private def chkX6 (m64 m144 mRow nRow : ℕ) (rem : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ _ _ _ => true)
    (fun r ih m4 m2 m1 m12 m10 m9 n =>
      fN2 (Nat.land m4 mRow) fun c4 =>
      fN2 (Nat.land m2 mRow) fun c2 =>
      fN2 (Nat.land m1 mRow) fun c1 =>
      fN2 (Nat.land m12 mRow) fun c12 =>
      fN2 (Nat.land m10 mRow) fun c10 =>
      fN2 (Nat.land m9 mRow) fun c9 =>
      fN2 (Nat.land n nRow) fun nc =>
      Bool.rec (motive := fun _ => Bool) false
        (ih (Nat.shiftRight m4 1856) (Nat.shiftRight m2 1856) (Nat.shiftRight m1 1856)
            (Nat.shiftRight m12 1856) (Nat.shiftRight m10 1856) (Nat.shiftRight m9 1856)
            (Nat.shiftRight n (Nat.mul 144 (Nat.succ r))))
        (chkZ6 m64 m144 (Nat.succ r) c4 c2 c1 c12 c10 c9 nc)) rem

def check14FarFast (T4_ T2_ T1_ T12_ T10_ T9_ R : T2) (i : ℕ) : Bool :=
  fN2 (Nat.sub (Nat.shiftLeft 1 64) 1) fun m64 =>
  fN2 (Nat.sub (Nat.shiftLeft 1 144) 1) fun m144 =>
  fN2 (Nat.sub (Nat.shiftLeft 1 1856) 1) fun mRow =>
  fN2 (Nat.sub (Nat.shiftLeft 1 4176) 1) fun nRow =>
  let idx := Bool.rec 8 i (Nat.ble i 7)
  let r4 := P512G.get [] T4_ idx
  let r2 := P512G.get [] T2_ idx
  let r1 := P512G.get [] T1_ idx
  let r12 := P512G.get [] T12_ idx
  let r10 := P512G.get [] T10_ idx
  let r9 := P512G.get [] T9_ idx
  let Ri := P512G.get [] R i
  al (fun j =>
    let s := Nat.add i j
    let col := Bool.rec s j (Nat.ble i 7)
    chkX6 m64 m144 mRow nRow (Nat.succ s)
      (P512G.get 0 r4 col) (P512G.get 0 r2 col) (P512G.get 0 r1 col)
      (P512G.get 0 r12 col) (P512G.get 0 r10 col) (P512G.get 0 r9 col)
      (P512G.get 0 Ri j)) (List.range (Nat.sub 29 i))

private theorem land_mask_pow (a k : ℕ) : Nat.land a (Nat.sub (Nat.shiftLeft 1 k) 1) = a % 2 ^ k := by
  change a &&& (1 <<< k - 1) = a % 2 ^ k
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

private theorem shr_eq_div (a k : ℕ) : Nat.shiftRight a k = a / 2 ^ k := Nat.shiftRight_eq_div_pow a k

private theorem div_mod_of_mod_pow {a b c d : ℕ} (h : b + c ≤ d) :
    (a % 2 ^ d) / 2 ^ b % 2 ^ c = a / 2 ^ b % 2 ^ c := by
  have hd : 2 ^ d = 2 ^ b * (2 ^ c * 2 ^ (d - b - c)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  conv_rhs => rw [← Nat.div_add_mod a (2 ^ d), hd, mul_assoc]
  rw [Nat.mul_add_div (by positivity), mul_assoc, Nat.mul_add_mod, ← hd]

private theorem tri_idx_succ' {r x z : ℕ} (hx : x < r) :
    (x + 1) * (r + 1) - (x + 1) * x / 2 + z = (r + 1) + (x * r - x * (x - 1) / 2 + z) := by
  cases x with
  | zero => simp
  | succ x =>
    have h1 : (x + 1 + 1) * (x + 1) / 2 = (x + 1) * x / 2 + (x + 1) := by
      have : (x + 1 + 1) * (x + 1) = (x + 1) * x + 2 * (x + 1) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
    have h2 : (x + 1) * x / 2 ≤ (x + 1) * r := by
      have : (x + 1) * x ≤ 2 * ((x + 1) * r) := by nlinarith
      omega
    have h3 : (x + 1 + 1) * (r + 1) = (r + 1) + (x + 1) * r + (x + 1) := by ring
    simp only [Nat.add_sub_cancel] at *
    omega

private theorem chkZ1_ok {k mc nc : ℕ}
    (h : chkZ1 (Nat.sub (Nat.shiftLeft 1 64) 1) (Nat.sub (Nat.shiftLeft 1 144) 1) k mc nc = true) :
    ∀ z < k, (mc / 2 ^ (64 * z)) % 2 ^ 64 = (nc / 2 ^ (144 * z)) % 2 ^ 144 := by
  induction k generalizing mc nc with
  | zero => intro z hz; omega
  | succ k ih =>
    have h1 : chkZ1 (Nat.sub (Nat.shiftLeft 1 64) 1) (Nat.sub (Nat.shiftLeft 1 144) 1) (k + 1) mc nc =
        Bool.rec (motive := fun _ => Bool) false
          (chkZ1 (Nat.sub (Nat.shiftLeft 1 64) 1) (Nat.sub (Nat.shiftLeft 1 144) 1) k (Nat.shiftRight mc 64) (Nat.shiftRight nc 144))
          (Nat.beq (Nat.land mc (Nat.sub (Nat.shiftLeft 1 64) 1)) (Nat.land nc (Nat.sub (Nat.shiftLeft 1 144) 1))) := rfl
    rw [h1, bool_rec_beq] at h
    split_ifs at h with heq
    rw [land_mask_pow, land_mask_pow] at heq
    intro z hz
    cases z with
    | zero => simpa using heq
    | succ z =>
      have hih := ih h z (by omega)
      rw [shr_eq_div, shr_eq_div, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add] at hih
      simpa [Nat.mul_succ, Nat.add_comm] using hih

private theorem chkX1_ok {rem m n : ℕ} (hrem : rem ≤ 29)
    (h : chkX1 (Nat.sub (Nat.shiftLeft 1 64) 1) (Nat.sub (Nat.shiftLeft 1 144) 1)
               (Nat.sub (Nat.shiftLeft 1 1856) 1) (Nat.sub (Nat.shiftLeft 1 4176) 1) rem m n = true) :
    ∀ x z, x + z < rem →
      (m / P64 ^ (29 * x + z)) % P64 = (n >>> (144 * (x * rem - x * (x - 1) / 2 + z))) % B7 := by
  have hP64 : P64 = 2 ^ 64 := rfl
  have hB7 : B7 = 2 ^ 144 := rfl
  induction rem generalizing m n with
  | zero => intro x z hxz; omega
  | succ r ih =>
    have h1 : chkX1 (Nat.sub (Nat.shiftLeft 1 64) 1) (Nat.sub (Nat.shiftLeft 1 144) 1)
               (Nat.sub (Nat.shiftLeft 1 1856) 1) (Nat.sub (Nat.shiftLeft 1 4176) 1) (r + 1) m n =
        fN2 (Nat.land m (Nat.sub (Nat.shiftLeft 1 1856) 1)) fun mc =>
        fN2 (Nat.land n (Nat.sub (Nat.shiftLeft 1 4176) 1)) fun nc =>
        Bool.rec (motive := fun _ => Bool) false
          (chkX1 (Nat.sub (Nat.shiftLeft 1 64) 1) (Nat.sub (Nat.shiftLeft 1 144) 1)
                 (Nat.sub (Nat.shiftLeft 1 1856) 1) (Nat.sub (Nat.shiftLeft 1 4176) 1) r
                 (Nat.shiftRight m 1856) (Nat.shiftRight n (Nat.mul 144 (Nat.succ r))))
          (chkZ1 (Nat.sub (Nat.shiftLeft 1 64) 1) (Nat.sub (Nat.shiftLeft 1 144) 1) (Nat.succ r) mc nc) := rfl
    rw [h1, fN2_eq, fN2_eq, bool_rec_eq] at h
    split_ifs at h with hz
    intro x z hxz
    cases x with
    | zero =>
      have h0 := chkZ1_ok hz z (by omega)
      rw [land_mask_pow, land_mask_pow] at h0
      rw [div_mod_of_mod_pow (by omega : 64 * z + 64 ≤ 1856),
          div_mod_of_mod_pow (by omega : 144 * z + 144 ≤ 4176)] at h0
      rw [hP64, hB7, ← pow_mul, Nat.shiftRight_eq_div_pow]
      simpa using h0
    | succ x =>
      have hih := ih (by omega) h x z (by omega)
      rw [shr_eq_div, shr_eq_div, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
          Nat.div_div_eq_div_mul, hP64, ← pow_mul, ← pow_add, ← pow_add] at hih
      rw [hP64, ← pow_mul, Nat.shiftRight_eq_div_pow, Nat.add_sub_cancel, tri_idx_succ' (by omega : x < r)]
      have he1 : 1856 + 64 * (29 * x + z) = 64 * (29 * (x + 1) + z) := by ring
      have he2 : Nat.mul 144 (Nat.succ r) + 144 * (x * r - x * (x - 1) / 2 + z) =
                 144 * (r + 1 + (x * r - x * (x - 1) / 2 + z)) := by simp only [Nat.mul_eq, Nat.succ_eq_add_one]; ring
      rw [he1, he2] at hih
      exact hih

theorem check14_of_oppFast {T R : T2} {i : ℕ} (hi : i ≤ 8)
    (h : check14OppFast T R i = true) :
    check14 (rd 8 P64 T) R i = true := by
  unfold check14OppFast at h
  rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq] at h
  unfold check14
  refine al_of_forall fun j hj => ?_
  have hj' : j < 29 - i := List.mem_range.mp hj
  have hr := al_ok h j hj
  dsimp only at hr ⊢
  refine al_of_forall fun t ht => ?_
  have htx : t.1 + t.2 ≤ i + j := ix_mem.mp ht
  have hok := chkX1_ok (by simp only [Nat.add_eq]; omega : Nat.succ (Nat.add i j) ≤ 29) hr t.1 t.2 (by simp only [Nat.add_eq]; omega)
  refine Nat.beq_eq.mpr ?_
  unfold rd unpack13
  rw [bool_rec_ble, bool_rec_ble] at hok
  have hi7 : (i ≤ 7) ↔ (i < 8) := by omega
  simp only [hi7, Nat.add_eq] at hok ⊢
  split_ifs at hok ⊢ <;> exact hok

private theorem chkZ6_ok {k c4 c2 c1 c12 c10 c9 nc : ℕ}
    (h : chkZ6 (Nat.sub (Nat.shiftLeft 1 64) 1) (Nat.sub (Nat.shiftLeft 1 144) 1) k c4 c2 c1 c12 c10 c9 nc = true) :
    ∀ z < k,
      4 * ((c4 / 2 ^ (64 * z)) % 2 ^ 64) +
      (2 * ((c2 / 2 ^ (64 * z)) % 2 ^ 64) +
      (((c1 / 2 ^ (64 * z)) % 2 ^ 64) +
      (4 * ((c12 / 2 ^ (64 * z)) % 2 ^ 64) +
      (2 * ((c10 / 2 ^ (64 * z)) % 2 ^ 64) + ((c9 / 2 ^ (64 * z)) % 2 ^ 64))))) =
      (nc / 2 ^ (144 * z)) % 2 ^ 144 := by
  induction k generalizing c4 c2 c1 c12 c10 c9 nc with
  | zero => intro z hz; omega
  | succ k ih =>
    have h1 : chkZ6 (Nat.sub (Nat.shiftLeft 1 64) 1) (Nat.sub (Nat.shiftLeft 1 144) 1) (k + 1) c4 c2 c1 c12 c10 c9 nc =
        Bool.rec (motive := fun _ => Bool) false
          (chkZ6 (Nat.sub (Nat.shiftLeft 1 64) 1) (Nat.sub (Nat.shiftLeft 1 144) 1) k
            (Nat.shiftRight c4 64) (Nat.shiftRight c2 64) (Nat.shiftRight c1 64)
            (Nat.shiftRight c12 64) (Nat.shiftRight c10 64) (Nat.shiftRight c9 64) (Nat.shiftRight nc 144))
          (Nat.beq
            (Nat.add (Nat.mul 4 (Nat.land c4 (Nat.sub (Nat.shiftLeft 1 64) 1)))
              (Nat.add (Nat.mul 2 (Nat.land c2 (Nat.sub (Nat.shiftLeft 1 64) 1)))
              (Nat.add (Nat.land c1 (Nat.sub (Nat.shiftLeft 1 64) 1))
              (Nat.add (Nat.mul 4 (Nat.land c12 (Nat.sub (Nat.shiftLeft 1 64) 1)))
              (Nat.add (Nat.mul 2 (Nat.land c10 (Nat.sub (Nat.shiftLeft 1 64) 1))) (Nat.land c9 (Nat.sub (Nat.shiftLeft 1 64) 1)))))))
            (Nat.land nc (Nat.sub (Nat.shiftLeft 1 144) 1))) := rfl
    rw [h1, bool_rec_beq] at h
    split_ifs at h with heq
    simp only [land_mask_pow, Nat.add_eq, Nat.mul_eq] at heq
    intro z hz
    cases z with
    | zero => simpa using heq
    | succ z =>
      have hih := ih h z (by omega)
      simp only [shr_eq_div, Nat.div_div_eq_div_mul, ← pow_add] at hih
      simpa [Nat.mul_succ, Nat.add_comm] using hih

private theorem chkX6_ok {rem m4 m2 m1 m12 m10 m9 n : ℕ} (hrem : rem ≤ 29)
    (h : chkX6 (Nat.sub (Nat.shiftLeft 1 64) 1) (Nat.sub (Nat.shiftLeft 1 144) 1)
               (Nat.sub (Nat.shiftLeft 1 1856) 1) (Nat.sub (Nat.shiftLeft 1 4176) 1) rem m4 m2 m1 m12 m10 m9 n = true) :
    ∀ x z, x + z < rem →
      4 * ((m4 / P64 ^ (29 * x + z)) % P64) +
      (2 * ((m2 / P64 ^ (29 * x + z)) % P64) +
      (((m1 / P64 ^ (29 * x + z)) % P64) +
      (4 * ((m12 / P64 ^ (29 * x + z)) % P64) +
      (2 * ((m10 / P64 ^ (29 * x + z)) % P64) + ((m9 / P64 ^ (29 * x + z)) % P64))))) =
      (n >>> (144 * (x * rem - x * (x - 1) / 2 + z))) % B7 := by
  have hP64 : P64 = 2 ^ 64 := rfl
  have hB7 : B7 = 2 ^ 144 := rfl
  induction rem generalizing m4 m2 m1 m12 m10 m9 n with
  | zero => intro x z hxz; omega
  | succ r ih =>
    have h1 : chkX6 (Nat.sub (Nat.shiftLeft 1 64) 1) (Nat.sub (Nat.shiftLeft 1 144) 1)
               (Nat.sub (Nat.shiftLeft 1 1856) 1) (Nat.sub (Nat.shiftLeft 1 4176) 1) (r + 1) m4 m2 m1 m12 m10 m9 n =
        fN2 (Nat.land m4 (Nat.sub (Nat.shiftLeft 1 1856) 1)) fun c4 =>
        fN2 (Nat.land m2 (Nat.sub (Nat.shiftLeft 1 1856) 1)) fun c2 =>
        fN2 (Nat.land m1 (Nat.sub (Nat.shiftLeft 1 1856) 1)) fun c1 =>
        fN2 (Nat.land m12 (Nat.sub (Nat.shiftLeft 1 1856) 1)) fun c12 =>
        fN2 (Nat.land m10 (Nat.sub (Nat.shiftLeft 1 1856) 1)) fun c10 =>
        fN2 (Nat.land m9 (Nat.sub (Nat.shiftLeft 1 1856) 1)) fun c9 =>
        fN2 (Nat.land n (Nat.sub (Nat.shiftLeft 1 4176) 1)) fun nc =>
        Bool.rec (motive := fun _ => Bool) false
          (chkX6 (Nat.sub (Nat.shiftLeft 1 64) 1) (Nat.sub (Nat.shiftLeft 1 144) 1)
                 (Nat.sub (Nat.shiftLeft 1 1856) 1) (Nat.sub (Nat.shiftLeft 1 4176) 1) r
                 (Nat.shiftRight m4 1856) (Nat.shiftRight m2 1856) (Nat.shiftRight m1 1856)
                 (Nat.shiftRight m12 1856) (Nat.shiftRight m10 1856) (Nat.shiftRight m9 1856)
                 (Nat.shiftRight n (Nat.mul 144 (Nat.succ r))))
          (chkZ6 (Nat.sub (Nat.shiftLeft 1 64) 1) (Nat.sub (Nat.shiftLeft 1 144) 1) (Nat.succ r) c4 c2 c1 c12 c10 c9 nc) := rfl
    rw [h1, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, fN2_eq, bool_rec_eq] at h
    split_ifs at h with hz
    intro x z hxz
    cases x with
    | zero =>
      have h0 := chkZ6_ok hz z (by omega)
      simp only [land_mask_pow] at h0
      rw [div_mod_of_mod_pow (by omega : 64 * z + 64 ≤ 1856),
          div_mod_of_mod_pow (by omega : 64 * z + 64 ≤ 1856),
          div_mod_of_mod_pow (by omega : 64 * z + 64 ≤ 1856),
          div_mod_of_mod_pow (by omega : 64 * z + 64 ≤ 1856),
          div_mod_of_mod_pow (by omega : 64 * z + 64 ≤ 1856),
          div_mod_of_mod_pow (by omega : 64 * z + 64 ≤ 1856),
          div_mod_of_mod_pow (by omega : 144 * z + 144 ≤ 4176)] at h0
      rw [hP64, hB7, ← pow_mul, Nat.shiftRight_eq_div_pow]
      simpa using h0
    | succ x =>
      have hih := ih (by omega) h x z (by omega)
      simp only [shr_eq_div, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, hP64, ← pow_mul, ← pow_add] at hih
      rw [hP64, ← pow_mul, Nat.shiftRight_eq_div_pow, Nat.add_sub_cancel, tri_idx_succ' (by omega : x < r)]
      have he1 : 1856 + 64 * (29 * x + z) = 64 * (29 * (x + 1) + z) := by ring
      have he2 : Nat.mul 144 (Nat.succ r) + 144 * (x * r - x * (x - 1) / 2 + z) =
                 144 * (r + 1 + (x * r - x * (x - 1) / 2 + z)) := by simp only [Nat.mul_eq, Nat.succ_eq_add_one]; ring
      rw [he1, he2] at hih
      exact hih

theorem check14_of_farFast {T : ℕ → T2} {R : T2} {i : ℕ} (hi : i ≤ 8)
    (h : check14FarFast (T 4) (T 2) (T 1) (T 12) (T 10) (T 9) R i = true) :
    check14 (farNat14 T) R i = true := by
  unfold check14FarFast at h
  rw [fN2_eq, fN2_eq, fN2_eq, fN2_eq] at h
  unfold check14
  refine al_of_forall fun j hj => ?_
  have hj' : j < 29 - i := List.mem_range.mp hj
  have hr := al_ok h j hj
  dsimp only at hr ⊢
  refine al_of_forall fun t ht => ?_
  have htx : t.1 + t.2 ≤ i + j := ix_mem.mp ht
  have hok := chkX6_ok (by simp only [Nat.add_eq]; omega : Nat.succ (Nat.add i j) ≤ 29) hr t.1 t.2 (by simp only [Nat.add_eq]; omega)
  refine Nat.beq_eq.mpr ?_
  unfold farNat14 rd unpack13
  dsimp only
  rw [bool_rec_ble, bool_rec_ble] at hok
  have hi7 : (i ≤ 7) ↔ (i < 8) := by omega
  simp only [hi7, Nat.add_eq] at hok ⊢
  split_ifs at hok ⊢ <;> exact hok

end
end FastCheck14

clit sw8 := wY 1024 1058
clit ss8 := gnSPairComp sw8 8 0 DRaw DSynth
theorem wt8_eq14 : sw8 = wY 1024 1058 := by decide +kernel
clit sw4 := wX 4 1229 1024
clit ss4 := gnSPairComp sw4 4 1 DRaw DSynth
theorem wt4_eq14 : sw4 = wX 4 1229 1024 := by decide +kernel
clit sw2 := wX 2 1229 1024
clit ss2 := gnSPairComp sw2 2 2 DRaw DSynth
theorem wt2_eq14 : sw2 = wX 2 1229 1024 := by decide +kernel
clit sw1 := wX 1 1229 1024
clit ss1 := gnSPairComp sw1 1 3 DRaw DSynth
theorem wt1_eq14 : sw1 = wX 1 1229 1024 := by decide +kernel
clit sw12 := wX 12 1229 1024
clit ss12 := gnSPairComp sw12 12 0 DRaw DSynth
theorem wt12_eq14 : sw12 = wX 12 1229 1024 := by decide +kernel
clit sw10 := wX 10 1229 1024
clit ss10 := gnSPairComp sw10 10 0 DRaw DSynth
theorem wt10_eq14 : sw10 = wX 10 1229 1024 := by decide +kernel
clit sw9 := wX 9 1229 1024
clit ss9 := gnSPairComp sw9 9 0 DRaw DSynth
theorem wt9_eq14 : sw9 = wX 9 1229 1024 := by decide +kernel

def book14 : ℕ → T2
  | 8 => ss8
  | 4 => ss4
  | 2 => ss2
  | 1 => ss1
  | 12 => ss12
  | 10 => ss10
  | 9 => ss9
  | _ => []

private theorem farCheck14_all :
    al (fun i => check14FarFast ss4 ss2 ss1 ss12 ss10 ss9 Split.S14r i) (List.range 9) = true := by
  decide +kernel

theorem farCheck14 (i : ℕ) (hi : i ≤ 8) : check14 (farNat14 book14) Split.S14r i = true :=
  check14_of_farFast (T := book14) hi (al_ok farCheck14_all i (List.mem_range.mpr (by omega)))

private theorem oppCheck14_all :
    al (fun i => check14OppFast ss8 Split.S8r i) (List.range 9) = true := by
  decide +kernel

theorem oppCheck14 (i : ℕ) (hi : i ≤ 8) : check14 (rd 8 P64 (book14 8)) Split.S8r i = true :=
  check14_of_oppFast hi (al_ok oppCheck14_all i (List.mem_range.mpr (by omega)))

theorem raw8 : chS 8 29 28 512 Split.big P64 Q40 sw8 8 0 DRaw ss8 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem syn8 : chS 8 29 28 512 Split.big P64 Q40 sw8 8 0 DSynth ss8 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem raw4 : chS 8 29 28 512 Split.big P64 Q40 sw4 4 1 DRaw ss4 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem syn4 : chS 8 29 28 512 Split.big P64 Q40 sw4 4 1 DSynth ss4 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem raw2 : chS 8 29 28 512 Split.big P64 Q40 sw2 2 2 DRaw ss2 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem syn2 : chS 8 29 28 512 Split.big P64 Q40 sw2 2 2 DSynth ss2 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem raw1 : chS 8 29 28 512 Split.big P64 Q40 sw1 1 3 DRaw ss1 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem syn1 : chS 8 29 28 512 Split.big P64 Q40 sw1 1 3 DSynth ss1 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem raw12 : chS 8 29 28 512 Split.big P64 Q40 sw12 12 0 DRaw ss12 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem syn12 : chS 8 29 28 512 Split.big P64 Q40 sw12 12 0 DSynth ss12 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem raw10 : chS 8 29 28 512 Split.big P64 Q40 sw10 10 0 DRaw ss10 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem syn10 : chS 8 29 28 512 Split.big P64 Q40 sw10 10 0 DSynth ss10 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem raw9 : chS 8 29 28 512 Split.big P64 Q40 sw9 9 0 DRaw ss9 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem syn9 : chS 8 29 28 512 Split.big P64 Q40 sw9 9 0 DSynth ss9 = true :=
  chS_of_fast (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem grid14 : Grid13 book14 where
  far s e h0 h8 := by
    rcases rA_cs e h0 h8 with h|h|h|h|h|h <;> rw [h]
    · refine ⟨1, by decide +kernel, ?_⟩
      change chS 8 29 28 512 Split.big P64 Q40 (wX 4 1229 1024) 4 1 (data13 s) ss4 = true
      rw [← wt4_eq14]
      cases s
      · exact raw4
      · exact syn4
    · refine ⟨2, by decide +kernel, ?_⟩
      change chS 8 29 28 512 Split.big P64 Q40 (wX 2 1229 1024) 2 2 (data13 s) ss2 = true
      rw [← wt2_eq14]
      cases s
      · exact raw2
      · exact syn2
    · refine ⟨3, by decide +kernel, ?_⟩
      change chS 8 29 28 512 Split.big P64 Q40 (wX 1 1229 1024) 1 3 (data13 s) ss1 = true
      rw [← wt1_eq14]
      cases s
      · exact raw1
      · exact syn1
    · refine ⟨0, by decide +kernel, ?_⟩
      change chS 8 29 28 512 Split.big P64 Q40 (wX 12 1229 1024) 12 0 (data13 s) ss12 = true
      rw [← wt12_eq14]
      cases s
      · exact raw12
      · exact syn12
    · refine ⟨0, by decide +kernel, ?_⟩
      change chS 8 29 28 512 Split.big P64 Q40 (wX 10 1229 1024) 10 0 (data13 s) ss10 = true
      rw [← wt10_eq14]
      cases s
      · exact raw10
      · exact syn10
    · refine ⟨0, by decide +kernel, ?_⟩
      change chS 8 29 28 512 Split.big P64 Q40 (wX 9 1229 1024) 9 0 (data13 s) ss9 = true
      rw [← wt9_eq14]
      cases s
      · exact raw9
      · exact syn9
  near s := by
    rw [← wt8_eq14]
    cases s
    · exact raw8
    · exact syn8
  total := total14 farCheck14
  opp := opp14 oppCheck14

theorem squares14 : Squares13 := squares13 grid14

open Row Window
open Loss (units)
noncomputable section
theorem checkedU14 {q : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (h : Continuation14 q)
    (p : Fin q → Own1 16) (t u : Own1 16)
    (hg : t.1.val % 2 = u.1.val % 2 ∧ t.2 = u.2) (ne : t ≠ u) :
    future (U := 16) layout16 rfl false p t u ≤ (hand q (selected q 0)).X.U
      (s1A p t) (s1A p u) ((c1G p t).card - s1A p t - s1A p u) (s1H p t) :=
  checkedU13 lo hi grid14 (tail14 lo hi h) p t u hg ne

theorem raw16_14 {q : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (h : Continuation14 q)
    (four : Four13 q (hand q (selected q 0)).X) :
    PairLe (owners 0) q (units 320 (source7 0 q).raw) :=
  raw16_13 lo hi squares14 (tail14 lo hi h) four

def Remaining14 : Prop :=
  ∀ i, ∀ hi : i < 3, ∀ j, ∀ hj : j < 28,
    let U := owners i
    let s := source7 i (j+1)
    marginal U (j+1) 1 ≤ units 200 s.mean ∧ marginal U (j+1) 2 ≤ units 232 s.sec ∧
    Marginal.Bins (coverage (U := U) (q := j+1)) s.bins (Marginal.uniform _) ∧
    (∀ lo : 2 ≤ j+1, if i = 0 then Continuation14 (j+1) ∧ Four13 (j+1) (hand (j+1) (selected (j+1) 0)).X
      else suffixOK (j+1) i lo hj hi) ∧
    Counts s.fork (forkShare : Cost U (j+1)) ∧
    Counts s.next2 (earlyShare : Cost U (j+1)) ∧
    Counts s.next3 (lateShare : Cost U (j+1))

theorem gates14 (h : Remaining14) : Gates := by
  apply gates13 grid14
  intro i hi j hj
  obtain ⟨m,v,b,s,f,e,t⟩ := h i hi j hj
  refine ⟨m,v,b,fun lo => ?_,f,e,t⟩
  have a := s lo
  by_cases eq : i = 0
  · rw [if_pos eq] at a ⊢
    exact ⟨tail14 lo hj a.1,a.2⟩
  · rwa [if_neg eq] at a ⊢
end
end Pair54.Local11

set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Pair54.Local11
open P512S Finset Row
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_nonneg umean_congr)
noncomputable section
attribute [local instance 10] Classical.propDecidable
variable {U q : ℕ}

abbrev EndSlot := Slot 14

def entry14 (z : EndSlot) (d : ℕ) := (Row.last.getD z.2.val []).getD d 0
def supplies (x y : EndSlot) (d : ℕ) :=
  let f := fun z : EndSlot => entry14 z d
  let agr := ShrincsGolfCandidate.CodeW.agr 2
  (agr d x.1.val y.1.val ∧ (¬agr (d+1) x.1.val y.1.val ∨ f x ≤ f y)) ∨
    (d = 2 ∧ entry14 x 2 = 0 ∧ agr 1 x.1.val y.1.val ∧ entry14 y 1 = 12)

def finalShare (M : Finset (Fin q)) (b : Fin q → EndSlot) :=
  umean EndSlot fun a => if ∀ d < 3, ∃ i ∈ M, supplies a (b i) d then (1 : ℚ) else 0

theorem indEq {p q : Prop} {dp : Decidable p} {dq : Decidable q} (h : p ↔ q) :
    @ite ℚ p dp 1 0 = @ite ℚ q dq 1 0 := by split_ifs <;> simp_all

theorem finalDep (M : Finset (Fin q)) : Dep M (finalShare M) := by
  intro b c h
  apply umean_congr
  intro a
  apply indEq
  refine forall_congr' fun d => forall_congr' fun _ => exists_congr fun i => ?_
  by_cases e : i ∈ M
  · rw [h i e]
  · simp [e]

theorem finalEq (v : Visitors U q) (x : ShrincsGolfCandidate.CodeW.Pth U) (s : Bool)
    (b : Fin q → EndSlot) {M : Finset (Fin q)}
    (tag : ∀ i, Row.own (v i) 14 = Row.own x 14 ↔ i ∈ M) :
    Row.frac s v x 14 b = finalShare M b := by
  apply umean_congr
  intro a
  apply indEq
  have hh : ∀ i d, help s x (v i) 14 a (b i) d ↔ supplies a (b i) d := by
    intro i d
    unfold help leaf digit book supplies entry14
    simp only [show (14 : Fin 15).val = 14 by rfl, Nat.lt_irrefl, if_false, true_and,
      show ¬(14 : ℕ) = 0 by decide, show ¬(14 : ℕ) = 1 by decide, show ¬(14 : ℕ) < 2 by decide, ShrincsGolfCandidate.CodeW.roundL]
  unfold direct
  simp only [show (14 : Fin 15).val = 14 by rfl,Nat.lt_irrefl,false_implies,true_and,if_false,
    false_and,or_false,hh,tag]

def EndMoments14 (q : ℕ) : Prop :=
  ∀ M : Finset (Fin q),
    umean (Fin q → EndSlot) (finalShare M) ≤ cap14 Window.coeff1 M.card ∧
    umean (Fin q → EndSlot) (fun b => finalShare M b * finalShare M b) ≤ cap14 Window.coeff2 M.card

theorem terminalBound14 (mom : EndMoments14 q) (v : Visitors U q) (x y : ShrincsGolfCandidate.CodeW.Pth U)
    (p : Fin q → Owner) (t u : Owner)
    (hx : ∀ i, Row.own (v i) 14 = Row.own x 14 ↔ i ∈ clA p t)
    (hy : ∀ i, Row.own (v i) 14 = Row.own y 14 ↔ i ∈ clA p u) :
    exactLaw v x y 14 ≤ last14 p t u := by
  unfold exactLaw Row.joint
  simp only [fun b => finalEq v x (lane x) b hx,fun b => finalEq v y (lane y) b hy]
  by_cases e : t = u
  · subst u
    rw [last14,if_pos rfl]
    exact (mom _).2
  rw [diff14 p e]
  refine le_trans (indep (finalDep _) (finalDep _) (P512L.dA p e)).le ?_
  refine mul_le_mul (mom _).1 (mom _).1 ?_ ?_
  · exact umean_nonneg fun b => umean_nonneg fun a => by split <;> norm_num
  · unfold cap14; positivity

end
end Pair54.Local11
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
namespace Pair54.Local11.End15
open P512L hiding HH S1 S2 SH SS TT TbOk U0 U0_le U1 U1_le U2 U2_le cA cH cL cL_eq cL_real cS ckT cka cnt_A cnt_H cnt_S covLast_iff dg dg_spec eA_eq eH_eq eS_eq gt lastP lastP_diff lastP_same lawC lst lst_dig lst_leaf mean_far mean_n mean_sib mean_sq meetL meet_iff nQ nQ_c0 nQ_full nQ_row nQ_sum nU nU_far nU_sib nU_z np np_ok num28 num_ok ownT_child owner_lt pb pt pts r1 r1_eq r1_nn r2 sA_ok sH_ok sS_ok sT sum_if t1 t2 t3 tN tNQ tN_U u0 u0_le u1 u1_le u2 u2_le u_sib w14 NP SigL cnt eA eH eS ex3 lu lv mean3 mean_all mean_ind mean_prod mean_two npC numC num_ck
open P512S hiding Bd G_eq K1OK KDOK LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau cross d0_step dig dig_le expand frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc frc_dep gG gU gU_dep gU_le gU_nonneg gt_eq instNonemptyWd instTape k1_of_kd k1_sum law8 lawC_spec law_ok load mean_prod mean_two mom mom_split mom_succ nQ okS one own_leaf own_sum pairRound pb_eq pbn pr pr_K1 pr_KD pr_dep pr_eq pr_nonneg pr_pair pre pre_nonneg round_law rounds_ok run_sound sT_le same scQ scQ_ok scr sliceR_sound step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
open PWS
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_congr umean_mul_left umean_mul_right umean_sum)
open Finset
open PWL (SigL cnt mean_all mean3)
variable {I : Type} [Fintype I] [DecidableEq I]
def dg (k : Fin 255) (d : ℕ) := (Row.last.getD k.val []).getD d 0
theorem dg_spec (k : Fin 255) : dg k 0 ≤ 9 ∧ dg k 1 ≤ 12 ∧ dg k 2 ≤ 17 ∧ dg k 0 + dg k 1 + dg k 2 = 17 := by
  revert k; unfold dg; decide +kernel

/-- Words with digits below `a`, `b`, `c`. -/
def nQ (a b c : ℕ) : ℕ := ∑ k : Fin 255, if dg k 0 < a ∧ dg k 1 < b ∧ dg k 2 < c then 1 else 0

/-- Largest level-0 digit plus one that `y` gives to targets at leaf `l`; same for level 1 and the guard. -/
def u0 (l : Fin 4) (y : SigL) : ℕ := if l.val / 2 = y.1.val / 2 then dg y.2 0 + 1 else 10
def u1 (l : Fin 4) (y : SigL) : ℕ := if l = y.1 then dg y.2 1 + 1 else if l.val / 2 = y.1.val / 2 then 13 else 0
def u2 (l : Fin 4) (y : SigL) : ℕ := if l = y.1 then dg y.2 2 + 1 else if l.val / 2 = y.1.val / 2 ∧ dg y.2 1 = 12 then 1 else 0
/-- The three maxima over the signatures `M`. -/
def U0 (M : Finset I) (h : I → SigL) (l : Fin 4) : ℕ := M.sup fun i => u0 l (h i)
def U1 (M : Finset I) (h : I → SigL) (l : Fin 4) : ℕ := M.sup fun i => u1 l (h i)
def U2 (M : Finset I) (h : I → SigL) (l : Fin 4) : ℕ := M.sup fun i => u2 l (h i)
/-- Covered words at leaf `l`. -/
def nU (M : Finset I) (h : I → SigL) (l : Fin 4) : ℕ := nQ (U0 M h l) (U1 M h l) (U2 M h l)

theorem u0_le (l y) : u0 l y ≤ 10 := by unfold u0; have := dg_spec y.2; split_ifs <;> omega
theorem u1_le (l y) : u1 l y ≤ 13 := by unfold u1; have := dg_spec y.2; split_ifs <;> omega
theorem u2_le (l y) : u2 l y ≤ 20 := by unfold u2; have := dg_spec y.2; split_ifs <;> omega
theorem nQ_c0 (a b : ℕ) : nQ a b 0 = 0 := by unfold nQ; simp
theorem nQ_full : nQ 10 13 20 = 255 := by
  unfold nQ; rw [sum_congr rfl fun k _ => if_pos (by have := dg_spec k; omega)]; simp

/-- Sum over the words of a condition that says: digits below `a`, `b`, `c`, if `G`. -/
theorem sum_if {G : Prop} [Decidable G] {a b c : ℕ} {Q : Fin 255 → Prop} [DecidablePred Q] (h : ∀ k, Q k ↔ G ∧ dg k 0 < a ∧ dg k 1 < b ∧ dg k 2 < c) :
    (∑ k, if Q k then 1 else 0) = if G then nQ a b c else 0 := by
  simp only [h]; by_cases g : G <;> simp [g, nQ]

/-- Signatures with all three coordinates at most `(a, b, c)`. -/
def cA (a b c : ℕ) : ℕ := nQ a b c + (if 13 ≤ b then nQ a (if c = 0 then 12 else 13) 20 else 0) + if 10 ≤ a then 510 else 0
theorem cnt_A (l : Fin 4) (a b c : ℕ) : cnt (fun y => u0 l y ≤ a ∧ u1 l y ≤ b ∧ u2 l y ≤ c) = cA a b c := by
  have own : ∀ l : Fin 4, (∑ k, if u0 l (l, k) ≤ a ∧ u1 l (l, k) ≤ b ∧ u2 l (l, k) ≤ c then 1 else 0) = nQ a b c := fun l =>
    (sum_if (G := True) (a := a) (b := b) (c := c) fun k => by simp [u0, u1, u2]).trans (if_pos trivial)
  have sib : ∀ l m : Fin 4, l ≠ m → l.val / 2 = m.val / 2 → (∑ k, if u0 l (m, k) ≤ a ∧ u1 l (m, k) ≤ b ∧ u2 l (m, k) ≤ c then 1 else 0) =
      if 13 ≤ b then nQ a (if c = 0 then 12 else 13) 20 else 0 := fun l m h1 h2 => sum_if fun k => by
    have := dg_spec k
    simp only [u0, u1, u2, h1, h2, if_true, if_false, true_and]
    split_ifs <;> omega
  have far : ∀ l m : Fin 4, l.val / 2 ≠ m.val / 2 → (∑ k, if u0 l (m, k) ≤ a ∧ u1 l (m, k) ≤ b ∧ u2 l (m, k) ≤ c then 1 else 0) = if 10 ≤ a then 255 else 0 := fun l m h2 => by
    have h1 : l ≠ m := fun h => h2 (by rw [h])
    simp only [u0, u1, u2, h1, h2, if_false, false_and, Nat.zero_le, and_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    split_ifs <;> rfl
  unfold PWL.cnt cA
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hl with rfl | rfl | rfl | rfl
  · rw [own, sib 0 1 (by decide) (by decide), far 0 2 (by decide), far 0 3 (by decide)]; split_ifs <;> omega
  · rw [own, sib 1 0 (by decide) (by decide), far 1 2 (by decide), far 1 3 (by decide)]; split_ifs <;> omega
  · rw [own, sib 2 3 (by decide) (by decide), far 2 0 (by decide), far 2 1 (by decide)]; split_ifs <;> omega
  · rw [own, sib 3 2 (by decide) (by decide), far 3 0 (by decide), far 3 1 (by decide)]; split_ifs <;> omega

/-- Two sibling leaves. -/
def cS (a c d : ℕ) : ℕ := nQ a (if d = 0 then 12 else 13) c + nQ a (if c = 0 then 12 else 13) d + if 10 ≤ a then 510 else 0
theorem cnt_S (l : Fin 4) (a c d : ℕ) : cnt (fun y => u0 l y ≤ a ∧ u2 l y ≤ c ∧ u2 (sb l) y ≤ d) = cS a c d := by
  have own : ∀ l m : Fin 4, l ≠ m → m.val / 2 = l.val / 2 → ∀ c d, (∑ k, if u0 l (l, k) ≤ a ∧ u2 l (l, k) ≤ c ∧ u2 m (l, k) ≤ d then 1 else 0) = nQ a (if d = 0 then 12 else 13) c :=
    fun l m h1 h2 c d => (sum_if (G := True) (a := a) (b := if d = 0 then 12 else 13) (c := c) fun k => by
      have := dg_spec k
      simp only [u0, u2, h1.symm, h2, if_true, if_false, true_and]
      split_ifs <;> omega).trans (if_pos trivial)
  have sib : ∀ l m : Fin 4, l ≠ m → l.val / 2 = m.val / 2 → (∑ k, if u0 l (m, k) ≤ a ∧ u2 l (m, k) ≤ c ∧ u2 m (m, k) ≤ d then 1 else 0) = nQ a (if c = 0 then 12 else 13) d :=
    fun l m h1 h2 => by
      rw [← own m l h1.symm h2 d c]
      refine sum_congr rfl fun k _ => ?_
      have : u0 l (m, k) = u0 m (m, k) := by simp [u0, h2]
      rw [this]; simp only [and_comm (a := u2 l (m, k) ≤ c)]
  have far : ∀ l m n : Fin 4, l.val / 2 ≠ n.val / 2 → m.val / 2 ≠ n.val / 2 → (∑ k, if u0 l (n, k) ≤ a ∧ u2 l (n, k) ≤ c ∧ u2 m (n, k) ≤ d then 1 else 0) = if 10 ≤ a then 255 else 0 :=
    fun l m n h2 h3 => by
      have h1 : l ≠ n := fun h => h2 (by rw [h])
      have h4 : m ≠ n := fun h => h3 (by rw [h])
      simp only [u0, u2, h1, h2, h3, h4, if_false, false_and, Nat.zero_le, and_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      split_ifs <;> rfl
  unfold PWL.cnt cS
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hl with rfl | rfl | rfl | rfl
  · rw [show sb 0 = 1 from rfl, own 0 1 (by decide) (by decide), sib 0 1 (by decide) (by decide), far 0 1 2 (by decide) (by decide), far 0 1 3 (by decide) (by decide)]; split_ifs <;> omega
  · rw [show sb 1 = 0 from rfl, own 1 0 (by decide) (by decide), sib 1 0 (by decide) (by decide), far 1 0 2 (by decide) (by decide), far 1 0 3 (by decide) (by decide)]; split_ifs <;> omega
  · rw [show sb 2 = 3 from rfl, own 2 3 (by decide) (by decide), sib 2 3 (by decide) (by decide), far 2 3 0 (by decide) (by decide), far 2 3 1 (by decide) (by decide)]; split_ifs <;> omega
  · rw [show sb 3 = 2 from rfl, own 3 2 (by decide) (by decide), sib 3 2 (by decide) (by decide), far 3 2 0 (by decide) (by decide), far 3 2 1 (by decide) (by decide)]; split_ifs <;> omega

/-- Two leaves in different halves: each half counts for one of them. -/
def cH (b c : ℕ) : ℕ := nQ 10 b c + if 13 ≤ b then nQ 10 (if c = 0 then 12 else 13) 20 else 0
theorem cnt_H (l m : Fin 4) (h : l.val / 2 ≠ m.val / 2) (b c b' c' : ℕ) : cnt (fun y => (u1 l y ≤ b ∧ u2 l y ≤ c) ∧ u1 m y ≤ b' ∧ u2 m y ≤ c') = cH b c + cH b' c' := by
  have z : ∀ (l n : Fin 4) k, l.val / 2 ≠ n.val / 2 → u1 l (n, k) = 0 ∧ u2 l (n, k) = 0 := fun l n k h2 => by
    have h1 : l ≠ n := fun h => h2 (by rw [h])
    simp [u1, u2, h1, h2]
  have own : ∀ (l : Fin 4) b c, (∑ k, if u1 l (l, k) ≤ b ∧ u2 l (l, k) ≤ c then 1 else 0) = nQ 10 b c := fun l b c =>
    (sum_if (G := True) (a := 10) (b := b) (c := c) fun k => by have := dg_spec k; simp [u1, u2]; omega).trans (if_pos trivial)
  have sib : ∀ (l m : Fin 4) b c, l ≠ m → l.val / 2 = m.val / 2 → (∑ k, if u1 l (m, k) ≤ b ∧ u2 l (m, k) ≤ c then 1 else 0) =
      if 13 ≤ b then nQ 10 (if c = 0 then 12 else 13) 20 else 0 := fun l m b c h1 h2 => sum_if fun k => by
    have := dg_spec k
    simp only [u1, u2, h1, h2, if_true, if_false, true_and]
    split_ifs <;> omega
  have half : ∀ (l m n : Fin 4) b c b' c', m.val / 2 ≠ n.val / 2 → (∑ k, if (u1 l (n, k) ≤ b ∧ u2 l (n, k) ≤ c) ∧ u1 m (n, k) ≤ b' ∧ u2 m (n, k) ≤ c' then 1 else 0) =
      ∑ k, if u1 l (n, k) ≤ b ∧ u2 l (n, k) ≤ c then 1 else 0 := fun l m n b c b' c' h => sum_congr rfl fun k _ => by simp [z m n k h]
  have half' : ∀ (l m n : Fin 4) b c b' c', l.val / 2 ≠ n.val / 2 → (∑ k, if (u1 l (n, k) ≤ b ∧ u2 l (n, k) ≤ c) ∧ u1 m (n, k) ≤ b' ∧ u2 m (n, k) ≤ c' then 1 else 0) =
      ∑ k, if u1 m (n, k) ≤ b' ∧ u2 m (n, k) ≤ c' then 1 else 0 := fun l m n b c b' c' h => sum_congr rfl fun k _ => by simp [z l n k h]
  have pr : ∀ (l : Fin 4) b c, (∑ k, if u1 l (l, k) ≤ b ∧ u2 l (l, k) ≤ c then 1 else 0) + (∑ k, if u1 l (sb l, k) ≤ b ∧ u2 l (sb l, k) ≤ c then 1 else 0) = cH b c := fun l b c => by
    rw [own, sib l (sb l) b c (by revert l; decide) (by revert l; decide)]; rfl
  unfold PWL.cnt
  rw [Fintype.sum_prod_type]
  have s4 : ∀ f : Fin 4 → ℕ, ∑ x, f x = f l + f (sb l) + (f m + f (sb m)) := by
    intro f
    rw [Fin.sum_univ_four]
    revert h; revert l m
    have : ∀ l m : Fin 4, l.val / 2 ≠ m.val / 2 → (l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) ∧ (m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) := by decide
    intro l m h
    obtain ⟨rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩ := this l m h <;> first | exact absurd rfl h | (exfalso; revert h; decide) | (simp [sb]; try omega)
  rw [s4]
  have e1 : (sb l).val / 2 = l.val / 2 := sb2 l
  have e2 : (sb m).val / 2 = m.val / 2 := sb2 m
  rw [half l m l _ _ _ _ h.symm, half l m (sb l) _ _ _ _ (by rw [e1]; exact h.symm), half' l m m _ _ _ _ h, half' l m (sb m) _ _ _ _ (by rw [e2]; exact h), pr, pr]
/-- `nQ`, cut off outside the box of the maxima. -/
def tN (a b c : ℕ) : ℕ := if a ≤ 10 ∧ b ≤ 13 ∧ c ≤ 20 then nQ a b c else 0
def S1 : ℕ → ℚ := bx 10 13 20 (fun a b c => tN a b c) cA
def S2 : ℕ → ℚ := bx 10 13 20 (fun a b c => (tN a b c : ℚ) ^ 2) cA
def SS : ℕ → ℚ := bx 10 20 20 (fun a c d => (tN a 13 c : ℚ) * tN a 13 d) cS
def SH (a : ℕ) : ℚ := ∑ j ∈ range 14, ∑ k ∈ range 21, D2 (fun b c => (tN 10 b c : ℚ)) j k * (cH j k : ℚ) ^ a
def HH (a : ℕ) : ℚ := ∑ m ∈ range (a + 1), SH m * SH (a - m) * (a.choose m : ℚ)

variable (M : Finset I)
theorem U0_le (h l) : U0 M h l ≤ 10 := Finset.sup_le fun _ _ => u0_le _ _
theorem U1_le (h l) : U1 M h l ≤ 13 := Finset.sup_le fun _ _ => u1_le _ _
theorem U2_le (h l) : U2 M h l ≤ 20 := Finset.sup_le fun _ _ => u2_le _ _
theorem tN_U (h l) : tN (U0 M h l) (U1 M h l) (U2 M h l) = nU M h l := if_pos ⟨U0_le M h l, U1_le M h l, U2_le M h l⟩

theorem t1 (y z : ℕ) : tN 11 y z = 0 := if_neg (by omega)
theorem t2 (x z : ℕ) : tN x 14 z = 0 := if_neg (by omega)
theorem t3 (x y : ℕ) : tN x y 21 = 0 := if_neg (by omega)

theorem mean_n (l : Fin 4) : umean (I → SigL) (fun h => (nU M h l : ℚ)) = S1 M.card / 1020 ^ M.card := by
  simp only [← tN_U]
  exact mean3 M (fun a b c => (tN a b c : ℚ)) (u0_le l) (u1_le l) (u2_le l) (fun _ _ => by simp [t1]) (fun _ _ => by simp [t2]) (fun _ _ => by simp [t3]) (cnt_A l)
theorem mean_sq (l : Fin 4) : umean (I → SigL) (fun h => (nU M h l : ℚ) * nU M h l) = S2 M.card / 1020 ^ M.card := by
  simp only [← tN_U, ← sq]
  exact mean3 M (fun a b c => (tN a b c : ℚ) ^ 2) (u0_le l) (u1_le l) (u2_le l) (fun _ _ => by simp [t1]) (fun _ _ => by simp [t2]) (fun _ _ => by simp [t3]) (cnt_A l)

theorem nU_z {h : I → SigL} {l : Fin 4} (e : U2 M h l = 0) : nU M h l = 0 := by unfold nU; rw [e, nQ_c0]
theorem u_sib (l y) : u0 (sb l) y = u0 l y ∧ (u2 (sb l) y = 0 ∨ u1 l y = 13) := by
  obtain ⟨m, k⟩ := y
  have := dg_spec k
  have e := sb2 l
  have ne : ∀ l m : Fin 4, sb l = m → l ≠ m := by decide
  have ne := ne l m
  unfold u0 u1 u2
  simp only [e, true_and]
  by_cases a : sb l = m
  · have b := ne a
    have : l.val / 2 = m.val / 2 := by rw [← e, a]
    simp [a, b, this]
  · by_cases b : l = m
    · subst b; simp [a]; omega
    · by_cases c : l.val / 2 = m.val / 2
      · simp [a, b, c]
      · simp [a, b, c]
/-- Two sibling leaves are both covered only if both have signatures below their level-1 node. -/
theorem nU_sib (h : I → SigL) (l : Fin 4) : (nU M h l : ℚ) * nU M h (sb l) = (tN (U0 M h l) 13 (U2 M h l) : ℚ) * tN (U0 M h l) 13 (U2 M h (sb l)) := by
  have e0 : ∀ l, U0 M h (sb l) = U0 M h l := fun l => by unfold U0; simp only [(u_sib l _).1]
  have e1 : ∀ l, U2 M h (sb l) ≠ 0 → U1 M h l = 13 := fun l hz => by
    obtain ⟨i, hi, hp⟩ := Finset.lt_sup_iff.mp (Nat.pos_of_ne_zero hz)
    refine le_antisymm (U1_le M h l) ?_
    rw [← ((u_sib l (h i)).2.resolve_left (by omega))]
    exact Finset.le_sup (f := fun i => u1 l (h i)) hi
  have tz : ∀ a, tN a 13 0 = 0 := fun a => by unfold tN; rw [nQ_c0, ite_self]
  by_cases a : U2 M h l = 0
  · rw [nU_z M a, a, tz, Nat.cast_zero, zero_mul, zero_mul]
  by_cases b : U2 M h (sb l) = 0
  · rw [nU_z M b, b, tz, Nat.cast_zero, mul_zero, mul_zero]
  have ss : sb (sb l) = l := sbb l
  have x1 := e1 l b
  have x2 := e1 (sb l) (by rw [ss]; exact a)
  rw [← tN_U, ← tN_U, e0, x1, x2]
theorem mean_sib (l : Fin 4) : umean (I → SigL) (fun h => (nU M h l : ℚ) * nU M h (sb l)) = SS M.card / 1020 ^ M.card := by
  simp only [nU_sib]
  exact mean3 M (fun a c d => (tN a 13 c : ℚ) * tN a 13 d) (u0_le l) (u2_le l) (u2_le (sb l)) (fun _ _ => by simp [t1]) (fun _ _ => by simp [t3]) (fun _ _ => by simp [t3]) (cnt_S l)

/-- Leaves in different halves are both covered only if both halves have signatures. -/
theorem nU_far (h : I → SigL) {l m : Fin 4} (hl : l.val / 2 ≠ m.val / 2) : (nU M h l : ℚ) * nU M h m = (tN 10 (U1 M h l) (U2 M h l) : ℚ) * tN 10 (U1 M h m) (U2 M h m) := by
  have e1 : ∀ l m : Fin 4, l.val / 2 ≠ m.val / 2 → U2 M h m ≠ 0 → U0 M h l = 10 := fun l m hl hz => by
    obtain ⟨i, hi, hp⟩ := Finset.lt_sup_iff.mp (Nat.pos_of_ne_zero hz)
    refine le_antisymm (U0_le M h l) ?_
    have : u0 l (h i) = 10 := by
      unfold u2 at hp
      unfold u0
      rw [if_neg]
      intro e
      rw [← e] at hp
      split_ifs at hp with a b
      · exact hl (by rw [e, a])
      · exact hl b.1.symm
      · omega
    rw [← this]
    exact Finset.le_sup (f := fun i => u0 l (h i)) hi
  have tz : ∀ b, tN 10 b 0 = 0 := fun a => by unfold tN; rw [nQ_c0, ite_self]
  by_cases a : U2 M h l = 0
  · rw [nU_z M a, a, tz, Nat.cast_zero, zero_mul, zero_mul]
  by_cases b : U2 M h m = 0
  · rw [nU_z M b, b, tz, Nat.cast_zero, mul_zero, mul_zero]
  rw [← tN_U, ← tN_U, e1 l m hl b, e1 m l hl.symm a]
theorem mean_far {l m : Fin 4} (hl : l.val / 2 ≠ m.val / 2) : umean (I → SigL) (fun h => (nU M h l : ℚ) * nU M h m) = HH M.card / 1020 ^ M.card := by
  have ex : ∀ h l, (tN 10 (U1 M h l) (U2 M h l) : ℚ) = ∑ j ∈ range 14, ∑ k ∈ range 21, D2 (fun b c => (tN 10 b c : ℚ)) j k * if ∀ x ∈ M, u1 l (h x) ≤ j ∧ u2 l (h x) ≤ k then 1 else 0 :=
    fun h l => by
      rw [tel2 (fun b c => (tN 10 b c : ℚ)) (U1_le M h l) (U2_le M h l) (fun _ => by simp [t2]) (fun _ => by simp [t3])]
      unfold U1 U2
      simp only [Finset.sup_le_iff, ← forall_and]
  have e : ∀ h, (nU M h l : ℚ) * nU M h m = ∑ j ∈ range 14, ∑ k ∈ range 21, ∑ j' ∈ range 14, ∑ k' ∈ range 21,
      D2 (fun b c => (tN 10 b c : ℚ)) j k * D2 (fun b c => (tN 10 b c : ℚ)) j' k' *
        if ∀ x ∈ M, (u1 l (h x) ≤ j ∧ u2 l (h x) ≤ k) ∧ u1 m (h x) ≤ j' ∧ u2 m (h x) ≤ k' then 1 else 0 := fun h => by
    rw [nU_far M h hl, ex h l, ex h m, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j' _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k' _ => ?_
    have i : (∀ x ∈ M, (u1 l (h x) ≤ j ∧ u2 l (h x) ≤ k) ∧ u1 m (h x) ≤ j' ∧ u2 m (h x) ≤ k') ↔ (∀ x ∈ M, u1 l (h x) ≤ j ∧ u2 l (h x) ≤ k) ∧ ∀ x ∈ M, u1 m (h x) ≤ j' ∧ u2 m (h x) ≤ k' :=
      ⟨fun c => ⟨fun x hx => (c x hx).1, fun x hx => (c x hx).2⟩, fun c x hx => ⟨c.1 x hx, c.2 x hx⟩⟩
    simp only [i]
    exact itA _ _ _ _
  simp only [e, umean_sum, umean_mul_left]
  have e2 : ∀ j k j' k', umean (I → SigL) (fun h => if ∀ x ∈ M, (u1 l (h x) ≤ j ∧ u2 l (h x) ≤ k) ∧ u1 m (h x) ≤ j' ∧ u2 m (h x) ≤ k' then 1 else 0) =
      (∑ s ∈ range (M.card + 1), (cH j k : ℚ) ^ s * (cH j' k' : ℚ) ^ (M.card - s) * (M.card.choose s : ℚ)) / 1020 ^ M.card := fun j k j' k' => by
    rw [mean_all M fun y => (u1 l y ≤ j ∧ u2 l y ≤ k) ∧ u1 m y ≤ j' ∧ u2 m y ≤ k', cnt_H l m hl, div_pow, ← add_pow]; push_cast; rfl
  simp only [e2]
  unfold HH SH
  simp only [← mul_div_assoc, ← sum_div]
  congr 1
  generalize D2 (fun b c => (tN 10 b c : ℚ)) = D
  -- both sides are sums over `s`, `j`, `k`, `j'`, `k'`
  have r : ∀ s, (∑ j ∈ range 14, ∑ k ∈ range 21, D j k * (cH j k : ℚ) ^ s) * (∑ j ∈ range 14, ∑ k ∈ range 21, D j k * (cH j k : ℚ) ^ (M.card - s)) * (M.card.choose s : ℚ) =
      ∑ j ∈ range 14, ∑ k ∈ range 21, ∑ j' ∈ range 14, ∑ k' ∈ range 21, D j k * D j' k' * ((cH j k : ℚ) ^ s * (cH j' k' : ℚ) ^ (M.card - s) * (M.card.choose s : ℚ)) := fun s => by
    rw [sum_mul, sum_mul]; refine sum_congr rfl fun j _ => ?_
    rw [sum_mul, sum_mul]; refine sum_congr rfl fun k _ => ?_
    rw [mul_sum, sum_mul]; refine sum_congr rfl fun j' _ => ?_
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun k' _ => by ring
  symm
  rw [sum_congr rfl fun s _ => r s]
  simp only [mul_sum]
  rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun j' _ => ?_
  rw [sum_comm]

/-- Mean covered share for `a` signatures, and its second moment. -/
def r1 (a : ℕ) : ℚ := S1 a / (255 * 1020 ^ a)
def r2 (a : ℕ) : ℚ := (S2 a + SS a + 2 * HH a) / (255 * 1020 * 1020 ^ a)

open ShrincsGolfCandidate.CodeW (agr)
def meetL (d : ℕ) (x y : SigL) : Prop :=
  (agr 2 d x.1.val y.1.val ∧ (¬ agr 2 (d + 1) x.1.val y.1.val ∨ dg x.2 d ≤ dg y.2 d)) ∨ d = 2 ∧ dg x.2 2 = 0 ∧ agr 2 1 x.1.val y.1.val ∧ dg y.2 1 = 12
theorem levels (l : Fin 4) (k : Fin 255) (y : SigL) : (meetL 0 (l, k) y ↔ dg k 0 < u0 l y) ∧ (meetL 1 (l, k) y ↔ dg k 1 < u1 l y) ∧ (meetL 2 (l, k) y ↔ dg k 2 < u2 l y) := by
  obtain ⟨m, v⟩ := y
  obtain ⟨a1, a2, a3, a4⟩ := dg_spec k
  obtain ⟨b1, b2, b3, b4⟩ := dg_spec v
  have hl := l.isLt
  have hm := m.isLt
  unfold meetL agr u0 u1 u2
  simp only [Fin.ext_iff]
  norm_num
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega

section
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ} (T : Finset (Fin q))
theorem share_eq (h : Fin q → SigL) :
    finalShare T h = (∑ l, (nU T h l : ℚ)) / 1020 := by
  have e : ∀ l k, (∀ d < 3, ∃ i ∈ T, supplies (l,k) (h i) d) ↔
      dg k 0 < U0 T h l ∧ dg k 1 < U1 T h l ∧ dg k 2 < U2 T h l := fun l k => by
    unfold U0 U1 U2
    simp only [Finset.lt_sup_iff]
    change (∀ d < 3, ∃ i ∈ T, meetL d (l,k) (h i)) ↔ _
    simp only [← (levels l k _).1, ← (levels l k _).2.1, ← (levels l k _).2.2]
    constructor
    · exact fun H => ⟨H 0 (by omega), H 1 (by omega), H 2 (by omega)⟩
    · rintro ⟨a, b, c⟩ d hd
      have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases this with rfl | rfl | rfl
      exacts [a, b, c]
  unfold finalShare umean nU nQ
  change (∑ a : SigL, if ∀ d < 3, ∃ i ∈ T, supplies a (h i) d then (1:ℚ) else 0) /
    (Fintype.card SigL : ℚ) = _
  simp only [SigL, Fintype.sum_prod_type, e, Fintype.card_prod, Fintype.card_fin]
  norm_num
theorem second : umean (Fin q → SigL) (fun h => finalShare T h * finalShare T h) = r2 T.card := by
  have e : ∀ h, finalShare T h * finalShare T h = (∑ l, ∑ m, (nU T h l : ℚ) * nU T h m) * (1 / 1020 ^ 2) := fun h => by
    rw [share_eq, ← Finset.sum_mul_sum]; ring
  simp only [e, umean_mul_right, umean_sum]
  have q : ∀ l, ∑ m, umean (Fin q → SigL) (fun h => (nU T h l : ℚ) * nU T h m) = (S2 T.card + SS T.card + 2 * HH T.card) / 1020 ^ T.card := fun l => by
    rw [Fin.sum_univ_four]
    have s := mean_sib T l
    have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hl with rfl | rfl | rfl | rfl
    · change umean (Fin q → SigL) (fun h => (nU T h 0 : ℚ) * nU T h 1) = _ at s
      rw [mean_sq, s, mean_far _ (by decide), mean_far _ (by decide)]; ring
    · change umean (Fin q → SigL) (fun h => (nU T h 1 : ℚ) * nU T h 0) = _ at s
      rw [mean_sq, s, mean_far _ (by decide), mean_far _ (by decide)]; ring
    · change umean (Fin q → SigL) (fun h => (nU T h 2 : ℚ) * nU T h 3) = _ at s
      rw [mean_sq, s, mean_far _ (by decide), mean_far _ (by decide)]; ring
    · change umean (Fin q → SigL) (fun h => (nU T h 3 : ℚ) * nU T h 2) = _ at s
      rw [mean_sq, s, mean_far _ (by decide), mean_far _ (by decide)]; ring
  simp only [q, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold r2
  have n : (1020 : ℚ) ^ T.card ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem first : r1 T.card = umean (Fin q → SigL) (fun h => finalShare T h) := by
  simp only [share_eq, div_eq_mul_inv (∑ _, _), umean_mul_right, umean_sum, mean_n, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold r1
  have n : (1020 : ℚ) ^ T.card ≠ 0 := by positivity
  push_cast
  field_simp
  ring
end
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
open PWS
open PD0
open PDW
open P512
open PW
open ShrincsGolfCandidate.M167_2832.SplitFast (nth forceL forceL_eq)
open PWL (eA eS eH c0' numC)
/-! ### Word counts -/
def wt14T : List (List ℕ) := [[4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1], [4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 0], [1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0], [0, 1, 1, 1, 2, 2, 2, 2, 2, 0, 0, 0, 0]]
noncomputable def wt14xy (x y : ℕ) : ℕ := nth 0 (nth [] wt14T x) y
def ps14 : List (List ℕ) := [[0, 4, 7, 10, 13, 15, 17, 19, 21, 23, 25, 27, 29, 30], [0, 4, 7, 10, 13, 16, 18, 20, 22, 24, 26, 28, 30, 32], [0, 3, 6, 9, 12, 15, 17, 19, 21, 23, 25, 27, 29, 31], [0, 3, 6, 9, 12, 15, 17, 19, 21, 23, 25, 27, 29, 31], [0, 3, 6, 9, 11, 13, 15, 17, 19, 21, 23, 25, 28, 30], [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 25, 26], [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 25, 25], [0, 1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 20, 20], [0, 1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 17, 17, 17], [0, 0, 1, 2, 3, 5, 7, 9, 11, 13, 13, 13, 13, 13]]
noncomputable def nRowW (b c x : ℕ) : ℕ :=
  cond (Nat.beq c 0) 0 (Nat.sub (nth 0 (nth [] ps14 x) b) (nth 0 (nth [] ps14 x) (Nat.min b (Nat.sub (Nat.sub 18 x) c))))

theorem w14 : Row.last = (List.range 10).flatMap fun x => (List.range 13).flatMap fun y => List.replicate (wt14xy x y) [x, y, 17 - x - y] := by decide +kernel
theorem wt14xy_zero : ∀ x < 10, ∀ y < 13, 17 < x + y → wt14xy x y = 0 := by decide +kernel
theorem ps14_ok : ∀ x < 10, ∀ k ≤ 13, nth 0 (nth [] ps14 x) k = ∑ y ∈ range k, wt14xy x y := by decide +kernel

theorem nQ_sum (a b c : ℕ) : nQ a b c = ∑ x ∈ range 10, ∑ y ∈ range 13, if x < a ∧ y < b ∧ 17 - x - y < c then wt14xy x y else 0 := by
  have L := Row.last_size
  have e := sum_getD (fun w : List ℕ => if w.getD 0 0 < a ∧ w.getD 1 0 < b ∧ w.getD 2 0 < c then 1 else 0) [] (Row.last)
  rw [L, w14, sum_fm, sum_lr, ← w14] at e
  unfold nQ dg
  rw [← Finset.sum_range fun k => if ((Row.last).getD k []).getD 0 0 < a ∧ ((Row.last).getD k []).getD 1 0 < b ∧ ((Row.last).getD k []).getD 2 0 < c then 1 else 0]
  refine e.trans (sum_congr rfl fun x _ => ?_)
  rw [sum_fm, sum_lr]
  refine sum_congr rfl fun y _ => ?_
  rw [List.map_replicate, List.sum_replicate, smul_eq_mul]
  by_cases h : x < a ∧ y < b ∧ 17 - x - y < c <;> simp [h]

theorem nQ_row {a b c : ℕ} (ha : a ≤ 10) (hb : b ≤ 13) : nQ a b c = sumG (nRowW b c) (List.range a) := by
  rw [nQ_sum, sumG_eq, sum_lr]
  have : range a = (range 10).filter fun x => x < a := by ext x; simp; omega
  rw [this, sum_filter]
  refine sum_congr rfl fun x hx => ?_
  have hx := mem_range.mp hx
  by_cases h : x < a
  · rw [if_pos h]
    unfold nRowW
    cases c with
    | zero =>
      simp only [Nat.beq_refl, cond_true]
      exact sum_eq_zero fun y _ => if_neg (by omega)
    | succ c' =>
      change _ = nth 0 (nth [] ps14 x) b - nth 0 (nth [] ps14 x) (min b (18 - x - (c' + 1)))
      rw [ps14_ok x hx b hb, ps14_ok x hx _ (le_trans (min_le_left _ _) hb)]
      have hsub : ∑ y ∈ range b, wt14xy x y - ∑ y ∈ range (min b (18 - x - (c' + 1))), wt14xy x y =
          ∑ y ∈ range b, if min b (18 - x - (c' + 1)) ≤ y then wt14xy x y else 0 := by
        have hsp : ∑ y ∈ range b, wt14xy x y =
            (∑ y ∈ range (min b (18 - x - (c' + 1))), wt14xy x y) +
            (∑ y ∈ range b, if min b (18 - x - (c' + 1)) ≤ y then wt14xy x y else 0) := by
          rw [← sum_filter_add_sum_filter_not (range b) (fun y => y < min b (18 - x - (c' + 1))) (fun y => wt14xy x y)]
          congr 1
          · refine sum_congr (by ext y; simp only [mem_filter, mem_range]; omega) fun _ _ => rfl
          · rw [sum_filter]; refine sum_congr rfl fun y _ => by split_ifs <;> omega
        omega
      rw [hsub]
      have rb : range b = (range 13).filter fun y => y < b := by ext y; simp; omega
      rw [rb, sum_filter]
      refine sum_congr rfl fun y hy => ?_
      have hy := mem_range.mp hy
      by_cases hyb : y < b
      · rw [if_pos hyb]
        by_cases h18 : 17 < x + y
        · rw [wt14xy_zero x hx y hy h18]; split_ifs <;> rfl
        · split_ifs <;> omega
      · rw [if_neg hyb, if_neg (by omega)]
  · rw [if_neg h]; exact sum_eq_zero fun y _ => if_neg fun c => h c.1

def NP : ℕ := 0xfffffffbf4ebdfd1c1b0a0907f6d5a483626170a0000f5f5f5f1eae1d5c7b7a696867563503f2f2114090000e4e4e4e0d9d0c4b6a69585756452413224180e060000d4d4d4d0c9c0b4a696857565544435281c120a040000c2c2c2beb7aea294847363534436291e140c06020000aeaeaeaaa39a8e80705f4f4134281d140c06020000009a9a9a968f867a6c5c4b3d31261c130c060200000000868686827b72665848392d231a120b060200000000007272726e675e524436291f17100a05020000000000005b5b5b5750473b2f241a130d08040100000000000000444444403930271e160f0a06030100000000000000002d2d2d29221c16100b07040201000000000000000000171717130f0c0906040201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f2f2f2eee7ded2c4b4a3938372614f3e2e2013080000e8e8e8e4ddd4c8baaa99897968574535271b10070000d7d7d7d3ccc3b7a999887868574636281c120a040000c7c7c7c3bcb3a7998978685847382a1e140c06020000b5b5b5b1aaa1958777665646372a1e140c0602000000a3a3a39f988f837565544436291e140c0602000000009191918d867d7163534234281d140c060200000000007f7f7f7b746b5f514132261c130c06020000000000006d6d6d6962594d3f31241a120b060200000000000000585858544d44382c2117100a050200000000000000004242423e372e251c140d0804010000000000000000002c2c2c28211b150f0a06030100000000000000000000171717130f0c0906040201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e1e1e1ddd6cdc1b3a392827363534334261a0f060000d7d7d7d3ccc3b7a9998878695949392b1f150c050000c6c6c6c2bbb2a6988877675848382a1e140c06020000b6b6b6b2aba2968878675748382a1e140c0602000000a6a6a6a29b928678685747382a1e140c060200000000969696928b8276685847372a1e140c06020000000000868686827b7266584837291e140c0602000000000000767676726b62564838291d140c060200000000000000666666625b5246382a1d130c060200000000000000005353534f483f33271c120b06020000000000000000003f3f3f3b342b2219110a0502000000000000000000002a2a2a261f19130d0804010000000000000000000000161616120e0b0805030100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cdcdcdc9c2b9ad9f8f7e6f615345372a1e140b040000c3c3c3bfb8afa39585746557493b2d21170f08030000b2b2b2aea79e928474635446382a1e140c0602000000a4a4a4a099908476665546382a1e140c060200000000969696928b8276685847382a1e140c06020000000000888888847d74685a4a392a1e140c06020000000000007a7a7a766f665a4c3c2b1e140c0602000000000000006c6c6c6861584c3e2e1f140c060200000000000000005e5e5e5a534a3e3022150c06020000000000000000004d4d4d4942392d21160c0602000000000000000000003b3b3b3730271e150d06020000000000000000000000282828241d17110b0602000000000000000000000000151515110d0a0704020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4b4b4b0a9a0948676675a4e42362a1f150d06010000aaaaaaa69f968a7c6c5d5044382c20160e08030000009c9c9c9891887c6e5e4f42362a1e140c0602000000009090908c857c70625243362a1e140c06020000000000848484807970645646372a1e140c0602000000000000787878746d64584a3a2b1e140c0602000000000000006c6c6c6861584c3e2e1f140c060200000000000000006060605c554c403222150c06020000000000000000005454545049403426180d060200000000000000000000454545413a3125190e06020000000000000000000000353535312a21180f07020000000000000000000000002424242019130d0702000000000000000000000000001313130f0b0805020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a9a9a968f867a6c5e51463c32281e150d07020000009191918d867d716355483d33291f150d070300000000868686827b7266584a3d32281e140c060200000000007c7c7c7871685c4e4033281e140c06020000000000007272726e675e524436291e140c060200000000000000686868645d54483a2c1f140c060200000000000000005e5e5e5a534a3e3022150c06020000000000000000005454545049403426180d0602000000000000000000004a4a4a463f362a1c10070200000000000000000000003d3d3d3932291d1108020000000000000000000000002f2f2f2b241b120903000000000000000000000000002020201c150f090300000000000000000000000000001111110d090603000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c7c7c7871685c51463c332b231b130c060200000000757575716a61554a3f352c241c140c060200000000006d6d6d6962594d42372d241c140c0602000000000000656565615a51453a2f251c140c0602000000000000005d5d5d5952493d32271d140c06020000000000000000555555514a41352a1f150c06020000000000000000004d4d4d4942392d22170d060200000000000000000000454545413a31251a0f070200000000000000000000003d3d3d3932291d1209030000000000000000000000003232322e271e12090300000000000000000000000000262626221b12090300000000000000000000000000001a1a1a160f09030000000000000000000000000000000e0e0e0a060300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d5d5d59524940383029231d17110b06020000000000585858544d443b332b241e18120c06020000000000005252524e473e352d251e18120c0602000000000000004c4c4c4841382f271f18120c06020000000000000000464646423b32292119120c06020000000000000000004040403c352c231b130c0602000000000000000000003a3a3a362f261d150d06020000000000000000000000343434302920170f07020000000000000000000000002e2e2e2a231a11090300000000000000000000000000262626221b12090300000000000000000000000000001d1d1d19120903000000000000000000000000000000141414100903000000000000000000000000000000000b0b0b07030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e3e3e3a332d27221d1915110d0905020000000000003b3b3b37302a241f1a16120e0a060200000000000000373737332c26201b16120e0a060200000000000000003333332f28221c17120e0a06020000000000000000002f2f2f2b241e18130e0a0602000000000000000000002b2b2b27201a140f0a06020000000000000000000000272727231c16100b06020000000000000000000000002323231f18120c0702000000000000000000000000001f1f1f1b140e080300000000000000000000000000001a1a1a160f0903000000000000000000000000000000141414100903000000000000000000000000000000000e0e0e0a03000000000000000000000000000000000008080804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e1e1e1a1714110f0d0b0907050301000000000000001d1d1d191613100e0c0a0806040200000000000000001b1b1b1714110e0c0a0806040200000000000000000019191915120f0c0a080604020000000000000000000017171713100d0a080604020000000000000000000000151515110e0b080604020000000000000000000000001313130f0c09060402000000000000000000000000001111110d0a07040200000000000000000000000000000f0f0f0b0805020000000000000000000000000000000d0d0d090603000000000000000000000000000000000a0a0a0603000000000000000000000000000000000007070703000000000000000000000000000000000000040404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable def npC (N : ℕ) : Bool := allL (fun a => allL (fun b => allL (fun c =>
  Nat.beq (nt N a b c) (cond (Nat.ble a 10) (cond (Nat.ble b 13) (cond (Nat.ble c 20) (sumG (nRowW b c) (List.range a)) 0) 0) 0)) (List.range 22)) (List.range 15)) (List.range 12)
def TbOk (N : ℕ) : Prop := ∀ a < 12, ∀ b < 15, ∀ c < 22, nt N a b c = tN a b c
theorem np_ok {N : ℕ} (h : npC N = true) : TbOk N := fun a ha b hb c hc => by
  have := Nat.eq_of_beq_eq_true (allL_ok (allL_ok (allL_ok h a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb)) c (List.mem_range.mpr hc))
  rw [this]
  have t : ∀ {m n : ℕ}, m ≤ n → Nat.ble m n = true := fun h => Nat.ble_eq_true_of_le h
  have f : ∀ {m n : ℕ}, ¬ m ≤ n → Nat.ble m n = false := fun h => Bool.eq_false_iff.mpr fun e => h (Nat.le_of_ble_eq_true e)
  unfold tN
  by_cases h1 : a ≤ 10
  · by_cases h2 : b ≤ 13
    · by_cases h3 : c ≤ 20
      · rw [if_pos ⟨h1, h2, h3⟩, t h1, t h2, t h3, nQ_row h1 h2]; rfl
      · rw [if_neg (by omega), t h1, t h2, f h3]; rfl
    · rw [if_neg (by omega), t h1, f h2]; rfl
  · rw [if_neg (by omega), f h1, cond_false]
theorem np : TbOk NP := np_ok (by decide +kernel)
/-! ### Soundness -/
theorem tNQ {a b c : ℕ} (ha : a ≤ 10) (hb : b ≤ 13) (hc : c ≤ 20) : tN a b c = nQ a b c := if_pos ⟨ha, hb, hc⟩

variable {N : ℕ}
theorem eA_eq (T : TbOk N) {i j k : ℕ} (hi : i < 11) (hj : j < 14) (hk : k < 21) :
    eA N i j k = [ps3 tN i j k, ng3 tN i j k, ps3 (fun a b c => tN a b c ^ 2) i j k, ng3 (fun a b c => tN a b c ^ 2) i j k, cA i j k] := by
  have q : (if k = 0 then 12 else 13) ≤ 13 := by split_ifs <;> omega
  unfold eA
  simp only [fn_eq, c0', cble]
  rw [T i (by omega) j (by omega) k (by omega), T i (by omega) j.succ (by omega) k.succ (by omega), T i.succ (by omega) j (by omega) k.succ (by omega),
    T i.succ (by omega) j.succ (by omega) k (by omega), T i (by omega) j (by omega) k.succ (by omega), T i (by omega) j.succ (by omega) k (by omega),
    T i.succ (by omega) j (by omega) k (by omega), T i.succ (by omega) j.succ (by omega) k.succ (by omega), T i (by omega) _ (by omega) 20 (by omega)]
  unfold ps3 ng3 cA
  rw [← tNQ (by omega) (by omega) (by omega), ← tNQ (a := i) (b := if k = 0 then 12 else 13) (c := 20) (by omega) q (by omega)]
  simp only [sq]; rfl
theorem eS_eq (T : TbOk N) {i j k : ℕ} (hi : i < 11) (hj : j < 21) (hk : k < 21) :
    eS N i j k = [ps3 (fun a c d => tN a 13 c * tN a 13 d) i j k, ng3 (fun a c d => tN a 13 c * tN a 13 d) i j k, cS i j k] := by
  have q : ∀ k, (if k = 0 then 12 else 13) ≤ 13 := fun k => by split_ifs <;> omega
  have q1 := q j
  have q2 := q k
  unfold PWL.eS
  simp only [fn_eq, c0', cble]
  rw [T i (by omega) 13 (by omega) j (by omega), T i (by omega) 13 (by omega) j.succ (by omega), T i (by omega) 13 (by omega) k (by omega), T i (by omega) 13 (by omega) k.succ (by omega),
    T i.succ (by omega) 13 (by omega) j (by omega), T i.succ (by omega) 13 (by omega) j.succ (by omega), T i.succ (by omega) 13 (by omega) k (by omega),
    T i.succ (by omega) 13 (by omega) k.succ (by omega), T i (by omega) (if k = 0 then 12 else 13) (by omega) j (by omega), T i (by omega) (if j = 0 then 12 else 13) (by omega) k (by omega)]
  unfold ps3 ng3 cS
  rw [← tNQ (a := i) (b := if k = 0 then 12 else 13) (c := j) (by omega) q2 (by omega), ← tNQ (a := i) (b := if j = 0 then 12 else 13) (c := k) (by omega) q1 (by omega)]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, rfl⟩ <;> simp only
theorem eH_eq (T : TbOk N) {j k : ℕ} (hj : j < 14) (hk : k < 21) :
    eH N j k = [tN 10 j k + tN 10 (j + 1) (k + 1), tN 10 j (k + 1) + tN 10 (j + 1) k, cH j k] := by
  have q : (if k = 0 then 12 else 13) ≤ 13 := by split_ifs <;> omega
  unfold eH
  simp only [c0', cble]
  rw [T 10 (by omega) j (by omega) k (by omega), T 10 (by omega) j.succ (by omega) k.succ (by omega), T 10 (by omega) j (by omega) k.succ (by omega),
    T 10 (by omega) j.succ (by omega) k (by omega), T 10 (by omega) _ (by omega) 20 (by omega)]
  unfold cH
  rw [← tNQ (by omega) (by omega) (by omega), ← tNQ (a := 10) (b := if k = 0 then 12 else 13) (c := 20) (by omega) q (by omega)]
  rfl

theorem sA_ok (T : TbOk N) {x : ℕ} {g : ℕ → ℕ → ℕ → ℕ} (hg : ∀ i j k, i < 11 → j < 14 → k < 21 → nth 0 (eA N i j k) x = g i j k) (a : ℕ) : sw3 x 4 a (tb3 (eA N) 11 14 21) = bN g cA 10 13 20 a := by
  rw [sw3_tb]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  have hi := mem_range.mp hi; have hj := mem_range.mp hj; have hk := mem_range.mp hk
  rw [hg i j k hi hj hk, eA_eq T hi hj hk]; rfl
theorem sS_ok (T : TbOk N) {x : ℕ} {g : ℕ → ℕ → ℕ → ℕ} (hg : ∀ i j k, i < 11 → j < 21 → k < 21 → nth 0 (eS N i j k) x = g i j k) (a : ℕ) : sw3 x 2 a (tb3 (eS N) 11 21 21) = bN g cS 10 20 20 a := by
  rw [sw3_tb]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  have hi := mem_range.mp hi; have hj := mem_range.mp hj; have hk := mem_range.mp hk
  rw [hg i j k hi hj hk, eS_eq T hi hj hk]; rfl
theorem sH_ok (T : TbOk N) (a : ℕ) : SH a = (P512L.sw2 0 2 a (tb2 (eH N) 14 21) : ℚ) - P512L.sw2 1 2 a (tb2 (eH N) 14 21) := by
  rw [sw2_tb, sw2_tb]
  unfold SH
  push_cast
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  rw [eH_eq T (mem_range.mp hj) (mem_range.mp hk)]
  change _ = ((tN 10 j k + tN 10 (j + 1) (k + 1) : ℕ) : ℚ) * (cH j k : ℚ) ^ a - ((tN 10 j (k + 1) + tN 10 (j + 1) k : ℕ) : ℚ) * (cH j k : ℚ) ^ a
  unfold D2; push_cast; ring

/-- **Moments of the last round** for all owner loads up to 28. -/
theorem num_ok (T : TbOk N) {u v : List ℕ} (h : numC N u v = true) {a : ℕ} (ha : a ≤ 28) : r1 a ≤ ((nth 0 u a : ℕ) : ℚ) / 2 ^ 96 ∧ r2 a ≤ ((nth 0 v a : ℕ) : ℚ) / 2 ^ 96 := by
  unfold numC at h
  simp only [fn_eq, fn1_eq, fn3_eq, fn4_eq] at h
  have hh : ∀ m ≤ 28, SH m = ((nth 0 (halfs (tb2 (eH N) 14 21)) m : ℕ) : ℚ) := fun m hm => by
    have le := Nat.le_of_ble_eq_true (cond_tt (allL_ok h m (List.mem_range.mpr (by omega)))).1
    unfold halfs
    rw [nth_mr (by omega), sH_ok T]
    exact (Nat.cast_sub le).symm
  obtain ⟨-, h⟩ := cond_tt (allL_ok h a (List.mem_range.mpr (by omega)))
  obtain ⟨h1, h2⟩ := cond_tt h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have cv : HH a = (conv (halfs (tb2 (eH N) 14 21)) facs a : ℚ) := by
    unfold conv HH
    rw [sumG_eq, sum_lr]
    push_cast
    refine sum_congr rfl fun m hm => ?_
    have hm := mem_range.mp hm
    rw [hh m (by omega), hh (a - m) (by omega), Nat.choose_eq_factorial_div_factorial (by omega)]
    unfold facs
    rw [nth_mr (i := a) (by omega), nth_mr (i := m) (by omega), nth_mr (i := a.sub m) (by simp only [Nat.sub_eq]; omega)]
    rw [← Nat.cast_mul, ← Nat.cast_mul]; rfl
  rw [sA_ok T (g := ps3 tN) (fun i j k a b c => by rw [eA_eq T a b c]; rfl), sA_ok T (g := ng3 tN) (fun i j k a b c => by rw [eA_eq T a b c]; rfl)] at h1
  rw [sA_ok T (g := ps3 fun a b c => tN a b c ^ 2) (fun i j k a b c => by rw [eA_eq T a b c]; rfl), sA_ok T (g := ng3 fun a b c => tN a b c ^ 2) (fun i j k a b c => by rw [eA_eq T a b c]; rfl),
    sS_ok T (g := ps3 fun a c d => tN a 13 c * tN a 13 d) (fun i j k a b c => by rw [eS_eq T a b c]; rfl),
    sS_ok T (g := ng3 fun a c d => tN a 13 c * tN a 13 d) (fun i j k a b c => by rw [eS_eq T a b c]; rfl)] at h2
  have e1 : S1 a = _ := bx_nat tN cA 10 13 20 a
  have e2 : S2 a = _ := (by unfold S2; push_cast; rfl : S2 a = bx 10 13 20 (fun i j k => ((tN i j k ^ 2 : ℕ) : ℚ)) cA a).trans (bx_nat (fun a b c => tN a b c ^ 2) cA 10 13 20 a)
  have e3 : SS a = _ := (by unfold SS; push_cast; rfl : SS a = bx 10 20 20 (fun i j k => ((tN i 13 j * tN i 13 k : ℕ) : ℚ)) cS a).trans (bx_nat (fun a c d => tN a 13 c * tN a 13 d) cS 10 20 20 a)
  unfold r1 r2
  rw [cv, e1, e2, e3]
  generalize bN (ps3 tN) cA 10 13 20 a = x1 at *
  generalize bN (ng3 tN) cA 10 13 20 a = x2 at *
  generalize bN (ps3 fun a b c => tN a b c ^ 2) cA 10 13 20 a = x3 at *
  generalize bN (ng3 fun a b c => tN a b c ^ 2) cA 10 13 20 a = x4 at *
  generalize bN (ps3 fun a c d => tN a 13 c * tN a 13 d) cS 10 20 20 a = x5 at *
  generalize bN (ng3 fun a c d => tN a 13 c * tN a 13 d) cS 10 20 20 a = x6 at *
  generalize conv (halfs (tb2 (eH N) 14 21)) facs a = y at *
  generalize nth 0 u a = p at *
  generalize nth 0 v a = q at *
  have h1 : 2 ^ 96 * x1 ≤ 2 ^ 96 * x2 + p * (255 * 1020 ^ a) := h1
  have h2 : 2 ^ 96 * (x3 + x5 + 2 * y) ≤ 2 ^ 96 * (x4 + x6) + q * (255 * 1020 * 1020 ^ a) := h2
  have h1 : (2 : ℚ) ^ 96 * x1 ≤ 2 ^ 96 * x2 + p * (255 * 1020 ^ a) := by exact_mod_cast h1
  have h2 : (2 : ℚ) ^ 96 * (x3 + x5 + 2 * y) ≤ 2 ^ 96 * (x4 + x6) + q * (255 * 1020 * 1020 ^ a) := by exact_mod_cast h2
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
noncomputable def chunk (N : ℕ) (u v loads : List ℕ) : Bool :=
  fn4 (tb3 (eA N) 11 14 21) fun A => fn4 (tb3 (eS N) 11 21 21) fun S => fn3 (tb2 (eH N) 14 21) fun H => fn1 (halfs H) fun P => fn1 facs fun F =>
  allL (fun a => fn (Nat.pow 2 96) fun s => fn (Nat.pow 1020 a) fun d =>
    cond (Nat.ble (P512L.sw2 1 2 a H) (P512L.sw2 0 2 a H)) (cond (Nat.ble (Nat.mul s (sw3 0 4 a A)) (Nat.add (Nat.mul s (sw3 1 4 a A)) (Nat.mul (nth 0 u a) (Nat.mul 255 d))))
      (Nat.ble (Nat.mul s (Nat.add (Nat.add (sw3 2 4 a A) (sw3 0 2 a S)) (Nat.mul 2 (conv P F a))))
        (Nat.add (Nat.mul s (Nat.add (sw3 3 4 a A) (sw3 1 2 a S))) (Nat.mul (nth 0 v a) (Nat.mul (Nat.mul 255 1020) d)))) false) false) loads
theorem allL_of {α : Type} {p : α → Bool} {l : List α}
    (h : ∀ a ∈ l, p a = true) : allL p l = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change cond (p a) (allL p l) false = true
    rw [h a (by simp),ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl
theorem checked : numC NP Window.coeff1 Window.coeff2 = true := by decide +kernel

theorem moments {q : ℕ} (hq : q ≤ 28) : EndMoments14 q := by
  intro T
  have ht : T.card ≤ 28 := (T.card_le_univ.trans (by simpa using hq))
  refine ⟨le_trans (first T).symm.le (num_ok np checked ht).1,
          le_trans (second T).le (num_ok np checked ht).2⟩
end Pair54.Local11.End15
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
namespace Pair54.Local11
open P512S (Owner Leaf shift clA nx1 L16 Own1)
open P512L (ownT ownT_inj lastO)
open PWS (Wd frc frZ dig valP pairRound)
open ShrincsGolfCandidate.CodeW Finset Row
noncomputable section
variable {U q n : ℕ}

theorem tagBound (x : Pth U) {r : ℕ} (hr : 0 < r) : own x r < 512 := by
  cases r with
  | zero => omega
  | succ k => exact Nat.mod_lt _ (by decide)

def rank15 (j : Fin 15) (lo : 2 ≤ j.val) (hi : j.val < 14) : Wd ≃ Slot j :=
  let e := finCongr (show 255 = if j.val < 2 then 512 else 255 by rw [if_neg (by omega)])
  let z : Fin (if j.val < 14 then 1 else 4) := ⟨0,by split <;> decide⟩
  ⟨fun k => (z,e k),fun a => e.symm a.2, e.left_inv, fun a => by
    refine Prod.ext (Fin.ext ?_) (e.right_inv _)
    change 0 = a.1.val
    have := a.1.isLt
    have hh : (if j.val < 14 then 1 else 4) = 1 := if_pos hi
    omega⟩

theorem digit15 (s : Bool) (j : Fin 15) (lo : 2 ≤ j.val) (hi : j.val < 14)
    (w : Wd) (d : Fin 3) : dig w d = digit U s j (rank15 j lo hi w) d := by
  refine (PWF.W2_dg w d).trans (((PWF.mid_r lo hi).2.2 w d).symm.trans ?_)
  unfold digit book
  rw [if_neg (show j.val ≠ 0 by omega), if_neg (show j.val ≠ 1 by omega), if_pos hi]
  rfl

theorem fraction15 (j : Fin 15) (lo : 2 ≤ j.val) (hi : j.val < 14)
    (v : Visitors U q) (x : Pth U) (r : Fin q → Leaf) (l : Leaf) (b : Fin q → Wd)
    (hv : ∀ i, lf (v i) j = (r i).val) (hx : lf x j = l.val) :
    Row.frac (lane x) v x j (fun i => rank15 j lo hi (b i)) =
    frc (fun i => ownT (own (v i) j)) (ownT (own x j)) l r b := by
  unfold Row.frac
  rw [← umean_equiv (rank15 j lo hi)]
  apply umean_congr
  intro w
  classical
  apply if_congr _ rfl rfl
  refine Iff.trans ?_ (PWF.cn8 (fun i => own (v i) j) (own x j)
    (fun i => tagBound _ (by omega)) (tagBound _ (by omega)) l r b w
    (fun i => digit U (lane x) j (rank15 j lo hi (b i)))
    (digit U (lane x) j (rank15 j lo hi w)) (fun i => digit15 _ _ _ _ _) (digit15 _ _ _ _ _)).symm
  simp only [direct,help,hit,leaf,hi,if_true,true_and,true_implies,own,child,hv,hx,
     (PWF.mid_r lo hi).1,show j.val ≠ 14 by omega,false_and,or_false,PWF.Cn]
  exact and_comm

def draw15 (p : Fin q → Owner) (t u : Owner) (r : Fin q → Leaf) (l m : Leaf) :=
  umean (Fin q → Wd) fun b => frc p t l r b * frc p u m r b

theorem joint15 (j : Fin 15) (lo : 2 ≤ j.val) (hi : j.val < 14)
    (v : Visitors U q) (x y : Pth U) (r : Fin q → Leaf) (l m : Leaf)
    (hv : ∀ i, lf (v i) j = (r i).val) (hx : lf x j = l.val) (hy : lf y j = m.val) :
    exactLaw v x y j = draw15 (fun i => ownT (own (v i) j))
      (ownT (own x j)) (ownT (own y j)) r l m := by
  unfold exactLaw joint draw15
  rw [← umean_equiv (Equiv.arrowCongr (Equiv.refl (Fin q)) (rank15 j lo hi))]
  refine umean_congr fun b => congrArg₂ (· * ·) (fraction15 j lo hi v x r l b hv hx)
    (fraction15 j lo hi v y r m b hv hy)

theorem step15 (Φ : PairFn13 q) (p : Fin q → Owner) (t u : Owner) :
    pairRound Φ p t u = cost (fun r l m =>
      draw15 p t u r l m * Φ (fun i => shift (p i) (r i)) (shift t l) (shift u m)) := by
  refine umean_congr fun r => ?_
  change umean (Fin q → Wd) (fun b => umean Leaf fun l => ∑ m : Leaf,
    frc p t l r b * frc p u m r b * Φ (fun i => shift (p i) (r i)) (shift t l) (shift u m)) = _
  rw [switch]
  simp only [umean_sum,umean_mul_right,draw15]

abbrev Road15 (n : ℕ) := Fin n → Leaf

structure Travels15 (k : ℕ) (f : Road15 n → Pth U) (t : Owner) : Prop where
  tag : ∀ a, ownT (own (f a) k) = t
  leaves : ∀ a (i : Fin n), lf (f a) (k+i.val) = (a i).val

def follow15 (f : Road15 (n+1) → Pth U) (l : Leaf) : Road15 n → Pth U :=
  fun a => f (Fin.cons l a)

theorem advance15 {k : ℕ} (lo : 2 ≤ k) (hi : k < 14) {f : Road15 (n+1) → Pth U}
    {t : Owner} (h : Travels15 k f t) (l : Leaf) :
    Travels15 (k+1) (follow15 f l) (shift t l) := by
  constructor
  · intro a
    unfold follow15
    have e : lf (f (Fin.cons l a)) k = l.val := h.leaves (Fin.cons l a) 0
    rw [own,e,PWL.ownT_child lo hi,h.tag]
  · intro a i
    unfold follow15
    rw [show k+1+i.val = k+i.succ.val by rw [Fin.val_succ]; omega,h.leaves,Fin.cons_succ]

def bill15 (k : ℕ) (stop : k+n = 14) (v : Fin q → Road15 n → Pth U)
    (x y : Road15 n → Pth U) (b : Fin q → Road15 n) (l m : Road15 n) :=
  ∏ i : Fin (n+1), exactLaw (fun j => v j (b j)) (x l) (y m) ⟨k+i.val,by omega⟩

theorem costMono15 {A : Type} [Fintype A] {f g : (Fin q → A) → A → A → ℚ}
    (h : ∀ w x y, f w x y ≤ g w x y) : cost f ≤ cost g :=
  umean_mono fun w => umean_mono fun x => sum_le_sum fun y _ => h w x y

set_option maxHeartbeats 450000
theorem travel15 (mom : EndMoments14 q) (k : ℕ) (lo : 2 ≤ k) (stop : k+n = 14)
    {v : Fin q → Road15 n → Pth U} {x y : Road15 n → Pth U}
    {p : Fin q → Owner} {t u : Owner} (hv : ∀ i, Travels15 k (v i) (p i))
    (hx : Travels15 k x t) (hy : Travels15 k y u) :
    cost (bill15 k stop v x y) ≤ (valP last14 lastO n).1 p t u := by
  induction n generalizing k p t u with
  | zero =>
    have hk : k = 14 := by omega
    subst k
    rw [valP]
    change cost _ ≤ last14 p t u
    unfold cost
    refine (umean_mono fun w => ?_).trans_eq (umean_const _ _)
    refine (umean_mono fun a => ?_).trans_eq (umean_const _ _)
    rw [Fintype.sum_unique,bill15,Fin.prod_univ_one]
    have last (c : Road15 0) : exactLaw (fun i => v i (w i)) (x a) (y c) 14 ≤ last14 p t u := by
      apply terminalBound14 mom
      · intro i
        simp only [clA,mem_filter,mem_univ,true_and,← (hv i).tag (w i),← hx.tag a,
          ownT_inj (tagBound (r := 14) _ (by decide)) (tagBound (r := 14) _ (by decide))]
      · intro i
        simp only [clA,mem_filter,mem_univ,true_and,← (hv i).tag (w i),← hy.tag c,
          ownT_inj (tagBound (r := 14) _ (by decide)) (tagBound (r := 14) _ (by decide))]
    exact last _
  | succ n ih =>
    have hi : k < 14 := by omega
    have st : k+1+n = 14 := by omega
    rw [valP]
    change cost _ ≤ pairRound (valP last14 lastO n).1 p t u
    rw [step15,disintegrate (Fin.consEquiv (fun _ : Fin (n+1) => Leaf))]
    apply costMono15
    intro r l m
    let V := fun i => follow15 (v i) (r i)
    let X := follow15 x l
    let Y := follow15 y m
    have bound := ih (k+1) (by omega) st (v := V) (x := X) (y := Y)
      (fun i => advance15 lo hi (hv i) (r i)) (advance15 lo hi hx l) (advance15 lo hi hy m)
    have nn : 0 ≤ draw15 p t u r l m := umean_nonneg fun b =>
      mul_nonneg (PWS.frZ_nonneg _ _ _ _) (PWS.frZ_nonneg _ _ _ _)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left bound nn)
    rw [← pull]
    apply cost_congr
    intro b a c
    rw [bill15, Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) ?_ ?_
    case refine_2 =>
      unfold bill15
      refine prod_congr rfl fun i _ => ?_
      apply congrArg (exactLaw (fun j => V j (b j)) (X a) (Y c))
      apply Fin.ext
      simp only [Fin.val_succ]; omega
    have h := joint15 ⟨k,by omega⟩ lo hi (fun i => V i (b i)) (X a) (Y c) r l m
      (fun i => (hv i).leaves (Fin.cons (r i) (b i)) 0)
      (hx.leaves (Fin.cons l a) 0) (hy.leaves (Fin.cons m c) 0)
    change exactLaw _ _ _ _ = draw15
      (fun i => ownT (own (v i (Fin.cons (r i) (b i))) k))
      (ownT (own (x (Fin.cons l a)) k)) (ownT (own (y (Fin.cons m c)) k)) _ _ _ at h
    simp only [fun i => (hv i).tag,hx.tag,hy.tag] at h
    exact h

def roads15 : Road15 12 ≃ Back :=
  Equiv.piCongrRight fun i => finCongr (show 8 = 2 ^ roundL i.succ.succ.val by
    have := i.isLt
    simp only [Fin.val_succ]
    rw [(PWF.mid_r (by omega) (by omega)).1]; decide)
def start15 (t : Own1 16) (l : L16) (a : Road15 12) := make (mark16 t) l (roads15 a)
theorem startTravels15 (t : Own1 16) (l : L16) :
    Travels15 2 (start15 t l) (nx1 t l) := by
  constructor
  · intro a
    change ownT (((owner1 (mark16 t))*16+l.val)%512) = _
    rw [show owner1 (mark16 t) = code1 (go := 8) t from stamp1 layout16 rfl t 0]
    simp only [ownT,nx1,code1,Prod.mk.injEq, Fin.mk.injEq]
    have := t.2.isLt
    have := l.isLt
    omega
  · intro a i
    rw [show 2 + i.val = i.succ.succ.val by simp only [Fin.val_succ]; omega]
    unfold lf
    rw [dif_pos i.succ.succ.isLt]
    rfl

theorem travelBack15 (mom : EndMoments14 q) : Continuation14 q := by
  intro p t u r l m
  have b := travel15 mom 2 (n := 12) le_rfl rfl
    (fun i => startTravels15 (p i) (r i)) (startTravels15 t l) (startTravels15 u m)
  refine le_trans (le_of_eq ?_) b
  unfold back16 cost
  rw [← umean_equiv (Equiv.arrowCongr (Equiv.refl _) roads15)]
  apply umean_congr
  intro w
  rw [← umean_equiv roads15]
  apply umean_congr
  intro a
  rw [← roads15.sum_comp]
  refine sum_congr rfl fun c _ => ?_
  unfold bill15
  refine prod_congr rfl fun i _ => ?_
  have h : i.succ.succ = (⟨2+i.val,by omega⟩ : Fin 15) := by
    apply Fin.ext
    simp only [Fin.val_succ]; omega
  rw [h]
  rfl
end
end Pair54.Local11

namespace Pair54.Local11
open P512S
theorem continuation15 {q : ℕ} (hi : q ≤ 28) : Continuation14 q :=
  travelBack15 (End15.moments hi)

open Row Window
open Loss (units)
noncomputable section
theorem checkedU15 {q : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28)
    (p : Fin q → Own1 16) (t u : Own1 16)
    (hg : t.1.val % 2 = u.1.val % 2 ∧ t.2 = u.2) (ne : t ≠ u) :
    future (U := 16) layout16 rfl false p t u ≤ (hand q (selected q 0)).X.U
      (s1A p t) (s1A p u) ((c1G p t).card - s1A p t - s1A p u) (s1H p t) :=
  checkedU13 lo hi grid14 (tail14 lo hi (continuation15 hi)) p t u hg ne

theorem raw16_15 {q : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28)
    (four : Four13 q (hand q (selected q 0)).X) :
    PairLe (owners 0) q (units 320 (source7 0 q).raw) :=
  raw16_13 lo hi squares14 (tail14 lo hi (continuation15 hi)) four

def Remaining15 : Prop :=
  ∀ i, ∀ hi : i < 3, ∀ j, ∀ hj : j < 28,
    let U := owners i
    let s := source7 i (j+1)
    marginal U (j+1) 1 ≤ units 200 s.mean ∧ marginal U (j+1) 2 ≤ units 232 s.sec ∧
    Marginal.Bins (coverage (U := U) (q := j+1)) s.bins (Marginal.uniform _) ∧
    (∀ lo : 2 ≤ j+1, if i = 0 then Four13 (j+1) (hand (j+1) (selected (j+1) 0)).X
      else suffixOK (j+1) i lo hj hi) ∧
    Counts s.fork (forkShare : Cost U (j+1)) ∧
    Counts s.next2 (earlyShare : Cost U (j+1)) ∧
    Counts s.next3 (lateShare : Cost U (j+1))

theorem gates15 (h : Remaining15) : Gates := by
  apply gates14
  intro i hi j hj
  obtain ⟨m,v,b,s,f,e,t⟩ := h i hi j hj
  refine ⟨m,v,b,fun lo => ?_,f,e,t⟩
  have a := s lo
  by_cases eq : i = 0
  · rw [if_pos eq] at a ⊢
    exact ⟨continuation15 hj,a⟩
  · rwa [if_neg eq] at a ⊢
end
end Pair54.Local11
