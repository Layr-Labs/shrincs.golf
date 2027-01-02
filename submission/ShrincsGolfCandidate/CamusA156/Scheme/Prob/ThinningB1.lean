-- SPDX-License-Identifier: Apache-2.0
import Std
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
section
namespace A156.G2.Thinning.B1
def N : Nat:=1101660160000
def Y0 : Nat:=2826625351680
def Y1 : Nat:=2826571050756
def Y2 : Nat:=2787157849860
def Wmax : Nat:=36
def betaFrozen : Nat:=2097152
def betaMonoLinear : Nat:=16
def betaMonoQuad : Nat:=15
def sCalls : Nat:=380688
def Llife : Nat:=1099511627776
theorem b1_constants :
  78517370880 * 25 + 27783069696 * 30 +
   838860800 * 36=Y0 ∧
  0 < Y2∧Y2 ≤ Y1∧Y1 ≤ Y0 ∧
  N=2 ^ 40 + 2 ^ 31 + 2 ^ 20 ∧
  betaFrozen=2 ^ 21 ∧
  sCalls=412 * 22 * 42 ∧
  Llife=2 ^ 40:=by
 decide +kernel
theorem monotone_linear_16_cert :
  Y2 + N * Wmax ≤ betaMonoLinear * Y2∧betaMonoLinear ≤ betaFrozen:=by
 decide +kernel
theorem monotone_quadratic_15_cert :
  1 ≤ N ∧
  1 ≤ betaMonoQuad ∧
  2 * Y2 ^ 2 + 2 * N * Wmax * Y2 + N * (N - 1) * Wmax ^ 2 ≤
   betaMonoQuad * (2 * Y2 ^ 2 + (N - 1) * Wmax * Y2) ∧
  1000000 * (2 * Y2 ^ 2 + 2 * N * Wmax * Y2 + N * (N - 1) * Wmax ^ 2) ≤
   14352698 * (2 * Y2 ^ 2 + (N - 1) * Wmax * Y2) ∧
  betaMonoQuad ≤ betaMonoLinear:=by
 decide +kernel
end A156.G2.Thinning.B1
end
section
namespace A156.Bill17
def Q : Nat:=17
def archivedC19 : Nat:=0x13557f98cb536a96cbf1a903d1ffd4f49d8a1727319ab9be
def bandLow : Fin 5→ Nat
 | ⟨0,_⟩=>0
 | ⟨1,_⟩=>1
 | ⟨2,_⟩=>2
 | ⟨3,_⟩=>3
 | ⟨4,_⟩=>5
def bandHigh : Fin 5→ Nat
 | ⟨0,_⟩=>0
 | ⟨1,_⟩=>1
 | ⟨2,_⟩=>2
 | ⟨3,_⟩=>4
 | ⟨4,_⟩=>12
def tagOfSites (s : Nat) : Fin 5 :=
 if s=0 then ⟨0,by decide⟩
 else if s=1 then ⟨1,by decide⟩
 else if s=2 then ⟨2,by decide⟩
 else if s ≤ 4 then ⟨3,by decide⟩
 else ⟨4,by decide⟩
theorem le_bandHigh (s : Nat) (hs : s ≤ 12) : s ≤ bandHigh (tagOfSites s):=by
 unfold tagOfSites
 split
 · simp only [bandHigh]; omega
 · split
   · simp only [bandHigh]; omega
   · split
     · simp only [bandHigh]; omega
     · split
       · simp only [bandHigh]; omega
       · simp only [bandHigh]; omega
def fall : Nat→ Nat→ Nat
 | _,0=>1
 | n,r + 1=>Nat.mul n (fall (Nat.sub n 1) r)
def binom : Nat→ Nat→ Nat
 | _,0=>1
 | 0,_ + 1=>0
 | n + 1,k + 1=>Nat.add (binom n k) (binom n (k + 1))
theorem fall_pos : ∀ {n r : Nat},r ≤ n→ 0 < fall n r
  | _,0,_=>by simp only [fall]; omega
  | n,r + 1,h=>by
    unfold fall
    have hsub : Nat.sub n 1=n - 1:=rfl
    rw [hsub]
    exact Nat.mul_pos (by omega) (fall_pos (by omega))
theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d:=by
  grind
theorem rat_add_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b:=by
  grind
theorem rat_inv_nonneg_of_nonneg {b : Rat} (hb : 0 ≤ b) : 0 ≤ b⁻¹ := by
  by_cases h0 : b=0
  · subst h0; decide +kernel
  · have hpos : 0 < b := by grind
    have hinv_pos : 0 < b⁻¹ := by
      have hmul : 0 < b * b⁻¹ := by rw [Rat.mul_inv_cancel _ h0]; decide +kernel
      by_cases hi : b⁻¹ ≤ 0
      · have hle : b * b⁻¹ ≤ 0:=by
          have:=Rat.mul_le_mul_of_nonneg_left hi (Rat.le_of_lt hpos)
          rwa [Rat.mul_zero] at this
        grind
      · grind
    exact Rat.le_of_lt hinv_pos
theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b:=by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (rat_inv_nonneg_of_nonneg hb)
theorem rat_natCast_div_nonneg (a b : Nat) : (0 : Rat) ≤ (a : Rat) / (b : Rat) :=
 rat_div_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
theorem rat_mul_le_mul {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d:=by
  have hb : 0 ≤ b:=Rat.le_trans ha hab
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hab hc)
    (Rat.mul_le_mul_of_nonneg_left hcd hb)
theorem rat_div_le_div_of_mul_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat):=by
  have hb' : (0 : Rat) < (b : Rat) := Rat.natCast_pos.mpr hb
  have hd' : (0 : Rat) < (d : Rat) := Rat.natCast_pos.mpr hd
  have hbne : (b : Rat) ≠ 0:=Rat.ne_of_gt hb'
  have hdne : (d : Rat) ≠ 0:=Rat.ne_of_gt hd'
  have hcast : ((a * d : Nat) : Rat) ≤ ((c * b : Nat) : Rat):=Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul,Rat.natCast_mul] at hcast
  have hinv_b : (0 : Rat) ≤ (b : Rat)⁻¹ := rat_inv_nonneg_of_nonneg (Rat.le_of_lt hb')
  have hinv_d : (0 : Rat) ≤ (d : Rat)⁻¹ := rat_inv_nonneg_of_nonneg (Rat.le_of_lt hd')
  have hmul:=Rat.mul_le_mul_of_nonneg_right hcast (Rat.mul_nonneg hinv_b hinv_d)
  have hL : (a : Rat) * (d : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹)=(a : Rat) / (b : Rat):=by
    rw [Rat.div_def]
    calc
      (a : Rat) * (d : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹)
          = (a : Rat) * (b : Rat)⁻¹ * ((d : Rat) * (d : Rat)⁻¹):=by grind
      _=(a : Rat) * (b : Rat)⁻¹ * 1:=by rw [Rat.mul_inv_cancel _ hdne]
      _=(a : Rat) * (b : Rat)⁻¹ := by rw [Rat.mul_one]
  have hR : (c : Rat) * (b : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹)=(c : Rat) / (d : Rat):=by
    rw [Rat.div_def]
    calc
      (c : Rat) * (b : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹)
          = (c : Rat) * (d : Rat)⁻¹ * ((b : Rat) * (b : Rat)⁻¹):=by grind
      _=(c : Rat) * (d : Rat)⁻¹ * 1:=by rw [Rat.mul_inv_cancel _ hbne]
      _=(c : Rat) * (d : Rat)⁻¹ := by rw [Rat.mul_one]
  rw [hL,hR] at hmul
  exact hmul
def ratListSum : List Rat→ Rat
 | []=>0
 | x :: xs=>x + ratListSum xs
theorem ratListSum_nonneg : ∀ {xs : List Rat},(∀ x ∈ xs,0 ≤ x)→ 0 ≤ ratListSum xs
  | [],_=>Rat.le_refl
  | x :: _xs,h =>
    rat_add_nonneg (h x (List.Mem.head _))
      (ratListSum_nonneg (fun y hy=>h y (List.Mem.tail _ hy)))
def sum5 (f : Fin 5→ Rat) : Rat :=
 f ⟨0,by decide⟩ + f ⟨1,by decide⟩ + f ⟨2,by decide⟩ + f ⟨3,by decide⟩ + f ⟨4,by decide⟩
def sum7 (f : Fin 7→ Rat) : Rat :=
 f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
   f ⟨4,by decide⟩ + f ⟨5,by decide⟩ + f ⟨6,by decide⟩
def sumBool (f : Bool→ Rat) : Rat:=f false + f true
theorem sum5_nonneg {f : Fin 5→ Rat} (h : ∀ i,0 ≤ f i) : 0 ≤ sum5 f:=by
  unfold sum5
  exact rat_add_nonneg (rat_add_nonneg (rat_add_nonneg (rat_add_nonneg (h _) (h _)) (h _)) (h _)) (h _)
theorem sum7_nonneg {f : Fin 7→ Rat} (h : ∀ i,0 ≤ f i) : 0 ≤ sum7 f:=by
  unfold sum7
  exact rat_add_nonneg (rat_add_nonneg (rat_add_nonneg (rat_add_nonneg
    (rat_add_nonneg (rat_add_nonneg (h _) (h _)) (h _)) (h _)) (h _)) (h _)) (h _)
theorem sumBool_nonneg {f : Bool→ Rat} (h : ∀ b,0 ≤ f b) : 0 ≤ sumBool f :=
  rat_add_nonneg (h false) (h true)
theorem sum5_le {f g : Fin 5→ Rat} (h : ∀ i,f i ≤ g i) : sum5 f ≤ sum5 g:=by
  unfold sum5
  exact rat_add_le_add (rat_add_le_add (rat_add_le_add (rat_add_le_add (h _) (h _)) (h _)) (h _)) (h _)
theorem sum7_le {f g : Fin 7→ Rat} (h : ∀ i,f i ≤ g i) : sum7 f ≤ sum7 g:=by
  unfold sum7
  exact rat_add_le_add (rat_add_le_add (rat_add_le_add (rat_add_le_add
    (rat_add_le_add (rat_add_le_add (h _) (h _)) (h _)) (h _)) (h _)) (h _)) (h _)
theorem sumBool_le {f g : Bool→ Rat} (h : ∀ b,f b ≤ g b) : sumBool f ≤ sumBool g :=
  rat_add_le_add (h false) (h true)
theorem sum5_eq {f g : Fin 5→ Rat} (h : ∀ i,f i=g i) : sum5 f=sum5 g:=by
  unfold sum5; simp only [h]
theorem sum7_eq {f g : Fin 7→ Rat} (h : ∀ i,f i=g i) : sum7 f=sum7 g:=by
  unfold sum7; simp only [h]
theorem sumBool_eq {f g : Bool→ Rat} (h : ∀ b,f b=g b) : sumBool f=sumBool g:=by
  unfold sumBool; simp only [h]
structure RawWordRow where
 n : Nat
 k : Nat
 h : Nat
 i : Nat
 inc : Nat
 carry : Nat
 gap : Nat
 base : Nat
 tilt : Nat
 deriving DecidableEq
structure WordTable where
 W : Nat
 B : Nat
 rows : List RawWordRow
structure WordTables where
 first : WordTable
 bulk : WordTable
 end_ : WordTable
def rowSites (r : RawWordRow) : Nat:=Nat.add r.k (Nat.mul 2 r.h)
def rowRel (r : RawWordRow) : Nat:=Nat.sub (Nat.add r.n (rowSites r)) r.i
def rawRowNum (r : RawWordRow) : Nat :=
 Nat.mul (fall (Nat.sub 17 r.n) (Nat.mul 2 r.h))
     (binom (Nat.sub (Nat.sub 17 r.n) (Nat.mul 2 r.h)) r.k)
def rawRowDen (W B : Nat) (r : RawWordRow) : Nat :=
 Nat.mul (Nat.mul W (Nat.pow B (Nat.add (Nat.add r.n r.k) r.h)))
     (Nat.pow 4096 (rowSites r))
def rawRowRate (W B g m : Nat) (r : RawWordRow) : Rat :=
 let a:=Nat.sub 17 r.i
 if a ≤ g then 0
 else
   let d:=Nat.sub a g
   let rel:=rowRel r
   if d < rel then 0
   else
     let m0:=if d ≤ m then d else m
     let num:=rawRowNum r
     let b' := Nat.mul num r.base
     let t' := Nat.mul num r.tilt
     let c:=Nat.add d (Nat.mul 3 m0)
     let w :=
       if r.h = rel then Nat.mul b' (Nat.pow c r.h)
       else Nat.mul
              (Nat.mul (Nat.add (Nat.mul (Nat.sub d m0) b') (Nat.mul (Nat.mul 2 m0) t'))
                       (Nat.pow (Nat.add d m0) (Nat.sub (Nat.sub rel r.h) 1)))
              (Nat.pow c r.h)
     let top:=Nat.mul w (fall d rel)
     let bot:=Nat.mul (Nat.mul (rawRowDen W B r) (Nat.pow d rel)) (fall a rel)
     (top : Rat) / (bot : Rat)
theorem rawRowRate_nonneg (W B g m : Nat) (r : RawWordRow) : 0 ≤ rawRowRate W B g m r:=by
 unfold rawRowRate
 dsimp only
 split
 · exact Rat.le_refl
 · split
   · exact Rat.le_refl
   · exact rat_natCast_div_nonneg _ _
def rowMatches (r : RawWordRow) (i : Fin 7) (carry : Bool) (n : Fin 7) (inc : Bool)
  (t : Fin 5) (seen : Bool) : Bool :=
 Nat.beq r.i i.val &&
 ((!Nat.beq r.carry 0) == carry) &&
 Nat.beq r.n n.val &&
 ((!Nat.beq r.inc 0) == inc) &&
 Nat.beq (tagOfSites (rowSites r)).val t.val &&
 ((!Nat.beq r.gap 0) == seen)
def exactMat (wt : WordTable) (g m : Nat) (i : Fin 7) (carry : Bool)
  (n : Fin 7) (inc : Bool) (t : Fin 5) (seen : Bool) : Rat :=
 ratListSum (wt.rows.map fun r =>
  if rowMatches r i carry n inc t seen then rawRowRate wt.W wt.B g m r else 0)
theorem exactMat_nonneg (wt : WordTable) (g m : Nat) (i : Fin 7) (carry : Bool)
   (n : Fin 7) (inc : Bool) (t : Fin 5) (seen : Bool) :
   0 ≤ exactMat wt g m i carry n inc t seen:=by
 unfold exactMat
 apply ratListSum_nonneg
 intro x hx
 obtain ⟨r,_,rfl⟩:=List.mem_map.mp hx
 split
 · exact rawRowRate_nonneg _ _ _ _ _
 · exact Rat.le_refl
def guardEps : Nat:=32 * 0 + 16 * 30 + 8 * 30 + 4 * 30 + 2 * 30
private def zipAdd (a : Nat) : List Nat→ List Nat→ List Nat
 | x :: xs,y :: ys=>Nat.add (Nat.mul (Nat.sub 1024 a) x) (Nat.mul a y) :: zipAdd a xs ys
 | _,_=>[]
def mixStep (a : Nat) (ws : List Nat) : List Nat :=
 zipAdd a (ws ++ [0]) (0 :: ws)
def mixWeightsAux (t : Nat) : Nat→ Nat→ List Nat→ List Nat
 | _,0,ws=>ws
 | idx,rem + 1,ws =>
  mixWeightsAux t (idx + 1) rem (mixStep (if idx < t then 126 else 63) ws)
def mixWeights (len t : Nat) : List Nat :=
 mixWeightsAux t 0 len [1]
def mixDot (prefix6 : Nat→ Nat→ Nat) (n : Nat) : Nat→ List Nat→ Nat
 | _,[]=>0
 | idx,w :: ws =>
  let cell:=if idx < 15 then prefix6 n idx else Nat.pow 2 192
  Nat.add (Nat.mul w cell) (mixDot prefix6 n (idx + 1) ws)
def rootsFormula (prefix6 : Nat→ Nat→ Nat) (q n t : Nat) : Rat :=
 if 6 ≤ n then 1
 else
   let len:=Nat.sub q n
   let ws:=mixWeights len t
   let vNum:=mixDot prefix6 n 0 ws
   let vDen:=Nat.mul (Nat.pow 2 192) (Nat.pow 1024 len)
   let v : Rat:=(vNum : Rat) / (vDen : Rat)
   let corr : Rat :=
     if n=0 then ((Nat.mul (Nat.mul t guardEps) (Nat.add q t) : Nat) : Rat) /
                   ((1024 * 9306 * 1024 : Nat) : Rat)
     else ((Nat.mul t guardEps : Nat) : Rat) / ((1024 * 9306 : Nat) : Rat)
   min 1 (v + corr)
private theorem rat_min_nonneg_spec {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ min a b:=by
  change 0 ≤ (if a ≤ b then a else b)
  split <;> assumption
theorem rootsFormula_nonneg (prefix6 : Nat→ Nat→ Nat) (q n t : Nat) :
   0 ≤ rootsFormula prefix6 q n t:=by
 unfold rootsFormula
 split
 · decide +kernel
 · dsimp only
   apply rat_min_nonneg_spec (by decide +kernel)
   apply rat_add_nonneg (rat_natCast_div_nonneg _ _)
   split <;> exact rat_natCast_div_nonneg _ _
def initialCost (rootBound : Nat→ Nat→ Nat→ Rat) (n : Fin 7) (t0 t1 t2 t3 : Fin 5) : Rat :=
 let exc:=min (17 - n.val) (bandLow t0)
 let tHot:=min (17 - n.val - exc) (bandHigh t1 + bandHigh t2 + bandHigh t3)
 ((binom 17 n.val : Rat) / ((Nat.pow 1024 n.val : Nat) : Rat)) *
  rootBound (17 - exc) n.val tHot
theorem initialCost_nonneg {rootBound : Nat→ Nat→ Nat→ Rat}
    (hr : ∀ q n t,n ≤ 6→ n ≤ q→ q ≤ 17→ t ≤ q - n→ 0 ≤ rootBound q n t)
    (n : Fin 7) (t0 t1 t2 t3 : Fin 5) :
    0 ≤ initialCost rootBound n t0 t1 t2 t3:=by
  unfold initialCost
  dsimp only
  refine Rat.mul_nonneg (rat_natCast_div_nonneg _ _) (hr _ _ _ ?_ ?_ ?_ ?_) <;> omega
abbrev State:=Fin 7 × Bool × Fin 5 × Fin 5 × Fin 5 × Fin 5
def initState (s : State) : Rat × Rat :=
 if s=(⟨0,by decide⟩,false,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩)
 then (1,0) else (0,0)
theorem initState_nonneg (s : State) : 0 ≤ (initState s).1∧0 ≤ (initState s).2:=by
 unfold initState
 split <;> exact ⟨by decide +kernel,by decide +kernel⟩
def exactStep (wt : WordTable) (late : Bool) (prev : State → Rat × Rat) (s' : State) : Rat × Rat :=
 let (n,inc,t,t0,t1,t2):=s'
 let g:=bandLow t0 + bandLow t1
 let a' := sum5 fun t3 =>
   let m:=if late then 0 else bandHigh t2 + bandHigh t3
   sum7 fun i=>sumBool fun carry =>
     (prev (i,carry,t0,t1,t2,t3)).1 * exactMat wt g m i carry n inc t false
 let b' := sum5 fun t3 =>
   let m:=if late then 0 else bandHigh t2 + bandHigh t3
   sum7 fun i=>sumBool fun carry =>
     let ab:=prev (i,carry,t0,t1,t2,t3)
     ab.2 * exactMat wt g m i carry n inc t false +
       (ab.1 + ab.2) * exactMat wt g m i carry n inc t true
 (a',b')
theorem exactStep_nonneg (wt : WordTable) (late : Bool) {prev : State→ Rat × Rat}
    (hp : ∀ s, 0 ≤ (prev s).1 ∧ 0 ≤ (prev s).2) (s' : State) :
    0 ≤ (exactStep wt late prev s').1∧0 ≤ (exactStep wt late prev s').2:=by
  rcases s' with ⟨n, inc, t, t0, t1, t2⟩
  unfold exactStep
  constructor
  · exact sum5_nonneg fun t3=>sum7_nonneg fun i=>sumBool_nonneg fun carry =>
      Rat.mul_nonneg (hp _).1 (exactMat_nonneg ..)
  · exact sum5_nonneg fun t3=>sum7_nonneg fun i=>sumBool_nonneg fun carry =>
      rat_add_nonneg
        (Rat.mul_nonneg (hp _).2 (exactMat_nonneg ..))
        (Rat.mul_nonneg (rat_add_nonneg (hp _).1 (hp _).2) (exactMat_nonneg ..))
theorem exactStep_mono (wt : WordTable) (late : Bool) {p1 p2 : State→ Rat × Rat}
    (h : ∀ s, (p1 s).1 ≤ (p2 s).1 ∧ (p1 s).2 ≤ (p2 s).2) (s' : State) :
    (exactStep wt late p1 s').1 ≤ (exactStep wt late p2 s').1 ∧
    (exactStep wt late p1 s').2 ≤ (exactStep wt late p2 s').2:=by
  rcases s' with ⟨n, inc, t, t0, t1, t2⟩
  unfold exactStep
  constructor
  · exact sum5_le fun t3=>sum7_le fun i=>sumBool_le fun carry =>
      Rat.mul_le_mul_of_nonneg_right (h _).1 (exactMat_nonneg ..)
  · exact sum5_le fun t3=>sum7_le fun i=>sumBool_le fun carry =>
      rat_add_le_add
        (Rat.mul_le_mul_of_nonneg_right (h _).2 (exactMat_nonneg ..))
        (Rat.mul_le_mul_of_nonneg_right (rat_add_le_add (h _).1 (h _).2) (exactMat_nonneg ..))
def stepKind (tabs : WordTables) (k : Nat) : WordTable :=
 if k=0 then tabs.end_ else if k=12 then tabs.first else tabs.bulk
def stepLate (k : Nat) : Bool:=decide (k < 3)
def exactState (tabs : WordTables) : Nat→ State→ Rat × Rat
 | 0=>initState
 | k + 1=>exactStep (stepKind tabs k) (stepLate k) (exactState tabs k)
theorem exactState_nonneg (tabs : WordTables) :
  ∀ (k : Nat) (s : State),0 ≤ (exactState tabs k s).1∧0 ≤ (exactState tabs k s).2
 | 0,s=>initState_nonneg s
 | k + 1,s=>exactStep_nonneg _ _ (exactState_nonneg tabs k) s
def exactByLive (tabs : WordTables) (rootBound : Nat→ Nat→ Nat→ Rat) (n : Fin 7) : Rat :=
 sum5 fun t0=>sum5 fun t1=>sum5 fun t2=>sum5 fun t3 =>
  (exactState tabs 13 (n,false,t0,t1,t2,t3)).2 * initialCost rootBound n t0 t1 t2 t3
def exactTotal (tabs : WordTables) (rootBound : Nat→ Nat→ Nat→ Rat) : Rat :=
 sum7 (exactByLive tabs rootBound)
end A156.Bill17
end
section
namespace A156.Bill17
def unitP : Nat:=72057594037927936
def stepUnit : Nat:=0x8000000000000000
def rootUnit : Nat:=0x10000000000000000
def boostFactor : Nat:=128
theorem unitP_pos : 0 < unitP:=by unfold unitP; decide
theorem stepUnit_pos : 0 < stepUnit:=by unfold stepUnit; decide
theorem rootUnit_pos : 0 < rootUnit:=by unfold rootUnit; decide
theorem stepUnit_eq : stepUnit=unitP * boostFactor:=by
 unfold stepUnit unitP boostFactor; decide
def layerScale (k : Nat) : Nat:=Nat.mul unitP (Nat.pow boostFactor k)
theorem layerScale_zero : layerScale 0=unitP:=by
 unfold layerScale
 change unitP * boostFactor ^ 0=unitP
 rw [Nat.pow_zero,Nat.mul_one]
theorem layerScale_succ (k : Nat) : layerScale (k + 1)=layerScale k * boostFactor:=by
 unfold layerScale
 change unitP * boostFactor ^ (k + 1)=(unitP * boostFactor ^ k) * boostFactor
 rw [Nat.pow_succ,Nat.mul_assoc]
theorem layerScale_pos (k : Nat) : 0 < layerScale k:=by
 unfold layerScale
 exact Nat.mul_pos unitP_pos (Nat.pow_pos (by unfold boostFactor; decide))
theorem layerScale_mul_stepUnit (k : Nat) :
  layerScale k * stepUnit=layerScale (k + 1) * unitP:=by
 rw [layerScale_succ,stepUnit_eq]
 have h1 : layerScale k * (unitP * boostFactor)=layerScale k * boostFactor * unitP:=by
  calc
   layerScale k * (unitP * boostFactor)
     = layerScale k * (boostFactor * unitP):=by rw [Nat.mul_comm unitP boostFactor]
   _=layerScale k * boostFactor * unitP:=(Nat.mul_assoc _ _ _).symm
 exact h1
theorem final_denom_eq_pow300 :
  layerScale 13 * rootUnit * Nat.pow 1024 6 * Nat.pow 2 29=Nat.pow 2 300:=by
 unfold layerScale unitP boostFactor rootUnit
 decide +kernel
def ceilDiv (a b : Nat) : Nat:=Nat.div (Nat.add a (Nat.sub b 1)) b
theorem le_ceilDiv_mul {a b : Nat} (hb : 0 < b) : a ≤ ceilDiv a b * b:=by
  unfold ceilDiv
  have h1 : a + (b - 1)=b * ((a + (b - 1)) / b) + (a + (b - 1)) % b :=
    (Nat.div_add_mod (a + (b - 1)) b).symm
  have hlt : (a + (b - 1)) % b < b:=Nat.mod_lt _ hb
  have hcomm : b * ((a + (b - 1)) / b)=((a + (b - 1)) / b) * b:=Nat.mul_comm _ _
  change a ≤ ((a + (b - 1)) / b) * b
  omega
theorem div_le_ceilDiv_div {a b S : Nat} (hb : 0 < b) (hS : 0 < S) :
    (a : Rat) / (b : Rat) ≤ (ceilDiv (a * S) b : Rat) / (S : Rat) :=
  rat_div_le_div_of_mul_le hb hS (le_ceilDiv_mul hb)
private theorem rat_div_add_div (a b c : Rat) : a / c + b / c=(a + b) / c:=by
 simp only [Rat.div_def]
 exact (Rat.add_mul a b c⁻¹).symm
private theorem rat_natCast_div_add (a b d : Nat) :
  (a : Rat) / (d : Rat) + (b : Rat) / (d : Rat)=((Nat.add a b : Nat) : Rat) / (d : Rat):=by
 rw [rat_div_add_div,← Rat.natCast_add]; rfl
private theorem rat_inv_mul_eq (b d : Rat) : (b * d)⁻¹ = b⁻¹ * d⁻¹ := by
 by_cases hb : b=0
 · subst hb; simp [Rat.zero_mul]
 · by_cases hd : d=0
   · subst hd; simp [Rat.mul_zero]
   · have hbd : b * d ≠ 0 := by intro h; grind
     have h1 : (b * d) * (b⁻¹ * d⁻¹)=1:=by
       calc
         (b * d) * (b⁻¹ * d⁻¹)=(b * b⁻¹) * (d * d⁻¹):=by grind
         _=1 * 1:=by rw [Rat.mul_inv_cancel _ hb,Rat.mul_inv_cancel _ hd]
         _=1:=by decide +kernel
     calc
       (b * d)⁻¹ = (b * d)⁻¹ * 1:=(Rat.mul_one _).symm
       _=(b * d)⁻¹ * ((b * d) * (b⁻¹ * d⁻¹)):=by rw [h1]
       _=((b * d)⁻¹ * (b * d)) * (b⁻¹ * d⁻¹):=by grind
       _=1 * (b⁻¹ * d⁻¹):=by rw [Rat.mul_comm _ (b * d),Rat.mul_inv_cancel _ hbd]
       _=b⁻¹ * d⁻¹ := Rat.one_mul _
private theorem rat_zero_div (d : Rat) : (0 : Rat) / d=0:=by
 rw [Rat.div_def,Rat.zero_mul]
private theorem rat_div_self {d : Rat} (hd : d ≠ 0) : d / d=1:=by
  rw [Rat.div_def]; exact Rat.mul_inv_cancel d hd
private theorem rat_div_mul_cancel {a b c : Rat} (hc : c ≠ 0) :
    a / b=(a * c) / (b * c):=by
  simp only [Rat.div_def,rat_inv_mul_eq]
  calc
    a * b⁻¹ = a * b⁻¹ * 1:=(Rat.mul_one _).symm
    _=a * b⁻¹ * (c * c⁻¹):=by rw [Rat.mul_inv_cancel _ hc]
    _=a * c * (b⁻¹ * c⁻¹):=by grind
private theorem rat_mul_div_mul (a b c d : Rat) : (a / b) * (c / d)=(a * c) / (b * d):=by
 simp only [Rat.div_def,rat_inv_mul_eq]
 grind
private theorem rat_natCast_mul_div (a b c d : Nat) :
  ((a : Rat) / (b : Rat)) * ((c : Rat) / (d : Rat)) =
  ((Nat.mul a c : Nat) : Rat) / ((Nat.mul b d : Nat) : Rat):=by
 rw [rat_mul_div_mul,← Rat.natCast_mul,← Rat.natCast_mul]; rfl
inductive S7 where
 | z
 | nz (x0 x1 x2 x3 x4 x5 x6 : Nat)
def S7.get : S7→ Fin 7→ Nat
 | .z,_=>0
 | .nz x0 x1 x2 x3 x4 x5 x6,i =>
  match i with
  | ⟨0,_⟩=>x0 | ⟨1,_⟩=>x1 | ⟨2,_⟩=>x2 | ⟨3,_⟩=>x3
  | ⟨4,_⟩=>x4 | ⟨5,_⟩=>x5 | ⟨6,_⟩=>x6
def addS7 : S7→ S7→ S7
 | .z,y=>y
 | x,.z=>x
 | .nz x0 x1 x2 x3 x4 x5 x6,.nz y0 y1 y2 y3 y4 y5 y6 =>
  .nz (Nat.add x0 y0) (Nat.add x1 y1) (Nat.add x2 y2) (Nat.add x3 y3)
    (Nat.add x4 y4) (Nat.add x5 y5) (Nat.add x6 y6)
theorem addS7_get (x y : S7) (i : Fin 7) : (addS7 x y).get i=x.get i + y.get i:=by
 cases x <;> cases y <;> rcases i with ⟨k,hk⟩
 · rfl
 · simp [addS7,S7.get]
 · simp [addS7,S7.get]
 · match k with
   | 0 | 1 | 2 | 3 | 4 | 5 | 6=>rfl
def dotS7 (w x : S7) (acc : Nat) : Nat :=
 match w,x with
 | .z,_=>acc
 | _,.z=>acc
 | .nz w0 w1 w2 w3 w4 w5 w6,.nz x0 x1 x2 x3 x4 x5 x6 =>
   Nat.add acc
     (Nat.add (Nat.add (Nat.add (Nat.mul w0 x0) (Nat.mul w1 x1))
                       (Nat.add (Nat.mul w2 x2) (Nat.mul w3 x3)))
              (Nat.add (Nat.add (Nat.mul w4 x4) (Nat.mul w5 x5))
                       (Nat.mul w6 x6)))
theorem dotS7_rat (w x : S7) (acc : Nat) :
   (dotS7 w x acc : Rat) =
   (acc : Rat) + sum7 (fun i=>(x.get i : Rat) * (w.get i : Rat)):=by
 cases w <;> cases x
 · unfold dotS7 sum7 S7.get; simp; grind
 · unfold dotS7 sum7 S7.get; simp; grind
 · unfold dotS7 sum7 S7.get; simp; grind
 · unfold dotS7 sum7 S7.get
   change ((acc + (((_ * _ + _ * _) + (_ * _ + _ * _)) + ((_ * _ + _ * _) + _ * _)) : Nat) : Rat)=_
   simp only [Rat.natCast_add,Rat.natCast_mul]
   grind
inductive RW where
 | z
 | mk (w00 w01 w11 : S7)
def RW.get (r : RW) (i : Fin 7) (carry seen : Bool) : Nat :=
 match r with
 | .z=>0
 | .mk w00 w01 w11 =>
  match carry,seen with
  | false,false=>w00.get i
  | false,true=>w01.get i
  | true,false=>0
  | true,true=>w11.get i
structure M7 where
 r0 : RW
 r1 : RW
 r2 : RW
 r3 : RW
 r4 : RW
 r5 : RW
 r6 : RW
def M7.get (m : M7) : Fin 7→ RW
 | ⟨0,_⟩=>m.r0 | ⟨1,_⟩=>m.r1 | ⟨2,_⟩=>m.r2 | ⟨3,_⟩=>m.r3
 | ⟨4,_⟩=>m.r4 | ⟨5,_⟩=>m.r5 | ⟨6,_⟩=>m.r6
structure M14 where
 c0 : M7
 c1 : M7
def M14.get (m : M14) : Bool→ M7
 | false=>m.c0
 | true=>m.c1
structure MBlk where
 t0 : M14
 t1 : M14
 t2 : M14
 t3 : M14
 t4 : M14
def MBlk.get (m : MBlk) : Fin 5→ M14
 | ⟨0,_⟩=>m.t0 | ⟨1,_⟩=>m.t1 | ⟨2,_⟩=>m.t2 | ⟨3,_⟩=>m.t3 | ⟨4,_⟩=>m.t4
def MBlk.weight (mb : MBlk) (i : Fin 7) (carry : Bool) (n : Fin 7) (inc : Bool)
  (t : Fin 5) (seen : Bool) : Nat :=
 (((mb.get t).get inc).get n).get i carry seen
structure C7 where
 a0 : S7
 b0 : S7
 a1 : S7
 b1 : S7
def C7.zero : C7:=⟨.z,.z,.z,.z⟩
def C7.getA (c : C7) (i : Fin 7) : Bool→ Nat
 | false=>c.a0.get i
 | true=>c.a1.get i
def C7.getB (c : C7) (i : Fin 7) : Bool→ Nat
 | false=>c.b0.get i
 | true=>c.b1.get i
structure PSlice where
 a0 : S7
 b0 : S7
 s0 : S7
 s1 : S7
def PSlice.ofC7 (c : C7) : PSlice :=
 ⟨c.a0,c.b0,addS7 c.a0 c.b0,addS7 c.a1 c.b1⟩
def dotRWa (r : RW) (p : PSlice) (acc : Nat) : Nat :=
 match r with
 | .z=>acc
 | .mk w00 _ _=>dotS7 w00 p.a0 acc
def dotRWb (r : RW) (p : PSlice) (acc : Nat) : Nat :=
 match r with
 | .z=>acc
 | .mk w00 w01 w11=>dotS7 w11 p.s1 (dotS7 w01 p.s0 (dotS7 w00 p.b0 acc))
theorem dotRWa_rat (r : RW) (c : C7) (acc : Nat) :
  (dotRWa r (PSlice.ofC7 c) acc : Rat) =
  (acc : Rat) + sum7 (fun i=>sumBool (fun carry =>
   (c.getA i carry : Rat) * (r.get i carry false : Rat))):=by
 cases r with
 | z =>
  unfold dotRWa RW.get sum7 sumBool; simp; grind
 | mk w00 w01 w11 =>
  unfold dotRWa PSlice.ofC7
  rw [dotS7_rat]
  congr 1
  apply sum7_eq; intro i
  unfold sumBool C7.getA RW.get
  simp; grind
theorem dotRWb_rat (r : RW) (c : C7) (acc : Nat) :
  (dotRWb r (PSlice.ofC7 c) acc : Rat) =
  (acc : Rat) + sum7 (fun i=>sumBool (fun carry =>
   (c.getB i carry : Rat) * (r.get i carry false : Rat) +
   ((c.getA i carry : Rat) + (c.getB i carry : Rat)) * (r.get i carry true : Rat))):=by
 cases r with
 | z =>
  unfold dotRWb RW.get sum7 sumBool; simp; grind
 | mk w00 w01 w11 =>
  unfold dotRWb PSlice.ofC7
  rw [dotS7_rat,dotS7_rat,dotS7_rat]
  have h0 : ∀ i : Fin 7,((addS7 c.a0 c.b0).get i : Rat)=(c.a0.get i : Rat) + (c.b0.get i : Rat):=by
   intro i; rw [addS7_get,Rat.natCast_add]
  have h1 : ∀ i : Fin 7,((addS7 c.a1 c.b1).get i : Rat)=(c.a1.get i : Rat) + (c.b1.get i : Rat):=by
   intro i; rw [addS7_get,Rat.natCast_add]
  simp only [h0,h1]
  unfold sum7 sumBool C7.getA C7.getB RW.get
  grind
inductive PRL where
 | nil
 | cons (r h base tilt den : Nat) (rest : PRL)
def prlBeq : PRL→ PRL→ Bool
 | .nil,.nil=>true
 | .cons r1 h1 b1 t1 d1 xs1,.cons r2 h2 b2 t2 d2 xs2 =>
  Nat.beq r1 r2 && Nat.beq h1 h2 && Nat.beq b1 b2 && Nat.beq t1 t2 && Nat.beq d1 d2 &&
  prlBeq xs1 xs2
 | _,_=>false
theorem prlBeq_eq : ∀ {a b : PRL},prlBeq a b=true→ a=b
  | .nil,.nil,_=>rfl
  | .cons r1 h1 b1 t1 d1 xs1,.cons r2 h2 b2 t2 d2 xs2,h=>by
    simp only [prlBeq,Bool.and_eq_true,Nat.beq_eq] at h
    rcases h with ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,hxs⟩
    rw [prlBeq_eq hxs]
def evalPRL (i g m : Nat) (rs : PRL) (acc : Nat) : Nat :=
 let a:=Nat.sub 17 i
 if Nat.ble a g then acc
 else
   let d:=Nat.sub a g
   let m0:=if Nat.ble d m then d else m
   let rec go : PRL → Nat → Nat
     | .nil,s=>s
     | .cons r h base tilt den rest,s =>
       if Nat.ble r d then
         let c:=Nat.add d (Nat.mul 3 m0)
         let w :=
           if Nat.beq h r then Nat.mul base (Nat.pow c h)
           else Nat.mul
                  (Nat.mul (Nat.add (Nat.mul (Nat.sub d m0) base) (Nat.mul (Nat.mul 2 m0) tilt))
                           (Nat.pow (Nat.add d m0) (Nat.sub (Nat.sub r h) 1)))
                  (Nat.pow c h)
         let top:=Nat.mul w (fall d r)
         let bot:=Nat.mul (Nat.mul den (Nat.pow d r)) (fall a r)
         go rest (Nat.add s (ceilDiv (Nat.mul top stepUnit) bot))
       else go rest s
   go rs acc
def prepRowRate (i g m r h base tilt den : Nat) : Rat :=
 let a:=Nat.sub 17 i
 if a ≤ g then 0
 else
   let d:=Nat.sub a g
   if d < r then 0
   else
     let m0:=if d ≤ m then d else m
     let c:=Nat.add d (Nat.mul 3 m0)
     let w :=
       if h=r then Nat.mul base (Nat.pow c h)
       else Nat.mul
              (Nat.mul (Nat.add (Nat.mul (Nat.sub d m0) base) (Nat.mul (Nat.mul 2 m0) tilt))
                       (Nat.pow (Nat.add d m0) (Nat.sub (Nat.sub r h) 1)))
              (Nat.pow c h)
     let top:=Nat.mul w (fall d r)
     let bot:=Nat.mul (Nat.mul den (Nat.pow d r)) (fall a r)
     (top : Rat) / (bot : Rat)
def sumPRLRat (i g m : Nat) : PRL→ Rat
 | .nil=>0
 | .cons r h base tilt den rest=>prepRowRate i g m r h base tilt den + sumPRLRat i g m rest
def prlAllPos : PRL→ Prop
 | .nil=>True
 | .cons _ _ _ _ den rest=>0 < den∧prlAllPos rest
private theorem evalPRL_go_add (a d m0 : Nat) :
   ∀ (rs : PRL) (acc : Nat),
     evalPRL.go a d m0 rs acc=Nat.add acc (evalPRL.go a d m0 rs 0)
 | .nil,acc=>(Nat.add_zero acc).symm
 | .cons r h base tilt den rest,acc=>by
   unfold evalPRL.go
   split
   · rw [evalPRL_go_add a d m0 rest (Nat.add acc _),
         evalPRL_go_add a d m0 rest (Nat.add 0 _)]
     simp only [Nat.add_eq,Nat.zero_add,Nat.add_assoc]
   · exact evalPRL_go_add a d m0 rest acc
private theorem evalPRL_go_sound {i g m : Nat} (hg : ¬ (Nat.sub 17 i ≤ g)) :
    ∀ (rs : PRL),prlAllPos rs→
      let a:=Nat.sub 17 i
      let d:=Nat.sub a g
      let m0:=if Nat.ble d m then d else m
      sumPRLRat i g m rs ≤ (evalPRL.go a d m0 rs 0 : Rat) / (stepUnit : Rat)
  | .nil,_=>by
    simp only [sumPRLRat,evalPRL.go]
    change (0 : Rat) ≤ (0 : Rat) / (stepUnit : Rat)
    rw [rat_zero_div]; exact Rat.le_refl
  | .cons r h base tilt den rest,⟨hden,hrest⟩=>by
    dsimp only
    have ih := @evalPRL_go_sound i g m hg rest hrest
    dsimp only at ih
    unfold sumPRLRat evalPRL.go
    have hdm : (if Nat.ble (Nat.sub (Nat.sub 17 i) g) m then Nat.sub (Nat.sub 17 i) g else m) =
        (if Nat.sub (Nat.sub 17 i) g ≤ m then Nat.sub (Nat.sub 17 i) g else m):=by
      by_cases hle : Nat.sub (Nat.sub 17 i) g ≤ m
      · rw [if_pos (Nat.ble_eq.mpr hle),if_pos hle]
      · have hbf : Nat.ble (Nat.sub (Nat.sub 17 i) g) m=false:=by
          cases hb : Nat.ble (Nat.sub (Nat.sub 17 i) g) m
          · rfl
          · exact False.elim (hle (Nat.ble_eq.mp hb))
        rw [hbf,if_neg hle]; rfl
    by_cases hrd : r ≤ Nat.sub (Nat.sub 17 i) g
    · have hble : Nat.ble r (Nat.sub (Nat.sub 17 i) g)=true:=Nat.ble_eq.mpr hrd
      rw [if_pos hble,evalPRL_go_add]
      have hz0 : Nat.add 0 (ceilDiv (Nat.mul (Nat.mul (if Nat.beq h r=true then Nat.mul base (Nat.pow (Nat.add (Nat.sub (Nat.sub 17 i) g) (Nat.mul 3 (if Nat.ble (Nat.sub (Nat.sub 17 i) g) m=true then Nat.sub (Nat.sub 17 i) g else m))) h) else Nat.mul (Nat.mul (Nat.add (Nat.mul (Nat.sub (Nat.sub (Nat.sub 17 i) g) (if Nat.ble (Nat.sub (Nat.sub 17 i) g) m=true then Nat.sub (Nat.sub 17 i) g else m)) base) (Nat.mul (Nat.mul 2 (if Nat.ble (Nat.sub (Nat.sub 17 i) g) m=true then Nat.sub (Nat.sub 17 i) g else m)) tilt)) (Nat.pow (Nat.add (Nat.sub (Nat.sub 17 i) g) (if Nat.ble (Nat.sub (Nat.sub 17 i) g) m=true then Nat.sub (Nat.sub 17 i) g else m)) (Nat.sub (Nat.sub r h) 1))) (Nat.pow (Nat.add (Nat.sub (Nat.sub 17 i) g) (Nat.mul 3 (if Nat.ble (Nat.sub (Nat.sub 17 i) g) m=true then Nat.sub (Nat.sub 17 i) g else m))) h)) (fall (Nat.sub (Nat.sub 17 i) g) r)) stepUnit) (Nat.mul (Nat.mul den (Nat.pow (Nat.sub (Nat.sub 17 i) g) r)) (fall (Nat.sub 17 i) r))) =
          ceilDiv (Nat.mul (Nat.mul (if Nat.beq h r=true then Nat.mul base (Nat.pow (Nat.add (Nat.sub (Nat.sub 17 i) g) (Nat.mul 3 (if Nat.ble (Nat.sub (Nat.sub 17 i) g) m=true then Nat.sub (Nat.sub 17 i) g else m))) h) else Nat.mul (Nat.mul (Nat.add (Nat.mul (Nat.sub (Nat.sub (Nat.sub 17 i) g) (if Nat.ble (Nat.sub (Nat.sub 17 i) g) m=true then Nat.sub (Nat.sub 17 i) g else m)) base) (Nat.mul (Nat.mul 2 (if Nat.ble (Nat.sub (Nat.sub 17 i) g) m=true then Nat.sub (Nat.sub 17 i) g else m)) tilt)) (Nat.pow (Nat.add (Nat.sub (Nat.sub 17 i) g) (if Nat.ble (Nat.sub (Nat.sub 17 i) g) m=true then Nat.sub (Nat.sub 17 i) g else m)) (Nat.sub (Nat.sub r h) 1))) (Nat.pow (Nat.add (Nat.sub (Nat.sub 17 i) g) (Nat.mul 3 (if Nat.ble (Nat.sub (Nat.sub 17 i) g) m=true then Nat.sub (Nat.sub 17 i) g else m))) h)) (fall (Nat.sub (Nat.sub 17 i) g) r)) stepUnit) (Nat.mul (Nat.mul den (Nat.pow (Nat.sub (Nat.sub 17 i) g) r)) (fall (Nat.sub 17 i) r)):=Nat.zero_add _
      rw [hz0,← rat_natCast_div_add]
      apply rat_add_le_add _ ih
      unfold prepRowRate
      rw [if_neg hg,if_neg (Nat.not_lt.mpr hrd)]
      dsimp only
      have hd_pos : 0 < Nat.sub (Nat.sub 17 i) g:=by
        change 0 < (17 - i) - g
        have : ¬ (17 - i ≤ g):=hg
        omega
      have hra : r ≤ Nat.sub 17 i:=by
        change r ≤ 17 - i
        have : r ≤ (17 - i) - g:=hrd
        omega
      have hbot_pos : 0 < Nat.mul (Nat.mul den (Nat.pow (Nat.sub (Nat.sub 17 i) g) r))
          (fall (Nat.sub 17 i) r) :=
        Nat.mul_pos (Nat.mul_pos hden (Nat.pow_pos hd_pos)) (fall_pos hra)
      have hbeq : ∀ {x y : Nat},(if Nat.beq h r=true then x else y)=(if h=r then x else y):=by
        intro x y
        by_cases he : h=r
        · rw [if_pos (Nat.beq_eq.mpr he),if_pos he]
        · have hbf : Nat.beq h r=false:=by
            cases hb : Nat.beq h r
            · rfl
            · exact False.elim (he (Nat.beq_eq.mp hb))
          rw [hbf,if_neg he]; rfl
      rw [hdm,hbeq]
      exact div_le_ceilDiv_div hbot_pos stepUnit_pos
    · have hbf : Nat.ble r (Nat.sub (Nat.sub 17 i) g)=false:=by
        cases hb : Nat.ble r (Nat.sub (Nat.sub 17 i) g)
        · rfl
        · exact False.elim (hrd (Nat.ble_eq.mp hb))
      rw [hbf]
      simp only [Bool.false_eq_true,↓reduceIte]
      have hlt : Nat.sub (Nat.sub 17 i) g < r:=Nat.lt_of_not_ge hrd
      have hz : prepRowRate i g m r h base tilt den=0:=by
        unfold prepRowRate; rw [if_neg hg,if_pos hlt]
      rw [hz,Rat.zero_add]
      exact ih
theorem evalPRL_sound (i g m : Nat) (rs : PRL) (hpos : prlAllPos rs) :
   sumPRLRat i g m rs ≤ (evalPRL i g m rs 0 : Rat) / (stepUnit : Rat):=by
 unfold evalPRL
 dsimp only
 by_cases hg : Nat.sub 17 i ≤ g
 · rw [if_pos (Nat.ble_eq.mpr hg)]
   have hz : ∀ xs : PRL,sumPRLRat i g m xs=0:=by
     intro xs; induction xs with
     | nil=>rfl
     | cons r h b t d rest ih =>
       unfold sumPRLRat prepRowRate; rw [if_pos hg,ih,Rat.zero_add]
   rw [hz rs]
   change (0 : Rat) ≤ (0 : Rat) / (stepUnit : Rat)
   rw [rat_zero_div]; exact Rat.le_refl
 · have hbf : Nat.ble (Nat.sub 17 i) g=false:=by
     cases hb : Nat.ble (Nat.sub 17 i) g
     · rfl
     · exact False.elim (hg (Nat.ble_eq.mp hb))
   rw [hbf]
   exact evalPRL_go_sound hg rs hpos
structure P7 where
 p0 : PRL
 p1 : PRL
 p2 : PRL
 p3 : PRL
 p4 : PRL
 p5 : PRL
 p6 : PRL
def P7.empty : P7:=⟨.nil,.nil,.nil,.nil,.nil,.nil,.nil⟩
def P7.get (p : P7) : Fin 7→ PRL
 | ⟨0,_⟩=>p.p0 | ⟨1,_⟩=>p.p1 | ⟨2,_⟩=>p.p2 | ⟨3,_⟩=>p.p3
 | ⟨4,_⟩=>p.p4 | ⟨5,_⟩=>p.p5 | ⟨6,_⟩=>p.p6
def P7.modify (p : P7) (i : Nat) (f : PRL→ PRL) : P7 :=
 match i with
 | 0=>{ p with p0:=f p.p0 }
 | 1=>{ p with p1:=f p.p1 }
 | 2=>{ p with p2:=f p.p2 }
 | 3=>{ p with p3:=f p.p3 }
 | 4=>{ p with p4:=f p.p4 }
 | 5=>{ p with p5:=f p.p5 }
 | 6=>{ p with p6:=f p.p6 }
 | _=>p
def p7Beq (a b : P7) : Bool :=
 prlBeq a.p0 b.p0 && prlBeq a.p1 b.p1 && prlBeq a.p2 b.p2 && prlBeq a.p3 b.p3 &&
 prlBeq a.p4 b.p4 && prlBeq a.p5 b.p5 && prlBeq a.p6 b.p6
theorem p7Beq_eq {a b : P7} (h : p7Beq a b=true) : a=b:=by
  cases a; cases b
  simp only [p7Beq,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩
  rw [prlBeq_eq h0,prlBeq_eq h1,prlBeq_eq h2,prlBeq_eq h3,
      prlBeq_eq h4,prlBeq_eq h5,prlBeq_eq h6]
structure PRW where
 r00 : P7
 r01 : P7
 r11 : P7
def PRW.empty : PRW:=⟨.empty,.empty,.empty⟩
def PRW.get (p : PRW) (i : Fin 7) (carry seen : Bool) : PRL :=
 match carry,seen with
 | false,false=>p.r00.get i
 | false,true=>p.r01.get i
 | true,false => .nil
 | true,true=>p.r11.get i
def prwBeq (a b : PRW) : Bool :=
 p7Beq a.r00 b.r00 && p7Beq a.r01 b.r01 && p7Beq a.r11 b.r11
theorem prwBeq_eq {a b : PRW} (h : prwBeq a b=true) : a=b:=by
  cases a; cases b
  simp only [prwBeq,Bool.and_eq_true] at h
  rw [p7Beq_eq h.1.1,p7Beq_eq h.1.2,p7Beq_eq h.2]
structure PM7 where
 n0 : PRW
 n1 : PRW
 n2 : PRW
 n3 : PRW
 n4 : PRW
 n5 : PRW
 n6 : PRW
def PM7.empty : PM7:=⟨.empty,.empty,.empty,.empty,.empty,.empty,.empty⟩
def PM7.get (p : PM7) : Fin 7→ PRW
 | ⟨0,_⟩=>p.n0 | ⟨1,_⟩=>p.n1 | ⟨2,_⟩=>p.n2 | ⟨3,_⟩=>p.n3
 | ⟨4,_⟩=>p.n4 | ⟨5,_⟩=>p.n5 | ⟨6,_⟩=>p.n6
def PM7.modify (p : PM7) (n : Nat) (f : PRW→ PRW) : PM7 :=
 match n with
 | 0=>{ p with n0:=f p.n0 }
 | 1=>{ p with n1:=f p.n1 }
 | 2=>{ p with n2:=f p.n2 }
 | 3=>{ p with n3:=f p.n3 }
 | 4=>{ p with n4:=f p.n4 }
 | 5=>{ p with n5:=f p.n5 }
 | 6=>{ p with n6:=f p.n6 }
 | _=>p
def pm7Beq (a b : PM7) : Bool :=
 prwBeq a.n0 b.n0 && prwBeq a.n1 b.n1 && prwBeq a.n2 b.n2 && prwBeq a.n3 b.n3 &&
 prwBeq a.n4 b.n4 && prwBeq a.n5 b.n5 && prwBeq a.n6 b.n6
theorem pm7Beq_eq {a b : PM7} (h : pm7Beq a b=true) : a=b:=by
  cases a; cases b
  simp only [pm7Beq,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩
  rw [prwBeq_eq h0,prwBeq_eq h1,prwBeq_eq h2,prwBeq_eq h3,
      prwBeq_eq h4,prwBeq_eq h5,prwBeq_eq h6]
structure PM14 where
 c0 : PM7
 c1 : PM7
def PM14.empty : PM14:=⟨.empty,.empty⟩
def PM14.get (p : PM14) : Bool→ PM7
 | false=>p.c0
 | true=>p.c1
def pm14Beq (a b : PM14) : Bool:=pm7Beq a.c0 b.c0 && pm7Beq a.c1 b.c1
theorem pm14Beq_eq {a b : PM14} (h : pm14Beq a b=true) : a=b:=by
  cases a; cases b
  simp only [pm14Beq,Bool.and_eq_true] at h
  rw [pm7Beq_eq h.1,pm7Beq_eq h.2]
structure PMBlk where
 t0 : PM14
 t1 : PM14
 t2 : PM14
 t3 : PM14
 t4 : PM14
def PMBlk.empty : PMBlk:=⟨.empty,.empty,.empty,.empty,.empty⟩
def PMBlk.get (p : PMBlk) : Fin 5→ PM14
 | ⟨0,_⟩=>p.t0 | ⟨1,_⟩=>p.t1 | ⟨2,_⟩=>p.t2 | ⟨3,_⟩=>p.t3 | ⟨4,_⟩=>p.t4
def PMBlk.slot (p : PMBlk) (i : Fin 7) (carry : Bool) (n : Fin 7) (inc : Bool)
  (t : Fin 5) (seen : Bool) : PRL :=
 (((p.get t).get inc).get n).get i carry seen
def PMBlk.modify (p : PMBlk) (t : Fin 5) (f : PM14→ PM14) : PMBlk :=
 match t with
 | ⟨0,_⟩=>{ p with t0:=f p.t0 }
 | ⟨1,_⟩=>{ p with t1:=f p.t1 }
 | ⟨2,_⟩=>{ p with t2:=f p.t2 }
 | ⟨3,_⟩=>{ p with t3:=f p.t3 }
 | ⟨4,_⟩=>{ p with t4:=f p.t4 }
def pmBlkBeq (a b : PMBlk) : Bool :=
 pm14Beq a.t0 b.t0 && pm14Beq a.t1 b.t1 && pm14Beq a.t2 b.t2 &&
 pm14Beq a.t3 b.t3 && pm14Beq a.t4 b.t4
theorem pmBlkBeq_eq {a b : PMBlk} (h : pmBlkBeq a b=true) : a=b:=by
  cases a; cases b
  simp only [pmBlkBeq,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩
  rw [pm14Beq_eq h0,pm14Beq_eq h1,pm14Beq_eq h2,pm14Beq_eq h3,pm14Beq_eq h4]
def rawRowValid (W B : Nat) (r : RawWordRow) : Bool :=
 Nat.ble 1 W && Nat.ble 1 B && Nat.ble r.i 6 && Nat.ble r.n 6 &&
 (Nat.beq r.carry 0 || !Nat.beq r.gap 0)
def insertRow (W B : Nat) (r : RawWordRow) (pm : PMBlk) : PMBlk :=
 let num:=rawRowNum r
 let b' := Nat.mul num r.base
 let t' := Nat.mul num r.tilt
 let den:=rawRowDen W B r
 let rel:=rowRel r
 let t:=tagOfSites (rowSites r)
 let inc := !Nat.beq r.inc 0
 let carry := !Nat.beq r.carry 0
 let seen := !Nat.beq r.gap 0
 let addEntry : PRL → PRL := fun xs => PRL.cons rel r.h b' t' den xs
 let updPRW (prw : PRW) : PRW :=
   match carry,seen with
   | false,false=>{ prw with r00:=prw.r00.modify r.i addEntry }
   | false,true=>{ prw with r01:=prw.r01.modify r.i addEntry }
   | true,false=>prw
   | true,true=>{ prw with r11:=prw.r11.modify r.i addEntry }
 let updPM14 (p14 : PM14) : PM14 :=
   if inc then { p14 with c1:=p14.c1.modify r.n updPRW }
   else { p14 with c0:=p14.c0.modify r.n updPRW }
 pm.modify t updPM14
def insertAll (W B : Nat) : List RawWordRow→ PMBlk
 | []=>PMBlk.empty
 | r :: rs=>insertRow W B r (insertAll W B rs)
private theorem p7_get_modify (p : P7) (k : Nat) (f : PRL→ PRL) (i : Fin 7) :
  (p.modify k f).get i=if k=i.val then f (p.get i) else p.get i:=by
 rcases i with ⟨iv,hi⟩
 match k with
 | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
  match iv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6=>simp [P7.modify,P7.get]
 | k + 7 =>
  have hne : k + 7 ≠ iv:=by omega
  simp [P7.modify,hne]
private theorem pm7_get_modify (p : PM7) (k : Nat) (f : PRW→ PRW) (n : Fin 7) :
  (p.modify k f).get n=if k=n.val then f (p.get n) else p.get n:=by
 rcases n with ⟨nv,hn⟩
 match k with
 | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
  match nv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6=>simp [PM7.modify,PM7.get]
 | k + 7 =>
  have hne : k + 7 ≠ nv:=by omega
  simp [PM7.modify,hne]
private theorem pmBlk_get_modify (p : PMBlk) (k : Fin 5) (f : PM14→ PM14) (t : Fin 5) :
  (p.modify k f).get t=if k.val=t.val then f (p.get t) else p.get t:=by
 rcases k with ⟨kv,hk⟩; rcases t with ⟨tv,ht⟩
 match kv with
 | 0 | 1 | 2 | 3 | 4 =>
  match tv with
  | 0 | 1 | 2 | 3 | 4=>simp [PMBlk.modify,PMBlk.get]
private theorem insertRow_slot (W B : Nat) (r : RawWordRow) (hv : rawRowValid W B r=true)
   (pm : PMBlk) (i : Fin 7) (carry : Bool) (n : Fin 7) (inc : Bool) (t : Fin 5) (seen : Bool) :
   (insertRow W B r pm).slot i carry n inc t seen =
   if rowMatches r i carry n inc t seen then
     PRL.cons (rowRel r) r.h (Nat.mul (rawRowNum r) r.base) (Nat.mul (rawRowNum r) r.tilt)
       (rawRowDen W B r) (pm.slot i carry n inc t seen)
   else pm.slot i carry n inc t seen:=by
 have hcg : (!Nat.beq r.carry 0)=true→ (!Nat.beq r.gap 0)=true:=by
   cases h1 : Nat.beq r.carry 0 <;> cases h2 : Nat.beq r.gap 0 <;> simp_all [rawRowValid]
 unfold insertRow PMBlk.slot
 dsimp only
 rw [pmBlk_get_modify]
 by_cases ht : (tagOfSites (rowSites r)).val=t.val
 · rw [if_pos ht]
   cases hinc : (!Nat.beq r.inc 0) <;> cases inc
   · simp only [Bool.false_eq_true,↓reduceIte,PM14.get,pm7_get_modify]
     by_cases hn : r.n=n.val
     · rw [if_pos hn]
       cases hc : (!Nat.beq r.carry 0) <;> cases hs : (!Nat.beq r.gap 0)
       · cases carry <;> cases seen
         · simp only [PRW.get,p7_get_modify]
           by_cases hi : r.i=i.val
           · simp [hi,rowMatches,ht,hn,hinc,hc,hs]
           · simp [hi,rowMatches,Nat.beq_eq]
         · simp [PRW.get,rowMatches,hc,hs]
         · simp [PRW.get,rowMatches,hc,hs]
         · simp [PRW.get,rowMatches,hc,hs]
       · cases carry <;> cases seen
         · simp [PRW.get,rowMatches,hc,hs]
         · simp only [PRW.get,p7_get_modify]
           by_cases hi : r.i=i.val
           · simp [hi,rowMatches,ht,hn,hinc,hc,hs]
           · simp [hi,rowMatches,Nat.beq_eq]
         · simp [PRW.get,rowMatches,hc,hs]
         · simp [PRW.get,rowMatches,hc,hs]
       · exact False.elim (by have h:=hcg hc; rw [hs] at h; cases h)
       · cases carry <;> cases seen
         · simp [PRW.get,rowMatches,hc,hs]
         · simp [PRW.get,rowMatches,hc,hs]
         · simp [PRW.get,rowMatches,hc,hs]
         · simp only [PRW.get,p7_get_modify]
           by_cases hi : r.i=i.val
           · simp [hi,rowMatches,ht,hn,hinc,hc,hs]
           · simp [hi,rowMatches,Nat.beq_eq]
     · rw [if_neg hn]
       have hm : rowMatches r i carry n false t seen=false:=by
         unfold rowMatches
         have hbf : Nat.beq r.n n.val=false:=by
           cases hb : Nat.beq r.n n.val
           · rfl
           · exact False.elim (hn (Nat.beq_eq.mp hb))
         simp [hbf]
       rw [hm]; rfl
   · simp [PM14.get,rowMatches,hinc]
   · simp [PM14.get,rowMatches,hinc]
   · simp only [↓reduceIte,PM14.get,pm7_get_modify]
     by_cases hn : r.n=n.val
     · rw [if_pos hn]
       cases hc : (!Nat.beq r.carry 0) <;> cases hs : (!Nat.beq r.gap 0)
       · cases carry <;> cases seen
         · simp only [PRW.get,p7_get_modify]
           by_cases hi : r.i=i.val
           · simp [hi,rowMatches,ht,hn,hinc,hc,hs]
           · simp [hi,rowMatches,Nat.beq_eq]
         · simp [PRW.get,rowMatches,hc,hs]
         · simp [PRW.get,rowMatches,hc,hs]
         · simp [PRW.get,rowMatches,hc,hs]
       · cases carry <;> cases seen
         · simp [PRW.get,rowMatches,hc,hs]
         · simp only [PRW.get,p7_get_modify]
           by_cases hi : r.i=i.val
           · simp [hi,rowMatches,ht,hn,hinc,hc,hs]
           · simp [hi,rowMatches,Nat.beq_eq]
         · simp [PRW.get,rowMatches,hc,hs]
         · simp [PRW.get,rowMatches,hc,hs]
       · exact False.elim (by have h:=hcg hc; rw [hs] at h; cases h)
       · cases carry <;> cases seen
         · simp [PRW.get,rowMatches,hc,hs]
         · simp [PRW.get,rowMatches,hc,hs]
         · simp [PRW.get,rowMatches,hc,hs]
         · simp only [PRW.get,p7_get_modify]
           by_cases hi : r.i=i.val
           · simp [hi,rowMatches,ht,hn,hinc,hc,hs]
           · simp [hi,rowMatches,Nat.beq_eq]
     · rw [if_neg hn]
       have hm : rowMatches r i carry n true t seen=false:=by
         unfold rowMatches
         have hbf : Nat.beq r.n n.val=false:=by
           cases hb : Nat.beq r.n n.val
           · rfl
           · exact False.elim (hn (Nat.beq_eq.mp hb))
         simp [hbf]
       rw [hm]; rfl
 · rw [if_neg ht]
   have hm : rowMatches r i carry n inc t seen=false:=by
     unfold rowMatches
     have hbf : Nat.beq (tagOfSites (rowSites r)).val t.val=false:=by
       cases hb : Nat.beq (tagOfSites (rowSites r)).val t.val
       · rfl
       · exact False.elim (ht (Nat.beq_eq.mp hb))
     simp [hbf]
   rw [hm]; rfl
private theorem pmBlk_empty_slot (i : Fin 7) (carry : Bool) (n : Fin 7)
  (inc : Bool) (t : Fin 5) (seen : Bool) :
  PMBlk.empty.slot i carry n inc t seen = .nil:=by
 have hp7 : ∀ j : Fin 7,P7.empty.get j = .nil:=fun ⟨j,hj⟩=>by
  match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6=>rfl
 have hprw : PRW.empty.get i carry seen = .nil:=by
  cases carry <;> cases seen <;> simp [PRW.empty,PRW.get,hp7]
 have hpm7 : PM7.empty.get n=PRW.empty:=by
  rcases n with ⟨nv,hn⟩; match nv with | 0 | 1 | 2 | 3 | 4 | 5 | 6=>rfl
 have hpm14 : PM14.empty.get inc=PM7.empty:=by cases inc <;> rfl
 have hblk : PMBlk.empty.get t=PM14.empty:=by
  rcases t with ⟨tv,ht⟩; match tv with | 0 | 1 | 2 | 3 | 4=>rfl
 unfold PMBlk.slot; rw [hblk,hpm14,hpm7,hprw]
private theorem insertAll_slot_pos (W B : Nat) :
   ∀ (rows : List RawWordRow),(∀ r ∈ rows,rawRowValid W B r=true)→
     ∀ i carry n inc t seen,prlAllPos ((insertAll W B rows).slot i carry n inc t seen)
 | [],_,i,carry,n,inc,t,seen=>by
   unfold insertAll; rw [pmBlk_empty_slot]; trivial
 | r :: rs,hv,i,carry,n,inc,t,seen=>by
   have hr:=hv r (List.Mem.head _)
   have ih:=insertAll_slot_pos W B rs (fun x hx=>hv x (List.Mem.tail _ hx)) i carry n inc t seen
   unfold insertAll
   rw [insertRow_slot W B r hr]
   split
   · refine ⟨?_,ih⟩
     simp only [rawRowValid,Bool.and_eq_true,Nat.ble_eq] at hr
     unfold rawRowDen
     exact Nat.mul_pos (Nat.mul_pos hr.1.1.1.1 (Nat.pow_pos hr.1.1.1.2))
       (Nat.pow_pos (by decide))
   · exact ih
theorem sumPRLRat_insertAll_eq_exactMat (W B g m : Nat) :
   ∀ (rows : List RawWordRow),(∀ r ∈ rows,rawRowValid W B r=true)→
     ∀ i carry n inc t seen,
       sumPRLRat i.val g m ((insertAll W B rows).slot i carry n inc t seen) =
       exactMat ⟨W,B,rows⟩ g m i carry n inc t seen
 | [],_,i,carry,n,inc,t,seen=>by
   unfold exactMat ratListSum insertAll
   rw [pmBlk_empty_slot]; rfl
 | r :: rs,hv,i,carry,n,inc,t,seen=>by
   have hr:=hv r (List.Mem.head _)
   have ih:=sumPRLRat_insertAll_eq_exactMat W B g m rs
     (fun x hx=>hv x (List.Mem.tail _ hx)) i carry n inc t seen
   unfold insertAll
   rw [insertRow_slot W B r hr]
   unfold exactMat at ih ⊢
   simp only [List.map_cons,ratListSum]
   by_cases hm : rowMatches r i carry n inc t seen=true
   · rw [if_pos hm,if_pos hm,sumPRLRat,ih]
     congr 1
     have hi : r.i=i.val:=by
       unfold rowMatches at hm
       simp only [Bool.and_eq_true,Nat.beq_eq] at hm
       exact hm.1.1.1.1.1
     unfold prepRowRate rawRowRate
     rw [hi]
   · rw [if_neg hm,if_neg hm,Rat.zero_add,ih]
def chkS7Mat (g m : Nat) (p : P7) (w : S7) : Bool :=
 match w with
 | .z =>
  Nat.beq (evalPRL 0 g m p.p0 0) 0 && Nat.beq (evalPRL 1 g m p.p1 0) 0 &&
  Nat.beq (evalPRL 2 g m p.p2 0) 0 && Nat.beq (evalPRL 3 g m p.p3 0) 0 &&
  Nat.beq (evalPRL 4 g m p.p4 0) 0 && Nat.beq (evalPRL 5 g m p.p5 0) 0 &&
  Nat.beq (evalPRL 6 g m p.p6 0) 0
 | .nz w0 w1 w2 w3 w4 w5 w6 =>
  Nat.ble (evalPRL 0 g m p.p0 0) w0 && Nat.ble (evalPRL 1 g m p.p1 0) w1 &&
  Nat.ble (evalPRL 2 g m p.p2 0) w2 && Nat.ble (evalPRL 3 g m p.p3 0) w3 &&
  Nat.ble (evalPRL 4 g m p.p4 0) w4 && Nat.ble (evalPRL 5 g m p.p5 0) w5 &&
  Nat.ble (evalPRL 6 g m p.p6 0) w6
theorem chkS7Mat_sound {g m : Nat} {p : P7} {w : S7} (h : chkS7Mat g m p w=true) (i : Fin 7) :
    evalPRL i.val g m (p.get i) 0 ≤ w.get i:=by
  cases w with
  | z =>
    simp only [chkS7Mat,Bool.and_eq_true,Nat.beq_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩
    rcases i with ⟨k,hk⟩
    match k with
    | 0=>simp [P7.get,S7.get,h0]
    | 1=>simp [P7.get,S7.get,h1]
    | 2=>simp [P7.get,S7.get,h2]
    | 3=>simp [P7.get,S7.get,h3]
    | 4=>simp [P7.get,S7.get,h4]
    | 5=>simp [P7.get,S7.get,h5]
    | 6=>simp [P7.get,S7.get,h6]
  | nz w0 w1 w2 w3 w4 w5 w6 =>
    simp only [chkS7Mat,Bool.and_eq_true,Nat.ble_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩
    rcases i with ⟨k,hk⟩
    match k with
    | 0=>exact h0 | 1=>exact h1 | 2=>exact h2 | 3=>exact h3
    | 4=>exact h4 | 5=>exact h5 | 6=>exact h6
def chkPRW (g m : Nat) (p : PRW) (w : RW) : Bool :=
 match w with
 | .z=>chkS7Mat g m p.r00 S7.z && chkS7Mat g m p.r01 S7.z && chkS7Mat g m p.r11 S7.z
 | .mk w00 w01 w11=>chkS7Mat g m p.r00 w00 && chkS7Mat g m p.r01 w01 && chkS7Mat g m p.r11 w11
theorem chkPRW_sound {g m : Nat} {p : PRW} {w : RW} (h : chkPRW g m p w=true)
    (i : Fin 7) (carry seen : Bool) :
    evalPRL i.val g m (p.get i carry seen) 0 ≤ w.get i carry seen:=by
  cases w with
  | z =>
    simp only [chkPRW,Bool.and_eq_true] at h
    cases carry <;> cases seen
    · exact chkS7Mat_sound h.1.1 i
    · exact chkS7Mat_sound h.1.2 i
    · simp [PRW.get,RW.get,evalPRL,evalPRL.go]
    · exact chkS7Mat_sound h.2 i
  | mk w00 w01 w11 =>
    simp only [chkPRW,Bool.and_eq_true] at h
    cases carry <;> cases seen
    · exact chkS7Mat_sound h.1.1 i
    · exact chkS7Mat_sound h.1.2 i
    · simp [PRW.get,RW.get,evalPRL,evalPRL.go]
    · exact chkS7Mat_sound h.2 i
def chkPM7 (g m : Nat) (p : PM7) (w : M7) : Bool :=
 chkPRW g m p.n0 w.r0 && chkPRW g m p.n1 w.r1 && chkPRW g m p.n2 w.r2 &&
 chkPRW g m p.n3 w.r3 && chkPRW g m p.n4 w.r4 && chkPRW g m p.n5 w.r5 &&
 chkPRW g m p.n6 w.r6
def chkPM14 (g m : Nat) (p : PM14) (w : M14) : Bool :=
 chkPM7 g m p.c0 w.c0 && chkPM7 g m p.c1 w.c1
def chkPMBlk (g m : Nat) (p : PMBlk) (w : MBlk) : Bool :=
 chkPM14 g m p.t0 w.t0 && chkPM14 g m p.t1 w.t1 && chkPM14 g m p.t2 w.t2 &&
 chkPM14 g m p.t3 w.t3 && chkPM14 g m p.t4 w.t4
theorem chkPMBlk_slot_le {g m : Nat} {p : PMBlk} {w : MBlk} (h : chkPMBlk g m p w=true)
    (i : Fin 7) (carry : Bool) (n : Fin 7) (inc : Bool) (t : Fin 5) (seen : Bool) :
    evalPRL i.val g m (p.slot i carry n inc t seen) 0 ≤ w.weight i carry n inc t seen:=by
  simp only [chkPMBlk,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨ht0,ht1⟩,ht2⟩,ht3⟩,ht4⟩
  have h14 : chkPM14 g m (p.get t) (w.get t)=true:=by
    rcases t with ⟨tv,htv⟩
    match tv with | 0=>exact ht0 | 1=>exact ht1 | 2=>exact ht2 | 3=>exact ht3 | 4=>exact ht4
  simp only [chkPM14,Bool.and_eq_true] at h14
  have h7 : chkPM7 g m ((p.get t).get inc) ((w.get t).get inc)=true:=by
    cases inc; exact h14.1; exact h14.2
  simp only [chkPM7,Bool.and_eq_true] at h7
  rcases h7 with ⟨⟨⟨⟨⟨⟨hn0,hn1⟩,hn2⟩,hn3⟩,hn4⟩,hn5⟩,hn6⟩
  have hrw : chkPRW g m (((p.get t).get inc).get n) (((w.get t).get inc).get n)=true:=by
    rcases n with ⟨nv,hnv⟩
    match nv with
    | 0=>exact hn0 | 1=>exact hn1 | 2=>exact hn2 | 3=>exact hn3
    | 4=>exact hn4 | 5=>exact hn5 | 6=>exact hn6
  exact chkPRW_sound hrw i carry seen
theorem chkPMBlk_sound {wt : WordTable} {pm : PMBlk} {g m : Nat} {mb : MBlk}
    (hvalid : wt.rows.all (rawRowValid wt.W wt.B)=true)
    (hpart : pmBlkBeq (insertAll wt.W wt.B wt.rows) pm=true)
    (hchk : chkPMBlk g m pm mb=true)
    (i : Fin 7) (carry : Bool) (n : Fin 7) (inc : Bool) (t : Fin 5) (seen : Bool) :
    exactMat wt g m i carry n inc t seen ≤
    (mb.weight i carry n inc t seen : Rat) / (stepUnit : Rat):=by
  have hv : ∀ r ∈ wt.rows,rawRowValid wt.W wt.B r=true:=List.all_eq_true.mp hvalid
  have hpeq : insertAll wt.W wt.B wt.rows=pm:=pmBlkBeq_eq hpart
  have hmat:=sumPRLRat_insertAll_eq_exactMat wt.W wt.B g m wt.rows hv i carry n inc t seen
  have hpos:=insertAll_slot_pos wt.W wt.B wt.rows hv i carry n inc t seen
  rw [hpeq] at hmat hpos
  rw [← hmat]
  refine Rat.le_trans (evalPRL_sound i.val g m _ hpos) ?_
  exact rat_div_le_div_of_mul_le stepUnit_pos stepUnit_pos
    (Nat.mul_le_mul_right stepUnit (chkPMBlk_slot_le hchk i carry n inc t seen))
def chkOne (r0 r1 r2 r3 r4 : RW) (p0 p1 p2 p3 p4 : PSlice) (ca cb : Nat) : Bool :=
 let sa:=dotRWa r4 p4 (dotRWa r3 p3 (dotRWa r2 p2 (dotRWa r1 p1 (dotRWa r0 p0 0))))
 let sb:=dotRWb r4 p4 (dotRWb r3 p3 (dotRWb r2 p2 (dotRWb r1 p1 (dotRWb r0 p0 0))))
 Nat.ble sa (Nat.mul ca unitP) && Nat.ble sb (Nat.mul cb unitP)
def chkM7 (m0 m1 m2 m3 m4 : M7) (p0 p1 p2 p3 p4 : PSlice) (ca cb : S7) : Bool :=
 chkOne m0.r0 m1.r0 m2.r0 m3.r0 m4.r0 p0 p1 p2 p3 p4 (ca.get ⟨0,by decide⟩) (cb.get ⟨0,by decide⟩) &&
 chkOne m0.r1 m1.r1 m2.r1 m3.r1 m4.r1 p0 p1 p2 p3 p4 (ca.get ⟨1,by decide⟩) (cb.get ⟨1,by decide⟩) &&
 chkOne m0.r2 m1.r2 m2.r2 m3.r2 m4.r2 p0 p1 p2 p3 p4 (ca.get ⟨2,by decide⟩) (cb.get ⟨2,by decide⟩) &&
 chkOne m0.r3 m1.r3 m2.r3 m3.r3 m4.r3 p0 p1 p2 p3 p4 (ca.get ⟨3,by decide⟩) (cb.get ⟨3,by decide⟩) &&
 chkOne m0.r4 m1.r4 m2.r4 m3.r4 m4.r4 p0 p1 p2 p3 p4 (ca.get ⟨4,by decide⟩) (cb.get ⟨4,by decide⟩) &&
 chkOne m0.r5 m1.r5 m2.r5 m3.r5 m4.r5 p0 p1 p2 p3 p4 (ca.get ⟨5,by decide⟩) (cb.get ⟨5,by decide⟩) &&
 chkOne m0.r6 m1.r6 m2.r6 m3.r6 m4.r6 p0 p1 p2 p3 p4 (ca.get ⟨6,by decide⟩) (cb.get ⟨6,by decide⟩)
def chkM14 (m0 m1 m2 m3 m4 : M14) (p0 p1 p2 p3 p4 : PSlice) (c : C7) : Bool :=
 chkM7 m0.c0 m1.c0 m2.c0 m3.c0 m4.c0 p0 p1 p2 p3 p4 c.a0 c.b0 &&
 chkM7 m0.c1 m1.c1 m2.c1 m3.c1 m4.c1 p0 p1 p2 p3 p4 c.a1 c.b1
def chkSlice (b0 b1 b2 b3 b4 : MBlk) (prev0 prev1 prev2 prev3 prev4 : C7)
  (c0 c1 c2 c3 c4 : C7) : Bool :=
 let p0:=PSlice.ofC7 prev0
 let p1:=PSlice.ofC7 prev1
 let p2:=PSlice.ofC7 prev2
 let p3:=PSlice.ofC7 prev3
 let p4:=PSlice.ofC7 prev4
 chkM14 b0.t0 b1.t0 b2.t0 b3.t0 b4.t0 p0 p1 p2 p3 p4 c0 &&
 chkM14 b0.t1 b1.t1 b2.t1 b3.t1 b4.t1 p0 p1 p2 p3 p4 c1 &&
 chkM14 b0.t2 b1.t2 b2.t2 b3.t2 b4.t2 p0 p1 p2 p3 p4 c2 &&
 chkM14 b0.t3 b1.t3 b2.t3 b3.t3 b4.t3 p0 p1 p2 p3 p4 c3 &&
 chkM14 b0.t4 b1.t4 b2.t4 b3.t4 b4.t4 p0 p1 p2 p3 p4 c4
abbrev LayerTable:=Fin 5→ Fin 5→ Fin 5→ Fin 5→ C7
def LayerBound (scale : Nat) (L : LayerTable) (st : State→ Rat × Rat) : Prop :=
 ∀ (i : Fin 7) (carry : Bool) (t0 t1 t2 t3 : Fin 5),
  (st (i,carry,t0,t1,t2,t3)).1 ≤ ((L t0 t1 t2 t3).getA i carry : Rat) / (scale : Rat) ∧
  (st (i,carry,t0,t1,t2,t3)).2 ≤ ((L t0 t1 t2 t3).getB i carry : Rat) / (scale : Rat)
def MatDominates (wt : WordTable) (late : Bool)
  (M : Fin 5→ Fin 5→ Fin 5→ Fin 5→ MBlk) : Prop :=
 ∀ (t0 t1 t2 t3 : Fin 5) (i : Fin 7) (carry : Bool) (n : Fin 7) (inc : Bool)
  (t : Fin 5) (seen : Bool),
  exactMat wt (bandLow t0 + bandLow t1) (if late then 0 else bandHigh t2 + bandHigh t3)
   i carry n inc t seen ≤
  ((M t0 t1 t2 t3).weight i carry n inc t seen : Rat) / (stepUnit : Rat)
private theorem sum5_div_const (f : Fin 5→ Rat) (D : Rat) :
  sum5 (fun t=>f t / D)=sum5 f / D:=by
 unfold sum5; simp only [rat_div_add_div]
private theorem sum7_div_const (f : Fin 7→ Rat) (D : Rat) :
  sum7 (fun i=>f i / D)=sum7 f / D:=by
 unfold sum7; simp only [rat_div_add_div]
private theorem sumBool_div_const (f : Bool→ Rat) (D : Rat) :
  sumBool (fun b=>f b / D)=sumBool f / D:=by
 unfold sumBool; exact rat_div_add_div _ _ _
theorem chkSlice_sound {wt : WordTable} {late : Bool} {k : Nat}
    {M : Fin 5→ Fin 5→ Fin 5→ Fin 5→ MBlk}
    {Lprev Lnxt : LayerTable} {prev : State→ Rat × Rat}
    (hM : MatDominates wt late M)
    (hprev : LayerBound (layerScale k) Lprev prev)
    (hnn : ∀ s,0 ≤ (prev s).1∧0 ≤ (prev s).2)
    (t0 t1 t2 : Fin 5)
    (hchk : chkSlice
      (M t0 t1 t2 ⟨0,by decide⟩) (M t0 t1 t2 ⟨1,by decide⟩)
      (M t0 t1 t2 ⟨2,by decide⟩) (M t0 t1 t2 ⟨3,by decide⟩) (M t0 t1 t2 ⟨4,by decide⟩)
      (Lprev t0 t1 t2 ⟨0,by decide⟩) (Lprev t0 t1 t2 ⟨1,by decide⟩)
      (Lprev t0 t1 t2 ⟨2,by decide⟩) (Lprev t0 t1 t2 ⟨3,by decide⟩) (Lprev t0 t1 t2 ⟨4,by decide⟩)
      (Lnxt ⟨0,by decide⟩ t0 t1 t2) (Lnxt ⟨1,by decide⟩ t0 t1 t2)
      (Lnxt ⟨2,by decide⟩ t0 t1 t2) (Lnxt ⟨3,by decide⟩ t0 t1 t2) (Lnxt ⟨4,by decide⟩ t0 t1 t2)=true)
    (t : Fin 5) (n : Fin 7) (inc : Bool) :
    (exactStep wt late prev (n,inc,t,t0,t1,t2)).1 ≤
      ((Lnxt t t0 t1 t2).getA n inc : Rat) / (layerScale (k + 1) : Rat) ∧
    (exactStep wt late prev (n,inc,t,t0,t1,t2)).2 ≤
      ((Lnxt t t0 t1 t2).getB n inc : Rat) / (layerScale (k + 1) : Rat):=by
  unfold chkSlice at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨ht0,ht1⟩,ht2⟩,ht3⟩,ht4⟩
  have hm14 : chkM14
      ((M t0 t1 t2 ⟨0,by decide⟩).get t) ((M t0 t1 t2 ⟨1,by decide⟩).get t)
      ((M t0 t1 t2 ⟨2,by decide⟩).get t) ((M t0 t1 t2 ⟨3,by decide⟩).get t)
      ((M t0 t1 t2 ⟨4,by decide⟩).get t)
      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨0,by decide⟩)) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨1,by decide⟩))
      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨2,by decide⟩)) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨3,by decide⟩))
      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨4,by decide⟩)) (Lnxt t t0 t1 t2)=true:=by
    rcases t with ⟨tv,htv⟩
    match tv with | 0=>exact ht0 | 1=>exact ht1 | 2=>exact ht2 | 3=>exact ht3 | 4=>exact ht4
  simp only [chkM14,Bool.and_eq_true] at hm14
  have hm7 : chkM7
      (((M t0 t1 t2 ⟨0,by decide⟩).get t).get inc) (((M t0 t1 t2 ⟨1,by decide⟩).get t).get inc)
      (((M t0 t1 t2 ⟨2,by decide⟩).get t).get inc) (((M t0 t1 t2 ⟨3,by decide⟩).get t).get inc)
      (((M t0 t1 t2 ⟨4,by decide⟩).get t).get inc)
      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨0,by decide⟩)) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨1,by decide⟩))
      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨2,by decide⟩)) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨3,by decide⟩))
      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨4,by decide⟩))
      (if inc then (Lnxt t t0 t1 t2).a1 else (Lnxt t t0 t1 t2).a0)
      (if inc then (Lnxt t t0 t1 t2).b1 else (Lnxt t t0 t1 t2).b0)=true:=by
    cases inc; exact hm14.1; exact hm14.2
  simp only [chkM7,Bool.and_eq_true] at hm7
  rcases hm7 with ⟨⟨⟨⟨⟨⟨hn0,hn1⟩,hn2⟩,hn3⟩,hn4⟩,hn5⟩,hn6⟩
  have hone : chkOne
      ((((M t0 t1 t2 ⟨0,by decide⟩).get t).get inc).get n)
      ((((M t0 t1 t2 ⟨1,by decide⟩).get t).get inc).get n)
      ((((M t0 t1 t2 ⟨2,by decide⟩).get t).get inc).get n)
      ((((M t0 t1 t2 ⟨3,by decide⟩).get t).get inc).get n)
      ((((M t0 t1 t2 ⟨4,by decide⟩).get t).get inc).get n)
      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨0,by decide⟩)) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨1,by decide⟩))
      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨2,by decide⟩)) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨3,by decide⟩))
      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨4,by decide⟩))
      ((Lnxt t t0 t1 t2).getA n inc) ((Lnxt t t0 t1 t2).getB n inc)=true:=by
    have hA : (if inc then (Lnxt t t0 t1 t2).a1 else (Lnxt t t0 t1 t2).a0).get n =
        (Lnxt t t0 t1 t2).getA n inc:=by cases inc <;> rfl
    have hB : (if inc then (Lnxt t t0 t1 t2).b1 else (Lnxt t t0 t1 t2).b0).get n =
        (Lnxt t t0 t1 t2).getB n inc:=by cases inc <;> rfl
    rw [← hA,← hB]
    rcases n with ⟨nv,hnv⟩
    match nv with
    | 0=>exact hn0 | 1=>exact hn1 | 2=>exact hn2 | 3=>exact hn3
    | 4=>exact hn4 | 5=>exact hn5 | 6=>exact hn6
  unfold chkOne at hone
  dsimp only at hone
  simp only [Bool.and_eq_true,Nat.ble_eq] at hone
  have hden_eq : layerScale k * stepUnit=layerScale (k + 1) * unitP:=layerScale_mul_stepUnit k
  have hden_pos : 0 < layerScale k * stepUnit:=Nat.mul_pos (layerScale_pos k) stepUnit_pos
  have hsc_pos : 0 < layerScale (k + 1):=layerScale_pos (k + 1)
  constructor
  ·
    have hstepA :
        (exactStep wt late prev (n,inc,t,t0,t1,t2)).1 ≤
        sum5 (fun t3=>sum7 (fun i=>sumBool (fun carry =>
          (((Lprev t0 t1 t2 t3).getA i carry : Rat) *
            ((M t0 t1 t2 t3).weight i carry n inc t false : Rat)) /
          ((layerScale k * stepUnit : Nat) : Rat)))):=by
      unfold exactStep
      apply sum5_le; intro t3
      apply sum7_le; intro i
      apply sumBool_le; intro carry
      have h1:=rat_mul_le_mul (hnn _).1 (exactMat_nonneg ..)
        (hprev i carry t0 t1 t2 t3).1 (hM t0 t1 t2 t3 i carry n inc t false)
      rw [rat_mul_div_mul,← Rat.natCast_mul (layerScale k) stepUnit] at h1
      exact h1
    refine Rat.le_trans hstepA ?_
    simp only [sumBool_div_const,sum7_div_const,sum5_div_const]
    have hsumA_eq :
        sum5 (fun t3=>sum7 (fun i=>sumBool (fun carry =>
          ((Lprev t0 t1 t2 t3).getA i carry : Rat) *
          ((M t0 t1 t2 t3).weight i carry n inc t false : Rat)))) =
        (dotRWa ((((M t0 t1 t2 ⟨4, by decide⟩).get t).get inc).get n)
                (PSlice.ofC7 (Lprev t0 t1 t2 ⟨4,by decide⟩))
          (dotRWa ((((M t0 t1 t2 ⟨3, by decide⟩).get t).get inc).get n)
                  (PSlice.ofC7 (Lprev t0 t1 t2 ⟨3,by decide⟩))
            (dotRWa ((((M t0 t1 t2 ⟨2, by decide⟩).get t).get inc).get n)
                    (PSlice.ofC7 (Lprev t0 t1 t2 ⟨2,by decide⟩))
              (dotRWa ((((M t0 t1 t2 ⟨1, by decide⟩).get t).get inc).get n)
                      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨1,by decide⟩))
                (dotRWa ((((M t0 t1 t2 ⟨0, by decide⟩).get t).get inc).get n)
                        (PSlice.ofC7 (Lprev t0 t1 t2 ⟨0,by decide⟩)) 0)))) : Rat):=by
      simp only [dotRWa_rat,sum5,MBlk.weight]
      change _=(0 : Rat) + _ + _ + _ + _ + _
      rw [Rat.zero_add]
    rw [hsumA_eq]
    apply rat_div_le_div_of_mul_le hden_pos hsc_pos
    rw [hden_eq]
    have hmul :
        dotRWa ((((M t0 t1 t2 ⟨4, by decide⟩).get t).get inc).get n)
               (PSlice.ofC7 (Lprev t0 t1 t2 ⟨4,by decide⟩))
          (dotRWa ((((M t0 t1 t2 ⟨3, by decide⟩).get t).get inc).get n)
                  (PSlice.ofC7 (Lprev t0 t1 t2 ⟨3,by decide⟩))
            (dotRWa ((((M t0 t1 t2 ⟨2, by decide⟩).get t).get inc).get n)
                    (PSlice.ofC7 (Lprev t0 t1 t2 ⟨2,by decide⟩))
              (dotRWa ((((M t0 t1 t2 ⟨1, by decide⟩).get t).get inc).get n)
                      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨1,by decide⟩))
                (dotRWa ((((M t0 t1 t2 ⟨0, by decide⟩).get t).get inc).get n)
                        (PSlice.ofC7 (Lprev t0 t1 t2 ⟨0,by decide⟩)) 0)))) * layerScale (k + 1) ≤
        ((Lnxt t t0 t1 t2).getA n inc * unitP) * layerScale (k + 1) :=
      Nat.mul_le_mul_right _ hone.1
    have hrhs : ((Lnxt t t0 t1 t2).getA n inc * unitP) * layerScale (k + 1) =
        (Lnxt t t0 t1 t2).getA n inc * (layerScale (k + 1) * unitP):=by
      rw [Nat.mul_assoc,Nat.mul_comm unitP (layerScale (k + 1))]
    rw [← hrhs]; exact hmul
  ·
    have hstepB :
        (exactStep wt late prev (n,inc,t,t0,t1,t2)).2 ≤
        sum5 (fun t3=>sum7 (fun i=>sumBool (fun carry =>
          (((Lprev t0 t1 t2 t3).getB i carry : Rat) *
              ((M t0 t1 t2 t3).weight i carry n inc t false : Rat) +
            (((Lprev t0 t1 t2 t3).getA i carry : Rat) +
              ((Lprev t0 t1 t2 t3).getB i carry : Rat)) *
              ((M t0 t1 t2 t3).weight i carry n inc t true : Rat)) /
          ((layerScale k * stepUnit : Nat) : Rat)))):=by
      unfold exactStep
      apply sum5_le; intro t3
      apply sum7_le; intro i
      apply sumBool_le; intro carry
      have h1:=rat_mul_le_mul (hnn _).2 (exactMat_nonneg ..)
        (hprev i carry t0 t1 t2 t3).2 (hM t0 t1 t2 t3 i carry n inc t false)
      have h2:=rat_mul_le_mul (rat_add_nonneg (hnn _).1 (hnn _).2) (exactMat_nonneg ..)
        (rat_add_le_add (hprev i carry t0 t1 t2 t3).1 (hprev i carry t0 t1 t2 t3).2)
        (hM t0 t1 t2 t3 i carry n inc t true)
      rw [rat_div_add_div] at h2
      rw [rat_mul_div_mul,← Rat.natCast_mul (layerScale k) stepUnit] at h1 h2
      have h12:=rat_add_le_add h1 h2
      rwa [rat_div_add_div] at h12
    refine Rat.le_trans hstepB ?_
    simp only [sumBool_div_const,sum7_div_const,sum5_div_const]
    have hsumB_eq :
        sum5 (fun t3=>sum7 (fun i=>sumBool (fun carry =>
          ((Lprev t0 t1 t2 t3).getB i carry : Rat) *
            ((M t0 t1 t2 t3).weight i carry n inc t false : Rat) +
          (((Lprev t0 t1 t2 t3).getA i carry : Rat) +
            ((Lprev t0 t1 t2 t3).getB i carry : Rat)) *
            ((M t0 t1 t2 t3).weight i carry n inc t true : Rat)))) =
        (dotRWb ((((M t0 t1 t2 ⟨4, by decide⟩).get t).get inc).get n)
                (PSlice.ofC7 (Lprev t0 t1 t2 ⟨4,by decide⟩))
          (dotRWb ((((M t0 t1 t2 ⟨3, by decide⟩).get t).get inc).get n)
                  (PSlice.ofC7 (Lprev t0 t1 t2 ⟨3,by decide⟩))
            (dotRWb ((((M t0 t1 t2 ⟨2, by decide⟩).get t).get inc).get n)
                    (PSlice.ofC7 (Lprev t0 t1 t2 ⟨2,by decide⟩))
              (dotRWb ((((M t0 t1 t2 ⟨1, by decide⟩).get t).get inc).get n)
                      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨1,by decide⟩))
                (dotRWb ((((M t0 t1 t2 ⟨0, by decide⟩).get t).get inc).get n)
                        (PSlice.ofC7 (Lprev t0 t1 t2 ⟨0,by decide⟩)) 0)))) : Rat):=by
      simp only [dotRWb_rat,sum5,MBlk.weight]
      change _=(0 : Rat) + _ + _ + _ + _ + _
      rw [Rat.zero_add]
    rw [hsumB_eq]
    apply rat_div_le_div_of_mul_le hden_pos hsc_pos
    rw [hden_eq]
    have hmul :
        dotRWb ((((M t0 t1 t2 ⟨4, by decide⟩).get t).get inc).get n)
               (PSlice.ofC7 (Lprev t0 t1 t2 ⟨4,by decide⟩))
          (dotRWb ((((M t0 t1 t2 ⟨3, by decide⟩).get t).get inc).get n)
                  (PSlice.ofC7 (Lprev t0 t1 t2 ⟨3,by decide⟩))
            (dotRWb ((((M t0 t1 t2 ⟨2, by decide⟩).get t).get inc).get n)
                    (PSlice.ofC7 (Lprev t0 t1 t2 ⟨2,by decide⟩))
              (dotRWb ((((M t0 t1 t2 ⟨1, by decide⟩).get t).get inc).get n)
                      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨1,by decide⟩))
                (dotRWb ((((M t0 t1 t2 ⟨0, by decide⟩).get t).get inc).get n)
                        (PSlice.ofC7 (Lprev t0 t1 t2 ⟨0,by decide⟩)) 0)))) * layerScale (k + 1) ≤
        ((Lnxt t t0 t1 t2).getB n inc * unitP) * layerScale (k + 1) :=
      Nat.mul_le_mul_right _ hone.2
    have hrhs : ((Lnxt t t0 t1 t2).getB n inc * unitP) * layerScale (k + 1) =
        (Lnxt t t0 t1 t2).getB n inc * (layerScale (k + 1) * unitP):=by
      rw [Nat.mul_assoc,Nat.mul_comm unitP (layerScale (k + 1))]
    rw [← hrhs]; exact hmul
theorem exactStep_zero_of_prev_zero {wt : WordTable} {late : Bool} {k : Nat}
    {Lprev Lnxt : LayerTable} {prev : State→ Rat × Rat}
    (hprev : LayerBound (layerScale k) Lprev prev)
    (hnn : ∀ s,0 ≤ (prev s).1∧0 ≤ (prev s).2)
    (t0 t1 t2 : Fin 5)
    (hzero : ∀ t3 : Fin 5,Lprev t0 t1 t2 t3=C7.zero)
    (t : Fin 5) (n : Fin 7) (inc : Bool) :
    (exactStep wt late prev (n,inc,t,t0,t1,t2)).1 ≤
      ((Lnxt t t0 t1 t2).getA n inc : Rat) / (layerScale (k + 1) : Rat) ∧
    (exactStep wt late prev (n,inc,t,t0,t1,t2)).2 ≤
      ((Lnxt t t0 t1 t2).getB n inc : Rat) / (layerScale (k + 1) : Rat):=by
  have hp0 : ∀ t3 i carry,(prev (i,carry,t0,t1,t2,t3)).1=0 ∧
      (prev (i,carry,t0,t1,t2,t3)).2=0:=by
    intro t3 i carry
    have hb:=hprev i carry t0 t1 t2 t3
    have hnn' := hnn (i, carry, t0, t1, t2, t3)
    rw [hzero t3] at hb
    have hA0 : C7.zero.getA i carry=0:=by cases carry <;> rfl
    have hB0 : C7.zero.getB i carry=0:=by cases carry <;> rfl
    rw [hA0,hB0] at hb
    have hz : ((0 : Nat) : Rat) / (layerScale k : Rat)=0:=by
      change (0 : Rat) / (layerScale k : Rat)=0; exact rat_zero_div _
    rw [hz] at hb
    exact ⟨by grind,by grind⟩
  have hsum0 : (exactStep wt late prev (n,inc,t,t0,t1,t2)).1=0 ∧
      (exactStep wt late prev (n,inc,t,t0,t1,t2)).2=0:=by
    unfold exactStep
    constructor
    · have h1 : (fun t3=>sum7 (fun i=>sumBool (fun carry =>
          (prev (i,carry,t0,t1,t2,t3)).1 *
          exactMat wt (bandLow t0 + bandLow t1) (if late then 0 else bandHigh t2 + bandHigh t3)
            i carry n inc t false)))=fun _=>(0 : Rat):=by
        funext t3
        have h2 : (fun i=>sumBool (fun carry =>
            (prev (i,carry,t0,t1,t2,t3)).1 *
            exactMat wt (bandLow t0 + bandLow t1) (if late then 0 else bandHigh t2 + bandHigh t3)
              i carry n inc t false))=fun _=>(0 : Rat):=by
          funext i; unfold sumBool; dsimp only; rw [(hp0 t3 i false).1,(hp0 t3 i true).1]
          simp only [Rat.zero_mul]; decide +kernel
        rw [h2]; unfold sum7; decide +kernel
      dsimp only; rw [h1]; unfold sum5; decide +kernel
    · have h1 : (fun t3=>sum7 (fun i=>sumBool (fun carry =>
          (prev (i,carry,t0,t1,t2,t3)).2 *
            exactMat wt (bandLow t0 + bandLow t1) (if late then 0 else bandHigh t2 + bandHigh t3)
              i carry n inc t false +
          ((prev (i,carry,t0,t1,t2,t3)).1 + (prev (i,carry,t0,t1,t2,t3)).2) *
            exactMat wt (bandLow t0 + bandLow t1) (if late then 0 else bandHigh t2 + bandHigh t3)
              i carry n inc t true)))=fun _=>(0 : Rat):=by
        funext t3
        have h2 : (fun i=>sumBool (fun carry =>
            (prev (i,carry,t0,t1,t2,t3)).2 *
              exactMat wt (bandLow t0 + bandLow t1) (if late then 0 else bandHigh t2 + bandHigh t3)
                i carry n inc t false +
            ((prev (i,carry,t0,t1,t2,t3)).1 + (prev (i,carry,t0,t1,t2,t3)).2) *
              exactMat wt (bandLow t0 + bandLow t1) (if late then 0 else bandHigh t2 + bandHigh t3)
                i carry n inc t true))=fun _=>(0 : Rat):=by
          funext i; unfold sumBool; dsimp only
          rw [(hp0 t3 i false).1,(hp0 t3 i false).2,(hp0 t3 i true).1,(hp0 t3 i true).2]
          simp only [Rat.zero_add,Rat.zero_mul]
        rw [h2]; unfold sum7; decide +kernel
      dsimp only; rw [h1]; unfold sum5; decide +kernel
  rw [hsum0.1,hsum0.2]
  exact ⟨rat_natCast_div_nonneg _ _,rat_natCast_div_nonneg _ _⟩
theorem chkSlice_sound_at {wt : WordTable} {late : Bool} {k : Nat}
    {b0 b1 b2 b3 b4 : MBlk}
    {Lprev Lnxt : LayerTable} {prev : State→ Rat × Rat}
    (t0 t1 t2 : Fin 5)
    (hM : ∀ (t3 : Fin 5) (i : Fin 7) (carry : Bool) (n : Fin 7) (inc : Bool)
      (t : Fin 5) (seen : Bool),
      exactMat wt (bandLow t0 + bandLow t1) (if late then 0 else bandHigh t2 + bandHigh t3)
        i carry n inc t seen ≤
      ((match t3 with
        | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4).weight
        i carry n inc t seen : Rat) / (stepUnit : Rat))
    (hprev : LayerBound (layerScale k) Lprev prev)
    (hnn : ∀ s,0 ≤ (prev s).1∧0 ≤ (prev s).2)
    (hchk : chkSlice b0 b1 b2 b3 b4
      (Lprev t0 t1 t2 ⟨0,by decide⟩) (Lprev t0 t1 t2 ⟨1,by decide⟩)
      (Lprev t0 t1 t2 ⟨2,by decide⟩) (Lprev t0 t1 t2 ⟨3,by decide⟩) (Lprev t0 t1 t2 ⟨4,by decide⟩)
      (Lnxt ⟨0,by decide⟩ t0 t1 t2) (Lnxt ⟨1,by decide⟩ t0 t1 t2)
      (Lnxt ⟨2,by decide⟩ t0 t1 t2) (Lnxt ⟨3,by decide⟩ t0 t1 t2) (Lnxt ⟨4,by decide⟩ t0 t1 t2)=true)
    (t : Fin 5) (n : Fin 7) (inc : Bool) :
    (exactStep wt late prev (n,inc,t,t0,t1,t2)).1 ≤
      ((Lnxt t t0 t1 t2).getA n inc : Rat) / (layerScale (k + 1) : Rat) ∧
    (exactStep wt late prev (n,inc,t,t0,t1,t2)).2 ≤
      ((Lnxt t t0 t1 t2).getB n inc : Rat) / (layerScale (k + 1) : Rat):=by
  let M : Fin 5 → Fin 5 → Fin 5 → Fin 5 → MBlk := fun _ _ _ t3 =>
    match t3 with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4
  unfold chkSlice at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨ht0,ht1⟩,ht2⟩,ht3⟩,ht4⟩
  have hm14 : chkM14 (b0.get t) (b1.get t) (b2.get t) (b3.get t) (b4.get t)
      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨0,by decide⟩)) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨1,by decide⟩))
      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨2,by decide⟩)) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨3,by decide⟩))
      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨4,by decide⟩)) (Lnxt t t0 t1 t2)=true:=by
    rcases t with ⟨tv,htv⟩
    match tv with | 0=>exact ht0 | 1=>exact ht1 | 2=>exact ht2 | 3=>exact ht3 | 4=>exact ht4
  simp only [chkM14,Bool.and_eq_true] at hm14
  have hm7 : chkM7 ((b0.get t).get inc) ((b1.get t).get inc) ((b2.get t).get inc)
      ((b3.get t).get inc) ((b4.get t).get inc)
      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨0,by decide⟩)) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨1,by decide⟩))
      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨2,by decide⟩)) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨3,by decide⟩))
      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨4,by decide⟩))
      (if inc then (Lnxt t t0 t1 t2).a1 else (Lnxt t t0 t1 t2).a0)
      (if inc then (Lnxt t t0 t1 t2).b1 else (Lnxt t t0 t1 t2).b0)=true:=by
    cases inc; exact hm14.1; exact hm14.2
  simp only [chkM7,Bool.and_eq_true] at hm7
  rcases hm7 with ⟨⟨⟨⟨⟨⟨hn0,hn1⟩,hn2⟩,hn3⟩,hn4⟩,hn5⟩,hn6⟩
  have hone : chkOne (((b0.get t).get inc).get n) (((b1.get t).get inc).get n)
      (((b2.get t).get inc).get n) (((b3.get t).get inc).get n) (((b4.get t).get inc).get n)
      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨0,by decide⟩)) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨1,by decide⟩))
      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨2,by decide⟩)) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨3,by decide⟩))
      (PSlice.ofC7 (Lprev t0 t1 t2 ⟨4,by decide⟩))
      ((Lnxt t t0 t1 t2).getA n inc) ((Lnxt t t0 t1 t2).getB n inc)=true:=by
    have hA : (if inc then (Lnxt t t0 t1 t2).a1 else (Lnxt t t0 t1 t2).a0).get n =
        (Lnxt t t0 t1 t2).getA n inc:=by cases inc <;> rfl
    have hB : (if inc then (Lnxt t t0 t1 t2).b1 else (Lnxt t t0 t1 t2).b0).get n =
        (Lnxt t t0 t1 t2).getB n inc:=by cases inc <;> rfl
    rw [← hA,← hB]
    rcases n with ⟨nv,hnv⟩
    match nv with
    | 0=>exact hn0 | 1=>exact hn1 | 2=>exact hn2 | 3=>exact hn3
    | 4=>exact hn4 | 5=>exact hn5 | 6=>exact hn6
  unfold chkOne at hone; dsimp only at hone
  simp only [Bool.and_eq_true,Nat.ble_eq] at hone
  have hden_eq:=layerScale_mul_stepUnit k
  have hden_pos:=Nat.mul_pos (layerScale_pos k) stepUnit_pos
  have hsc_pos:=layerScale_pos (k + 1)
  constructor
  · have hstepA : (exactStep wt late prev (n,inc,t,t0,t1,t2)).1 ≤
        sum5 (fun t3=>sum7 (fun i=>sumBool (fun carry =>
          (((Lprev t0 t1 t2 t3).getA i carry : Rat) *
            ((M t0 t1 t2 t3).weight i carry n inc t false : Rat)) /
          ((layerScale k * stepUnit : Nat) : Rat)))):=by
      unfold exactStep; apply sum5_le; intro t3; apply sum7_le; intro i; apply sumBool_le; intro carry
      have h1:=rat_mul_le_mul (hnn _).1 (exactMat_nonneg ..)
        (hprev i carry t0 t1 t2 t3).1 (hM t3 i carry n inc t false)
      rw [rat_mul_div_mul,← Rat.natCast_mul (layerScale k) stepUnit] at h1; exact h1
    refine Rat.le_trans hstepA ?_
    simp only [sumBool_div_const,sum7_div_const,sum5_div_const]
    have hsumA_eq :
        sum5 (fun t3=>sum7 (fun i=>sumBool (fun carry =>
          ((Lprev t0 t1 t2 t3).getA i carry : Rat) *
          ((M t0 t1 t2 t3).weight i carry n inc t false : Rat)))) =
        (dotRWa (((b4.get t).get inc).get n) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨4, by decide⟩))
          (dotRWa (((b3.get t).get inc).get n) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨3, by decide⟩))
            (dotRWa (((b2.get t).get inc).get n) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨2, by decide⟩))
              (dotRWa (((b1.get t).get inc).get n) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨1, by decide⟩))
                (dotRWa (((b0.get t).get inc).get n) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨0,by decide⟩)) 0)))) : Rat):=by
      simp only [dotRWa_rat,sum5,M,MBlk.weight]
      change _=(0 : Rat) + _ + _ + _ + _ + _
      rw [Rat.zero_add]
    rw [hsumA_eq]
    apply rat_div_le_div_of_mul_le hden_pos hsc_pos
    rw [hden_eq]
    have hmul:=Nat.mul_le_mul_right (layerScale (k + 1)) hone.1
    have hrhs : ((Lnxt t t0 t1 t2).getA n inc * unitP) * layerScale (k + 1) =
        (Lnxt t t0 t1 t2).getA n inc * (layerScale (k + 1) * unitP):=by
      rw [Nat.mul_assoc,Nat.mul_comm unitP (layerScale (k + 1))]
    rw [← hrhs]; exact hmul
  · have hstepB : (exactStep wt late prev (n,inc,t,t0,t1,t2)).2 ≤
        sum5 (fun t3=>sum7 (fun i=>sumBool (fun carry =>
          (((Lprev t0 t1 t2 t3).getB i carry : Rat) *
              ((M t0 t1 t2 t3).weight i carry n inc t false : Rat) +
            (((Lprev t0 t1 t2 t3).getA i carry : Rat) +
              ((Lprev t0 t1 t2 t3).getB i carry : Rat)) *
              ((M t0 t1 t2 t3).weight i carry n inc t true : Rat)) /
          ((layerScale k * stepUnit : Nat) : Rat)))):=by
      unfold exactStep; apply sum5_le; intro t3; apply sum7_le; intro i; apply sumBool_le; intro carry
      have h1:=rat_mul_le_mul (hnn _).2 (exactMat_nonneg ..)
        (hprev i carry t0 t1 t2 t3).2 (hM t3 i carry n inc t false)
      have h2:=rat_mul_le_mul (rat_add_nonneg (hnn _).1 (hnn _).2) (exactMat_nonneg ..)
        (rat_add_le_add (hprev i carry t0 t1 t2 t3).1 (hprev i carry t0 t1 t2 t3).2)
        (hM t3 i carry n inc t true)
      rw [rat_div_add_div] at h2
      rw [rat_mul_div_mul,← Rat.natCast_mul (layerScale k) stepUnit] at h1 h2
      have h12:=rat_add_le_add h1 h2
      rwa [rat_div_add_div] at h12
    refine Rat.le_trans hstepB ?_
    simp only [sumBool_div_const,sum7_div_const,sum5_div_const]
    have hsumB_eq :
        sum5 (fun t3=>sum7 (fun i=>sumBool (fun carry =>
          ((Lprev t0 t1 t2 t3).getB i carry : Rat) *
            ((M t0 t1 t2 t3).weight i carry n inc t false : Rat) +
          (((Lprev t0 t1 t2 t3).getA i carry : Rat) +
            ((Lprev t0 t1 t2 t3).getB i carry : Rat)) *
            ((M t0 t1 t2 t3).weight i carry n inc t true : Rat)))) =
        (dotRWb (((b4.get t).get inc).get n) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨4, by decide⟩))
          (dotRWb (((b3.get t).get inc).get n) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨3, by decide⟩))
            (dotRWb (((b2.get t).get inc).get n) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨2, by decide⟩))
              (dotRWb (((b1.get t).get inc).get n) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨1, by decide⟩))
                (dotRWb (((b0.get t).get inc).get n) (PSlice.ofC7 (Lprev t0 t1 t2 ⟨0,by decide⟩)) 0)))) : Rat):=by
      simp only [dotRWb_rat,sum5,M,MBlk.weight]
      change _=(0 : Rat) + _ + _ + _ + _ + _
      rw [Rat.zero_add]
    rw [hsumB_eq]
    apply rat_div_le_div_of_mul_le hden_pos hsc_pos
    rw [hden_eq]
    have hmul:=Nat.mul_le_mul_right (layerScale (k + 1)) hone.2
    have hrhs : ((Lnxt t t0 t1 t2).getB n inc * unitP) * layerScale (k + 1) =
        (Lnxt t t0 t1 t2).getB n inc * (layerScale (k + 1) * unitP):=by
      rw [Nat.mul_assoc,Nat.mul_comm unitP (layerScale (k + 1))]
    rw [← hrhs]; exact hmul
def initLayer : LayerTable:=fun t0 t1 t2 t3 =>
 if t0.val=0∧t1.val=0∧t2.val=0∧t3.val=0 then
  ⟨.nz unitP 0 0 0 0 0 0,.z,.z,.z⟩
 else C7.zero
theorem initLayer_sound : LayerBound (layerScale 0) initLayer initState:=by
 intro i carry t0 t1 t2 t3
 rw [layerScale_zero]
 unfold initState initLayer
 by_cases h0 : t0.val=0∧t1.val=0∧t2.val=0∧t3.val=0
 · rw [if_pos h0]
   by_cases hic : i.val=0∧carry=false
   · have heq : (i,carry,t0,t1,t2,t3) =
         (⟨0,by decide⟩,false,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩):=by
       rcases i with ⟨iv,hi⟩; rcases t0 with ⟨a0,ha0⟩; rcases t1 with ⟨a1,ha1⟩
       rcases t2 with ⟨a2,ha2⟩; rcases t3 with ⟨a3,ha3⟩
       simp only [Prod.mk.injEq,Fin.mk.injEq]
       exact ⟨hic.1,hic.2,h0.1,h0.2.1,h0.2.2.1,h0.2.2.2⟩
     rw [if_pos heq]
     have hA : (C7.mk (.nz unitP 0 0 0 0 0 0) .z .z .z).getA i carry=unitP:=by
       rcases i with ⟨iv,hi⟩; rcases hic with ⟨rfl,rfl⟩; rfl
     have hB : (C7.mk (.nz unitP 0 0 0 0 0 0) .z .z .z).getB i carry=0:=by
       cases carry <;> rfl
     rw [hA,hB]
     have hu : (unitP : Rat) / (unitP : Rat)=1 :=
       rat_div_self (Rat.ne_of_gt (Rat.natCast_pos.mpr unitP_pos))
     rw [hu]; exact ⟨Rat.le_refl,by decide +kernel⟩
   · have hne : (i,carry,t0,t1,t2,t3) ≠
         (⟨0,by decide⟩,false,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩):=by
       intro heq
       have h1:=congrArg (fun x=>x.1.val) heq
       have h2:=congrArg (fun x=>x.2.1) heq
       exact hic ⟨h1,h2⟩
     rw [if_neg hne]
     exact ⟨rat_natCast_div_nonneg _ _,rat_natCast_div_nonneg _ _⟩
 · rw [if_neg h0]
   have hne : (i,carry,t0,t1,t2,t3) ≠
       (⟨0,by decide⟩,false,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩):=by
     intro heq
     exact h0 ⟨congrArg (fun x=>x.2.2.1.val) heq,congrArg (fun x=>x.2.2.2.1.val) heq,
       congrArg (fun x=>x.2.2.2.2.1.val) heq,congrArg (fun x=>x.2.2.2.2.2.val) heq⟩
   rw [if_neg hne]
   exact ⟨rat_natCast_div_nonneg _ _,rat_natCast_div_nonneg _ _⟩
def rootsCeil64 (prefix6 : Nat→ Nat→ Nat) (q n t : Nat) : Nat :=
 if Nat.ble 6 n then rootUnit
 else
  let len:=Nat.sub q n
  let ws:=mixWeights len t
  let vNum:=mixDot prefix6 n 0 ws
  let vDen:=Nat.mul (Nat.pow 2 192) (Nat.pow 1024 len)
  let cNum:=if Nat.beq n 0 then Nat.mul (Nat.mul t guardEps) (Nat.add q t) else Nat.mul t guardEps
  let cDen:=if Nat.beq n 0 then 1024 * 9306 * 1024 else 1024 * 9306
  let top:=Nat.add (Nat.mul vNum cDen) (Nat.mul cNum vDen)
  let bot:=Nat.mul vDen cDen
  let val:=ceilDiv (Nat.mul top rootUnit) bot
  if Nat.ble rootUnit val then rootUnit else val
theorem rootsFormula_le_rootsCeil64 (prefix6 : Nat→ Nat→ Nat) (q n t : Nat) :
   rootsFormula prefix6 q n t ≤ (rootsCeil64 prefix6 q n t : Rat) / (rootUnit : Rat):=by
 unfold rootsFormula rootsCeil64
 by_cases h6 : 6 ≤ n
 · rw [if_pos h6,if_pos (Nat.ble_eq.mpr h6)]
   rw [rat_div_self (Rat.ne_of_gt (Rat.natCast_pos.mpr rootUnit_pos))]
   exact Rat.le_refl
 · have hbf : Nat.ble 6 n=false:=by
     cases hb : Nat.ble 6 n
     · rfl
     · exact False.elim (h6 (Nat.ble_eq.mp hb))
   rw [if_neg h6,hbf]
   simp only [Bool.false_eq_true,↓reduceIte]
   let len:=Nat.sub q n
   let vNum:=mixDot prefix6 n 0 (mixWeights len t)
   let vDen:=Nat.mul (Nat.pow 2 192) (Nat.pow 1024 len)
   let cNum:=if Nat.beq n 0 then Nat.mul (Nat.mul t guardEps) (Nat.add q t) else Nat.mul t guardEps
   let cDen:=if Nat.beq n 0 then 1024 * 9306 * 1024 else 1024 * 9306
   have hvDen_pos : 0 < vDen:=Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
   have hcDen_pos : 0 < cDen:=by
     dsimp only [cDen]; split <;> decide
   have hbot_pos : 0 < Nat.mul vDen cDen:=Nat.mul_pos hvDen_pos hcDen_pos
   have hsum_eq :
       (vNum : Rat) / (vDen : Rat) +
         (if n=0 then ((Nat.mul (Nat.mul t guardEps) (Nat.add q t) : Nat) : Rat) /
                         ((1024 * 9306 * 1024 : Nat) : Rat)
          else ((Nat.mul t guardEps : Nat) : Rat) / ((1024 * 9306 : Nat) : Rat)) =
       ((Nat.add (Nat.mul vNum cDen) (Nat.mul cNum vDen) : Nat) : Rat) /
         ((Nat.mul vDen cDen : Nat) : Rat):=by
     have hc_eq :
         (if n=0 then ((Nat.mul (Nat.mul t guardEps) (Nat.add q t) : Nat) : Rat) /
                         ((1024 * 9306 * 1024 : Nat) : Rat)
          else ((Nat.mul t guardEps : Nat) : Rat) / ((1024 * 9306 : Nat) : Rat)) =
         (cNum : Rat) / (cDen : Rat):=by
       dsimp only [cNum,cDen]
       by_cases hn0 : n=0
       · simp [hn0]
       · have hbf0 : Nat.beq n 0=false:=by
           cases hb : Nat.beq n 0
           · rfl
           · exact False.elim (hn0 (Nat.beq_eq.mp hb))
         simp [hn0,hbf0]
     rw [hc_eq]
     have hvne : (vDen : Rat) ≠ 0:=Rat.ne_of_gt (Rat.natCast_pos.mpr hvDen_pos)
     have hcne : (cDen : Rat) ≠ 0:=Rat.ne_of_gt (Rat.natCast_pos.mpr hcDen_pos)
     change (vNum : Rat) / (vDen : Rat) + (cNum : Rat) / (cDen : Rat) =
       ((vNum * cDen + cNum * vDen : Nat) : Rat) / ((vDen * cDen : Nat) : Rat)
     rw [rat_div_mul_cancel (a:=(vNum : Rat)) (b:=(vDen : Rat)) hcne,
         rat_div_mul_cancel (a:=(cNum : Rat)) (b:=(cDen : Rat)) hvne,
         Rat.mul_comm (cDen : Rat) (vDen : Rat),rat_div_add_div,
         ← Rat.natCast_mul vNum cDen,← Rat.natCast_mul cNum vDen,
         ← Rat.natCast_add,← Rat.natCast_mul vDen cDen]
   change min 1 ((vNum : Rat) / (vDen : Rat) + _) ≤ _
   rw [hsum_eq]
   by_cases hcap : rootUnit ≤ ceilDiv (Nat.mul (Nat.add (Nat.mul vNum cDen) (Nat.mul cNum vDen)) rootUnit) (Nat.mul vDen cDen)
   · have hble : Nat.ble rootUnit (ceilDiv (Nat.mul (Nat.add (Nat.mul vNum cDen) (Nat.mul cNum vDen)) rootUnit) (Nat.mul vDen cDen))=true :=
       Nat.ble_eq.mpr hcap
     rw [if_pos hble,rat_div_self (Rat.ne_of_gt (Rat.natCast_pos.mpr rootUnit_pos))]
     change (if (1 : Rat) ≤ _ then (1 : Rat) else _) ≤ 1
     split
     · exact Rat.le_refl
     · grind
   · have hbf2 : Nat.ble rootUnit (ceilDiv (Nat.mul (Nat.add (Nat.mul vNum cDen) (Nat.mul cNum vDen)) rootUnit) (Nat.mul vDen cDen))=false:=by
       cases hb : Nat.ble rootUnit (ceilDiv (Nat.mul (Nat.add (Nat.mul vNum cDen) (Nat.mul cNum vDen)) rootUnit) (Nat.mul vDen cDen))
       · rfl
       · exact False.elim (hcap (Nat.ble_eq.mp hb))
     rw [hbf2]
     simp only [Bool.false_eq_true,↓reduceIte]
     have hmin_r : ∀ a b : Rat,min a b ≤ b:=by
       intro a b; change (if a ≤ b then a else b) ≤ b; split <;> grind
     exact Rat.le_trans (hmin_r _ _) (div_le_ceilDiv_div hbot_pos rootUnit_pos)
def sum5Nat (f : Fin 5→ Nat) : Nat :=
 Nat.add (Nat.add (Nat.add (Nat.add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩))
   (f ⟨2,by decide⟩)) (f ⟨3,by decide⟩)) (f ⟨4,by decide⟩)
def sum7Nat (f : Fin 7→ Nat) : Nat :=
 Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩))
   (f ⟨2,by decide⟩)) (f ⟨3,by decide⟩)) (f ⟨4,by decide⟩)) (f ⟨5,by decide⟩)) (f ⟨6,by decide⟩)
private theorem sum5_natCast (f : Fin 5→ Nat) :
  sum5 (fun t=>(f t : Rat))=(sum5Nat f : Rat):=by
 unfold sum5 sum5Nat; simp only [Nat.add_eq,Rat.natCast_add]
def finalTermNat (L0 : LayerTable) (rGrid : Nat→ Nat→ Nat→ Nat)
   (n : Fin 7) (t0 t1 t2 t3 : Fin 5) : Nat :=
 let exc:=min (17 - n.val) (bandLow t0)
 let tHot:=min (17 - n.val - exc) (bandHigh t1 + bandHigh t2 + bandHigh t3)
 Nat.mul (Nat.mul (Nat.mul ((L0 t0 t1 t2 t3).getB n false) (binom 17 n.val))
                  (rGrid (17 - exc) n.val tHot))
         (Nat.pow 1024 (6 - n.val))
def finalByLiveNat (L0 : LayerTable) (rGrid : Nat→ Nat→ Nat→ Nat) (n : Fin 7) : Nat :=
 sum5Nat fun t0=>sum5Nat fun t1=>sum5Nat fun t2=>sum5Nat fun t3 =>
  finalTermNat L0 rGrid n t0 t1 t2 t3
def finalTotalNat (L0 : LayerTable) (rGrid : Nat→ Nat→ Nat→ Nat) : Nat :=
 sum7Nat (finalByLiveNat L0 rGrid)
theorem finalByLive_sound {tabs : WordTables} {L0 : LayerTable}
    {rGrid : Nat→ Nat→ Nat→ Nat} {rootBound : Nat→ Nat→ Nat→ Rat}
    (hL0 : LayerBound (layerScale 13) L0 (exactState tabs 13))
    (hr : ∀ q n t,n ≤ 6→ n ≤ q→ q ≤ 17→ t ≤ q - n→
      0 ≤ rootBound q n t∧rootBound q n t ≤ (rGrid q n t : Rat) / (rootUnit : Rat))
    (n : Fin 7) :
    exactByLive tabs rootBound n ≤
    ((finalByLiveNat L0 rGrid n * Nat.pow 2 29 : Nat) : Rat) / ((Nat.pow 2 300 : Nat) : Rat):=by
  let D271 : Nat:=layerScale 13 * rootUnit * Nat.pow 1024 6
  have hD271_pos : 0 < D271 :=
    Nat.mul_pos (Nat.mul_pos (layerScale_pos 13) rootUnit_pos) (Nat.pow_pos (by decide))
  have hstep :
      exactByLive tabs rootBound n ≤
      sum5 (fun t0=>sum5 (fun t1=>sum5 (fun t2=>sum5 (fun t3 =>
        (finalTermNat L0 rGrid n t0 t1 t2 t3 : Rat) / (D271 : Rat))))):=by
    unfold exactByLive
    apply sum5_le; intro t0; apply sum5_le; intro t1; apply sum5_le; intro t2; apply sum5_le; intro t3
    have hst_nn:=(exactState_nonneg tabs 13 (n,false,t0,t1,t2,t3)).2
    have hst_le:=(hL0 n false t0 t1 t2 t3).2
    let exc:=min (17 - n.val) (bandLow t0)
    let tHot:=min (17 - n.val - exc) (bandHigh t1 + bandHigh t2 + bandHigh t3)
    have hr_bound:=hr (17 - exc) n.val tHot (by omega) (by omega) (by omega) (by omega)
    have hinit_nn : 0 ≤ initialCost rootBound n t0 t1 t2 t3 :=
      Rat.mul_nonneg (rat_natCast_div_nonneg _ _) hr_bound.1
    have hinit_le : initialCost rootBound n t0 t1 t2 t3 ≤
        ((binom 17 n.val : Rat) / ((Nat.pow 1024 n.val : Nat) : Rat)) *
          ((rGrid (17 - exc) n.val tHot : Rat) / (rootUnit : Rat)) :=
      Rat.mul_le_mul_of_nonneg_left hr_bound.2 (rat_natCast_div_nonneg _ _)
    have hprod:=rat_mul_le_mul hst_nn hinit_nn hst_le hinit_le
    refine Rat.le_trans hprod ?_
    have hpow_eq : Nat.pow 1024 n.val * Nat.pow 1024 (6 - n.val)=Nat.pow 1024 6:=by
      have hn6 : n.val + (6 - n.val)=6:=by omega
      change 1024 ^ n.val * 1024 ^ (6 - n.val)=1024 ^ 6
      rw [← Nat.pow_add,hn6]
    have hpow_pos : 0 < Nat.pow 1024 (6 - n.val):=Nat.pow_pos (by decide)
    have hpow_ne : ((Nat.pow 1024 (6 - n.val) : Nat) : Rat) ≠ 0 :=
      Rat.ne_of_gt (Rat.natCast_pos.mpr hpow_pos)
    have hrew :
        (((L0 t0 t1 t2 t3).getB n false : Rat) / (layerScale 13 : Rat)) *
          (((binom 17 n.val : Rat) / ((Nat.pow 1024 n.val : Nat) : Rat)) *
            ((rGrid (17 - exc) n.val tHot : Rat) / (rootUnit : Rat))) =
        (finalTermNat L0 rGrid n t0 t1 t2 t3 : Rat) / (D271 : Rat):=by
      rw [rat_natCast_mul_div,rat_natCast_mul_div]
      have hden_mul :
          Nat.mul (layerScale 13) (Nat.mul (Nat.pow 1024 n.val) rootUnit) * Nat.pow 1024 (6 - n.val) =
          D271:=by
        dsimp only [D271]
        have h1 : layerScale 13 * (Nat.pow 1024 n.val * rootUnit) * Nat.pow 1024 (6 - n.val) =
            layerScale 13 * rootUnit * (Nat.pow 1024 n.val * Nat.pow 1024 (6 - n.val)):=by
          ac_rfl
        change layerScale 13 * (Nat.pow 1024 n.val * rootUnit) * Nat.pow 1024 (6 - n.val)=_
        rw [h1,hpow_eq]
      have hnum_mul :
          Nat.mul ((L0 t0 t1 t2 t3).getB n false) (Nat.mul (binom 17 n.val) (rGrid (17 - exc) n.val tHot)) *
            Nat.pow 1024 (6 - n.val) =
          finalTermNat L0 rGrid n t0 t1 t2 t3:=by
        unfold finalTermNat
        change ((L0 t0 t1 t2 t3).getB n false * (binom 17 n.val * rGrid (17 - exc) n.val tHot)) *
            Nat.pow 1024 (6 - n.val) =
          (((L0 t0 t1 t2 t3).getB n false * binom 17 n.val) * rGrid (17 - exc) n.val tHot) *
            Nat.pow 1024 (6 - n.val)
        ac_rfl
      rw [← hnum_mul,← hden_mul,Rat.natCast_mul,Rat.natCast_mul]
      exact rat_div_mul_cancel hpow_ne
    rw [hrew]; exact Rat.le_refl
  refine Rat.le_trans hstep ?_
  simp only [sum5_div_const,sum5_natCast]
  change (finalByLiveNat L0 rGrid n : Rat) / (D271 : Rat) ≤ _
  apply rat_div_le_div_of_mul_le hD271_pos (Nat.pow_pos (by decide))
  change finalByLiveNat L0 rGrid n * Nat.pow 2 300 ≤ (finalByLiveNat L0 rGrid n * Nat.pow 2 29) * D271
  rw [← final_denom_eq_pow300]
  have heq : finalByLiveNat L0 rGrid n * (D271 * Nat.pow 2 29) =
      (finalByLiveNat L0 rGrid n * Nat.pow 2 29) * D271:=by ac_rfl
  exact Nat.le_of_eq heq
theorem finalTotal_sound {tabs : WordTables} {L0 : LayerTable}
    {rGrid : Nat→ Nat→ Nat→ Nat} {rootBound : Nat→ Nat→ Nat→ Rat}
    (hL0 : LayerBound (layerScale 13) L0 (exactState tabs 13))
    (hr : ∀ q n t,n ≤ 6→ n ≤ q→ q ≤ 17→ t ≤ q - n→
      0 ≤ rootBound q n t∧rootBound q n t ≤ (rGrid q n t : Rat) / (rootUnit : Rat)) :
    exactTotal tabs rootBound ≤
    ((finalTotalNat L0 rGrid * Nat.pow 2 29 : Nat) : Rat) / ((Nat.pow 2 300 : Nat) : Rat):=by
  unfold exactTotal
  refine Rat.le_trans (sum7_le (finalByLive_sound hL0 hr)) ?_
  rw [sum7_div_const]
  have hmul : sum7 (fun n=>((finalByLiveNat L0 rGrid n * Nat.pow 2 29 : Nat) : Rat)) =
      ((finalTotalNat L0 rGrid * Nat.pow 2 29 : Nat) : Rat):=by
    have h1 : (fun n : Fin 7=>((finalByLiveNat L0 rGrid n * Nat.pow 2 29 : Nat) : Rat)) =
        fun n=>(finalByLiveNat L0 rGrid n : Rat) * ((Nat.pow 2 29 : Nat) : Rat):=by
      funext n; exact Rat.natCast_mul _ _
    rw [h1]
    unfold finalTotalNat sum7 sum7Nat
    simp only [Nat.add_eq,Rat.natCast_mul,Rat.natCast_add]
    grind
  rw [hmul]; exact Rat.le_refl
end A156.Bill17
end

