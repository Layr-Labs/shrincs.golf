import ShrincsGolfCandidate.Match.PathIntegral
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Project the visitor paths and tape to
-- the same independent coordinates used by the marginal checks.
-- Reuses the paired path isomorphisms in RouteDraw and PathDamped.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {U q m : ℕ}

abbrev Descriptor (q : ℕ) := Bool × State (Fin q) × Input q

def info (x : World U q) : Descriptor q :=
  (tag x.1.val,beginAt x.1 x.2.1,x.2.2)

def view (v : Visitors U q) (i : Pth U) (w : TapeP q) : Descriptor q :=
  (tag i.1.val,Live.state v i 0,record (make 0 (takePath U i).2 default)
    (fun j => make 0 (takePath U (v j)).2 (spread w j)))

def changeFace (a : Leaves) (d : Input q) : Input q :=
  (d.1,d.2.1,fun j =>
    (Function.update (fun k => (d.2.2.1 k).1) 5 a j,(d.2.2.1 j).2),d.2.2.2)

def alter (a : Leaves) (x : Descriptor q) : Descriptor q :=
  (x.1,x.2.1,changeFace a x.2.2)

def value (U : ℕ) (x : Descriptor q) := charged U x.1 x.2.1 x.2.2 1

theorem alter_view (v : Visitors U q) (i : Pth U) (a : Leaves) (w : TapeP q) :
    view v (replaceLast i a) w = alter a (view v i w) := by
  unfold view
  rw [Late.same_state v i a (by decide)]
  simp only [replaceLast,Equiv.apply_symm_apply]
  rfl

theorem view_tail (v : Visitors U q) (i : Pth U) (w : TapeP q) :
    ((view v i w).2.2.2.2.1 5).1 = tail i := rfl

theorem at_position (h : m*U = 64) (a : Fin q → Fin m) (d : DrawP U q) (i : Pth U) :
    info (position (hist h a d) i) = view d.1 i d.2 := by
  have E : beginAt i.1 (fun j => (hist h a d j).u) = Live.state d.1 i 0 :=
    funext fun j => congrArg (fun x => clsN 0 x i.1.val) (hist_owner h a d j 0 (by decide))
  unfold view
  rw [← E]
  rfl

theorem view_value [NeZero U] (hu : Pair54.Lane.Route U)
    (v : Visitors U q) (i : Pth U) (w : TapeP q) :
    value U (view v i w) = Xp v i w := by
  have h : 64 / U * U = 64 := by rcases hu with rfl | rfl | rfl <;> decide
  let a : Fin q → Fin (64/U) := fun _ => ⟨0, by
    rcases hu with rfl | rfl | rfl <;> decide⟩
  have E := at_position h a (v,w) i
  change _ = view v i w at E
  rw [← E]
  change score 1 (position (hist h a (v,w)) i) = _
  rw [← scored_position hu,pow_one,path_p h hu]

theorem in_world [NeZero U] (hu : Pair54.Lane.Route U) (F : Descriptor q → Leaves → ℚ) :
    umean (World U q) (fun x => ∑ a, F (info x) a) =
      PathClip.moment univ prob
        (fun s : Sample U q => F (view s.1 s.2.1 s.2.2.2) s.2.2.1) := by
  have h : 64 / U * U = 64 := by rcases hu with rfl | rfl | rfl <;> decide
  let f := fun H : Fin q → Selection => umean (Pth U) fun i => ∑ a, F (info (position H i)) a
  let g := fun d : DrawP U q => umean (Pth U) fun i => ∑ a, F (view d.1 i d.2) a
  have E : umean (Fin q → Selection) f = umean (DrawP U q) g := by
    refine from_hist h f g fun a d => ?_
    exact umean_congr fun i => sum_congr rfl fun b _ =>
      congrArg (fun z => F z b) (at_position h a d i)
  have W : umean (World U q) (fun x => ∑ a, F (info x) a) = umean (Fin q → Selection) f := by
    rw [← umean_equiv (lay U q),umean_prod]
    exact umean_congr fun H => (umean_equiv (takePath U)
      (fun i => ∑ a, F (info (lay U q (H,i))) a)).symm
  rw [W,E,umean_prod,expand,avgLeaf]
  refine umean_congr fun v => ?_
  unfold g
  rw [commute]
  exact umean_congr fun i => umean_sum univ (fun a w => F (view v i w) a)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Only assigned score bins are charged.
-- Assignments can be specified on the independently sampled inputs.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {U q : ℕ} {earlier : Bool}

def descriptor (s : Sample U q) := view s.1 s.2.1 s.2.2.2

structure Plan (q : ℕ) (earlier : Bool) where
  tag : Descriptor q → Leaves → Option (Fin 79)
  swap : Descriptor q → Leaves → Bool
  fits : ∀ x a, tag x a ≠ none →
    let b := (x.2.2.2.2.1 5).1
    if earlier then a.1 ≠ b.1 else a.1 = b.1 ∧ a.2 ≠ b.2

namespace Plan
variable (p : Plan q earlier)

def index (s : Sample U q) := p.tag (descriptor s) s.2.2.1
def marked (U : ℕ) : Finset (Sample U q) := univ.filter (fun s => p.index s ≠ none)
def code (s : Sample U q) := (p.index s).getD 0
def route (s : Sample U q) := p.swap (descriptor s) s.2.2.1

theorem admissible : p.marked U ⊆ scope U q earlier := by
  intro s hs
  exact mem_filter.mpr ⟨mem_univ _,p.fits (descriptor s) s.2.2.1 (mem_filter.mp hs).2⟩

theorem slice (k : Fin 79) :
    (p.marked U).filter (fun s => p.code s = k) = univ.filter (fun s => p.index s = some k) := by
  ext s
  simp only [mem_filter,marked,mem_univ,true_and,code]
  cases H : p.index s <;> simp [H]

def assess (U : ℕ) (k : Fin 79) (F : Descriptor q → Leaves → ℚ) :=
  umean (World U q) fun w => ∑ a, if p.tag (info w) a = some k then F (info w) a else 0

def firstAt (U : ℕ) (x : Descriptor q) (a : Leaves) :=
  orient (p.swap x a) (value U x) (value U (alter a x))

def secondAt (U : ℕ) (x : Descriptor q) (a : Leaves) :=
  value U x * value U (alter a x)

variable [NeZero U]

theorem measure (hu : Pair54.Lane.Route U) (k : Fin 79) (F : Descriptor q → Leaves → ℚ)
    (G : Sample U q → ℚ) (he : ∀ s, F (descriptor s) s.2.2.1 = G s) :
    p.assess U k F = PathClip.moment ((p.marked U).filter fun s => p.code s = k) prob G := by
  unfold assess
  rw [in_world hu (fun x a => if p.tag x a = some k then F x a else 0),slice]
  unfold PathClip.moment
  rw [sum_filter]
  refine sum_congr rfl fun s _ => ?_
  change prob s * (if p.index s = some k then F (descriptor s) s.2.2.1 else 0) = _
  rw [he,mul_ite,mul_zero]

theorem value_pair (hu : Pair54.Lane.Route U) (s : Sample U q) :
    value U (descriptor s) = left s ∧ value U (alter s.2.2.1 (descriptor s)) = right s := by
  unfold descriptor
  rw [← alter_view]
  exact ⟨view_value hu _ _ _,view_value hu _ _ _⟩

def certify (hu : Pair54.Lane.Route U) (e : ℕ) (u v : Fin 79 → ℕ)
    (hx : ∀ k, p.assess U k (p.firstAt U) ≤ ((u k : ℚ)+e)/2^196)
    (hz : ∀ k, (v k : ℚ)/2^196 ≤ p.assess U k (secondAt U)) :
    Rows U q earlier where
  domain := p.marked U
  inside := p.admissible
  code := p.code
  swap := p.route
  second := v
  first := u
  err := e
  lower k := (hz k).trans_eq (p.measure hu k (secondAt U) (fun s => left s * right s) fun s => by
    rw [secondAt,(value_pair hu s).1,(value_pair hu s).2])
  upper k := (p.measure hu k (p.firstAt U) (fun s => orient (p.route s) (left s) (right s)) (fun s => by
    rw [firstAt,(value_pair hu s).1,(value_pair hu s).2] <;> rfl)).symm.trans_le (hx k)

end Plan
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. The first five pair transfers are exactly
-- the marked transfers already checked for the marginal law.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}

abbrev Five (q : ℕ) := Fin 5 → Seen (Fin q)

def before (z : Fin 6 → Seen (Fin q)) : Five q := fun j => z j.castSucc
def clock5 (j : Fin 5) := start j.castSucc
def walk (x : State (Fin q)) (z : Five q) := scanMark q 5 clock5 z x 0

def mass5 (x : State (Fin q)) (z : Five q) :=
  pathProduct 1 (fun _ => 1) 5 (fun _ => middle) clock5 z x

def endMass (U : ℕ) (s : Bool) (x : State (Fin q)) (z : Seen (Fin q)) (h : Fin q → Stop) :=
  chance middle 12 x z * Live.portion U s 14 (seenNext 12 x z) (drawLast h)

theorem power5 (x : State (Fin q)) (z : Five q) (k : ℕ) :
    mass5 x z ^ k = pathProduct k (fun _ => 1) 5 (fun _ => middle) clock5 z x := by
  simp only [mass5,pathProduct,pow_one,mul_pow,one_pow]

theorem five_eq (hk : k = 1 ∨ k = 2) (F : ℕ → Live.Pop → ℚ) (x : State (Fin q)) :
    umean (Five q) (fun z => mass5 x z ^ k * atEnd F (walk x z)) =
      histogram k F 5 0 (Live.population x) := by
  simp only [power5]
  exact histogram_eq hk F 5 clock5 (fun j => by unfold clock5 start; omega) x 0

theorem suffix_mass (U : ℕ) (s : Bool) (x y : State (Fin q))
    (z : Fin 6 → Seen (Fin q)) (h : Fin q → Stop) (a : ℕ) (hw : walk x (before z) = some (a,y)) :
    pathProduct 1 (fun t => Live.portion U s 14 t (drawLast h)^1)
      6 (fun _ => middle) start z x =
    mass5 x (before z) * endMass U s y (z 5) h := by
  refine Eq.trans ?_ (applied 1 (fun t => endMass U s t (z 5) h)
    5 clock5 (before z) x 0 a y hw)
  simp only [pathProduct,pow_one,endMass]
  rfl

theorem token (a : Leaves) (d : Input q) :
    before (changeFace a d).2.2.1 = before d.2.2.1 ∧
    (changeFace a d).2.2.1 5 = (a,(d.2.2.1 5).2) := by
  constructor
  · funext j
    have H : j.castSucc ≠ (5 : Fin 6) := by fin_cases j <;> decide
    simp only [before,changeFace,Function.update_of_ne H]
  · simp only [changeFace,Function.update_self]

theorem isolate (F : (Fin 6 → Seen (Fin q)) → ℚ) :
    umean (Fin 6 → Seen (Fin q)) F =
    umean (Five q) (fun z => umean (Seen (Fin q)) fun a =>
      F (Fin.snoc (α := fun _ => Seen (Fin q)) z a)) := by
  rw [← umean_equiv (Fin.snocEquiv fun _ : Fin 6 => Seen (Fin q)),umean_prod,commute]
  rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Only use the selected terminal score
-- after a successful common prefix. Out-of-range scores are omitted.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
open Live (population portion nextState fine)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {U q k : ℕ} {earlier : Bool}

structure EndRule (q : ℕ) (earlier : Bool) where
  label : State (Fin q) → Seen (Fin q) → Leaves → Option ℕ
  swap : State (Fin q) → Seen (Fin q) → Leaves → Bool
  fits : ∀ x z a, label x z a ≠ none →
    if earlier then a.1 ≠ z.1.1 else a.1 = z.1.1 ∧ a.2 ≠ z.1.2

def addTag (n : ℕ) : Option ℕ → Option (Fin 79)
  | none => none
  | some i => if h : n+i < 79 then some ⟨n+i,h⟩ else none

def afterA (x : Descriptor q) := nextState 0 x.2.1 (draw0 x.2.2.1)
def start5 (x : Descriptor q) := nextState 1 (afterA x) (draw1 x.2.2.2.1)
def stage (x : Descriptor q) := walk (start5 x) (before x.2.2.2.2.1)
def openA (U : ℕ) (x : Descriptor q) := portion U x.1 0 x.2.1 (draw0 x.2.2.1)
def openB (U : ℕ) (x : Descriptor q) := portion U x.1 1 (afterA x) (draw1 x.2.2.2.1)
def initial (U : ℕ) (x : Descriptor q) :=
  fine 0 (population x.2.1) (openA U x) + fine 1 (population (afterA x)) (openB U x)
def common (U : ℕ) (x : Descriptor q) :=
  openA U x * (openB U x * mass5 (start5 x) (before x.2.2.2.2.1))

def EndRule.plan (rule : EndRule q earlier) (U : ℕ) : Plan q earlier where
  tag x a := (stage x).bind fun y =>
    addTag (initial U x + y.1) (rule.label y.2 (x.2.2.2.2.1 5) a)
  swap x a := match stage x with
    | none => false
    | some y => rule.swap y.2 (x.2.2.2.2.1 5) a
  fits x a := by
    cases stage x with
    | none => simp
    | some y =>
      intro h
      refine rule.fits y.2 (x.2.2.2.2.1 5) a ?_
      intro e
      exact h (by simp only [Option.bind,e,addTag])

theorem common_value (U : ℕ) (x : Descriptor q) (y : State (Fin q)) (i : ℕ)
    (h : stage x = some (i,y)) :
    value U x = common U x * endMass U x.1 y (x.2.2.2.2.1 5) x.2.2.2.2.2 := by
  let z := x.2.2.2.2.1
  let g := fun t => portion U x.1 14 t (drawLast x.2.2.2.2.2)^1
  change openA U x ^ 1 * (openB U x ^ 1 * pathProduct 1 g 6 (fun _ => middle)
    start z (start5 x)) = _
  rw [pow_one,pow_one]
  unfold g
  rw [suffix_mass U x.1 (start5 x) y z _ i h,common,mul_assoc,mul_assoc]

theorem other_value (U : ℕ) (x : Descriptor q) (y : State (Fin q)) (i : ℕ)
    (h : stage x = some (i,y)) (a : Leaves) :
    value U (alter a x) = common U x *
      endMass U x.1 y (a,(x.2.2.2.2.1 5).2) x.2.2.2.2.2 := by
  have E : stage (alter a x) = stage x := by
    simp only [stage,alter,(token a x.2.2).1] <;> rfl
  rw [common_value U _ y i (E.trans h),common,common]
  simp only [alter,(token a x.2.2).1,(token a x.2.2).2] <;> rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Both bills share the first five transfers.
-- The first records one endpoint, the second both endpoints.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {U q k : ℕ} {earlier : Bool}

def combine (k : ℕ) (b : Bool) (x y : ℚ) := if k = 1 then orient b x y else x*y

theorem combine_common (hk : k = 1 ∨ k = 2) (b : Bool) (u x y : ℚ) :
    combine k b (u*x) (u*y) = u^k * combine k b x y := by
  rcases hk with rfl | rfl
  · simp [combine,orient,mul_ite]
  · simp [combine]; ring

namespace EndRule
variable (r : EndRule q earlier)

def endCost (U k : ℕ) (s : Bool) (j : Fin 79) (i : ℕ) (y : State (Fin q))
    (z : Seen (Fin q)) (h : Fin q → Stop) :=
  ∑ a : Leaves, if addTag i (r.label y z a) = some j then
    combine k (r.swap y z a) (endMass U s y z h) (endMass U s y (a,z.2) h)
  else 0

def paidNow (U k : ℕ) (j : Fin 79) (x : Descriptor q) :=
  ∑ a : Leaves, if (r.plan U).tag x a = some j then
    combine k ((r.plan U).swap x a) (value U x) (value U (alter a x)) else 0

def atPair (U k : ℕ) (s : Bool) (j : Fin 79) (b : ℕ) (z : Seen (Fin q))
    (h : Fin q → Stop) : Option (ℕ × State (Fin q)) → ℚ
  | none => 0
  | some (i,y) => r.endCost U k s j (b+i) y z h

theorem transfer (U : ℕ) (hk : k = 1 ∨ k = 2) (j : Fin 79) (x : Descriptor q) :
    r.paidNow U k j x = common U x ^ k * r.atPair U k x.1 j (initial U x)
      (x.2.2.2.2.1 5) x.2.2.2.2.2 (stage x) := by
  unfold paidNow
  cases h : stage x with
  | none => simp [plan,h,atPair]
  | some w =>
    obtain ⟨i,y⟩ := w
    rw [atPair,endCost,Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [plan,h,Option.bind,mul_ite,mul_zero,
      common_value U x y i h,other_value U x y i h a,combine_common hk]

theorem price_first (U : ℕ) (j : Fin 79) :
    (r.plan U).assess U j ((r.plan U).firstAt U) =
      umean (World U q) fun w => r.paidNow U 1 j (info w) := by
  refine umean_congr fun w => sum_congr rfl fun a _ => ?_
  simp only [Plan.firstAt,combine,if_true]

theorem price_second (U : ℕ) (j : Fin 79) :
    (r.plan U).assess U j (Plan.secondAt U) =
      umean (World U q) fun w => r.paidNow U 2 j (info w) := by
  refine umean_congr fun w => sum_congr rfl fun a _ => ?_
  simp only [Plan.secondAt,combine,if_neg (by decide : (2:ℕ) ≠ 1)]

end EndRule
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Reduce the common score distribution to
-- five existing histogram steps after a terminal row identity.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {U q k : ℕ} {earlier : Bool}

abbrev Rate := ℕ → Live.Pop → ℚ

def endValid (r : EndRule q earlier) (U k : ℕ) (s : Bool) (j : Fin 79) (F : Rate) :=
  ∀ i y, umean (Seen (Fin q)) (fun z => umean (Fin q → Stop) (r.endCost U k s j i y z)) =
    F i (Live.population y)

def body (r : EndRule q earlier) (U k : ℕ) (s : Bool) (j : Fin 79)
    (b : ℕ) (v : State (Fin q)) (z : Fin 6 → Seen (Fin q)) (h : Fin q → Stop) :=
  mass5 v (before z) ^ k * r.atPair U k s j b (z 5) h (walk v (before z))

variable {r : EndRule q earlier} {j : Fin 79} {F : Rate} {s : Bool}

theorem close (he : r.endValid U k s j F) (b : ℕ)
    (w : Option (ℕ × State (Fin q))) :
    umean (Seen (Fin q)) (fun z => umean (Fin q → Stop) (fun h => r.atPair U k s j b z h w)) =
      atEnd (fun i => F (b+i)) w := by
  cases w with
  | none => simp only [atPair,umean_const,atEnd]
  | some w =>
    obtain ⟨i,y⟩ := w
    exact he (b+i) y

theorem body_mean (hk : k = 1 ∨ k = 2) (he : r.endValid U k s j F)
    (b : ℕ) (v : State (Fin q)) :
    umean (Fin 6 → Seen (Fin q)) (fun z => umean (Fin q → Stop) (r.body U k s j b v z)) =
      histogram k (fun i => F (b+i)) 5 0 (Live.population v) := by
  rw [isolate]
  refine Eq.trans ?_ (five_eq hk (fun i => F (b+i)) v)
  apply umean_congr
  intro z
  have E (a : Seen (Fin q)) :
      before (Fin.snoc (α := fun _ => Seen (Fin q)) z a) = z :=
    funext fun i => by rw [before,Fin.snoc_castSucc]
  change umean (Seen (Fin q)) (fun a => umean (Fin q → Stop)
    (fun h => r.body U k s j b v (Fin.snoc (α := fun _ => Seen (Fin q)) z a) h)) = _
  simp only [body,E,show (5:Fin 6) = Fin.last 5 from rfl,Fin.snoc_last,umean_mul_left]
  rw [close he]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule

-- 2026-12-18, Kasimir. Both opening rounds use the same fine
-- marks and powers as the existing paired path measurements.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule
open Mean Pair54.Row Finset
open Live (population portion nextState fine)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {U q k : ℕ} {earlier : Bool}
variable {r : EndRule q earlier} {j : Fin 79} {F : Rate} {s : Bool}

def headed (U k : ℕ) (s : Bool) (x : State (Fin q)) (F : Rate) :=
  umean (Live.Sample q 0) fun a =>
    let y := nextState 0 x a
    let i := fine 0 (population x) (portion U s 0 x a)
    portion U s 0 x a ^ k * umean (Live.Sample q 1) fun b =>
      let z := nextState 1 y b
      let l := fine 1 (population y) (portion U s 1 y b)
      portion U s 1 y b ^ k * histogram k (fun h => F (i+l+h)) 5 0 (population z)

theorem measured (hk : k = 1 ∨ k = 2) (he : r.endValid U k s j F)
    (x : State (Fin q)) :
    umean (Input q) (fun d => r.paidNow U k j (s,x,d)) = headed U k s x F := by
  let y := fun a => nextState 0 x a
  let z := fun a b => nextState 1 (y a) b
  let i := fun a => fine 0 (population x) (portion U s 0 x a)
  let l := fun a b => fine 1 (population (y a)) (portion U s 1 (y a) b)
  refine Eq.trans ?_ (separate (q:=q)
    (fun a => portion U s 0 x a ^ k)
    (fun a b => portion U s 1 (y a) b ^ k)
    (fun a b => r.body U k s j (i a+l a b) (z a b))
    (fun _ _ _ _ => 1)
    (fun a b => histogram k (fun h => F (i a+l a b+h)) 5 0 (population (z a b)))
    (fun a b => by simp only [mul_one]; exact body_mean hk he _ _))
  refine umean_congr fun d => ?_
  dsimp only
  rw [transfer r U hk,common,mul_pow,mul_pow,mul_one,body]
  rw [mul_assoc,mul_assoc] <;> rfl

def opens (U q k : ℕ) (g : Bool → Rate) :=
  umean (Fin U) fun u => umean (Fin q → Fin 64) fun V =>
    headed U k (tag u.val) (beginAt u V) (g (tag u.val))

theorem end_price [NeZero U] (hk : k = 1 ∨ k = 2)
    {g : Bool → Rate} (h : ∀ s, r.endValid U k s j (g s)) :
    umean (World U q) (fun w => r.paidNow U k j (info w)) = opens U q k g :=
  group_world U q _ _ (fun u V => measured hk (h (tag u.val)) (beginAt u V))

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule

-- 2026-12-18, Kasimir. Simultaneous visitor relabeling preserves
-- both final products. The same permutation applies to both targets.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ}

def move (e : Equiv.Perm (Fin q)) : Equiv.Perm (Seen (Fin q)) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr e (Equiv.refl _))

def lastMove (e : Equiv.Perm (Fin q)) : Equiv.Perm (Fin q → Stop) :=
  Equiv.arrowCongr e (Equiv.refl _)

theorem direct_move (e : Equiv.Perm (Fin q)) {x y : State (Fin q)}
    {o O : Fin q → Fin 2} {v V : Fin q → Atom}
    (hx : ∀ i, y (e i) = x i) (ho : ∀ i, O (e i) = o i) (hv : ∀ i, V (e i) = v i)
    (b : Bool) (l : Fin 8) (w : ℕ → ℕ) : direct O b y V l w ↔ direct o b x v l w := by
  have E (P : Fin q → Prop) : (∃ i, P i) ↔ ∃ i, P (e i) := e.surjective.exists
  have A (a) : opens y V a ↔ opens x v a := by
    unfold opens; rw [E]; simp only [hx,hv]
  have B : (∃ i, y i = 0) ↔ ∃ i, x i = 0 := by rw [E]; simp only [hx]
  refine and_congr (or_congr B (A _)) (forall_congr' fun j =>
    forall_congr' fun _ => or_congr ?_ (forall_congr' fun a =>
      forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => A a))
  unfold helps
  rw [E]
  simp only [hx,ho,hv]

theorem move_at (e : Equiv.Perm (Fin q)) (z : Seen (Fin q)) (i : Fin q) :
    (move e z).2 (e i) = z.2 i := by
  change z.2 (e.symm (e i)) = _
  rw [Equiv.symm_apply_apply]

theorem seen_move (e : Equiv.Perm (Fin q)) {x y : State (Fin q)}
    (hx : ∀ i, y (e i) = x i) (z : Seen (Fin q)) (i : Fin q) :
    seenNext 12 y (move e z) (e i) = seenNext 12 x z i := by
  simp only [seenNext,both,laneE,Equiv.coe_fn_mk,advance,joinRank,hx,move_at] <;> rfl

theorem chance_move (e : Equiv.Perm (Fin q)) {x y : State (Fin q)}
    (hx : ∀ i, y (e i) = x i) (z : Seen (Fin q)) :
    chance middle 12 y (move e z) = chance middle 12 x z := by
  refine umean_congr fun t => if_congr ?_ rfl rfl
  simp only [paired,laneE,Equiv.coe_fn_mk,joinRank,middle]
  refine and_congr ?_ ?_
  · apply direct_move e hx <;> intro i <;> rw [move_at]
  · apply direct_move e
    · intro i
      simp only [advance,hx,move_at] <;> rfl
    · intro i; rw [move_at]
    · intro i; rw [move_at]

theorem end_move (U : ℕ) (s : Bool) (e : Equiv.Perm (Fin q)) {x y : State (Fin q)}
    (hx : ∀ i, y (e i) = x i) (z : Seen (Fin q)) (h : Fin q → Stop) :
    endMass U s y (move e z) (lastMove e h) = endMass U s x z h := by
  rw [endMass,endMass,chance_move e hx]
  exact congrArg (_ * ·) (Live.portion_perm U s 14 e (seen_move e hx z) (drawLast h))

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Reduction of the terminal score to a
-- function of the four visitor counts by reindexing all draws.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {U q k : ℕ} {earlier : Bool}

def Invariant (r : EndRule q earlier) : Prop :=
  ∀ (e : Equiv.Perm (Fin q)) (x y : State (Fin q)), (∀ i, y (e i) = x i) →
    ∀ z a, r.label y (move e z) a = r.label x z a ∧ r.swap y (move e z) a = r.swap x z a

def average (r : EndRule q earlier) (U k : ℕ) (s : Bool) (j : Fin 79) (i : ℕ)
    (x : State (Fin q)) :=
  umean (Seen (Fin q)) fun z => umean (Fin q → Stop) (r.endCost U k s j i x z)

variable {r : EndRule q earlier}

theorem identical (hr : r.Invariant) (U k : ℕ) (s : Bool) (j : Fin 79) (i : ℕ)
    {x y : State (Fin q)} (hx : Live.population x = Live.population y) :
    r.average U k s j i x = r.average U k s j i y := by
  obtain ⟨e,he⟩ := Live.reindex hx
  unfold average
  conv_rhs => rw [← umean_equiv (move e)]
  refine umean_congr fun z => ?_
  conv_rhs => rw [← umean_equiv (lastMove e)]
  refine umean_congr fun h => ?_
  unfold endCost
  refine sum_congr rfl fun a _ => ?_
  have eq : (a,(move e z).2) = move e (a,z.2) := rfl
  rw [(hr e x y he z a).1,(hr e x y he z a).2,eq,end_move U s e he,end_move U s e he]

def priceAt (r : EndRule q earlier) (U k : ℕ) (s : Bool) (j : Fin 79) : Rate :=
  fun i p => if h : ∃ x : State (Fin q), Live.population x = p then
    r.average U k s j i (Classical.choose h) else 0

theorem valid (hr : r.Invariant) (U k : ℕ) (s : Bool) (j : Fin 79) :
    r.endValid U k s j (r.priceAt U k s j) := by
  intro i y
  have E : ∃ x : State (Fin q), Live.population x = Live.population y := ⟨y,rfl⟩
  rw [priceAt,dif_pos E]
  exact identical hr U k s j i (Classical.choose_spec E).symm

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule

-- 2026-12-18, Kasimir. Score the shared first half of the final
-- pair from the three displayed digit thresholds before drawing ranks.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
open Live.High.Cache.Paired (cap3)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ}

def middleState (x : State (Fin q)) (z : Seen (Fin q)) :=
  advance 12 x ((z.1.1,0), fun i => (z.2 i).2.1)

def atDigit (x : State (Fin q)) (z : Seen (Fin q)) (j : ℕ) :=
  ((range (cap3 j)).filter (fun w => shownAt (fun i => (z.2 i).1) false x
    (fun i => (z.2 i).2.1) z.1.1 j w)).card

def frontMark (x : State (Fin q)) (z : Seen (Fin q)) :=
  Live.High.Cache.Paired.Face.bucket (atDigit x z 0) (atDigit x z 1) (atDigit x z 2)

def hit (x : State (Fin q)) (z : Seen (Fin q)) :=
  Live.population (seenNext 12 x z) 0

variable (e : Equiv.Perm (Fin q)) {x y : State (Fin q)}
    (hx : ∀ i, y (e i) = x i)

include hx in
theorem hit_eq (z : Seen (Fin q)) : hit y (move e z) = hit x z :=
  congrFun (Live.population_eq e (seen_move e hx z)).symm 0

include hx in
theorem middle_eq (z : Seen (Fin q)) :
    Live.population (middleState y (move e z)) = Live.population (middleState x z) := by
  symm
  apply Live.population_eq e
  intro i
  simp only [middleState,advance,hx,move_at] <;> rfl

include hx in
theorem digit_eq (z : Seen (Fin q)) (j : ℕ) :
    atDigit y (move e z) j = atDigit x z j := by
  unfold atDigit
  apply congrArg Finset.card
  refine filter_congr fun w _ => ?_
  have E (P : Fin q → Prop) : (∃ i, P i) ↔ ∃ i, P (e i) := e.surjective.exists
  refine or_congr ?_ (forall_congr' fun a =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_)
  · unfold helps
    rw [E]
    simp only [hx,move_at] <;> rfl
  · unfold opens
    rw [E]
    simp only [hx,move_at]

include hx in
theorem mark_eq (z : Seen (Fin q)) : frontMark y (move e z) = frontMark x z := by
  simp only [frontMark,digit_eq e hx]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Score the last-leaf split by the larger
-- terminal count. Use the other marginal for the one-sided estimate.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
open Live (population)
open Live.High.Cache.Paired.Face (active)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ}

-- Kasimir, 2026-12-18. Restrict both leaves to those whose
-- three zero thresholds can be met by the common visitor sample.
def accessible (o : Fin q → Fin 2) (y : State (Fin q)) (v : Fin q → Atom)
    (l : Fin 8) :=
  ∀ j ∈ range 3, shownAt o true y v l j 0

def possible (x : State (Fin q)) (z : Seen (Fin q)) (l : Fin 8) :=
  accessible (fun i => (z.2 i).1) (middleState x z) (fun i => (z.2 i).2.2) l

theorem possible_move (e : Equiv.Perm (Fin q)) {x y : State (Fin q)}
    (hx : ∀ i, y (e i) = x i) (z : Seen (Fin q)) (l : Fin 8) :
    possible y (move e z) l ↔ possible x z l := by
  have E (P : Fin q → Prop) : (∃ i, P i) ↔ ∃ i, P (e i) := e.surjective.exists
  have T (i : Fin q) : middleState y (move e z) (e i) = middleState x z i := by
    simp only [middleState,advance,hx,move_at] <;> rfl
  refine forall_congr' fun j => forall_congr' fun _ => or_congr ?_ (forall_congr' fun a =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_)
  · unfold helps
    rw [E]
    simp only [T,move_at] <;> rfl
  · unfold opens
    rw [E]
    simp only [T,move_at]

def eligible (x : State (Fin q)) (z : Seen (Fin q)) (a : Leaves) : Prop :=
  a.1 = z.1.1 ∧ a.2 ≠ z.1.2 ∧ active (population x) ∧
  0 < population (middleState x z) 0 ∧
  population (middleState x z) 0 + population (middleState x z) 1 ≤ 6 ∧
  0 < hit x z ∧ 0 < hit x (a,z.2) ∧ possible x z z.1.2 ∧ possible x z a.2

def finalRule (q : ℕ) (g : ℕ → ℕ) : EndRule q false where
  label x z a := if eligible x z a then
    some ((frontMark x z).val + g (max (hit x z) (hit x (a,z.2)))) else none
  swap x z a := decide (hit x (a,z.2) < hit x z)
  fits x z a := by
    intro h
    by_cases E : eligible x z a
    · exact ⟨E.1,E.2.1⟩
    · exact (h (if_neg E)).elim

theorem finalInvariant (q : ℕ) (g : ℕ → ℕ) : (finalRule q g).Invariant := by
  intro e x y hx z a
  have E : (a,(move e z).2) = move e (a,z.2) := rfl
  have F : (move e z).1 = z.1 := rfl
  have H : eligible y (move e z) a ↔ eligible x z a := by
    simp only [eligible,E,F,possible_move e hx,middle_eq e hx,hit_eq e hx,Live.population_eq e hx]
  simp only [finalRule,H,mark_eq e hx,E,hit_eq e hx,and_self]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. The split in the previous leaf is scored
-- by the two active populations, their low counts and terminal hits.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
open Live (population)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ}

structure Numbers where
  owners : ℕ
  near : ℕ
  lowL : ℕ
  lowR : ℕ
  midL : ℕ
  endL : ℕ
  midR : ℕ
  endR : ℕ

def amounts (x : State (Fin q)) (z : Seen (Fin q)) (a : Leaves) : Numbers :=
  ⟨population x 0, population x 1,
    population (middleState x z) 1, population (middleState x (a,z.2)) 1,
    population (middleState x z) 0, hit x z,
    population (middleState x (a,z.2)) 0, hit x (a,z.2)⟩

def Numbers.inRange (c : Numbers) : Prop :=
  0 < c.owners ∧ 2 ≤ c.owners+c.near ∧ c.owners+c.near ≤ 6 ∧ c.lowL+c.lowR ≤ 5 ∧
  0 < c.midL ∧ 0 < c.midR ∧ c.midL+c.lowL ≤ 7 ∧ c.midR+c.lowR ≤ 7 ∧
  0 < c.endL ∧ 0 < c.endR

def earlierRule (q : ℕ) (g : Numbers → ℕ × Bool) : EndRule q true where
  label x z a := if a.1 ≠ z.1.1 ∧ (amounts x z a).inRange then
    some (g (amounts x z a)).1 else none
  swap x z a := (g (amounts x z a)).2
  fits x z a := by
    intro h
    change a.1 ≠ z.1.1
    intro e
    exact h (by simp [e])

theorem earlierInvariant (q : ℕ) (g : Numbers → ℕ × Bool) : (earlierRule q g).Invariant := by
  intro e x y hx z a
  have E : (a,(move e z).2) = move e (a,z.2) := rfl
  have F : (move e z).1 = z.1 := rfl
  have H : amounts y (move e z) a = amounts x z a := by
    simp only [amounts,E,middle_eq e hx,hit_eq e hx,Live.population_eq e hx]
  simp only [earlierRule,F,H,and_self]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Average the terminal labels on disjoint
-- visitor sets without assuming that two paths used different tapes.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}

abbrev LastRoll (q : ℕ) := Fin q → Stop

def turnAt (x : State (Fin q)) (p : LastRoll q × LastRoll q) : LastRoll q × LastRoll q :=
  (fun i => if x i = 0 then p.1 i else p.2 i,
   fun i => if x i = 0 then p.2 i else p.1 i)

theorem twice (x : State (Fin q)) (p : LastRoll q × LastRoll q) :
    turnAt x (turnAt x p) = p := by
  apply Prod.ext <;> funext i <;> by_cases e : x i = 0 <;> simp [turnAt,e]

def turn (x : State (Fin q)) : LastRoll q × LastRoll q ≃ LastRoll q × LastRoll q :=
  ⟨turnAt x,turnAt x,twice x,twice x⟩

theorem separate (x : State (Fin q)) (f g : LastRoll q → ℚ)
    (hf : ∀ a b, (∀ i, x i = 0 → a i = b i) → f a = f b)
    (hg : ∀ a b, (∀ i, x i ≠ 0 → a i = b i) → g a = g b) :
    umean (LastRoll q) (fun h => f h * g h) =
      umean (LastRoll q) f * umean (LastRoll q) g := by
  let F (z : LastRoll q × LastRoll q) := f z.1 * g z.1
  have E := umean_equiv (turn x) F
  refine Eq.trans ?_ (E.symm.trans ?_)
  · unfold F
    rw [umean_prod]
    simp only [umean_const]
  · refine Eq.trans ?_ (umean_prod_mul f g)
    refine umean_congr fun p => ?_
    change f (turnAt x p).1 * g (turnAt x p).1 = f p.1 * g p.2
    exact congrArg₂ (· * ·) (hf _ _ fun i e => by simp [turnAt,e])
      (hg _ _ fun i e => by simp [turnAt,e])

theorem portion_depends (U : ℕ) (s : Bool) (x : State (Fin q))
    (a b : LastRoll q) (e : ∀ i, x i = 0 → a i = b i) :
    Live.portion U s 14 x (drawLast a) = Live.portion U s 14 x (drawLast b) := by
  unfold Live.portion
  refine umean_congr fun r => if_congr ?_ rfl rfl
  unfold Live.accepts
  dsimp only [drawLast]
  apply and_congr Iff.rfl
  refine forall_congr' fun j => forall_congr' fun _ => or_congr ?_ Iff.rfl
  exact exists_congr fun i => and_congr_right fun h => by rw [e i h]

theorem hit_only {l a b c : ℕ} {u : Fin 4}
    (h : nt 13 (nt 12 u l a) b c = 0) : l = a ∧ b = c := by
  unfold nt at h
  split_ifs at h <;> first | contradiction | exact ⟨Eq.symm (by assumption),Eq.symm (by assumption)⟩

theorem leaves_match (x : State (Fin q)) (z : Seen (Fin q))
    (i : Fin q) (h : seenNext 12 x z i = 0) :
    z.1 = ((z.2 i).2.1.1,(z.2 i).2.2.1) := by
  have e := hit_only (u:=x i) (l:=z.1.1.val) (b:=z.1.2.val)
    (a:=(z.2 i).2.1.1.val) (c:=(z.2 i).2.2.1.val) h
  exact Prod.ext (Fin.ext e.1) (Fin.ext e.2)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Terminal labels disappear in both the
-- product and the oriented sum without changing the paired tape.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired (terminal)

def reduced (x : State (Fin q)) (z : Seen (Fin q)) :=
  chance middle 12 x z * terminal 1 (seenNext 12 x z)

theorem terminal_mean (U : ℕ) (s : Bool) (x : State (Fin q)) (z : Seen (Fin q)) :
    umean (LastRoll q) (endMass U s x z) = reduced x z := by
  have E := terminal_eq (k:=1) U s (seenNext 12 x z) (.inl rfl)
  simp only [pow_one] at E
  unfold reduced endMass
  rw [umean_mul_left,E]

theorem reduced_pair (U : ℕ) (s : Bool) (x : State (Fin q)) (z : Seen (Fin q))
    (a : Leaves) (ha : a ≠ z.1) (k : ℕ) (b : Bool) :
    umean (LastRoll q) (fun h => combine k b (endMass U s x z h)
      (endMass U s x (a,z.2) h)) = combine k b (reduced x z) (reduced x (a,z.2)) := by
  by_cases hk : k = 1
  · cases b <;> simp only [combine,if_pos hk,orient,if_true,Bool.false_eq_true,if_false,terminal_mean]
  simp only [combine,if_neg hk]
  rw [← terminal_mean U s x z,← terminal_mean U s x (a,z.2)]
  apply separate (seenNext 12 x z)
  · intro l r e
    unfold endMass
    rw [portion_depends U s _ _ _ e]
  · intro l r e
    unfold endMass
    apply congrArg (fun r : ℚ => chance middle 12 x (a,z.2) * r)
    apply portion_depends
    intro i hi
    apply e i
    intro he
    exact ha ((leaves_match x (a,z.2) i hi).trans (leaves_match x z i he).symm)

namespace EndRule
variable {earlier : Bool}

def reducedCost (r : EndRule q earlier) (k : ℕ) (j : Fin 79) (i : ℕ)
    (x : State (Fin q)) (z : Seen (Fin q)) :=
  ∑ a : Leaves, if addTag i (r.label x z a) = some j then
    combine k (r.swap x z a) (reduced x z) (reduced x (a,z.2)) else 0

theorem reduced_eq (r : EndRule q earlier) (U k : ℕ) (s : Bool) (j : Fin 79)
    (i : ℕ) (x : State (Fin q)) (z : Seen (Fin q)) :
    umean (LastRoll q) (r.endCost U k s j i x z) = r.reducedCost k j i x z := by
  unfold endCost reducedCost
  rw [umean_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : addTag i (r.label x z a) = some j
  · have H := r.fits x z a (by intro e; rw [e] at h; contradiction)
    have ne : a ≠ z.1 := by
      intro e
      rw [e] at H
      split at H
      · exact H rfl
      · exact H.2 rfl
    simp only [if_pos h]
    exact reduced_pair U s x z a ne k _
  · simp only [if_neg h,umean_const]

end EndRule
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. The first marked score of the final pair
-- uses the same labelled law as an ordinary pair.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
open Live.High.Cache.Paired.Face (level level_le bounds opened bucket markAt)

theorem shown_level {o : Fin q → Fin 2} {x : State (Fin q)} {v : Fin q → Atom}
    {a b d : ℕ} {u : Trial false a b d} (h : Labels o x v u)
    (j : ℕ) (hj : j < 3) :
    ((range (cap3 j)).filter (fun w => shownAt o false x v 0 j w)).card = level u j := by
  refine Eq.trans ?_ (card_range (level u j))
  apply congrArg Finset.card
  ext w
  rw [mem_filter,mem_range,mem_range]
  by_cases hw : w < cap3 j
  · rw [and_iff_right hw,shown_iff h hw,← not_le (a:=level u j),level_le]
    have E : (∀ y ∈ sib j, seen (fun i => (u.2.2 i).1.val) y) = Face.opened u j := rfl
    rw [E]
    by_cases H : Face.opened u j <;> simp [H,hw.not_ge]
    rw [imp_iff_not_or]
    simp
  · have E := not_lt.mpr ((bounds u j hj).trans (not_lt.mp hw))
    simp [E,hw]

theorem front_digit (o : Fin q → Fin 2) (x : State (Fin q)) (l : Fin 8)
    (v : Fin q → Atom) (j : ℕ) (hj : j < 3) :
    ((range (cap3 j)).filter (fun w => shownAt o false x v l j w)).card =
    level (collect x (fun _ => 0) false ((frontEquiv q).symm (o,rename l _ v))) j := by
  let t := (frontEquiv q).symm (o,rename l _ v)
  have hc : (fun i => chooseOrder false 0 (t i)) = o :=
    funext fun i => Fin.ext (Nat.mod_eq_of_lt (o i).isLt)
  have h := collected x (fun _ => 0) false t
  rw [hc] at h
  refine Eq.trans ?_ (shown_level h j hj)
  apply congrArg Finset.card
  exact filter_congr fun w _ => move_shown o false x v l j w

theorem front_marked (x : State (Fin q)) (z : Seen (Fin q)) :
    frontMark x z = labelAt x (fun i => (z.2 i).1) false z.1.1 (fun i => (z.2 i).2.1) := by
  unfold frontMark atDigit
  rw [front_digit _ _ _ _ 0 (by decide),front_digit _ _ _ _ 1 (by decide),
    front_digit _ _ _ _ 2 (by decide)]
  rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. The same reduced visitor trial suffices
-- for the original and alternative rear leaves.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live (population)
open Live.High.Cache.Paired
variable {a b d : ℕ}

def shiftOne (l : Fin 8) (v : Owner true) : Owner true :=
  atomEquiv.symm (ShrincsGolfCandidate.CodeW.Paired.move l (atomEquiv v))

def shiftTrial (l : Fin 8) (x : Trial true a b d) : Trial true a b d :=
  (fun i => shiftOne l (x.1 i),fun i => shiftOne l (x.2.1 i),
   fun i => (shiftOne l ((x.2.2 i),0)).1)

theorem shift_collect (l : Fin 8) (y : State (Fin q)) (o : Fin q → Fin 2)
    (v : Fin q → Owner true) :
    collect y o true (fun i => shiftOne l (v i)) = shiftTrial l (collect y o true v) := rfl

theorem marked_at (l : Fin 8) (y : State (Fin q)) (o : Fin q → Fin 2)
    (v : Fin q → Owner true) :
    Labels o y (rename l _ (fun i => ownerData (v i))) (shiftTrial l (collect y o true v)) := by
  rw [← shift_collect]
  exact collected y o true (fun i => shiftOne l (v i))

def eventAt (e : ℕ) (r : Fin 256) (l : Fin 8) (x : Trial true a b d) :=
  Live.High.Cache.Paired.keep e (singleRank r,shiftTrial l x)

theorem ordered_event (l : Fin 8) (y : State (Fin q)) (o : Fin q → Fin 2)
    (v : Fin q → Owner true) (b : Fin 2) (r : Fin 256) :
    middle true (b,o) y ((l,r),fun i => ownerData (v i)) ↔
      eventAt (energy b true) r l (collect y o true v) :=
  one_event (x:=((l,r),fun i => ownerData (v i))) (o:=(b,o)) (marked_at l y o v)

def hitsAt (l : Fin 8) (v : Trial true a b d) :=
  totalHits (fun w : Guest true => if w.1 = l then 1 else 0) v

theorem single_hit {y : Fin 4} {u z : ℕ} : nt 13 y u z = 0 ↔ y ≤ 1 ∧ z = u := by
  by_cases h : z = u
  · rw [nt,if_pos h,and_iff_left h]
    revert y
    decide
  · rw [nt,if_neg h]
    split <;> simp [h]

theorem exact_hits (l : Fin 8) (y : State (Fin q)) (o : Fin q → Fin 2)
    (v : Fin q → Owner true) (r : Fin 256) :
    population (advance 13 y ((l,r),fun i => ownerData (v i))) 0 =
      hitsAt l (collect y o true v) := by
  rw [hitsAt,collected_hits,population,card_filter,Live.group,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  simp only [advance,ownerData,single_hit,Fin.val_inj,← ite_and]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Expand both endpoint prices in the target
-- ranks only. All visitor ranks and leaves remain shared.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired (terminal)
open EndRule

def drawPrice (x : State (Fin q)) (z : Seen (Fin q)) (a : Target) : ℚ :=
  if paired middle 12 x (joinRank z a) then terminal 1 (seenNext 12 x z) else 0

theorem reduced_draw (x : State (Fin q)) (z : Seen (Fin q)) :
    umean Target (drawPrice x z) = reduced x z := by
  rw [reduced,chance,← umean_mul_right]
  refine umean_congr fun t => ?_
  unfold drawPrice
  split_ifs <;> simp

def act (k : ℕ) (b : Bool) (x : State (Fin q)) (z : Seen (Fin q))
    (l : Leaves) (t : Target × Target) :=
  combine k b (drawPrice x z t.1) (drawPrice x (l,z.2) (if k = 1 then t.1 else t.2))

theorem act_mean (k : ℕ) (b : Bool) (x : State (Fin q)) (z : Seen (Fin q)) (l : Leaves) :
    umean (Target × Target) (act k b x z l) =
    combine k b (reduced x z) (reduced x (l,z.2)) := by
  by_cases hk : k = 1
  · rw [umean_prod]
    cases b <;> simp only [act,combine,if_pos hk,orient,if_true,Bool.false_eq_true,if_false,
      umean_const,reduced_draw]
  · unfold act
    simp only [combine,if_neg hk]
    rw [umean_prod_mul (drawPrice x z) (drawPrice x (l,z.2)),reduced_draw,reduced_draw]

def earned {e : Bool} (r : EndRule q e) (k : ℕ) (j : Fin 79) (i : ℕ)
    (x : State (Fin q)) (z : Seen (Fin q)) (l : Leaves) (t : Target × Target) :=
  if addTag i (r.label x z l) = some j then act k (r.swap x z l) x z l t else 0

theorem draw_mean {e : Bool} (r : EndRule q e) (U k : ℕ) (s : Bool)
    (j : Fin 79) (i : ℕ) (x : State (Fin q)) (z : Seen (Fin q)) :
    umean (LastRoll q) (r.endCost U k s j i x z) =
    umean (Target × Target) fun t => ∑ l : Leaves, earned r k j i x z l t := by
  rw [r.reduced_eq,umean_sum,reducedCost]
  refine sum_congr rfl fun l _ => ?_
  unfold earned
  by_cases h : addTag i (r.label x z l) = some j
  · simp only [if_pos h]
    exact (act_mean k _ x z l).symm
  · simp only [if_neg h,umean_const]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Only the rear leaf varies for a final-only
-- split. The singleton front leaf contributes no multiplicity.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open EndRule

theorem same_fore (r : EndRule q false) (k : ℕ) (j : Fin 79) (i : ℕ)
    (x : State (Fin q)) (z : Seen (Fin q)) (t : Target × Target) :
    (∑ l : Leaves, earned r k j i x z l t) =
    ∑ b : Fin 8, earned r k j i x z (z.1.1,b) t := by
  rw [Fintype.sum_prod_type,Finset.sum_eq_single z.1.1]
  · intro l _ hl
    apply Finset.sum_eq_zero
    intro b _
    unfold earned
    apply if_neg
    intro h
    have H := r.fits x z (l,b) (by intro e; rw [e] at h; contradiction)
    exact hl H.1
  · simp

abbrev Phase (q : ℕ) := Orders₂ (Fin q) × Data₂ (Fin q) × Data₂ (Fin q)

def invoice (r : EndRule q false) (k : ℕ) (j : Fin 79) (i : ℕ)
    (x : State (Fin q)) (p : Phase q) :=
  let v := (expose₂ (Fin q)).symm p
  ∑ b : Fin 8, earned r k j i x v.1 (v.1.1.1,b) v.2

theorem invoices (r : EndRule q false) (U k : ℕ) (s : Bool)
    (j : Fin 79) (i : ℕ) (x : State (Fin q)) :
    r.average U k s j i x = umean (Phase q) (invoice r k j i x) := by
  rw [EndRule.average]
  conv_rhs => rw [← umean_equiv (expose₂ (Fin q)),umean_prod]
  apply umean_congr
  intro z
  rw [draw_mean]
  refine umean_congr fun t => ?_
  simp only [invoice,Equiv.symm_apply_apply]
  exact same_fore r k j i x z t

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Both arms share the first rank constraint
-- at a final-leaf divergence. The rear rank uses the selected arm.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live (population)
open Live.High.Cache.Paired (terminal)
open Live.High.Cache.Paired.Face (active)

abbrev Group (q : ℕ) := Orders₂ (Fin q)
abbrev Roll (q : ℕ) := Data₂ (Fin q)

def testSide (x : State (Fin q)) (o : Group q) (u : Roll q) (k : ℕ) :=
  if k = 1 then middle false o.1 x u.1 else joint middle false o x u

def rearState (y : State (Fin q)) (v : Roll q) (l : Fin 8) :=
  advance 13 y ((l,v.2),v.1.2)

def finalHit (y : State (Fin q)) (v : Roll q) (l : Fin 8) :=
  population (rearState y v l) 0

def rearGate (y : State (Fin q)) (o : Group q) (v : Roll q) (l : Fin 8) (k : ℕ) :=
  if k = 1 then middle true o.1 y ((l,v.1.1.2),v.1.2)
  else middle true (o.2,o.1.2) y ((l,v.2),v.1.2)

def rearPrice (k : ℕ) (b : Bool) (y : State (Fin q)) (o : Group q)
    (v : Roll q) (l : Fin 8) :=
  combine k b (if middle true o.1 y v.1 then terminal 1 (advance₂ 13 y v) else 0)
    (if rearGate y o v l k then terminal 1 (rearState y v l) else 0)

theorem select_both {P Q X Y : Prop} [Decidable P] [Decidable Q] [Decidable X]
    [Decidable Y] [Decidable (P ∧ X)] [Decidable (Q ∧ Y)]
    [Decidable (P ∧ Q)] (k : ℕ) (hk : k ≠ 1) (b : Bool) (x y : ℚ) :
    combine k b (if P ∧ X then x else 0) (if Q ∧ Y then y else 0) =
      if P ∧ Q then combine k b (if X then x else 0) (if Y then y else 0) else 0 := by
  by_cases h : P <;> by_cases i : Q <;> simp [h,i,combine,hk]

theorem select_one {P X Y : Prop} [Decidable P] [Decidable X]
    [Decidable Y] [Decidable (P ∧ X)] [Decidable (P ∧ Y)]
    (b : Bool) (x y : ℚ) :
    combine 1 b (if P ∧ X then x else 0) (if P ∧ Y then y else 0) =
      if P then combine 1 b (if X then x else 0) (if Y then y else 0) else 0 := by
  by_cases h : P <;> cases b <;> simp [h,combine,orient]

theorem price_gate (k : ℕ) (b : Bool) (x : State (Fin q))
    (o : Group q) (u v : Roll q) (l : Fin 8) :
    let p := (expose₂ (Fin q)).symm (o,u,v)
    act k b x p.1 (u.1.1.1,l) p.2 =
      if testSide x o u k then rearPrice k b (advance₂ 12 x u) o v l else 0 := by
  let y := advance₂ 12 x u
  let p := (expose₂ (Fin q)).symm (o,u,v)
  have f : paired middle 12 x (joinRank p.1 p.2.1) ↔
      middle false o.1 x u.1 ∧ middle true o.1 y v.1 := Iff.rfl
  have H : seenNext 12 x p.1 = advance₂ 13 y v := rfl
  have T : seenNext 12 x ((u.1.1.1,l),p.1.2) = rearState y v l := rfl
  change act k b x p.1 (u.1.1.1,l) p.2 = _
  unfold act drawPrice
  rw [H,T,if_congr f rfl rfl]
  by_cases hk : k = 1
  · subst k
    have j : paired middle 12 x (joinRank ((u.1.1.1,l),p.1.2) p.2.1) ↔
      middle false o.1 x u.1 ∧ middle true o.1 y ((l,v.1.1.2),v.1.2) := Iff.rfl
    simp only [if_true,testSide,rearPrice,rearGate]
    rw [if_congr j rfl rfl]
    exact select_one _ _ _
  · have j : paired middle 12 x (joinRank ((u.1.1.1,l),p.1.2) p.2.2) ↔
      middle false (o.2,o.1.2) x ((u.1.1.1,u.2),u.1.2) ∧
        middle true (o.2,o.1.2) y ((l,v.2),v.1.2) := Iff.rfl
    simp only [if_neg hk,testSide,rearPrice,rearGate]
    rw [if_congr j rfl rfl]
    have c : joint middle false o x u ↔ middle false o.1 x u.1 ∧
        middle false (o.2,o.1.2) x ((u.1.1.1,u.2),u.1.2) := Iff.rfl
    rw [if_congr c rfl rfl]
    exact select_both _ hk _ _ _

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. The final-leaf price is an ordinary marked
-- front evaluation against a new rear continuation.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live (population)
open Live.High.Cache.Paired.Face (active)

def allowed (o : Fin q → Fin 2) (y : State (Fin q)) (v : Roll q) (l : Fin 8) :=
  l ≠ v.1.1.1 ∧ 0 < population y 0 ∧ population y 0 + population y 1 ≤ 6 ∧
  0 < finalHit y v v.1.1.1 ∧ 0 < finalHit y v l ∧
  accessible o y v.1.2 v.1.1.1 ∧ accessible o y v.1.2 l

def labelEnd (o : Fin q → Fin 2) (g : ℕ → ℕ) (d : Fin 24) (y : State (Fin q)) (v : Roll q) (l : Fin 8) :=
  if allowed o y v l then
    some (d.val + g (max (finalHit y v v.1.1.1) (finalHit y v l))) else none

def markFront (x : State (Fin q)) (o : Group q) (u : Roll q) :=
  labelAt x o.1.2 false u.1.1.1 u.1.2

theorem label_end (g : ℕ → ℕ) (x : State (Fin q)) (hx : active (population x))
    (o : Group q) (u v : Roll q) (l : Fin 8) :
    (finalRule q g).label x ((expose₂ (Fin q)).symm (o,u,v)).1 (u.1.1.1,l) =
      labelEnd o.1.2 g (markFront x o u) (advance₂ 12 x u) v l := by
  simp only [finalRule,eligible,front_marked,hx,true_and,labelEnd]
  refine if_congr ?_ rfl rfl
  exact and_iff_right rfl

def paidMark (g : ℕ → ℕ) (k : ℕ) (i : ℕ) (j : Fin 79) (o : Group q)
    (d : Fin 24) (y : State (Fin q)) (v : Roll q) (l : Fin 8) :=
  if addTag i (labelEnd o.1.2 g d y v l) = some j then
    rearPrice k (decide (finalHit y v l < finalHit y v v.1.1.1)) y o v l else 0

def rearMean (g : ℕ → ℕ) (k : ℕ) (i : ℕ) (j : Fin 79) (o : Group q)
    (d : Fin 24) (y : State (Fin q)) :=
  umean (Roll q) fun v => ∑ l : Fin 8, paidMark g k i j o d y v l

theorem price_end (g : ℕ → ℕ) (x : State (Fin q)) (hx : active (population x))
    (k i : ℕ) (j : Fin 79) (o : Group q) (u v : Roll q) (l : Fin 8) :
    let a := (expose₂ (Fin q)).symm (o,u,v)
    earned (finalRule q g) k j i x a.1 (u.1.1.1,l) a.2 =
      if testSide x o u k then
        paidMark g k i j o (markFront x o u) (advance₂ 12 x u) v l else 0 := by
  dsimp only [earned]
  rw [label_end g x hx o u v l, price_gate k _ x o u v l,paidMark]
  by_cases h : testSide x o u k
  · rw [if_pos h,if_pos h]
    rfl
  · rw [if_neg h,if_neg h,ite_self]

theorem price_rear (g : ℕ → ℕ) (x : State (Fin q)) (hx : active (population x))
    (k i : ℕ) (j : Fin 79) (o : Group q) (u : Roll q) :
    umean (Roll q) (fun v => invoice (finalRule q g) k j i x (o,u,v)) =
      if testSide x o u k then
        rearMean g k i j o (markFront x o u) (advance₂ 12 x u) else 0 := by
  by_cases H : testSide x o u k
  · rw [if_pos H,rearMean]
    refine umean_congr fun v => sum_congr rfl fun l _ =>
      (price_end g x hx k i j o u v l).trans (if_pos H)
  · rw [if_neg H]
    refine Eq.trans ?_ (umean_const (Roll q) 0)
    refine umean_congr fun v => Finset.sum_eq_zero fun l _ =>
      (price_end g x hx k i j o u v l).trans (if_neg H)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. The terminal trial has as many variables
-- as visitors in the two active classes, at most six.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live (population)
open Live.High.Cache.Paired
variable {a b d : ℕ}

namespace Rear
def cost (x : ℕ) := Live.High.endpoint 1 (fun _ => x)

def spaceAt (r : Fin 8) (v : Trial true a b d) :=
  let w := shiftTrial r v
  ∀ j ∈ range 3, (∃ i, 0 < offered false (w.1 i) j) ∨
    (∃ i, 0 < offered true (w.2.1 i) j) ∨
    ∀ x ∈ sib j, seen (fun i => (w.2.2 i).1.val) x

theorem space_ok (l : Fin 8) (y : State (Fin q)) (o : Fin q → Fin 2)
    (v : Fin q → Owner true) :
    accessible o y (fun i => ownerData (v i)) l ↔ spaceAt l (collect y o true v) := by
  have P : ∀ j ∈ range 3, 0 < cap3 j := by decide
  exact forall_congr' fun j => forall_congr' fun hj =>
    (move_shown _ _ _ _ _ _ _).trans (shown_iff (marked_at l y o v) (P j hj))

def tagAt (g : ℕ → ℕ) (D : Fin 24) (r l : Fin 8) (v : Trial true a b d) :=
  if l ≠ r ∧ 0 < a+b ∧ a+b+d ≤ 6 ∧ 0 < hitsAt r v ∧ 0 < hitsAt l v ∧ spaceAt r v ∧ spaceAt l v then
    some (D.val + g (max (hitsAt r v) (hitsAt l v))) else none

def right (k e f : ℕ) (t u : Fin 256) (l : Fin 8) (v : Trial true a b d) :=
  if k = 1 then eventAt e t l v else eventAt f u l v

def pay (k e f : ℕ) (t u : Fin 256) (r l : Fin 8) (v : Trial true a b d) :=
  combine k (decide (hitsAt l v < hitsAt r v))
    (if eventAt e t r v then cost (hitsAt r v) else 0)
    (if right k e f t u l v then cost (hitsAt l v) else 0)

def line (g : ℕ → ℕ) (k e f i : ℕ) (j : Fin 79) (D : Fin 24) (r l : Fin 8)
    (t u : Fin 256) (v : Trial true a b d) :=
  if addTag i (tagAt g D r l v) = some j then pay k e f t u r l v else 0

def row (v : Fin q → Owner true) (r : Fin 8) (t u : Fin 256) : Roll q :=
  (((r,t),fun i => ownerData (v i)),u)

variable (y : State (Fin q)) (o : Group q) (v : Fin q → Owner true)
    (r l : Fin 8) (t u : Fin 256)

theorem final_hits : finalHit y (row v r t u) l = hitsAt l (collect y o.1.2 true v) :=
  exact_hits l y o.1.2 v u

theorem tagged (g : ℕ → ℕ) (D : Fin 24) :
    labelEnd o.1.2 g D y (row v r t u) l = tagAt g D r l (collect y o.1.2 true v) := by
  simp only [labelEnd,tagAt,allowed,show (row v r t u).1.1.1 = r from rfl,
    final_hits y o,two_cards,near_card,show (row v r t u).1.2 = (fun i => ownerData (v i)) from rfl,space_ok]

theorem tagCost (r : Fin 8) (y : State (Fin q)) (o : Fin q → Fin 2)
    (v : Fin q → Owner true) (t : Fin 256) :
    terminal 1 (advance 13 y ((r,t),fun i => ownerData (v i))) =
      cost (hitsAt r (collect y o true v)) := by
  unfold cost
  rw [← exact_hits r y o v t]
  rfl

theorem right_event (k : ℕ) :
    rearGate y o (row v r t u) l k ↔
      right k (energy o.1.1 true) (energy o.2 true) t u l (collect y o.1.2 true v) := by
  unfold rearGate right
  split
  · exact ordered_event l y o.1.2 v o.1.1 t
  · exact ordered_event l y o.1.2 v o.2 u

theorem price_trial (g : ℕ → ℕ) (k i : ℕ) (j : Fin 79) (D : Fin 24) :
    paidMark g k i j o D y (row v r t u) l =
    line g k (energy o.1.1 true) (energy o.2 true) i j D r l t u (collect y o.1.2 true v) := by
  unfold paidMark line
  rw [tagged y o v r l t u g D]
  refine if_congr Iff.rfl ?_ rfl
  unfold rearPrice pay
  rw [final_hits y o,show (row v r t u).1.1.1 = r from rfl,final_hits y o]
  refine congrArg₂ (combine _ _) ?_ ?_
  · exact if_congr (ordered_event r y o.1.2 v o.1.1 t) (tagCost r y o.1.2 v t) rfl
  · exact if_congr (right_event y o v r l t u k) (tagCost l y o.1.2 v u) rfl

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Both rank orders are retained in the
-- product, and the unused rank averages to one in the first moment.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live (population Pop)
open Live.High.Cache.Paired (front_cards)
open Live.High.Cache.Paired.Face (active keep_eq sumAt)
variable {g : ℕ → ℕ} {i : ℕ} {j : Fin 79}

def forecast (k : ℕ) (o : Group q) := if k = 1 then 0 else energy o.2 false

def billPhase (g : ℕ → ℕ) (k i : ℕ) (j : Fin 79) (x : State (Fin q)) (o : Group q) :=
  marked 12 false (energy o.1.1 false) (forecast k o) o.1.2 (rearMean g k i j o) x

theorem front_invoice (x : State (Fin q)) (hx : active (population x))
    (g : ℕ → ℕ) (k i : ℕ) (j : Fin 79) (o : Group q) :
    umean (Roll q × Roll q) (fun d => invoice (finalRule q g) k j i x (o,d)) =
      billPhase g k i j x o := by
  rw [umean_prod]
  simp only [price_rear g x hx]
  rw [billPhase,forecast]
  by_cases hk : k = 1
  · rw [if_pos hk,← marked_one 12 false o.1,markedOne]
    conv_lhs => rw [umean_prod]
    refine umean_congr fun a => ?_
    simp only [testSide,if_pos hk,markFront,advance₂,umean_const]
  · rw [if_neg hk,← marked_two 12 false o,markedTwo]
    simp only [testSide,if_neg hk,markFront]

theorem full_invoice (x : State (Fin q)) (g : ℕ → ℕ) (U k i : ℕ)
    (j : Fin 79) (s : Bool) :
    (finalRule q g).average U k s j i x =
      if active (population x) then umean (Group q) (billPhase g k i j x) else 0 := by
  rw [invoices]
  by_cases hx : active (population x)
  · rw [if_pos hx,umean_prod]
    exact umean_congr (front_invoice x hx g k i j)
  · rw [if_neg hx]
    refine Eq.trans ?_ (umean_const (Phase q) 0)
    refine umean_congr fun p => Finset.sum_eq_zero fun l _ => ?_
    simp only [earned,finalRule,eligible,hx,false_and,and_false,if_false,addTag,
      reduceCtorEq]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Reuse the single-target and joint marked
-- front laws for the two terminal credits on the final leaf.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live (population Pop)
open Live.High.Cache.Paired (front_cards)
open Live.High.Cache.Paired.Face (active keep_eq sumAt)
variable {g : ℕ → ℕ} {i : ℕ} {j : Fin 79}

abbrev RearLines := ℕ → ℕ → ℕ → Fin 24 → Pop → ℚ

def ValidRear (q k i : ℕ) (g : ℕ → ℕ) (j : Fin 79) (G : RearLines) :=
  ∀ (o : Group q) (d : Fin 24) (y : State (Fin q)),
    rearMean g k i j o d y =
    G (energy o.1.1 false) (forecast k o) (count8 o.1.2 y) d (population y)

def halfBill (e f : ℕ) (G : RearLines) (p : Pop) :=
  sumAt p false (p 0) e f (fun a _ => G e f a)

def rateBill (k : ℕ) (G : RearLines) (p : Pop) :=
  umean (Fin 2 × Fin 2) fun o =>
    halfBill (energy o.1 false) (if k = 1 then 0 else energy o.2 false) G p

theorem price_at (x : State (Fin q)) (k i : ℕ) {G : RearLines}
    (h : ValidRear q k i g j G) (o : Fin 2 × Fin 2) :
    (if active (population x) then umean (Fin q → Fin 2)
      (fun os => billPhase g k i j x ((o.1,os),o.2)) else 0) =
    halfBill (energy o.1 false) (if k = 1 then 0 else energy o.2 false) G (population x) := by
  let e := energy o.1 false
  let f := if k = 1 then 0 else energy o.2 false
  have E (os : Fin q → Fin 2) :
      rearMean g k i j ((o.1,os),o.2) = fun d y => G e f (count8 os y) d (population y) :=
    funext fun d => funext (h _ d)
  have he : e = 8 ∨ e = 9 := order_range _ _
  have hf : f = 0 ∨ f = 8 ∨ f = 9 := by
    unfold f
    split
    · exact .inl rfl
    · exact .inr (order_range _ _)
  simp only [billPhase,E,forecast]
  rw [mark_front (n:=12) (by decide) x e f (G e f),keep_eq x _ _ he hf,
    (front_cards x (fun _ => 0)).1]
  rfl

theorem price_final (U k : ℕ) (s : Bool) {G : ℕ → RearLines}
    (h : ∀ i, ValidRear q k i g j (G i)) :
    (finalRule q g).endValid U k s j (fun i => rateBill k (G i)) := by
  intro i x
  change (finalRule q g).average U k s j i x = rateBill k (G i) (population x)
  rw [full_invoice,rateBill]
  by_cases hx : active (population x)
  · rw [if_pos hx,← umean_equiv (orderEquiv q).symm,umean_prod]
    refine umean_congr fun o => Eq.trans (if_pos hx).symm (price_at x k i (h i) o)
  · rw [if_neg hx]
    refine Eq.trans (umean_const (Fin 2 × Fin 2) 0).symm ?_
    exact umean_congr fun o => Eq.trans (if_neg hx).symm (price_at x k i (h i) o)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Apply the finite visitor labelling
-- equivalence before evaluating the small terminal table.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live (population Pop)
open Live.High.Cache.Paired
namespace Rear

abbrev Point := Fin 8 × Fin 256 × Fin 256

def layout (q : ℕ) : Point × (Fin q → Owner true) ≃ Roll q where
  toFun p := row p.2 p.1.1 p.1.2.1 p.1.2.2
  invFun v := ((v.1.1.1,v.1.1.2,v.2),fun i => atomEquiv.symm (v.1.2 i))
  left_inv p := Prod.ext rfl (funext fun i => atomEquiv.left_inv (p.2 i))
  right_inv _ := rfl

def amount (g : ℕ → ℕ) (k e f i : ℕ) (j : Fin 79) (D : Fin 24) (a b d : ℕ) :=
  umean Point fun p =>
    umean (Trial true a b d) fun v =>
      ∑ l : Fin 8, line g k e f i j D p.1 l p.2.1 p.2.2 v

def rate (g : ℕ → ℕ) (k i : ℕ) (j : Fin 79) (e f a : ℕ) (D : Fin 24) (p : Pop) :=
  amount g k (opposite e) (opposite f) i j D a (p 0 - a) (p 1)

variable (y : State (Fin q)) (o : Group q) (g : ℕ → ℕ) (k i : ℕ) (j : Fin 79) (D : Fin 24)

theorem amount_eq : rearMean g k i j o D y =
    amount g k (energy o.1.1 true) (energy o.2 true) i j D (count8 o.1.2 y)
      (population y 0 - count8 o.1.2 y) (population y 1) := by
  have E := two_cards y o.1.2 true
  have n : population y 0 - count8 o.1.2 y = Fintype.card (Live.High.Cache.Paired.Other y o.1.2 true) := by
    unfold count8
    omega
  rw [n,← near_card y,amount,rearMean,← umean_equiv (layout q),umean_prod]
  refine umean_congr fun p => ?_
  unfold count8
  conv_rhs => rw [← collect_mean y o.1.2 true]
  refine umean_congr fun v => sum_congr rfl fun l _ =>
    price_trial y o v p.1 l p.2.1 p.2.2 g k i j D

theorem ignore_second (g : ℕ → ℕ) (e f h i : ℕ) (j : Fin 79) (D : Fin 24)
    (a b d : ℕ) :
    amount g 1 e f i j D a b d = amount g 1 e h i j D a b d := by
  unfold amount
  refine umean_congr fun p => umean_congr fun v => sum_congr rfl fun l _ => ?_
  simp only [line,pay,right,if_true]

theorem valid (g : ℕ → ℕ) (k i : ℕ) (j : Fin 79) :
    ValidRear q k i g j (rate g k i j) := by
  intro o d y
  rw [amount_eq,rate,forecast,flip_energy,flip_energy]
  by_cases hk : k = 1
  · subst k
    exact ignore_second _ _ _ _ _ _ _ _ _ _
  · rw [if_neg hk]

theorem formula (g : ℕ → ℕ) (U k : ℕ) (j : Fin 79) (s : Bool) :
    (finalRule q g).endValid U k s j (fun i => rateBill k (rate g k i j)) :=
  price_final U k s (fun i => valid g k i j)

theorem zero {a b d : ℕ} (h : ¬(0 < a+b ∧ a+b+d ≤ 6)) (g : ℕ → ℕ)
    (k e f i : ℕ) (j : Fin 79) (D : Fin 24) : amount g k e f i j D a b d = 0 := by
  unfold amount
  refine Eq.trans ?_ (umean_const Point 0)
  refine umean_congr fun p => Eq.trans ?_ (umean_const (Trial true a b d) 0)
  refine umean_congr fun v => Finset.sum_eq_zero fun l _ => ?_
  have X : ¬(l ≠ p.1 ∧ 0 < a+b ∧ a+b+d ≤ 6 ∧ 0 < hitsAt p.1 v ∧ 0 < hitsAt l v ∧ spaceAt p.1 v ∧ spaceAt l v) :=
    fun m => h ⟨m.2.1,m.2.2.1⟩
  simp only [line,tagAt,if_neg X,addTag,reduceCtorEq,if_false]

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Pack the two counts with seven positions
-- per row. Six visitors and two rank labels use at most 82 bits.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear

abbrev Panel (a b d : ℕ) := Fin 256 × Fin 256 × Trial true a b d
variable {a b d : ℕ}

def lane (r l : Fin 8) (v : Guest true) :=
  (if v.1 = r then 1 else 0) + 7*(if v.1 = l then 1 else 0)
def token (r l : Fin 8) (v : Guest true) := (2^88)^lane r l v

def packed (r l : Fin 8) (v : Trial true a b d) :=
  (∏ i, token r l (v.1 i).1) * (∏ i, token r l (v.2.1 i).1) *
    ∏ i, token r l (v.2.2 i)

theorem packed_eq (r l : Fin 8) (v : Trial true a b d) :
    packed r l v = (2^88)^(hitsAt r v + 7 * hitsAt l v) := by
  simp only [packed,hitsAt,totalHits,token,prod_pow_eq_pow_sum,← pow_add,
    lane,sum_add_distrib,← mul_sum]
  congr 1
  omega

theorem panel_size (hm : a+b+d ≤ 6) : Fintype.card (Panel a b d) < 2^88 := by
  simp only [Panel,Trial,Owner,Guest,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,if_true,mul_one]
  refine lt_of_le_of_lt (b := 256*(256*(2048^(a+b+d)))) ?_ ?_
  · rw [pow_add,pow_add,mul_assoc (2048^a)]
    gcongr <;> decide
  · exact lt_of_le_of_lt (by gcongr <;> first | exact hm | decide) (by decide : 256*(256*2048^6) < 2^88)

def tallyAt (r l : Fin 8) (P : Panel a b d → Prop) :=
  ∑ w, if P w then packed r l w.2.2 else 0

def countAt (r l : Fin 8) (P : Panel a b d → Prop) (i j : ℕ) :=
  ∑ w : Panel a b d, if hitsAt r w.2.2 = i ∧ hitsAt l w.2.2 = j ∧ P w then 1 else 0

theorem hits_le (r : Fin 8) (v : Trial true a b d) : hitsAt r v ≤ a+b+d :=
  total_le (fun w : Guest true => if w.1 = r then 1 else 0) (fun w => by split <;> decide) v

theorem tally_count (r l : Fin 8) (P : Panel a b d → Prop) (hm : a+b+d ≤ 6)
    (i j : ℕ) (hi : i ≤ 6) :
    Live.End.field 88 (tallyAt r l P) (i+7*j) = countAt r l P i j := by
  let c := fun w => if P w then 1 else 0
  let I := fun w : Panel a b d => hitsAt r w.2.2 + 7*hitsAt l w.2.2
  have E : tallyAt r l P = ∑ w, (2^88)^I w * c w := by
    simp only [tallyAt,c,I,packed_eq,mul_ite,mul_zero,mul_one]
  have C : ∑ w, c w < 2^88 := by
    refine lt_of_le_of_lt (sum_le_sum (g:=fun _ => 1) fun _ _ => ?_) ?_
    · unfold c; split <;> decide
    · simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using panel_size hm
  rw [E,Live.End.field_sum _ _ _ _ C,countAt]
  refine sum_congr rfl fun w _ => ?_
  have X : I w = i+7*j ↔ hitsAt r w.2.2 = i ∧ hitsAt l w.2.2 = j := by
    have := hits_le r w.2.2
    unfold I
    omega
  simp only [c,← ite_and,X,and_assoc]

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. One pair of hit counts selects which
-- marginal, or which product, contributes to its score bucket.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
variable {a b d : ℕ}

def paidRanks (k e f m n : ℕ) (r l : Fin 8) (v : Panel a b d) :=
  if k = 1 then
    if n < m then supports e (singleRank v.1) (shiftTrial l v.2.2)
    else supports e (singleRank v.1) (shiftTrial r v.2.2)
  else supports e (singleRank v.1) (shiftTrial r v.2.2) ∧
       supports f (singleRank v.2.1) (shiftTrial l v.2.2)

def assigned (g : ℕ → ℕ) (k i : ℕ) (j : Fin 79) (D : Fin 24)
    (r l : Fin 8) (m n : ℕ) :=
  if l ≠ r ∧ 0 < m ∧ 0 < n ∧ addTag i (some (D.val + g (max m n))) = some j then
    combine k (decide (n < m)) (cost m) (cost n) else 0

theorem event_iff (e : ℕ) (h : 0 < a+b) (t : Fin 256) (r : Fin 8)
    (w : Trial true a b d) :
    eventAt e t r w ↔ supports e (singleRank t) (shiftTrial r w) := by
  unfold eventAt Live.High.Cache.Paired.keep
  exact and_iff_right (by omega)

theorem pay_scope (k e f : ℕ) (r l : Fin 8) (v : Panel a b d)
    (h : 0 < a+b) :
    let m := hitsAt r v.2.2
    let n := hitsAt l v.2.2
    pay k e f v.1 v.2.1 r l v.2.2 =
      if paidRanks k e f m n r l v then combine k (decide (n < m)) (cost m) (cost n) else 0 := by
  by_cases hk : k = 1
  · by_cases s : hitsAt l v.2.2 < hitsAt r v.2.2 <;>
      simp [pay,right,combine,orient,paidRanks,hk,s,event_iff _ h]
  · simp only [pay,right,combine,paidRanks,if_neg hk,event_iff _ h]
    split_ifs <;> simp_all

def scopeRanks (k e f m n : ℕ) (r l : Fin 8) (v : Panel a b d) :=
  paidRanks k e f m n r l v ∧ spaceAt r v.2.2 ∧ spaceAt l v.2.2

theorem priced (g : ℕ → ℕ) (k e f i : ℕ) (j : Fin 79) (D : Fin 24)
    (r l : Fin 8) (v : Panel a b d) (h : 0 < a+b) (hm : a+b+d ≤ 6) :
    let m := hitsAt r v.2.2
    let n := hitsAt l v.2.2
    line g k e f i j D r l v.1 v.2.1 v.2.2 =
      if scopeRanks k e f m n r l v then assigned g k i j D r l m n else 0 := by
  dsimp only [line]
  rw [pay_scope k e f r l v h]
  by_cases P : spaceAt r v.2.2 ∧ spaceAt l v.2.2
  case neg => simp only [scopeRanks,P,and_false,tagAt,if_false,addTag,reduceCtorEq]
    <;> simp
  simp only [scopeRanks,P,and_true,assigned,tagAt,h,hm,true_and]
  have test (A : Prop) : (l ≠ r ∧ 0 < hitsAt r v.2.2 ∧ 0 < hitsAt l v.2.2 ∧ A) ↔
      (l ≠ r ∧ 0 < hitsAt r v.2.2 ∧ 0 < hitsAt l v.2.2) ∧ A := by simp only [and_assoc]
  rw [if_congr (test _) rfl rfl]
  by_cases H : l ≠ r ∧ 0 < hitsAt r v.2.2 ∧ 0 < hitsAt l v.2.2
  · rw [if_pos H,if_congr (and_iff_right H) rfl rfl]
    split_ifs <;> rfl
  · rw [if_neg H,if_neg (mt And.left H)]
    simp only [addTag,reduceCtorEq,if_false,ite_self]

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Recover the exact two-count histogram
-- from each of the packed route events before weighting it.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
variable {a b d : ℕ}

theorem regroup {α : Type} [Fintype α] (f : α → ℕ) (g : ℕ → α → ℚ)
    (hf : ∀ w, f w ≤ 6) :
    (∑ w, g (f w) w) = ∑ m ∈ range 7, ∑ w, if f w = m then g m w else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_eq_single (f w)]
  · simp
  · intro j _ hj
    exact if_neg (Ne.symm hj)
  · intro h
    exact (h (mem_range.mpr (Nat.lt_succ_of_le (hf w)))).elim

def charge (P : ℕ → ℕ → Panel a b d → Prop) (r l : Fin 8) (v : ℕ → ℕ → ℚ) :=
  ∑ m ∈ range 7, ∑ n ∈ range 7,
    (Live.End.field 88 (tallyAt r l (P m n)) (m+7*n) : ℚ) * v m n

theorem charge_eq (P : ℕ → ℕ → Panel a b d → Prop) (r l : Fin 8) (v : ℕ → ℕ → ℚ)
    (hm : a+b+d ≤ 6) :
    (∑ w : Panel a b d, if P (hitsAt r w.2.2) (hitsAt l w.2.2) w then
      v (hitsAt r w.2.2) (hitsAt l w.2.2) else 0) = charge P r l v := by
  rw [regroup (fun w : Panel a b d => hitsAt r w.2.2)
    (fun m w => if P m (hitsAt l w.2.2) w then v m (hitsAt l w.2.2) else 0)
    (fun w => (hits_le _ _).trans hm),charge]
  refine sum_congr rfl fun m hw => ?_
  rw [regroup (fun w : Panel a b d => hitsAt l w.2.2)
    (fun n w => if hitsAt r w.2.2 = m then (if P m n w then v m n else 0) else 0)
    (fun w => (hits_le _ _).trans hm)]
  refine sum_congr rfl fun n _ => ?_
  rw [tally_count _ _ _ hm _ _ (by have := mem_range.mp hw; omega),
     countAt,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun w _ => ?_
  simp only [Nat.cast_ite,Nat.cast_zero,Nat.cast_one,ite_mul,one_mul,zero_mul,← ite_and]
  exact if_congr and_left_comm rfl rfl

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. The 64 leaf combinations and two target
-- ranks contribute the same denominator for both moments.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
variable {a b d : ℕ}

def total (g : ℕ → ℕ) (k e f i : ℕ) (j : Fin 79) (D : Fin 24)
    (a b d : ℕ) (r l : Fin 8) :=
  charge (a:=a) (b:=b) (d:=d) (fun m n => scopeRanks k e f m n r l)
    r l (assigned g k i j D r l)

theorem at_leaf (g : ℕ → ℕ) (k e f i : ℕ) (j : Fin 79) (D : Fin 24)
    (r l : Fin 8) (h : 0 < a+b) (hm : a+b+d ≤ 6) :
    (∑ w : Panel a b d, line g k e f i j D r l w.1 w.2.1 w.2.2) =
      total g k e f i j D a b d r l := by
  rw [total,← charge_eq _ _ _ _ hm]
  exact sum_congr rfl fun w _ => priced g k e f i j D r l w h hm

theorem totals (F : Fin 8 → Fin 8 → Panel a b d → ℚ) :
    (∑ p : Point, ∑ v : Trial true a b d, ∑ l : Fin 8, F p.1 l (p.2.1,p.2.2,v)) =
    ∑ r : Fin 8, ∑ l : Fin 8, ∑ w : Panel a b d, F r l w := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  simp only [Fintype.sum_prod_type]

theorem form (g : ℕ → ℕ) (k e f i : ℕ) (j : Fin 79) (D : Fin 24)
    (h : 0 < a+b) (hm : a+b+d ≤ 6) :
    amount g k e f i j D a b d =
    ((∑ r : Fin 8, ∑ l : Fin 8, total g k e f i j D a b d r l) /
      (Fintype.card (Trial true a b d) : ℚ)) / (Fintype.card Point : ℚ) := by
  unfold amount umean
  rw [← sum_div]
  refine congrArg (· / (Fintype.card Point : ℚ))
    (congrArg (· / (Fintype.card (Trial true a b d) : ℚ)) ?_)
  refine (totals (a:=a) (b:=b) (d:=d)
    (fun r l w => line g k e f i j D r l w.1 w.2.1 w.2.2)).trans ?_
  exact sum_congr rfl fun r _ => sum_congr rfl fun l _ => at_leaf _ _ _ _ _ _ _ _ _ h hm

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Three terminal comparisons suffice.
-- A zero energy selects the unpriced coordinate.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
variable {a b d : ℕ}

abbrev Job := ℕ × ℕ

def job (k e f m n : ℕ) : Job :=
  if k = 1 then (if n < m then (0,e) else (e,0)) else (e,f)

def enabled (e : ℕ) (u : Fin 256) (r : Fin 8) (v : Trial true a b d) :=
  if e = 0 then spaceAt r v else supports e (singleRank u) (shiftTrial r v)

theorem coveredAt (e : ℕ) (u : Fin 256) (r : Fin 8) (v : Trial true a b d)
    (h : supports e (singleRank u) (shiftTrial r v)) : spaceAt r v := by
  intro j hj
  rcases h j hj with ⟨i,H⟩ | ⟨i,H⟩ | H
  · exact .inl ⟨i, lt_of_le_of_lt (Nat.zero_le _) H⟩
  · exact .inr (.inl ⟨i, lt_of_le_of_lt (Nat.zero_le _) H⟩)
  · exact .inr (.inr H)

def bothAt (h : Job) (r l : Fin 8) (v : Panel a b d) :=
  enabled h.1 v.1 r v.2.2 ∧ enabled h.2 v.2.1 l v.2.2

def reverseRanks (a b d : ℕ) : Equiv.Perm (Panel a b d) where
  toFun v := (v.2.1,v.1,v.2.2)
  invFun v := (v.2.1,v.1,v.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem tally_swap (r l : Fin 8) (P : Panel a b d → Prop) :
    tallyAt r l P = tallyAt r l (fun v => P (reverseRanks a b d v)) := by
  unfold tallyAt
  symm
  exact Fintype.sum_equiv (reverseRanks a b d) _ _ (fun _ => rfl)

theorem compare_jobs (a b d k e f m n : ℕ) (r l : Fin 8) (he : e ≠ 0)
    (hf : k ≠ 1 → f ≠ 0) :
    tallyAt (a:=a) (b:=b) (d:=d) r l (scopeRanks k e f m n r l) =
    tallyAt (a:=a) (b:=b) (d:=d) r l (bothAt (job k e f m n) r l) := by
  by_cases hk : k = 1
  · by_cases s : n < m
    · conv_rhs => rw [tally_swap]
      apply congrArg (tallyAt r l)
      funext v
      simp only [scopeRanks,paidRanks,bothAt,enabled,job,hk,s,he,reverseRanks,
        Equiv.coe_fn_mk,if_true,if_false]
      exact propext ⟨fun H => ⟨H.2.1,H.1⟩,
        fun H => ⟨H.2,H.1,coveredAt e v.1 l v.2.2 H.2⟩⟩
    · apply congrArg (tallyAt r l)
      funext v
      simp only [scopeRanks,paidRanks,bothAt,enabled,job,hk,s,he,if_true,if_false]
      exact propext ⟨fun H => ⟨H.1,H.2.2⟩,
        fun H => ⟨H.1,coveredAt e v.1 r v.2.2 H.1,H.2⟩⟩
  · apply congrArg (tallyAt r l)
    funext v
    simp only [scopeRanks,paidRanks,bothAt,enabled,job,hk,he,hf hk,if_false]
    exact propext ⟨fun H => H.1,fun H =>
      ⟨H,coveredAt e v.1 r v.2.2 H.1,coveredAt f v.2.1 l v.2.2 H.2⟩⟩

def axes (_e : ℕ) := range 3

def targetDigit (e : ℕ) (u : Fin 256) (j : ℕ) :=
  if e = 0 then 0 else digitAt e u j

def obstruction (e : ℕ) (u : Fin 256) (w : Trial true a b d) (j : ℕ) :=
  (∀ i, offered false (w.1 i) j ≤ targetDigit e u j) ∧
  (∀ i, offered true (w.2.1 i) j ≤ targetDigit e u j) ∧
  ¬∀ x ∈ sib j, seen (fun i => (w.2.2 i).1.val) x

theorem enabled_eq (e : ℕ) (u : Fin 256) (r : Fin 8) (v : Trial true a b d) :
    enabled e u r v ↔ ∀ j ∈ axes e, ¬obstruction e u (shiftTrial r v) j := by
  by_cases h : e = 0
  · rw [enabled,if_pos h]
    refine forall_congr' fun j => forall_congr' fun _ => ?_
    unfold obstruction
    rw [not_and_or,not_and_or,not_not]
    simp only [not_forall,not_le,targetDigit,if_pos h]
  · rw [enabled,if_neg h,← unblocked]
    simp only [axes,obstruction,blocked,targetDigit,if_neg h,one_rank]

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Expand both terminal acceptance tests as
-- finite alternating sums. The two masks use the same trial.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
variable {a b d : ℕ}

def negative (e : ℕ) (u : Fin 256) (r : Fin 8) (v : Trial true a b d)
    (s : Finset ℕ) := ∀ j ∈ s, obstruction e u (shiftTrial r v) j

def weighted (r l : Fin 8) (h : Job) (v : Panel a b d) (s t : Finset ℕ) :=
  if negative h.1 v.1 r v.2.2 s ∧ negative h.2 v.2.1 l v.2.2 t then
    (packed r l v.2.2 : ℤ) else 0

theorem alternate (s t : Finset ℕ) (P Q : ℕ → Prop) (b : ℤ) :
    alt s (fun u => alt t (fun w => if (∀ i ∈ u, P i) ∧ (∀ j ∈ w, Q j)
      then b else 0)) = if (∀ i ∈ s, ¬P i) ∧ (∀ j ∈ t, ¬Q j) then b else 0 := by
  have E (u : Finset ℕ) :
      alt t (fun w => if (∀ i ∈ u, P i) ∧ (∀ j ∈ w, Q j) then b else 0) =
      if ∀ i ∈ u, P i then (if ∀ j ∈ t, ¬Q j then b else 0) else 0 := by
    by_cases h : ∀ i ∈ u, P i
    · rw [if_pos h]
      refine Eq.trans ?_ (alt_all t Q b)
      exact congrArg (alt t) (funext fun w => if_congr (and_iff_right h) rfl rfl)
    · rw [if_neg h]
      have f : (fun w : Finset ℕ => if (∀ i ∈ u, P i) ∧ (∀ j ∈ w, Q j)
          then b else 0) = fun _ => 0 :=
        funext fun _ => if_neg (mt And.left h)
      rw [f]
      simp [alt]
  simp only [E]
  rw [alt_all s P]
  simp only [← ite_and]

theorem joint_sum {α : Type} [Fintype α] (s t : Finset ℕ)
    (f : α → Finset ℕ → Finset ℕ → ℤ) (g : α → ℕ)
    (h : ∀ v, alt s (fun i => alt t (f v i)) = (g v : ℤ)) :
    alt s (fun i => alt t (fun j => ∑ v, f v i j)) = ((∑ v, g v : ℕ) : ℤ) := by
  simp only [alt_sum,Nat.cast_sum]
  exact sum_congr rfl fun v _ => h v

theorem switch_ite {A B : Prop} {u : Decidable A} {w : Decidable B} {z : ℤ}
    (h : A ↔ B) : @ite ℤ A u z 0 = @ite ℤ B w z 0 := by
  letI := u
  letI := w
  exact if_congr h rfl rfl

theorem single_joint (r l : Fin 8) (h : Job) (v : Panel a b d) :
    alt (axes h.1) (fun s => alt (axes h.2) (weighted r l h v s)) =
      ((if bothAt h r l v then packed r l v.2.2 else 0 : ℕ) : ℤ) := by
  rw [Nat.cast_ite,Nat.cast_zero]
  let P := obstruction h.1 v.1 (shiftTrial r v.2.2)
  let Q := obstruction h.2 v.2.1 (shiftTrial l v.2.2)
  have aux := alternate (axes h.1) (axes h.2) P Q ↑(packed r l v.2.2)
  refine Eq.trans ?_ (Eq.trans aux ?_)
  · refine congrArg (alt (axes h.1)) (funext fun s => ?_)
    refine congrArg (alt (axes h.2)) (funext fun t => ?_)
    unfold weighted negative
    exact switch_ite Iff.rfl
  exact switch_ite (and_congr (enabled_eq h.1 v.1 r v.2.2).symm
    (enabled_eq h.2 v.2.1 l v.2.2).symm)

theorem signed_joint (r l : Fin 8) (h : Job) :
    alt (axes h.1) (fun s => alt (axes h.2) (fun t =>
      ∑ v : Panel a b d, weighted r l h v s t)) =
      (tallyAt (a:=a) (b:=b) (d:=d) r l (bothAt h r l) : ℤ) := by
  exact joint_sum (axes h.1) (axes h.2) (weighted r l h)
    (fun v : Panel a b d => if bothAt h r l v then packed r l v.2.2 else 0)
    (single_joint r l h)

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. A pair of mask constraints separates
-- across visitors with the two order bits and the near visitors.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
variable {a b d : ℕ}

def low (m : Bool) (e : ℕ) (u : Fin 256) (r : Fin 8) (s : Finset ℕ)
    (w : Owner true) :=
  ∀ j ∈ s, offered m (shiftOne r w) j ≤ targetDigit e u j

def near (r : Fin 8) (s : Finset ℕ) (w : Fin d → Guest true) :=
  ∀ j ∈ s, ¬∀ x ∈ sib j, seen (fun i => (shiftOne r (w i,0)).1.1.val) x

theorem separate_mask (e : ℕ) (u : Fin 256) (r : Fin 8) (s : Finset ℕ)
    (w : Trial true a b d) :
    negative e u r w s ↔ (∀ i, low false e u r s (w.1 i)) ∧
      (∀ i, low true e u r s (w.2.1 i)) ∧ near r s w.2.2 := by
  simp only [negative,obstruction,low,near,shiftTrial]
  exact ⟨fun h => ⟨fun i j hj => (h j hj).1 i,
    fun i j hj => (h j hj).2.1 i, fun j hj => (h j hj).2.2⟩,
    fun h j hj => ⟨fun i => h.1 i j hj,fun i => h.2.1 i j hj,h.2.2 j hj⟩⟩

def ownerPrice (m : Bool) (h : Job) (r l : Fin 8) (s t : Finset ℕ) (u v : Fin 256) :=
  ∑ w : Owner true, if low m h.1 u r s w ∧ low m h.2 v l t w then token r l w.1 else 0

def nearPrice (d : ℕ) (r l : Fin 8) (s t : Finset ℕ) :=
  ∑ w : Fin d → Guest true, if near r s w ∧ near l t w then ∏ i, token r l (w i) else 0

theorem repeated (P Q : Owner true → Prop) (n : ℕ) (r l : Fin 8) :
    (∑ w, if P w ∧ Q w then token r l w.1 else 0)^n =
    ∑ a : Fin n → Owner true, if (∀ i, P (a i)) ∧ (∀ i, Q (a i)) then
      ∏ i, token r l (a i).1 else 0 := by
  rw [show (∑ w, if P w ∧ Q w then token r l w.1 else 0)^n =
    ∏ _i : Fin n, ∑ w, if P w ∧ Q w then token r l w.1 else 0 by simp]
  rw [Fintype.prod_sum (κ:=fun _ : Fin n => Owner true)]
  simp only [prod_ite_zero,mem_univ,true_implies,forall_and]

theorem triple {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {f : A → ℕ} {g : B → ℕ} {h : C → ℕ} {k : A × B × C → ℕ}
    (eq : ∀ a b c, f a * g b * h c = k (a,b,c)) :
    (∑ a, f a) * (∑ b, g b) * (∑ c, h c) = ∑ w, k w := by
  rw [mul_assoc,sum_mul,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [sum_mul,mul_sum,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  rw [← mul_assoc,mul_sum]
  exact sum_congr rfl fun c _ => eq a b c

theorem factored (h : Job) (r l : Fin 8) (s t : Finset ℕ) (u v : Fin 256) :
    (ownerPrice false h r l s t u v)^a * (ownerPrice true h r l s t u v)^b * nearPrice d r l s t =
      ∑ w : Trial true a b d, if negative h.1 u r w s ∧ negative h.2 v l w t then
        packed r l w else 0 := by
  unfold ownerPrice
  rw [repeated (low false h.1 u r s) (low false h.2 v l t) a r l,
      repeated (low true h.1 u r s) (low true h.2 v l t) b r l]
  unfold nearPrice
  apply triple
  intro x y z
  simp only [separate_mask,packed,ite_mul,mul_ite,mul_zero,zero_mul,← ite_and]
  exact if_congr (by tauto) rfl rfl

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Evaluate the two owner classes independently
-- at each threshold pair, then average the two target ranks.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear

def blend (h : Job) (r l : Fin 8) (s t : Finset ℕ) (a b : ℕ) :=
  ∑ u, ∑ v, ownerPrice false h r l s t u v ^ a * ownerPrice true h r l s t u v ^ b

theorem packed_joint (h : Job) (r l : Fin 8) (s t : Finset ℕ) (a b d : ℕ) :
    (↑(blend h r l s t a b * nearPrice d r l s t) : ℤ) =
      ∑ v : Panel a b d, weighted r l h v s t := by
  rw [blend,sum_mul,Fintype.sum_prod_type,Nat.cast_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_mul,Fintype.sum_prod_type,Nat.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [factored,Nat.cast_sum]
  simp only [weighted,Nat.cast_ite,Nat.cast_zero]

def folded (h : Job) (r l : Fin 8) (a b d : ℕ) :=
  Int.toNat (alt (axes h.1) fun s => alt (axes h.2) fun t =>
    ↑(blend h r l s t a b * nearPrice d r l s t))

theorem folded_eq (h : Job) (r l : Fin 8) (a b d : ℕ) :
    folded h r l a b d = tallyAt (a:=a) (b:=b) (d:=d) r l (bothAt h r l) := by
  simp only [folded,packed_joint,signed_joint,Int.toNat_natCast]

theorem price_count (a b d k e f i j : ℕ) (r l : Fin 8) (he : e ≠ 0)
    (hf : k ≠ 1 → f ≠ 0) :
    tallyAt (a:=a) (b:=b) (d:=d) r l (scopeRanks k e f i j r l) =
    folded (job k e f i j) r l a b d := by
  rw [compare_jobs _ _ _ _ _ _ _ _ _ _ he hf,folded_eq]

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Reduce the 56 ordered unequal leaves to three common-prefix lengths.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear

open ShrincsGolfCandidate.CodeW

def plusLeaf (r x : Fin 8) : Fin 8 :=
  ⟨x.val ^^^ r.val,Nat.xor_lt_two_pow (show x.val < 2^3 from x.isLt) r.isLt⟩

def canonical (d : Fin 8) : Fin 8 := if d.val ≥ 4 then 4 else if d.val ≥ 2 then 2 else d

def turn (d x : Fin 8) : Fin 8 :=
  if canonical d = canonical x then plusLeaf (canonical d) (plusLeaf d x) else x

theorem turn_back : ∀ d p, turn d (turn d p) = p := by decide +kernel

theorem translate_back (r p : Fin 8) : plusLeaf r (plusLeaf r p) = p :=
  Fin.ext (by simp [plusLeaf,Nat.xor_assoc])

def orbit (r l : Fin 8) : Equiv.Perm (Fin 8) where
  toFun p := turn (plusLeaf r l) (plusLeaf r p)
  invFun x := plusLeaf r (turn (plusLeaf r l) x)
  left_inv p := by simp only [turn_back,translate_back]
  right_inv x := by simp only [translate_back,turn_back]

theorem orbit_l : ∀ r l, orbit r l l = canonical (plusLeaf r l) := by decide +kernel

theorem orbit_r : ∀ r l, orbit r l r = 0 := by decide +kernel

def sameLevel (x y : Fin 8) :=
  ∀ j < 4, agr 3 j 0 x.val ↔ agr 3 j 0 y.val

instance testLevel (x y : Fin 8) : Decidable (sameLevel x y) := by
  unfold sameLevel
  infer_instance

def Carries (π : Equiv.Perm (Fin 8)) (r : Fin 8) :=
  ∀ p : Fin 8, sameLevel (plusLeaf r p) (plusLeaf (π r) (π p))

instance testCarries (π : Equiv.Perm (Fin 8)) (r : Fin 8) : Decidable (Carries π r) := by
  unfold Carries
  infer_instance

theorem carries_first : ∀ r l, Carries (orbit r l) r := by decide +kernel

theorem carries_second : ∀ r l, Carries (orbit r l) l := by decide +kernel

theorem same_sib {x y : Fin 8} (h : sameLevel x y) (j : ℕ) (hj : j < 3) :
    x.val ∈ sib j ↔ y.val ∈ sib j := by
  simp only [sib,mem_filter,mem_range,x.isLt,y.isLt,true_and]
  exact and_congr (h j (by omega)) (not_congr (h (j+1) (by omega)))

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Preserve both mask events under each permitted change of labels.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear

open ShrincsGolfCandidate.CodeW
variable {π : Equiv.Perm (Fin 8)} {r : Fin 8} {j d : ℕ}

def mapGuest (π : Equiv.Perm (Fin 8)) : Equiv.Perm (Guest true) :=
  Equiv.prodCongr π (Equiv.refl _)

def mapOwner (π : Equiv.Perm (Fin 8)) : Equiv.Perm (Owner true) :=
  Equiv.prodCongr (mapGuest π) (Equiv.refl _)

theorem site_iff (r : Fin 8) (v : Fin d → Guest true) (j : ℕ) :
    (∀ x ∈ sib j, seen (fun i => (shiftOne r (v i,0)).1.1.val) x) ↔
      ∀ p : Fin 8, (plusLeaf r p).val ∈ sib j → ∃ i, (v i).1 = p := by
  constructor
  · intro h p hp
    obtain ⟨i,hi⟩ := h _ hp
    have H : plusLeaf r (v i).1 = plusLeaf r p := Fin.ext hi
    exact ⟨i,by simpa only [translate_back] using congrArg (plusLeaf r) H⟩
  · intro h x hx
    let u : Fin 8 := ⟨x,mem_range.mp (mem_filter.mp hx).1⟩
    obtain ⟨i,hi⟩ := h (plusLeaf r u) (by rw [translate_back]; exact hx)
    refine ⟨i,?_⟩
    change (plusLeaf r (v i).1).val = x
    rw [hi,translate_back]

theorem near_preserves (h : Carries π r) (hj : j < 3) (v : Fin d → Guest true) :
    (∀ x ∈ sib j, seen (fun i => (shiftOne r (v i,0)).1.1.val) x) ↔
    (∀ x ∈ sib j, seen (fun i => (shiftOne (π r) (mapGuest π (v i),0)).1.1.val) x) := by
  rw [site_iff,site_iff]
  constructor
  · intro H p hp
    obtain ⟨p,rfl⟩ := π.surjective p
    obtain ⟨i,hi⟩ := H p ((same_sib (h p) j hj).mpr hp)
    exact ⟨i,congrArg π hi⟩
  · intro H p hp
    obtain ⟨i,hi⟩ := H (π p) ((same_sib (h p) j hj).mp hp)
    exact ⟨i,π.injective hi⟩

theorem offer_preserves (h : Carries π r) (hj : j < 3) (m : Bool) (x : Owner true) :
    offered m (shiftOne r x) j = offered m (shiftOne (π r) (mapOwner π x)) j := by
  change offered3 (energyAt true m 0) x.2 (plusLeaf r x.1.1).val j =
    offered3 (energyAt true m 0) x.2 (plusLeaf (π r) (π x.1.1)).val j
  simp only [offered3,h x.1.1 j (by omega),h x.1.1 (j+1) (by omega)]

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Move the shared trial, preserving both its test and its hit counts.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear

variable {π : Equiv.Perm (Fin 8)} {r l : Fin 8} {a b d : ℕ}

def reTrial (π : Equiv.Perm (Fin 8)) : Equiv.Perm (Trial true a b d) :=
  Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) (mapOwner π))
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) (mapOwner π))
      (Equiv.arrowCongr (Equiv.refl _) (mapGuest π)))

def rePanel (π : Equiv.Perm (Fin 8)) : Equiv.Perm (Panel a b d) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (reTrial π))

theorem same_block (h : Carries π r) (e : ℕ) (u : Fin 256) (v : Trial true a b d)
    {j : ℕ} (hj : j < 3) :
    obstruction e u (shiftTrial r v) j ↔
      obstruction e u (shiftTrial (π r) (reTrial π v)) j := by
  refine and_congr (forall_congr' fun i => ?_) (and_congr (forall_congr' fun i => ?_)
    (not_congr (near_preserves h hj v.2.2)))
  · exact iff_of_eq (congrArg (· ≤ targetDigit e u j)
      (offer_preserves h hj false (v.1 i)))
  · exact iff_of_eq (congrArg (· ≤ targetDigit e u j)
      (offer_preserves h hj true (v.2.1 i)))

theorem enabled_move (h : Carries π r) (e : ℕ) (u : Fin 256) (v : Trial true a b d) :
    enabled e u r v ↔ enabled e u (π r) (reTrial π v) := by
  rw [enabled_eq,enabled_eq]
  refine forall_congr' fun j => forall_congr' fun hj => not_congr (same_block h e u v ?_)
  exact mem_range.mp hj

theorem token_move (π : Equiv.Perm (Fin 8)) (v : Guest true) :
    token (π r) (π l) (mapGuest π v) = token r l v := by
  change (2^88)^((if π v.1 = π r then 1 else 0) + 7*(if π v.1 = π l then 1 else 0)) = _
  simp only [π.injective.eq_iff]
  rfl

theorem packet_move (π : Equiv.Perm (Fin 8)) (v : Trial true a b d) :
    packed (π r) (π l) (reTrial π v) = packed r l v := by
  unfold packed
  exact congrArg₂ (· * ·)
    (congrArg₂ (· * ·)
      (prod_congr rfl fun i _ => token_move π (v.1 i).1)
      (prod_congr rfl fun i _ => token_move π (v.2.1 i).1))
    (prod_congr rfl fun i _ => token_move π (v.2.2 i))

theorem packed_change (h : Carries π r) (g : Carries π l) (x : Job) :
    tallyAt (a:=a) (b:=b) (d:=d) r l (bothAt x r l) =
      tallyAt (a:=a) (b:=b) (d:=d) (π r) (π l) (bothAt x (π r) (π l)) := by
  apply Fintype.sum_equiv (rePanel π)
  intro v
  exact if_congr (and_congr (enabled_move h x.1 v.1 v.2.2)
    (enabled_move g x.2 v.2.1 v.2.2)) (packet_move π v.2.2).symm rfl

theorem folded_move (r l : Fin 8) (x : Job) :
    folded x r l a b d = folded x 0 (canonical (plusLeaf r l)) a b d := by
  rw [folded_eq,packed_change (carries_first r l) (carries_second r l) x,
    orbit_r,orbit_l,folded_eq]

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Collect the two terminal assignments by the first differing bit.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear


def translation (r : Fin 8) : Equiv.Perm (Fin 8) where
  toFun := plusLeaf r
  invFun := plusLeaf r
  left_inv := translate_back r
  right_inv := translate_back r

theorem orbit_sum (T : Fin 8 → ℚ) (Z : T 0 = 0) :
    (∑ r : Fin 8, ∑ l : Fin 8, T (canonical (plusLeaf r l))) =
      8*(T 1 + 2*T 2 + 4*T 4) := by
  have K (r : Fin 8) :
      (∑ l : Fin 8, T (canonical (plusLeaf r l))) = T 1 + 2*T 2 + 4*T 4 := by
    refine Eq.trans (Fintype.sum_equiv (translation r)
      (fun l => T (canonical (plusLeaf r l))) (fun p => T (canonical p)) (fun _ => rfl)) ?_
    rw [show (∑ p : Fin 8, T (canonical p)) =
        T 0+(T 1+(T 2+(T 2+(T 4+(T 4+(T 4+(T 4+0))))))) by
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] <;> rfl]
    rw [Z]
    ring
  simp only [K,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

theorem neq_canon (r l : Fin 8) : (l ≠ r) ↔ canonical (plusLeaf r l) ≠ 0 := by
  have h := not_congr (show orbit r l l = orbit r l r ↔ l = r from (orbit r l).injective.eq_iff)
  rw [orbit_r,orbit_l] at h
  exact h.symm

def markTotal (g : ℕ → ℕ) (k e f i : ℕ) (j : Fin 79) (D : Fin 24) (a b d : ℕ) (l : Fin 8) :=
  ∑ m ∈ range 7, ∑ n ∈ range 7,
    (Live.End.field 88 (folded (job k e f m n) 0 l a b d) (m+7*n) : ℚ) *
      assigned g k i j D 0 l m n

theorem mark_zero (g : ℕ → ℕ) (k e f i : ℕ) (j : Fin 79) (D : Fin 24) (a b d : ℕ) :
    markTotal g k e f i j D a b d 0 = 0 := by
  simp [markTotal,assigned]

theorem mark_price (g : ℕ → ℕ) (k e f i : ℕ) (j : Fin 79) (D : Fin 24)
    (a b d : ℕ) (r l : Fin 8) (he : e ≠ 0) (hf : k ≠ 1 → f ≠ 0) :
    total g k e f i j D a b d r l =
      markTotal g k e f i j D a b d (canonical (plusLeaf r l)) := by
  unfold total charge markTotal
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [price_count a b d k e f m n r l he hf,folded_move r l]
  simp only [assigned,neq_canon r l]

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Count both simultaneous constraints by coordinatewise minima.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear

open ShrincsGolfCandidate.CodeW

def capAt (p j x : ℕ) (s : Finset ℕ) :=
  if j ∈ s then
    if agr 3 j 0 p then
      if agr 3 (j+1) 0 p then x else 0
    else cap3 j
  else cap3 j

theorem capAt_le (p j x : ℕ) (s : Finset ℕ) (hx : j ∈ s → x < cap3 j) :
    capAt p j x s ≤ cap3 j := by
  unfold capAt
  split
  next h =>
    have := hx h
    split_ifs <;> omega
  · exact le_rfl

theorem capAt_iff (p j x e : ℕ) (s : Finset ℕ) (v : Fin 256)
    (hx : j ∈ s → x < cap3 j) (hv : digitAt e v j < cap3 j) :
    digitAt e v j < capAt p j x s ↔ (j ∈ s → offered3 e v p j ≤ x) := by
  unfold capAt offered3
  split_ifs <;> first | omega | simp_all

def pole (w r : Fin 8) (s : Finset ℕ) (x : ℕ → ℕ) (j : ℕ) :=
  capAt (w.val ^^^ r.val) j (x j) s

def ValidMask (s : Finset ℕ) (e : ℕ) :=
  s ⊆ axes e ∧ (e = 0 ∨ e = 8 ∨ e = 9)

variable {s t : Finset ℕ} {e : ℕ}

theorem mask_valid (hs : ValidMask s e) {j : ℕ} (hj : j ∈ s) :
    j < 3 ∧ (e = 0 ∨ e = 8 ∨ e = 9) :=
  ⟨mem_range.mp (hs.1 hj),hs.2⟩

theorem target_bound (he : e = 0 ∨ e = 8 ∨ e = 9) (u : Fin 256) (j : ℕ) (hj : j < 3) :
    targetDigit e u j < cap3 j := by
  by_cases h : e = 0
  · rw [targetDigit,if_pos h]
    interval_cases j <;> decide
  · rw [targetDigit,if_neg h]
    exact digit_bound (he.resolve_left h) u j hj

theorem limit_bound (hs : ValidMask s e) (u : Fin 256) (w r : Fin 8) (j : ℕ) :
    pole w r s (targetDigit e u) j ≤ cap3 j := by
  apply capAt_le
  intro hj
  obtain ⟨h1,h2⟩ := mask_valid hs hj
  exact target_bound h2 u j h1

def level (m : Bool) := if m then 8 else 9

theorem level_ok (m : Bool) : level m = 8 ∨ level m = 9 := by cases m <;> decide

theorem low_iff (hs : ValidMask s e) (u : Fin 256) (r : Fin 8) (m : Bool) (w : Owner true) :
    low m e u r s w ↔
      ∀ j < 3, digitAt (level m) w.2 j < pole w.1.1 r s (targetDigit e u) j := by
  have K (j : ℕ) (hj : j < 3) := capAt_iff (w.1.1.val ^^^ r.val) j (targetDigit e u j)
    (level m) s w.2 (fun h => target_bound (mask_valid hs h).2 u j hj)
    (digit_bound (level_ok m) w.2 j hj)
  exact ⟨fun h j hj => (K j hj).mpr (h j),fun h j hj =>
    (K j (mask_valid hs hj).1).mp (h j (mask_valid hs hj).1) hj⟩

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Use the same certified rank prefixes for each pair of leaves.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear


def caps (w r l : Fin 8) (s t : Finset ℕ) (x y : ℕ → ℕ) (j : ℕ) :=
  min (pole w r s x j) (pole w l t y j)

def reads (m : Bool) (x : ℕ → ℕ) := readAt (level m) (x 0) (x 1) (x 2)

theorem switch_nat {A B : Prop} {u : Decidable A} {w : Decidable B} {z : ℕ}
    (h : A ↔ B) : @ite ℕ A u z 0 = @ite ℕ B w z 0 := by
  letI := u
  letI := w
  exact if_congr h rfl rfl

theorem reads_eq (m : Bool) (x : ℕ → ℕ) (hx : ∀ j, x j ≤ cap3 j) :
    reads m x = ∑ u, flag (∀ j < 3, digitAt (level m) u j < x j) := by
  have E := prefixCount (x:=x 0) (y:=x 1) (z:=x 2) (level_ok m) (Nat.lt_succ_of_le (hx 0))
    (Nat.lt_succ_of_le (hx 1)) (Nat.lt_succ_of_le (hx 2))
  refine Eq.trans E ?_
  apply sum_congr rfl
  intro u _
  unfold flag
  refine switch_nat ?_
  exact ⟨fun h j hj => by interval_cases j <;> first | exact h.1 | exact h.2.1 | exact h.2.2,
    fun h => ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide)⟩⟩

variable {s t : Finset ℕ} {h : Job}

def ownerGrid (m : Bool) (r l : Fin 8) (s t : Finset ℕ) (x y : ℕ → ℕ) :=
  ∑ w : Guest true, reads m (caps w.1 r l s t x y) * token r l w

theorem owner_grid (m : Bool) (r l : Fin 8) (hs : ValidMask s h.1)
    (ht : ValidMask t h.2) (u v : Fin 256) :
    ownerGrid m r l s t (targetDigit h.1 u) (targetDigit h.2 v) = ownerPrice m h r l s t u v := by
  rw [ownerPrice,Fintype.sum_prod_type,ownerGrid]
  apply sum_congr rfl
  intro w _
  rw [reads_eq m (caps w.1 r l s t (targetDigit h.1 u) (targetDigit h.2 v))
    (fun j => (min_le_left _ _).trans (limit_bound hs u w.1 r j)),sum_mul]
  apply sum_congr rfl
  intro y _
  rw [flag,ite_mul,one_mul,zero_mul]
  refine switch_nat ?_
  rw [low_iff hs,low_iff ht]
  simp only [caps,lt_min_iff,forall_and]

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Evaluate the target ranks by their certified book multiplicities.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear

open ShrincsGolfCandidate.S2769.PairedVerify (books)

def copies (e : ℕ) := if e = 0 then [([],256)] else runs (if e = 8 then 8 else 9)

def reduced (e : ℕ) (g : (ℕ → ℕ) → ℕ) :=
  ((copies e).map fun w => w.2 * g (fun j => w.1.getD j 0)).sum

theorem reduced_eq (e : ℕ) (g : (ℕ → ℕ) → ℕ) :
    reduced e g = ∑ u, g (targetDigit e u) := by
  by_cases hz : e = 0
  · have H (u : Fin 256) : targetDigit e u = (fun _ => 0) := by
      funext j
      simp [targetDigit,hz]
    simp only [H]
    simp [reduced,copies,hz]
  have H (u : Fin 256) : targetDigit e u = digitAt e u := by
    funext j
    simp [targetDigit,hz]
  simp only [H]
  let row := fun w : List ℕ => g (fun j => w.getD j 0)
  have size : (books.table e).length = 256 := by
    by_cases h : e = 8
    · subst e; exact books.eight.1
    rw [show books.table e = books.table 9 by simp [books,h]]
    exact books.nine.1
  have hw : books.table e = Solo.unpack (copies e) := by
    by_cases h : e = 8
    · subst e; exact runs_spec.1.symm
    rw [show books.table e = books.table 9 by simp [books,h],copies,if_neg hz,if_neg h]
    exact runs_spec.2.symm
  change _ = ∑ u : Fin 256, row ((books.table e).getD u.val [])
  rw [Solo.sum_book size row,hw,Solo.unpack_sum]
  rfl

def mixedRanks (h : Job) (r l : Fin 8) (s t : Finset ℕ) (a b : ℕ) :=
  reduced h.1 fun x => reduced h.2 fun y =>
    ownerGrid false r l s t x y ^ a * ownerGrid true r l s t x y ^ b

theorem mixedRanks_eq {h : Job} {s t : Finset ℕ} (r l : Fin 8)
    (hs : ValidMask s h.1) (ht : ValidMask t h.2) (a b : ℕ) :
    mixedRanks h r l s t a b = blend h r l s t a b := by
  simp only [mixedRanks,reduced_eq,owner_grid _ _ _ hs ht,blend]

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Apply the visitor-label expansion of
-- PairedVisits and CodeWLiveRank to two translated sibling sets.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear

theorem excluded {α : Type} (x : α → ℕ) (s : Finset ℕ) :
    (∀ i, x i ∉ s) ↔ ∀ j ∈ s, ¬seen x j :=
  ⟨fun h j hj ⟨i,hi⟩ => h i (hi.symm ▸ hj),fun h i hi => h _ hi ⟨i,rfl⟩⟩

theorem all_sites {α : Type} (x : α → ℕ) (s : Finset ℕ) :
    (∀ j ∈ s.biUnion sib, ¬¬seen x j) ↔ ∀ i ∈ s, ∀ j ∈ sib i, seen x j := by
  simp only [not_not,mem_biUnion]
  exact ⟨fun h i hi j hj => h _ ⟨i,hi,hj⟩,fun h j ⟨i,hi,hj⟩ => h i hi j hj⟩

def exclude {α : Type} (x y : α → ℕ) (b : ℤ) (s t : Finset ℕ) :=
  if (∀ i, x i ∉ s) ∧ (∀ i, y i ∉ t) then b else 0

theorem labels_both {α : Type} (x y : α → ℕ) (b : ℤ) (s t : Finset ℕ) :
    alt (s.biUnion sib) (fun u => alt (t.biUnion sib) (exclude x y b u)) =
    if (∀ i ∈ s, ∀ j ∈ sib i, seen x j) ∧ (∀ i ∈ t, ∀ j ∈ sib i, seen y j)
      then b else 0 := by
  have aux := alternate (s.biUnion sib) (t.biUnion sib)
    (fun j => ¬seen x j) (fun j => ¬seen y j) b
  refine Eq.trans ?_ (Eq.trans aux ?_)
  · refine congrArg (alt (s.biUnion sib)) (funext fun u => ?_)
    refine congrArg (alt (t.biUnion sib)) (funext fun v => ?_)
    unfold exclude
    exact switch_ite (and_congr (excluded x _) (excluded y _))
  · exact switch_ite (and_congr (all_sites x s) (all_sites y t))

theorem absent_both {α : Type} (x y : α → ℕ) (b : ℤ) (s t : Finset ℕ) :
    alt s (fun a => alt t fun c => alt (a.biUnion sib) fun u =>
      alt (c.biUnion sib) (exclude x y b u)) =
    if (∀ i ∈ s, ¬∀ j ∈ sib i, seen x j) ∧ (∀ i ∈ t, ¬∀ j ∈ sib i, seen y j)
      then b else 0 := by
  simp only [labels_both]
  have aux := alternate s t (fun i => ∀ j ∈ sib i, seen x j) (fun i => ∀ j ∈ sib i, seen y j) b
  refine Eq.trans ?_ (Eq.trans aux (switch_ite Iff.rfl))
  refine congrArg (alt s) (funext fun u => ?_)
  refine congrArg (alt t) (funext fun v => ?_)
  exact switch_ite Iff.rfl

def leafOf (r : Fin 8) (v : Guest true) := (shiftOne r (v,0)).1.1.val

def tile (r l : Fin 8) (s t : Finset ℕ) :=
  ∑ w : Guest true, if leafOf r w ∉ s ∧ leafOf l w ∉ t then token r l w else 0

theorem powered (r l : Fin 8) (s t : Finset ℕ) (d : ℕ) :
    (↑(tile r l s t ^ d) : ℤ) = ∑ w : Fin d → Guest true,
       exclude (fun i => leafOf r (w i)) (fun i => leafOf l (w i))
         ↑(∏ i, token r l (w i)) s t := by
  rw [show tile r l s t ^ d = ∏ _i : Fin d, tile r l s t by simp]
  unfold tile
  rw [Fintype.prod_sum (κ:=fun _ : Fin d => Guest true)]
  simp only [prod_ite_zero,mem_univ,true_implies,forall_and,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_zero,exclude]
  exact sum_congr rfl fun _ _ => switch_ite Iff.rfl

def nearTable (d : ℕ) (r l : Fin 8) (s t : Finset ℕ) :=
  Int.toNat (alt s fun a => alt t fun b =>
    alt (a.biUnion sib) fun u => alt (b.biUnion sib) fun v => ↑(tile r l u v ^ d))

theorem sum_label {α : Type} [Fintype α] {d : ℕ} (X Y : α → ℕ) (g : α → ℕ)
    (s t : Finset ℕ) (P Q : (Fin d → α) → Prop)
    (price : Finset ℕ → Finset ℕ → ℕ)
    (hp : ∀ w, (∀ i ∈ s, ¬∀ j ∈ sib i, seen (fun k => X (w k)) j) ↔ P w)
    (hq : ∀ w, (∀ i ∈ t, ¬∀ j ∈ sib i, seen (fun k => Y (w k)) j) ↔ Q w)
    (hf : ∀ u v, (↑(price u v) : ℤ) = ∑ w : Fin d → α,
       exclude (fun i => X (w i)) (fun i => Y (w i)) ↑(∏ i, g (w i)) u v) :
    Int.toNat (alt s fun a => alt t fun b =>
      alt (a.biUnion sib) fun u => alt (b.biUnion sib) fun v => ↑(price u v)) =
    ∑ w : Fin d → α, if P w ∧ Q w then ∏ i, g (w i) else 0 := by
  have E : (alt s fun a => alt t fun b =>
    alt (a.biUnion sib) fun u => alt (b.biUnion sib) fun v => (↑(price u v) : ℤ)) =
    ↑(∑ w : Fin d → α, if P w ∧ Q w then ∏ i, g (w i) else 0) := by
    simp only [hf,alt_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
    refine sum_congr rfl fun w _ => ?_
    refine Eq.trans (absent_both (fun i => X (w i)) (fun i => Y (w i)) ↑(∏ i, g (w i)) s t) ?_
    exact switch_ite (and_congr (hp w) (hq w))
  rw [E,Int.toNat_natCast]

theorem near_eq (d : ℕ) (r l : Fin 8) (s t : Finset ℕ) :
    nearTable d r l s t = nearPrice d r l s t := by
  exact sum_label (leafOf r) (leafOf l) (token r l) s t (near (d:=d) r s) (near l t)
    (fun u v => tile r l u v ^ d) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun u v => powered r l u v d)

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Price each final branch using only the two certified book tables.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear


def terminalCell (h : Job) (p : Fin 8) (a b d : ℕ) :=
  Int.toNat (alt (axes h.1) fun s => alt (axes h.2) fun t =>
    ↑(mixedRanks h 0 p s t a b * nearTable d 0 p s t))

def GoodJob (x : Job) :=
  (x.1 = 0 ∨ x.1 = 8 ∨ x.1 = 9) ∧ (x.2 = 0 ∨ x.2 = 8 ∨ x.2 = 9)

theorem cell_ok {x : Job} (hx : GoodJob x) (p : Fin 8) (a b d : ℕ) :
    terminalCell x p a b d = folded x 0 p a b d := by
  unfold terminalCell folded alt
  apply congrArg Int.toNat
  apply sum_congr rfl
  intro s hs
  apply congrArg (fun z => (-1:ℤ)^s.card*z)
  apply sum_congr rfl
  intro t ht
  simp only [near_eq,mixedRanks_eq 0 p (show ValidMask s x.1 from ⟨mem_powerset.mp hs,hx.1⟩)
    (show ValidMask t x.2 from ⟨mem_powerset.mp ht,hx.2⟩)]

def readPrice (g : ℕ → ℕ) (k e f i : ℕ) (j : Fin 79) (D : Fin 24) (a b d : ℕ) (l : Fin 8) :=
  ∑ m ∈ range 7, ∑ n ∈ range 7,
    (Live.End.field 88 (terminalCell (job k e f m n) l a b d) (m+7*n) : ℚ) *
      assigned g k i j D 0 l m n

theorem read_ok (g : ℕ → ℕ) (k e f i : ℕ) (j : Fin 79) (D : Fin 24)
    (a b d : ℕ) (l : Fin 8) (he : e = 8 ∨ e = 9) (hf : k ≠ 1 → f = 8 ∨ f = 9) :
    readPrice g k e f i j D a b d l = markTotal g k e f i j D a b d l := by
  have H (m n : ℕ) : GoodJob (job k e f m n) := by
    by_cases hk : k = 1
    · by_cases ht : n < m <;> simp [job,hk,GoodJob,ht,he]
    · simp [job,hk,GoodJob,he,hf hk]
  simp only [readPrice,markTotal,cell_ok (H _ _)]

def endRow (T : Fin 8 → ℚ) (a b d : ℕ) :=
  8*(T 1 + 2*T 2 + 4*T 4) / (Fintype.card (Trial true a b d) : ℚ) / (Fintype.card Point : ℚ)

theorem amount_row (g : ℕ → ℕ) (k e f i : ℕ) (j : Fin 79) (D : Fin 24)
    (a b d : ℕ) (h : 0 < a+b) (hm : a+b+d ≤ 6)
    (he : e = 8 ∨ e = 9) (hf : k ≠ 1 → f = 8 ∨ f = 9) :
    amount g k e f i j D a b d = endRow (readPrice g k e f i j D a b d) a b d := by
  have h1 : e ≠ 0 := by omega
  have h2 : k ≠ 1 → f ≠ 0 := fun h => by have := hf h; omega
  rw [form _ _ _ _ _ _ _ h hm,endRow]
  simp only [mark_price _ _ _ _ _ _ _ _ _ _ _ _ h1 h2,
    read_ok _ _ _ _ _ _ _ _ _ _ _ he hf,orbit_sum _ (mark_zero _ _ _ _ _ _ _ _ _ _)]

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Five ordinary transitions from any certified
-- last-pair score law with the same shift and truncation rules.
namespace Pair54.Row.Live.Radix.Replay
open Flow Finset ShrincsGolfCandidate.CodeW
open Paired (histogram)
open High.Cache.Paired.Face (fitsBin Passage slack take_step block_max block_nil inc more)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

class Feed where
  row : ℕ → ℕ → ℕ → ℕ → Pop → ℚ
  up : ∀ q k j i p, row q k j i p ≤ 2^196
  drop : ∀ q k j i p, j < i → row q k j i p = 0
  shift : ∀ q k j a i p, a ≤ j → row q k (j-a) i p = row q k j (a+i) p

variable [Feed] {q k U j : ℕ}
def exactBin (_U q k j : ℕ) (_s : Bool) (d : ℕ) :=
  histogram k (Feed.row q k j) (d-1)

theorem exact_max (s : Bool) (d i : ℕ) (u : Pop) :
    exactBin U q k j s d i u ≤ 2^196 := by
  unfold exactBin
  induction d-1 generalizing i u with
  | zero => rw [histogram]; exact Feed.up _ _ _ _ _
  | succ d ih =>
    rw [histogram]
    exact block_max _ _ fun _ _ _ => ih _ _

theorem exact_nil (s : Bool) (d i : ℕ) (hi : j < i) (u : Pop) :
    exactBin U q k j s d i u = 0 := by
  unfold exactBin
  induction d-1 generalizing i u with
  | zero => rw [histogram]; exact Feed.drop _ _ _ _ _ hi
  | succ d ih =>
    rw [histogram]
    exact block_nil _ _ fun _ _ _ => ih _ (by omega) _

def Sequence (q k d : ℕ) (w : ℕ → Rows) :=
  ∀ j < 79, fitsBin q j (exactBin 0 q k j false d) (w d) (slack q d)

theorem stack_est (U : ℕ) (s : Bool) (_hk : k ≤ 2) (_lq : 2 ≤ q) (_hq : q ≤ 28)
    (hj : j < 79) (d : ℕ) (w : ℕ → Rows) (hw : Sequence q k d w) :
    fitsBin q j (exactBin U q k j s d) (w d) (slack q d) :=
  hw j hj

theorem advance {d : ℕ} (hd : 1 ≤ d) {w : ℕ → Rows}
    (hw : Sequence q k d w) (step : Passage q k (w d) (w (d+1))) :
    Sequence q k (d+1) w := by
  intro j hj
  have H := take_step hj (exact_max (U:=0) (q:=q) (k:=k) (j:=j) false d)
    (exact_nil false d) (hw j hj) step
  rw [show slack q (d+1) = inc q (slack q d) by unfold slack inc more; ring]
  unfold exactBin
  rw [show d+1-1=d-1+1 by omega,histogram]
  exact H

theorem five {w : ℕ → Rows} (hw : Sequence q k 1 w)
    (steps : ∀ d ∈ Icc 1 5, Passage q k (w d) (w (d+1))) :
    Sequence q k 6 w :=
  advance (by decide : 1 ≤ 5)
    (advance (by decide : 1 ≤ 4)
      (advance (by decide : 1 ≤ 3)
        (advance (by decide : 1 ≤ 2)
          (advance le_rfl hw (steps 1 (by decide)))
        (steps 2 (by decide)))
      (steps 3 (by decide)))
    (steps 4 (by decide)))
  (steps 5 (by decide))

end
end Pair54.Row.Live.Radix.Replay

-- 2026-12-18, Kasimir. Scale the endpoint to allow all 64 alternatives
-- while preserving the original upper bound on a histogram cell.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ} {e : Bool}

theorem mass_range (U : ℕ) (s : Bool) (x : State (Fin q)) (z : Seen (Fin q)) (h : Fin q → Stop) :
    0 ≤ endMass U s x z h ∧ endMass U s x z h ≤ 1 := by
  have H := Live.portion_bounds U s (seenNext 12 x z) (drawLast h)
  have hc : 0 ≤ chance middle 12 x z ∧ chance middle 12 x z ≤ 1 := by
    unfold chance
    exact ⟨umean_nonneg fun _ => by split <;> norm_num, umean_le_one_of_ind _⟩
  exact ⟨mul_nonneg hc.1 H.1, (mul_le_of_le_one_left H.1 hc.2).trans H.2⟩

theorem cap_cost (r : EndRule q e) (U k : ℕ) (s : Bool) (j : Fin 79) (i : ℕ)
    (x : State (Fin q)) (z : Seen (Fin q)) (h : Fin q → Stop) :
    r.endCost U k s j i x z h ≤ 64 := by
  rw [endCost,← show (∑ _a : Leaves, (1:ℚ)) = 64 by
    rw [sum_const,card_univ,nsmul_eq_mul, mul_one]
    norm_num [Leaves]]
  refine sum_le_sum fun a _ => ?_
  have X := mass_range U s x z h
  have Y := mass_range U s x (a,z.2) h
  unfold combine orient
  split_ifs
  all_goals first | exact X.2 | exact Y.2 | exact zero_le_one |
    exact (mul_le_of_le_one_left Y.1 X.2).trans Y.2

theorem price_max (r : EndRule q e) (U k : ℕ) (s : Bool) (j : Fin 79) (i : ℕ)
    (p : Live.Pop) : r.priceAt U k s j i p ≤ 64 := by
  rw [priceAt]
  split
  next h =>
    rw [average]
    refine le_trans (umean_mono fun z => ?_) (umean_const (Seen (Fin q)) (64:ℚ)).le
    exact le_trans (umean_mono fun h => cap_cost r _ _ _ _ _ _ _ h)
      (umean_const (Fin q → Stop) (64:ℚ)).le
  next => norm_num

def cell (r : EndRule q e) (k j i : ℕ) (p : Live.Pop) : ℚ :=
  if h : i ≤ j ∧ j-i < 79 then
    2^190 * r.priceAt 16 k true ⟨j-i,h.2⟩ 0 p else 0

def rows (r : ∀ q, EndRule q e) : Live.Radix.Replay.Feed where
  row q := (r q).cell
  up q k j i p := by
    unfold cell
    split
    next h =>
      have P := (r q).price_max 16 k true ⟨j-i,h.2⟩ 0 p
      refine (mul_le_mul_of_nonneg_left P (show (0:ℚ) ≤ 2^190 by positivity)).trans ?_
      norm_num
    next => positivity
  drop q k j i p h := by rw [cell,dif_neg (by omega)]
  shift q k j a i p ha := by
    unfold cell
    split_ifs with h g
    · exact congrArg (fun t : Fin 79 => (2:ℚ)^190 * (r q).priceAt 16 k true t 0 p)
        (show (⟨j-a-i,h.2⟩ : Fin 79) = ⟨j-(a+i),g.2⟩ from Fin.ext (by dsimp; omega))
    · omega
    · omega
    · rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule

-- 2026-12-18, Kasimir. Only valid partitions of a cell carry
-- weight. Keep the four possible orientations until the final division.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live (population Pop load propagate_mul)
open Live.High.Cache.Paired
open Live.High.Cache.Paired.Face (sumAt active)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}

def guarded (g : ℕ → ℕ) (k : ℕ) (j : Fin 79) : RearLines :=
  fun e f a D p => if a ≤ p 0 then rate g k 0 j e f a D p else 0

theorem guarded_valid (g : ℕ → ℕ) (k : ℕ) (j : Fin 79) :
    ValidRear q k 0 g j (guarded g k j) := by
  intro o d y
  have E := two_cards y o.1.2 true
  have h : count8 o.1.2 y ≤ population y 0 := by unfold count8; omega
  rw [guarded,if_pos h]
  exact valid g k 0 j o d y

theorem cell_cost (g : ℕ → ℕ) (k : ℕ) (j : Fin 79) (p : Pop) (hp : load p = q) :
    (finalRule q g).cell k j.val 0 p = 2^190 * rateBill k (guarded g k j) p := by
  obtain ⟨x,rfl⟩ := Live.realize p hp
  have ex : ∃ t : State (Fin q), population t = population x := ⟨x,rfl⟩
  rw [EndRule.cell,dif_pos (show 0 ≤ j.val ∧ j.val-0 < 79 from ⟨Nat.zero_le _,j.isLt⟩),
    EndRule.priceAt,dif_pos ex]
  apply congrArg (_ * ·)
  let G (i : ℕ) := if i=0 then guarded g k j else rate g k i j
  have H (i) : ValidRear q k i g j (G i) := by
    unfold G
    split
    next hi => subst i; exact guarded_valid _ _ _
    next => exact valid _ _ _ _
  have E := price_final 16 k true (G:=G) H 0 (Classical.choose ex)
  rw [Classical.choose_spec ex] at E
  exact E

def scaled (e f : ℕ) (g : RearLines) (p : Pop) :=
  sumAt p false (p 0) e f (fun a _ D u => 2^190 * g e f a D u)

theorem scale_eq (e f : ℕ) (g : RearLines) (p : Pop) :
    scaled e f g p = 2^190 * halfBill e f g p := by
  by_cases h : active p
  · simp only [scaled,halfBill,sumAt,h,if_true,mul_sum,propagate_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
    exact mul_left_comm _ _ _
  · simp [scaled,halfBill,sumAt,h]

theorem rate_eq (g : RearLines) (p : Pop) :
    2^190 * rateBill k g p = if k = 1 then
      (scaled 8 0 g p + scaled 9 0 g p)/2 else
      ((scaled 8 8 g p + scaled 8 9 g p) + (scaled 9 8 g p + scaled 9 9 g p))/4 := by
  rw [rateBill,umean,Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_two,
    Fin.sum_univ_two,Fintype.card_prod,Fintype.card_fin]
  rw [show ((2*2 : ℕ) : ℚ) = 4 by norm_num]
  simp only [scale_eq]
  have h8 : energy 0 false = 8 := rfl
  have h9 : energy 1 false = 9 := rfl
  split_ifs <;> rw [h8,h9] <;> ring

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Commuting the terminal scaling and mark shift
-- with the five common blocks and two opening states.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k U : ℕ} {e : Bool}

theorem diff_tag (j : Fin 79) (i : ℕ) (h : i ≤ j.val) (x : Option ℕ) :
    addTag i x = some j ↔ addTag 0 x = some ⟨j.val-i,by omega⟩ := by
  cases x with
  | none => simp [addTag]
  | some a =>
    simp only [addTag]
    split_ifs <;> simp only [Option.some.injEq,Fin.ext_iff,not_false_eq_true,
      reduceCtorEq,iff_false,false_iff] <;> omega

theorem over_tag (j : Fin 79) (i : ℕ) (h : j.val < i) (x : Option ℕ) :
    addTag i x ≠ some j := by
  cases x with
  | none => simp [addTag]
  | some a =>
    simp only [addTag]
    split
    · intro he; have K := congrArg Fin.val (Option.some.inj he); dsimp at K; omega
    · simp

theorem cell_eq (r : EndRule q e) (U k : ℕ) (s : Bool) (j : Fin 79) (i : ℕ)
    (p : Live.Pop) : r.cell k j.val i p = 2^190 * r.priceAt U k s j i p := by
  rw [cell]
  split
  next h =>
    apply congrArg (_ * ·)
    unfold priceAt
    split
    next hx =>
      unfold average
      apply umean_congr
      intro z
      rw [reduced_eq,reduced_eq,reducedCost,reducedCost]
      exact sum_congr rfl fun a _ => by simp only [diff_tag j i h.1]
    next => rfl
  next h =>
    have H : j.val < i := by omega
    unfold priceAt
    split
    next hx =>
      have Z (x : State (Fin q)) (z : Seen (Fin q)) (b : Fin q → Stop) :
          r.endCost U k s j i x z b = 0 := by
        rw [endCost]
        exact sum_eq_zero fun a _ => if_neg (over_tag j i H _)
      have V (z) : r.endCost U k s j i (Classical.choose hx) z =
          (fun _ => 0) := funext (Z _ z)
      simp only [average,V,umean_const,mul_zero]
    next => rw [mul_zero]

theorem headed_mul (hk : k = 1 ∨ k = 2) (c : ℚ) (U : ℕ) (s : Bool)
    (x : State (Fin q)) (F : Rate) :
    headed U k s x (fun j p => c * F j p) = c * headed U k s x F := by
  unfold headed
  rw [← umean_mul_left]
  refine umean_congr fun a => ?_
  dsimp only
  rw [mul_left_comm c]
  apply congrArg (_ * ·)
  rw [← umean_mul_left]
  apply umean_congr
  intro b
  rw [mul_left_comm c]
  apply congrArg (_ * ·)
  rw [← five_eq hk,← five_eq hk,← umean_mul_left]
  refine umean_congr fun z => ?_
  rw [mul_left_comm c]
  apply congrArg (_ * ·)
  have h (G : Rate) (w : Option (ℕ × State (Fin q))) :
      atEnd (fun i p => c * G i p) w = c * atEnd G w := by
    cases w with
    | none => exact (mul_zero _).symm
    | some a => rfl
  exact h _ _

theorem standard [NeZero U] {r : EndRule q e} (hr : r.Invariant) (hk : k = 1 ∨ k = 2)
    (j : Fin 79) :
    opens U q k (fun _ => r.cell k j.val) =
      2^190 * umean (World U q) (fun w => r.paidNow U k j (info w)) := by
  rw [end_price (g:=fun s => r.priceAt U k s j) hk (valid hr U k · j),opens,opens,← umean_mul_left]
  refine umean_congr fun b => ?_
  rw [← umean_mul_left]
  refine umean_congr fun v => ?_
  rw [← headed_mul hk]
  apply congrArg (headed _ _ _ _)
  exact funext fun i => funext (cell_eq r U k _ j i)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule

-- 2026-12-18, Kasimir. The small table records the second-half
-- price by the exact increment of the score. It is independent of q.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live (population Pop load bracket)
open Live.High.Cache.Paired
open Live.High.Cache.Paired.Face (orders)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {a b d q k : ℕ}

theorem saved (g : ℕ → ℕ) (D : Fin 24) (r l : Fin 8) (v : Trial true a b d) :
    addTag 0 (tagAt g D r l v) = addTag D.val (tagAt g 0 r l v) := by
  unfold tagAt
  split
  · simp [addTag]
  · rfl

theorem shift_price (g : ℕ → ℕ) (k e f : ℕ) (j : Fin 79) (D : Fin 24)
    (h : D.val ≤ j.val) (a b d : ℕ) :
    amount g k e f 0 j D a b d =
      amount g k e f 0 ⟨j.val-D.val,by omega⟩ 0 a b d := by
  unfold amount
  refine umean_congr fun p => umean_congr fun v => sum_congr rfl fun l _ => ?_
  simp only [line,saved g D,EndRule.diff_tag j _ h]

theorem over_price (g : ℕ → ℕ) (k e f : ℕ) (j : Fin 79) (D : Fin 24)
    (h : j.val < D.val) (a b d : ℕ) : amount g k e f 0 j D a b d = 0 := by
  unfold amount
  simp only [line,saved g D,if_neg (EndRule.over_tag j D.val h _),sum_const_zero,umean_const]

abbrev Matrix := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def pre (g : ℕ → ℕ) (k e f t a b d : ℕ) :=
  if h : t < 79 then (2:ℚ)^190 * amount g k (opposite e) (opposite f)
    0 ⟨t,h⟩ 0 a b d else 0

def Certified (g : ℕ → ℕ) (k : ℕ) (A : Matrix) :=
  ∀ e f, orders k e f → ∀ t < 79, ∀ a b d, 0 < a+b → a+b+d ≤ 6 →
    bracket (pre g k e f t a b d) (A e f t a b d) 1 ∧ A e f t a b d < 2^196

def fare (A : Matrix) (e f t a : ℕ) (p : Pop) :=
  if a ≤ p 0 ∧ 0 < p 0 ∧ p 0 + p 1 ≤ 6 then A e f t a (p 0 - a) (p 1) else 0

theorem over_rear (g : ℕ → ℕ) (k e f a : ℕ) (j : Fin 79) (D : Fin 24)
    (h : j.val < D.val) (p : Pop) :
    2^190 * guarded g k j e f a D p = 0 := by
  unfold guarded rate
  split <;> simp only [over_price _ _ _ _ j D h,mul_zero]

theorem fare_est {g : ℕ → ℕ} {A : Matrix} (H : Certified g k A) {e f : ℕ}
    (ho : orders k e f) (j : Fin 79) (D : Fin 24) (h : D.val ≤ j.val) (a : ℕ) (p : Pop) :
    bracket (2^190 * guarded g k j e f a D p) (fare A e f (j.val-D.val) a p) 1 ∧
      fare A e f (j.val-D.val) a p < 2^196 := by
  unfold guarded rate fare
  by_cases ha : a ≤ p 0
  · rw [if_pos ha]
    split
    next ht =>
      have lt : j.val-D.val < 79 := by omega
      have L := H e f ho _ lt a (p 0-a) (p 1) (by omega) (by omega)
      rw [pre,dif_pos lt] at L
      rw [shift_price _ _ _ _ _ _ h]
      exact L
    next ht =>
      rw [zero (a:=a) (b:=p 0-a) (d:=p 1) (by omega)]
      norm_num [bracket]
  · simp [ha,bracket]

theorem fare_cap {g : ℕ → ℕ} {A : Matrix} (H : Certified g k A) {e f : ℕ}
    (ho : orders k e f) (j : Fin 79) (D : Fin 24) (a : ℕ) (p : Pop) :
    2^190 * guarded g k j e f a D p ≤ 2^196 := by
  by_cases h : D.val ≤ j.val
  · have L := fare_est H ho j D h a p
    have B : fare A e f (j.val-D.val) a p + 1 ≤ 2^196 := L.2
    exact L.1.2.trans (by exact_mod_cast B)
  · rw [over_rear _ _ _ _ _ _ _ (by omega)]
    norm_num

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Apply the previously proved first-half
-- integer reader to the final score kernel, uniformly over all loads.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live (population Pop load bracket)
open Live.High.Cache.Paired
open Live.High.Cache.Paired.Face (orders Halves firstFee more extend_le price_sweep
  halved quartered slack)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}

def Holds (A : Matrix) (q e f : ℕ) (v : ℕ → Pair54.Flow.Rows) :=
  ∀ a, ∀ t < 79, ∀ p, load p = q → Live.Radix.lookup 7 t (v a) p = fare A e f t a p

def Starts (A : Matrix) (q k : ℕ) (w : Pair54.Flow.Rows) :=
  ∃ v : Halves, (∀ e f, orders k e f → Holds A q e f (v e f)) ∧
    ∀ t < 79, ∀ p, load p = q → Live.Radix.lookup 7 t w p = Face.charge k t v p

theorem starting {A : Matrix} {g : ℕ → ℕ} (H : Certified g k A)
    {e f : ℕ} (ho : orders k e f) (j : Fin 79) (p : Pop) (hp : load p = q)
    {v : ℕ → Pair54.Flow.Rows} (hv : Holds A q e f v) :
    bracket (scaled e f (guarded g k j) p) (firstFee p e f j.val v) (more q 1) := by
  have hf : f = 0 ∨ f = 8 ∨ f = 9 := by
    have := ho.2
    split at this
    · exact .inl this
    · exact .inr this
  have B := price_sweep (p:=p) (r:=false) (j:=j.val) (E:=1) ho.1 hf le_rfl
    (fun _ => rfl) (fun a _ D u => 2^190 * guarded g k j e f a D u) v
    (fun a _ D u => fare_cap H ho j D a u)
    (fun a _ D hi u => over_rear g k e f a j D hi u)
    (fun a _ D h u hU => by
      rw [hv _ _ (by omega) _ (hU.trans hp)]
      exact (fare_est H ho j D h a u).1)
  exact ⟨B.1,B.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (extend_le hp)))⟩

theorem starting_all {A : Matrix} {g : ℕ → ℕ} (H : Certified g k A)
    {w : Pair54.Flow.Rows} (hw : Starts A q k w) (j : Fin 79) (p : Pop)
    (hp : load p = q) :
    bracket ((finalRule q g).cell k j.val 0 p) (Live.Radix.lookup 7 j.val w p)
      (more q 1 + 1) := by
  obtain ⟨v,hv,readout⟩ := hw
  rw [readout _ j.isLt p hp,cell_cost g _ _ _ hp,rate_eq]
  have C (e f : ℕ) (h : orders k e f) := starting H h j p hp (hv e f h)
  by_cases hk : k = 1
  · simp only [Face.charge,if_pos hk]
    exact halved (C 8 0 (by simp [orders,hk])) (C 9 0 (by simp [orders,hk]))
  simp only [Face.charge,if_neg hk]
  exact quartered (C 8 8 (by simp [orders,hk])) (C 8 9 (by simp [orders,hk]))
    (C 9 8 (by simp [orders,hk])) (C 9 9 (by simp [orders,hk]))

theorem finish_first {A : Matrix} {g : ℕ → ℕ} (H : Certified g k A)
    {w : ℕ → Pair54.Flow.Rows} (hw : Starts A q k (w 1)) :
    @Live.Radix.Replay.Sequence (EndRule.rows (fun q => finalRule q g)) q k 1 w := by
  intro j hj i hi p hp
  have E := starting_all H hw ⟨j-i,by omega⟩ p hp
  have L : (finalRule q g).cell k j i p = (finalRule q g).cell k (j-i) 0 p := by
    refine (EndRule.rows (fun q => finalRule q g)).shift q k j i 0 p hi |>.symm
  have B : more q 1 + 1 ≤ slack q 1 := by unfold more slack; omega
  change bracket ((finalRule q g).cell k j i p) _ _
  rw [L]
  exact ⟨E.1,E.2.trans (add_le_add le_rfl (Nat.cast_le.mpr B))⟩

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Opening arithmetic with a certified custom terminal law.

-- 2026-12-18, Kasimir. Adapted from CodeWLiveAxis by PiHiker via
-- matejbester #974. Use the paired table and the certified score distribution.

namespace Pair54.Row.Live.Radix.Replay
variable [Feed]
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (slack)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {U q a b k j m i : ℕ}


def Ended (q k : ℕ) (w : ℕ → Rows) :=
  Sequence q k 6 w ∧ ∃ f, w 6 = Flow.cells q 7 f

variable {w : ℕ → Rows}
theorem over_cap (bad : 7 < a+b) (hb : b < 8) (hw : Ended q k w) (j h e : ℕ) :
    lowAt 7 (w 6) a j h b e = 0 := by
  cases h with
  | zero =>
    rw [lowAt,hw.2.choose_spec,at_cells _ _ _ _ _ _ hb,if_neg (by omega),get_zero]
  | succ h => rw [lowAt,if_neg (not_le.mpr bad)]

theorem head_low (hw : Ended q k w) (j : ℕ) (ha : 0 < a) (h b e t : ℕ) (hb : b < 8) :
    (roundedBackground 1 2)^[h] (lookup 7 j (w 6)) (state4 a b e t) =
      lowAt 7 (w 6) a j h b e := by
  induction h generalizing b e t with
  | zero =>
    change (if b < 7+1-a then get (atH (w 6) a b e) j else 0) = _
    split
    · rfl
    · exact (over_cap (by omega) hb hw j 0 e).symm
  | succ h ih =>
    have step (g : Pop → ℕ) (p : Pop) : roundedBackground 1 2 g p =
        (14*g (addClass p 3)+(g (addClass p 1)+g (addClass p 2)))/16 := by
      rw [roundedBackground,rounded,Fin.sum_univ_four]
      change (0 * _ + 1 * _ + 1 * _ + 14 * _) / 16 = _
      rw [zero_mul,zero_add,one_mul,one_mul,add_comm]
    rw [iterate_succ_apply',step,add1,add2,add3,ih _ _ _ hb,ih _ _ _ hb]
    have eq (b e t : ℕ) (bad : 7 < a+b) :
        (roundedBackground 1 2)^[h] (lookup 7 j (w 6)) (state4 a b e t) = 0 := by
      clear ih
      induction h generalizing b e t with
      | zero => exact if_neg (show ¬ b < 7+1-a by omega)
      | succ h ih =>
        rw [iterate_succ_apply',step,add1,add2,add3,ih _ _ _ bad,ih _ _ _ (by omega),ih _ _ _ bad]
    rw [lowAt]
    split
    · rw [ih _ _ _ (by omega)]
    · rw [eq _ _ _ (by omega),over_cap (by omega) hb hw,over_cap (by omega) hb hw]

theorem head_rest (hw : Ended q k w) (j : ℕ) (ha : 0 < a) (h o e t : ℕ) :
    (roundedBackground 1 3)^[o] ((roundedBackground 1 2)^[h] (lookup 7 j (w 6)))
      (state4 a 0 e t) = restAt 7 (w 6) a j h o e := by
  induction o generalizing e t with
  | zero => exact head_low hw j ha _ _ _ _ (by decide)
  | succ o ih =>
    have step (g : Pop → ℕ) (p : Pop) : roundedBackground 1 3 g p =
        (14*g (addClass p 3)+2*g (addClass p 2))/16 := by
      rw [roundedBackground,rounded,Fin.sum_univ_four]
      change (0 * _ + 0 * _ + 2 * _ + 14 * _) / 16 = _
      rw [zero_mul,zero_mul,zero_add,zero_add,add_comm]
    rw [iterate_succ_apply',step,add2,add3,ih,ih,restAt]



theorem lead_suffix (U : ℕ) (s : Bool) (hk : k ≤ 2)
    (lq : 2 ≤ q) (hq : q ≤ 28) (hw : Ended q k w) (i : ℕ) (hi : i ≤ j) (p : Pop)
    (ha : 0 < a) (e t : ℕ) (hp : a+e+t+p 3+p 2 = q) (hj : j < 79) :
    bracket (propagate 1 p (exactBin U q k j s 6 i) (state4 a 0 e t))
      (restAt 7 (w 6) a (j-i) (p 2) (p 3) e) (slack q 6+p 2+p 3) := by
  rw [← head_rest hw _ ha _ _ _ t]
  apply propagate_error (by decide)
  intro u hu
  simp [load,state4,Fin.sum_univ_four] at hu
  exact stack_est U s hk lq hq hj 6 w hw.1 i hi u (by rw [load,Fin.sum_univ_four]; omega)

theorem lead_zero (U : ℕ) (s : Bool) (hk : k ≤ 2)
    (lq : 2 ≤ q) (hq : q ≤ 28) (hw : Ended q k w) (i : ℕ) (hi : i ≤ j) (p : Pop)
    (e t : ℕ) (hp : e+t+p 3+p 2 = q) (hj : j < 79) :
    bracket (propagate 1 p (exactBin U q k j s 6 i) (state4 0 0 e t))
      0 (slack q 6+p 2+p 3) := by
  let v := lookup 7 (j-i) (w 6)
  have keep (c : Fin 4) (m : ℕ) (f : Pop → ℕ) (z : ∀ x : Pop, x 0 = 0 → f x = 0) :
      ∀ x : Pop, x 0 = 0 → (roundedBackground 1 c)^[m] f x = 0 := by
    induction m with
    | zero => exact z
    | succ m ih =>
      intro x hx
      have empty (d : Fin 4) (hd : d ≠ 0) : addClass x d 0 = 0 := by simp [addClass,hx,hd]
      have zero : traffic 1 c 0 = 0 := by unfold traffic; split_ifs <;> rfl
      unfold roundedBackground at ih
      rw [iterate_succ_apply',roundedBackground,rounded,Fin.sum_univ_four,zero,
        ih _ (empty 1 (by decide)),ih _ (empty 2 (by decide)),ih _ (empty 3 (by decide))]
      simp
  have z : ∀ x : Pop, x 0 = 0 → v x = 0 := by
    intro x hx
    rw [show v x = _ from lookup.eq_def _ _ _ _,hx]
    split
    next h => rw [hw.2.choose_spec,no_cells _ _ _ (by omega),get_zero]
    next => rfl
  have zero := keep 3 (p 3) _ (keep 2 (p 2) v z) (state4 0 0 e t) rfl
  have err := propagate_error (r := 1) (by decide) p (exactBin U q k j s 6 i) v
    (slack q 6) (state4 0 0 e t) (fun u hu => stack_est U s hk lq hq hj 6 w hw.1 i hi u
      (by rw [hu]; simpa [load,state4,Fin.sum_univ_four] using hp))
  rw [propagateNat,zero] at err
  exact err

def afterOne (w : ℕ → Rows) (j h o : ℕ) (i : Cell) :=
  if j < i.2 ∨ i.1.1 = 0 then 0 else
    restAt 7 (w 6) i.1.1 (j-i.2) h o i.1.2

theorem lead_one (U : ℕ) (s : Bool) (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hw : Ended q k w) (κ : State q) (hm : population κ 0 + population κ 1 ≤ 7)
    (hj : j < 79) :
    let p := population κ
    bracket (localStep U s 1 κ fun x t =>
      x^k * exactBin U q k j s 6 (fine 1 p x) t)
      (roundedDot (Live.cells (p 0+p 1)) (Live.coeff U s 1 (p 0) (p 1) k)
        (afterOne w j (p 2) (p 3)))
      (slack q 6+p 2+p 3+78*24*2^20+1) := by
  let p := population κ
  let F := exactBin U q k j s 6
  have drop (d) (hd : j < d) (u) : F d u = 0 := exact_nil s 6 d hd u
  apply fine_step U s (r := 1) (by decide) κ k (slack q 6+p 2+p 3) F _
    (by omega) hm (drop _ hj)
  intro i hi
  refine ⟨transfer_le (by decide) _ _ _ _ (transfer_le (by decide) _ _ _ _ ?_) _,?_⟩
  · intro u; exact exact_max s 6 _ _
  by_cases big : j < i.2
  · have eq : F i.2 = (fun _ => (0:ℚ)*0) := funext fun _ => by rw [drop _ big,zero_mul]
    rw [eq,propagate_mul,zero_mul,afterOne,if_pos (Or.inl big)]
    simp [bracket]
    positivity
  have sz := rebuild_load _ hi
  have pop := population_load κ
  simp [load,Fin.sum_univ_four,rebuild] at sz pop
  simp only [afterOne,or_iff_right big]
  unfold rebuild
  split
  next hz =>
    rw [hz]
    exact lead_zero U s hk lq hq hw _ (by omega) _ _ _ (by omega) hj
  next hz => exact lead_suffix U s hk lq hq hw _ (by omega) _ (by omega) _ _ (by omega) hj

end
end Pair54.Row.Live.Radix.Replay

-- 2026-12-18, Kasimir. Exchangeability at the two opening draws.
-- Follows CodeWLiveChain.anonymous by PiHiker via matejbester #974.
namespace Pair54.Row.Live.Radix.Replay
variable [Feed]
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (slack)
open ShrincsGolfCandidate.CodeW.Paired (histogram)
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule (headed)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q a b k j m i : ℕ}

open PairedRows (draw_eq draw_step)

def suffix1 (U q k j : ℕ) (s : Bool) :=
  PairedRows.draw U q k s 1 (exactBin U q k j s 6)

def shiftTest (U q k j : ℕ) (s : Bool) (d : ℕ) :=
  if j < d then (fun _ : Pop => (0:ℚ)) else suffix1 U q k (j-d) s

def eval (U q k j : ℕ) (s : Bool) :=
  PairedRows.draw U q k s 0 (shiftTest U q k j s)

theorem shift_hist (k : ℕ) (F G : ℕ → Pop → ℚ) (t : ℕ) (h : ∀ i, G i = F (t+i))
    (d i : ℕ) : histogram k G d i = histogram k F d (t+i) := by
  induction d generalizing i with
  | zero => exact h i
  | succ d ih =>
    rw [histogram,histogram]
    simp only [ih,Nat.add_assoc]

theorem shift_eval (U k j a : ℕ) (s : Bool) (v : State q) :
    shiftTest U q k j s a (population v) =
      umean (Sample q 1) (fun d => portion U s 1 v d ^ k *
        exactBin U q k j s 6 (a+fine 1 (population v) (portion U s 1 v d))
          (population (nextState 1 v d))) := by
  rw [shiftTest]
  split
  next big =>
    refine Eq.trans (umean_const (Sample q 1) (0:ℚ)).symm ?_
    exact umean_congr fun d => by rw [exact_nil _ _ _ (by omega),mul_zero]
  next small =>
    rw [suffix1,draw_eq]
    apply umean_congr
    intro x
    have H (b : ℕ) : exactBin U q k (j-a) s 6 b = exactBin U q k j s 6 (a+b) := by
      unfold exactBin
      apply shift_hist
      intro i
      funext p
      exact Feed.shift q k j a i p (Nat.le_of_not_gt small)
    rw [H]

def raw (U k : ℕ) (s : Bool) (j : ℕ) (v : State q) :=
  headed U k s v (Feed.row q k j)

theorem heads_eq (U k j : ℕ) (s : Bool) (v : State q) :
    eval U q k j s (population v) = raw U k s j v := by
  rw [eval,draw_eq,raw,headed]
  apply umean_congr
  intro x
  dsimp only
  rw [shift_eval]
  apply congrArg (_ * ·)
  apply umean_congr
  intro y
  apply congrArg (_ * ·)
  symm
  exact congrFun (shift_hist k (Feed.row q k j) _ _ (fun i => rfl) 5 0) _

end
end Pair54.Row.Live.Radix.Replay

-- 2026-12-18, Kasimir. Opening arithmetic with a certified custom terminal law.

-- 2026-12-18, Kasimir. Adapted from CodeWLiveFits by PiHiker via
-- matejbester #974. Use the paired table and the certified score distribution.

namespace Pair54.Row.Live.Radix.Replay
variable [Feed]
open PairedRows (draw_eq draw_step)
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (slack)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {U q a b k j m i : ℕ}


variable {w : ℕ → Rows}

def before1 (U q k j : ℕ) (s : Pop) :=
  (3*suffix1 U q k j true s + 5*suffix1 U q k j false s)/8

theorem suffix1_upper (U q k j : ℕ) (s : Bool) (p : Pop) :
    suffix1 U q k j s p ≤ 2^196 := by
  rw [suffix1,PairedRows.draw]
  refine le_trans (umean_mono ?_) (umean_const (Sample q 1) ((2 : ℚ)^196)).le
  intro d
  dsimp only
  have B := portion_bounds U s (representative q p) d
  exact le_trans (mul_le_mul_of_nonneg_left (exact_max s 6 _ _) (pow_nonneg B.1 _))
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ B.1 B.2))

theorem suffix1_none {p : Pop} (hp : load p = q) (hj : j < 79)
    (bad : 7 < p 0+p 1 ∨ p 0 = 0) (U k : ℕ) (s : Bool) : suffix1 U q k j s p = 0 := by
  obtain ⟨κ,rfl⟩ := realize p hp
  have score79 (d : Sample q 1) : fine 1 (population κ) (portion U s 1 κ d) = 79 := by
    by_cases big : 7 < population κ 0 + population κ 1
    · simp [fine,big]
    have no (a : Slot 1) : ¬ accepts U s 1 κ d a := by
      intro hit
      have := High.opened_all (by decide : (1 : Fin 15).val < 14) (bad.resolve_left big) hit
      change 16 ≤ _ at this
      omega
    have z : portion U s 1 κ d = 0 := by simp [portion,no,umean]
    simp [fine,z]
  rw [suffix1,draw_eq]
  refine Eq.trans ?_ (umean_const (Sample q 1) (0:ℚ))
  exact umean_congr fun d => by rw [score79,exact_nil _ _ _ hj,mul_zero]

def oneRow (w : ℕ → Rows) (U q k j : ℕ) (s : Bool) (p : Pop) :=
  localAt ((second U k s).getD (12*p 0+p 1) [])
    (fun i e r => restAt 7 (w 6) i r (p 2) (p 3) e) j

theorem suffix1_ok (s : Bool) (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hw : Ended q k w) (h : HeadDigits U k s 1 7 (second U k s)) (p : Pop) (hp : load p = q)
    (ha : 0 < p 0) (hm : p 0+p 1 ≤ 7) (hj : j < 79) :
    bracket (suffix1 U q k j s p) (oneRow w U q k j s p)
      (slack q 6+q+78*24*2^20+1) := by
  obtain ⟨κ,e⟩ := realize p hp
  have step := lead_one U s hk lq hq hw κ (by rw [e]; exact hm) hj
  dsimp only at step
  rw [e] at step
  have key := sparse _ j _ _ (afterOne w j (p 2) (p 3))
    (valid_at (second_valid U k s) (by omega) (hm.trans (by decide)))
    (h _ _ ha (by omega) hm) (by intro i h; simp [afterOne,h])
  have zero (i : Cell) (hn : ¬Retained (i.1.1,i.1.2)) :
      afterOne w j (p 2) (p 3) i = 0 := by
    simp only [Retained] at hn
    rw [afterOne]
    split
    · rfl
    next t =>
      have hi : 7 < i.1.1 := by omega
      have z (o e : ℕ) : restAt 7 (w 6) i.1.1 (j-i.2) (p 2) o e = 0 := by
        induction o generalizing e with
        | zero => exact over_cap (by omega) (by decide) hw _ _ _
        | succ o ih => simp [restAt,ih]
      exact z _ _
  rw [key zero] at step
  have eq : suffix1 U q k j s p =
      localStep U s 1 κ (fun x t => x^k * exactBin U q k j s 6 (fine 1 p x) t) := by
    rw [suffix1,← e,draw_step U k s (by decide : (1:Fin 15).val < 14)]
  rw [eq]
  rw [load,Fin.sum_univ_four] at hp
  have one : localAt ((second U k s).getD (12*p 0+p 1) [])
      (fun i t d => afterOne w j (p 2) (p 3) (⟨i,t⟩,j-d)) j = oneRow w U q k j s p := by
    unfold oneRow localAt dots
    apply congrArg (fun x : ℕ => x / 2^176)
    refine sum_congr rfl fun n hn => sum_congr rfl fun d he => ?_
    have hx := valid_at (second_valid U k s) (by omega) (hm.trans (by decide))
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hx
    rw [mem_range,List.length_map] at hn
    have pos := (hx.2 _ (List.getElem_mem hn)).1
    simp only [List.getD_eq_getElem _ 0 hn]
    have := mem_range.mp he
    simp only [afterOne,childKey] at pos ⊢
    rw [if_neg (by omega),show j-(j-d)=d by omega]
  rw [one] at step
  exact ⟨step.1,step.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by omega)))⟩


def suffixErr := 13*(78*24*2^20 + 30) + 11

theorem mix_ok (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hw : Ended q k w) (h : ∀ s, HeadDigits U k s 1 7 (second U k s)) (p : Pop) (hp : load p = q)
    (ha : 0 < p 0) (hm : p 0+p 1 ≤ 7) (hj : j < 79) :
    bracket (before1 U q k j p) (mixAt q 7 (w 6) (second U k false)
      (second U k true) (p 0) (p 1) (p 2) j) suffixErr := by
  have lane (s) := suffix1_ok s hk lq hq hw (h s) p hp ha hm hj
  have b := mix_error (lane true) (lane false)
  rw [add_comm (3 * oneRow _ _ _ _ _ _ _)] at b
  rw [load,Fin.sum_univ_four] at hp
  rw [mixAt,show q - p 0 - p 1 - p 2 = p 3 by omega]
  exact ⟨b.1,b.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by unfold suffixErr slack; omega)))⟩

end
end Pair54.Row.Live.Radix.Replay

-- 2026-12-18, Kasimir. Adapted from CodeWLiveFits by PiHiker via
-- matejbester #974. Use the paired table and the certified score distribution.

namespace Pair54.Row.Live.Radix.Replay
variable [Feed]
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (slack)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {U q a b k j m i : ℕ}


variable {w : ℕ → Rows}
def nextBin (w : ℕ → Rows) (U q k j a b h t : ℕ) :=
  if a = 0 then 0 else expandAt q 7 (weights U 2) (weights U 3) (w 6)
    (second U k false) (second U k true) a j t b h

theorem next_zero (w : ℕ → Rows) (U q k j a b h t : ℕ) (bad : 7 < a+b ∨ a = 0) :
    nextBin w U q k j a b h t = 0 := by
  by_cases z : a = 0
  · simp [nextBin,z]
  cases t <;> simp only [nextBin,z,if_false,expandAt,not_le.mpr (bad.resolve_right z)]

theorem next_up (w : ℕ → Rows) (U q k j a b h t : ℕ) :
    nextBin w U q k j a b h (t+1) =
      let y := weights U 2
      let z := weights U 3
      (y * nextBin w U q k j a (b+1) h t + ((3*y+4*z)*nextBin w U q k j a b (h+1) t +
        12*(y+z)*nextBin w U q k j a b h t))/1024 := by
  by_cases bad : 7 < a+b ∨ a = 0
  · simp only [next_zero w _ _ _ _ a b _ _ bad,next_zero w _ _ _ _ a (b+1) _ _ (by omega),
      mul_zero,add_zero,Nat.zero_div]
  · simp only [nextBin,show a ≠ 0 by omega,if_false,expandAt,if_pos (show a+b ≤ 7 by omega)]

def decay (U t : ℕ) : ℚ := rate U ^ t * suffixErr + t

theorem decay_nn (U t : ℕ) : 0 ≤ decay U t := by
  have := (rate_bounds U).1
  unfold decay
  positivity

theorem spread_ok (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hw : Ended q k w) (h : ∀ s, HeadDigits U k s 1 7 (second U k s)) (hj : j < 79)
    (a b e o t : ℕ) (sz : a+b+e+o+t = q) :
    let x := (spread U ^ t) (before1 U q k j) (state4 a b e o)
    let v := nextBin w U q k j a b e t
    (v:ℚ) ≤ x ∧ x ≤ v+decay U t := by
  dsimp only
  induction t generalizing b e o with
  | zero =>
    rw [pow_zero,Module.End.one_apply,decay,pow_zero,one_mul,Nat.cast_zero,add_zero]
    have hp : load (state4 a b e o) = q := by simpa [load,Fin.sum_univ_four,state4] using sz
    by_cases bad : 7 < a+b ∨ a = 0
    · have z := suffix1_none hp hj (show 7 < state4 a b e o 0 + state4 a b e o 1 ∨
          state4 a b e o 0 = 0 from bad) U k
      simp [before1,z,next_zero w _ _ _ _ _ _ _ _ bad]
    · rw [nextBin,if_neg (by omega),expandAt,if_pos (by omega)]
      have base := mix_ok hk lq hq hw h (state4 a b e o) hp (show 0 < a by omega) (show a+b ≤ 7 by omega) hj
      rw [show state4 a b e o 0 = a from rfl,show state4 a b e o 1 = b from rfl,show state4 a b e o 2 = e from rfl] at base
      exact base
  | succ t ih =>
    rw [pow_succ',Module.End.mul_apply,spread_apply,next_up]
    have est := rounding _ _ _ _ _ _ _ (ih (b+1) e o (by omega))
      (ih b (e+1) o (by omega)) (ih b e (o+1) (by omega)) (y := weights U 2) (z := weights U 3)
    refine ⟨est.1,est.2.trans (add_le_add le_rfl ?_)⟩
    change rate U * decay U t + 1 ≤ decay U (t+1)
    rw [decay,decay,pow_succ']
    push_cast
    linarith only [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℚ) t) (rate_bounds U).2]

end
end Pair54.Row.Live.Radix.Replay

-- 2026-12-18, Kasimir. Adapted from CodeWLiveFits by PiHiker via
-- matejbester #974. Use the paired table and the certified score distribution.

namespace Pair54.Row.Live.Radix.Replay
variable [Feed]
open PairedRows (draw_eq draw_step)
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (slack)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {U q a b k j m i : ℕ}

theorem first_dot (s : Bool) (hj : j < 79) (p : Pop) (hp : load p = q)
    (ha : p 0 < 8) (hm : p 0+p 1 ≤ 11) (U k : ℕ) :
    eval U q k j s p = ∑ i ∈ Live.cells (p 0+p 1),
      Live.coeff U s 0 (p 0) (p 1) k i *
        propagate 0 p (shiftTest U q k j s i.2) (rebuild (p 0+p 1) i) := by
  obtain ⟨κ,rfl⟩ := realize p hp
  let F := shiftTest U q k j s
  have eq (x : ℚ) (p : Pop) :
      propagate 0 (population κ) (fun t => x^k * F (fine 0 (population κ) x) t) p =
      if x = 0 then 0 else x^k * propagate 0 (population κ) (F (min 23 (logScore x))) p := by
    rw [propagate_mul]
    by_cases h : x = 0
    · have z : F 79 = (fun _ => (0:ℚ) * 0) := by simp [F,shiftTest,hj]
      rw [if_pos h,show fine 0 (population κ) x = 79 by simp [fine,h],z,propagate_mul,zero_mul,mul_zero]
    · simp [fine,h,not_le.mpr ha,not_lt.mpr hm]
  rw [eval,draw_step U k s (by decide : (0 : Fin 15).val < 14),
    local_rank U s (by decide),rankStep_zero U s (by decide)]
  change rankLaw _ _ _ _ _ (fun x p => propagate 0 (population κ)
    (fun t => x^k * F (fine 0 (population κ) x) t) p) = _
  simp only [eq]
  exact local_dot U s (by decide : (0 : Fin 15).val < 14) κ k
    (fun d => propagate 0 (population κ) (F d))

theorem pushed (s : Bool) (hj : j < 79) (a b t : ℕ) (sz : a+b+t=q)
    (ha : a < 8) (hm : a+b ≤ 11) (U k : ℕ) :
    (outsideOp U ^ t) (eval U q k j s) (state4 a b 0 0) =
      ∑ i ∈ Live.cells (a+b), Live.coeff U s 0 a b k i *
        (spread U ^ t) (shiftTest U q k j s i.2) (rebuild (a+b) i) := by
  rw [out_group]
  simp only [spread_sum U t a b,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun h hh => ?_
  have hp : load (state4 a b h (t-h)) = q := by
    have := mem_range.mp hh
    simp [load,state4,Fin.sum_univ_four]; omega
  rw [first_dot s hj _ hp ha hm U k,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def both (U q k j : ℕ) : Pop → ℚ :=
  (3/8:ℚ) • eval U q k j true + (5/8:ℚ) • eval U q k j false

def tailBin (U q k j : ℕ) (i : Cell) :=
  if j < i.2 then (fun _ : Pop => (0:ℚ)) else before1 U q k (j-i.2)

theorem tail_mix (U q k j : ℕ) (i : Cell) :
    tailBin U q k j i =
      (3/8:ℚ) • shiftTest U q k j true i.2 + (5/8:ℚ) • shiftTest U q k j false i.2 := by
  funext p
  simp only [tailBin,shiftTest,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split
  · ring
  · rw [before1]; ring

theorem pushed_mix (hj : j < 79) (a b t : ℕ) (sz : a+b+t=q)
    (ha : a < 8) (hm : a+b ≤ 11) (U k : ℕ) :
    (outsideOp U ^ t) (both U q k j) (state4 a b 0 0) =
      ∑ i ∈ Live.cells (a+b), Live.coeff U false 0 a b k i *
        (spread U ^ t) (tailBin U q k j i) (rebuild (a+b) i) := by
  have e : Live.coeff U true 0 a b k = Live.coeff U false 0 a b k := rfl
  simp only [both,tail_mix,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    pushed _ hj a b t sz ha hm,e,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring



theorem initial_skip (s : Bool) (hj : j < 79) (p : Pop) (hp : load p = q)
    (bad : p 0 = 0 ∨ 8 ≤ p 0 ∨ 11 < p 0+p 1) (U k : ℕ) :
    eval U q k j s p = 0 := by
  obtain ⟨κ,rfl⟩ := realize p hp
  have score79 (d : Sample q 0) : fine 0 (population κ) (portion U s 0 κ d) = 79 := by
    by_cases large : 8 ≤ population κ 0 ∨ 11 < population κ 0 + population κ 1
    · exact if_pos (Or.inr large)
    have no (a : Slot 0) : ¬ accepts U s 0 κ d a := by
      intro hit
      have := High.opened_all (by decide : (0 : Fin 15).val < 14) (bad.resolve_right large) hit
      change 16 ≤ _ at this
      omega
    have z : portion U s 0 κ d = 0 := by simp [portion,no,umean]
    simp [fine,z]
  rw [eval,draw_eq]
  refine Eq.trans ?_ (umean_const (Sample q 0) (0:ℚ))
  exact umean_congr fun d => by rw [score79,shiftTest,if_pos hj,mul_zero]

theorem outer_skip (hj : j < 79) (a b t : ℕ) (sz : a+b+t=q)
    (bad : a = 0 ∨ 8 ≤ a ∨ 11 < a+b) (U k : ℕ) :
    (outsideOp U ^ t) (both U q k j) (state4 a b 0 0) = 0 := by
  rw [out_group]
  refine sum_eq_zero fun h hh => ?_
  have hp : load (state4 a b h (t-h)) = q := by
    have := mem_range.mp hh
    simp [load,state4,Fin.sum_univ_four]; omega
  have z (s) := initial_skip s hj _ hp bad U k
  simp [both,z]

end
end Pair54.Row.Live.Radix.Replay

-- 2026-12-18, Kasimir. Adapted from CodeWLiveFits by PiHiker via
-- matejbester #974. Use the paired table and the certified score distribution.

namespace Pair54.Row.Live.Radix.Replay
variable [Feed]
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (slack)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {U q a b k j m i : ℕ}


variable {w : ℕ → Rows}
def afterZero (w : ℕ → Rows) (U q k j t : ℕ) (i : Cell) :=
  if j < i.2 then 0 else nextBin w U q k (j-i.2) i.1.1 0 i.1.2 t

def startRow (w : ℕ → Rows) (U q k j a b t : ℕ) :=
  localAt ((book k).first.getD (12*a+b) [])
    (fun i e r => expandAt q 7 (weights U 2) (weights U 3) (w 6)
      (second U k false) (second U k true) i r t 0 e) j

theorem first_read (w : ℕ → Rows) (ha : 0 < a) (ha' : a < 8) (hm : a+b ≤ 11)
    (d : HeadDigits U k false 0 11 (book k).first) (q j t : ℕ) :
    roundedDot (Live.cells (a+b)) (Live.coeff U false 0 a b k) (afterZero w U q k j t) =
    startRow w U q k j a b t := by
  have hx := valid_at (first_valid k) ha' hm
  have skip (i : Cell) (hn : ¬Retained (i.1.1,i.1.2)) : afterZero w U q k j t i = 0 := by
    simp only [Retained] at hn
    simp [afterZero,next_zero w _ _ _ _ i.1.1 0 _ _ (by omega)]
  rw [sparse _ j _ _ _ hx (d _ _ ha ha' hm) (by intro i h; simp [afterZero,h]) skip]
  unfold startRow localAt dots
  apply congrArg (fun x : ℕ => x / 2^176)
  refine sum_congr rfl fun n hn => sum_congr rfl fun d he => ?_
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hx
  rw [mem_range,List.length_map] at hn
  have pos := (hx.2 _ (List.getElem_mem hn)).1
  have := mem_range.mp he
  simp only [afterZero,childKey,List.getD_eq_getElem _ 0 hn] at pos ⊢
  rw [if_neg (by omega),show j-(j-d)=d by omega,nextBin,if_neg (by omega)]

def rowError (U t : ℕ) := ⌈decay U t⌉₊ + 78*24*2^20 + 1

theorem start_row_ok (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28) (hj : j < 79)
    (hw : Ended q k w) (d : HeadDigits U k false 0 11 (book k).first)
    (h : ∀ s, HeadDigits U k s 1 7 (second U k s))
    (a b t : ℕ) (sz : a+b+t=q) (ha : a < 8) (hm : a+b ≤ 11) :
    bracket ((outsideOp U ^ t) (both U q k j) (state4 a b 0 0))
      (startRow w U q k j a b t) (rowError U t) := by
  by_cases z : a = 0
  · subst a
    rw [outer_skip hj _ _ _ sz (Or.inl rfl)]
    rw [startRow,mul_zero,zero_add,no_first b k (by omega)]
    simp [localAt,dots,bracket]
  rw [pushed_mix hj _ _ _ sz ha hm,← first_read w (by omega) ha hm d]
  obtain ⟨κ,e⟩ := Axis.state_exists a b
  have hb := coeff_bounds U false (by decide : (0 : Fin 15).val < 14) κ k
  rw [e] at hb
  let val (i : Cell) := (spread U ^ t) (tailBin U q k j i) (rebuild (a+b) i)
  have bound (i : Cell) (_ : i ∈ Live.cells (a+b)) : val i ≤ 2^196 := by
    apply spread_le
    intro p
    rw [tailBin]
    split
    · norm_num
    · rw [before1]
      linarith only [suffix1_upper U q k (j-i.2) true p,
        suffix1_upper U q k (j-i.2) false p]
  have est (i : Cell) (hi : i ∈ Live.cells (a+b)) :
      bracket (val i) (afterZero w U q k j t i) ⌈decay U t⌉₊ := by
    unfold val
    rw [afterZero,tailBin]
    split
    · change bracket ((spread U ^ t) 0 _) 0 _
      rw [map_zero]
      simp [bracket]
    next le =>
      have sz' := rebuild_load _ hi
      simp only [load,Fin.sum_univ_four] at sz'
      have r := spread_ok hk lq hq hw h (show j-i.2 < 79 by omega) i.1.1 0 i.1.2
        (a+b-i.1.1-i.1.2) t (by
          change i.1.1 + 0 + i.1.2 + (a+b-i.1.1-i.1.2) = a+b at sz'
          omega)
      exact ⟨r.1,r.2.trans (add_le_add le_rfl (Nat.le_ceil _))⟩
  have r := dot_error (Live.cells (a+b)) (Live.coeff U false 0 a b k) val _ _ hb.1 hb.2 bound est
  have := cells_bound hm
  exact ⟨r.1,r.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by unfold rowError; omega)))⟩

end
end Pair54.Row.Live.Radix.Replay

-- 2026-12-18, Kasimir. Opening arithmetic with a certified custom terminal law.

-- 2026-12-18, Kasimir. Adapted from CodeWLiveFits by PiHiker via
-- matejbester #974. Use the paired table and the certified score distribution.

namespace Pair54.Row.Live.Radix.Replay
variable [Feed]
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (slack)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {U q a b k j m i : ℕ}


variable {w : ℕ → Rows}
def charge (U q m : ℕ) : ℚ := q.choose m * shareIn U ^ m * rowError U (q-m)

theorem charge_nn (U q m : ℕ) : 0 ≤ charge U q m := by
  have := (share_bounds U).1
  unfold charge
  positivity

theorem total_charge (U q : ℕ) (hq : q ≤ 28) :
    ∑ m ∈ range (q+1), charge U q m + (min q 11 : ℕ) ≤ (Clip.err:ℚ) := by
  obtain ⟨pos,lim,comb⟩ := share_bounds U
  let c : ℚ := 78*24*2^20 + 30
  have bound (m : ℕ) (_hm : m ∈ range (q+1)) :
      charge U q m ≤
      shareIn U ^ m * rate U ^ (q-m) * q.choose m * suffixErr +
        shareIn U ^ m * (1:ℚ) ^ (q-m) * q.choose m * c := by
    have r : (rowError U (q-m) : ℚ) ≤ rate U ^ (q-m) * suffixErr + c := by
      have hh := Nat.ceil_lt_add_one (decay_nn U (q-m))
      have h : ((q-m : ℕ):ℚ) ≤ 28 := by exact_mod_cast (show q-m ≤ 28 by omega)
      unfold rowError
      push_cast
      unfold decay at hh ⊢
      unfold c
      linarith only [hh,h]
    unfold charge
    refine le_trans (mul_le_mul_of_nonneg_left r (by positivity)) ?_
    rw [one_pow]
    exact le_of_eq (by ring)
  have factor : (shareIn U + 1)^q ≤ 6 := by
    refine le_trans (pow_le_pow_left₀ (by positivity)
      (add_le_add lim (le_refl 1)) q) ?_
    exact le_trans (pow_le_pow_right₀ (by norm_num) hq) (by norm_num)
  refine le_trans (add_le_add (sum_le_sum bound) le_rfl) ?_
  rw [sum_add_distrib,← sum_mul,← sum_mul,← add_pow,← add_pow,comb,one_pow]
  have low : (↑(min q 11):ℚ) ≤ 11 := by exact_mod_cast min_le_right q 11
  refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right factor
    (by unfold c; positivity))) low) ?_
  norm_num [c,suffixErr,Clip.err]

def exactGroup (U q k j m : ℕ) :=
  (q.choose m : ℚ) * ∑ a ∈ range (m+1), drawWeight m (weights U 0) (weights U 1) a *
    (outsideOp U ^ (q-m)) (both U q k j) (state4 a (m-a) 0 0)

def groupBin (w : ℕ → Rows) (U q k j m : ℕ) := startAt q 7 (weights U 0) (weights U 1) (weights U 2)
  (weights U 3) (w 6) (book k).first (second U k false) (second U k true) m j

def normBin (w : ℕ → Rows) (U q k j m : ℕ) := groupBin w U q k j m / 2^(6*m)

theorem group_eq (w : ℕ → Rows) (U q k j m : ℕ) :
    (↑(groupBin w U q k j m):ℚ) / (↑(2^(6*m):ℕ):ℚ) =
      (q.choose m:ℚ) * ∑ a ∈ range (min m 7 + 1),
        drawWeight m (weights U 0) (weights U 1) a * startRow w U q k j a (m-a) (q-m) := by
  rw [groupBin,startAt,Nat.cast_sum,sum_div,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [show (2:ℕ)^(6*m) = 64^m by rw [pow_mul]; rfl]
  unfold drawWeight startRow
  push_cast
  ring

theorem group_skip (U k : ℕ) (hj : j < 79) (hm : m ≤ q) (bad : m = 0 ∨ 11 < m) :
    exactGroup U q k j m = 0 := by
  unfold exactGroup
  refine mul_eq_zero_of_right _ (sum_eq_zero fun a ha => ?_)
  have := mem_range.mp ha
  rw [outer_skip hj _ _ _ (by omega) (by omega),mul_zero]

theorem group_short (U k : ℕ) (hj : j < 79) (hm : m ≤ q) :
    exactGroup U q k j m =
    (q.choose m : ℚ) * ∑ a ∈ range (min m 7+1), drawWeight m (weights U 0) (weights U 1) a *
      (outsideOp U ^ (q-m)) (both U q k j) (state4 a (m-a) 0 0) := by
  unfold exactGroup
  congr 1
  symm
  apply sum_subset (range_mono (by omega))
  intro a ha hn
  simp only [mem_range] at ha hn
  rw [outer_skip hj _ _ _ (by omega) (by omega),mul_zero]

theorem group_ok (hw : Ended q k w) (h : Heads U k) (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hj : j < 79) (hm : m ≤ q) (sm : m ≤ 11) :
    let v := normBin w U q k j m
    let x := exactGroup U q k j m
    (v:ℚ) ≤ x ∧ x ≤ v + (charge U q m + 1) := by
  let W := drawWeight m (weights U 0) (weights U 1)
  let f (a : ℕ) := (outsideOp U ^ (q-m)) (both U q k j) (state4 a (m-a) 0 0)
  let g (a : ℕ) := startRow w U q k j a (m-a) (q-m)
  let S := range (min m 7+1)
  have wp (a) : 0 ≤ W a := by unfold W drawWeight; positivity
  have est (a) (ha : a ∈ S) : bracket (f a) (g a) (rowError U (q-m)) := by
    have := mem_range.mp ha
    exact start_row_ok hk lq hq hj hw h.first h.later _ _ _ (by omega) (by omega) (by omega)
  have Z := floor_bracket (↑(groupBin w U q k j m) / (↑(2^(6*m):ℕ):ℚ)) (by positivity)
  rw [Nat.floor_div_eq_div,group_eq] at Z
  dsimp only
  rw [group_short U k hj hm]
  constructor
  · exact Z.1.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun a ha =>
      mul_le_mul_of_nonneg_left (est a ha).1 (wp a)) (by positivity))
  · have total : ∑ a ∈ S, W a ≤ shareIn U ^ m := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg
        (show S ⊆ range (m+1) from range_mono (by omega)) (fun a _ _ => wp a)) ?_
      exact (draw_total _ _ _).le
    have b : ∑ a ∈ S, W a * f a ≤
        (∑ a ∈ S, W a * (g a : ℚ)) + shareIn U ^ m * rowError U (q-m) := by
      refine (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (est a ha).2 (wp a)).trans ?_
      simp only [mul_add,sum_add_distrib,← sum_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right total (by positivity))
    refine le_trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℚ) (q.choose m))) ?_
    rw [mul_add,← mul_assoc,add_comm (charge U q m) 1,← add_assoc,charge]
    have z := Z.2
    rw [Nat.cast_one] at z
    exact add_le_add z le_rfl

end
end Pair54.Row.Live.Radix.Replay

-- 2026-12-18, Kasimir. Apply the visitor conditioning of Line.visitors
-- to the two actual marked opening draws, with their full joint suffix.
-- The seed expansion follows CodeWLiveFits by PiHiker via matejbester #974.
namespace Pair54.Row.Live.Radix.Replay
variable [Feed]
open Flow Finset ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.CodeW.Mean (clsN)
open ShrincsGolfCandidate.CodeW.Paired.Line (visitorEquiv beginAt residue tag)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q k j m : ℕ}

def priced (U q k j : ℕ) :=
  umean (Fin U) fun u => umean (Fin q → Fin 64) fun V =>
    raw U k (tag u.val) j (beginAt u V)

theorem visitor_price (h : m * U = 64) (hu : Lane.Route U) [NeZero U]
    (q k j : ℕ) (b : Fin U) (s : Bool) :
    umean (Fin q → Fin 64) (fun v => raw U k s j (beginAt b v)) =
      seed U (eval U q k j s) q 0 := by
  let _ : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; omega⟩⟩
  rw [← umean_equiv (visitorEquiv q h),umean_prod]
  refine Eq.trans ?_ (umean_const (Fin q → Fin m) _)
  apply umean_congr
  intro a
  rw [← seed_eq hu]
  simp only [zero_add,heads_eq]
  refine Eq.trans ?_ (start_cond hu (raw U k s j (q:=q)) b)
  apply umean_congr
  intro v
  apply congrArg (raw U k s j)
  funext i
  exact congrArg (fun w => clsN 0 w b.val) (residue h (a i) (v i))

theorem total_seed (hu : Lane.Route U) (q k j : ℕ) :
    priced U q k j = seed U (both U q k j) q 0 := by
  let _ : NeZero U := ⟨by rcases hu with rfl|rfl|rfl <;> decide⟩
  have h : 64 / U * U = 64 := by rcases hu with rfl | rfl | rfl <;> decide
  have e : (3 * seed U (eval U q k j true) q 0 +
      5 * seed U (eval U q k j false) q 0)/8 = seed U (both U q k j) q 0 := by
    simp only [all_draws,both,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [priced,← e,← lane_mean hu]
  apply umean_congr
  intro b
  rw [visitor_price h hu]
  unfold tag
  split_ifs with h0 <;> simp [h0]

theorem bucket_group (hu : Lane.Route U) (q k j : ℕ) (hj : j < 79) :
    priced U q k j =
    ∑ i ∈ range (min q 11), exactGroup U q k j (i+1) := by
  rw [total_seed hu,grouped]
  change ∑ m ∈ range (q+1), exactGroup U q k j m = _
  rw [sum_range_succ',group_skip _ _ hj (Nat.zero_le q) (.inl rfl),add_zero]
  symm
  apply sum_subset (range_mono (min_le_left _ _))
  intro i hi hn
  simp only [mem_range] at hi hn
  exact group_skip _ _ hj (by omega) (by omega)

end
end Pair54.Row.Live.Radix.Replay

-- 2026-12-18, Kasimir. Apply the opening error allowance to the paired
-- precision target. The summation follows CodeWLiveFits.limits from
-- PiHiker via matejbester #974, before reducing any output modulo a word.
namespace Pair54.Row.Live.Radix.Replay
variable [Feed]
open Flow Finset ShrincsGolfCandidate.CodeW

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q k j : ℕ} {w : ℕ → Rows}

def digits (w : ℕ → Rows) (U q k j : ℕ) :=
  ∑ i ∈ range (min q 11), normBin w U q k j (i+1)

theorem limits [NeZero U] (hu : Lane.Route U) (hw : Ended q k w) (h : Heads U k)
    (hk : k = 1 ∨ k = 2) (lq : 2 ≤ q) (hq : q ≤ 28) (j : Fin 79) :
    bracket (priced U q k j.val) (digits w U q k j.val) Clip.err := by
  let S := range (min q 11)
  have est (i) (hi : i ∈ S) :=
    group_ok hw h (show k ≤ 2 by omega) lq hq j.isLt
      (show i+1 ≤ q by have := mem_range.mp hi; omega)
      (show i+1 ≤ 11 by have := mem_range.mp hi; omega)
  rw [bucket_group hu _ _ _ j.isLt,digits]
  constructor
  · rw [Nat.cast_sum]
    exact sum_le_sum fun i hi => (est i hi).1
  refine (sum_le_sum fun i hi => (est i hi).2).trans ?_
  rw [sum_add_distrib,← Nat.cast_sum]
  apply add_le_add le_rfl
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  refine le_trans (add_le_add ?_ le_rfl) (total_charge U q hq)
  rw [sum_range_succ']
  exact le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_left _ _))
    (fun _ _ _ => charge_nn _ _ _)) (le_add_of_nonneg_right (charge_nn _ _ _))

end
end Pair54.Row.Live.Radix.Replay

-- 2026-12-18, Kasimir. Apply the two certified integer columns to
-- the one-sided and joint terminal expectations on the original sample.
namespace Pair54.Row.Live.Radix.Replay
open ShrincsGolfCandidate.CodeW
open Paired.Line.Late (EndRule units scope prob net)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {e : Bool} (r : ∀ q, EndRule q e) {q k U n d : ℕ}

def finished (q k : ℕ) (w : ℕ → Flow.Rows) := @Ended (EndRule.rows r) q k w

def column (U q k : ℕ) (w : ℕ → Flow.Rows) (j : Fin 79) : ℕ :=
  64 * digits w U q k j.val

theorem measured_column [NeZero U] (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hr : (r q).Invariant) (hk : k = 1 ∨ k = 2) (heads : Heads U k)
    {w : ℕ → Flow.Rows} (hw : finished r q k w) (j : Fin 79) :
    bracket (2^190 * umean (Paired.Line.World U q) (fun z =>
      (r q).paidNow U k j (Paired.Line.Late.info z))) (digits w U q k j.val) Clip.err := by
  letI : Feed := EndRule.rows r
  rw [← EndRule.standard hr hk]
  exact limits hu hw heads hk lq hq j

theorem give_first {m E : ℕ} {a : ℚ} (h : bracket (2^190 * a) m E) :
    a ≤ (↑(64*m:ℕ) + ↑(64*E:ℕ)) / 2^196 := by
  rw [le_div_iff₀ (by positivity)]
  push_cast
  linarith only [h.2]

theorem give_second {m E : ℕ} {a : ℚ} (h : bracket (2^190 * a) m E) :
    (↑(64*m:ℕ):ℚ)/2^196 ≤ a := by
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith only [h.1]

theorem pay [NeZero U] (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hr : (r q).Invariant) (one : Heads U 1) (two : Heads U 2)
    {w v : ℕ → Flow.Rows} (hw : finished r q 1 w) (hv : finished r q 2 v)
    {t : ℚ} (ht : 0 ≤ t) (hd : 0 < d) (hp : t ≤ (n:ℚ)/d) :
    (↑(units n d (64 * Clip.err) (column U q 1 w) (column U q 2 v)):ℚ)/2^196 ≤
      PathClip.moment (scope U q e) prob (net t) := by
  let a := ((r q).plan U).certify hu (64 * Clip.err) (column U q 1 w) (column U q 2 v)
    (fun j => by
      rw [EndRule.price_first]
      exact give_first (measured_column r hu lq hq hr (Or.inl rfl) one hw j))
    (fun j => by
      rw [EndRule.price_second]
      exact give_second (measured_column r hu lq hq hr (Or.inr rfl) two hv j))
  exact (a.refund hd hp).trans (a.bound ht)

end
end Pair54.Row.Live.Radix.Replay

-- 2026-12-18, Kasimir. One small terminal matrix for each power
-- supplies the last-leaf credit on every load and all three routes.
namespace Pair54.Row.Live.Radix.Replay
open Finset ShrincsGolfCandidate.CodeW
open Paired.Line.Late (finalRule finalInvariant units scope prob net)
open Paired.Line.Late.Rear (Matrix Certified finish_first)
open High.Cache.Paired.Face (Passage)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {q k U n d : ℕ}

structure LateGrid (A : Matrix) (q k : ℕ) (w : ℕ → Flow.Rows) : Prop where
  starts : Paired.Line.Late.Rear.Starts A q k (w 1)
  steps : ∀ i ∈ Icc 1 5, Passage q k (w i) (w (i+1))
  shape : ∃ f, w 6 = Flow.cells q 7 f

theorem completed {A : Matrix} {g : ℕ → ℕ} {w : ℕ → Flow.Rows}
    (h : Certified g k A) (v : LateGrid A q k w) :
    finished (fun i => finalRule i g) q k w := by
  letI : Feed := Paired.Line.Late.EndRule.rows (fun i => finalRule i g)
  exact ⟨five (finish_first h v.starts) v.steps,v.shape⟩

def lateUnits (U q n d : ℕ) (w v : ℕ → Flow.Rows) :=
  units n d (64 * Clip.err) (column U q 1 w) (column U q 2 v)

theorem final_bound [NeZero U] (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    (one : Heads U 1) (two : Heads U 2)
    {g : ℕ → ℕ} {A B : Matrix} (ha : Certified g 1 A) (hb : Certified g 2 B)
    {w v : ℕ → Flow.Rows} (hw : LateGrid A q 1 w) (hv : LateGrid B q 2 v)
    {t : ℚ} (ht : 0 ≤ t) (hd : 0 < d) (hp : t ≤ (n:ℚ)/d)
    {z : ℕ} (h : z ≤ lateUnits U q n d w v) :
    (z:ℚ)/2^196 ≤ PathClip.moment (scope U q false) prob (net t) := by
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) ?_
  exact pay (fun i => finalRule i g) hu lq hq (finalInvariant q g) one two
    (completed ha hw) (completed hb hv) ht hd hp

end
end Pair54.Row.Live.Radix.Replay

-- 2026-12-18, Kasimir. Apply the signed first differences from
-- CodeWLiveHalf.evaluate (PiHiker via matejbester #974) to S1.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54 Pair54.Row Pair54.Row.Live.End Pair54.Local11.End15
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def tiny (i j k : ℕ) :=
  cond (Nat.ble i 10 && Nat.ble j 13 && Nat.ble k 20) (tab i j k) 0

def hitSum (i j k : ℕ) := hitsA i j k + if 10 ≤ i then 510 else 0

def positive (a : ℕ) := Pair54.Row.Live.End.plus false a (pp tiny) hitSum 13
def negativeSum (a : ℕ) := Pair54.Row.Live.End.plus false a (nn tiny) hitSum 13

theorem tiny_eq : tiny = tN := by
  funext i j k
  by_cases H : i ≤ 10 ∧ j ≤ 13 ∧ k ≤ 20
  · rw [tiny,Bool.cond_eq_ite,if_pos (by simp [Bool.and_eq_true,Nat.ble_eq,H.1,H.2.1,H.2.2]),
      tN,if_pos H,tab_eq H.1 H.2.1 H.2.2]
  · have J : ¬((i ≤ 10 ∧ j ≤ 13) ∧ k ≤ 20) := by tauto
    simp [tiny,Bool.cond_eq_ite,Bool.and_eq_true,Nat.ble_eq,J,tN,H]

theorem signed_sum (a : ℕ) :
    (positive a : ℚ) - negativeSum a = S1 a := by
  unfold positive negativeSum S1
  apply evaluate
  · intro i j k
    rw [tiny_eq]
    exact signed tN i j k
  · intro H; contradiction
  · intro i j k hi hj hk
    rw [hitSum,hitsA_eq hi hj hk]; rfl

theorem ratio_from {a z : ℕ} (H : positive a = negativeSum a + z) :
    cost a = (z:ℚ)/(255 * 1020^a) := by
  change S1 a / (255 * 1020^a) = _
  rw [← signed_sum,H,Nat.cast_add,add_sub_cancel_left]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Six positive leaf counts with a single denominator.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000

def hitsPaid : ℕ → ℕ
  | 1 => 586
  | 2 => 23072022
  | 3 => 57028129456
  | 4 => 87907211086986
  | 5 => 114760811513221576
  | 6 => 138049591484864589642
  | _ => 0

def baseRate (i : ℕ) := hitsPaid i * 1020^(6-i)
def rateDen : ℕ := 255 * 1020^6

theorem paid_one : positive 1 = negativeSum 1 + hitsPaid 1 := by decide +kernel
theorem paid_two : positive 2 = negativeSum 2 + hitsPaid 2 := by decide +kernel
theorem paid_three : positive 3 = negativeSum 3 + hitsPaid 3 := by decide +kernel
theorem paid_four : positive 4 = negativeSum 4 + hitsPaid 4 := by decide +kernel
theorem paid_five : positive 5 = negativeSum 5 + hitsPaid 5 := by decide +kernel
theorem paid_six : positive 6 = negativeSum 6 + hitsPaid 6 := by decide +kernel

theorem paid_all (i : ℕ) (lo : 0 < i) (hi : i ≤ 6) :
    cost i = (baseRate i : ℚ)/rateDen := by
  have E : positive i = negativeSum i + hitsPaid i := by
    interval_cases i
    · exact paid_one
    · exact paid_two
    · exact paid_three
    · exact paid_four
    · exact paid_five
    · exact paid_six
  rw [ratio_from E,baseRate,rateDen]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  conv_lhs => rw [show (6:ℕ) = i+(6-i) by omega,pow_add]
  ring

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Group equal masked labels before the rank sum.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear

variable {A : Type}

def weightedSum (xs : List (A × ℕ)) (f : A → ℕ) :=
  (xs.map fun p => p.2 * f p.1).sum

def addWeight [DecidableEq A] (x : A) (n : ℕ) : List (A × ℕ) → List (A × ℕ)
  | [] => [(x,n)]
  | (u,m)::l => if x = u then (u,m+n)::l else (u,m)::addWeight x n l

theorem addWeight_ok [DecidableEq A] (x : A) (n : ℕ) (xs : List (A × ℕ)) (f : A → ℕ) :
    weightedSum (addWeight x n xs) f = n * f x + weightedSum xs f := by
  induction xs with
  | nil => simp [weightedSum,addWeight]
  | cons p l ih =>
    obtain ⟨u,m⟩ := p
    have H (v : A) (k : ℕ) (ys : List (A × ℕ)) :
        weightedSum ((v,k)::ys) f = k*f v + weightedSum ys f := by simp [weightedSum]
    by_cases h : x = u
    · subst x
      simp only [addWeight,if_true,H,add_mul]
      omega
    · simp only [addWeight,if_neg h,H,ih]
      omega

def compress [DecidableEq A] (xs : List (A × ℕ)) : List (A × ℕ) :=
  xs.foldr (fun p l => addWeight p.1 p.2 l) []

theorem compress_ok [DecidableEq A] (xs : List (A × ℕ)) (f : A → ℕ) :
    weightedSum (compress xs) f = weightedSum xs f := by
  induction xs with
  | nil => rfl
  | cons p l ih =>
    change weightedSum (addWeight p.1 p.2 (compress l)) f = _
    rw [addWeight_ok,ih]
    simp [weightedSum]

abbrev Cube := ℕ × ℕ × ℕ

def masked (s : ℕ) (x : ℕ → ℕ) (j : ℕ) :=
  if s.testBit j then x j else cap3 j

def cube (s : ℕ) (x : ℕ → ℕ) : Cube :=
  (masked s x 0, masked s x 1, masked s x 2)

def compactBook (e s : ℕ) : List (Cube × ℕ) :=
  compress ((copies e).map fun w => (cube s (fun j => w.1.getD j 0),w.2))

theorem compact_eq (e s : ℕ) (f : Cube → ℕ) :
    weightedSum (compactBook e s) f = ∑ u, f (cube s (targetDigit e u)) := by
  rw [compactBook,compress_ok,← reduced_eq e (fun x => f (cube s x))]
  simp only [weightedSum,reduced,List.map_map,Function.comp_def]

theorem masks_coordinate {e s j : ℕ} (hs : ValidMask (depths s) e)
    (u : Fin 256) (hj : j < 3) :
    masked s (targetDigit e u) j = cap3 j ↔ j ∉ depths s := by
  rw [masked]
  by_cases h : s.testBit j
  · have H : j ∈ depths s := mem_filter.mpr ⟨mem_range.mpr hj,h⟩
    exact iff_of_false (by rw [if_pos h]; exact ne_of_lt (target_bound (mask_valid hs H).2 u j hj))
      (not_not.mpr H)
  · simp [depths,h]

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Each masked coordinate either caps a rank or rules out its branch.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear

open ShrincsGolfCandidate.CodeW
variable {e s t : ℕ}

def clipDigit (x p j : ℕ) :=
  if x = cap3 j then cap3 j
  else if agr 3 j 0 p then if agr 3 (j+1) 0 p then x else 0
  else cap3 j

theorem clip_correct (hs : ValidMask (depths s) e) (u : Fin 256) (p j : ℕ) (hj : j < 3) :
    clipDigit (masked s (targetDigit e u) j) p j = capAt p j (targetDigit e u j) (depths s) := by
  by_cases h : j ∈ depths s
  · have H := (mem_filter.mp h).2
    rw [clipDigit,if_neg (mt (masks_coordinate hs u hj).mp (not_not.mpr h)),
      masked,if_pos H,capAt,if_pos h]
  · rw [clipDigit,if_pos ((masks_coordinate hs u hj).mpr h),capAt,if_neg h]

def cut (m : Bool) (x y : Cube) (p d : ℕ) :=
  readAt (level m)
    (min (clipDigit x.1 p 0) (clipDigit y.1 (p ^^^ d) 0))
    (min (clipDigit x.2.1 p 1) (clipDigit y.2.1 (p ^^^ d) 1))
    (min (clipDigit x.2.2 p 2) (clipDigit y.2.2 (p ^^^ d) 2))

def limb (p d : ℕ) := (2^88)^((if p = 0 then 1 else 0)+7*(if p = d then 1 else 0))

def direct (m : Bool) (x y : Cube) (d : ℕ) :=
  ((List.range 8).map fun p => cut m x y p d * limb p d).sum

theorem cut_eq {f : ℕ} (m : Bool) (p l : Fin 8) (hs : ValidMask (depths s) e)
    (ht : ValidMask (depths t) f) (u v : Fin 256) :
    cut m (cube s (targetDigit e u)) (cube t (targetDigit f v)) p.val l.val =
    reads m (caps p 0 l (depths s) (depths t) (targetDigit e u) (targetDigit f v)) := by
  simp only [cut,cube,reads,caps,pole,Fin.val_zero,Nat.xor_zero,
    clip_correct hs u _ 0 (by decide),clip_correct hs u _ 1 (by decide),
    clip_correct hs u _ 2 (by decide),clip_correct ht v _ 0 (by decide),
    clip_correct ht v _ 1 (by decide),clip_correct ht v _ 2 (by decide)]

theorem limb_eq (p l : Fin 8) : limb p.val l.val = token 0 l (p,0) := by
  simp only [limb,token,lane,Fin.ext_iff,Fin.val_zero]

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. When first branches differ, opposite ranks have one relevant bit.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear

open ShrincsGolfCandidate.CodeW

def maskLeaf (s : ℕ) : Cube := (if s.testBit 0 then 0 else 9,0,0)

theorem remote {p : ℕ} (h : 4 ≤ p) (x : ℕ) (j : ℕ) (hj : 0 < j) :
    clipDigit x p j = cap3 j := by
  have H : ¬agr 3 j 0 p := by
    unfold agr
    rw [Nat.zero_div]
    have e : 2^(3-j) ≤ (4:ℕ) := by
      have m : 3-j ≤ 2 := by omega
      exact Nat.pow_le_pow_right (by decide : 0 < 2) m
    exact (Nat.div_pos (e.trans h) (by positivity)).ne
  unfold clipDigit
  split_ifs <;> first | rfl | contradiction

theorem at_zero {p : ℕ} (h : 4 ≤ p) (h8 : p < 8) {t e : ℕ}
    (ht : ValidMask (depths t) e) (u : Fin 256) :
    clipDigit (masked t (targetDigit e u) 0) p 0 = clipDigit (maskLeaf t).1 p 0 := by
  have a : agr 3 0 0 p := by change 0/8 = p/8; omega
  have b : ¬agr 3 1 0 p := by change ¬0/4 = p/4; omega
  have H : masked t (targetDigit e u) 0 = cap3 0 ↔ ¬t.testBit 0 :=
    (masks_coordinate ht u (by decide)).trans (by simp [depths])
  simp only [clipDigit,if_pos a,if_neg b]
  simp only [H,maskLeaf]
  by_cases f : t.testBit 0 <;> simp [f,cap3]

theorem cut_lower {p e t : ℕ} (hp : p < 4) (m : Bool) (x : Cube)
    (ht : ValidMask (depths t) e) (u : Fin 256) :
    cut m x (cube t (targetDigit e u)) p 4 =
      cut m x (maskLeaf t) p 4 := by
  have H : ∀ i : Fin 4, i.val ^^^ 4 = i.val+4 := by decide
  rw [cut,cut,show p ^^^ 4 = p+4 from H ⟨p,hp⟩]
  have h : 4 ≤ p+4 := by omega
  simp only [cube,at_zero h (by omega) ht u,remote h _ 1 (by decide),remote h _ 2 (by decide)]

theorem cut_upper {p : ℕ} (hp : p < 4) (m : Bool) (x y : Cube) :
    cut m x y (p+4) 4 = cut m y x p 4 := by
  have H : ∀ i : Fin 4, i.val ^^^ 4 = i.val+4 := by decide
  have E : ∀ i : Fin 4, (i.val+4) ^^^ 4 = i.val := by decide
  rw [cut,cut,show p ^^^ 4 = p+4 from H ⟨p,hp⟩,show (p+4) ^^^ 4 = p from E ⟨p,hp⟩]
  simp only [min_comm]

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Compute each paired average from a compressed list of two costs.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear

theorem eight (f : ℕ → ℕ) :
    ((List.range 8).map f).sum = ∑ i : Fin 8, f i.val := by
  have E (n : ℕ) : (∑ i ∈ range n, f i) = ((List.range n).map f).sum := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sum_range_succ, ih, List.range_succ, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton]
  rw [← E,Fin.sum_univ_eq_sum_range]

variable {s t : ℕ} {h : Job}

theorem direct_eq (m : Bool) (l : Fin 8) (hs : ValidMask (depths s) h.1)
    (ht : ValidMask (depths t) h.2) (u v : Fin 256) :
    direct m (cube s (targetDigit h.1 u)) (cube t (targetDigit h.2 v)) l.val =
      ownerPrice m h 0 l (depths s) (depths t) u v := by
  rw [direct,eight,← owner_grid m 0 l hs ht,ownerGrid,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  letI : Unique (Fin (if true = true then 1 else 2)) := inferInstanceAs (Unique (Fin 1))
  rw [cut_eq m p l hs ht,limb_eq,Fintype.sum_unique]
  rfl

abbrev Step := ℕ × ℕ
abbrev Mix := List (Step × ℕ)

def combineCubes (d : ℕ) (u v : Cube) : Step :=
  (direct false u v d,direct true u v d)

def combineCosts (d : ℕ) (xs ys : List (Cube × ℕ)) : Mix :=
  xs.flatMap fun x => ys.map fun y => (combineCubes d x.1 y.1,x.2*y.2)

theorem combineCosts_ok (d : ℕ) (xs ys : List (Cube × ℕ)) (f : Step → ℕ) :
    weightedSum (combineCosts d xs ys) f =
    weightedSum xs (fun x => weightedSum ys (fun y => f (combineCubes d x y))) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have E (v : List (Cube × ℕ)) :
        weightedSum (v.map fun y => (combineCubes d p.1 y.1,p.2*y.2)) f =
        p.2 * weightedSum v (fun y => f (combineCubes d p.1 y)) := by
      induction v with
      | nil => simp [weightedSum]
      | cons q v e =>
        simp only [weightedSum,List.map_cons,List.sum_cons,mul_add,mul_assoc] at e ⊢
        rw [e]
    simp only [combineCosts,weightedSum,List.flatMap_cons,List.map_append,List.map_cons,
      List.sum_append,List.sum_cons] at E ih ⊢
    rw [E,ih]

def compressed (e f d s t : ℕ) : Mix :=
  compress (combineCosts d (compactBook e s) (compactBook f t))

def price (v : Mix) (a b : ℕ) :=
  weightedSum v fun x => x.1 ^ a * x.2 ^ b

theorem price_ok (l : Fin 8) (hs : ValidMask (depths s) h.1)
    (ht : ValidMask (depths t) h.2) (a b : ℕ) :
    price (compressed h.1 h.2 l.val s t) a b =
    blend h 0 l (depths s) (depths t) a b := by
  simp only [price,compressed,compress_ok,combineCosts_ok,compact_eq,combineCubes,
    direct_eq _ _ hs ht,blend]

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Expand the two simultaneous powers over a split
-- where the two contributions depend on separate rank choices.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live.High.Cache.Paired Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def binom (a b : ℕ) (H : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  ∑ i ∈ range (a+1), ∑ j ∈ range (b+1),
     (a.choose i * b.choose j) * H i j (a-i) (b-j)

theorem binom_eval (a b x y u v : ℕ) :
    (x+y)^a * (u+v)^b = binom a b (fun i j r s => x^i * u^j * (y^r * v^s)) := by
  rw [add_pow,add_pow,binom]
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [Nat.cast_id]
  ring

abbrev PairTerm := ℕ × ℕ

def momentAt (e : ℕ) (G : (ℕ → ℕ) → PairTerm) (i j : ℕ) :=
  reduced e fun u => (G u).1 ^ i * (G u).2 ^ j

def viaMoments (e f a b : ℕ) (L R : (ℕ → ℕ) → PairTerm) :=
  binom a b fun i j r s => momentAt e L i j * momentAt f R r s

theorem binom_add {A : Type} [Fintype A] (a b : ℕ)
    (H : A → ℕ → ℕ → ℕ → ℕ → ℕ) :
    (∑ x, binom a b (H x)) = binom a b (fun i j r s => ∑ x, H x i j r s) := by
  unfold binom
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [mul_sum]

theorem by_axes (e f a b : ℕ) (L R : (ℕ → ℕ) → PairTerm) :
    reduced e (fun x => reduced f fun y =>
      ((L x).1+(R y).1)^a * ((L x).2+(R y).2)^b) = viaMoments e f a b L R := by
  simp only [reduced_eq,binom_eval,binom_add,viaMoments,momentAt]
  unfold binom
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [sum_mul]
  simp only [mul_sum]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Separate the two halves of the leaf-four masked table.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear

variable {s t : ℕ} {h : Job}

def wingAt (m : Bool) (x : Cube) (s d : ℕ) :=
  ∑ p ∈ range 4, cut m x (maskLeaf s) p 4 * limb (d+p) 4

def wing (s t d : ℕ) (u : ℕ → ℕ) : PairTerm :=
  (wingAt false (cube s u) t d,wingAt true (cube s u) t d)

theorem direct4 (m : Bool) (hs : ValidMask (depths s) h.1)
    (ht : ValidMask (depths t) h.2) (u v : Fin 256) :
    direct m (cube s (targetDigit h.1 u)) (cube t (targetDigit h.2 v)) 4 =
      wingAt m (cube s (targetDigit h.1 u)) t 0 + wingAt m (cube t (targetDigit h.2 v)) s 4 := by
  rw [direct,eight,Fin.sum_univ_eq_sum_range (fun p =>
    cut m (cube s (targetDigit h.1 u)) (cube t (targetDigit h.2 v)) p 4 * limb p 4),
    show 8 = 4+4 by rfl,sum_range_add,wingAt,wingAt]
  refine congrArg₂ Nat.add ?_ ?_
  · apply sum_congr rfl
    intro p hp
    simp only [Nat.zero_add,cut_lower (mem_range.mp hp) m _ ht v]
  · apply sum_congr rfl
    intro p hp
    have H := mem_range.mp hp
    rw [add_comm 4 p,cut_upper H,cut_lower H m _ hs u]

theorem blend4 (hs : ValidMask (depths s) h.1)
    (ht : ValidMask (depths t) h.2) (a b : ℕ) :
    viaMoments h.1 h.2 a b (wing s t 0) (wing t s 4) =
    blend h 0 4 (depths s) (depths t) a b := by
  rw [← by_axes,blend]
  simp only [reduced_eq,wing]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  rw [← direct4 false hs ht u v,← direct4 true hs ht u v]
  exact congrArg₂ (· * ·)
    (congrArg (· ^ a) (direct_eq false 4 hs ht u v))
    (congrArg (· ^ b) (direct_eq true 4 hs ht u v))

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Express both translated sibling requirements
-- as a single set of the eight possible visitor labels.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {d : ℕ}

def need (r : Fin 8) (s : Finset ℕ) :=
  (range 8).filter (fun p => (p ^^^ r.val) ∈ s.biUnion sib)

theorem direct_sites (r : Fin 8) (s : Finset ℕ) (v : Fin d → Guest true) :
    (∀ p ∈ need r s, seen (fun i => (v i).1.val) p) ↔
      ∀ j ∈ s, ∀ x ∈ sib j, seen (fun i => leafOf r (v i)) x := by
  constructor
  · intro H j hj
    rw [show (fun i => leafOf r (v i)) = (fun i => (shiftOne r (v i,0)).1.1.val) from rfl,site_iff]
    intro p hp
    obtain ⟨i,hi⟩ := H p.val (mem_filter.mpr ⟨mem_range.mpr p.isLt,mem_biUnion.mpr ⟨j,hj,hp⟩⟩)
    exact ⟨i,Fin.ext hi⟩
  · intro H p hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
    obtain ⟨i,hi⟩ := (site_iff r v j).mp (H j hj) ⟨p,mem_range.mp h⟩ hp
    exact ⟨i,congrArg Fin.val hi⟩

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Express both translated sibling requirements
-- as a single set of the eight possible visitor labels.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {d : ℕ}

def untouched (r l : Fin 8) (A : Finset ℕ) :=
  ∑ w : Guest true, if w.1.val ∉ A then token r l w else 0

def inside (r l : Fin 8) (v : Fin d → Guest true) (A : Finset ℕ) :=
  if ∀ i, (v i).1.val ∉ A then (↑(∏ i, token r l (v i)):ℤ) else 0

theorem untouched_eq (r l : Fin 8) (A : Finset ℕ) (d : ℕ) :
    (↑(untouched r l A ^ d) : ℤ) = ∑ v : Fin d → Guest true, inside r l v A := by
  rw [show untouched r l A ^ d = ∏ _i : Fin d, untouched r l A by simp]
  unfold untouched
  rw [Fintype.prod_sum (κ:=fun _ : Fin d => Guest true)]
  simp only [prod_ite_zero,mem_univ,true_implies,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,inside]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Express both translated sibling requirements
-- as a single set of the eight possible visitor labels.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {d : ℕ}

theorem masks_union (r l : Fin 8) (s t : Finset ℕ) (v : Fin d → Guest true) :
    alt (need r s ∪ need l t) (inside r l v) =
      if (∀ j ∈ s, ∀ x ∈ sib j, seen (fun i => leafOf r (v i)) x) ∧
        (∀ j ∈ t, ∀ x ∈ sib j, seen (fun i => leafOf l (v i)) x) then
          (↑(∏ i, token r l (v i)):ℤ) else 0 := by
  let f (i : Fin d) := (v i).1.val
  refine Eq.trans ?_ (Eq.trans (alt_all (need r s ∪ need l t) (fun j => ¬seen f j)
    ↑(∏ i, token r l (v i))) (switch_ite ?_))
  · exact congrArg (alt _) (funext fun u => switch_ite (excluded f u))
  · simp only [not_not,mem_union]
    rw [← direct_sites,← direct_sites]
    exact ⟨fun h => ⟨fun x hx => h _ (.inl hx),fun x hx => h _ (.inr hx)⟩,
      fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Express both translated sibling requirements
-- as a single set of the eight possible visitor labels.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {d : ℕ}

def unified (r l : Fin 8) (s t : Finset ℕ) (d : ℕ) :=
  Int.toNat (alt s fun a => alt t fun b =>
    alt (need r a ∪ need l b) fun u => ↑(untouched r l u ^ d))

theorem unified_eq (r l : Fin 8) (s t : Finset ℕ) (d : ℕ) :
    unified r l s t d = nearTable d r l s t := by
  rw [nearTable,unified]
  apply congrArg Int.toNat
  apply congrArg (alt s)
  funext a
  apply congrArg (alt t)
  funext b
  simp only [untouched_eq,powered,alt_sum]
  refine sum_congr rfl fun v _ => ?_
  exact (masks_union r l a b v).trans
    (labels_both (fun i => leafOf r (v i)) (fun i => leafOf l (v i))
      ↑(∏ i, token r l (v i)) a b).symm

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Group the subset prices by cardinality.
-- The expansion follows the argument for CodeWLiveHead.remove and
-- CodeWLiveCollect.contract_eq by PiHiker via matejbester #974.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

def pool (l : ℕ) := ∑ p ∈ range 8, limb p l

theorem subtotal (l : Fin 8) {S : Finset ℕ} (h : S ⊆ range 8) :
    untouched 0 l S = pool l.val - ∑ p ∈ S, limb p l.val := by
  rw [untouched, Fintype.sum_prod_type, pool]
  change (∑ x : Fin 8, ∑ y : Fin 1, if x.val ∉ S then token 0 l (x,y) else 0) = _
  simp only [Fin.sum_univ_one]
  rw [← sum_filter]
  have F : (univ.filter fun p : Fin 8 => p.val ∉ S).image Fin.val = range 8 \ S := by
    ext x
    simp only [mem_sdiff,mem_range,mem_image,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨p,hp,e⟩ => e ▸ And.intro p.isLt hp,
      fun ⟨h0,h1⟩ => ⟨⟨x,h0⟩,h1,rfl⟩⟩
  have E := sum_sdiff h (f:=fun p => limb p l.val)
  rw [← F,sum_image (fun _ _ _ _ he => Fin.ext he)] at E
  rw [← E,Nat.add_sub_cancel]
  exact sum_congr rfl fun p _ => (limb_eq p l).symm

def reducedPool (l d : ℕ) (A : Finset ℕ) (z : ℕ) :=
  alt A fun s => (↑((z - ∑ p ∈ s, limb p l)^d):ℤ)

def removeOne (l i : ℕ) (A : Finset ℕ) (f : ℕ → ℤ) (z : ℕ) :=
  if i ∈ A then f z - f (z-limb i l) else f z

theorem peel (l i d : ℕ) (A : Finset ℕ) :
    reducedPool l d A = removeOne l i A (reducedPool l d (A.erase i)) := by
  funext z
  rw [removeOne]
  split
  next hin =>
    have h := notMem_erase i A
    unfold reducedPool alt
    conv_lhs => rw [← insert_erase hin]
    rw [sum_powerset_insert h,sub_eq_add_neg,← sum_neg_distrib]
    apply congrArg (_ + ·)
    refine sum_congr rfl fun T hT => ?_
    have ht : i ∉ T := fun e => h (mem_powerset.mp hT e)
    dsimp only
    rw [sum_insert ht,card_insert_of_notMem ht,pow_succ,mul_neg_one,neg_mul,Nat.sub_sub]
  next hin => rw [erase_eq_of_notMem hin]

def plain (n d z : ℕ) :=
  ∑ r ∈ range (n+1), n.choose r • ((-1:ℤ)^r * ↑((z-r)^d))

theorem ordinary (l d : ℕ) (A : Finset ℕ) (h0 : 0 ∉ A) (hl : l ∉ A) :
    reducedPool l d A = plain A.card d := by
  funext z
  rw [reducedPool,alt,plain]
  rw [← sum_powerset_apply_card (x:=A) (fun r => (-1:ℤ)^r * ↑((z-r)^d))]
  refine sum_congr rfl fun s hs => ?_
  have eq (p) (hp : p ∈ s) : limb p l = 1 := by
    have H := mem_powerset.mp hs hp
    have hn : p ≠ 0 := by intro e; exact h0 (e ▸ H)
    have hw : p ≠ l := by intro e; exact hl (e ▸ H)
    simp [limb,hn,hw]
  rw [sum_congr rfl eq,sum_const,smul_eq_mul,mul_one]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Two distinguished leaves have unit-free
-- weights. The remaining six are exchangeable under the finite sum.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

def grouped (l d : ℕ) (A : Finset ℕ) :=
  removeOne l 0 A (removeOne l l (A.erase 0)
    (plain ((A.erase 0).erase l).card d)) (pool l)

theorem grouped_eq (l : Fin 8) (d : ℕ) (A : Finset ℕ) (h : A ⊆ range 8) :
    grouped l.val d A = alt A fun u => (↑(untouched 0 l u ^ d) : ℤ) := by
  have E : 0 ∉ (A.erase 0).erase l.val := by simp
  rw [grouped,← ordinary l.val d _ E (notMem_erase _ _),← peel,← peel,
    reducedPool,alt,alt]
  exact sum_congr rfl fun s hs => by rw [subtotal l ((mem_powerset.mp hs).trans h)]

def summary (l d : ℕ) (s t : Finset ℕ) :=
  Int.toNat (alt s fun a => alt t fun b =>
    grouped l d (need 0 a ∪ need ⟨l%8,Nat.mod_lt _ (by decide)⟩ b))

theorem need_sub (l : Fin 8) (s : Finset ℕ) : need l s ⊆ range 8 :=
  filter_subset _ _

theorem summary_eq (l : Fin 8) (d : ℕ) (s t : Finset ℕ) :
    summary l.val d s t = nearTable d 0 l s t := by
  have E : (⟨l.val % 8,Nat.mod_lt _ (by decide)⟩ : Fin 8) = l :=
    Fin.ext (Nat.mod_eq_of_lt l.isLt)
  rw [← unified_eq,unified,summary,E]
  apply congrArg Int.toNat
  apply congrArg (alt s)
  funext a
  apply congrArg (alt t)
  funext b
  exact grouped_eq l d _ (union_subset (need_sub _ _) (need_sub _ _))

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Enumerate the masks for a single and a double
-- terminal job. Uses the finite coordinate bijection from Paired.mask_sum.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

def encoded (_e : ℕ) := range 8

theorem encoded_ok {e : ℕ} (h : e = 0 ∨ e = 8 ∨ e = 9) {s : ℕ} (_hs : s ∈ encoded e) :
    ValidMask (depths s) e := ⟨filter_subset _ _,h⟩

theorem encoded_sum (e : ℕ) (f : Finset ℕ → ℤ) :
    alt (axes e) f = ∑ s ∈ encoded e, (-1:ℤ)^(depths s).card * f (depths s) := by
  rw [encoded,axes,alt]
  exact (mask_sum (fun s => (-1:ℤ)^s.card * f s)).symm

def priceMask (e f l s t a b : ℕ) :=
  if l = 4 then viaMoments e f a b (wing s t 0) (wing t s 4)
  else price (compressed e f l s t) a b

def tallyMasks (h : Job) (l a b d : ℕ) :=
  Int.toNat (∑ s ∈ encoded h.1, (-1:ℤ)^(depths s).card *
    ∑ t ∈ encoded h.2, (-1:ℤ)^(depths t).card *
      ↑(priceMask h.1 h.2 l s t a b * summary l d (depths s) (depths t)))

theorem tallyMasks_eq {h : Job} (H : GoodJob h) (l : Fin 8) (a b d : ℕ) :
    tallyMasks h l.val a b d = terminalCell h l a b d := by
  rw [tallyMasks,terminalCell,encoded_sum]
  apply congrArg Int.toNat
  refine sum_congr rfl fun s hs => ?_
  rw [encoded_sum]
  apply congrArg (_ * ·)
  refine sum_congr rfl fun t ht => ?_
  have S := encoded_ok H.1 hs
  have T := encoded_ok H.2 ht
  rw [summary_eq,mixedRanks_eq 0 l S T,priceMask]
  split
  next hl =>
    have E : l = 4 := Fin.ext hl
    rw [E,blend4 S T]
  next => rw [price_ok l S T]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Exact joint and oriented prices by hit count
-- as integers on the common quadratic denominator.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

def ending (k m n : ℕ) :=
  if k = 1 then (if n < m then baseRate n else baseRate m) * rateDen
  else baseRate m * baseRate n

def denomination := rateDen ^ 2

def valueAt (g : ℕ → ℕ) (k j m n : ℕ) :=
  if 0 < m ∧ 0 < n ∧ g (max m n) = j then ending k m n else 0

theorem ending_eq (k m n : ℕ) (hm : 0 < m) (hm' : m ≤ 6) (hn : 0 < n) (hn' : n ≤ 6) :
    combine k (decide (n < m)) (cost m) (cost n) =
      (ending k m n : ℚ)/denomination := by
  rw [paid_all m hm hm',paid_all n hn hn',combine,ending,denomination]
  have H : (rateDen:ℚ) ≠ 0 := by norm_num [rateDen]
  by_cases hk : k = 1
  · rw [if_pos hk,if_pos hk,orient]
    by_cases h : n < m <;> simp only [decide_eq_true_eq,h,if_true,if_false,Nat.cast_mul,Nat.cast_pow]
    all_goals field_simp
  · rw [if_neg hk,if_neg hk,Nat.cast_mul,Nat.cast_pow,sq,div_mul_div_comm]

theorem tag_test (j : Fin 79) (t : ℕ) :
    addTag 0 (some ((0:Fin 24).val + t)) = some j ↔ t = j.val := by
  simp only [addTag,Fin.val_zero,Nat.zero_add]
  split
  · rw [Option.some.injEq,Fin.ext_iff]
  · simp only [reduceCtorEq,false_iff]; omega

theorem assigned_value (g : ℕ → ℕ) (k : ℕ) (j : Fin 79) {l : Fin 8} (hl : l ≠ 0)
    {m n : ℕ} (hm : m < 7) (hn : n < 7) :
    assigned g k 0 j 0 0 l m n = (valueAt g k j.val m n : ℚ)/denomination := by
  simp only [assigned,and_iff_right hl,tag_test,valueAt]
  split_ifs with h
  next => exact ending_eq k m n h.1 (by omega) h.2.1 (by omega)
  next => simp

def subtotalAt (g : ℕ → ℕ) (k e f t l a b d : ℕ) :=
  ∑ m ∈ range 7, ∑ n ∈ range 7,
    (Live.End.field 88 (tallyMasks (job k e f m n) l a b d) (m+7*n)) *
      valueAt g k t m n

theorem subtotalAt_eq (g : ℕ → ℕ) (k e f : ℕ) (j : Fin 79) (a b d : ℕ)
    (he : e = 8 ∨ e = 9) (hf : k ≠ 1 → f = 8 ∨ f = 9) {l : Fin 8} (hl : l ≠ 0) :
    readPrice g k e f 0 j 0 a b d l =
      (subtotalAt g k e f j.val l.val a b d:ℚ)/denomination := by
  have H (m n : ℕ) : GoodJob (job k e f m n) := by
    by_cases hk : k = 1
    · by_cases ht : n < m <;> simp [job,hk,GoodJob,ht,he]
    · simp [job,hk,GoodJob,he,hf hk]
  unfold readPrice subtotalAt
  simp only [Nat.cast_sum,sum_div]
  refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
  rw [assigned_value g k j hl (mem_range.mp hm) (mem_range.mp hn),
    tallyMasks_eq (H _ _) l,Nat.cast_mul,mul_div_assoc]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Apply the symmetry multiplicities before
-- the single rounding to 190 bits of fractional precision.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live.High.Cache.Paired
open Live.High.Cache.Paired.Face (orders)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

def fullDen (a b d : ℕ) := denomination * (2048^a * (2048^b * 8^d)) * 65536

def fullNum (g : ℕ → ℕ) (k e f t a b d : ℕ) :=
  let v (l) := subtotalAt g k (opposite e) (opposite f) t l a b d
  2^190 * (v 1 + 2*v 2 + 4*v 4)

def answer (g : ℕ → ℕ) (k : ℕ) : Matrix := fun e f t a b d =>
  fullNum g k e f t a b d / fullDen a b d

theorem trial_size (a b d : ℕ) :
    Fintype.card (Trial true a b d) = 2048^a * (2048^b * 8^d) := by
  simp only [Trial,Owner,Guest,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rfl

theorem positive_den (a b d : ℕ) : 0 < fullDen a b d := by
  unfold fullDen denomination rateDen
  positivity

theorem pre_value (g : ℕ → ℕ) {k e f t a b d : ℕ}
    (ho : orders k e f) (ht : t < 79) (h : 0 < a+b) (hm : a+b+d ≤ 6) :
    pre g k e f t a b d = (fullNum g k e f t a b d : ℚ) / fullDen a b d := by
  have he : opposite e = 8 ∨ opposite e = 9 := by
    rcases ho.1 with h|h <;> rw [h] <;> decide
  have hf : k ≠ 1 → opposite f = 8 ∨ opposite f = 9 := by
    intro hk
    have H := ho.2
    rw [if_neg hk] at H
    rcases H with h|h <;> rw [h] <;> decide
  have E (l : Fin 8) (hl : l ≠ 0) :=
    subtotalAt_eq g k (opposite e) (opposite f) ⟨t,ht⟩ a b d he hf hl
  have P : Fintype.card Point = 8*65536 := by simp [Point]
  rw [pre,dif_pos ht,amount_row g k (opposite e) (opposite f) 0 ⟨t,ht⟩ 0 a b d h hm he hf,endRow,
    E 1 (by decide),E 2 (by decide),E 4 (by decide),trial_size,P]
  simp only [fullNum,fullDen,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  change ((2:ℚ)^190 * (8 *
    (↑(subtotalAt g k (opposite e) (opposite f) t 1 a b d)/(denomination:ℚ) +
    2*(↑(subtotalAt g k (opposite e) (opposite f) t 2 a b d)/(denomination:ℚ)) +
    4*(↑(subtotalAt g k (opposite e) (opposite f) t 4 a b d)/(denomination:ℚ))) /
    (2048^a*(2048^b*8^d))/(8*65536))) = _
  have hn : (denomination:ℚ) ≠ 0 := by norm_num [denomination,rateDen]
  field_simp
  <;> ring

theorem lower_ratio (x y : ℕ) (h : 0 < y) : Live.bracket ((x:ℚ)/y) (x/y) 1 := by
  constructor
  · rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self x y
  · rw [div_le_iff₀ (by positivity)]
    have H := Nat.mod_add_div x y
    have H1 := Nat.mod_lt x h
    have E : x ≤ (x/y+1)*y := by
      rw [add_mul,one_mul,mul_comm (x/y)]
      omega
    exact_mod_cast E

theorem measure_fee (g : ℕ → ℕ) {k e f t a b d : ℕ}
    (ho : orders k e f) (ht : t < 79) (h : 0 < a+b) (hm : a+b+d ≤ 6) :
    Live.bracket (pre g k e f t a b d) (answer g k e f t a b d) 1 := by
  rw [pre_value g ho ht h hm,answer]
  exact lower_ratio _ _ (positive_den _ _ _)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Prove the common terminal integer matrix
-- valid for all loads before evaluating it at concrete populations.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

theorem cost_bound {i : ℕ} (hi : 0 < i) (hm : i ≤ 6) : 0 ≤ cost i ∧ cost i ≤ 1 := by
  have E : ∀ i : Fin 7, baseRate i.val ≤ rateDen := by decide +kernel
  rw [paid_all i hi hm]
  exact ⟨by positivity,div_le_one_of_le₀ (Nat.cast_le.mpr (E ⟨i,Nat.lt_succ_of_le hm⟩)) (by positivity)⟩

theorem line_bound (g : ℕ → ℕ) (k e f i : ℕ) (j : Fin 79) (D : Fin 24) (r l : Fin 8)
    (t u : Fin 256) {a b d : ℕ} (v : Trial true a b d) :
    line g k e f i j D r l t u v ≤ 1 := by
  unfold line
  split
  next h =>
    have H : 0 < hitsAt r v ∧ 0 < hitsAt l v ∧ a+b+d ≤ 6 := by
      unfold tagAt at h
      split at h
      next h' => exact ⟨h'.2.2.2.1,h'.2.2.2.2.1,h'.2.2.1⟩
      next => contradiction
    have X := cost_bound H.1 ((hits_le r v).trans H.2.2)
    have Y := cost_bound H.2.1 ((hits_le l v).trans H.2.2)
    unfold pay combine orient
    split_ifs <;> (try simp only [zero_mul,mul_zero]) <;>
      first | exact X.2 | exact Y.2 | exact zero_le_one |
        exact (mul_le_of_le_one_left Y.1 X.2).trans Y.2
  next => exact zero_le_one

theorem amount_bound (g : ℕ → ℕ) (k e f i : ℕ) (j : Fin 79) (D : Fin 24) (a b d : ℕ) :
    amount g k e f i j D a b d ≤ 8 := by
  rw [amount]
  refine le_trans (umean_mono fun p => ?_) (umean_const Point (8:ℚ)).le
  refine le_trans (umean_mono fun v => ?_) (umean_const (Trial true a b d) (8:ℚ)).le
  exact le_trans (sum_le_sum fun l _ => line_bound g k e f i j D p.1 l p.2.1 p.2.2 v)
    (show (∑ _l : Fin 8, (1:ℚ)) ≤ 8 by simp)

theorem certified_all (g : ℕ → ℕ) (k : ℕ) : Certified g k (answer g k) := by
  intro e f ho t ht a b d h hm
  have P := measure_fee g ho ht h hm
  refine ⟨P,?_⟩
  have B : pre g k e f t a b d < (2:ℚ)^196 := by
    rw [pre,dif_pos ht]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (amount_bound _ _ _ _ _ _ _ _ _ _)
      (by positivity)) (by norm_num)
  exact_mod_cast lt_of_le_of_lt P.1 B

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Replay a common terminal matrix with the
-- same packed sweeps and first-round law as the single-path prices.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (Matrix Starts Holds fare)
open Radix Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {q k : ℕ} {A : Matrix} {g : Laws}

abbrev Store := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def Verified (k : ℕ) (A : Matrix) (u : Store) :=
  ∀ e f, orders k e f → ∀ a b d, 0 < a+b → a+b+d ≤ 6 →
    RowOk 79 (u e f a b d) ∧ ∀ t < 79, get (u e f a b d) t = A e f t a b d

def startAt (q : ℕ) (u : Store) (e f x : ℕ) :=
  Flow.cells q 7 fun n d _ =>
    if x ≤ n ∧ 0 < n ∧ n+d ≤ 6 then u e f x (n-x) d else 0

variable {u : Store} {e f : ℕ}

theorem start_ok (V : Verified k A u) (H : orders k e f) (x : ℕ) :
    GridOk 79 (startAt q u e f x) := by
  apply grid_cells
  intro n d _
  split
  next h => exact (V e f H x (n-x) d (by omega) (by omega)).1
  next => exact row_zero _

theorem start_holds (V : Verified k A u) (H : orders k e f) :
    Holds A q e f (startAt q u e f) := by
  intro x t ht p hp
  rw [startAt,read_active hp,fare]
  by_cases h : x ≤ p 0 ∧ 0 < p 0 ∧ p 0 + p 1 ≤ 6
  · have act : active p := ⟨h.2.1,by omega⟩
    rw [if_pos act,if_pos h,if_pos h]
    exact (V _ _ H x (p 0-x) (p 1) (by omega) (by omega)).2 _ ht
  · simp only [if_neg h,get_zero,ite_self]

def advanceRows (q k : ℕ) (g : Laws) (u : Store) : ℕ → Rows
  | 0 => []
  | 1 => packed q k g (startAt q u)
  | n+2 => packed q k g (side q g (advanceRows q k g u (n+1)))

theorem first_readout (hq : q ≤ 28) (V : Verified k A u) (valid : Rules k g) :
    ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear.Starts A q k (advanceRows q k g u 1) := by
  let s := startAt q u
  rw [advanceRows]
  refine ⟨s,fun _ _ ho => start_holds V ho,?_⟩
  intro j hj p hp
  rw [packed,read_active hp]
  by_cases ha : active p
  case neg => simp [ha,charge,firstFee,rowNat]
  have hs : p 0+p 1+p 2+p 3 = q := by simpa only [load,Fin.sum_univ_four] using hp
  rw [if_pos ha,show q-p 0-p 1-p 2 = p 3 by omega]
  let z := fun e f => mixBin (g false e f (p 0) (p 1) (p 0)) (p 2) (p 3) (s e f)
  have small (e f) : Small (z e f) := (mix_ok _ _ _ _).1
  have B (e f : ℕ) (h : orders k e f) :
      get (z e f) j = firstFee p e f j (s e f) :=
    mix_read (by omega) hj ha (start_ok V h) (valid e f h p ha).1
  change get (if k = 1 then mean2 (z 8 0) (z 9 0) else
    mean4 (z 8 8) (z 8 9) (z 9 8) (z 9 9)) j = charge k j s p
  by_cases hk : k = 1
  · rw [if_pos hk,read_two hj (small _ _) (small _ _),B 8 0 (by simp [orders,hk]),
      B 9 0 (by simp [orders,hk])]
    simp only [charge,hk,if_true]
  rw [if_neg hk,read_four hj (small _ _) (small _ _) (small _ _) (small _ _),
    B 8 8 (by simp [orders,hk]),B 8 9 (by simp [orders,hk]),
    B 9 8 (by simp [orders,hk]),B 9 9 (by simp [orders,hk])]
  simp only [charge,if_neg hk]


theorem finish_grid (hq : q ≤ 28) (V : Verified k A u) (valid : Rules k g) :
    Radix.Replay.LateGrid A q k (advanceRows q k g u) := by
  refine ⟨first_readout hq V valid,?_,?_⟩
  · intro j hj
    have low := (Finset.mem_Icc.mp hj).1
    cases j with
    | zero => omega
    | succ n =>
      rw [advanceRows]
      apply packed_read hq _ valid
      cases n <;> rw [advanceRows] <;> exact packed_ok _ _ _ _
  · rw [show 6=4+2 by rfl,advanceRows,packed]
    exact ⟨_,rfl⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last

-- 2026-12-18, Kasimir. Pack all 79 coefficients of an admissible
-- continuation into a single row of the shared sweep.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (Matrix Certified)
open Radix Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {q k : ℕ} {A : Matrix} {g : Laws}

def bundle : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + B * bundle n (fun t => f (t+1))

theorem bundled (n : ℕ) (f : ℕ → ℕ) (hf : ∀ t < n, f t < 2^196) :
    RowOk n (bundle n f) ∧ ∀ t < n, get (bundle n f) t = f t := by
  induction n generalizing f with
  | zero =>
    rw [bundle]
    exact ⟨row_zero _,fun t h => (Nat.not_lt_zero t h).elim⟩
  | succ n ih =>
    let tail := fun t => f (t+1)
    have H := ih tail fun t ht => hf (t+1) (Nat.succ_lt_succ ht)
    have e := hf 0 (Nat.zero_lt_succ n)
    have F : f 0 < B := e.trans (by decide)
    have C := get_cons F (bundle n tail)
    rw [bundle]
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro t
      cases t with
      | zero => rw [C.1]; exact e.trans (by decide)
      | succ t => rw [C.2]; exact H.1.1 _
    · apply lt_of_lt_of_le (b:=B*(bundle n tail+1))
      · rw [mul_add,mul_one,add_comm]
        exact add_lt_add_right F _
      · rw [pow_succ']
        exact Nat.mul_le_mul_left _ H.1.2
    · intro t ht
      cases t with
      | zero => exact C.1
      | succ t => exact (C.2 t).trans (H.2 t (Nat.lt_of_succ_lt_succ ht))

def bank (A : Matrix) : Store := fun e f a b d =>
  bundle 79 fun t => A e f t a b d

theorem bank_good {r : ℕ → ℕ} (h : Certified r k A) :
    Verified k A (bank A) :=
  fun e f ho a b d hp hm => bundled 79 _ fun t ht => (h e f ho t ht a b d hp hm).2

variable {u : Store}

theorem begin_row {v : Rows}
    (h : Flow.same (waveF q k g (startAt q u)) v = true) :
    advanceRows q k g u 1 = v := by
  rw [wave_f] at h
  rw [advanceRows]
  exact beq_iff_eq.mp h

theorem advance_row {w v : Rows} {n : ℕ}
    (h : advanceRows q k g u (n+1) = v)
    (hu : Flow.same (waveF q k g (waveR q g v)) w = true) :
    advanceRows q k g u (n+2) = w := by
  rw [wave_r,wave_f] at hu
  rw [advanceRows,h]
  exact beq_iff_eq.mp hu

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last

-- 2026-12-18, Kasimir. The 64 alternative leaves together contribute
-- at most 64 units before the final reduction by 2^6.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q : ℕ} [NeZero U] {e : Bool}

theorem point_bounds (w : World U q) :
    0 ≤ value U (info w) ∧ value U (info w) ≤ 1 := by
  change 0 ≤ score 1 w ∧ score 1 w ≤ 1
  refine ⟨?_,one_path w⟩
  rw [score,← charge_eq,pow_one]
  unfold mass
  exact umean_nonneg fun _ => by split <;> norm_num

theorem paid_limit_world (r : EndRule q e) (k : ℕ) (j : Fin 79) (w : World U q) :
    r.paidNow U k j (info w) ≤ 64 := by
  rw [EndRule.paidNow,← show (∑ _a : Leaves, (1:ℚ)) = 64 by
    rw [sum_const,card_univ,nsmul_eq_mul, mul_one]
    norm_num [Leaves]]
  refine sum_le_sum fun a _ => ?_
  have X := point_bounds w
  have Y : 0 ≤ value U (alter a (info w)) ∧ value U (alter a (info w)) ≤ 1 :=
    point_bounds (U:=U) (q:=q) (w.1,w.2.1,changeFace a w.2.2)
  unfold combine orient
  split_ifs
  all_goals first | exact X.2 | exact Y.2 | exact zero_le_one |
    exact (mul_le_of_le_one_left Y.1 X.2).trans Y.2

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Replay the masked opening reader with a
-- different end row, retaining all initial digit and row bounds.
namespace Pair54.Row.Live.Radix.Replay
open Flow Fold Stripe Finset ShrincsGolfCandidate.CodeW
open Paired.Line (World)
open Paired.Line.Late (EndRule)
open PairedRows (gather second_ok clear_masks)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q k : ℕ} [NeZero U] {e : Bool} (r : ∀ q, EndRule q e) {w : ℕ → Rows}

theorem cell_short (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hr : (r q).Invariant) (hk : k = 1 ∨ k = 2) (heads : Heads U k)
    (hw : finished r q k w) (j : Fin 79) :
    digits w U q k j.val ≤ 2^196 := by
  have B := (measured_column r hu lq hq hr hk heads hw j).1
  have C : (↑(digits w U q k j.val) : ℚ) ≤ 2^190 * 64 := by
    refine le_trans B (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_trans (umean_mono fun x => Paired.Line.Late.paid_limit_world (r q) k j x)
      (umean_const (Paired.Line.World U q) (64:ℚ)).le
  have D := C.trans (show (2:ℚ)^190 * 64 ≤ 2^196 by norm_num)
  exact_mod_cast D

theorem read_row (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hr : (r q).Invariant) (hk : k = 1 ∨ k = 2) (heads : Heads U k)
    (hw : finished r q k w) (grid : GridOk 79 (w 6)) (j : Fin 79) :
    digits w U q k j.val = get (PairedRows.gather q U k (w 6)) j.val := by
  have H : digits w U q k j.val =
      finalAt q 7 (weights U 0) (weights U 1) (weights U 2) (weights U 3)
        (w 6) (book k).first (second U k false) (second U k true) j.val :=
    clear_masks (n := min q 11) (fun i => normBin w U q k j.val (i+1))
      (cell_short r hu lq hq hr hk heads hw j)
  have x : weights U 0 + weights U 1 ≤ 4 := by
    rcases hu with rfl|rfl|rfl <;> decide
  have y : weights U 2 + weights U 3 ≤ 64 := by
    rcases hu with rfl|rfl|rfl <;> decide
  rw [H,PairedRows.gather,← read]
  exact (final_read grid j.isLt (second_ok U k false)
    (second_ok U k true) (checked k).first x y hq).symm

end
end Pair54.Row.Live.Radix.Replay

-- 2026-12-18, Kasimir. Reduce each last-leaf payment to two readings
-- of the same sweep with separate starting matrices and one integer check.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open Radix Flow
open ShrincsGolfCandidate.CodeW
open Paired.Line.Late (scope prob net units finalRule finalInvariant)
open Paired.Line.Late.Rear (answer certified_all)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q n d k : ℕ} [NeZero U] {g : Laws}

def runLate (q k : ℕ) (g : Laws) (r : ℕ → ℕ) :=
  advanceRows q k g (bank (answer r k))

def receipt (n d X Y : ℕ) := units n d (64 * Clip.err)
  (fun j => 64 * get X j.val) (fun j => 64 * get Y j.val)

theorem read_one (r : ℕ → ℕ) (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hk : k = 1 ∨ k = 2) (heads : Heads U k) (valid : Rules k g)
    {X : ℕ} (h : PairedRows.gather q U k (runLate q k g r 6) = X) :
    Replay.column U q k (runLate q k g r) = fun j => 64 * get X j.val := by
  have C := certified_all r k
  have W := Replay.completed C (finish_grid hq (bank_good C) valid)
  have G : GridOk 79 (runLate q k g r 6) := by
    rw [runLate,show 6=4+2 by rfl,advanceRows]
    exact packed_ok _ _ _ _
  funext j
  rw [← h]
  exact congrArg (fun x => 64*x) (Replay.read_row (fun i => finalRule i r)
    hu lq hq (finalInvariant q r) hk heads W G j)

theorem last_slot (r : ℕ → ℕ) (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    (one : Heads U 1) (two : Heads U 2) (valid : Rules 1 g ∧ Rules 2 g)
    {t : ℚ} (ht : 0 ≤ t) (hd : 0 < d) (hp : t ≤ (n:ℚ)/d)
    {X Y z : ℕ} (h : PairedRows.gather q U 1 (runLate q 1 g r 6) = X)
    (h' : PairedRows.gather q U 2 (runLate q 2 g r 6) = Y)
    (ok : z ≤ receipt n d X Y) :
    (z:ℚ)/2^196 ≤ PathClip.moment (scope U q false) prob (net t) := by
  refine Replay.final_bound hu lq hq one two (certified_all r 1) (certified_all r 2)
    (finish_grid hq (bank_good (certified_all r 1)) valid.1)
    (finish_grid hq (bank_good (certified_all r 2)) valid.2) ht hd hp ?_
  change z ≤ Replay.lateUnits U q n d (runLate q 1 g r) (runLate q 2 g r)
  rw [Replay.lateUnits,read_one r hu lq hq (.inl rfl) one valid.1 h,
    read_one r hu lq hq (.inr rfl) two valid.2 h']
  exact ok

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last

-- 2026-12-18, Kasimir. Pack the two fixed 10 by 10 by 8 arrays
-- in 9-bit fields and check them against the lookup used by HighPack.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live.High.Cache Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

def fastTable (m : Bool) : ℕ := if m then
  0x803a1a0b4491a474007c38190ac45184640076b557aa13f95858006e3115890371284c00632b92c7a2e0f8400055248f462250c83400439bcb84a1c09828002e12c7c32130681c0017098401a0a03810000000000000000000007c38190ac4518464007836180a441164540072b356a993b93848006a2f14888331083c005f2991c722a0d8300051228e45a210a824003f99ca8421807818002a10c6c2a0f0480c001307830120601800000000000000000000007635178a03f15458007233168983b13448006cb05528d359083c00642c1307c2d0d83000592690466240a824004b1f8cc4e1b07818003996c9036120480c00240dc541e09018000010060240c0300000000000000000000000006d309548e361244c00692e94486321043c0063abd2e7b2c8d830005b2790c6a240a8240050220e0541b0781800421b0a83c120480c00309246c240901800001e0ac3c120300000000d0481806000000000000000000000000000612a924762d0f440005d289146e290d4300057a5cfe63238a824004f218dc521b0781800441c0b03c120480c00361507824090180000278dc48120300000001807c24060000000000a0300c0000000000000000000000000000052230e85e240c434004e210d856200a42400489e4c24b1a8781800401a0a03a120480c003514874240901800002a0f048120300000001e89424060000000001204c0c00000000000070180000000000000000000000000000000401a0ac461b09428003c1809c3e170741800369548633118480c002e1106422090180000260d044120300000001e09024060000000001584c0c000000000000c01c00000000000000400000000000000000000000000000000002990c702e120641c00258ec60260e0440c00200c04a1b0881800001a89434100300000001586c2006000000000108440c000000000000b01800000000000000480000000000000000000000000000000000000000000000000001307c34160903410000f05c240e0501400000c8481a090280000000a0341004000000000080240800000000000060140000000000000038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else 0x8039d9ab04719868007634d729c3d14854006b2f546863211046005fa99186f2a0e43a0053a38e85d238c03000459c8bc4c1d09c26003515c903a160741a00250f464280f04c0e001388034140701c0000000000000000000000793657ea2401605a006f315568e361104600642bd2a782b0d8380058a60fc61230ac2c004ca00cc4f1c88822003e990a03e1606418002e124742c0f03c0c001e0bc481a08014000010064260d0380000000000000000000000007031d5a90371344e00662cd327c2d0e43a005b2750666220ac2c004fa18d84f1a0802000439b8a83d1385c1600359487c2c0d0380c00250dc501a0601000001808c300e0200000000c8481806000000000000000000000000000662cd327c3010c42005c27d0a68260bc2e0051224de521b0842000459c8b03b1305814003996880290c8340a002b8f854180601000001e0a4340c020000000130641c04000000000098300c000000000000000000000000000005aa71046b298e8380050a20dc571f8982400459c8b0411486016003a16c822a0c8340a002e10c5218060100000228b0300c0200000001706c18040000000000e03c08000000000000681800000000000000000000000000000004d204da5a230c42e00431b4b246190741a003815c86300e03c0c002c9005819060100000230b4320c0200000001986818040000000001003408000000000000901400000000000000380000000000000000000000000000000003c198ae481c09c22003214886341204c0e00270f05a1e0701400001e8ac380d020000000170701a040000000000f83408000000000000801000000000000000300000000000000000000000000000000000000000000000000002b1287e341406c1400210d856200a01c00001989c38110280000001386c20050000000000e0400a00000000000088140000000000000030000000000000000000000000000000000000000000000000000000000000000000000158943e190902800001086c2a0f0400000000c84c1a07000000000090300c00000000000060180000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def findAt (m : Bool) (x y z : ℕ) :=
  (fastTable m >>> (9*((x*10+y)*8+z))) % 512

def tableTest (m : Bool) := scan 10 fun x => scan 10 fun y => scan 8 fun z =>
  Nat.beq (findAt m x y z) (readAt (level m) x y z)

theorem frontTest : tableTest true = true := by decide +kernel
theorem rearTest : tableTest false = true := by decide +kernel

def quick (m : Bool) (x y z : ℕ) :=
  if x < 10 ∧ y < 10 ∧ z < 8 then findAt m x y z else readAt (level m) x y z

theorem quick_eq (m : Bool) (x y z : ℕ) : quick m x y z = readAt (level m) x y z := by
  rw [quick]
  split
  next h =>
    have H : tableTest m = true := by cases m; exact rearTest; exact frontTest
    unfold tableTest at H
    have X := scanned H h.1
    have Y := scanned X h.2.1
    have Z := scanned Y h.2.2
    exact Nat.eq_of_beq_eq_true Z
  next => rfl

def pick (m : Bool) (x y : Cube) (p d : ℕ) :=
  quick m
    (min (clipDigit x.1 p 0) (clipDigit y.1 (p ^^^ d) 0))
    (min (clipDigit x.2.1 p 1) (clipDigit y.2.1 (p ^^^ d) 1))
    (min (clipDigit x.2.2 p 2) (clipDigit y.2.2 (p ^^^ d) 2))

def rays (m : Bool) (x y : Cube) (d : ℕ) :=
  ((List.range 8).map fun p => pick m x y p d * limb p d).sum

theorem rays_eq (m : Bool) (x y : Cube) (d : ℕ) : rays m x y d = direct m x y d := by
  simp only [rays,direct,pick,cut,quick_eq]

def whole (e f d s t a b : ℕ) :=
  weightedSum (compactBook e s) fun x =>
    weightedSum (compactBook f t) fun y => rays false x y d ^ a * rays true x y d ^ b

theorem whole_eq (e f d s t a b : ℕ) :
    whole e f d s t a b = price (compressed e f d s t) a b := by
  simp only [whole,rays_eq,price,compressed,compress_ok,combineCosts_ok,combineCubes]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Project the masked ranks into numerals
-- before beginning each of the inner sums.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Pair54.Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def letter (p : Cube × ℕ) (f : Cube → ℕ) :=
  force p.1.1 fun a => force p.1.2.1 fun b => force p.1.2.2 fun c =>
    Nat.mul p.2 (f (a,b,c))

theorem letter_eq (p : Cube × ℕ) (f : Cube → ℕ) :
    letter p f = p.2 * f p.1 := by
  simp only [letter,Radix.force_eq] <;> rfl

def fastAdd (xs : List (Cube × ℕ)) (f : Cube → ℕ) :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ v => Nat.add (letter p f) v) xs

theorem fast_add (xs : List (Cube × ℕ)) (f : Cube → ℕ) :
    fastAdd xs f = weightedSum xs f := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change letter p f + fastAdd xs f = _
    rw [letter_eq,ih]
    simp [weightedSum]

def fused (e f d s t a b : ℕ) :=
  fastAdd (compactBook e s) fun x =>
    fastAdd (compactBook f t) fun y =>
      Nat.mul (Nat.pow (rays false x y d) a) (Nat.pow (rays true x y d) b)

theorem fused_eq (e f d s t a b : ℕ) :
    fused e f d s t a b = price (compressed e f d s t) a b := by
  rw [← whole_eq]
  simp only [fused,fast_add,whole] <;> rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Only the two children nearest each target
-- can distinguish the last coordinate. Share the other prefix counts.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live.High.Cache.Paired
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000

def retain (c v : ℕ) := if v = c then c else 0

theorem clip_rule (x p j : ℕ) :
    clipDigit x p j =
      if agr 3 j 0 p then if agr 3 (j+1) 0 p then x else retain (cap3 j) x
      else cap3 j := by
  unfold clipDigit retain
  split_ifs <;> omega

section
variable (lookup : Bool → ℕ → ℕ → ℕ → ℕ)
def picked (m : Bool) (x y : Cube) (p d : ℕ) :=
  lookup m
    (min (clipDigit x.1 p 0) (clipDigit y.1 (p ^^^ d) 0))
    (min (clipDigit x.2.1 p 1) (clipDigit y.2.1 (p ^^^ d) 1))
    (min (clipDigit x.2.2 p 2) (clipDigit y.2.2 (p ^^^ d) 2))

def beams (m : Bool) (x y : Cube) (d : ℕ) :=
  ((List.range 8).map fun p => picked lookup m x y p d * limb p d).sum

def leading (m : Bool) (x y : Cube) :=
  lookup m (min (retain 9 x.1) (retain 9 y.1)) 9 7

def atOne (m : Bool) (x y : Cube) :=
  let a := min x.1 y.1
  let b := min x.2.1 y.2.1
  let t := min (retain 9 x.2.1) (retain 9 y.2.1)
  lookup m a b (min x.2.2 (retain 7 y.2.2)) * (2^88) +
  lookup m a b (min (retain 7 x.2.2) y.2.2) * (2^616) +
  2 * lookup m a t 7 + 4 * leading lookup m x y

def atTwo (m : Bool) (x y : Cube) :=
  let a := min x.1 y.1
  let b := min x.2.1 (retain 9 y.2.1)
  let c := min (retain 9 x.2.1) y.2.1
  lookup m a b (min x.2.2 7) * (2^88) +
  lookup m a b (min (retain 7 x.2.2) 7) +
  lookup m a c (min 7 y.2.2) * (2^616) +
  lookup m a c (min 7 (retain 7 y.2.2)) + 4 * leading lookup m x y

theorem single_sum (a b c d : ℕ) :
    a+b+2*c+4*d = a+(b+(c*1+(c*1+(d*1+(d*1+(d*1+(d*1+0))))))) := by omega

theorem double_sum (a b c d e : ℕ) :
    a+b+c+d+4*e = a+(b*1+(c+(d*1+(e*1+(e*1+(e*1+(e*1+0))))))) := by omega

theorem limbs1 :
    limb 0 1 = 2^88 ∧
    limb 1 1 = 2^616 ∧
    limb 2 1 = 1 ∧
    limb 3 1 = 1 ∧
    limb 4 1 = 1 ∧
    limb 5 1 = 1 ∧
    limb 6 1 = 1 ∧
    limb 7 1 = 1 := by decide +kernel

theorem limbs2 :
    limb 0 2 = 2^88 ∧
    limb 1 2 = 1 ∧
    limb 2 2 = 2^616 ∧
    limb 3 2 = 1 ∧
    limb 4 2 = 1 ∧
    limb 5 2 = 1 ∧
    limb 6 2 = 1 ∧
    limb 7 2 = 1 := by decide +kernel

theorem clip00 (x : ℕ) : clipDigit x 0 0 = x := by rw [clip_rule] <;> rfl
theorem clip01 (x : ℕ) : clipDigit x 0 1 = x := by rw [clip_rule] <;> rfl
theorem clip02 (x : ℕ) : clipDigit x 0 2 = x := by rw [clip_rule] <;> rfl
theorem clip10 (x : ℕ) : clipDigit x 1 0 = x := by rw [clip_rule] <;> rfl
theorem clip11 (x : ℕ) : clipDigit x 1 1 = x := by rw [clip_rule] <;> rfl
theorem clip12 (x : ℕ) : clipDigit x 1 2 = retain 7 x := by rw [clip_rule] <;> rfl
theorem clip20 (x : ℕ) : clipDigit x 2 0 = x := by rw [clip_rule] <;> rfl
theorem clip21 (x : ℕ) : clipDigit x 2 1 = retain 9 x := by rw [clip_rule] <;> rfl
theorem clip22 (x : ℕ) : clipDigit x 2 2 = 7 := by rw [clip_rule] <;> rfl
theorem clip30 (x : ℕ) : clipDigit x 3 0 = x := by rw [clip_rule] <;> rfl
theorem clip31 (x : ℕ) : clipDigit x 3 1 = retain 9 x := by rw [clip_rule] <;> rfl
theorem clip32 (x : ℕ) : clipDigit x 3 2 = 7 := by rw [clip_rule] <;> rfl
theorem clip40 (x : ℕ) : clipDigit x 4 0 = retain 9 x := by rw [clip_rule] <;> rfl
theorem clip41 (x : ℕ) : clipDigit x 4 1 = 9 := by rw [clip_rule] <;> rfl
theorem clip42 (x : ℕ) : clipDigit x 4 2 = 7 := by rw [clip_rule] <;> rfl
theorem clip50 (x : ℕ) : clipDigit x 5 0 = retain 9 x := by rw [clip_rule] <;> rfl
theorem clip51 (x : ℕ) : clipDigit x 5 1 = 9 := by rw [clip_rule] <;> rfl
theorem clip52 (x : ℕ) : clipDigit x 5 2 = 7 := by rw [clip_rule] <;> rfl
theorem clip60 (x : ℕ) : clipDigit x 6 0 = retain 9 x := by rw [clip_rule] <;> rfl
theorem clip61 (x : ℕ) : clipDigit x 6 1 = 9 := by rw [clip_rule] <;> rfl
theorem clip62 (x : ℕ) : clipDigit x 6 2 = 7 := by rw [clip_rule] <;> rfl
theorem clip70 (x : ℕ) : clipDigit x 7 0 = retain 9 x := by rw [clip_rule] <;> rfl
theorem clip71 (x : ℕ) : clipDigit x 7 1 = 9 := by rw [clip_rule] <;> rfl
theorem clip72 (x : ℕ) : clipDigit x 7 2 = 7 := by rw [clip_rule] <;> rfl


end
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Only the two children nearest each target
-- can distinguish the last coordinate. Share the other prefix counts.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live.High.Cache.Paired
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000

theorem eval_one_free (L M : ℕ) (z : ℕ → ℕ)
    (H : z 0 = L ∧ z 1 = M ∧ z 2 = 1 ∧ z 3 = 1 ∧ z 4 = 1 ∧ z 5 = 1 ∧ z 6 = 1 ∧ z 7 = 1)
    (a b c d : ℕ) (g : ℕ → ℕ)
    (e0 : g 0 = a) (e1 : g 1 = b) (e2 : g 2 = c) (e3 : g 3 = c)
    (e4 : g 4 = d) (e5 : g 5 = d) (e6 : g 6 = d) (e7 : g 7 = d) :
    a * (L) + b * (M) + 2*c + 4*d =
      ((List.range 8).map fun p => g p * z p).sum := by
  rw [single_sum]
  simp only [show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,e0,e1,e2,e3,e4,e5,e6,e7,
    H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1, H.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2]

theorem eval_one (a b c d : ℕ) (g : ℕ → ℕ)
    (e0 : g 0 = a) (e1 : g 1 = b) (e2 : g 2 = c) (e3 : g 3 = c)
    (e4 : g 4 = d) (e5 : g 5 = d) (e6 : g 6 = d) (e7 : g 7 = d) :
    a * (2^88) + b * (2^616) + 2*c + 4*d =
      ((List.range 8).map fun p => g p * limb p 1).sum := by
  exact eval_one_free _ _ (fun p => limb p 1) limbs1 a b c d g e0 e1 e2 e3 e4 e5 e6 e7

theorem eval_two_free (L M : ℕ) (z : ℕ → ℕ)
    (H : z 0 = L ∧ z 1 = 1 ∧ z 2 = M ∧ z 3 = 1 ∧ z 4 = 1 ∧ z 5 = 1 ∧ z 6 = 1 ∧ z 7 = 1)
    (a b c d e : ℕ) (g : ℕ → ℕ)
    (e0 : g 0 = a) (e1 : g 1 = b) (e2 : g 2 = c) (e3 : g 3 = d)
    (e4 : g 4 = e) (e5 : g 5 = e) (e6 : g 6 = e) (e7 : g 7 = e) :
    a * (L) + b + c * (M) + d + 4*e =
      ((List.range 8).map fun p => g p * z p).sum := by
  rw [double_sum]
  simp only [show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,e0,e1,e2,e3,e4,e5,e6,e7,
    H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1, H.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2]
theorem eval_two (a b c d e : ℕ) (g : ℕ → ℕ)
    (e0 : g 0 = a) (e1 : g 1 = b) (e2 : g 2 = c) (e3 : g 3 = d)
    (e4 : g 4 = e) (e5 : g 5 = e) (e6 : g 6 = e) (e7 : g 7 = e) :
    a * (2^88) + b + c * (2^616) + d + 4*e =
      ((List.range 8).map fun p => g p * limb p 2).sum := by
  exact eval_two_free _ _ (fun p => limb p 2) limbs2 a b c d e g e0 e1 e2 e3 e4 e5 e6 e7


end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Only the two children nearest each target
-- can distinguish the last coordinate. Share the other prefix counts.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live.High.Cache.Paired
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000

section
variable (lookup : Bool → ℕ → ℕ → ℕ → ℕ)
theorem one_ray (m : Bool) (x y : Cube) : atOne lookup m x y = beams lookup m x y 1 := by
  unfold atOne beams leading
  apply eval_one _ _ _ _ (fun p => picked lookup m x y p 1)
  all_goals simp only [picked,
    show (0:ℕ) ^^^ 1 = 1 by decide, show (1:ℕ) ^^^ 1 = 0 by decide, show (2:ℕ) ^^^ 1 = 3 by decide, show (3:ℕ) ^^^ 1 = 2 by decide, show (4:ℕ) ^^^ 1 = 5 by decide, show (5:ℕ) ^^^ 1 = 4 by decide, show (6:ℕ) ^^^ 1 = 7 by decide, show (7:ℕ) ^^^ 1 = 6 by decide,
    clip00,clip01,clip02,clip10,clip11,clip12,clip20,clip21,clip22,clip30,clip31,clip32,clip40,clip41,clip42,clip50,clip51,clip52,clip60,clip61,clip62,clip70,clip71,clip72,
    show min (7:ℕ) 7 = 7 by decide,show min (9:ℕ) 9 = 9 by decide]

theorem two_ray (m : Bool) (x y : Cube) : atTwo lookup m x y = beams lookup m x y 2 := by
  unfold atTwo beams leading
  apply eval_two _ _ _ _ _ (fun p => picked lookup m x y p 2)
  all_goals simp only [picked,
    show (0:ℕ) ^^^ 2 = 2 by decide, show (1:ℕ) ^^^ 2 = 3 by decide, show (2:ℕ) ^^^ 2 = 0 by decide, show (3:ℕ) ^^^ 2 = 1 by decide, show (4:ℕ) ^^^ 2 = 6 by decide, show (5:ℕ) ^^^ 2 = 7 by decide, show (6:ℕ) ^^^ 2 = 4 by decide, show (7:ℕ) ^^^ 2 = 5 by decide,
    clip00,clip01,clip02,clip10,clip11,clip12,clip20,clip21,clip22,clip30,clip31,clip32,clip40,clip41,clip42,clip50,clip51,clip52,clip60,clip61,clip62,clip70,clip71,clip72,
    show min (7:ℕ) 7 = 7 by decide,show min (9:ℕ) 9 = 9 by decide]

end

def sharp (d : ℕ) := if d = 1 then atOne quick else atTwo quick

theorem beams_eq (m : Bool) (x y : Cube) (d : ℕ) : beams quick m x y d = direct m x y d :=
  rays_eq m x y d

def clipped (e f d s t a b : ℕ) :=
  weightedSum (compactBook e s) fun x =>
    weightedSum (compactBook f t) fun y => sharp d false x y ^ a * sharp d true x y ^ b

theorem clipped_eq (e f d s t a b : ℕ) (h : d = 1 ∨ d = 2) :
    clipped e f d s t a b = priceMask e f d s t a b := by
  rcases h with rfl|rfl <;>
    simp [clipped,sharp,priceMask,one_ray,two_ray,beams_eq,price,compressed,compress_ok,
      combineCosts_ok,combineCubes]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. The alternate highest-bit case has one
-- leading threshold per arm and six distinct readouts.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live.High.Cache.Paired
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000


theorem limbs4 :
    limb 0 4 = 2^88 ∧ limb 1 4 = 1 ∧ limb 2 4 = 1 ∧ limb 3 4 = 1 ∧
    limb 4 4 = 2^616 ∧ limb 5 4 = 1 ∧ limb 6 4 = 1 ∧ limb 7 4 = 1 := by decide +kernel

theorem eval_four_free (L M : ℕ) (z : ℕ → ℕ)
    (H : z 0 = L ∧ z 1 = 1 ∧ z 2 = 1 ∧ z 3 = 1 ∧ z 4 = M ∧ z 5 = 1 ∧ z 6 = 1 ∧ z 7 = 1)
    (a b c d e f : ℕ) (g : ℕ → ℕ)
    (e0 : g 0 = a) (e1 : g 1 = b) (e2 : g 2 = c) (e3 : g 3 = c)
    (e4 : g 4 = d) (e5 : g 5 = e) (e6 : g 6 = f) (e7 : g 7 = f) :
    a * L + b + 2*c + (d * M + e + 2*f) =
      ((List.range 8).map fun p => g p * z p).sum := by
  simp only [show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,e0,e1,e2,e3,e4,e5,e6,e7,
    H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1, H.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2]
  ring

def atFour (lookup : Bool → ℕ → ℕ → ℕ → ℕ) (m : Bool) (x y : Cube) :=
  let a := min x.1 (retain 9 y.1)
  let b := min (retain 9 x.1) y.1
  let c := min x.2.1 9
  let d := min 9 y.2.1
  lookup m a c (min x.2.2 7) * (2^88) +
  lookup m a c (min (retain 7 x.2.2) 7) +
  2 * lookup m a (min (retain 9 x.2.1) 9) 7 +
  (lookup m b d (min 7 y.2.2) * (2^616) +
  lookup m b d (min 7 (retain 7 y.2.2)) +
  2 * lookup m b (min 9 (retain 9 y.2.1)) 7)

theorem four_ray (lookup : Bool → ℕ → ℕ → ℕ → ℕ) (m : Bool) (x y : Cube) :
    atFour lookup m x y = beams lookup m x y 4 := by
  unfold atFour beams
  apply eval_four_free _ _ (fun p => limb p 4) limbs4 _ _ _ _ _ _ (fun p => picked lookup m x y p 4)
  all_goals simp only [picked,
    show (0:ℕ) ^^^ 4 = 4 by decide, show (1:ℕ) ^^^ 4 = 5 by decide, show (2:ℕ) ^^^ 4 = 6 by decide, show (3:ℕ) ^^^ 4 = 7 by decide, show (4:ℕ) ^^^ 4 = 0 by decide, show (5:ℕ) ^^^ 4 = 1 by decide, show (6:ℕ) ^^^ 4 = 2 by decide, show (7:ℕ) ^^^ 4 = 3 by decide,
    clip00,clip01,clip02,clip10,clip11,clip12,clip20,clip21,clip22,clip30,clip31,clip32,clip40,clip41,clip42,clip50,clip51,clip52,clip60,clip61,clip62,clip70,clip71,clip72,
    show min (7:ℕ) 7 = 7 by decide,show min (9:ℕ) 9 = 9 by decide]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Check all mixed powers of one pair of
-- readouts with a single power of a polynomial in a wide radix.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def sites := (range 7) ×ˢ (range 7)
def cellIndex (j : ℕ × ℕ) := j.2 + 7*j.1
def multi (j : ℕ × ℕ) := Nat.choose 6 j.1 * Nat.choose (6-j.1) j.2
def powers (R x y : ℕ) := (R^7*y + (R*x+1))^6

theorem powers_eq (R x y : ℕ) :
    powers R x y = ∑ j ∈ sites,
      R^(cellIndex j) * (multi j * (x^j.2 * y^j.1)) := by
  rw [powers,add_pow,sites,sum_product]
  refine sum_congr rfl fun b hb => ?_
  have hb' : b < 7 := mem_range.mp hb
  rw [add_pow,mul_sum,sum_mul]
  refine Eq.trans ?_ (sum_subset (range_mono (show 6-b+1 ≤ 7 by omega)) ?_)
  · refine sum_congr rfl fun a _ => ?_
    simp only [multi,cellIndex,Nat.cast_id,one_pow,pow_add,pow_mul,mul_pow]
    ring
  · intro a _ ha
    have H : 6-b < a := by rw [mem_range] at ha; omega
    simp [multi,Nat.choose_eq_zero_of_lt H]

def concentrate (R : ℕ) (xs : Mix) :=
  weightedSum xs (fun x => powers R x.1 x.2)

theorem concentrate_eq (R : ℕ) (xs : Mix) :
    concentrate R xs = ∑ j ∈ sites, R^(cellIndex j) * (multi j * price xs j.2 j.1) := by
  induction xs with
  | nil => simp [concentrate,price,weightedSum]
  | cons p xs ih =>
    simp only [concentrate,price,weightedSum,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,powers_eq,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Extract any power up to six from one packed
-- integer. Its value at one is a sufficient no-carry bound.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem index_one {i j : ℕ × ℕ} (hi : i ∈ sites) (hj : j ∈ sites)
    (e : cellIndex i = cellIndex j) : i = j := by
  simp only [sites,mem_product,mem_range] at hi hj
  rw [cellIndex,cellIndex] at e
  apply Prod.ext <;> omega

theorem evaluate_all {xs : Mix} {w a b : ℕ}
    (h : concentrate 1 xs < 2^w) (hm : a+b ≤ 6) :
    End.field w (concentrate (2^w) xs) (a+7*b) / multi (b,a) = price xs a b := by
  rw [concentrate_eq] at h ⊢
  simp only [one_pow,one_mul] at h
  have B : (b,a) ∈ sites := by simp only [sites,mem_product,mem_range];omega
  have M : 0 < multi (b,a) :=
    Nat.mul_pos (Nat.choose_pos (show b ≤ 6 by omega)) (Nat.choose_pos (show a ≤ 6-b by omega))
  rw [End.field_sum sites w cellIndex (fun j => multi j * price xs j.2 j.1) h (a+7*b)]
  rw [sum_eq_single_of_mem (b,a) B]
  · rw [if_pos (show cellIndex (b,a) = a+7*b by rfl)]
    exact Nat.mul_div_cancel_left _ M
  · intro j hj ne
    exact if_neg fun e => ne (index_one hj B e)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Bound the total of all mixed coefficients
-- by their positive mass with the radix set to one.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

theorem token_high {l : Fin 8} (h : l ≠ 0) (v : Guest true) :
    token 0 l v ≤ (2^88)^7 := by
  apply Nat.pow_le_pow_right (by decide)
  rw [lane]
  by_cases h0 : v.1 = 0
  · simp [h0,Ne.symm h]
  · rw [if_neg h0]
    by_cases hl : v.1 = l
    · rw [if_pos hl]
    · rw [if_neg hl]; decide

theorem price_high (m : Bool) (h : Job) {l : Fin 8} (hl : l ≠ 0)
    (s t : Finset ℕ) (u v : Fin 256) :
    ownerPrice m h 0 l s t u v ≤ 2048*(2^88)^7 := by
  rw [ownerPrice]
  refine le_trans (b := ∑ _w : Owner true, (2^88:ℕ)^7) (sum_le_sum fun w _ => ?_) ?_
  · split
    · exact token_high hl _
    · exact Nat.zero_le _
  · rw [sum_const,card_univ,smul_eq_mul]
    exact le_of_eq (congrArg (fun x => x * (2^88:ℕ)^7)
      (show Fintype.card (Owner true) = 2048 by simp [Owner,Guest]))

theorem room_high {l : Fin 8} (hl : l ≠ 0) {h : Job} {s t : ℕ}
    (hs : ValidMask (depths s) h.1) (ht : ValidMask (depths t) h.2) :
    concentrate 1 (compressed h.1 h.2 l.val s t) < 2^3840 := by
  simp only [concentrate,compressed,compress_ok,combineCosts_ok,compact_eq,
    combineCubes,direct_eq _ _ hs ht]
  let M := (2048*(2^88:ℕ)^7 + (2048*(2^88)^7+1))^6
  refine lt_of_le_of_lt (b := ∑ _u : Fin 256, ∑ _v : Fin 256, M) ?_ ?_
  · apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    rw [powers,one_pow,one_mul,one_mul]
    exact Nat.pow_le_pow_left (Nat.add_le_add (price_high _ h hl _ _ u v)
      (Nat.add_le_add_right (price_high _ h hl _ _ u v) 1)) _
  · simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    unfold M
    decide

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. One evaluation in base 2^3840 answers all
-- 27 nonconstant mixed moments of total degree at most six.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def mixed (e f d s t : ℕ) :=
  fastAdd (compactBook e s) fun x =>
    fastAdd (compactBook f t) fun y =>
      powers (2^3840) (rays false x y d) (rays true x y d)

def inspectPower (z a b : ℕ) := End.field 3840 z (a+7*b) / multi (b,a)

theorem mixed_eq (e f d s t : ℕ) : mixed e f d s t =
    concentrate (2^3840) (compressed e f d s t) := by
  simp only [mixed,fast_add,rays_eq,concentrate,compressed,compress_ok,
    combineCosts_ok,combineCubes]

theorem inspect_eq {l : Fin 8} (hl : l ≠ 0) {h : Job} {s t a b : ℕ}
    (hs : ValidMask (depths s) h.1) (ht : ValidMask (depths t) h.2) (hm : a+b ≤ 6) :
    inspectPower (mixed h.1 h.2 l.val s t) a b =
      price (compressed h.1 h.2 l.val s t) a b := by
  rw [inspectPower,mixed_eq]
  exact evaluate_all (room_high hl hs ht) hm

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Suppress repeated branch tests in the
-- bivariate calculation by specializing the two shared-prefix cases.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def burst (e f d s t : ℕ) :=
  fastAdd (compactBook e s) fun x =>
    fastAdd (compactBook f t) fun y =>
      powers (2^3840) (sharp d false x y) (sharp d true x y)

theorem burst_eq (e f d s t : ℕ) (h : d = 1 ∨ d = 2) :
    burst e f d s t = mixed e f d s t := by
  rcases h with rfl|rfl <;>
    simp [burst,mixed,sharp,one_ray,two_ray,beams_eq,rays_eq]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. The same coefficient lookup now supplies
-- every legal label separation, including the separable case.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

theorem price_from_mixed {l : Fin 8} (hl : l ≠ 0) {h : Job} {s t a b : ℕ}
    (hs : ValidMask (depths s) h.1) (ht : ValidMask (depths t) h.2) (hm : a+b ≤ 6) :
    inspectPower (mixed h.1 h.2 l.val s t) a b = priceMask h.1 h.2 l.val s t a b := by
  rw [inspect_eq hl hs ht hm,priceMask]
  split
  next he =>
    have H : l = 4 := Fin.ext he
    subst l
    exact (price_ok _ hs ht a b).trans (blend4 hs ht a b).symm
  next => rfl

abbrev MixedBank := Job → ℕ → ℕ → ℕ → ℕ

def allMixed : MixedBank := fun h l s t => mixed h.1 h.2 l s t

def readMasks (C : MixedBank) (h : Job) (l a b d : ℕ) :=
  Int.toNat (∑ s ∈ encoded h.1, (-1:ℤ)^(depths s).card *
    ∑ t ∈ encoded h.2, (-1:ℤ)^(depths t).card *
      ↑(inspectPower (C h l s t) a b * summary l d (depths s) (depths t)))

theorem read_masks {h : Job} (H : GoodJob h) {l : Fin 8} (hl : l ≠ 0)
    {a b : ℕ} (hm : a+b ≤ 6) (d : ℕ) :
    readMasks allMixed h l.val a b d = tallyMasks h l.val a b d := by
  rw [readMasks,tallyMasks]
  apply congrArg Int.toNat
  refine sum_congr rfl fun s hs => ?_
  apply congrArg (_ * ·)
  refine sum_congr rfl fun t ht => ?_
  rw [allMixed,price_from_mixed hl (encoded_ok H.1 hs) (encoded_ok H.2 ht) hm]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Evaluate the joint and first prices once
-- per job and then read their hit counts without repeating a mask scan.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def massAt (g : ℕ → ℕ) (k t x y : ℕ) :=
  ∑ m ∈ range 7, ∑ n ∈ range 7,
    (End.field 88 (if n < m then x else y) (m+7*n)) * valueAt g k t m n

def banked (C : MixedBank) (g : ℕ → ℕ) (k e f t l a b d : ℕ) :=
  if k = 1 then
    force (readMasks C (0,e) l a b d) fun x =>
    force (readMasks C (e,0) l a b d) fun y => massAt g k t x y
  else force (readMasks C (e,f) l a b d) fun z => massAt g k t z z

theorem banked_eq (g : ℕ → ℕ) (k e f t : ℕ) {l : Fin 8} (hl : l ≠ 0)
    {a b d : ℕ} (hm : a+b ≤ 6) (he : e = 8 ∨ e = 9)
    (hf : k ≠ 1 → f = 8 ∨ f = 9) :
    banked allMixed g k e f t l.val a b d = subtotalAt g k e f t l.val a b d := by
  rw [banked]
  split
  next hk =>
    have H : GoodJob (0,e) := by simp [GoodJob,he]
    have K : GoodJob (e,0) := by simp [GoodJob,he]
    rw [Radix.force_eq,Radix.force_eq,read_masks H hl hm,read_masks K hl hm]
    rw [subtotalAt,massAt]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    by_cases hn : n < m <;> simp only [job,if_pos hk,hn,if_true,if_false]
  next hk =>
    have H : GoodJob (e,f) := by simp [GoodJob,he,hf hk]
    rw [Radix.force_eq,read_masks H hl hm]
    simp only [subtotalAt,job,if_neg hk,massAt,ite_self]

def commonAnswer (C : MixedBank) (g : ℕ → ℕ) (k : ℕ) : Matrix := fun e f t a b d =>
  let v (l) := banked C g k (opposite e) (opposite f) t l a b d
  2^190 * (v 1 + 2*v 2 + 4*v 4) / fullDen a b d

theorem certified_common (g : ℕ → ℕ) (k : ℕ) :
    Certified g k (commonAnswer allMixed g k) := by
  intro e f ho t ht a b d h hm
  have he : opposite e = 8 ∨ opposite e = 9 := by
    rcases ho.1 with h|h <;> rw [h] <;> decide
  have hf : k ≠ 1 → opposite f = 8 ∨ opposite f = 9 := by
    intro hk
    have H := ho.2
    rw [if_neg hk] at H
    rcases H with h|h <;> rw [h] <;> decide
  have E (l : Fin 8) (hl : l ≠ 0) := banked_eq g k _ _ t (d:=d) hl (show a+b ≤ 6 by omega) he hf
  have D : commonAnswer allMixed g k e f t a b d = answer g k e f t a b d := by
    let v := fun l => banked allMixed g k (opposite e) (opposite f) t l a b d
    let w := fun l => subtotalAt g k (opposite e) (opposite f) t l a b d
    change 2^190 * (v 1 + 2*v 2 + 4*v 4) / fullDen a b d =
      2^190 * (w 1 + 2*w 2 + 4*w 4) / fullDen a b d
    rw [show v 1 = w 1 from E 1 (by decide),show v 2 = w 2 from E 2 (by decide),
      show v 4 = w 4 from E 4 (by decide)]
  rw [D]
  exact certified_all g k e f ho t ht a b d h hm

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. The last-leaf score only emits five positions.
-- Test membership before the masked-rank lookup and skip the other 74.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def tagScore : ℕ → ℕ
  | 0 => 0
  | 1 => 22
  | 2 => 9
  | 3 => 6
  | 4 => 4
  | _ => 3

def carries (i : ℕ) := i == 3 || i == 4 || i == 6 || i == 9 || i == 22

theorem paid_score {j : ℕ} (hj : 0 < j) : carries (tagScore j) = true := by
  match j with
  | 0 => omega
  | 1 | 2 | 3 | 4 | _+5 => rfl

theorem outside_five {t : ℕ} (ht : carries t ≠ true) (k x y : ℕ) :
    massAt tagScore k t x y = 0 := by
  have E (m n : ℕ) : valueAt tagScore k t m n = 0 := by
    rw [valueAt]
    split
    next h =>
      have F := paid_score (show 0 < max m n from lt_of_lt_of_le h.1 (le_max_left _ _))
      rw [h.2.2] at F
      exact (ht F).elim
    next => rfl
  simp only [massAt,E,mul_zero,sum_const_zero]

theorem zero_banked {t : ℕ} (ht : carries t ≠ true) (C : MixedBank) (k e f l a b d : ℕ) :
    banked C tagScore k e f t l a b d = 0 := by
  simp only [banked,Radix.force_eq,outside_five ht,ite_self]

def sparse (C : MixedBank) (k : ℕ) : Matrix := fun e f t a b d =>
  if carries t then commonAnswer C tagScore k e f t a b d else 0

theorem sparse_eq (C : MixedBank) (k : ℕ) :
    sparse C k = commonAnswer C tagScore k := by
  funext e f t a b d
  rw [sparse]
  split
  next => rfl
  next h => simp only [commonAnswer,zero_banked h,mul_zero,add_zero,Nat.zero_div]

theorem sparse_cert (k : ℕ) : Certified tagScore k (sparse allMixed k) := by
  rw [sparse_eq]
  exact certified_common _ _

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Apply the same two-column inequality
-- directly to the sparse terminal matrix.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open Radix Flow
open ShrincsGolfCandidate.CodeW
open Paired.Line.Late (scope prob net units finalRule finalInvariant)
open Paired.Line.Late.Rear (tagScore sparse sparse_cert allMixed)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q n d k : ℕ} [NeZero U] {g : Laws}

def runTable (q k : ℕ) (g : Laws) :=
  advanceRows q k g (bank (sparse allMixed k))

theorem final_readout (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hk : k = 1 ∨ k = 2) (heads : Heads U k) (valid : Rules k g)
    {X : ℕ} (h : PairedRows.gather q U k (runTable q k g 6) = X) :
    Replay.column U q k (runTable q k g) = fun j => 64 * get X j.val := by
  have C := sparse_cert k
  have W := Replay.completed C (finish_grid hq (bank_good C) valid)
  have G : GridOk 79 (runTable q k g 6) := by
    rw [runTable,show 6=4+2 by rfl,advanceRows]
    exact packed_ok _ _ _ _
  funext j
  rw [← h]
  exact congrArg (fun x => 64*x) (Replay.read_row (fun i => finalRule i tagScore)
    hu lq hq (finalInvariant q tagScore) hk heads W G j)
theorem final_slot (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    (one : Heads U 1) (two : Heads U 2) (valid : Rules 1 g ∧ Rules 2 g)
    {t : ℚ} (ht : 0 ≤ t) (hd : 0 < d) (hp : t ≤ (n:ℚ)/d)
    {X Y z : ℕ} (h : PairedRows.gather q U 1 (runTable q 1 g 6) = X)
    (h' : PairedRows.gather q U 2 (runTable q 2 g 6) = Y)
    (ok : z ≤ receipt n d X Y) :
    (z:ℚ)/2^196 ≤ PathClip.moment (scope U q false) prob (net t) := by
  refine Replay.final_bound hu lq hq one two (sparse_cert 1) (sparse_cert 2)
    (finish_grid hq (bank_good (sparse_cert 1)) valid.1)
    (finish_grid hq (bank_good (sparse_cert 2)) valid.2) ht hd hp ?_
  change z ≤ Replay.lateUnits U q n d (runTable q 1 g) (runTable q 2 g)
  rw [Replay.lateUnits,final_readout hu lq hq (.inl rfl) one valid.1 h,
    final_readout hu lq hq (.inr rfl) two valid.2 h']
  exact ok

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last

-- 2026-12-18, Kasimir. Dispatch all three paired price computations
-- through their reduced coordinate sets while retaining the general formula.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def distant (e f s t : ℕ) :=
  fastAdd (compactBook e s) fun x =>
    fastAdd (compactBook f t) fun y =>
      powers (2^3840) (atFour quick false x y) (atFour quick true x y)

theorem distant_eq (e f s t : ℕ) :
    distant e f s t = mixed e f 4 s t := by
  simp only [distant,mixed,four_ray,beams_eq,rays_eq]

def atlas : MixedBank := fun h l s t =>
  if l = 4 then distant h.1 h.2 s t
  else if l = 1 ∨ l = 2 then burst h.1 h.2 l s t
  else mixed h.1 h.2 l s t

theorem atlas_eq : atlas = allMixed := by
  funext h l s t
  rw [atlas,allMixed]
  split
  next h => subst l; exact distant_eq _ _ _ _
  next =>
    split
    next H => exact burst_eq _ _ _ _ _ H
    next => rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. For the split at leaf four the two owner
-- rows depend on disjoint labels. Expand the packed sixth power once
-- and evaluate seven shared one-dimensional sums per side.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

theorem sixth_sum {A B : Type} [Fintype A] [Fintype B] (f : A → ℕ) (g : B → ℕ) :
    (∑ u, ∑ v, (f u + g v)^6) =
      ∑ i ∈ range 7, Nat.choose 6 i * (∑ u, f u ^ i) * (∑ v, g v ^ (6-i)) := by
  simp only [add_pow,Nat.cast_id]
  rw [show (6:ℕ)+1 = 7 by rfl]
  conv_lhs =>
    enter [2,u]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc (Nat.choose 6 i), sum_mul, mul_sum]
  apply sum_congr rfl
  intro u _
  rw [← mul_assoc,mul_sum]
  apply sum_congr rfl
  intro v _
  ring

def armValue (R : ℕ) (d t : ℕ) (x : Cube) :=
  R^7 * wingAt true x t d + R * wingAt false x t d + (if d = 0 then 1 else 0)

def armSum (R : ℕ) (e s t d n : ℕ) :=
  fastAdd (compactBook e s) (fun x => armValue R d t x ^ n)

def joinedArms (R e f s t : ℕ) :=
  ∑ i ∈ range 7, Nat.choose 6 i * armSum R e s t 0 i * armSum R f t s 4 (6-i)

theorem arm_shift (R a b c d : ℕ) :
    powers R (a+b) (c+d) = ((R^7*c + R*a + 1) + (R^7*d + R*b + 0))^6 := by
  rw [powers]
  congr 1
  ring

theorem joined_eq (R : ℕ) {h : Job} {s t : ℕ} (hs : ValidMask (depths s) h.1)
    (ht : ValidMask (depths t) h.2) :
    joinedArms R h.1 h.2 s t = concentrate R (compressed h.1 h.2 4 s t) := by
  simp only [joinedArms,armSum,fast_add,compact_eq,concentrate,compressed,compress_ok,
    combineCosts_ok,combineCubes,direct4 _ hs ht,arm_shift]
  simp only [armValue,if_true,if_false,show (4:ℕ) ≠ 0 by decide]
  symm
  exact sixth_sum (fun u => armValue R 0 t (cube s (targetDigit h.1 u)))
    (fun v => armValue R 4 s (cube t (targetDigit h.2 v)))

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Dispatch the separated sums through the
-- checked count lookup, retaining only the opposite side's root bit.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def armLookup (m : Bool) (x : Cube) (r : Bool) (d : ℕ) :=
  ∑ p ∈ range 4, pick m x (if r then 0 else 9,0,0) p 4 * limb (d+p) 4

def armPrice (R e s d n : ℕ) (r : Bool) :=
  fastAdd (compactBook e s) (fun x =>
    (R^7*armLookup true x r d + R*armLookup false x r d + (if d = 0 then 1 else 0))^n)

def pairPrice (R e f s t : ℕ) :=
  ∑ i ∈ range 7, Nat.choose 6 i * armPrice R e s 0 i (t.testBit 0) *
    armPrice R f t 4 (6-i) (s.testBit 0)

theorem kept_root (R e f s t : ℕ) :
    pairPrice R e f s t = joinedArms R e f s t := by
  simp only [pairPrice,joinedArms,armSum,armPrice,armLookup,armValue,wingAt,
    maskLeaf,cut,pick,quick_eq]

theorem wing_eq {h : Job} {s t : ℕ} (hs : ValidMask (depths s) h.1)
    (ht : ValidMask (depths t) h.2) :
    pairPrice (2^3840) h.1 h.2 s t = atlas h 4 s t := by
  rw [atlas_eq,allMixed,mixed_eq,kept_root,joined_eq _ hs ht]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Substitute the smaller evaluation wherever
-- both masked books are in the certified domain.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def wings : MixedBank := fun h l s t =>
  if l = 4 ∧ (h.1 = 0 ∨ h.1 = 8 ∨ h.1 = 9) ∧ (h.2 = 0 ∨ h.2 = 8 ∨ h.2 = 9) ∧
      s ∈ encoded h.1 ∧ t ∈ encoded h.2 then
    pairPrice (2^3840) h.1 h.2 s t
  else atlas h l s t

theorem wings_eq : wings = allMixed := by
  rw [← atlas_eq]
  funext h l s t
  rw [wings]
  split
  next H =>
    obtain ⟨rfl,a,b,c,d⟩ := H
    exact wing_eq (h:=h) (encoded_ok a c) (encoded_ok b d)
  next => rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Share the numeric table lookups and
-- polynomial powers for the lower two split levels.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Pair54.Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def readLine (m : Bool) (x y z : ℕ) :=
  force x fun a => force y fun b => force z fun c => quick m a b c

theorem readLine_eq : readLine = quick := by
  funext m x y z
  simp only [readLine,Radix.force_eq]

def memo (d : ℕ) := if d = 1 then atOne readLine else atTwo readLine

def value (d : ℕ) (x y : Cube) :=
  force (memo d false x y) fun a =>
  force (memo d true x y) fun b => powers (2^3840) a b

def stored (e f d s t : ℕ) :=
  fastAdd (compactBook e s) fun x =>
    fastAdd (compactBook f t) fun y => value d x y

theorem stored_eq (e f d s t : ℕ) (h : d = 1 ∨ d = 2) :
    stored e f d s t = mixed e f d s t := by
  rw [← burst_eq _ _ _ _ _ h]
  simp only [stored,value,Radix.force_eq,memo,readLine_eq,burst,sharp]

def cache : MixedBank := fun h l s t =>
  if l = 1 ∨ l = 2 then stored h.1 h.2 l s t else wings h l s t

theorem cache_eq : cache = allMixed := by
  funext h l s t
  rw [cache,wings_eq,allMixed]
  split
  next H => exact stored_eq _ _ _ _ _ H
  next => rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. An owner cannot be below all three
-- thresholds. A differing leaf exceeds one threshold, while
-- an equal leaf would exceed the sum of the three digits.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

theorem triple_sum {e : ℕ} (he : e = 8 ∨ e = 9) (u : Fin 256) :
    digitAt e u 0 + digitAt e u 1 + digitAt e u 2 = e := by
  revert u
  rcases he with rfl|rfl <;> decide +kernel

theorem first_gap (p : Fin 8) (hp : p ≠ 0) :
    ∃ j : Fin 3, agr 3 j.val 0 p.val ∧ ¬agr 3 (j.val+1) 0 p.val := by
  revert p
  decide +kernel

theorem not_under {e f : ℕ} (he : e = 8 ∨ e = 9) (hf : f = 8 ∨ f = 9)
    (u v : Fin 256) (p : Fin 8) :
    ¬∀ j ∈ depths 7, offered3 e u p.val j ≤ digitAt f v j := by
  intro H
  have I : ∀ j : Fin 3, j.val ∈ depths 7 := by decide
  by_cases hp : p = 0
  · subst p
    have T (j : Fin 3) : digitAt e u j.val + 1 ≤ digitAt f v j.val := by
      have Hj := H _ (I j)
      simpa only [offered3,Fin.val_zero,agr,if_true] using Hj
    have h₀ : digitAt e u 0 + 1 ≤ digitAt f v 0 := T 0
    have h₁ : digitAt e u 1 + 1 ≤ digitAt f v 1 := T 1
    have h₂ : digitAt e u 2 + 1 ≤ digitAt f v 2 := T 2
    have hu := triple_sum he u
    have := triple_sum hf v
    omega
  · obtain ⟨j,h₁,h₂⟩ := first_gap p hp
    have H' := H _ (I j)
    rw [offered3,if_pos h₁,if_neg h₂] at H'
    exact (digit_bound hf v j j.isLt).not_ge H'

theorem mask_impossible {e : ℕ} (hs : ValidMask (depths 7) e)
    (m : Bool) (u : Fin 256) (r : Fin 8) (w : Owner true) :
    ¬low m e u r (depths 7) w := by
  have T : energyAt true m (shiftOne r w).1.2.val = 8 ∨
      energyAt true m (shiftOne r w).1.2.val = 9 := by cases m <;> simp [energyAt]
  intro H
  by_cases he : e = 0
  · apply not_under T (show 8 = 8 ∨ 8 = 9 from .inl rfl) (shiftOne r w).2 u (shiftOne r w).1.1
    intro j hj
    have Q := H j hj
    simp only [targetDigit,he,if_true] at Q
    exact Q.trans (Nat.zero_le _)
  · apply not_under T (hs.2.resolve_left he) (shiftOne r w).2 u (shiftOne r w).1.1
    intro j hj
    have Tj := H j hj
    simp only [targetDigit,if_neg he] at Tj
    exact Tj

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. For excluded_owner cells only the packed degree
-- zero coefficient survives, once per pair of target ranks.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

theorem excluded_owner {h : Job} {s t : ℕ} (hs : ValidMask (depths s) h.1)
    (ht : ValidMask (depths t) h.2) (H : s = 7 ∨ t = 7) (m : Bool)
    (l : Fin 8) (u v : Fin 256) :
    ownerPrice m h 0 l (depths s) (depths t) u v = 0 := by
  apply sum_eq_zero
  intro w _
  refine if_neg fun hw => ?_
  rcases H with rfl|rfl
  · exact mask_impossible hs m u 0 w hw.1
  · exact mask_impossible ht m v l w hw.2

theorem constant_mask {h : Job} {s t : ℕ} (hs : ValidMask (depths s) h.1)
    (ht : ValidMask (depths t) h.2) (H : s = 7 ∨ t = 7) (l : Fin 8) :
    mixed h.1 h.2 l.val s t = 65536 := by
  simp only [mixed_eq,concentrate,compressed,compress_ok,combineCosts_ok,
    combineCubes,compact_eq,direct_eq _ l hs ht,excluded_owner hs ht H]
  simp [powers]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Skip any two masks whose sibling
-- constraints together exclude every possible owner position.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def hides (s p : ℕ) :=
  ∃ j : Fin 3, j.val ∈ depths s ∧ agr 3 j.val 0 p ∧ ¬agr 3 (j.val+1) 0 p

instance (s p : ℕ) : Decidable (hides s p) := by
  unfold hides
  infer_instance

def covered (s t d : ℕ) :=
  ∀ p : Fin 8, hides s (p.val ^^^ 0) ∨ hides t (p.val ^^^ d)

instance (s t d : ℕ) : Decidable (covered s t d) := by
  unfold covered
  infer_instance

theorem show_low {s e : ℕ} (hs : ValidMask (depths s) e)
    (m : Bool) (u : Fin 256) (r : Fin 8) (w : Owner true)
    (H : hides s (w.1.1.val ^^^ r.val)) : ¬low m e u r (depths s) w := by
  intro h
  obtain ⟨j,hj,h₁,h₂⟩ := H
  have B := (low_iff hs u r m w).mp h _ j.isLt
  rw [pole,capAt,if_pos hj,if_pos h₁,if_neg h₂] at B
  exact Nat.not_lt_zero _ B

theorem covered_mask {h : Job} {s t : ℕ} (hs : ValidMask (depths s) h.1)
    (ht : ValidMask (depths t) h.2) (l : Fin 8) (H : covered s t l.val) :
    mixed h.1 h.2 l.val s t = 65536 := by
  have E (m : Bool) (u v : Fin 256) :
      ownerPrice m h 0 l (depths s) (depths t) u v = 0 := by
    apply sum_eq_zero
    intro w _
    refine if_neg fun hw => ?_
    rcases H w.1.1 with h|h
    · exact show_low hs m u 0 w h hw.1
    · exact show_low ht m v l w h hw.2
  simp only [mixed_eq,concentrate,compressed,compress_ok,combineCosts_ok,
    combineCubes,compact_eq,direct_eq _ l hs ht,E]
  simp [powers]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Replace masked-out entries by their
-- constant coefficient, leaving every other entry unchanged.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def trimmed : MixedBank := fun h d s t =>
  if (s = 7 ∨ t = 7 ∨ covered s t d) ∧ d < 8 ∧
      (h.1 = 0 ∨ h.1 = 8 ∨ h.1 = 9) ∧ (h.2 = 0 ∨ h.2 = 8 ∨ h.2 = 9) ∧
      s ∈ encoded h.1 ∧ t ∈ encoded h.2 then 65536
  else cache h d s t

theorem trimmed_eq : trimmed = allMixed := by
  funext h d s t
  rw [trimmed,cache_eq,allMixed]
  split
  next H =>
    obtain ⟨H,hd,a,b,c,e⟩ := H
    have X := encoded_ok a c
    have Y := encoded_ok b e
    symm
    rcases H with H|H|H
    · exact constant_mask (h:=h) X Y (.inl H) ⟨d,hd⟩
    · exact constant_mask (h:=h) X Y (.inr H) ⟨d,hd⟩
    · exact covered_mask (h:=h) X Y ⟨d,hd⟩ H
  next => rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. For the other split in the last pair,
-- keep both coordinates of the alternative path in the average.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}

def total (r : EndRule q true) (k : ℕ) (j : Fin 79) (i : ℕ)
    (x : State (Fin q)) (p : Phase q) :=
  let v := (expose₂ (Fin q)).symm p
  ∑ l : Leaves, earned r k j i x v.1 l v.2

theorem total_eq (r : EndRule q true) (U k : ℕ) (s : Bool)
    (j : Fin 79) (i : ℕ) (x : State (Fin q)) :
    r.average U k s j i x = umean (Phase q) (total r k j i x) := by
  rw [EndRule.average]
  conv_rhs => rw [← umean_equiv (expose₂ (Fin q)),umean_prod]
  apply umean_congr
  intro z
  rw [draw_mean]
  refine umean_congr fun t => ?_
  simp only [total,Equiv.symm_apply_apply]

def nextX (x : State (Fin q)) (v : Roll q) (l : Fin 8) :=
  advance 12 x ((l,v.2),v.1.2)

def counts (x : State (Fin q)) (u v : Roll q) (l : Leaves) : Numbers :=
  let a := advance₂ 12 x u
  let b := nextX x u l.1
  ⟨Live.population x 0,Live.population x 1,
    Live.population a 1,Live.population b 1,Live.population a 0,
    Live.population (advance₂ 13 a v) 0,Live.population b 0,finalHit b v l.2⟩

theorem counts_eq (x : State (Fin q)) (o : Group q) (u v : Roll q) (l : Leaves) :
    amounts x ((expose₂ (Fin q)).symm (o,u,v)).1 l = counts x u v l := rfl

def gate (k : ℕ) (o : Group q) (u : Roll q) (x : State (Fin q)) (l : Fin 8) :=
  if k = 1 then middle false o.1 x ((l,u.1.1.2),u.1.2)
  else middle false (o.2,o.1.2) x ((l,u.2),u.1.2)

def sides (k : ℕ) (s : Bool) (x : State (Fin q)) (o : Group q) (u v : Roll q) (l : Leaves) :=
  let a := advance₂ 12 x u
  let b := nextX x u l.1
  combine k s
    (if middle false o.1 x u.1 ∧ middle true o.1 a v.1
      then Live.High.Cache.Paired.terminal 1 (advance₂ 13 a v) else 0)
    (if gate k o u x l.1 ∧ rearGate b o v l.2 k
      then Live.High.Cache.Paired.terminal 1 (rearState b v l.2) else 0)

theorem sides_eq (k : ℕ) (s : Bool) (x : State (Fin q)) (o : Group q)
    (u v : Roll q) (l : Leaves) :
    let p := (expose₂ (Fin q)).symm (o,u,v)
    act k s x p.1 l p.2 = sides k s x o u v l := by
  by_cases hk : k = 1
  · subst k
    simp only [act,drawPrice,sides,gate,rearGate,if_true]
    apply congrArg₂ (combine 1 s) <;> apply if_congr <;> rfl
  · simp only [act,drawPrice,sides,gate,rearGate,if_neg hk]
    apply congrArg₂ (combine k s) <;> apply if_congr <;> rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior

-- 2026-12-18, Kasimir. The two rear labels draw on disjoint
-- visitors when their preceding leaves differ.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}

theorem early_at {n x y : ℕ} {a : Fin 4} (h : nt n a x y ≤ 1) : y = x := by
  by_contra e
  rw [nt,if_neg e] at h
  split at h <;> omega

theorem separate_at (x : State (Fin q)) (u : Roll q) (l : Fin 8) (hl : l ≠ u.1.1.1)
    (i : Fin q) (h : nextX x u l i ≤ 1) : ¬advance₂ 12 x u i ≤ 1 := by
  intro hi
  have E : (u.1.2 i).1.val = l.val :=
    early_at (n:=12) (a:=x i) h
  have F : (u.1.2 i).1.val = u.1.1.1.val :=
    early_at (n:=12) (a:=x i) hi
  exact hl (Fin.ext (E.symm.trans F))

def exchange (x : State (Fin q)) (p : (Fin q → Atom) × (Fin q → Atom)) :=
  ((fun i => if x i ≤ 1 then p.1 i else p.2 i),
    (fun i => if x i ≤ 1 then p.2 i else p.1 i))

theorem exchange_twice (x : State (Fin q)) (p : (Fin q → Atom) × (Fin q → Atom)) :
    exchange x (exchange x p) = p := by
  apply Prod.ext <;> funext i <;> by_cases e : x i ≤ 1 <;> simp [exchange,e]

def switch (x : State (Fin q)) : Equiv.Perm ((Fin q → Atom) × (Fin q → Atom)) :=
  ⟨exchange x,exchange x,exchange_twice x,exchange_twice x⟩

theorem separate_draw (x y : State (Fin q))
    (h : ∀ i, y i ≤ 1 → ¬x i ≤ 1) (f g : (Fin q → Atom) → ℚ)
    (hf : ∀ a b, (∀ i, x i ≤ 1 → a i = b i) → f a = f b)
    (hg : ∀ a b, (∀ i, y i ≤ 1 → a i = b i) → g a = g b) :
    umean (Fin q → Atom) (fun v => f v * g v) =
      umean (Fin q → Atom) f * umean (Fin q → Atom) g := by
  let F (z : (Fin q → Atom) × (Fin q → Atom)) := f z.1 * g z.1
  have E := umean_equiv (switch x) F
  refine Eq.trans ?_ (E.symm.trans ?_)
  · unfold F
    rw [umean_prod]
    simp only [umean_const]
  · refine Eq.trans ?_ (umean_prod_mul f g)
    refine umean_congr fun p => ?_
    change f (exchange x p).1 * g (exchange x p).1 = f p.1 * g p.2
    exact congrArg₂ (· * ·) (hf _ _ fun i e => by simp [exchange,e])
      (hg _ _ fun i e => by simp [exchange,h i e])

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior

-- 2026-12-18, Kasimir. Only owners and their joined visitors affect
-- a rear rank test or the number of terminal hits.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ}

def Agrees (x : State (Fin q)) (v w : Fin q → Atom) :=
  ∀ i, x i ≤ 1 → v i = w i

theorem helped {x : State (Fin q)} {v w : Fin q → Atom} (eq : Agrees x v w)
    (o : Fin q → Fin 2) (l : Fin 8) (j r : ℕ) :
    shownAt o true x v l j r → shownAt o true x w l j r := by
  rintro (⟨i,hx,h⟩|full)
  · exact .inl ⟨i,hx,by rw [← eq i (by rw [hx]; decide)]; exact h⟩
  · right
    intro p hp a b
    obtain ⟨i,hx,h⟩ := full p hp a b
    exact ⟨i,hx,by rw [← eq i hx]; exact h⟩

theorem seen_gate {x : State (Fin q)} {v w : Fin q → Atom} (eq : Agrees x v w)
    (o : Orders (Fin q)) (u : Atom) :
    middle true o x (u,v) → middle true o x (u,w) := by
  rintro ⟨h,cov⟩
  refine ⟨?_,fun j hj => helped eq o.2 u.1 j _ (cov j hj)⟩
  rcases h with h | ⟨i,hx,h⟩
  · exact .inl h
  · right
    exact ⟨i,hx,by change (w i).1.val = _; rw [← eq i hx]; exact h⟩

theorem gate_iff {x : State (Fin q)} {v w : Fin q → Atom} (eq : Agrees x v w)
    (o : Orders (Fin q)) (u : Atom) :
    middle true o x (u,v) ↔ middle true o x (u,w) :=
  ⟨seen_gate eq o u,seen_gate (fun i h => (eq i h).symm) o u⟩

theorem hit_eq {x : State (Fin q)} {v w : Fin q → Atom} (eq : Agrees x v w)
    (u : Atom) :
    Live.population (advance 13 x (u,v)) 0 = Live.population (advance 13 x (u,w)) 0 := by
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_univ,true_and,advance_owner 13 (by decide)]
  exact and_congr_right fun hi => by change ((v i).1.val = u.1.val) ↔ ((w i).1.val = u.1.val); rw [eq i hi]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior

-- 2026-12-18, Kasimir. Condition on the two rear hit counts to
-- separate the one-sided and joint payoffs without dropping either count.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}

def hits (x : State (Fin q)) (u : Atom) (v : Fin q → Atom) :=
  Live.population (advance 13 x (u,v)) 0

def due (P : Prop) (u : ℕ) := if P then Rear.cost u else 0

def side (active : Bool) (x : State (Fin q)) (P : Prop)
    (o : Orders (Fin q)) (u : Atom) (n : ℕ) (v : Fin q → Atom) : ℚ :=
  if hits x u v = n then
    if active then due (P ∧ middle true o x (u,v)) n else 1
  else 0

theorem side_local (active : Bool) (x : State (Fin q)) (P : Prop)
    (o : Orders (Fin q)) (u : Atom) (n : ℕ)
    (a b : Fin q → Atom) (h : Agrees x a b) :
    side active x P o u n a = side active x P o u n b := by
  unfold side
  apply if_congr
  · rw [hits,hits,hit_eq h]
  · rw [gate_iff h]
  · rfl

theorem multiply (k : ℕ) (s : Bool) (p q : Prop) (i j : ℕ) :
    combine k s (due p i) (due q j) =
      (if decide (k = 1) && s then 1 else due p i) *
      (if decide (k = 1) && !s then 1 else due q j) := by
  by_cases hk : k = 1 <;> cases s <;> simp [combine,orient,hk]

def portion (active : Bool) (x : State (Fin q)) (P : Prop)
    (o : Orders (Fin q)) (u : Atom) (n : ℕ) :=
  umean (Fin q → Atom) (side active x P o u n)

theorem side_average (A B : Bool) (x y : State (Fin q)) (P Q : Prop)
    (o p : Orders (Fin q)) (u v : Atom) (i j : ℕ)
    (h : ∀ l, y l ≤ 1 → ¬x l ≤ 1) :
    umean (Fin q → Atom) (fun w => side A x P o u i w * side B y Q p v j w) =
    portion A x P o u i * portion B y Q p v j :=
  separate_draw x y h _ _ (side_local _ _ _ _ _ _) (side_local _ _ _ _ _ _)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior

-- 2026-12-18, Kasimir. Only the two actual hit counts survive
-- the expansion over disjoint visitor sets.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}

abbrev Policy := ℕ → ℕ → Option Bool

def selectL (k : ℕ) (b : Bool) := !(decide (k = 1) && b)
def selectR (k : ℕ) (b : Bool) := !(decide (k = 1) && !b)

def productAt (k : ℕ) (r : Policy) (x y : State (Fin q)) (P Q : Prop)
    (o p : Orders (Fin q)) (u v : Atom) (i j : ℕ) (w : Fin q → Atom) :=
  match r i j with
  | none => 0
  | some b => side (selectL k b) x P o u i w * side (selectR k b) y Q p v j w

def joint (k : ℕ) (r : Policy) (x y : State (Fin q)) (P Q : Prop)
    (o p : Orders (Fin q)) (u v : Atom) (w : Fin q → Atom) :=
  let i := hits x u w
  let j := hits y v w
  match r i j with
  | none => 0
  | some b => combine k b (due (P ∧ middle true o x (u,w)) i)
      (due (Q ∧ middle true p y (v,w)) j)

theorem bounded_hit (x : State (Fin q)) (u : Atom) (w : Fin q → Atom) :
    hits x u w ∈ range (q+1) := by
  rw [mem_range,hits,Live.population]
  exact Nat.lt_succ_of_le ((card_le_univ _).trans (Fintype.card_fin _).le)

theorem retained (k : ℕ) (r : Policy) (x y : State (Fin q)) (P Q : Prop)
    (o p : Orders (Fin q)) (u v : Atom) (w : Fin q → Atom) :
    productAt k r x y P Q o p u v (hits x u w) (hits y v w) w =
      joint k r x y P Q o p u v w := by
  simp only [productAt,joint]
  cases r (hits x u w) (hits y v w) with
  | none => rfl
  | some b =>
    by_cases h : k = 1 <;> cases b <;> simp [combine,side,selectL,selectR,h,orient]

theorem partition_joint (k : ℕ) (r : Policy) (x y : State (Fin q)) (P Q : Prop)
    (o p : Orders (Fin q)) (u v : Atom) (w : Fin q → Atom) :
    joint k r x y P Q o p u v w =
      ∑ i ∈ range (q+1), ∑ j ∈ range (q+1), productAt k r x y P Q o p u v i j w := by
  rw [sum_eq_single_of_mem _ (bounded_hit x u w)]
  · rw [sum_eq_single_of_mem _ (bounded_hit y v w)]
    · exact (retained _ _ _ _ _ _ _ _ _ _ _).symm
    · intro j _ hj
      unfold productAt
      split <;> simp [side,Ne.symm hj]
  · intro i _ hi
    apply sum_eq_zero
    intro j _
    unfold productAt
    split <;> simp [side,Ne.symm hi]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior

-- 2026-12-18, Kasimir. Only the two actual hit counts survive
-- the expansion over disjoint visitor sets.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}

def share (k : ℕ) (r : Policy) (x y : State (Fin q)) (P Q : Prop)
    (o p : Orders (Fin q)) (u v : Atom) (i j : ℕ) :=
  match r i j with
  | none => 0
  | some b => portion (selectL k b) x P o u i * portion (selectR k b) y Q p v j


def totals (k : ℕ) (r : Policy) (x y : State (Fin q)) (P Q : Prop)
    (o p : Orders (Fin q)) (u v : Atom) :=
  ∑ i ∈ range (q+1), ∑ j ∈ range (q+1), share k r x y P Q o p u v i j

theorem total_share (k : ℕ) (r : Policy) (x y : State (Fin q)) (P Q : Prop)
    (o p : Orders (Fin q)) (u v : Atom)
    (h : ∀ l, y l ≤ 1 → ¬x l ≤ 1) :
    umean (Fin q → Atom) (joint k r x y P Q o p u v) =
      totals k r x y P Q o p u v := by
  refine Eq.trans (umean_congr fun w => partition_joint k r x y P Q o p u v w) ?_
  rw [totals,umean_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [umean_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold productAt
  cases H : r i j with
  | none => simp only [H,share,umean_const]
  | some b =>
    simp only [H,share]
    exact side_average _ _ _ _ _ _ _ _ _ _ _ _ h

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior

-- 2026-12-18, Kasimir. Translate each marked split into its
-- local policy after exposing the two shared front rolls.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}

def labels (x y z : State (Fin q)) (a b : ℕ) : Numbers :=
  ⟨Live.population x 0,Live.population x 1,Live.population y 1,Live.population z 1,
    Live.population y 0,a,Live.population z 0,b⟩

def policyAt (g : Numbers → ℕ × Bool) (j : Fin 79) (i : ℕ)
    (x y z : State (Fin q)) (a b : ℕ) :=
  let v := labels x y z a b
  if addTag i (if v.inRange then some (g v).1 else none) = some j then
    some (g v).2 else none

def rightChoice (k : ℕ) (o : Group q) :=
  if k = 1 then o.1 else (o.2,o.1.2)

def rightRank (k : ℕ) (v : Roll q) (l : Fin 8) :=
  if k = 1 then (l,v.1.1.2) else (l,v.2)

theorem rear_choice (k : ℕ) (y : State (Fin q)) (o : Group q) (v : Roll q) (l : Fin 8) :
    rearGate y o v l k ↔ middle true (rightChoice k o) y (rightRank k v l,v.1.2) := by
  by_cases hk : k = 1 <;> simp only [rearGate,rightChoice,rightRank,hk,if_true,if_false]

theorem right_rank_eq (k : ℕ) (y : State (Fin q)) (v : Roll q) (l : Fin 8) :
    hits y (rightRank k v l) v.1.2 = finalHit y v l := by
  by_cases hk : k = 1 <;> simp only [rightRank,hk,if_true,if_false] <;> rfl

theorem due_if (p : Prop) [Decidable p] (x : State (Fin q)) :
    (if p then Live.High.Cache.Paired.terminal 1 x else 0) = due p (Live.population x 0) := by
  by_cases h : p <;> simp only [due,h,if_true,if_false] <;> rfl

theorem sides_charge (k : ℕ) (s : Bool) (x : State (Fin q)) (o : Group q)
    (u v : Roll q) (l : Leaves) :
    sides k s x o u v l =
      combine k s (due (middle false o.1 x u.1 ∧ middle true o.1 (advance₂ 12 x u) v.1)
        (hits (advance₂ 12 x u) v.1.1 v.1.2))
        (due (gate k o u x l.1 ∧ middle true (rightChoice k o) (nextX x u l.1)
          (rightRank k v l.2,v.1.2)) (hits (nextX x u l.1) (rightRank k v l.2) v.1.2)) := by
  rw [right_rank_eq]
  simp only [sides,due_if,rear_choice] <;> rfl

theorem counts_policy (k : ℕ) (x : State (Fin q)) (u v : Roll q) (l : Leaves) :
    labels x (advance₂ 12 x u) (nextX x u l.1) (hits (advance₂ 12 x u) v.1.1 v.1.2)
      (hits (nextX x u l.1) (rightRank k v l.2) v.1.2) = counts x u v l := by
  rw [right_rank_eq]
  rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior

-- 2026-12-18, Kasimir. Apply the per-hit factorization at the
-- actual orientation and score of each penultimate split.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}

def drawPay (g : Numbers → ℕ × Bool) (k : ℕ) (j : Fin 79) (i : ℕ)
    (x : State (Fin q)) (o : Group q) (u v : Roll q) (l : Leaves) :=
  let p := (expose₂ (Fin q)).symm (o,u,v)
  earned (earlierRule q g) k j i x p.1 l p.2

theorem draw_pay (g : Numbers → ℕ × Bool) (k : ℕ) (j : Fin 79) (i : ℕ)
    (x : State (Fin q)) (o : Group q) (u v : Roll q) (l : Leaves) (h : l.1 ≠ u.1.1.1) :
    drawPay g k j i x o u v l =
    joint k (policyAt g j i x (advance₂ 12 x u) (nextX x u l.1)) (advance₂ 12 x u)
      (nextX x u l.1) (middle false o.1 x u.1) (gate k o u x l.1)
      o.1 (rightChoice k o) v.1.1 (rightRank k v l.2) v.1.2 := by
  have H : ((expose₂ (Fin q)).symm (o,u,v)).1.1.1 = u.1.1.1 := rfl
  simp only [drawPay,earned,earlierRule,H,ne_eq,h,not_false_eq_true,true_and,sides_eq,counts_eq,joint,policyAt,counts_policy]
  by_cases T : addTag i (if (counts x u v l).inRange then
      some (g (counts x u v l)).1 else none) = some j
  · simp only [T,if_true]
    exact sides_charge k _ x o u v l
  · simp only [T,if_false] <;> rfl

def pin (v : Roll q) (w : Fin q → Atom) : Roll q := ((v.1.1,w),v.2)

def fixed (g : Numbers → ℕ × Bool) (k : ℕ) (j : Fin 79) (i : ℕ)
    (x : State (Fin q)) (o : Group q) (u v : Roll q) (l : Leaves) :=
  if l.1 ≠ u.1.1.1 then
    totals k (policyAt g j i x (advance₂ 12 x u) (nextX x u l.1)) (advance₂ 12 x u)
      (nextX x u l.1) (middle false o.1 x u.1) (gate k o u x l.1)
      o.1 (rightChoice k o) v.1.1 (rightRank k v l.2)
  else 0

theorem fixed_average (g : Numbers → ℕ × Bool) (k : ℕ) (j : Fin 79) (i : ℕ)
    (x : State (Fin q)) (o : Group q) (u v : Roll q) (l : Leaves) :
    umean (Fin q → Atom) (fun w => drawPay g k j i x o u (pin v w) l) =
      fixed g k j i x o u v l := by
  by_cases hl : l.1 ≠ u.1.1.1
  · rw [fixed,if_pos hl]
    rw [← total_share _ _ _ _ _ _ _ _ _ _ (separate_at x u l.1 hl)]
    refine umean_congr fun w => ?_
    have hr : rightRank k (pin v w) l.2 = rightRank k v l.2 := rfl
    rw [draw_pay g k j i x o u _ l hl,hr]
    rfl
  · rw [fixed,if_neg hl]
    refine Eq.trans ?_ (umean_const (Fin q → Atom) (0:ℚ))
    refine umean_congr fun w => ?_
    have H : l.1 = ((expose₂ (Fin q)).symm (o,u,pin v w)).1.1.1 := not_not.mp hl
    simp only [drawPay,earned,earlierRule,H,ne_eq,not_true_eq_false,false_and,if_false]
    rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior

-- 2026-12-18, Kasimir. Average the common rear visitor sheet once
-- after exposing both path labels and the two front rows.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {q k : ℕ}

def interchange {A B C : Type} : ((A × B) × C) × B ≃ ((A × B) × C) × B where
  toFun p := (((p.1.1.1,p.2),p.1.2),p.1.1.2)
  invFun p := (((p.1.1.1,p.2),p.1.2),p.1.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem pin_average (f : Roll q → ℚ) :
    (umean (Roll q) fun v => umean (Fin q → Atom) fun w => f (pin v w)) =
      umean (Roll q) f := by
  have E := umean_equiv (interchange (A:=Atom) (B:=Fin q → Atom) (C:=Fin 256))
    (fun p => f p.1)
  conv_lhs at E => rw [umean_prod]
  conv_rhs at E => rw [umean_prod]
  simp only [umean_const] at E
  exact E

def instant (g : Numbers → ℕ × Bool) (k : ℕ) (j : Fin 79) (i : ℕ)
    (x : State (Fin q)) (p : Phase q) :=
  ∑ l : Leaves, fixed g k j i x p.1 p.2.1 p.2.2 l

theorem summed (g : Numbers → ℕ × Bool) (U k : ℕ) (s : Bool)
    (j : Fin 79) (i : ℕ) (x : State (Fin q)) :
    (earlierRule q g).average U k s j i x = umean (Phase q) (instant g k j i x) := by
  conv_lhs => rw [total_eq,umean_prod]
  conv_rhs => rw [umean_prod]
  refine umean_congr fun o => ?_
  conv_lhs => rw [umean_prod]
  conv_rhs => rw [umean_prod]
  refine umean_congr fun u => ?_
  rw [← pin_average]
  refine umean_congr fun v => ?_
  change (umean (Fin q → Atom) fun w =>
    ∑ l : Leaves, drawPay g k j i x o u (pin v w) l) =
      ∑ l : Leaves, fixed g k j i x o u v l
  rw [umean_sum]
  exact sum_congr rfl fun l _ => fixed_average g k j i x o u v l

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior

-- 2026-12-18, Kasimir. The opposite child removes one side of
-- the second-level price. Only its leading coordinate can remain.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

theorem clip_null (m : Bool) (x y : ℕ) (hx : x ≤ 9) (hy : y ≤ 7) :
    readLine m x 0 y = 0 := by
  have E : ∀ t : Bool, ∀ a : Fin 10, ∀ b : Fin 8, readLine t a.val 0 b.val = 0 := by
    decide +kernel
  exact E m ⟨x,by omega⟩ ⟨y,by omega⟩

def shrink (x : Cube) : Cube := (x.1,retain 9 x.2.1,7)

theorem shrink_left (m : Bool) (x y : Cube) (h : x.1 ≤ 9) (hy : y.2.1 ≠ 9) :
    atTwo readLine m (shrink x) y = atTwo readLine m x y := by
  have hr : retain 9 y.2.1 = 0 := by simp [retain,hy]
  have hi : retain 9 (retain 9 x.2.1) = retain 9 x.2.1 := by
    by_cases H : x.2.1 = 9 <;> simp [retain,H]
  simp only [shrink,atTwo,leading,hr,hi,Nat.min_zero]
  have B := (min_le_left x.1 y.1).trans h
  simp only [clip_null m _ _ B (min_le_right _ 7)]

theorem shrink_right (m : Bool) (x y : Cube) (h : x.1 ≤ 9) (hy : x.2.1 ≠ 9) :
    atTwo readLine m x (shrink y) = atTwo readLine m x y := by
  have hr : retain 9 x.2.1 = 0 := by simp [retain,hy]
  have hi : retain 9 (retain 9 y.2.1) = retain 9 y.2.1 := by
    by_cases H : y.2.1 = 9 <;> simp [retain,H]
  simp only [shrink,atTwo,leading,hr,hi,Nat.zero_min]
  have B := (min_le_left x.1 y.1).trans h
  simp only [clip_null m _ _ B (min_le_left 7 _)]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. The constrained opposite digit forces
-- the two middle lookup terms to zero before the sum is taken.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def blade (t : ℕ) (x : Cube) := if t.testBit 1 then shrink x else x

theorem blade_two (s : ℕ) (x : Cube) (h : x.2.1 ≠ 9) :
    (blade s x).2.1 ≠ 9 := by
  by_cases H : s.testBit 1 <;> simp [blade,shrink,retain,H,h]

theorem blade_pair (s t : ℕ) (x y : Cube) (m : Bool)
    (hx : s.testBit 1 → x.2.1 ≠ 9) (hy : t.testBit 1 → y.2.1 ≠ 9) (h : x.1 ≤ 9) :
    atTwo readLine m (blade t x) (blade s y) = atTwo readLine m x y := by
  have B : atTwo readLine m (blade t x) (blade s y) = atTwo readLine m x (blade s y) := by
    by_cases H : t.testBit 1
    · simp only [blade,if_pos H]
      exact shrink_left m _ _ h (blade_two s y (hy H))
    · simp only [blade,if_neg H]
  rw [B]
  by_cases H : s.testBit 1
  · simp only [blade,if_pos H]
    exact shrink_right m _ _ h (hx H)
  · simp only [blade,if_neg H]

theorem masked_second {s e : ℕ} (h : ValidMask (depths s) e) (u : Fin 256)
    (hs : s.testBit 1) : (cube s (targetDigit e u)).2.1 ≠ 9 := by
  intro E
  have B := (masks_coordinate h u (j:=1) (by decide)).mp E
  exact B (mem_filter.mpr ⟨mem_range.mpr (by decide),hs⟩)

theorem masked_leading {s e : ℕ} (h : ValidMask (depths s) e) (u : Fin 256) :
    (cube s (targetDigit e u)).1 ≤ 9 := by
  change masked s (targetDigit e u) 0 ≤ cap3 0
  rw [masked]
  split
  next b =>
    have H := mask_valid h (show 0 ∈ depths s from mem_filter.mpr ⟨mem_range.mpr (by decide),b⟩)
    exact (target_bound H.2 u _ H.1).le
  next => exact le_rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Group the projected book before crossing
-- it with the opposite table on the second-level branch.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def projected (e s t : ℕ) :=
  compress ((compactBook e s).map fun w => (blade t w.1,w.2))

theorem projected_eq (e s t : ℕ) (f : Cube → ℕ) :
    weightedSum (projected e s t) f =
      ∑ u, f (blade t (cube s (targetDigit e u))) := by
  rw [projected,compress_ok,← compact_eq e s (fun x => f (blade t x))]
  simp only [weightedSum,List.map_map,Function.comp_def]

def secondBeam (e f s t : ℕ) :=
  fastAdd (projected e s t) fun x =>
    fastAdd (projected f t s) fun y => value 2 x y

theorem second_eq {h : Job} {s t : ℕ} (hs : ValidMask (depths s) h.1)
    (ht : ValidMask (depths t) h.2) :
    secondBeam h.1 h.2 s t = cache h 2 s t := by
  rw [cache,if_pos (by decide : 2 = 1 ∨ 2 = 2)]
  simp only [secondBeam,stored,fast_add,projected_eq,compact_eq]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have E (m : Bool) := blade_pair s t _ _ m (masked_second hs u)
    (masked_second ht v) (masked_leading hs u)
  simp only [value,memo,show (2:ℕ) ≠ 1 by decide,if_false,E]

def bladeBank : MixedBank := fun h d s t =>
  if d = 2 ∧ (h.1 = 0 ∨ h.1 = 8 ∨ h.1 = 9) ∧ (h.2 = 0 ∨ h.2 = 8 ∨ h.2 = 9) ∧
      s ∈ encoded h.1 ∧ t ∈ encoded h.2 then
    if s = 7 ∨ t = 7 ∨ covered s t d then 65536 else secondBeam h.1 h.2 s t
  else trimmed h d s t

theorem blade_bank : bladeBank = allMixed := by
  funext h d s t
  rw [bladeBank,← trimmed_eq]
  split
  next H =>
    obtain ⟨rfl,a,b,c,e⟩ := H
    rw [trimmed,second_eq (h:=h) (encoded_ok a c) (encoded_ok b e)]
    simp only [a,b,c,e,and_true,show (2:ℕ) < 8 by decide]
  next => rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Positive occupancy at the opposite leaf
-- suffices at the last coordinate when the labels are siblings.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {a b d : ℕ}

theorem sib_owner {s : Finset ℕ} {e : ℕ} (hs : ValidMask s e)
    (m : Bool) (u : Fin 256) (r l : Fin 8) (w : Owner true)
    (h : plusLeaf r l = 1) (hj : 2 ∈ s) (H : low m e u r s w) :
    w.1.1 ≠ l := by
  intro he
  have B := (low_iff hs u r m w).mp H 2 (by decide)
  have he' : w.1.1.val ^^^ r.val = 1 := by rw [he]; exact congrArg Fin.val h
  rw [pole,he',capAt,if_pos hj,if_pos (by decide : agr 3 2 0 1),
    if_neg (by decide : ¬agr 3 (2+1) 0 1)] at B
  exact Nat.not_lt_zero _ B

theorem sib_guest {s : Finset ℕ} (r l : Fin 8) (v : Fin d → Guest true)
    (h : plusLeaf r l = 1) (hj : 2 ∈ s) (H : near r s v) (i : Fin d) :
    (v i).1 ≠ l := by
  intro he
  apply H _ hj
  rw [site_iff]
  intro p hp
  have T : plusLeaf r p = 1 := by
    rw [show sib 2 = {1} by decide] at hp
    exact Fin.ext (mem_singleton.mp hp)
  have F := congrArg (plusLeaf r) (T.trans h.symm)
  rw [translate_back,translate_back] at F
  exact ⟨i,he.trans F.symm⟩

theorem sib_hits {s : Finset ℕ} {e : ℕ} (hs : ValidMask s e)
    (u : Fin 256) (r l : Fin 8) (v : Trial true a b d)
    (h : plusLeaf r l = 1) (hj : 2 ∈ s) (H : negative e u r v s) :
    hitsAt l v = 0 := by
  obtain ⟨hl,hr,hg⟩ := (separate_mask _ _ _ _ _).mp H
  rw [hitsAt,totalHits]
  have E (i : Fin a) := sib_owner hs false u r l _ h hj (hl i)
  have F (i : Fin b) := sib_owner hs true u r l _ h hj (hr i)
  have G := sib_guest r l _ h hj hg
  simp only [if_neg (E _),if_neg (F _),if_neg (G _),sum_const_zero,add_zero]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Erase the sibling coordinate only after
-- proving that both positive fields retain the same decisions.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {a b d : ℕ}

def stem (e : ℕ) := (axes e).erase 2

def visible (e : ℕ) (u : Fin 256) (r : Fin 8) (v : Trial true a b d) :=
  ∀ j ∈ stem e, ¬obstruction e u (shiftTrial r v) j

def bothVisible (h : Job) (r l : Fin 8) (v : Panel a b d) :=
  visible h.1 v.1 r v.2.2 ∧ visible h.2 v.2.1 l v.2.2

theorem visible_eq {e : ℕ} (he : e = 0 ∨ e = 8 ∨ e = 9)
    (u : Fin 256) (r l : Fin 8) (v : Trial true a b d)
    (h : plusLeaf r l = 1) (hl : 0 < hitsAt l v) :
    visible e u r v ↔ enabled e u r v := by
  rw [enabled_eq]
  constructor
  · intro H j hj
    by_cases hj' : j = 2
    · subst j
      intro N
      have F : negative e u r v {2} := by
        intro j h
        rw [mem_singleton.mp h]
        exact N
      have B : ValidMask {2} e := ⟨singleton_subset_iff.mpr hj,he⟩
      exact hl.ne' (sib_hits B u r l v h (mem_singleton_self _) F)
    · exact H j (mem_erase.mpr ⟨hj',hj⟩)
  · intro H j hj
    exact H j (mem_erase.mp hj).2

theorem sib_count {h : Job} (H : GoodJob h) (a b d m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) :
    countAt (a:=a) (b:=b) (d:=d) 0 1 (bothVisible h 0 1) m n =
      countAt (a:=a) (b:=b) (d:=d) 0 1 (bothAt h 0 1) m n := by
  refine sum_congr rfl fun v _ => ?_
  refine if_congr ?_ rfl rfl
  by_cases X : hitsAt 0 v.2.2 = m
  · by_cases Y : hitsAt 1 v.2.2 = n
    · have R := visible_eq H.1 v.1 0 1 v.2.2 (by decide) (hn.trans_eq Y.symm)
      have L := visible_eq H.2 v.2.1 1 0 v.2.2 (by decide) (hm.trans_eq X.symm)
      simp only [bothVisible,bothAt,L,R]
    · simp [Y]
  · simp [X]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Expand the shortened acceptance tests as
-- finite alternating sums. The two masks use the same trial.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
variable {a b d : ℕ}

theorem single_stem (r l : Fin 8) (h : Job) (v : Panel a b d) :
    alt (stem h.1) (fun s => alt (stem h.2) (weighted r l h v s)) =
      ((if bothVisible h r l v then packed r l v.2.2 else 0 : ℕ) : ℤ) := by
  rw [Nat.cast_ite,Nat.cast_zero]
  let P := obstruction h.1 v.1 (shiftTrial r v.2.2)
  let Q := obstruction h.2 v.2.1 (shiftTrial l v.2.2)
  have aux := alternate (stem h.1) (stem h.2) P Q ↑(packed r l v.2.2)
  refine Eq.trans ?_ (Eq.trans aux ?_)
  · refine congrArg (alt (stem h.1)) (funext fun s => ?_)
    refine congrArg (alt (stem h.2)) (funext fun t => ?_)
    unfold weighted negative
    exact switch_ite Iff.rfl
  exact switch_ite Iff.rfl

theorem signed_stem (r l : Fin 8) (h : Job) :
    alt (stem h.1) (fun s => alt (stem h.2) (fun t =>
      ∑ v : Panel a b d, weighted r l h v s t)) =
      (tallyAt (a:=a) (b:=b) (d:=d) r l (bothVisible h r l) : ℤ) := by
  exact joint_sum (stem h.1) (stem h.2) (weighted r l h)
    (fun v : Panel a b d => if bothVisible h r l v then packed r l v.2.2 else 0)
    (single_stem r l h)


def foldedStem (h : Job) (a b d : ℕ) :=
  Int.toNat (alt (stem h.1) fun s => alt (stem h.2) fun t =>
    ↑(blend h 0 1 s t a b * nearPrice d 0 1 s t))

theorem stem_eq (h : Job) (a b d : ℕ) :
    foldedStem h a b d = tallyAt (a:=a) (b:=b) (d:=d) 0 1 (bothVisible h 0 1) := by
  simp only [foldedStem,packed_joint,signed_stem,Int.toNat_natCast]

theorem stem_price {h : Job} (H : GoodJob h) (hm : a+b+d ≤ 6)
    (m n : ℕ) (h₁ : 0 < m) (h₂ : 0 < n) (h₃ : m ≤ 6) :
    Live.End.field 88 (foldedStem h a b d) (m+7*n) =
      Live.End.field 88 (tallyMasks h 1 a b d) (m+7*n) := by
  rw [stem_eq,show tallyMasks h 1 a b d = terminalCell h 1 a b d from tallyMasks_eq H 1 _ _ _,
    cell_ok H,folded_eq,tally_count _ _ _ hm m n h₃,tally_count _ _ _ hm m n h₃]
  exact sib_count H a b d m n h₁ h₂

end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Both sibling masks range over the first
-- four indices. Evaluate only positive entries of the resulting row.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def code (_e : ℕ) := range 4

theorem code_sub (e : ℕ) : code e ⊆ encoded e := by
  rw [code,encoded]; decide

theorem stem_sum (e : ℕ) (f : Finset ℕ → ℤ) :
    alt (stem e) f = ∑ s ∈ code e, (-1:ℤ)^(depths s).card * f (depths s) := by
  have R : (range 4).image depths = ((range 3).erase 2).powerset := by decide
  have I : Set.InjOn depths ↑(range 4) := card_image_iff.mp
      (show ((range 4).image depths).card = (range 4).card by decide)
  rw [code,stem,axes,alt,← R,sum_image I]

def stemMasks (C : MixedBank) (h : Job) (a b d : ℕ) :=
  Int.toNat (∑ s ∈ code h.1, (-1:ℤ)^(depths s).card *
    ∑ t ∈ code h.2, (-1:ℤ)^(depths t).card *
      ↑(inspectPower (C h 1 s t) a b * summary 1 d (depths s) (depths t)))

theorem stem_read {h : Job} (H : GoodJob h) {a b d : ℕ} (hm : a+b ≤ 6) :
    stemMasks allMixed h a b d = foldedStem h a b d := by
  rw [stemMasks,foldedStem,stem_sum]
  apply congrArg Int.toNat
  refine sum_congr rfl fun s hs => ?_
  apply congrArg (_ * ·)
  rw [stem_sum]
  refine sum_congr rfl fun t ht => ?_
  have S := encoded_ok H.1 (code_sub _ hs)
  have T := encoded_ok H.2 (code_sub _ ht)
  let l : Fin 8 := 1
  have E := inspect_eq (h:=h) (l:=l) (by decide) S T hm
  have K : l.val = 1 := rfl
  rw [K] at E
  have G := summary_eq l d (depths s) (depths t)
  rw [K,near_eq] at G
  rw [allMixed,E,G]
  have C := price_ok (h:=h) l S T a b
  rw [K] at C
  rw [C]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Propose the two-rank moment tables and
-- compare them to the masked kernels before reading any coefficients.
-- Uses Pair54.Split.proofTable from the credited S54W.Project.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54 Pair54.Row.Live High.Cache High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

def priceBy (m : Bool) (x y : Cube) (d : ℕ) :=
  if d = 1 then atOne findAt m x y else if d = 2 then atTwo findAt m x y
  else atFour findAt m x y

def edgeCount (d : ℕ) := if d = 1 then 4 else 8

abbrev ReadBank := List (List ℕ)

def item (v : ReadBank) (s t : ℕ) := (v.getD s []).getD t 0

noncomputable def testLine (v : ReadBank) (e f d s : ℕ) :=
  scan (edgeCount d) fun t => Nat.beq (bladeBank (e,f) d s t) (item v s t)

theorem edge_cases : edgeCount 1 = 4 ∧ edgeCount 2 = 8 ∧ edgeCount 4 = 8 := by decide

end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Apply the symbolic scan before specializing
-- to the two-rank kernel.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54 Pair54.Row.Live High.Cache High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem fetch (f g : ℕ → ℕ) {n : ℕ} (H : scan n (fun j => Nat.beq (f j) (g j)) = true)
    {t : ℕ} (ht : t < n) : f t = g t := by
  have E := scanned H ht
  exact Nat.eq_of_beq_eq_true E

theorem read_line {v : ReadBank} {e f d s : ℕ} (H : testLine v e f d s = true)
    {t : ℕ} (ht : t < edgeCount d) : allMixed (e,f) d s t = item v s t := by
  rw [← blade_bank]
  exact fetch (bladeBank (e,f) d s) (item v s) H ht

end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Group the checked lines without unfolding
-- their large numeral proposals in later proofs.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54 Pair54.Row.Live High.Cache High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def Lines (e f d : ℕ) (v : ReadBank) :=
  ∀ s < edgeCount d, ∀ t < edgeCount d, allMixed (e,f) d s t = item v s t

theorem lines4 {v : ReadBank} {e f : ℕ}
    (a : testLine v e f 1 0 = true) (b : testLine v e f 1 1 = true)
    (c : testLine v e f 1 2 = true) (d : testLine v e f 1 3 = true) :
    Lines e f 1 v := by
  intro s hs t ht
  change s < 4 at hs
  interval_cases s
  · exact read_line a ht
  · exact read_line b ht
  · exact read_line c ht
  · exact read_line d ht

theorem lines8 {v : ReadBank} {e f d : ℕ}
    (a : testLine v e f d 0 = true) (b : testLine v e f d 1 = true)
    (c : testLine v e f d 2 = true) (g : testLine v e f d 3 = true)
    (h : testLine v e f d 4 = true) (i : testLine v e f d 5 = true)
    (j : testLine v e f d 6 = true) (k : testLine v e f d 7 = true) :
    Lines e f d v := by
  intro s hs t ht
  have B : s < 8 := lt_of_lt_of_le hs (by unfold edgeCount; split <;> decide)
  interval_cases s
  · exact read_line a ht
  · exact read_line b ht
  · exact read_line c ht
  · exact read_line g ht
  · exact read_line h ht
  · exact read_line i ht
  · exact read_line j ht
  · exact read_line k ht

end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Both types of distance use the same
-- inspected moments, with the smaller support for siblings.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def recovered (v : ReadBank) (h : Job) (l a b d : ℕ) :=
  if l = 1 then stemMasks (fun _ _ => item v) h a b d
  else readMasks (fun _ _ => item v) h l a b d

theorem reach_four {e s : ℕ} (h : s ∈ code e) : s < 4 := by
  exact mem_range.mp h

theorem reach_eight {e s : ℕ} (h : s ∈ encoded e) : s < 8 := by
  exact mem_range.mp h

theorem recover_one {v : ReadBank} {h : Job} {a b d : ℕ}
    (H : GoodJob h) (V : Lines h.1 h.2 1 v) (hm : a+b ≤ 6) :
    recovered v h 1 a b d = foldedStem h a b d := by
  rw [← stem_read H hm, recovered,if_pos rfl,stemMasks,stemMasks]
  apply congrArg Int.toNat
  refine sum_congr rfl fun s hs => ?_
  apply congrArg (_ * ·)
  refine sum_congr rfl fun t ht => ?_
  have E : allMixed h 1 s t = item v s t := V s (reach_four hs) t (reach_four ht)
  rw [E]

theorem recover_other {v : ReadBank} {h : Job} {a b d : ℕ} {l : Fin 8}
    (H : GoodJob h) (V : Lines h.1 h.2 l.val v) (hm : a+b ≤ 6)
    (hl : l ≠ 0) (hx : l.val ≠ 1) :
    recovered v h l.val a b d = tallyMasks h l.val a b d := by
  rw [← read_masks H hl hm,recovered,if_neg hx,readMasks,readMasks]
  apply congrArg Int.toNat
  refine sum_congr rfl fun s hs => ?_
  apply congrArg (_ * ·)
  refine sum_congr rfl fun t ht => ?_
  rw [Lines,edgeCount,if_neg hx] at V
  have E : allMixed h l.val s t = item v s t := V s (reach_eight hs) t (reach_eight ht)
  rw [E]

theorem recover_positive {v : ReadBank} {h : Job} {a b d m n : ℕ} {l : Fin 8}
    (H : GoodJob h) (V : Lines h.1 h.2 l.val v) (hm : a+b+d ≤ 6)
    (hl : l ≠ 0) (h₁ : 0 < m) (h₂ : 0 < n) (h₃ : m ≤ 6) :
    End.field 88 (recovered v h l.val a b d) (m+7*n) =
      End.field 88 (tallyMasks h l.val a b d) (m+7*n) := by
  by_cases hx : l.val = 1
  · rw [hx] at V ⊢
    rw [recover_one H V (by omega)]
    exact stem_price H hm m n h₁ h₂ h₃
  · rw [recover_other H V (by omega) hl hx]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Dispatch the two required orientations
-- before inspecting positive hit counts. Both are exact integers.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

abbrev Batch := ℕ → ℕ → ℕ → ReadBank

def tier (v : Batch) (k e f t l a b d : ℕ) :=
  if k = 1 then
    force (recovered (v 0 e l) (0,e) l a b d) fun x =>
    force (recovered (v e 0 l) (e,0) l a b d) fun y => massAt tagScore k t x y
  else force (recovered (v e f l) (e,f) l a b d) fun x => massAt tagScore k t x x

def ready (k e f : ℕ) (D : ℕ → ℕ → Prop) : Prop :=
  if k = 1 then D 0 e ∧ D e 0 else D e f

theorem reached {v : Batch} {k e f a b d : ℕ} {l : Fin 8} (hl : l ≠ 0)
    (F : ready k e f fun i j => Lines i j l.val (v i j l.val))
    (hm : a+b+d ≤ 6) (he : e = 8 ∨ e = 9) (hf : k ≠ 1 → f = 8 ∨ f = 9) (t : ℕ) :
    tier v k e f t l.val a b d = subtotalAt tagScore k e f t l.val a b d := by

  have aux (m n : ℕ) :
      GoodJob (job k e f m n) ∧
      (let h := job k e f m n; Lines h.1 h.2 l.val (v h.1 h.2 l.val)) := by
    by_cases hk : k = 1
    · simp only [ready,hk,if_true] at F
      by_cases h : n < m <;> simp [job,hk,h,GoodJob,he,F.1,F.2]
    · simp only [ready,if_neg hk] at F
      simp [job,hk,GoodJob,he,hf hk,F]
  have E (m n : ℕ) (h₃ : m ≤ 6) :
      let h := job k e f m n
      End.field 88 (recovered (v h.1 h.2 l.val) h l.val a b d) (m+7*n) *
        valueAt tagScore k t m n =
      End.field 88 (tallyMasks h l.val a b d) (m+7*n) * valueAt tagScore k t m n := by
    by_cases Y : 0 < m ∧ 0 < n
    · exact congrArg (· * _) (recover_positive (aux m n).1 (aux m n).2 hm hl Y.1 Y.2 h₃)
    · simp only [valueAt,if_neg (show ¬(0 < m ∧ 0 < n ∧ tagScore (max m n) = t) from fun h => Y ⟨h.1,h.2.1⟩),mul_zero]
  rw [tier,subtotalAt]
  split
  next hk =>
    rw [Radix.force_eq,Radix.force_eq,massAt]
    refine sum_congr rfl fun m hm => sum_congr rfl fun n _ => ?_
    have T := E m n (Nat.le_of_lt_succ (mem_range.mp hm))
    by_cases h : n < m <;> simpa only [job,if_pos hk,h,if_true,if_false] using T
  next hk =>
    rw [Radix.force_eq,massAt]
    refine sum_congr rfl fun m hm => sum_congr rfl fun n _ => ?_
    simpa only [job,if_neg hk,ite_self] using E m n (Nat.le_of_lt_succ (mem_range.mp hm))

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Replay any checked collection of row
-- proposals under the original denominator and score selector.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def compiled (v : Batch) (k : ℕ) : Matrix := fun e f t a b d =>
  let w (l) := tier v k (opposite e) (opposite f) t l a b d
  if carries t then 2^190 * (w 1 + 2*w 2 + 4*w 4) / fullDen a b d else 0

def Available (v : Batch) (i j : ℕ) :=
  Lines i j 1 (v i j 1) ∧ Lines i j 2 (v i j 2) ∧ Lines i j 4 (v i j 4)

def Authorize (k : ℕ) (v : Batch) :=
  ∀ e f, (e = 8 ∨ e = 9) → (k ≠ 1 → f = 8 ∨ f = 9) → ready k e f (Available v)

theorem at_digit {k : ℕ} {v : Batch} (h : Authorize k v)
    {e f l : ℕ} (he : e = 8 ∨ e = 9) (hf : k ≠ 1 → f = 8 ∨ f = 9)
    (hl : l = 1 ∨ l = 2 ∨ l = 4) :
    ready k e f (fun i j => Lines i j l (v i j l)) := by
  have B (i j : ℕ) (F : Available v i j) : Lines i j l (v i j l) := by
    rcases hl with rfl|rfl|rfl
    · exact F.1
    · exact F.2.1
    · exact F.2.2
  have T := h e f he hf
  unfold ready at T ⊢
  split_ifs at T ⊢
  · exact ⟨B _ _ T.1,B _ _ T.2⟩
  · exact B _ _ T

theorem issued {v : Batch} {k : ℕ} (H : Authorize k v) :
    Certified tagScore k (compiled v k) := by
  intro e f ho t ht a b d h hm
  have he : opposite e = 8 ∨ opposite e = 9 := by
    rcases ho.1 with h|h <;> rw [h] <;> decide
  have hf : k ≠ 1 → opposite f = 8 ∨ opposite f = 9 := by
    intro hk
    have X := ho.2
    rw [if_neg hk] at X
    rcases X with h|h <;> rw [h] <;> decide
  have E (l : Fin 8) (hl : l ≠ 0) (hx : l.val = 1 ∨ l.val = 2 ∨ l.val = 4) :
      tier v k (opposite e) (opposite f) t l.val a b d =
        banked allMixed tagScore k (opposite e) (opposite f) t l.val a b d :=
    (reached hl (at_digit H he hf hx) hm he hf t).trans
      (banked_eq _ _ _ _ _ hl (show a+b ≤ 6 by omega) he hf).symm
  have D : compiled v k e f t a b d = sparse allMixed k e f t a b d := by
    simp only [compiled,sparse,commonAnswer]
    have T (l : ℕ) (hl : l < 8) (hn : l ≠ 0) (hx : l = 1 ∨ l = 2 ∨ l = 4) :=
      E ⟨l,hl⟩ (by intro h; exact hn (congrArg Fin.val h)) hx
    rw [T 1 (by decide) (by decide) (by decide),T 2 (by decide) (by decide) (by decide),
      T 4 (by decide) (by decide) (by decide)]
  rw [D]
  exact sparse_cert k _ _ ho _ ht _ _ _ h hm

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Only four ordered jobs per power are
-- needed for all three routes and all loads.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem ready_one {v : Batch} (A : Available v 0 8) (B : Available v 8 0)
    (C : Available v 0 9) (D : Available v 9 0) : Authorize 1 v := by
  intro e f he _
  rw [ready,if_pos rfl]
  rcases he with rfl|rfl
  · exact ⟨A,B⟩
  · exact ⟨C,D⟩

theorem ready_two {v : Batch} (A : Available v 8 8) (B : Available v 8 9)
    (C : Available v 9 8) (D : Available v 9 9) : Authorize 2 v := by
  intro e f he hf
  have K : (2:ℕ) ≠ 1 := by decide
  rw [ready,if_neg K]
  rcases he with rfl|rfl <;> rcases hf K with rfl|rfl
  · exact A
  · exact B
  · exact C
  · exact D

def collectJobs (A B C D : ℕ → ReadBank) : Batch :=
  fun i j => if i=8 then (if j=8 then A else B) else (if j=8 then C else D)

def collectSolo (A B C D : ℕ → ReadBank) : Batch :=
  fun i j => if i=0 then (if j=8 then A else C) else (if i=8 then B else D)

def links (A B C : ReadBank) := fun d : ℕ => if d=1 then A else if d=2 then B else C

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Store five occupied positions as an
-- ordinary short array. Their interpretation elsewhere is zero.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54 Pair54.Row.Live High.Cache High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

abbrev Fees := List (List (List (List ℕ)))

def amountAt (A : Fees) (t a b d : ℕ) :=
  if carries t then
    let r := if t = 3 then 0 else if t = 4 then 1 else if t = 6 then 2
      else if t = 9 then 3 else 4
    (((A.getD a []).getD b []).getD d []).getD r 0
  else 0

def sameFive (A : Fees) (M : Matrix) (e f a b d : ℕ) :=
  let check := fun i => Nat.beq (amountAt A i a b d) (M e f i a b d)
  check 3 && check 4 && check 6 && check 9 && check 22

def checkPiece (A : Fees) (M : Matrix) (e f a : ℕ) :=
  scan (7-a) fun b => scan (7-a-b) fun d =>
    if a+b = 0 then true else sameFive A M e f a b d

def Agrees (A : Fees) (M : Matrix) (e f : ℕ) :=
  ∀ a b d, 0 < a+b → a+b+d ≤ 6 → ∀ t, amountAt A t a b d = M e f t a b d

theorem on_five {A : Fees} {v : Batch} {e f k a b d : ℕ}
    (h : sameFive A (compiled v k) e f a b d = true) (t : ℕ) :
    amountAt A t a b d = compiled v k e f t a b d := by

  by_cases ht : carries t = true
  · simp only [carries,Bool.or_eq_true,beq_iff_eq] at ht
    simp only [sameFive,Bool.and_eq_true] at h
    rcases ht with (((rfl|rfl)|rfl)|rfl)|rfl
    · exact Nat.eq_of_beq_eq_true h.1.1.1.1
    · exact Nat.eq_of_beq_eq_true h.1.1.1.2
    · exact Nat.eq_of_beq_eq_true h.1.1.2
    · exact Nat.eq_of_beq_eq_true h.1.2
    · exact Nat.eq_of_beq_eq_true h.2
  · simp only [compiled,amountAt,if_neg ht]

theorem on_grid {A : Fees} {v : Batch} {e f k : ℕ}
    (H : ∀ a < 7, checkPiece A (compiled v k) e f a = true) :
    Agrees A (compiled v k) e f := by
  intro a b d ha hm t
  have E := H a (by omega)
  rw [checkPiece] at E
  have F := scanned E (show b < 7-a by omega)
  have G := scanned F (show d < 7-a-b by omega)
  rw [if_neg ha.ne'] at G
  exact on_five G t

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Construct tentative guest prices by exact
-- occupancy. Each of the proposed totals still needs a kernel comparison.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

def prows (l D : ℕ) : Array (Array ℕ) := Id.run do
  let mut A := Array.replicate 256 0
  A := A.set! 0 1
  let mut v := #[A]
  for _ in [:D] do
    let mut C := Array.replicate 256 0
    for i in [:256] do
      let z := A[i]!
      if z != 0 then
        for j in [:8] do
          let k := i ||| (1 <<< j)
          C := C.set! k (C[k]! + z * limb j l)
    A := C
    v := v.push C
  return v

def codeGroup (s p : ℕ) : ℕ :=
  (if s.testBit 0 && decide (p ≥ 4) then 1 else 0) +
  (if s.testBit 1 && (p == 2 || p == 3) then 2 else 0) +
  (if s.testBit 2 && p == 1 then 4 else 0)

def approved (s r w : ℕ) : Bool := Id.run do
  let mut D : ℕ := 0
  for i in [:8] do
    if !w.testBit i then D := D ||| codeGroup s (i ^^^ r)
  return D == s

def pathWeights (l : ℕ) : Array (Array (Array ℕ)) := Id.run do
  let ps := prows l 6
  let mut rows := #[]
  for s in [:edgeCount l] do
    let mut row := #[]
    for t in [:edgeCount l] do
      let mut outputs := Array.replicate 7 0
      for w in [:256] do
        if approved s 0 w && approved t l w then
          for i in [:7] do outputs := outputs.set! i (outputs[i]! + (ps[i]!)[w]!)
      row := row.push outputs
    rows := rows.push row
  return rows

def selectPower (x a b : ℕ) :=
  ((x >>> (3840*(a+7*b))) % 2^3840) / multi (b,a)

theorem power_at (x a b : ℕ) :
    selectPower x a b = inspectPower x a b := by rfl

end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Coalesce identical price pairs before
-- forming any large numeral. Every result is verified via testLine.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

def ppPrice (x y : ℕ) := ((y <<< 26880) + (x <<< 3840) + 1)^6

theorem pp_price (x y : ℕ) : ppPrice x y = powers (2^3840) x y := by
  simp only [ppPrice,powers,Nat.shiftLeft_eq,←pow_mul]
  congr 1
  rw [show (3840:ℕ)*7=26880 by decide]
  ac_rfl

def provision (e f d s t : ℕ) : ℕ := Id.run do
  if s == 7 || t == 7 then return 65536
  let mut map : Std.HashMap (ℕ × ℕ) ℕ := {}
  let xs := if d == 2 then projected e s t else compactBook e s
  let ys := if d == 2 then projected f t s else compactBook f t
  for x in xs do
    for y in ys do
      let k := (priceBy false x.1 y.1 d, priceBy true x.1 y.1 d)
      map := map.insert k (map.getD k 0 + x.2*y.2)
  let mut z := 0
  for (h,n) in map do z := z + n * ppPrice h.1 h.2
  return z

def offerTable (e f d : ℕ) : ReadBank :=
  (List.range (edgeCount d)).map fun s =>
    (List.range (edgeCount d)).map fun t => provision e f d s t

elab "lateColumns " name:ident e:num f:num d:num : command =>
  Split.proofTable name.getId (offerTable e.getNat f.getNat d.getNat)

end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. Proposal of the five nonzero score positions
-- by direct integer summation of hit-count histograms.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

abbrev GTable := Array (Array (Array ℕ))

def proposeJoint (v : ReadBank) (_e _f l a b d : ℕ) (g : GTable) : ℕ := Id.run do
  let mut z : ℤ := 0
  let S := edgeCount l
  let T := edgeCount l
  for s in [:S] do
    for t in [:T] do
      let x : ℤ := ↑(selectPower (item v s t) a b * ((g[s]!)[t]!)[d]!)
      let signed := (s == 1 || s == 2 || s == 4 || s == 7) !=
        (t == 1 || t == 2 || t == 4 || t == 7)
      z := if signed then z-x else z+x
  return z.toNat

def offerRate (k i j : ℕ) :=
  if k == 1 then baseRate (min i j) * rateDen else baseRate i * baseRate j

def offerRow (k a b d : ℕ) (L R : Array ℕ) : List ℕ := Id.run do
  let mut output := Array.replicate 5 0
  for m in [1:7] do
    for n in [1:7-m] do
      let tag := max m n
      let p := 5 - tag
      let V := if n < m then L else R

      let cell := fun z : ℕ => (z >>> (88*(m+7*n))) % (2^88)
      let cost := cell V[0]! + 2 * cell V[1]! + 4 * cell V[2]!
      output := output.set! p (output[p]! + cost * offerRate k m n)
  return output.toList.map fun x => (x <<< 190) / (rateDen^2 * 2048^(a+b) * 8^d * 65536)

def makeFees (k e f : ℕ) : List (List (List (List ℕ))) := Id.run do
  let L : ℕ × ℕ := if k==1 then (0,17-e) else (17-e,17-f)
  let R : ℕ × ℕ := if k==1 then (17-e,0) else (17-e,17-f)
  let ds := #[1,2,4]
  let g := ds.map pathWeights
  let ls := ds.map fun l => offerTable L.1 L.2 l
  let rs := if k==1 then ds.map fun l => offerTable R.1 R.2 l else ls
  let row := fun a b d (v : Array ReadBank) (h : ℕ × ℕ) =>
    (#[0,1,2] : Array ℕ).map fun i => proposeJoint v[i]! h.1 h.2 ds[i]! a b d g[i]!
  return (List.range 7).map fun a =>
    (List.range (7-a)).map fun b =>
      (List.range (7-a-b)).map fun d =>
        offerRow k a b d (row a b d ls L) (row a b d rs R)

elab "lateFees " name:ident k:num e:num f:num : command =>
  Split.proofTable name.getId (makeFees k.getNat e.getNat f.getNat)

theorem markers : tagScore 1 = 22 ∧ tagScore 2 = 9 ∧ tagScore 3 = 6 ∧
    tagScore 4 = 4 ∧ tagScore 5 = 3 := by decide

end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
