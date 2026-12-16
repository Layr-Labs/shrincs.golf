-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Moments10
import ShrincsGolfCandidate.Match.CodeWSheet
import ShrincsGolfCandidate.Match.CodeWSplitDef

/-! Interpret the path experiment using the actual owner-dependent word books.
The visitors all keep the same draw in the two factors of every pair. -/

namespace ShrincsGolfCandidate.CodeW.Route
/-- Joint fractional heavy/light path + light-pair bound at load `q`. -/
def SplitLe (U q : Nat) [NeZero U] (a b c : ℚ) : Prop :=
  ∃ wt : (Fin q → Choice) → Pth U → ℚ,
    (∀ H p, 0 ≤ wt H p ∧ wt H p ≤ 1) ∧
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => (1 - wt H p) * pathCov U (Set.range H) p) ≤ a ∧
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => (wt H p * pathCov U (Set.range H) p) ^ 2) ≤ b ∧
    umean (Fin q → Choice) (fun H => umean (Pth U) fun p => ∑ p' : Pth U,
      if p' = p then 0 else (wt H p * pathCov U (Set.range H) p) * (wt H p' * pathCov U (Set.range H) p')) ≤ c

end ShrincsGolfCandidate.CodeW.Route
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
namespace Pair54.Row
open ShrincsGolfCandidate.CodeW Finset
variable {U q : Nat}
theorem incomingLane {U : Nat} (p : Pth U) :
    lane1 (own p 1) = p.1.val / 2 % 8 := by
  have b : (p.2 0).val < 16 := (p.2 0).isLt
  change ((p.1.val * 16 + (p.2 0).val) % 512) / 32 % 8 = _
  omega

theorem incomingBook {U : Nat} (p : Pth U) (r : Fin 15) :
    wordsAt U (own p r.val) r.val = book U (lane p) r.val := by
  have a : wordsAt U (own p 1) 1 = book U (lane p) 1 := by
    unfold wordsAt book lane
    rw [incomingLane]
    by_cases h : U = 16
    · by_cases s : p.1.val / 2 % 8 < 3
      · simp only [h, s, decide_true, if_true]; rfl
      · simp only [h, s, decide_false, if_true, if_false]; rfl
    · simp only [h, if_true, if_false]; rfl
  obtain ⟨j,hj⟩ := r
  change wordsAt U (own p j) j = book U (lane p) j
  interval_cases j <;> first | exact a | rfl

def fromChoice17 (c : Choice) : Pth 64 × Tape :=
  ((c.u,fun r => c.lf ⟨r.val, by omega⟩),
    fun r => (if h : r.val < 14 then ⟨0, by simp [h]⟩
      else ⟨(c.lf 14).val, by rw [if_neg h]; exact (c.lf 14).isLt⟩,c.wd r))

def toChoice17 (p : Pth 64 × Tape) : Choice :=
  ⟨p.1.1,fun r => if h : r.val < 14 then p.1.2 ⟨r.val,h⟩ else
    ⟨(p.2 14).1.val, by have hr : r = 14 := Fin.ext (by change r.val = 14; omega)
                        rw [hr]; exact (p.2 14).1.isLt⟩,
    fun r => (p.2 r).2⟩

def bijection17 : Choice ≃ Pth 64 × Tape where
  toFun := fromChoice17
  invFun := toChoice17
  left_inv c := by
    obtain ⟨u,l,w⟩ := c
    unfold toChoice17 fromChoice17
    congr 1
    funext r
    by_cases h : r.val < 14
    · simp [h]
    · have hr : r = 14 := Fin.ext (by change r.val = 14; omega)
      subst r; rfl
  right_inv p := by
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · funext r
      simp [fromChoice17,toChoice17]
    · funext r
      refine Prod.ext (Fin.ext ?_) rfl
      by_cases h : r.val < 14
      · have b : (p.2 r).1.val < 1 := lt_of_lt_of_eq (p.2 r).1.isLt (if_pos h)
        simp [fromChoice17,h]
        omega
      · have hr : r = 14 := Fin.ext (by change r.val = 14; omega)
        subst r; rfl

theorem incomingChoice {q : Nat} (f : (Fin q → Pth 64 × Tape) → ℚ) :
    umean (Fin q → Choice) (fun d => f (fun i => fromChoice17 (d i))) =
      umean (Fin q → Pth 64 × Tape) f :=
  umean_equiv (Equiv.arrowCongr (Equiv.refl _) bijection17) f

structure Trace17 (c : Choice) (p : Pth U) (a : Tape) : Prop where
  start : c.u.val % U = p.1.val
  leaves : ∀ r : Fin 15, c.leaf r.val = leaf p r (a r)
  ranks : ∀ r : Fin 15, (c.wd r).val = (a r).2.val

variable {c t : Choice} {p v : Pth U} {a b : Tape}
theorem Trace17.owners (h : Trace17 c p a) (r : Nat) (hr : r ≤ 14) :
    owner U c r = own p r := by
  induction r with
  | zero => exact h.start
  | succ r ih =>
    have lt : r < 15 := by omega
    rw [owner, dif_pos lt, own, ih (by omega)]
    have l := h.leaves ⟨r,lt⟩
    simp only [Choice.leaf, dif_pos lt, leaf, if_pos (show r < 14 by omega)] at l
    rw [l]

theorem Trace17.digits (h : Trace17 c p a) (r : Fin 15) (d : Nat)
    (e : owner U c r.val = own v r.val) :
    c.digitAt U r.val d = digit U (lane v) r (a r) d := by
  unfold Choice.digitAt Choice.digitsAt ShrincsGolfCandidate.CodeW.digitsAt digit
  rw [dif_pos r.isLt,e,h.ranks r,incomingBook]

theorem early17 (ht : Trace17 t p a) (hc : Trace17 c v b)
    (r : Fin 15) (hr : r.val < 14) (d : Nat) :
    (owner U c r.val = owner U t r.val ∧ Route.meets U r.val d t c) ↔
    (own v r.val = own p r.val ∧ help (lane p) p v r (a r) (b r) d) := by
  have he := ht.owners r.val (by omega)
  have he' := hc.owners r.val (by omega)
  by_cases e : own v r.val = own p r.val
  · have eq := he'.trans e
    unfold Route.meets help
    simp only [he', he, ht.leaves r, hc.leaves r, ht.digits r d he, hc.digits r d eq,
      show r.val ≠ 14 by omega, false_and, or_false]
  · simp [he,he',e]

theorem last17 (ht : Trace17 t p a) (hc : Trace17 c v b) (d : Nat) :
    (owner U c 14 = owner U t 14 ∧ (meets 14 d t c ∨ d = 2 ∧ leafSent t c)) ↔
    (own v 14 = own p 14 ∧ help (lane p) p v 14 (a 14) (b 14) d) := by
  rw [ht.owners 14 (by decide), hc.owners 14 (by decide)]
  have l : t.leaf 14 = leaf p 14 (a 14) := ht.leaves 14
  have m : c.leaf 14 = leaf v 14 (b 14) := hc.leaves 14
  have x (j : Nat) : t.digit 14 j = digit U (lane p) 14 (a 14) j := by
    change ((words 14).getD (t.wd 14).val []).getD j 0 = _
    rw [ht.ranks 14]; rfl
  have y (j : Nat) : c.digit 14 j = digit U (lane p) 14 (b 14) j := by
    change ((words 14).getD (c.wd 14).val []).getD j 0 = _
    rw [hc.ranks 14]; rfl
  simp only [meets,leafSent,l,m,x,y,help,show (14 : Fin 15).val = 14 from rfl,true_and]
  rfl

variable {s : Fin q → Choice} {H : Draw U q}
def visitors17 (s : Fin q → Choice) (H : Draw U q) :=
  ∀ i, Trace17 (s i) (H.1 i) (fun r => H.2 r i)

theorem opened17 (hv : visitors17 s H) (r : Nat) (hr : r ≤ 14) (o : Nat) :
    opened U (Set.range s) r o ↔ ∃ i, own (H.1 i) r = o := by
  simp only [opened, Set.exists_range_iff, fun i => (hv i).owners r hr]

theorem before17 (hv : visitors17 s H) (ht : Trace17 t p a)
    (r : Nat) (hr : r < 14) :
    (Route.coveredAt U (Set.range s) (opened U (Set.range s)) t r ∧
       (opened U (Set.range s) r (owner U t r) ∨ opened U (Set.range s) (r+1) (owner U t (r+1)))) ↔
      direct (lane p) H.1 p ⟨r,by omega⟩ (H.2 ⟨r,by omega⟩) (a ⟨r,by omega⟩) := by
  let j : Fin 15 := ⟨r,by omega⟩
  have l : t.leaf r = lf p r := by
    have e := ht.leaves j
    simpa only [leaf,j,if_pos hr] using e
  have e (i : Fin q) (d : Nat) :
      (owner U (s i) r = owner U t r ∧ Route.meets U r d t (s i)) ↔
      own (H.1 i) r = own p r ∧ help (lane p) p (H.1 i) j (a j) (H.2 j i) d :=
    early17 ht (hv i) j hr d
  rw [and_comm]
  simp only [Route.coveredAt,Set.exists_range_iff,e]
  simp only [opened17 hv r (by omega),
    opened17 hv (r+1) (by omega),ht.owners (r+1) (by omega),ht.owners r (by omega),
    direct,hit,hr,true_implies,if_true,true_and,l,own,j]

theorem atEnd17 (hv : visitors17 s H) (ht : Trace17 t p a) :
    coveredLast U (Set.range s) t ↔ direct (lane p) H.1 p 14 (H.2 14) (a 14) := by
  simp only [coveredLast,Set.exists_range_iff,fun i => last17 ht (hv i),direct,
    show (14 : Fin 15).val = 14 from rfl,lt_self_iff_false,false_implies,true_and,
    if_false,false_and,or_false]

theorem direct17 (hv : visitors17 s H) (ht : Trace17 t p a) :
    Route.coveredD U (Set.range s) t ↔ ∀ r, direct (lane p) H.1 p r (H.2 r) (a r) := by
  unfold Route.coveredD
  rw [atEnd17 hv ht]
  constructor
  · intro h r
    by_cases hr : r.val < 14
    · exact (before17 hv ht r.val hr).mp (h.1 r.val hr)
    · have eq : r = 14 := Fin.ext (by change r.val = 14; omega)
      subst r; exact h.2
  · intro h
    exact ⟨fun r hr => (before17 hv ht r hr).mpr (h _),h _⟩

def path17 [NeZero U] (c : Choice) : Pth U :=
  (⟨c.u.val % U,Nat.mod_lt _ (NeZero.pos _)⟩,(fromChoice17 c).1.2)
theorem pathTrace17 [NeZero U] (c : Choice) : Trace17 c (path17 (U:=U) c) (fromChoice17 c).2 where
  start := rfl
  ranks _ := rfl
  leaves r := by
    by_cases h : r.val < 14
    · simp [Choice.leaf,leaf,h,lf,path17,fromChoice17]
    · have eq : r = 14 := Fin.ext (by change r.val = 14; omega)
      subst r; rfl

def draw17 [NeZero U] (s : Fin q → Choice) : Draw U q :=
  (fun i => path17 (s i),fun r i => (fromChoice17 (s i)).2 r)

theorem choiceDirect17 [NeZero U] (s : Fin q → Choice) (t : Choice) :
    Route.coveredD U (Set.range s) t ↔
      ∀ r, direct (lane (path17 (U:=U) t)) (draw17 (U:=U) s).1 (path17 (U:=U) t) r
        ((draw17 (U:=U) s).2 r) ((fromChoice17 t).2 r) :=
  direct17 (H := draw17 (U:=U) s) (fun i => pathTrace17 (s i)) (pathTrace17 t)
end Pair54.Row
namespace Pair54.Row
open ShrincsGolfCandidate.CodeW Finset
variable {U q : Nat}
noncomputable section
attribute [local instance 10] Classical.propDecidable
abbrev Tail17 := Fin 4 × ((r : Fin 15) → Fin (roundN r))
def tape17 : Tail17 ≃ Tape where
  toFun z r := (if h : r.val < 14 then ⟨0,by simp [h]⟩
      else ⟨z.1.val, by rw [if_neg h]; exact z.1.isLt⟩,z.2 r)
  invFun a := ((a 14).1,fun r => (a r).2)
  left_inv z := rfl
  right_inv a := by
    funext r
    refine Prod.ext (Fin.ext ?_) rfl
    by_cases h : r.val < 14
    · have b : (a r).1.val < 1 := lt_of_lt_of_eq (a r).1.isLt (if_pos h)
      simp [h]
      omega
    · have eq : r = 14 := Fin.ext (by change r.val = 14; omega)
      subst r; rfl

variable [NeZero U]
theorem target17 (hu : Lane.Route U) (p : Pth U) (z : Tail17) :
    Trace17 (ofPath p z.1 z.2) p (tape17 z) where
  start := by
    change p.1.val % 64 % U = p.1.val
    rw [Nat.mod_eq_of_lt (a:=p.1.val) (b:=64) (by have b := p.1.isLt; rcases hu with rfl|rfl|rfl <;> omega),
        Nat.mod_eq_of_lt p.1.isLt]
  ranks _ := rfl
  leaves r := by
    by_cases h : r.val < 14
    · simp [Choice.leaf,ofPath,leaf,h,lf]
    · have eq : r = 14 := Fin.ext (by change r.val = 14; omega)
      subst r
      change z.1.val % 4 = z.1.val
      exact Nat.mod_eq_of_lt z.1.isLt

theorem pathEq17 (hu : Lane.Route U) (s : Fin q → Choice) (p : Pth U) :
    Route.pathCov U (Set.range s) p = X (draw17 s) p := by
  unfold Route.pathCov X cov
  rw [← umean_equiv tape17]
  apply umean_congr
  intro z
  have e := direct17 (H := draw17 (U:=U) s) (s := s)
    (fun i => pathTrace17 (s i)) (target17 hu p z)
  simp only [e]

theorem drawEq17 (hu : Lane.Route U) (f : Draw U q → ℚ) :
    umean (Fin q → Choice) (fun s => f (draw17 s)) = umean (Draw U q) f :=
  by
    refine Eq.trans ?_ ((incomingChoice (q:=q) (fun d => f (samples hu q d).1)).trans (sampler hu f))
    apply umean_congr
    intro u
    congr 1

theorem pairTransport17 (hu : Lane.Route U) {B : ℚ} (h : PairLe U q B) :
    Route.PairLe U q B := by
  unfold Route.PairLe avgSig
  unfold PairLe off at h
  rw [← drawEq17 hu] at h
  simpa only [pathEq17 hu] using h

/-- Average over the initial 64 starts and forget exactly the unused high bits. -/
theorem targetMean (hu : Lane.Route U) (f : Pth U → Tape → ℚ) :
    umean Choice (fun c => f (path17 c) (fromChoice17 c).2) =
      umean (Pth U) (fun p => umean Tape (f p)) := by
  have : Nonempty (Fin (64/U)) := ⟨⟨0, by rcases hu with rfl|rfl|rfl <;> decide⟩⟩
  let g (x : Pth 64 × Tape) := f (projectPath hu x.1).1 x.2
  refine Eq.trans (umean_equiv bijection17 g) ?_
  rw [umean_prod]
  exact (umean_equiv (projectPath hu) (fun z => umean Tape (f z.1))).trans
    (umean_prod_fst (fun p => umean Tape (f p)))

theorem directMean (hu : Lane.Route U) (s : Fin q → Choice) :
    Route.covDir U (Set.range s) = umean (Pth U) (X (draw17 s)) := by
  let f (p : Pth U) (a : Tape) := if ∀ r, direct (lane p) (draw17 s).1 p r
    ((draw17 (U:=U) s).2 r) (a r) then (1 : ℚ) else 0
  refine Eq.trans ?_ (targetMean hu f)
  unfold Route.covDir
  apply umean_congr
  intro t
  simp only [f, choiceDirect17]

theorem mean_eq (hu : Lane.Route U) :
    avgSig q (Route.covDir U) = marginal U q 1 := by
  rw [← marginal_eq hu, umean_prod, ← drawEq17 hu]
  simp only [avgSig, directMean hu, pow_one]

theorem meanTransport (hu : Lane.Route U) {B : ℚ} (h : marginal U q 1 ≤ B) :
    Route.MeanLe U q B := (mean_eq hu).trans_le h

theorem empty_path (s : Fin 0 → Choice) (p : Pth U) :
    Route.pathCov U (Set.range s) p = 0 := by
  have e : Set.range s = ∅ := by ext x; simp
  rw [e]
  unfold Route.pathCov
  refine Eq.trans (umean_congr fun z =>
    if_neg (fun h => Route.not_covered_empty (Route.covered_of_direct h))) ?_
  exact umean_const _ 0

theorem empty_split (U : Nat) [NeZero U] : Route.SplitLe U 0 0 0 0 := by
  refine ⟨fun _ _ => 1, fun _ _ => ⟨zero_le_one, le_rfl⟩, ?_, ?_, ?_⟩ <;>
    simp only [empty_path] <;> simp [umean]

end
end Pair54.Row
