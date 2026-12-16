-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Cuts10
import ShrincsGolfCandidate.S54W.Local16
import ShrincsGolfCandidate.S54W.WideEnd17
import ShrincsGolfCandidate.Match.CodeWPathFracAll
import ShrincsGolfCandidate.Match.CodeWSheetSplit

/-! The two round-one books use the same middle state. The first two
rounds keep separate cut records, including the U16 raised rates. -/
namespace PWS
open Pair54.Row

noncomputable def S2 (q : ℕ) : P512S.St := (selected q 0).S

theorem state_eq {q i : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3) :
    (selected q i).S = S2 q := by
  interval_cases q <;> interval_cases i <;> rfl

end PWS

namespace PWS
open Pair54.Row Pair54.Local11

/-- All twelve rounds with the terminal coefficients for the 91-bit row. -/
theorem mid2_all {q : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) :
    P512S.InvP q PDW.KT (S2 q) (nextPair16 q) (nextOwn16 q) :=
  current16 lo hi

theorem mid2_route {q i : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3) :
    P512S.InvP q PDW.KT (selected q i).S (nextPair16 q) (nextOwn16 q) := by
  rw [state_eq lo hi route]
  exact mid2_all lo hi

end PWS

namespace Pair54.Local11
open Row

/-- Keep the common visitor draw, including in the case where two different
owners have the same second leaf. The mixed and wide books differ there. -/
theorem suffix_all {q i : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3) :
    suffixOK q i lo hi route := by
  by_cases ne : i = 0
  · subst i
    have sm := splitOwn16 lo hi (link16 far17 opp16)
    have hd := splitHD17 lo hi
    exact splitSuffix13 lo hi squares14 (tail14 lo hi (continuation15 hi))
      (four15 hi _ ⟨fun p t => (sm p t).1, fun p t => (sm p t).2, hd.h, hd.d⟩)
  · have hw : owners i ≠ 16 := by interval_cases i <;> first | contradiction | decide
    have sm := wideOwn16 lo hi route ne (broad16 hw wide17)
    have hd := broadHD17 lo hi route ne
    exact suffix15 (End15.moments hi) _ _ _
      ⟨fun p t => (sm p t).1, fun p t => (sm p t).2, wideUOk17 lo hi route ne, hd.h, hd.d⟩

theorem cases_all {q i : ℕ} (lo : 2 ≤ q) (hi : q ≤ 28) (route : i < 3) :
    Cases (owners i) q (selected q i) :=
  visitor_cases lo hi route (suffix_all lo hi route)

end Pair54.Local11

namespace PWK
open Pair54 Pair54.Row Pair54.Window
open ShrincsGolfCandidate.CodeW hiding PairLe SplitLe

theorem owner_route {i : ℕ} (hi : i < 3) : Lane.Route (owners i) := by
  interval_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Raw pair bound before subtracting any of the three clipping losses. -/
theorem table_pair_all {i U q : ℕ} [NeZero U] (hi : i < 3) (hu : U = owners i)
    (hq : q ≤ 28) :
    Route.PairLe U q (if q = 0 then 0 else Loss.units 320 (source7 i q).raw) := by
  by_cases z : q = 0
  · subst q
    simp only [if_true, Route.PairLe, ShrincsGolfCandidate.CodeW.avgSig, empty_path]
    simp [ShrincsGolfCandidate.CodeW.umean]
  rw [if_neg z]
  subst U
  apply pairTransport17 (owner_route hi)
  rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr z) with e|lo
  · subst q
    exact le_trans (Row.one _) (by unfold Loss.units; positivity)
  exact Local11.rawAll17 lo hq hi

end PWK

section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 512
namespace Pair54.Local11
open Row Window
open Loss (units)
noncomputable section

def active17 (r : Nat) : Bool :=
  ((r >>> 200) % 2^200 != 0 || (r >>> 400) % 2^200 != 0)

theorem restore17 {ι : Type} [Fintype ι] {x w : ι → ℚ} {rs : List Nat}
    (h : Marginal.Bins x (rs.filter active17) w) : Marginal.Bins x rs w := by
  induction rs generalizing w with
  | nil => exact h
  | cons r rs ih =>
    rw [List.filter_cons] at h
    by_cases hz : active17 r = true
    · rw [if_pos hz, Marginal.Bins] at h
      rw [Marginal.Bins]
      obtain ⟨u,hu,rest⟩ := h
      exact ⟨u,hu,ih rest⟩
    · rw [if_neg hz] at h
      have z : (r >>> 200) % 2^200 = 0 ∧ (r >>> 400) % 2^200 = 0 := by
        simpa [active17] using hz
      rw [Marginal.Bins]
      refine ⟨fun _ => 0, ?_, ?_⟩
      · rw [z.1,z.2]
        simp [Marginal.fits,Marginal.avg]
        repeat' first | constructor | positivity
      · simpa only [sub_zero] using ih h

theorem single17 {i : Nat} (hi : i < 3) :
    let U := owners i
    let s := source7 i 1
    PairLe U 1 (units 320 s.raw) ∧
    Marginal.Bins (coverage (U := U) (q := 1)) s.bins (Marginal.uniform _) ∧
    Counts s.fork (forkShare : Cost U 1) ∧
    Counts s.next2 (earlyShare : Cost U 1) ∧
    Counts s.next3 (lateShare : Cost U 1) := by
  have h : (source7 i 1).raw = 0 ∧ (source7 i 1).bins.filter active17 = [] ∧
      (source7 i 1).fork = [] ∧ (source7 i 1).next2 = [] ∧ (source7 i 1).next3 = [] := by
    interval_cases i <;> decide +kernel
  obtain ⟨r,b,f,e,l⟩ := h
  dsimp only
  rw [r,f,e,l]
  refine ⟨?_, restore17 ?_, ?_, ?_, ?_⟩
  · simpa [units] using Row.one (owners i)
  · rw [b,Marginal.Bins]
    intro i
    unfold Marginal.uniform
    positivity
  · rw [Counts]
    intros
    unfold forkShare
    split <;> norm_num
  · rw [Counts]
    intros
    unfold earlyShare
    split <;> norm_num
  · rw [Counts]
    intros
    unfold lateShare
    split <;> norm_num
end
end Pair54.Local11

namespace Pair54.Row
open ShrincsGolfCandidate.CodeW hiding PairLe SplitLe

theorem splitTransport {U q : Nat} [NeZero U] {h l p : ℚ}
    (hu : Lane.Route U) (s : SplitLe U q h l p) : Route.SplitLe U q h l p := by
  obtain ⟨w, hw, heavy, light, pairs⟩ := s
  refine ⟨fun H => w (draw17 H), fun H => hw (draw17 H), ?_, ?_, ?_⟩
  · rw [← drawEq17 hu] at heavy
    simpa only [pathEq17 hu] using heavy
  · rw [← drawEq17 hu] at light
    simpa only [pathEq17 hu] using light
  · unfold off at pairs
    rw [← drawEq17 hu] at pairs
    simpa only [pathEq17 hu] using pairs

end Pair54.Row


/-! At load one, a covered path must be the visitor's path. On that path all
digits must agree, except for an extra terminal target on the sibling leaf.
Evaluate both moments by summing multiplicities over the six word books. -/
namespace Pair54.Row.Solo
open ShrincsGolfCandidate.CodeW Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 512

abbrev RankWord := List Nat
def key (w : RankWord) := 512 * w.getD 0 0 + 32 * w.getD 1 0 + w.getD 2 0
def regular (E L : Nat) (w : RankWord) : Bool :=
  decide (w.getD 0 0 + w.getD 1 0 + w.getD 2 0 + w.getD 3 0 = E ∧
    (L < 4 → w.getD 3 0 = 0))

def extra (x y : RankWord) : Nat :=
  if x.getD 2 0 = 0 ∧ y.getD 1 0 = 12 ∧ x.getD 0 0 ≤ y.getD 0 0 then 1 else 0
def multiplicity (last : Bool) (ws : List RankWord) (y : RankWord) :=
  ((ws.map key).map fun x => if x == key y then 1 else 0).sum +
    (if last then (ws.map fun x => extra x y).sum else 0)
def total (last : Bool) (ws : List RankWord) (k : Nat) :=
  (ws.map fun y => multiplicity last ws y ^ k).sum

theorem regular_book (U : Nat) (s : Bool) (r : Fin 15) :
    (book U s r.val).all (regular (roundE r.val) (roundL r.val)) = true := by
  have a : first.all (regular 8 4) = true := by decide +kernel
  have b : raw.all (regular 9 4) = true := by decide +kernel
  have c : synth.all (regular 9 4) = true := by decide +kernel
  have d : wide.all (regular 9 4) = true := by decide +kernel
  have m : (words 2).all (regular 9 3) = true := by decide +kernel
  have z : last.all (regular 17 2) = true := by decide +kernel
  obtain ⟨j,hj⟩ := r
  change (book U s j).all (regular (roundE j) (roundL j)) = true
  interval_cases j
  · exact a
  · change (if U = 16 then (if s then synth else raw) else wide).all (regular 9 4) = true
    split_ifs <;> assumption
  rotate_left 12
  · exact z
  all_goals exact m

variable {U : Nat} {s : Bool} {r : Fin 15}
def word (U : Nat) (s : Bool) (r : Fin 15) (a : Slot r) :=
  (book U s r.val).getD a.2.val []

theorem match_key (a b : Slot r) (h : ∀ d < (if r.val < 14 then roundL r.val else 3),
    digit U s r a d ≤ digit U s r b d) : key (word U s r a) = key (word U s r b) := by
  have ok (x : Slot r) : regular (roundE r.val) (roundL r.val) (word U s r x) = true := by
    apply List.all_eq_true.mp (regular_book U s r)
    have hv : x.2.val < (book U s r.val).length := by rw [book_size]; exact x.2.isLt
    simp only [word,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hv,Option.getD_some]
    exact List.getElem_mem hv
  have A := ok a
  have B := ok b
  simp only [regular,decide_eq_true_eq] at A B
  change ∀ d < (if r.val < 14 then roundL r.val else 3),
    (word U s r a).getD d 0 ≤ (word U s r b).getD d 0 at h
  have hl : 3 ≤ (if r.val < 14 then roundL r.val else 3) := by
    unfold roundL; split_ifs <;> omega
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 : (word U s r a).getD 3 0 ≤ (word U s r b).getD 3 0 := by
    by_cases g : roundL r.val < 4
    · rw [A.2 g]; omega
    · have h14 : r.val < 14 := by
        by_contra hn
        have h2 : ¬r.val < 2 := by omega
        simp [roundL,hn,h2] at g
      apply h
      rw [if_pos h14]
      omega
  unfold key
  omega

theorem sibling_at {L x d : Nat} (hl : L = 3 ∨ L = 4) (hx : x < 2 ^ L) (hd : d < L) :
    ∃ y < 2 ^ L, agr L d x y ∧ ¬agr L (d+1) x y := by
  refine ⟨if x / 2^(L-(d+1)) % 2 = 0 then x+2^(L-(d+1)) else x-2^(L-(d+1)), ?_⟩
  rcases hl with rfl|rfl <;> interval_cases d <;>
    norm_num [agr] <;> split <;> omega

theorem same_leaf {v : Visitors U 1} {b : Fin 1 → Slot r} {a : Slot r}
    (h : direct s v (v 0) r b a) (e : a.1 = (b 0).1) :
    key (word U s r a) = key (word U s r (b 0)) := by
  apply match_key (U := U) (s := s) a (b 0)
  intro d hd
  rcases h.2 d hd with ⟨i,_,hh⟩ | ⟨hr,all⟩
  · rw [Subsingleton.elim i (0 : Fin 1)] at hh
    rcases hh with ⟨_,hn|hle⟩ | ⟨_,rfl,hz,_⟩
    · exact (hn (by simp [agr,leaf,e])).elim
    · exact hle
    · rw [hz]; omega
  · rw [if_pos hr] at hd
    have hl : roundL r.val = 3 ∨ roundL r.val = 4 := by unfold roundL; split_ifs <;> omega
    obtain ⟨y,hy,hy0,hy1⟩ := sibling_at hl (lf_bound (v 0) _ hr) hd
    obtain ⟨i,hi⟩ := all y hy hy0 hy1
    rw [Subsingleton.elim i (0 : Fin 1),own] at hi
    have eq := child_inj hr (lf_bound (v 0) _ hr) hy hi
    exact (hy1 (by rw [eq]; exact rfl)).elim

theorem other_leaf {v : Visitors U 1} {b : Fin 1 → Slot 14} {a : Slot 14}
    (h : direct s v (v 0) 14 b a) (e : a.1 ≠ (b 0).1) :
    a.1.val / 2 = (b 0).1.val / 2 ∧ extra (word U s 14 a) (word U s 14 (b 0)) = 1 := by
  have part (d : Nat) (hd : d < 3) : help s (v 0) (v 0) 14 a (b 0) d := by
    rcases h.2 d hd with ⟨i,_,hh⟩ | ⟨hn,_⟩
    · rwa [Subsingleton.elim i (0 : Fin 1)] at hh
    · exact (Nat.lt_irrefl 14 hn).elim
  rcases part 2 (by decide) with ⟨ha,_⟩ | ⟨_,_,hz,ha,ht⟩
  · apply (e (Fin.ext ?_)).elim
    change a.1.val / 1 = (b 0).1.val / 1 at ha
    simpa using ha
  have h0 : digit U s 14 a 0 ≤ digit U s 14 (b 0) 0 := by
    rcases part 0 (by decide) with ⟨_,hn|hs⟩ | ⟨_,he,_⟩
    · exact (hn ha).elim
    · exact hs
    · contradiction
  exact ⟨ha,if_pos ⟨hz,ht,h0⟩⟩

theorem sum_book {ws : List RankWord} {n : Nat} (h : ws.length = n) (f : RankWord → Nat) :
    (∑ j : Fin n, f (ws.getD j.val [])) = (ws.map f).sum := by
  subst n
  have e := List.sum_ofFn (f := f ∘ ws.get)
  rw [← List.map_ofFn, List.ofFn_get] at e
  rw [e]
  apply sum_congr rfl
  intro j _
  simp [List.getD_eq_getElem?_getD, j.isLt]

abbrev N (r : Fin 15) := if r.val < 2 then 512 else 255
abbrev F (r : Fin 15) := if r.val < 14 then 1 else 4

def siblings (x y : Nat) (z : Nat) := if x ≠ y ∧ x/2 = y/2 then z else 0
theorem sum_siblings (r : Fin 15) (y : Fin (F r)) (z : Nat) :
    (∑ x : Fin (F r), siblings x.val y.val z) = if r.val = 14 then z else 0 := by
  by_cases hr : r.val = 14
  · have eq : r = 14 := Fin.ext hr
    subst r
    change (∑ x : Fin 4, siblings x.val y.val z) = z
    change Fin 4 at y
    have e : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
    rcases e with rfl|rfl|rfl|rfl <;> simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty] <;>
      norm_num [siblings,F]
  · have small : F r = 1 := if_pos (by omega)
    rw [if_neg hr]
    apply sum_eq_zero
    intro x _
    have eq : x.val = y.val := by omega
    simp [siblings,eq]

open Classical in
theorem rank_le (v : Visitors U 1) (b : Fin 1 → Slot r) (s : Bool) (j : Fin (N r)) :
    let x := (book U s r.val).getD j.val []
    let y := word U s r (b 0)
    (∑ i : Fin (F r), if @direct U 1 s v (v 0) r b (i,j) then (1 : Nat) else 0) ≤
      (if key x == key y then 1 else 0) + (if r.val = 14 then extra x y else 0) := by
  classical
  intro x y
  let c := if key x == key y then 1 else 0
  calc
    _ ≤ ∑ i : Fin (F r), ((if i = (b 0).1 then c else 0) +
        siblings i.val (b 0).1.val (extra x y)) := by
      apply sum_le_sum
      intro i _
      split
      next h =>
        by_cases eq : i = (b 0).1
        · have e : key x = key y := same_leaf h eq
          simp [c,eq,e]
        · have hr : r = 14 := by
            apply Fin.ext
            change r.val = 14
            by_contra hn
            have small : F r = 1 := if_pos (by omega)
            have h1 : i.val < 1 := lt_of_lt_of_eq i.isLt small
            have h2 : (b 0).1.val < 1 := lt_of_lt_of_eq (b 0).1.isLt small
            exact eq (Fin.ext (by omega))
          subst r
          obtain ⟨hl,he⟩ := other_leaf h eq
          have ev : i.val ≠ (b 0).1.val := fun e => eq (Fin.ext e)
          change extra x y = 1 at he
          rw [if_neg eq,siblings,if_pos ⟨ev,hl⟩,he]
      next => exact Nat.zero_le _
    _ = _ := by rw [sum_add_distrib,sum_siblings]; simp [c]

theorem frac_le (v : Visitors U 1) (b : Fin 1 → Slot r) (s : Bool) :
    frac s v (v 0) r b ≤
      (multiplicity (r.val == 14) (book U s r.val) (word U s r (b 0)) : ℚ) /
        (Fintype.card (Slot r) : ℚ) := by
  classical
  unfold frac umean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := sum_le_sum (s := univ) (fun j _ => rank_le v b s j)
  rw [sum_add_distrib, sum_book (book_size U s r) (fun x =>
    if key x == key (word U s r (b 0)) then 1 else 0)] at h
  rw [Fintype.sum_prod_type, sum_comm]
  unfold multiplicity
  rw [List.map_map]
  simp only [beq_iff_eq,Function.comp_def] at h ⊢
  by_cases hr : r.val = 14
  · simp only [if_pos hr] at h ⊢
    rw [sum_book (book_size U s r) (fun x => extra x (word U s r (b 0)))] at h
    simpa only [Function.comp_def,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using
      (Nat.cast_le (α := ℚ)).mpr h
  · simp only [if_neg hr,sum_const_zero] at h ⊢
    simpa only [Function.comp_def,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using
      (Nat.cast_le (α := ℚ)).mpr h

def localBound (U : Nat) (s : Bool) (k : Nat) (r : Fin 15) : ℚ :=
  (total (r.val == 14) (book U s r.val) k : ℚ) /
    (((F r : ℚ) * N r)^k * N r)

theorem moment_le (v : Visitors U 1) (s : Bool) (k : Nat) (r : Fin 15) :
    moment k s v (v 0) r ≤ localBound U s k r := by
  let e : Slot r ≃ (Fin 1 → Slot r) :=
    ⟨fun a _ => a,fun b => b 0,fun _ => rfl,fun _ => funext fun i => by
      rw [Subsingleton.elim i (0 : Fin 1)]⟩
  unfold moment
  rw [← umean_equiv e]
  refine (umean_mono fun a => pow_le_pow_left₀ (show 0 ≤ frac s v (v 0) r (e a) from
    umean_nonneg fun _ => by split <;> norm_num) (frac_le v (e a) s) k).trans ?_
  rw [umean_prod]
  let g := fun x => multiplicity (r.val == 14) (book U s r.val) x ^ k
  have eq := sum_book (book_size U s r) g
  have : NeZero (F r) := ⟨by unfold F; split <;> decide⟩
  change umean (Fin (F r)) (fun _ => umean (Fin (N r)) fun j =>
    ((multiplicity (r.val == 14) (book U s r.val) ((book U s r.val).getD j.val []) : ℚ) /
      (Fintype.card (Slot r) : ℚ)) ^ k) ≤ _
  rw [umean_const,umean]
  simp only [div_pow,← sum_div,div_div,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  unfold localBound total
  rw [← eq, Nat.cast_sum]
  simp only [g,Nat.cast_pow,F,N,le_refl]


/-- Count a whole run of repeated ranks at once. The keys increase strictly
between consecutive runs, so a matching key occurs in just one run. -/
abbrev Runs := List (RankWord × Nat)
def unpack (xs : Runs) := xs.flatMap fun p => List.replicate p.2 p.1
def ordered (lo : Nat) : Runs → Bool
  | [] => true
  | p :: ps => decide (lo ≤ key p.1) && ordered (key p.1 + 1) ps

theorem key_ge {xs : Runs} {lo : Nat} (h : ordered lo xs = true)
    {p : RankWord × Nat} (hp : p ∈ xs) : lo ≤ key p.1 := by
  induction xs generalizing lo with
  | nil => simp at hp
  | cons a xs ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases List.mem_cons.mp hp with rfl|e
    · exact h.1
    · exact h.1.trans ((Nat.le_succ _).trans (ih h.2 e))

theorem unpack_sum (xs : Runs) (f : RankWord → Nat) :
    ((unpack xs).map f).sum = (xs.map fun p => p.2 * f p.1).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [unpack,List.flatMap_cons,List.map_append,List.map_replicate,
      List.sum_append,List.sum_replicate,smul_eq_mul,List.map_cons,List.sum_cons] at *
    rw [ih]

def freq (xs : Runs) (w : RankWord) :=
  (xs.map fun p => p.2 * (if key p.1 == key w then 1 else 0)).sum

theorem freq_eq {xs : Runs} {lo : Nat} (h : ordered lo xs = true)
    {p : RankWord × Nat} (hp : p ∈ xs) : freq xs p.1 = p.2 := by
  induction xs generalizing lo with
  | nil => simp at hp
  | cons a xs ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases List.mem_cons.mp hp with rfl|e
    · have z : ∀ b ∈ xs, b.2 * (if key b.1 == key p.1 then 1 else 0) = 0 := by
        intro b hb
        have hne := Nat.ne_of_gt (key_ge h.2 hb)
        simp [hne]
      simp only [freq,List.map_cons,List.sum_cons,beq_self_eq_true,if_true,mul_one]
      have ze := List.map_congr_left (g := fun _ => 0) z
      rw [ze]
      simp
    · have hne := Nat.ne_of_lt (key_ge h.2 e)
      have hi := ih h.2 e
      simp only [freq] at hi ⊢
      simpa [hne] using hi

def grouped (endRound : Bool) (xs : Runs) (k : Nat) :=
  (xs.map fun p =>
    let bonus := if endRound && p.1.getD 1 0 == 12 then
      (xs.map fun b => b.2 * extra b.1 p.1).sum else 0
    p.2 * (p.2 + bonus)^k).sum

theorem grouped_eq (endRound : Bool) (xs : Runs) (k : Nat) (h : ordered 0 xs = true) :
    total endRound (unpack xs) k = grouped endRound xs k := by
  unfold total grouped
  rw [unpack_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  unfold multiplicity
  rw [List.map_map,unpack_sum,unpack_sum]
  simp only [Function.comp_def]
  have e := freq_eq h hp
  unfold freq at e
  rw [e]
  by_cases g : p.1.getD 1 0 = 12
  · simp [g,-List.getD_eq_getElem?_getD]
  · simp [extra,g,-List.getD_eq_getElem?_getD]

theorem initial_totals : total false first 1 = 3070 ∧ total false first 2 = 33554 := by
  let xs := (cwList (caps 0) 8).zip wt0
  change total false (unpack xs) 1 = 3070 ∧ total false (unpack xs) 2 = 33554
  have h : ordered 0 xs = true := by unfold xs; decide +kernel
  rw [grouped_eq _ _ _ h,grouped_eq _ _ _ h]
  unfold xs
  constructor <;> decide +kernel
theorem terminal_totals : total true last 1 = 586 ∧ total true last 2 = 1434 := by
  let xs := (cwList (caps 14) 17).zip wt14
  change total true (unpack xs) 1 = 586 ∧ total true (unpack xs) 2 = 1434
  have h : ordered 0 xs = true := by unfold xs; decide +kernel
  rw [grouped_eq _ _ _ h,grouped_eq _ _ _ h]
  unfold xs
  constructor <;> decide +kernel

def pathBound (U k : Nat) (s : Bool) : ℚ := ∏ r, localBound U s k r

theorem path_le (v : Visitors U 1) (k : Nat) (s : Bool) :
    (∏ r, moment k s v (v 0) r) ≤ pathBound U k s := by
  apply prod_le_prod _ (fun r _ => moment_le v s k r)
  intro r _
  apply umean_nonneg
  intro b
  apply pow_nonneg
  exact umean_nonneg fun _ => by split <;> norm_num

def bound (U k : Nat) : ℚ :=
  ((3*pathBound U k true + 5*pathBound U k false)/8) / (U * 2^44 : ℚ)

theorem marginal_le (hu : Lane.Route U) {k : Nat} (hk : k ≠ 0) :
    marginal U 1 k ≤ bound U k := by
  have : NeZero U := ⟨by rcases hu with rfl|rfl|rfl <;> decide⟩
  have card : Fintype.card (Pth U) = U * 2 ^ 44 := by
    have h : ∏ r : Fin 14, 2 ^ roundL r.val = 2 ^ 44 := by
      simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, prod_empty]; decide +kernel
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
    simp only [Fintype.card_fin,h]
  unfold marginal
  refine le_trans ?_ (umean_const (Visitors U 1) (bound U k)).le
  apply umean_mono
  intro v
  have vanish (s : Bool) (p : Pth U) (hp : p ≠ v 0) : ∏ r, moment k s v p r = 0 := by
    rw [← single]
    have zero (w : Ranks 1) : cov s (v,w) p = 0 := by
      by_contra hn
      exact hp (forcedCov hn)
    simp only [zero,zero_pow hk,umean_const]
  rw [umean, sum_eq_single (v 0),card]
  · unfold bound
    push_cast
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (path_le v k true) (by norm_num))
      (mul_le_mul_of_nonneg_left (path_le v k false) (by norm_num))) (by norm_num)
  · intro p _ hp
    simp [vanish true p hp,vanish false p hp]
  · simp

theorem raw_totals : total false raw 1 = 1602 ∧ total false raw 2 = 5378 := by
  let xs := (cwList (caps 1) 9).zip wt1
  change total false (unpack xs) 1 = 1602 ∧ total false (unpack xs) 2 = 5378
  have h : ordered 0 xs = true := by unfold xs; decide +kernel
  rw [grouped_eq _ _ _ h,grouped_eq _ _ _ h]
  unfold xs
  constructor <;> decide +kernel
theorem synth_totals : total false synth 1 = 1688 ∧ total false synth 2 = 5954 := by
  let xs := (cwList [5,6,7,5] 9).zip wt1Syn
  change total false (unpack xs) 1 = 1688 ∧ total false (unpack xs) 2 = 5954
  have h : ordered 0 xs = true := by unfold xs; decide +kernel
  rw [grouped_eq _ _ _ h,grouped_eq _ _ _ h]
  unfold xs
  constructor <;> decide +kernel
theorem wide_totals : total false wide 1 = 1876 ∧ total false wide 2 = 7172 := by
  let xs := (cwList [7,7,6,3] 9).zip wt1Wide
  change total false (unpack xs) 1 = 1876 ∧ total false (unpack xs) 2 = 7172
  have h : ordered 0 xs = true := by unfold xs; decide +kernel
  rw [grouped_eq _ _ _ h,grouped_eq _ _ _ h]
  unfold xs
  constructor <;> decide +kernel
theorem middle_totals : total false (words 2) 1 = 1445 ∧ total false (words 2) 2 = 8571 := by
  let xs := (cwList (caps 2) 9).zip wtM
  change total false (unpack xs) 1 = 1445 ∧ total false (unpack xs) 2 = 8571
  have h : ordered 0 xs = true := by unfold xs; decide +kernel
  rw [grouped_eq _ _ _ h,grouped_eq _ _ _ h]
  unfold xs
  constructor <;> decide +kernel

def numbers (U : Nat) (s : Bool) (r : Nat) : Nat × Nat :=
  if r = 0 then (3070,33554) else if r = 1 then
    (if U = 16 then (if s then (1688,5954) else (1602,5378)) else (1876,7172))
  else if r < 14 then (1445,8571) else (586,1434)

theorem totals (U : Nat) (s : Bool) (r : Fin 15) :
    total (r.val == 14) (book U s r.val) 1 = (numbers U s r.val).1 ∧
    total (r.val == 14) (book U s r.val) 2 = (numbers U s r.val).2 := by
  obtain ⟨j,hj⟩ := r
  dsimp only
  interval_cases j
  · exact initial_totals
  · unfold book numbers
    simp only [Nat.one_ne_zero,if_false,if_true]
    by_cases h : U = 16
    · rw [if_pos h,if_pos h]
      cases s
      · exact raw_totals
      · exact synth_totals
    · rw [if_neg h,if_neg h]
      exact wide_totals
  rotate_left 12
  · exact terminal_totals
  all_goals exact middle_totals

def boundNum (U k : Nat) : ℚ :=
  let prod := fun s => ∏ r : Fin 15,
    ((if k = 1 then (numbers U s r.val).1 else (numbers U s r.val).2 : Nat) : ℚ) /
      (((F r : ℚ) * N r)^k * N r)
  ((3*prod true + 5*prod false)/8) / (U * 2^44 : ℚ)

theorem boundNum_eq (U k : Nat) (hk : k = 1 ∨ k = 2) : bound U k = boundNum U k := by
  have eq (s : Bool) (r : Fin 15) : total (r.val == 14) (book U s r.val) k =
      if k = 1 then (numbers U s r.val).1 else (numbers U s r.val).2 := by
    rcases hk with rfl|rfl
    · exact (totals U s r).1
    · exact (totals U s r).2
  simp only [bound,pathBound,localBound,eq,boundNum]

open Window Loss in
theorem ceilings {i : Nat} (hi : i < 3) :
    marginal (owners i) 1 1 ≤ units 200 (source7 i 1).mean ∧
    marginal (owners i) 1 2 ≤ units 232 (source7 i 1).sec := by
  have u := PWK.owner_route hi
  refine ⟨(marginal_le u (by decide : 1 ≠ 0)).trans ?_,
    (marginal_le u (by decide : 2 ≠ 0)).trans ?_⟩
  · rw [boundNum_eq _ _ (.inl rfl)]
    interval_cases i <;> simp only [boundNum,Fin.prod_univ_succ,Finset.univ_eq_empty,prod_empty] <;>
      decide +kernel
  · rw [boundNum_eq _ _ (.inr rfl)]
    interval_cases i <;> simp only [boundNum,Fin.prod_univ_succ,Finset.univ_eq_empty,prod_empty] <;>
      decide +kernel

end Pair54.Row.Solo

namespace Pair54.Local11
open Row Window
open Loss (units)

/-- The nontrivial loads need both moment ceilings, the active bins and
all three loss counts. The one-visitor case is discharged separately. -/
def LiveMarginals : Prop :=
  ∀ i < 3, ∀ q, 2 ≤ q → q ≤ 28 →
    let U := owners i
    let s := source7 i q
    marginal U q 1 ≤ units 200 s.mean ∧ marginal U q 2 ≤ units 232 s.sec ∧
    Marginal.Bins (coverage (U := U) (q := q)) (s.bins.filter active17) (Marginal.uniform _) ∧
    Counts s.fork (forkShare : Cost U q) ∧
    Counts s.next2 (earlyShare : Cost U q) ∧
    Counts s.next3 (lateShare : Cost U q)

theorem all_marginals (h : LiveMarginals) : Marginals17 := by
  intro i hi j hj
  cases j with
  | zero =>
    obtain ⟨m,v⟩ := Solo.ceilings hi
    exact ⟨m,v,(single17 hi).2⟩
  | succ j =>
    obtain ⟨m,v,b,rest⟩ := h i hi _ (by omega) hj
    exact ⟨m,v,restore17 b, rest⟩

theorem valid_table (h : Marginals17) : Row.Valid dataNew := by
  apply Local11.routes
  intro i hi j hj
  obtain ⟨m,v,b,f,e,l⟩ := h i hi j hj
  exact ⟨m,v,b,fun lo => cases_all lo hj hi,f,e,l⟩

end Pair54.Local11
end

namespace PWK
open ShrincsGolfCandidate.CodeW Pair54 Pair54.Local11

def ColumnBound (U i : ℕ) [NeZero U] : Prop :=
  ∀ q ≤ 28, Route.SplitLe U q (Sheet.at2 SheetSplit.Hc i q / 2^140)
    (Sheet.at2 SheetSplit.Lc i q / 2^165) (Sheet.at2 SheetSplit.Pu i q / 2^320)

theorem split_column {U i : ℕ} [NeZero U] (hi : i < 3) (hu : U = Row.owners i)
    (hv : Row.Valid Window.dataNew) : ColumnBound U i := by
  intro q hq
  cases q with
  | zero => exact SheetSplit.split_zero i U
  | succ j =>
    simp only [SheetSplit.Hc, SheetSplit.Lc, SheetSplit.Pu, SheetSplit.column_succ]
    subst U
    exact Row.splitTransport (owner_route hi) (hv i hi j hq)

/-- The three bounds use exactly the rows consumed by the window sums. -/
theorem table_split_all (h : LiveMarginals) :
    ColumnBound 16 0 ∧ ColumnBound 32 1 ∧ ColumnBound 64 2 := by
  have v := valid_table (all_marginals h)
  exact ⟨split_column (by decide) rfl v, split_column (by decide) rfl v,
    split_column (by decide) rfl v⟩

end PWK

namespace ShrincsGolfCandidate.CodeW
open Pair54 Pair54.Row Pair54.Local11

/-- Beyond the clipped part, reuse an upper bound at the next certified load. -/
def nextLoad (q : ℕ) : ℕ :=
  if q ≤ 44 then q else if q ≤ 48 then 48 else if q ≤ 52 then 52
  else if q ≤ 56 then 56 else if q ≤ 64 then 64 else 128

noncomputable def meanNum (upper : ℕ → ℕ → ℕ) (i q : ℕ) : ℕ :=
  if q = 0 then 0 else if q ≤ 28 then (Window.source7 i q).mean else upper i (nextLoad q)

def HighMeans (upper : ℕ → ℕ → ℕ) : Prop :=
  ∀ i < 3, ∀ q, (29 ≤ q ∧ q ≤ 44) ∨ q ∈ [48,52,56,64,128] →
    marginal (Row.owners i) q 1 ≤ Loss.units 200 (upper i q)

theorem Route.direct_mono {U : ℕ} {S T : Set Choice} (h : S ⊆ T) :
    Route.covDir U S ≤ Route.covDir U T := by
  apply umean_mono
  intro t
  have grow : Route.coveredD U S t → Route.coveredD U T t := by
    intro ht
    have growOpen : ∀ r o, opened U S r o → opened U T r o := by
      rintro r o ⟨i,hi,e⟩
      exact ⟨i,h hi,e⟩
    refine ⟨fun r hr => ⟨fun d hd => ?_, (ht.1 r hr).2.imp (growOpen _ _) (growOpen _ _)⟩,
      fun d hd => ?_⟩
    · rcases (ht.1 r hr).1 d hd with ⟨i,hi,e⟩ | a
      · exact .inl ⟨i,h hi,e⟩
      · exact .inr fun x hx h1 h2 => growOpen _ _ (a x hx h1 h2)
    · obtain ⟨i,hi,e⟩ := ht.2 d hd
      exact ⟨i,h hi,e⟩
  split_ifs with a b <;> first | exact (b (grow a)).elim | norm_num

theorem Route.mean_mono {U q r : ℕ} {m : ℚ} (e : q ≤ r) (hr : Route.MeanLe U r m) :
    Route.MeanLe U q m := by
  have step (k : ℕ) : avgSig k (Route.covDir U) ≤ avgSig (k+1) (Route.covDir U) := by
    unfold avgSig
    rw [← umean_equiv (Fin.consEquiv (fun _ : Fin (k+1) => Choice)), umean_prod]
    refine le_trans (le_of_eq (umean_const Choice _).symm)
      (umean_mono fun a => umean_mono fun H => Route.direct_mono ?_)
    rintro _ ⟨i,rfl⟩
    exact ⟨i.succ, by simp [Fin.consEquiv]⟩
  exact (monotone_nat_of_le_succ step e).trans hr

theorem mean_all {upper : ℕ → ℕ → ℕ} (h : LiveMarginals) (hh : HighMeans upper)
    {i q : ℕ} (hi : i < 3) (hq : q ≤ 128) :
    Route.MeanLe (Sheet.own i) q (Loss.units 200 (meanNum upper i q)) := by
  rw [show Sheet.own i = Row.owners i by interval_cases i <;> rfl]
  by_cases z : q = 0
  · subst q
    have no (s : Fin 0 → Choice) (t : Choice) : ¬ Route.coveredD (Row.owners i) (Set.range s) t := by
      have e : Set.range s = ∅ := by ext x; simp
      rw [e]
      exact fun a => Route.not_covered_empty (Route.covered_of_direct a)
    simp only [Route.MeanLe, avgSig, Route.covDir, no, if_false, umean_const]
    unfold Loss.units
    positivity
  simp only [meanNum, if_neg z]
  have hu := PWK.owner_route hi
  haveI : NeZero (Row.owners i) := ⟨by unfold Row.owners; positivity⟩
  split
  · rename_i lo
    apply meanTransport hu
    by_cases one : q = 1
    · subst q; exact (Solo.ceilings hi).1
    · exact (h i hi q (by omega) lo).1
  · rename_i lo
    have a : q ≤ nextLoad q := by unfold nextLoad; split_ifs <;> omega
    have b : (29 ≤ nextLoad q ∧ nextLoad q ≤ 44) ∨ nextLoad q ∈ [48,52,56,64,128] := by
      unfold nextLoad
      split_ifs <;> simp <;> omega
    exact Route.mean_mono a (meanTransport hu (hh i hi _ b))

structure TableFacts (upper : ℕ → ℕ → ℕ) : Prop where
  mean : ∀ i < 3, ∀ q ≤ 64,
    Route.MeanLe (Sheet.own i) q (Loss.units 200 (meanNum upper i q))
  far : ∀ i < 3, ∀ j < 3, let q := [80,96,128].getD j 0
    Route.MeanLe (Sheet.own i) q (Loss.units 200 (meanNum upper i q))
  split16 : PWK.ColumnBound 16 0
  split32 : PWK.ColumnBound 32 1
  split64 : PWK.ColumnBound 64 2

theorem tableFacts {upper : ℕ → ℕ → ℕ} (h : LiveMarginals) (hh : HighMeans upper) :
    TableFacts upper := by
  obtain ⟨a,b,c⟩ := PWK.table_split_all h
  refine ⟨fun i hi q hq => mean_all h hh hi (by omega), fun i hi j hj => ?_,a,b,c⟩
  exact mean_all h hh hi (by interval_cases j <;> decide)

end ShrincsGolfCandidate.CodeW
