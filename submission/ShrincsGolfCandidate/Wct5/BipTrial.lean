import ShrincsGolfCandidate.Wct5.BipPathHonest
import ShrincsGolfCandidate.Wct5.BipGridProbability

namespace ShrincsGolfCandidate.Wct5.BipTrial

open ShrincsGolf Codebook Wire Scheme Budgets BipPath
open scoped BigOperators

abbrev PathGrid := Fin (2^43) × BipGridProbability.ValidGrid
abbrev Pattern := HtPos ⊕ PathGrid

def Trial : Pattern → Type
  | .inl _ => Fin M_WOTS
  | .inr (_, g) => BipGridProbability.Trials g.val

instance (i : Pattern) : Fintype (Trial i) := by
  rcases i with a | ⟨p,g⟩ <;> unfold Trial <;> infer_instance

def point : (i : Pattern) → Trial i → HtPos
  | .inl idx, _ => idx
  | .inr (pos,_), x => pathIndex pos x.1

def counter : (i : Pattern) → Trial i → Nat
  | .inl _, c => c.val
  | .inr (_, _), x => x.2.val

theorem counter_lt (i : Pattern) (x : Trial i) : counter i x < M_WOTS := by
  rcases i with idx | ⟨p,g⟩
  · exact x.isLt
  · exact BipGridProbability.trial_lt g x

def htQuery (h : Hash) (seed : BitVec 128) (idx : HtPos) (c : Nat) : Query :=
  wireHWots idx.1.val (idx.2.val / 2^htHeight idx.1.val) (idx.2.val % 2^htHeight idx.1.val)
    c (canonHtCurRoot h seed idx.1.val idx.2.val)

theorem layer_counter {h : Hash} {seed : BitVec 128} {i j : HtPos} {c d : Nat}
    (hc : c < M_WOTS) (hd : d < M_WOTS) (eq : htQuery h seed i c = htQuery h seed j d) :
    i.1 = j.1 ∧ c = d := by
  have htr (x : HtPos) : x.2.val / 2^htHeight x.1.val < 2^64 := by
    have hb : ∀ l : Fin 5, htRemPosBound l.val ≤ 2^43 := by intro l; fin_cases l <;> decide
    have hp := lt_of_lt_of_le x.2.isLt (hb x.1)
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hp (by norm_num))
  have hlf (x : HtPos) : x.2.val % 2^htHeight x.1.val < 4096 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by unfold htHeight; split <;> decide)
  have hl (x : HtPos) : x.1.val < 16 := lt_trans x.1.isLt (by decide)
  have r := wireHWots_inj (hl i) (hl j) (htr i) (htr j) (hlf i) (hlf j)
    (lt_trans hc (by decide)) (lt_trans hd (by decide)) eq
  exact ⟨Fin.ext r.1, r.2.2.2.1⟩

theorem injective (h : Hash) (seed : BitVec 128) (i : Pattern) :
    Function.Injective (fun x : Trial i => htQuery h seed (point i x) (counter i x)) := by
  intro x y eq
  have r := layer_counter (counter_lt i x) (counter_lt i y) eq
  rcases i with idx | ⟨pos,g⟩
  · exact Fin.ext r.2
  · rcases x with ⟨l,c⟩
    rcases y with ⟨m,d⟩
    change l = m ∧ c.val = d.val at r
    obtain ⟨rfl,r'⟩ := r
    have : c = d := Fin.ext r'
    subst d
    rfl

theorem bridge (h : Hash) (seed : BitVec 128)
    (hits : ∀ i : Pattern, ∃ x : Trial i,
      (decodeWots (point i x).1.val (h (htQuery h seed (point i x) (counter i x)))).isSome) :
    ∀ pos, GoodPath h seed pos := by
  intro pos
  apply BipGridProbability.good_of_grid (fun l c => (decodeWots l.val (h (pathQuery h seed pos l c))).isSome)
  · intro l
    obtain ⟨c,hc⟩ := hits (.inl (pathIndex pos l))
    exact ⟨c.val,c.isLt,hc⟩
  · intro g
    exact hits (.inr (pos,g))

theorem raw_card (idx : HtPos) : Fintype.card (Trial (.inl idx)) = M_WOTS := by
  change Fintype.card (Fin M_WOTS) = M_WOTS
  simp

theorem grid_card (idx : PathGrid) : Fintype.card (Trial (.inr idx)) = 9371648 :=
  BipGridProbability.cardTrials idx.2.val

theorem pattern_card : Fintype.card PathGrid ≤ 2^68 := by
  rw [Fintype.card_prod,Fintype.card_fin]
  calc 2^43 * Fintype.card BipGridProbability.ValidGrid ≤ 2^43 * 18671940 :=
    Nat.mul_le_mul_left _ BipGridProbability.validGridCard
    _ ≤ 2^68 := by decide

end ShrincsGolfCandidate.Wct5.BipTrial
