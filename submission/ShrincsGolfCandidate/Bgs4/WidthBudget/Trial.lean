import ShrincsGolfCandidate.Bgs4.WidthBudget.Mass
namespace ShrincsGolfCandidate.Bgs4.WidthBudget
open ShrincsGolf OracleComp OracleSpec Wire Codebook Scheme Budgets
open CompactPath (pathIndex pathRem)
open scoped BigOperators ENNReal

abbrev Roots := Hash → HtPos → Node
def Stable (roots : Roots) : Prop := ∀ h h' : Hash,
  (∀ q, queryTag q < 3 → h q = h' q) → ∀ idx, roots h idx = roots h' idx

def point (i : Pattern) (x : Trial i) : HtPos := pathIndex i.1 x.1
def counter (i : Pattern) (x : Trial i) := x.2.val
theorem counter_lt (i : Pattern) (x : Trial i) : counter i x < htMaxCtr (point i x).1.val :=
  trial_lt i.2 x

def htQuery (roots : Roots) (h : Hash) (idx : HtPos) (c : Nat) : Query :=
  wireHWots idx.1.val (idx.2.val / 2^htHeight idx.1.val) (idx.2.val % 2^htHeight idx.1.val)
    c (roots h idx)

theorem layer_counter {h : Hash} {roots : Roots} {i j : HtPos} {c d : Nat}
    (hc : c < htMaxCtr i.1.val) (hd : d < htMaxCtr j.1.val) (eq : htQuery roots h i c = htQuery roots h j d) :
    i.1 = j.1 ∧ c = d := by
  have htr (x : HtPos) : x.2.val / 2^htHeight x.1.val < 2^64 := by
    have hb : ∀ l : Fin 4, htRemPosBound l.val ≤ 2^37 := by intro l; fin_cases l <;> decide
    have hp := lt_of_lt_of_le x.2.isLt (hb x.1)
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hp (by norm_num))
  have hlf (x : HtPos) : x.2.val % 2^htHeight x.1.val < 4096 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by unfold htHeight; split <;> decide)
  have hl (x : HtPos) : x.1.val < 16 := lt_trans x.1.isLt (by decide)
  have hcap : ∀ t : Fin 4, htMaxCtr t.val ≤ 2^24 := by decide
  have r := wireHWots_inj (hl i) (hl j) (htr i) (htr j) (hlf i) (hlf j)
    (hc.trans_le (hcap i.1)) (hd.trans_le (hcap j.1)) eq
  exact ⟨Fin.ext r.1, r.2.2.2.1⟩

theorem injective (roots : Roots) (h : Hash) (i : Pattern) :
    Function.Injective (fun x : Trial i => htQuery roots h (point i x) (counter i x)) := by
  intro x y eq
  have r := layer_counter (counter_lt i x) (counter_lt i y) eq
  rcases x with ⟨l,c⟩
  rcases y with ⟨m,d⟩
  change l = m ∧ c.val = d.val at r
  obtain ⟨rfl,r'⟩ := r
  have : c = d := Fin.ext r'
  subst d
  rfl


def GoodPath {β : Type} (decode : Nat → BitVec 256 → Option β) (roots : Roots)
    (h : Hash) (pos : Fin (2^37)) : Prop :=
  ∃ w : Fin 4 → Nat, (∀ l, w l < htMaxCtr l.val ∧
    (decode l.val (h (htQuery roots h (pathIndex pos l) (w l)))).isSome) ∧ ∑ l, w l / width l ≤ 12

def GoodDigestCounter (h : Hash) (sk : SecretKey) (msg : Message) : Prop :=
  ∃ c < 2^25, (decodeHMsg (h (wireHMsg c ((h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128) msg))).isSome

theorem bridge {β : Type} (decode : Nat → BitVec 256 → Option β) (roots : Roots) (h : Hash)
    (hits : ∀ i : Pattern, ∃ x : Trial i,
      (decode (point i x).1.val (h (htQuery roots h (point i x) (counter i x)))).isSome) :
    ∀ pos, GoodPath decode roots h pos := by
  intro pos
  exact good_of_grid (fun l c => (decode l.val (h (htQuery roots h (pathIndex pos l) c))).isSome)
    (fun g => hits (pos,g))
end ShrincsGolfCandidate.Bgs4.WidthBudget
