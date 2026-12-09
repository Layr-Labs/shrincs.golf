import ShrincsGolfCandidate.Match.SearchP
import ShrincsGolfCandidate.Match.SignerBatch

/-!
# Model of the program's search (`SearchP1.lean`)

`dI`: pairs by index, in the order of discovery. `EI`: complete list of a node, as entries. `Ok m`: the lazy phase can read `m` entries of a node, if twins
do not stop it. `stP m`: the memory of the program then. `Nf m`: no list of that memory has a twin.
-/

namespace ShrincsGolfCandidate.S2769.SearchP

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.Match (disc newp tauH prs lon lt_tauH disc_prefix mem_disc disc_map disc_nodup)

attribute [local irreducible] merkleNodeOf

/-! ### Pairs by index -/

def rI (b : Nat) (X Y : List Node) (i j : Nat) : Bool := agree b (X.getD i 0) (Y.getD j 0)
def dI (b : Nat) (X Y : List Node) (s : Nat) : List (Nat × Nat) := disc (rI b X Y) (List.range X.length) (List.range Y.length) s
/-- The two values of an index pair. -/
def vp (X Y : List Node) (p : Nat × Nat) : Node × Node := (X.getD p.1 0, Y.getD p.2 0)

theorem map_getD (X : List Node) : (List.range X.length).map (fun i => X.getD i 0) = X :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getElem?_eq_getElem h2]

section
variable (b : Nat) (X Y : List Node)

theorem disc_dI (s : Nat) : disc (agree b) X Y s = (dI b X Y s).map (vp X Y) := by
  have gen : ∀ (f g : Nat → Node) (A B : List Nat) s, disc (agree b) (A.map f) (B.map g) s = (disc (fun i j => agree b (f i) (g j)) A B s).map (Prod.map f g) := by
    intro f g A B s
    induction s with
    | zero => rfl
    | succ s ih =>
      simp only [disc, List.map_append, ih]
      congr 1
      unfold newp
      split_ifs
      · rw [List.getElem?_map]
        cases A[s / 2]? with
        | none => rfl
        | some x => simp only [Option.map_some, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.map_take, List.filter_map, List.map_map]; rfl
      · rw [List.getElem?_map]
        cases B[s / 2]? with
        | none => rfl
        | some x => simp only [Option.map_some, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.map_take, List.filter_map, List.map_map]; rfl
  have := gen (fun i => X.getD i 0) (fun i => Y.getD i 0) (List.range X.length) (List.range Y.length) s
  rw [map_getD, map_getD] at this; exact this

theorem len_dI (s : Nat) : (disc (agree b) X Y s).length = (dI b X Y s).length := by rw [disc_dI, List.length_map]
theorem nodup_dI (s : Nat) : (dI b X Y s).Nodup := disc_nodup _ _ _ List.nodup_range List.nodup_range s
theorem prefix_dI {s s' : Nat} (h : s ≤ s') : dI b X Y s <+: dI b X Y s' := disc_prefix _ _ _ h

theorem mem_dI {s : Nat} {p : Nat × Nat} (hp : p ∈ dI b X Y s) : agree b (X.getD p.1 0) (Y.getD p.2 0) = true ∧ p.1 < (s + 1) / 2 ∧ p.1 < X.length ∧
    p.2 < s / 2 ∧ p.2 < Y.length := by
  obtain ⟨h1, h2, h3⟩ := mem_disc _ _ _ _ _ hp
  rw [List.take_range, List.mem_range, lt_min_iff] at h2 h3
  exact ⟨h1, h2.1, h2.2, h3.1, h3.2⟩

theorem newP_eq (A B : List PEnt) (s : Nat) : newP b A B s = newp (rI b (A.map PEnt.v) (B.map PEnt.v)) (List.range A.length) (List.range B.length) s := by
  have e : ∀ (A : List PEnt) j, (A.map PEnt.v).getD j 0 = (A.getD j default).v := fun A j => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases A[j]? <;> rfl
  unfold newP newp
  split_ifs
  · by_cases hs : s / 2 < A.length
    · rw [List.getElem?_eq_getElem hs, List.getElem?_eq_getElem (by simpa using hs)]
      simp only [List.getElem_range, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.take_range, rI, e]
      rw [List.getD_eq_getElem _ _ hs]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]; rfl
  · by_cases hs : s / 2 < B.length
    · rw [List.getElem?_eq_getElem hs, List.getElem?_eq_getElem (by simpa using hs)]
      simp only [List.getElem_range, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.take_range, rI, e]
      rw [List.getD_eq_getElem _ _ hs]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]; rfl

/-- A half-step looks at the first entries only. -/
theorem newp_trunc {u v s : Nat} (hu : s / 2 + 1 ≤ u ∨ X.length ≤ u) (hv : (s + 1) / 2 ≤ v ∨ Y.length ≤ v) :
    newp (rI b (X.take u) (Y.take v)) (List.range (X.take u).length) (List.range (Y.take v).length) s = newp (rI b X Y) (List.range X.length) (List.range Y.length) s := by
  have g : ∀ (X : List Node) u j, j < min u X.length → (X.take u).getD j 0 = X.getD j 0 := fun X u j hj => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
  simp only [List.length_take]
  unfold newp
  split_ifs with hp
  · by_cases hs : s / 2 < X.length
    · rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simpa using hs)]
      simp only [List.getElem_range, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.take_range]
      rw [show min (s / 2) (min v Y.length) = min (s / 2) Y.length by omega]
      congr 1
      refine List.filter_congr fun j hj => ?_
      have := List.mem_range.1 hj
      unfold rI
      rw [g X u _ (by omega), g Y v j (by omega)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]; rfl
  · by_cases hs : s / 2 < Y.length
    · rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simpa using hs)]
      simp only [List.getElem_range, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.take_range]
      rw [show min (s / 2 + 1) (min u X.length) = min (s / 2 + 1) X.length by omega]
      congr 1
      refine List.filter_congr fun j hj => ?_
      have := List.mem_range.1 hj
      unfold rI
      rw [g X u _ (by omega), g Y v _ (by omega)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]; rfl

theorem dI_succ {A B : List PEnt} {u v s : Nat} (hA : A.map PEnt.v = X.take u) (hB : B.map PEnt.v = Y.take v) (hu : s / 2 + 1 ≤ u ∨ X.length ≤ u)
    (hv : (s + 1) / 2 ≤ v ∨ Y.length ≤ v) : dI b X Y (s + 1) = dI b X Y s ++ newP b A B s := by
  rw [newP_eq, hA, hB, ← List.length_map (as := A) (f := PEnt.v), ← List.length_map (as := B) (f := PEnt.v), hA, hB, newp_trunc b X Y hu hv]; rfl
end

/-! ### Entries and memories -/

section
variable (h : Hash) (c : Ctx)

abbrev XL (l : Tr) (k i : Nat) : List Node := E h c l (k - 1) (2 * i)
abbrev XR (r : Tr) (k i : Nat) : List Node := E h c r (k - 1) (2 * i + 1)
/-- Pairs by index at node `(k, i)`, after `s` half-steps and in all. -/
abbrev dt (b : Nat) (l r : Tr) (k i s : Nat) : List (Nat × Nat) := dI b (XL h c l k i) (XR h c r k i) s
abbrev dA (b : Nat) (l r : Tr) (k i : Nat) : List (Nat × Nat) := dt h c b l r k i ((XL h c l k i).length + (XR h c r k i).length)
def mkE (l r : Tr) (k i : Nat) (p : Nat × Nat) : PEnt := ⟨jv h c k i (vp (XL h c l k i) (XR h c r k i) p), p.1, p.2⟩

/-- Complete list of a node. -/
def EI : Tr → Nat → Nat → List PEnt
  | .tip r, k, i => (List.range r).map fun n => ⟨tv h c k i n, 0, 0⟩
  | .join b n l r, k, i => ((dA h c b l r k i).take n).map (mkE h c l r k i)

theorem D_eq (b : Nat) (l r : Tr) (k i : Nat) : D h c b l r k i = (dA h c b l r k i).map (vp (XL h c l k i) (XR h c r k i)) := disc_dI b _ _ _
theorem D_len (b : Nat) (l r : Tr) (k i : Nat) : (D h c b l r k i).length = (dA h c b l r k i).length := by rw [D_eq, List.length_map]
theorem EI_v : ∀ t k i, (EI h c t k i).map PEnt.v = E h c t k i
  | .tip r, k, i => by rw [EI, E, List.map_map]; rfl
  | .join b n l r, k, i => by
    rw [EI, E, List.map_map]
    change _ = ((D h c b l r k i).take n).map (jv h c k i)
    rw [D_eq, ← List.map_take, List.map_map]; rfl
theorem EI_len (t k i) : (EI h c t k i).length = (E h c t k i).length := by rw [← EI_v, List.length_map]

/-- The lazy phase can read `m` entries. -/
def Ok : Tr → Nat → Nat → Nat → Prop
  | .tip r, _, _, m => m ≤ r
  | .join b n l r, k, i, m => m ≤ n ∧ m ≤ (dA h c b l r k i).length ∧ Ok l (k - 1) (2 * i) ((ta h c b l r k i m + 1) / 2) ∧
      Ok r (k - 1) (2 * i + 1) (ta h c b l r k i m / 2)

theorem ta_zero (b : Nat) (l r : Tr) (k i : Nat) : ta h c b l r k i 0 = 0 :=
  tauH_eq _ _ _ (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
theorem Ok.mono : ∀ {t : Tr} {k i m m' : Nat}, m ≤ m' → Ok h c t k i m' → Ok h c t k i m
  | .tip _, _, _, _, _, hm, e => hm.trans e
  | .join b _ tl tr, k, i, m, m', hm, e => by
    have ht : ta h c b tl tr k i m ≤ ta h c b tl tr k i m' := tauH_mono _ _ _ hm
    exact ⟨hm.trans e.1, hm.trans e.2.1, Ok.mono (by omega) e.2.2.1, Ok.mono (by omega) e.2.2.2⟩
theorem ok_zero : ∀ t k i, Ok h c t k i 0
  | .tip _, _, _ => Nat.zero_le _
  | .join b _ l r, k, i => by
    refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
    rw [ta_zero]; exact ⟨ok_zero l _ _, ok_zero r _ _⟩
theorem Ok.le : ∀ {t : Tr} {k i m : Nat}, Ok h c t k i m → m ≤ (E h c t k i).length
  | .tip r, k, i, m, e => by rw [E, List.length_map, List.length_range]; exact e
  | .join b n l r, k, i, _, e => by
    rw [← EI_len, EI, List.length_map, List.length_take]; exact le_min e.1 e.2.1

/-- Memory of the program after `m` entries. -/
def stP : Tr → Nat → Nat → Nat → PSt
  | .tip r, k, i, m => .tip ((EI h c (.tip r) k i).take m)
  | .join b n l r, k, i, m => .join ((EI h c (.join b n l r) k i).take m) (stP l (k - 1) (2 * i) ((ta h c b l r k i m + 1) / 2))
      (stP r (k - 1) (2 * i + 1) (ta h c b l r k i m / 2)) (ta h c b l r k i m) ((dt h c b l r k i (ta h c b l r k i m)).drop m)
theorem stP_es : ∀ t k i m, (stP h c t k i m).es = (EI h c t k i).take m
  | .tip _, _, _, _ => rfl
  | .join .., _, _, _ => rfl
theorem stP_v (t k i m) : (stP h c t k i m).es.map PEnt.v = (E h c t k i).take m := by rw [stP_es, List.map_take, EI_v]
theorem stP_init : ∀ t k i, stP h c t k i 0 = PSt.init t
  | .tip _, _, _ => by rw [stP, List.take_zero]; rfl
  | .join b n l r, k, i => by rw [stP, ta_zero, List.take_zero, stP_init l, stP_init r]; rfl

/-- What the second phase needs. -/
def PreP : Tr → Nat → Nat → PSt → Prop
  | .tip r, k, i, .tip es => es.length ≤ r ∧ es = (EI h c (.tip r) k i).take es.length
  | .join b n tl tr, k, i, .join es l r s q => es.length ≤ n ∧ es = (EI h c (.join b n tl tr) k i).take es.length ∧ es.length ≤ (dt h c b tl tr k i s).length ∧
      s ≤ (XL h c tl k i).length + (XR h c tr k i).length ∧ q = (dt h c b tl tr k i s).drop es.length ∧ PreP tl (k - 1) (2 * i) l ∧ PreP tr (k - 1) (2 * i + 1) r
  | _, _, _, _ => False

theorem dt_ta {b : Nat} {l r : Tr} {k i m : Nat} (hm : m ≤ (dA h c b l r k i).length) : m ≤ (dt h c b l r k i (ta h c b l r k i m)).length := by
  rw [← len_dI]; exact le_tauH _ _ _ (by rw [len_dI]; exact hm)
theorem ta_le (b : Nat) (l r : Tr) (k i m : Nat) : ta h c b l r k i m ≤ (XL h c l k i).length + (XR h c r k i).length := tauH_le _ _ _ _

theorem Ok.len {t : Tr} {k i m : Nat} (e : Ok h c t k i m) : ((EI h c t k i).take m).length = m := by
  rw [List.length_take, EI_len, min_eq_left e.le]
theorem Ok.pre : ∀ {t : Tr} {k i m : Nat}, Ok h c t k i m → PreP h c t k i (stP h c t k i m)
  | .tip _, _, _, _, e => ⟨by rw [Ok.len h c e]; exact e, by rw [Ok.len h c e]⟩
  | .join .., _, _, _, e => by
    refine ⟨?_, ?_, ?_, ta_le .., ?_, Ok.pre e.2.2.1, Ok.pre e.2.2.2⟩ <;> rw [Ok.len h c e]
    exacts [e.1, dt_ta h c e.2.1]

/-- Examined inputs of a memory. -/
def ltP : Tr → Nat → Nat → PSt → Lt
  | .join b _ tl tr, k, i, .join es l r _ _ => .join ((D h c b tl tr k i).take es.length) (ltP tl (k - 1) (2 * i) l) (ltP tr (k - 1) (2 * i + 1) r)
  | _, _, _, st => .tip (List.range st.es.length)
theorem Ok.lt : ∀ {t : Tr} {k i m : Nat}, Ok h c t k i m → ltP h c t k i (stP h c t k i m) = Lz h c t k i m
  | .tip _, _, _, _, e => by rw [stP, ltP, PSt.es, Ok.len h c e, Lz]; simp
  | .join .., _, _, _, e => by rw [stP, ltP, Ok.len h c e, Ok.lt e.2.2.1, Ok.lt e.2.2.2, Lz]

/-- No list has a twin. -/
def Nf : Tr → Nat → Nat → Nat → Prop
  | .tip r, k, i, m => ((E h c (.tip r) k i).take m).Nodup
  | .join b n l r, k, i, m => ((E h c (.join b n l r) k i).take m).Nodup ∧ Nf l (k - 1) (2 * i) ((ta h c b l r k i m + 1) / 2) ∧
      Nf r (k - 1) (2 * i + 1) (ta h c b l r k i m / 2)
theorem Nf.nodup : ∀ {t : Tr} {k i m : Nat}, Nf h c t k i m → ((E h c t k i).take m).Nodup
  | .tip _, _, _, _, e => e
  | .join .., _, _, _, e => e.1
theorem Nf.mono : ∀ {t : Tr} {k i m m' : Nat}, m ≤ m' → Nf h c t k i m' → Nf h c t k i m
  | .tip _, _, _, _, _, hm, e => List.Nodup.sublist (List.take_sublist_take_left hm) e
  | .join b _ tl tr, k, i, m, m', hm, e => by
    have ht : ta h c b tl tr k i m ≤ ta h c b tl tr k i m' := tauH_mono _ _ _ hm
    exact ⟨e.1.sublist (List.take_sublist_take_left hm), Nf.mono (by omega) e.2.1, Nf.mono (by omega) e.2.2⟩
theorem twins_iff : ∀ t k i m, (stP h c t k i m).twins = false ↔ Nf h c t k i m
  | .tip r, k, i, m => by
    have := stP_v h c (.tip r) k i m
    rw [stP, PSt.es] at this
    rw [stP, PSt.twins, this, Nf]; simp
  | .join b n l r, k, i, m => by
    have := stP_v h c (.join b n l r) k i m
    rw [stP, PSt.es] at this
    rw [stP, PSt.twins, this, Nf, Bool.or_eq_false_iff, Bool.or_eq_false_iff, twins_iff l, twins_iff r, and_assoc]; simp

end
end ShrincsGolfCandidate.S2769.SearchP
