-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SearchUP
import ShrincsGolfCandidate.Match.SignerBatch
import ShrincsGolfCandidate.Match.SignerLog

section E1SearchP1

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
def mkE (l r : Tr) (k i : Nat) (p : Nat × Nat) : PEnt := ⟨jv h c k i (vp (XL h c l k i) (XR h c r k i) p), p.1, p.2, (joinOut h c k i (vp (XL h c l k i) (XR h c r k i) p)).2⟩

/-- Complete list of a node. -/
def EI : Tr → Nat → Nat → List PEnt
  | .tip r, k, i => (List.range r).map fun n => ⟨tv h c k i n, 0, 0, (tipOut h c k i n).2⟩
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

end E1SearchP1

section E1SearchP2

/-! # The lazy phase of the program, for every hash (`SearchP2.lean`)

It reads entry after entry as long as `Ok` allows it, twins or not (`nextP_spec`, `fillP_spec`). -/

namespace ShrincsGolfCandidate.S2769.SearchP

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure asked_hQuery)
open ShrincsGolfCandidate.Match (disc newp tauH lt_tauH)

attribute [local irreducible] merkleNodeOf

section
variable (h : Hash) (c : Ctx)

theorem at_eq (st : PSt) (j : Nat) : st.at' j = (st.es.map PEnt.v).getD j 0 := by
  rw [PSt.at', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases st.es[j]? <;> rfl
theorem at_stP (t : Tr) (k i : Nat) {m j : Nat} (hj : j < m) : (stP h c t k i m).at' j = (E h c t k i).getD j 0 := by
  rw [at_eq, stP_v, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]

theorem eval_askP (k i : Nat) (l r : PSt) (p : Nat × Nat) : evalWithAnswerFn h (askP c k i l r p) = ⟨jv h c k i (l.at' p.1, r.at' p.2), p.1, p.2, (joinOut h c k i (l.at' p.1, r.at' p.2)).2⟩ := by
  rw [askP, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_bind]; rfl
theorem asked_askP (k i : Nat) (l r : PSt) (p : Nat × Nat) : asked h (askP c k i l r p) = entryLog h c k i (c.ask k i 0 (l.at' p.1) (r.at' p.2)) := by
  rw [askP, asked_bind, asked_hQuery, evalWithAnswerFn_hQuery, asked_bind, asked_pure, List.append_nil]; rfl
theorem eval_tipP (k i n : Nat) : evalWithAnswerFn h (tipP c k i n) = ⟨tv h c k i n, 0, 0, (tipOut h c k i n).2⟩ := by
  rw [tipP, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_bind]; rfl
theorem asked_tipP (k i n : Nat) : asked h (tipP c k i n) = entryLog h c k i (c.ask k i n (c.lv k i).1 (c.lv k i).2) := by
  rw [tipP, asked_bind, asked_hQuery, evalWithAnswerFn_hQuery, asked_bind, asked_pure, List.append_nil]; rfl

/-- `nx` makes entry `m`, or the lazy phase cannot read so far. -/
def NxP (t : Tr) (k i : Nat) (nx : PSt → OracleComp HashSpec (Bool × PSt)) : Prop := ∀ m, Ok h c t k i m →
  (asked h (nx (stP h c t k i m)) ++ (Lz h c t k i m).log h c k i).Perm ((ltP h c t k i (evalWithAnswerFn h (nx (stP h c t k i m))).2).log h c k i) ∧
  ((Ok h c t k i (m + 1) ∧ evalWithAnswerFn h (nx (stP h c t k i m)) = (true, stP h c t k i (m + 1))) ∨
    (¬ Ok h c t k i (m + 1) ∧ (evalWithAnswerFn h (nx (stP h c t k i m))).1 = false ∧ PreP h c t k i (evalWithAnswerFn h (nx (stP h c t k i m))).2))

/-- Memory below a node after `s` half-steps, when `m` pairs are hashed. -/
def hf (b : Nat) (tl tr : Tr) (k i m s : Nat) : HalfP :=
  ⟨stP h c tl (k - 1) (2 * i) ((s + 1) / 2), stP h c tr (k - 1) (2 * i + 1) (s / 2), s, (dt h c b tl tr k i s).drop m⟩

theorem ta_eq {b : Nat} {tl tr : Tr} {k i m s : Nat} (h0 : s ≤ (XL h c tl k i).length + (XR h c tr k i).length) (h1 : ∀ s' < s, (dt h c b tl tr k i s').length ≤ m)
    (h2 : m + 1 ≤ (dt h c b tl tr k i s).length) : ta h c b tl tr k i (m + 1) = s :=
  tauH_eq _ _ _ h0 (fun s' hs' => by rw [len_dI]; exact Nat.lt_succ_of_le (h1 s' hs')) (by rw [len_dI]; exact h2)
theorem ta_gt {b : Nat} {tl tr : Tr} {k i m s : Nat} (h0 : s < (XL h c tl k i).length + (XR h c tr k i).length) (h1 : (dt h c b tl tr k i s).length ≤ m) :
    s + 1 ≤ ta h c b tl tr k i (m + 1) :=
  (lt_tauH _ _ _ _ _).2 ⟨h0, by rw [len_dI]; exact Nat.lt_succ_of_le h1⟩

theorem fillP_spec {b : Nat} {tl tr : Tr} {k i : Nat} {nl nr : PSt → OracleComp HashSpec (Bool × PSt)} (hl : NxP h c tl (k - 1) (2 * i) nl)
    (hr : NxP h c tr (k - 1) (2 * i + 1) nr) (m : Nat) : ∀ fuel s, Ok h c tl (k - 1) (2 * i) ((s + 1) / 2) → Ok h c tr (k - 1) (2 * i + 1) (s / 2) →
      (∀ s' < s, (dt h c b tl tr k i s').length ≤ m) → m ≤ (dt h c b tl tr k i s).length → tl.cap + tr.cap ≤ fuel + s →
      (asked h (fillP b nl nr fuel (hf h c b tl tr k i m s)) ++ ((Lz h c tl (k - 1) (2 * i) ((s + 1) / 2)).log h c (k - 1) (2 * i) ++
          (Lz h c tr (k - 1) (2 * i + 1) (s / 2)).log h c (k - 1) (2 * i + 1))).Perm
        ((ltP h c tl (k - 1) (2 * i) (evalWithAnswerFn h (fillP b nl nr fuel (hf h c b tl tr k i m s))).2.l).log h c (k - 1) (2 * i) ++
          (ltP h c tr (k - 1) (2 * i + 1) (evalWithAnswerFn h (fillP b nl nr fuel (hf h c b tl tr k i m s))).2.r).log h c (k - 1) (2 * i + 1)) ∧
      ((∃ S, evalWithAnswerFn h (fillP b nl nr fuel (hf h c b tl tr k i m s)) = (true, hf h c b tl tr k i m S) ∧ Ok h c tl (k - 1) (2 * i) ((S + 1) / 2) ∧
          Ok h c tr (k - 1) (2 * i + 1) (S / 2) ∧ m + 1 ≤ (dt h c b tl tr k i S).length ∧ ta h c b tl tr k i (m + 1) = S) ∨
        ((evalWithAnswerFn h (fillP b nl nr fuel (hf h c b tl tr k i m s))).1 = false ∧ (evalWithAnswerFn h (fillP b nl nr fuel (hf h c b tl tr k i m s))).2.q = [] ∧
          PreP h c tl (k - 1) (2 * i) (evalWithAnswerFn h (fillP b nl nr fuel (hf h c b tl tr k i m s))).2.l ∧
          PreP h c tr (k - 1) (2 * i + 1) (evalWithAnswerFn h (fillP b nl nr fuel (hf h c b tl tr k i m s))).2.r ∧
          (dt h c b tl tr k i (evalWithAnswerFn h (fillP b nl nr fuel (hf h c b tl tr k i m s))).2.s).length = m ∧
          (evalWithAnswerFn h (fillP b nl nr fuel (hf h c b tl tr k i m s))).2.s ≤ (XL h c tl k i).length + (XR h c tr k i).length ∧
          ¬ (m + 1 ≤ (dA h c b tl tr k i).length ∧ Ok h c tl (k - 1) (2 * i) ((ta h c b tl tr k i (m + 1) + 1) / 2) ∧
            Ok h c tr (k - 1) (2 * i + 1) (ta h c b tl tr k i (m + 1) / 2))))
  | fuel, s, ol, or, hs, hm, hfu => by
    have l1 : (s + 1) / 2 ≤ (XL h c tl k i).length := ol.le
    have l2 : s / 2 ≤ (XR h c tr k i).length := or.le
    have hle : s ≤ (XL h c tl k i).length + (XR h c tr k i).length := by omega
    by_cases hq : m + 1 ≤ (dt h c b tl tr k i s).length
    · have hne : (!(hf h c b tl tr k i m s).q.isEmpty) = true := by
        have : (hf h c b tl tr k i m s).q ≠ [] := fun a => by have := List.drop_eq_nil_iff.1 a; omega
        simpa [List.isEmpty_iff] using this
      have : fillP b nl nr fuel (hf h c b tl tr k i m s) = pure (true, hf h c b tl tr k i m s) := by cases fuel <;> simp [fillP, hne]
      rw [this]
      refine ⟨?_, .inl ⟨s, rfl, ol, or, hq, ta_eq h c hle hs hq⟩⟩
      simp only [asked_pure, evalWithAnswerFn_pure, List.nil_append, hf, Ok.lt h c ol, Ok.lt h c or]
      exact List.Perm.refl _
    have hd : (dt h c b tl tr k i s).length = m := by omega
    have q0 : (hf h c b tl tr k i m s).q = [] := List.drop_eq_nil_of_le (by omega)
    match fuel with
    | 0 =>
      have : fillP b nl nr 0 (hf h c b tl tr k i m s) = pure (false, hf h c b tl tr k i m s) := by simp [fillP, q0]
      rw [this]
      refine ⟨?_, .inr ⟨rfl, q0, ol.pre, or.pre, hd, hle, fun a => ?_⟩⟩
      · simp only [asked_pure, evalWithAnswerFn_pure, List.nil_append, hf, Ok.lt h c ol, Ok.lt h c or]
        exact List.Perm.refl _
      · have h1 : (XL h c tl k i).length ≤ tl.cap := E_len h c tl (k - 1) (2 * i)
        have h2 : (XR h c tr k i).length ≤ tr.cap := E_len h c tr (k - 1) (2 * i + 1)
        have e : s = (XL h c tl k i).length + (XR h c tr k i).length := by omega
        have := a.1
        rw [dA, ← e, hd] at this; omega
    | fuel + 1 =>
      rw [fillP, if_neg (by simp [q0])]
      by_cases hp : s % 2 = 0
      · rw [if_pos (show (hf h c b tl tr k i m s).s % 2 = 0 from hp)]
        obtain ⟨p1, p2⟩ := hl _ ol
        change (asked h (nl (hf h c b tl tr k i m s).l) ++ _).Perm _ at p1
        change (_ ∧ evalWithAnswerFn h (nl (hf h c b tl tr k i m s).l) = _) ∨ (_ ∧ (evalWithAnswerFn h (nl (hf h c b tl tr k i m s).l)).1 = _ ∧
          PreP h c tl (k - 1) (2 * i) (evalWithAnswerFn h (nl (hf h c b tl tr k i m s).l)).2) at p2
        change (asked h (nl (hf h c b tl tr k i m s).l) ++ _).Perm (Lt.log h c (ltP h c tl (k - 1) (2 * i) (evalWithAnswerFn h (nl (hf h c b tl tr k i m s).l)).2) _ _) at p1
        simp only [asked_bind, evalWithAnswerFn_bind]
        have e2 : (s + 1) / 2 = s / 2 := by omega
        have e3 : (s + 1 + 1) / 2 = s / 2 + 1 := by omega
        rcases p2 with ⟨g1, g2⟩ | ⟨g1, g2, g3⟩
        · rw [g2] at p1 ⊢
          rw [Ok.lt h c g1] at p1
          have g1' : Ok h c tl (k - 1) (2 * i) ((s + 1 + 1) / 2) := by rw [e3, ← e2]; exact g1
          have dn := dI_succ b (XL h c tl k i) (XR h c tr k i) (s := s) (stP_v h c tl (k - 1) (2 * i) ((s + 1) / 2 + 1)) (stP_v h c tr (k - 1) (2 * i + 1) (s / 2))
            (.inl (by omega)) (.inl (by omega))
          have st : (⟨stP h c tl (k - 1) (2 * i) ((s + 1) / 2 + 1), (hf h c b tl tr k i m s).r, (hf h c b tl tr k i m s).s + 1,
              newP b (stP h c tl (k - 1) (2 * i) ((s + 1) / 2 + 1)).es (hf h c b tl tr k i m s).r.es (hf h c b tl tr k i m s).s⟩ : HalfP) = hf h c b tl tr k i m (s + 1) := by
            simp only [hf, HalfP.mk.injEq]
            refine ⟨by rw [e3, e2], by rw [e2], trivial, ?_⟩
            rw [dt, dn, ← hd, List.drop_left]
          dsimp only
          rw [if_pos rfl, st]
          have key := fillP_spec hl hr m fuel (s + 1) g1' (by rw [e2]; exact or) (fun s' hs' => (Nat.lt_succ_iff_lt_or_eq.1 hs').elim (hs s') fun e => by rw [e, hd])
            (by rw [← hd]; exact (prefix_dI _ _ _ (Nat.le_succ s)).length_le) (by omega)
          refine ⟨List.Perm.trans ?_ key.1, key.2⟩
          rw [List.append_assoc]
          refine (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_left _ ?_)
          rw [← List.append_assoc]
          have e4 : (s + 1 + 1) / 2 = (s + 1) / 2 + 1 := by omega
          rw [e4, show (s + 1) / 2 = s / 2 from e2] 
          rw [e2] at p1
          exact p1.append_right _
        · rw [g2]
          refine ⟨?_, .inr ⟨rfl, q0, g3, or.pre, hd, hle, fun a => g1 (a.2.1.mono _ _ ?_)⟩⟩
          · simp only [Bool.false_eq_true, if_false, asked_pure, List.append_nil, evalWithAnswerFn_pure]
            rw [← List.append_assoc]
            have : ltP h c tr (k - 1) (2 * i + 1) (hf h c b tl tr k i m s).r = _ := Ok.lt h c or
            rw [this]; exact p1.append_right _
          · rcases hle.lt_or_eq with hl' | hl'
            · have := ta_gt h c hl' hd.le; omega
            · have := a.1
              rw [dA, ← hl', hd] at this; omega
      · rw [if_neg (show ¬ (hf h c b tl tr k i m s).s % 2 = 0 from hp)]
        obtain ⟨p1, p2⟩ := hr _ or
        change (_ ∧ evalWithAnswerFn h (nr (hf h c b tl tr k i m s).r) = _) ∨ (_ ∧ (evalWithAnswerFn h (nr (hf h c b tl tr k i m s).r)).1 = _ ∧
          PreP h c tr (k - 1) (2 * i + 1) (evalWithAnswerFn h (nr (hf h c b tl tr k i m s).r)).2) at p2
        change (asked h (nr (hf h c b tl tr k i m s).r) ++ _).Perm (Lt.log h c (ltP h c tr (k - 1) (2 * i + 1) (evalWithAnswerFn h (nr (hf h c b tl tr k i m s).r)).2) _ _) at p1
        simp only [asked_bind, evalWithAnswerFn_bind]
        have mv : ∀ A B C : List Query, (A ++ (B ++ C)).Perm (B ++ (A ++ C)) := fun _ _ _ => List.perm_append_comm_assoc _ _ _
        have e2 : (s + 1 + 1) / 2 = (s + 1) / 2 := by omega
        have e3 : (s + 1) / 2 = s / 2 + 1 := by omega
        rcases p2 with ⟨g1, g2⟩ | ⟨g1, g2, g3⟩
        · rw [g2] at p1 ⊢
          rw [Ok.lt h c g1] at p1
          have dn := dI_succ b (XL h c tl k i) (XR h c tr k i) (s := s) (stP_v h c tl (k - 1) (2 * i) ((s + 1) / 2)) (stP_v h c tr (k - 1) (2 * i + 1) (s / 2 + 1))
            (.inl (by omega)) (.inl (by omega))
          have st : (⟨(hf h c b tl tr k i m s).l, stP h c tr (k - 1) (2 * i + 1) (s / 2 + 1), (hf h c b tl tr k i m s).s + 1,
              newP b (hf h c b tl tr k i m s).l.es (stP h c tr (k - 1) (2 * i + 1) (s / 2 + 1)).es (hf h c b tl tr k i m s).s⟩ : HalfP) = hf h c b tl tr k i m (s + 1) := by
            simp only [hf, HalfP.mk.injEq]
            refine ⟨by rw [e2], by rw [e3], trivial, ?_⟩
            rw [dt, dn, ← hd, List.drop_left]
          dsimp only
          rw [if_pos rfl, st]
          have key := fillP_spec hl hr m fuel (s + 1) (by rw [e2]; exact ol) (by rw [e3]; exact g1)
            (fun s' hs' => (Nat.lt_succ_iff_lt_or_eq.1 hs').elim (hs s') fun e => by rw [e, hd])
            (by rw [← hd]; exact (prefix_dI _ _ _ (Nat.le_succ s)).length_le) (by omega)
          refine ⟨List.Perm.trans ?_ key.1, key.2⟩
          rw [List.append_assoc]
          refine (mv _ _ _).trans (List.Perm.append_left _ ?_)
          have e5 : Lz h c tr (k - 1) (2 * i + 1) ((s + 1) / 2) = Lz h c tr (k - 1) (2 * i + 1) (s / 2 + 1) := by rw [e3]
          rw [e2, e5]
          exact (mv _ _ _).trans (p1.append_left _)
        · rw [g2]
          refine ⟨?_, .inr ⟨rfl, q0, ol.pre, g3, hd, hle, fun a => g1 (a.2.2.mono _ _ ?_)⟩⟩
          · simp only [Bool.false_eq_true, if_false, asked_pure, List.append_nil, evalWithAnswerFn_pure]
            have : ltP h c tl (k - 1) (2 * i) (hf h c b tl tr k i m s).l = _ := Ok.lt h c ol
            rw [this]; exact (mv _ _ _).trans (p1.append_left _)
          · rcases hle.lt_or_eq with hl' | hl'
            · have := ta_gt h c hl' hd.le; omega
            · have := a.1
              rw [dA, ← hl', hd] at this; omega

theorem nextP_spec : ∀ t k i, NxP h c t k i (nextP c t k i)
  | .tip r, k, i, m, e => by
    have hlen := Ok.len h c e
    have e' : m ≤ r := e
    rw [stP, nextP, hlen]
    by_cases hm : m < r
    · rw [if_pos hm]
      have hE : (EI h c (.tip r) k i)[m]? = some ⟨tv h c k i m, 0, 0, (tipOut h c k i m).2⟩ := by simp [EI, hm]
      simp only [asked_bind, evalWithAnswerFn_bind, asked_pure, evalWithAnswerFn_pure, List.append_nil, eval_tipP, asked_tipP]
      rw [← take_next hE]
      have o1 : Ok h c (.tip r) k i (m + 1) := hm
      refine ⟨?_, .inl ⟨o1, rfl⟩⟩
      change List.Perm _ ((ltP h c (.tip r) k i (stP h c (.tip r) k i (m + 1))).log h c k i)
      rw [Ok.lt h c o1]
      simp only [Lz, Lt.log, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact List.perm_append_comm
    · rw [if_neg hm]
      refine ⟨?_, .inr ⟨fun a : m + 1 ≤ r => hm a, rfl, Ok.pre h c e⟩⟩
      have := Ok.lt h c e
      rw [stP] at this
      simp only [asked_pure, evalWithAnswerFn_pure, List.nil_append, this]
      exact List.Perm.refl _
  | .join b n tl tr, k, i, m, e => by
    have hlen := Ok.len h c e
    have e0 := e
    obtain ⟨e1, e2, e3, e4⟩ := e
    rw [stP, nextP, hlen]
    by_cases hm : m < n
    swap
    · rw [if_neg hm]
      refine ⟨?_, .inr ⟨fun a => hm a.1, rfl, Ok.pre h c e0⟩⟩
      have := Ok.lt h c e0
      rw [stP] at this
      simp only [asked_pure, evalWithAnswerFn_pure, List.nil_append, this]
      exact List.Perm.refl _
    rw [if_pos hm]
    obtain ⟨p1, p2⟩ := fillP_spec h c (b := b) (nextP_spec tl (k - 1) (2 * i)) (nextP_spec tr (k - 1) (2 * i + 1)) m (tl.cap + tr.cap) (ta h c b tl tr k i m) e3 e4
      (fun s' hs' => by have := ((lt_tauH _ _ _ _ _).1 hs').2; rw [len_dI] at this; exact this.le) (dt_ta h c e2) (Nat.le_add_right _ _)
    simp only [asked_bind, evalWithAnswerFn_bind]
    have hh : (⟨stP h c tl (k - 1) (2 * i) ((ta h c b tl tr k i m + 1) / 2), stP h c tr (k - 1) (2 * i + 1) (ta h c b tl tr k i m / 2), ta h c b tl tr k i m,
      (dt h c b tl tr k i (ta h c b tl tr k i m)).drop m⟩ : HalfP) = hf h c b tl tr k i m (ta h c b tl tr k i m) := rfl
    rw [hh]
    generalize evalWithAnswerFn h (fillP b _ _ _ (hf h c b tl tr k i m (ta h c b tl tr k i m))) = y at p1 p2 ⊢
    have mv : ∀ A B C : List Query, (A ++ (B ++ C)).Perm (B ++ (A ++ C)) := fun _ _ _ => List.perm_append_comm_assoc _ _ _
    rcases p2 with ⟨S, rfl, o1, o2, o3, o4⟩ | ⟨f1, f2, f3, f4, f5, f6, f7⟩
    · have hS : S ≤ (XL h c tl k i).length + (XR h c tr k i).length := o4 ▸ ta_le h c b tl tr k i (m + 1)
      have hA : m + 1 ≤ (dA h c b tl tr k i).length := o3.trans (prefix_dI _ _ _ hS).length_le
      have ok : Ok h c (.join b n tl tr) k i (m + 1) := ⟨hm, hA, by rw [o4]; exact o1, by rw [o4]; exact o2⟩
      have hg : (dA h c b tl tr k i)[m]? = some ((dt h c b tl tr k i S)[m]'(by omega)) := by
        obtain ⟨z, hz⟩ := prefix_dI b (XL h c tl k i) (XR h c tr k i) hS
        rw [dA, dt, ← hz, List.getElem?_append_left o3, List.getElem?_eq_getElem o3]
      have qe : (hf h c b tl tr k i m S).q = (dt h c b tl tr k i S)[m]'(by omega) :: (dt h c b tl tr k i S).drop (m + 1) := List.drop_eq_getElem_cons (by omega)
      generalize hpp : (dt h c b tl tr k i S)[m]'(by omega) = p at hg qe
      have hpm : p ∈ dt h c b tl tr k i S := hpp ▸ List.getElem_mem _
      obtain ⟨-, b1, b2, b3, b4⟩ := mem_dI _ _ _ hpm
      have a1 : (hf h c b tl tr k i m S).l.at' p.1 = (XL h c tl k i).getD p.1 0 := at_stP h c _ _ _ b1
      have a2 : (hf h c b tl tr k i m S).r.at' p.2 = (XR h c tr k i).getD p.2 0 := at_stP h c _ _ _ b3
      have hE : (EI h c (.join b n tl tr) k i)[m]? = some (mkE h c tl tr k i p) := by
        rw [EI, List.getElem?_map, List.getElem?_take_of_lt hm, hg]; rfl
      dsimp only
      rw [qe]
      simp only [asked_bind, evalWithAnswerFn_bind, asked_pure, evalWithAnswerFn_pure, List.append_nil, eval_askP, asked_askP, a1, a2]
      have he : (⟨jv h c k i ((XL h c tl k i).getD p.1 0, (XR h c tr k i).getD p.2 0), p.1, p.2, (joinOut h c k i ((XL h c tl k i).getD p.1 0, (XR h c tr k i).getD p.2 0)).2⟩ : PEnt) = mkE h c tl tr k i p := rfl
      have fin : PSt.join ((EI h c (.join b n tl tr) k i).take m ++ [mkE h c tl tr k i p]) (hf h c b tl tr k i m S).l (hf h c b tl tr k i m S).r
          (hf h c b tl tr k i m S).s ((dt h c b tl tr k i S).drop (m + 1)) = stP h c (.join b n tl tr) k i (m + 1) := by
        rw [← take_next hE, stP, o4]; rfl
      rw [he, fin]
      refine ⟨?_, .inl ⟨ok, rfl⟩⟩
      rw [Ok.lt h c ok]
      have l1 : ltP h c tl (k - 1) (2 * i) (hf h c b tl tr k i m S).l = _ := Ok.lt h c o1
      have l2 : ltP h c tr (k - 1) (2 * i + 1) (hf h c b tl tr k i m S).r = _ := Ok.lt h c o2
      dsimp only at p1
      rw [l1, l2] at p1
      have hD : (D h c b tl tr k i)[m]? = some (vp (XL h c tl k i) (XR h c tr k i) p) := by rw [D_eq, List.getElem?_map, hg]; rfl
      simp only [Lz, Lt.log, o4, take_next hD, List.flatMap_append, List.flatMap_singleton]
      refine List.Perm.trans ?_ (List.Perm.append_left _ p1)
      simp only [List.append_assoc]
      exact (mv _ _ _).trans (((mv _ _ _).append_left _).trans (mv _ _ _))
    · obtain ⟨ok, H⟩ := y
      dsimp only at f1 f2 f3 f4 f5 f6 p1
      subst f1
      simp only [asked_pure, evalWithAnswerFn_pure, List.append_nil]
      refine ⟨?_, .inr ⟨fun a => f7 ⟨a.2.1, a.2.2.1, a.2.2.2⟩, trivial, ?_⟩⟩
      · simp only [ltP, hlen, Lz, Lt.log]
        exact (mv _ _ _).trans (p1.append_left _)
      · refine ⟨?_, ?_, ?_, f6, ?_, f3, f4⟩ <;> rw [hlen]
        · exact e1
        · exact f5.ge
        · rw [f2, List.drop_eq_nil_of_le f5.le]

end
end ShrincsGolfCandidate.S2769.SearchP

end E1SearchP2

section E1SearchP3

/-!
# When the lazy phase of `searchM` stops (`SearchP3.lean`)

Only a twin or the end of `Ok` stops it: `Inv` gives `Ok` and `Nf`, and while both hold for `m + 1`, `nextM` makes entry `m` (`next_go`, `fill_go`).
-/

namespace ShrincsGolfCandidate.S2769.SearchP

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.Match (disc newp tauH lt_tauH)

attribute [local irreducible] merkleNodeOf

section
variable (h : Hash) (c : Ctx)

theorem inv_ok : ∀ {t : Tr} {k i m : Nat} {s : St}, Inv h c t k i m s → Ok h c t k i m ∧ Nf h c t k i m
  | .tip _, _, _, _, .tip _, e => ⟨e.1, Inv.nodup h c e⟩
  | .join .., _, _, _, .join .., e =>
    ⟨⟨e.1, by rw [← D_len]; exact e.2.1, (inv_ok e.2.2.2.2.l).1, (inv_ok e.2.2.2.2.r).1⟩, Inv.nodup h c e, (inv_ok e.2.2.2.2.l).2, (inv_ok e.2.2.2.2.r).2⟩
  | .tip _, _, _, _, .join .., e => e.elim
  | .join .., _, _, _, .tip _, e => e.elim

/-- `nx` delivers the first `u` entries. -/
def Go (t : Tr) (k i : Nat) (nx : St → OracleComp HashSpec (Option VT × St)) (u : Nat) : Prop :=
  ∀ m s, m < u → Inv h c t k i m s → ((evalWithAnswerFn h (nx s)).1).isSome

theorem fl_left {b : Nat} {tl tr : Tr} {k i m s : Nat} {H : Half} (e : Flt h c b tl tr k i m s H) (hp : s % 2 = 0)
    (hd : (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s).length = m) {v : VT} {l' : St}
    (g1 : (E h c tl (k - 1) (2 * i))[(s + 1) / 2]? = some v.val) (g2 : Mk h c tl (k - 1) (2 * i) ((s + 1) / 2 + 1) v) (g3 : Inv h c tl (k - 1) (2 * i) ((s + 1) / 2 + 1) l') :
    Flt h c b tl tr k i m (s + 1) { H with l := l', xs := H.xs ++ [v], q := (H.ys.filter fun y => agree b v.val y.val).map fun y => (v, y) } := by
  have e2 : (s + 1) / 2 = s / 2 := by omega
  have e3 : (s + 1 + 1) / 2 = s / 2 + 1 := by omega
  rw [e2] at g1 g2 g3
  have dn := disc_left (agree b) _ (E h c tr (k - 1) (2 * i + 1)) hp g1
  refine ⟨by rw [e3]; exact g3, by rw [e2]; exact e.r, by rw [e3, take_next g1, List.map_append, e.xs, e2]; rfl, by rw [e2]; exact e.ys, ?_, ?_,
    by rw [e2]; exact e.gy, ?_, by rw [e3]; exact lt_of_get g1, by rw [e2]; exact e.ly, by rw [dn, List.length_append]; omega⟩
  · show List.map _ _ = _
    rw [new_left, e.ys, dn, ← hd, List.drop_left]
  · intro x hx
    rw [e3]
    rcases List.mem_append.1 hx with hx | hx
    · exact (e.gx x hx).mono _ _ (by omega)
    · rw [List.mem_singleton.1 hx]; exact g2
  · intro p hp
    simp only [List.mem_map, List.mem_filter] at hp
    obtain ⟨y, hy, rfl⟩ := hp
    exact ⟨List.mem_append_right _ (List.mem_singleton.2 rfl), hy.1⟩

theorem fl_right {b : Nat} {tl tr : Tr} {k i m s : Nat} {H : Half} (e : Flt h c b tl tr k i m s H) (hp : s % 2 = 1)
    (hd : (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s).length = m) {v : VT} {r' : St}
    (g1 : (E h c tr (k - 1) (2 * i + 1))[s / 2]? = some v.val) (g2 : Mk h c tr (k - 1) (2 * i + 1) (s / 2 + 1) v) (g3 : Inv h c tr (k - 1) (2 * i + 1) (s / 2 + 1) r') :
    Flt h c b tl tr k i m (s + 1) { H with r := r', ys := H.ys ++ [v], q := (H.xs.filter fun x => agree b x.val v.val).map fun x => (x, v) } := by
  have e2 : (s + 1 + 1) / 2 = (s + 1) / 2 := by omega
  have e3 : (s + 1) / 2 = s / 2 + 1 := by omega
  have dn := disc_right (agree b) (E h c tl (k - 1) (2 * i)) _ hp g1
  refine ⟨by rw [e2]; exact e.l, by rw [e3]; exact g3, by rw [e2]; exact e.xs, by rw [e3, take_next g1, List.map_append, e.ys]; rfl, ?_,
    by rw [e2]; exact e.gx, ?_, ?_, by rw [e2]; exact e.lx, by rw [e3]; exact lt_of_get g1, by rw [dn, List.length_append]; omega⟩
  · show List.map _ _ = _
    rw [new_right, e.xs, dn, ← hd, List.drop_left]
  · intro x hx
    rw [e3]
    rcases List.mem_append.1 hx with hx | hx
    · exact (e.gy x hx).mono _ _ (by omega)
    · rw [List.mem_singleton.1 hx]; exact g2
  · intro p hp
    simp only [List.mem_map, List.mem_filter] at hp
    obtain ⟨y, hy, rfl⟩ := hp
    exact ⟨hy.1, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩

/-- If the children deliver what half-step `S` needs, the fill finds a pair. -/
theorem fill_go {b : Nat} {tl tr : Tr} {k i : Nat} {nl nr : St → OracleComp HashSpec (Option VT × St)} (hl : Nx h c tl (k - 1) (2 * i) nl)
    (hr : Nx h c tr (k - 1) (2 * i + 1) nr) {m S : Nat} (gl : Go h c tl (k - 1) (2 * i) nl ((S + 1) / 2)) (gr : Go h c tr (k - 1) (2 * i + 1) nr (S / 2))
    (hS : m + 1 ≤ (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) S).length) : ∀ fuel H s, Flt h c b tl tr k i m s H → S ≤ fuel + s →
      (evalWithAnswerFn h (fillM b nl nr fuel H)).1 = true
  | fuel, H, s, e, hf => by
    by_cases hq : H.q = []
    swap
    · have : (!H.q.isEmpty) = true := by simpa [List.isEmpty_iff] using hq
      have : fillM b nl nr fuel H = pure (true, H) := by cases fuel <;> simp [fillM, this]
      rw [this]; rfl
    have hd : (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s).length = m := by
      have := e.q
      rw [hq] at this
      exact le_antisymm (List.drop_eq_nil_iff.1 this.symm) e.lm
    have hsS : s < S := by
      by_contra hc
      have := (ShrincsGolfCandidate.Match.disc_prefix (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) (not_lt.1 hc)).length_le
      omega
    have ha : H.xs.length = (s + 1) / 2 := by rw [← List.length_map (f := VT.val), e.xs, List.length_take, min_eq_left e.lx]
    have hb : H.ys.length = s / 2 := by rw [← List.length_map (f := VT.val), e.ys, List.length_take, min_eq_left e.ly]
    match fuel with
    | 0 => omega
    | fuel + 1 =>
      rw [fillM, if_neg (by simp [hq])]
      by_cases hp : s % 2 = 0
      · rw [if_pos (by omega), evalWithAnswerFn_bind]
        have p2 := (hl _ _ e.l).2
        have p3 := gl _ _ (by omega) e.l
        generalize evalWithAnswerFn h (nl H.l) = y at p2 p3 ⊢
        obtain ⟨y, l'⟩ := y
        rcases p2 with ⟨v, rfl, g1, g2, g3⟩ | ⟨rfl, _⟩
        · exact fill_go hl hr gl gr hS fuel _ (s + 1) (fl_left h c e hp hd g1 g2 g3) (by omega)
        · cases p3
      · rw [if_neg (by omega), evalWithAnswerFn_bind]
        have p2 := (hr _ _ e.r).2
        have p3 := gr _ _ (by omega) e.r
        generalize evalWithAnswerFn h (nr H.r) = y at p2 p3 ⊢
        obtain ⟨y, r'⟩ := y
        rcases p2 with ⟨v, rfl, g1, g2, g3⟩ | ⟨rfl, _⟩
        · exact fill_go hl hr gl gr hS fuel _ (s + 1) (fl_right h c e (by omega) hd g1 g2 g3) (by omega)
        · cases p3

/-- **No twin, no stop.** -/
theorem next_go : ∀ {t : Tr} {k i u : Nat}, Ok h c t k i u → Nf h c t k i u → Go h c t k i (nextM c t k i) u
  | .tip r, k, i, u, ho, hn, m, .tip seen, hm, e => by
    have ho : u ≤ r := ho
    obtain ⟨e1, rfl, e2⟩ := e
    rw [nextM]
    simp only [List.length_map, List.length_range]
    rw [if_pos (by omega)]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    have ev : evalWithAnswerFn h (c.finish k i (h (c.ask k i m (c.lv k i).1 (c.lv k i).2))) = (tv h c k i m, (tipOut h c k i m).2) := rfl
    have hc : tv h c k i m ∉ (List.range m).map (tv h c k i) := fun hc => by
      have := Nf.nodup h c (Nf.mono h c (show m + 1 ≤ u from hm) hn)
      rw [E, ← List.map_take, List.take_range, min_eq_left (by omega), List.range_succ, List.map_append] at this
      exact (List.nodup_append'.1 this).2.2 hc (List.mem_singleton.2 rfl)
    simp only [ev]
    rw [if_neg (by simpa using hc)]; rfl
  | .tip _, _, _, _, _, _, _, .join .., _, e => e.elim
  | .join .., _, _, _, _, _, _, .tip _, _, e => e.elim
  | .join b n tl tr, k, i, u, ho, hn, m, .join seen l r xs ys q, hm, e => by
    obtain ⟨o1, o2, o3, o4⟩ := Ok.mono h c (show m + 1 ≤ u from hm) ho
    obtain ⟨n1, n2, n3⟩ := Nf.mono h c (show m + 1 ≤ u from hm) hn
    have e0 := e
    obtain ⟨e1, e2, e3, e4, e5⟩ := e
    have hlen : seen.length = m := by rw [e3, List.length_map, List.length_take, min_eq_left e2]
    have hS := dt_ta h c o2
    rw [dt, ← len_dI] at hS
    have hg := fill_go h c (b := b) (next_spec h c tl (k - 1) (2 * i)) (next_spec h c tr (k - 1) (2 * i + 1)) (next_go o3 n2) (next_go o4 n3) hS (tl.cap + tr.cap)
      ⟨l, r, xs, ys, q⟩ _ e5 (by
        have a1 : (XL h c tl k i).length ≤ tl.cap := E_len h c tl (k - 1) (2 * i)
        have a2 : (XR h c tr k i).length ≤ tr.cap := E_len h c tr (k - 1) (2 * i + 1)
        have := ta_le h c b tl tr k i (m + 1)
        omega)
    obtain ⟨-, p2⟩ := fill_spec h c (b := b) (next_spec h c tl (k - 1) (2 * i)) (next_spec h c tr (k - 1) (2 * i + 1)) m (tl.cap + tr.cap) ⟨l, r, xs, ys, q⟩ _ e5
      (fun s' hs' => (((lt_tauH _ _ _ _ _).1 hs').2).le) (Nat.le_add_right _ _)
    -- the new value is entry `m`, by `next_spec`
    obtain ⟨-, p3⟩ := next_spec h c (.join b n tl tr) k i m _ e0
    rw [nextM, hlen, if_pos (by omega)] at p3 ⊢
    simp only [evalWithAnswerFn_bind] at p3 ⊢
    generalize evalWithAnswerFn h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨l, r, xs, ys, q⟩) = y at hg p2 p3 ⊢
    obtain ⟨ok, ⟨l', r', xs', ys', q'⟩⟩ := y
    obtain rfl : ok = true := hg
    rcases p2 with ⟨-, o, s, f1, f2⟩ | ⟨a, _⟩
    swap
    · cases a
    dsimp only at o f1 f2
    obtain ⟨t1, t2, t3⟩ := fl_ta h c f1 o f2
    obtain ⟨p, q', rfl⟩ := List.exists_cons_of_ne_nil o
    have hq := f1.q
    rw [List.drop_eq_getElem_cons (by omega), List.map_cons] at hq
    obtain ⟨hp, -⟩ := List.cons.inj hq
    have tk : (D h c b tl tr k i).take (m + 1) = (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s).take (m + 1) := take_disc _ _ _ t1 t2
    have hgD : (D h c b tl tr k i)[m]? = some (p.1.val, p.2.val) := by
      have a : ((D h c b tl tr k i).take (m + 1))[m]? = (D h c b tl tr k i)[m]? := List.getElem?_take_of_lt (Nat.lt_succ_self m)
      rw [← a, tk, List.getElem?_take_of_lt (Nat.lt_succ_self m), List.getElem?_eq_getElem (by omega), ← hp]; rfl
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    have ev : evalWithAnswerFn h (c.finish k i (h (c.ask k i 0 p.1.val p.2.val))) = (jv h c k i (p.1.val, p.2.val), (joinOut h c k i (p.1.val, p.2.val)).2) := rfl
    have hc : jv h c k i (p.1.val, p.2.val) ∉ seen.map Prod.snd := fun hc => by
      have e6 : seen.map Prod.snd = ((D h c b tl tr k i).take m).map (jv h c k i) := by rw [e3, List.map_map]; rfl
      have e7 : (E h c (.join b n tl tr) k i).take (m + 1) = ((D h c b tl tr k i).take (m + 1)).map (jv h c k i) := by
        rw [E, ← List.map_take, dl, List.take_take, min_eq_left o1]; rfl
      rw [e7, take_next hgD, List.map_append] at n1
      rw [e6] at hc
      exact (List.nodup_append'.1 n1).2.2 hc (List.mem_singleton.2 rfl)
    simp only [ev]
    rw [if_neg (by simpa using hc)]; rfl

end
end ShrincsGolfCandidate.S2769.SearchP

end E1SearchP3

section E1SearchP4

/-!
# The second phase of the program, for every hash (`SearchP4.lean`)

`batchP_spec`: from any memory of the lazy phase, the usable entries have the values `UV` of the model and are alone among all examined inputs, as in
`Signer.batch_spec`. The program may examine an input twice, but at most `2 n` pairs per node, and only after a twin (`Nt`: no node has one).
-/

namespace ShrincsGolfCandidate.S2769.SearchP

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure asked_hQuery)
open ShrincsGolfCandidate.Match (disc newp tauH prs lon mem_prs prs_nodup count_map_eq_one disc_nodup)

attribute [local irreducible] merkleNodeOf

/-! ### Lists -/

theorem or7 {A B C D E F G : Prop} : (A ∨ B ∨ C ∨ D) ∨ E ∨ F ∨ G ↔ ((E ∨ C) ∨ D) ∨ (A ∨ F) ∨ B ∨ G := by tauto

theorem prs_map2 {α β : Type} (f g : α → β) (r : β → β → Bool) (L R : List α) :
    prs r (L.map f) (R.map g) = (prs (fun x y => r (f x) (g y)) L R).map (Prod.map f g) := by
  simp only [prs, List.flatMap_map, List.map_flatMap, List.filter_map, List.map_map]
  rfl

/-- A value that occurs once has one index. -/
theorem lone_index {L : List Node} {j j' : Nat} (hj : j < L.length) (hj' : j' < L.length) (hc : L.count (L.getD j 0) = 1) (e : L.getD j' 0 = L.getD j 0) : j' = j := by
  by_contra hne
  have key := count_map_eq_one (fun i => L.getD i 0) (List.range L.length) List.nodup_range j (List.mem_range.2 hj)
  rw [map_getD] at key
  exact key.1 hc j' (List.mem_range.2 hj') hne e

section
variable (h : Hash) (c : Ctx)

/-! ### Tree 3 uses plain reduction for both phases. -/

variable (plain : Plain c)

include plain in
theorem entry_plain (k i : Nat) (q : Query) : entryLog h c k i q = [q] := by
  simp only [entryLog, plain _ _ _, asked_pure, List.append_nil]

include plain in
theorem tips_spec (k i : Nat) : ∀ m j, evalWithAnswerFn h (tipsP c k i m ((List.range j).map fun n => ⟨tv h c k i n, 0, 0, (tipOut h c k i n).2⟩)) =
    (List.range (j + m)).map (fun n => (⟨tv h c k i n, 0, 0, (tipOut h c k i n).2⟩ : PEnt)) ∧
    ((List.range j).map fun n => c.ask k i n (c.lv k i).1 (c.lv k i).2) ++ asked h (tipsP c k i m ((List.range j).map fun n => ⟨tv h c k i n, 0, 0, (tipOut h c k i n).2⟩)) =
      (List.range (j + m)).map fun n => c.ask k i n (c.lv k i).1 (c.lv k i).2
  | 0, j => ⟨rfl, List.append_nil _⟩
  | m + 1, j => by
    obtain ⟨i1, i2⟩ := tips_spec k i m (j + 1)
    rw [tipsP]
    simp only [asked_bind, evalWithAnswerFn_bind, eval_tipP, asked_tipP, entry_plain h c plain, List.length_map, List.length_range]
    have e : (List.range j).map (fun n => (⟨tv h c k i n, 0, 0, (tipOut h c k i n).2⟩ : PEnt)) ++ [⟨tv h c k i j, 0, 0, (tipOut h c k i j).2⟩] = (List.range (j + 1)).map fun n => ⟨tv h c k i n, 0, 0, (tipOut h c k i n).2⟩ := by
      rw [List.range_succ, List.map_append]; rfl
    rw [e, i1, show j + (m + 1) = j + 1 + m by omega]
    refine ⟨rfl, ?_⟩
    have e' : ((List.range (j + 1)).map fun n => c.ask k i n (c.lv k i).1 (c.lv k i).2) =
        ((List.range j).map fun n => c.ask k i n (c.lv k i).1 (c.lv k i).2) ++ [c.ask k i j (c.lv k i).1 (c.lv k i).2] := by
      rw [List.range_succ, List.map_append]; rfl
    rw [← i2, e', List.append_assoc]

/-- The call of an index pair of the complete lists. -/
abbrev aq (tl tr : Tr) (k i : Nat) (p : Nat × Nat) : Query := c.ask k i 0 ((XL h c tl k i).getD p.1 0) ((XR h c tr k i).getD p.2 0)

theorem moreP_succ (b n k i : Nat) (l r : PSt) (X Y : List PEnt) (fuel : Nat) (es : List PEnt) (s : Nat) (q : List (Nat × Nat)) :
    moreP c b n k i l r X Y (fuel + 1) es s q = if n ≤ es.length then pure es else match q with
      | p :: q' => askP c k i l r p >>= fun e => moreP c b n k i l r X Y fuel (es ++ [e]) s q'
      | [] => if s < X.length + Y.length then moreP c b n k i l r X Y fuel es (s + 1) (newP b X Y s) else pure es := by
  cases q <;> rfl

include plain in
theorem more_spec {b n : Nat} {tl tr : Tr} {k i : Nat} {l r : PSt} {X Y : List PEnt} (hX : X.map PEnt.v = XL h c tl k i) (hY : Y.map PEnt.v = XR h c tr k i)
    (al : ∀ j < (XL h c tl k i).length, l.at' j = (XL h c tl k i).getD j 0) (ar : ∀ j < (XR h c tr k i).length, r.at' j = (XR h c tr k i).getD j 0) :
    ∀ fuel m s, m ≤ n → m ≤ (dt h c b tl tr k i s).length → s ≤ (XL h c tl k i).length + (XR h c tr k i).length →
      (n - m) + ((XL h c tl k i).length + (XR h c tr k i).length - s) ≤ fuel →
      evalWithAnswerFn h (moreP c b n k i l r X Y fuel ((EI h c (.join b n tl tr) k i).take m) s ((dt h c b tl tr k i s).drop m)) = EI h c (.join b n tl tr) k i ∧
      ((dA h c b tl tr k i).take m).map (aq h c tl tr k i) ++
        asked h (moreP c b n k i l r X Y fuel ((EI h c (.join b n tl tr) k i).take m) s ((dt h c b tl tr k i s).drop m)) =
        ((dA h c b tl tr k i).take n).map (aq h c tl tr k i)
  | fuel, m, s, hm, hd, hs, hf => by
    have hA : m ≤ (dA h c b tl tr k i).length := hd.trans (prefix_dI _ _ _ hs).length_le
    have hlen : ((EI h c (.join b n tl tr) k i).take m).length = m := by rw [List.length_take, EI, List.length_map, List.length_take]; omega
    have hEn : (EI h c (.join b n tl tr) k i).take n = EI h c (.join b n tl tr) k i := List.take_of_length_le (by rw [EI, List.length_map]; exact List.length_take_le _ _)
    by_cases hn : n ≤ m
    · obtain rfl : m = n := le_antisymm hm hn
      have : moreP c b m k i l r X Y fuel ((EI h c (.join b m tl tr) k i).take m) s ((dt h c b tl tr k i s).drop m) = pure ((EI h c (.join b m tl tr) k i).take m) := by
        cases fuel
        · rfl
        · rw [moreP_succ, if_pos (by rw [hlen])]
      rw [this]
      exact ⟨hEn, List.append_nil _⟩
    match fuel with
    | 0 => omega
    | fuel + 1 =>
      rw [moreP_succ, if_neg (by rw [hlen]; exact hn)]
      by_cases hq : m < (dt h c b tl tr k i s).length
      · rw [List.drop_eq_getElem_cons hq]
        have hg : (dA h c b tl tr k i)[m]? = some ((dt h c b tl tr k i s)[m]) := by
          obtain ⟨z, hz⟩ := prefix_dI b (XL h c tl k i) (XR h c tr k i) hs
          rw [dA, dt, ← hz, List.getElem?_append_left hq, List.getElem?_eq_getElem hq]
        obtain ⟨-, -, b2, -, b4⟩ := mem_dI _ _ _ (List.getElem_mem hq)
        generalize (dt h c b tl tr k i s)[m] = p at hg b2 b4 ⊢
        have hE : (EI h c (.join b n tl tr) k i)[m]? = some (mkE h c tl tr k i p) := by
          rw [EI, List.getElem?_map, List.getElem?_take_of_lt (by omega), hg]; rfl
        obtain ⟨i1, i2⟩ := more_spec (b := b) (n := n) hX hY al ar fuel (m + 1) s (by omega) hq hs (by omega)
        simp only [asked_bind, evalWithAnswerFn_bind, eval_askP, asked_askP, entry_plain h c plain, al _ b2, ar _ b4]
        have he : (⟨jv h c k i ((XL h c tl k i).getD p.1 0, (XR h c tr k i).getD p.2 0), p.1, p.2, (joinOut h c k i ((XL h c tl k i).getD p.1 0, (XR h c tr k i).getD p.2 0)).2⟩ : PEnt) = mkE h c tl tr k i p := rfl
        rw [he, ← take_next hE]
        refine ⟨i1, ?_⟩
        rw [← i2, take_next hg, List.map_append, List.append_assoc]; rfl
      · have hd' : (dt h c b tl tr k i s).length = m := by omega
        rw [List.drop_eq_nil_of_le hd'.le]
        have lX : X.length = (XL h c tl k i).length := by rw [← hX, List.length_map]
        have lY : Y.length = (XR h c tr k i).length := by rw [← hY, List.length_map]
        dsimp only
        rw [lX, lY]
        by_cases hK : s < (XL h c tl k i).length + (XR h c tr k i).length
        · rw [if_pos hK]
          have dn := dI_succ b (XL h c tl k i) (XR h c tr k i) (s := s) (A := X) (B := Y) (u := (XL h c tl k i).length) (v := (XR h c tr k i).length)
            (by rw [hX, List.take_length]) (by rw [hY, List.take_length]) (.inr le_rfl) (.inr le_rfl)
          have e : newP b X Y s = (dt h c b tl tr k i (s + 1)).drop m := by rw [dt, dn, ← hd', List.drop_left]
          rw [e]
          exact more_spec hX hY al ar fuel m (s + 1) hm (by rw [← hd']; exact (prefix_dI _ _ _ (Nat.le_succ s)).length_le) hK (by omega)
        · rw [if_neg hK]
          obtain rfl : s = (XL h c tl k i).length + (XR h c tr k i).length := by omega
          have hd'' : (dA h c b tl tr k i).length = m := hd'
          refine ⟨List.take_of_length_le (by rw [EI, List.length_map, List.length_take]; omega), ?_⟩
          rw [asked_pure, List.append_nil, List.take_of_length_le hd''.le, List.take_of_length_le (by omega)]

/-- Entry and call of an index pair, for given memories. -/
def mk2 (k i : Nat) (l r : PSt) (p : Nat × Nat) : PEnt := ⟨jv h c k i (l.at' p.1, r.at' p.2), p.1, p.2, (joinOut h c k i (l.at' p.1, r.at' p.2)).2⟩
theorem mk2_inj {k i : Nat} {l r : PSt} {p p' : Nat × Nat} (e : mk2 h c k i l r p = mk2 h c k i l r p') : p = p' := by
  simp only [mk2, PEnt.mk.injEq] at e; exact Prod.ext e.2.1 e.2.2.1

include plain in
theorem use_spec (k i : Nat) (l r : PSt) (I : List (Nat × Nat)) : ∀ (ps : List (Nat × Nat)) (Z : List PEnt) (out : List Nat), ∃ O,
    evalWithAnswerFn h (useP c k i l r (I.map (mk2 h c k i l r)) ps (I.map (mk2 h c k i l r) ++ Z) out) =
      (I.map (mk2 h c k i l r) ++ Z ++ (ps.filter (· ∉ I)).map (mk2 h c k i l r), out ++ O) ∧
    asked h (useP c k i l r (I.map (mk2 h c k i l r)) ps (I.map (mk2 h c k i l r) ++ Z) out) = (ps.filter (· ∉ I)).map (fun p => c.ask k i 0 (l.at' p.1) (r.at' p.2)) ∧
    O.map (fun j => (I.map (mk2 h c k i l r) ++ Z ++ (ps.filter (· ∉ I)).map (mk2 h c k i l r))[j]?) = ps.map fun p => some (mk2 h c k i l r p)
  | [], Z, out => ⟨[], by rw [useP]; simp, by rw [useP]; simp, rfl⟩
  | p :: ps, Z, out => by
    rw [useP]
    by_cases hp : p ∈ I
    · rcases hf : (I.map (mk2 h c k i l r)).findIdx? (fun e => e.li == p.1 && e.ri == p.2) with _ | j
      · have := List.findIdx?_eq_none_iff.1 hf _ (List.mem_map_of_mem hp)
        simp [mk2] at this
      obtain ⟨hj, hj2, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hf
      have hjv : (I.map (mk2 h c k i l r))[j] = mk2 h c k i l r p := by
        rw [List.getElem_map] at hj2 ⊢
        simp only [mk2, Bool.and_eq_true, beq_iff_eq] at hj2
        rw [show I[j]'(by simpa using hj) = p from Prod.ext hj2.1 hj2.2]
      obtain ⟨O, o1, o2, o3⟩ := use_spec k i l r I ps Z (out ++ [j])
      have e : (p :: ps).filter (· ∉ I) = ps.filter (· ∉ I) := List.filter_cons_of_neg (by simpa using hp)
      rw [e, hf]
      dsimp only
      refine ⟨j :: O, by rw [o1, List.append_assoc out]; rfl, o2, ?_⟩
      rw [List.map_cons, o3, List.append_assoc, List.getElem?_append_left hj, List.getElem?_eq_getElem hj, hjv]; rfl
    · have hf : (I.map (mk2 h c k i l r)).findIdx? (fun e => e.li == p.1 && e.ri == p.2) = none := List.findIdx?_eq_none_iff.2 fun e he => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
        by_contra hc
        simp only [mk2, Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hc
        exact hp (Prod.ext hc.1 hc.2 ▸ hq)
      rw [hf]
      simp only [asked_bind, evalWithAnswerFn_bind, eval_askP, asked_askP, entry_plain h c plain]
      obtain ⟨O, o1, o2, o3⟩ := use_spec k i l r I ps (Z ++ [mk2 h c k i l r p]) (out ++ [(I.map (mk2 h c k i l r) ++ Z).length])
      have e : (p :: ps).filter (· ∉ I) = p :: ps.filter (· ∉ I) := List.filter_cons_of_pos (by simpa using hp)
      have he : (⟨jv h c k i (l.at' p.1, r.at' p.2), p.1, p.2, (joinOut h c k i (l.at' p.1, r.at' p.2)).2⟩ : PEnt) = mk2 h c k i l r p := rfl
      have e2 : I.map (mk2 h c k i l r) ++ (Z ++ [mk2 h c k i l r p]) ++ (ps.filter (· ∉ I)).map (mk2 h c k i l r) =
          I.map (mk2 h c k i l r) ++ Z ++ (p :: ps.filter (· ∉ I)).map (mk2 h c k i l r) := by simp
      rw [e2] at o1 o3
      rw [e, he, List.append_assoc (I.map _) Z]
      refine ⟨(I.map (mk2 h c k i l r) ++ Z).length :: O, ?_, ?_, ?_⟩
      · rw [o1, List.append_assoc out]; simp
      · rw [o2]; rfl
      · rw [List.map_cons, o3, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

/-! ### No twins -/

/-- No node at or below `(k, i)` has two examined inputs with the same value. -/
def Nt : Tr → Nat → Nat → Prop
  | .tip r, k, i => (E h c (.tip r) k i).Nodup
  | .join b n l r, k, i => ((((D h c b l r k i).take n ++ (prs (agree b) (UV h c l (k - 1) (2 * i)) (UV h c r (k - 1) (2 * i + 1))).take n).dedup).map (jv h c k i)).Nodup ∧
      Nt l (k - 1) (2 * i) ∧ Nt r (k - 1) (2 * i + 1)
theorem Nt.nodup : ∀ {t : Tr} {k i : Nat}, Nt h c t k i → (E h c t k i).Nodup
  | .tip _, _, _, e => e
  | .join b n l r, k, i, e => by
    have hd : (D h c b l r k i).Nodup := disc_nodup _ _ _ (Nt.nodup e.2.1) (Nt.nodup e.2.2) _
    change (((D h c b l r k i).take n).map (jv h c k i)).Nodup
    exact (hd.sublist (List.take_sublist _ _)).map_on fun x hx y hy e' =>
      List.inj_on_of_nodup_map e.1 (List.mem_dedup.2 (List.mem_append_left _ hx)) (List.mem_dedup.2 (List.mem_append_left _ hy)) e'

/-! ### The whole phase -/

/-- Result `y` of the second phase at node `(k, i)`. -/
structure Bt (t : Tr) (k i : Nat) (y : PSt × Nat × List Nat) : Prop where
  es : ∃ X, y.1.es = EI h c t k i ++ X
  len : y.2.1 = (EI h c t k i).length
  uv : y.2.2.map y.1.at' = UV h c t k i
  lt : ∀ j ∈ y.2.2, j < y.1.es.length
  one : ∀ j ∈ y.2.2, ∀ j' < y.1.es.length, y.1.at' j' = y.1.at' j → j' = j
  al : ∀ j ∈ y.2.2, Alone h c t k i (Lx h c t k i) (y.1.pick j)
  nd : y.2.2.Nodup

theorem pick_val (st : PSt) (j : Nat) : (st.pick j).val = st.at' j := by cases st <;> rfl

theorem Bt.at {t : Tr} {k i : Nat} {y : PSt × Nat × List Nat} (e : Bt h c t k i y) : y.1.es.take y.2.1 = EI h c t k i ∧
    (E h c t k i).length ≤ y.1.es.length ∧ ∀ j < (E h c t k i).length, y.1.at' j = (E h c t k i).getD j 0 := by
  obtain ⟨X, hX⟩ := e.es
  refine ⟨by rw [hX, e.len, List.take_left], by rw [hX, List.length_append, EI_len]; omega, fun j hj => ?_⟩
  rw [at_eq, hX, List.map_append, EI_v, List.getD_append _ _ _ _ hj]

set_option maxHeartbeats 600000 in
include plain in
theorem batchP_spec : ∀ t k i p, PreP h c t k i p → Bt h c t k i (evalWithAnswerFn h (batchP c t k i p)) ∧
    (∀ q, q ∈ asked h (batchP c t k i p) ++ (ltP h c t k i p).qs c k i ↔ q ∈ (Lx h c t k i).qs c k i) ∧
    (asked h (batchP c t k i p)).length + (ltP h c t k i p).sz ≤ t.hardAt ∧
    (Nt h c t k i → (asked h (batchP c t k i p)).length + (ltP h c t k i p).sz = (Lx h c t k i).sz)
  | .tip r, k, i, .tip es, e => by
    obtain ⟨e1, e2⟩ := e
    generalize hm : es.length = m at e1 e2
    have e3 : es = (List.range m).map fun n => ⟨tv h c k i n, 0, 0, (tipOut h c k i n).2⟩ := by rw [e2, EI, ← List.map_take, List.take_range, min_eq_left e1]
    obtain ⟨t1, t2⟩ := tips_spec h c plain k i (r - m) m
    rw [show m + (r - m) = r by omega, ← e3] at t1 t2
    rw [batchP, hm]
    simp only [asked_bind, evalWithAnswerFn_bind, asked_pure, evalWithAnswerFn_pure, List.append_nil, t1]
    have hE : (List.range r).map (fun n => (⟨tv h c k i n, 0, 0, (tipOut h c k i n).2⟩ : PEnt)) = EI h c (.tip r) k i := rfl
    have hv := EI_v h c (.tip r) k i
    have hL : (EI h c (.tip r) k i).length = r := by rw [← hE]; simp
    have hLE : (E h c (.tip r) k i).length = r := by rw [← EI_len, hL]
    have hat : ∀ j, (PSt.tip (EI h c (.tip r) k i)).at' j = (E h c (.tip r) k i).getD j 0 := fun j => by rw [at_eq, PSt.es, hv]
    have hat' : ∀ j, ((EI h c (.tip r) k i).getD j default).v = (E h c (.tip r) k i).getD j 0 := hat
    have hg : ∀ j < r, (E h c (.tip r) k i).getD j 0 = tv h c k i j := fun j hj => by simp [E, hj]
    rw [hE]
    have hmem : ∀ j ∈ loneP (EI h c (.tip r) k i) (List.range (EI h c (.tip r) k i).length), j < r ∧ (E h c (.tip r) k i).count ((E h c (.tip r) k i).getD j 0) = 1 := fun j hj => by
      obtain ⟨a, b⟩ := List.mem_filter.1 hj
      rw [hL] at a
      rw [hv, hat'] at b
      exact ⟨List.mem_range.1 a, beq_iff_eq.1 b⟩
    have hq : (ltP h c (.tip r) k i (.tip es)) = .tip (List.range m) := by
      change Lt.tip (List.range es.length) = _; rw [hm]
    rw [hq]
    have hlen := congrArg List.length t2
    simp only [List.length_append, List.length_map, List.length_range] at hlen
    refine ⟨⟨⟨[], (List.append_nil _).symm⟩, rfl, ?_, fun j hj => ?_, fun j hj j' hj' e => ?_, fun j hj => ?_, List.nodup_range.filter _⟩, fun q => ?_, ?_, fun _ => ?_⟩
    · dsimp only
      have : ((List.range r).map (PSt.tip (EI h c (.tip r) k i)).at') = E h c (.tip r) k i := by
        have a := map_getD (E h c (.tip r) k i)
        rw [hLE] at a
        conv_rhs => rw [← a]
        exact List.map_congr_left fun j _ => hat j
      rw [UV, lon]
      conv_rhs => rw [← this, List.filter_map]
      rw [this, loneP, hL, hv]; rfl
    · dsimp only [PSt.es]; rw [hL]; exact (hmem j hj).1
    · obtain ⟨a, b⟩ := hmem j hj
      dsimp only [PSt.es] at hj'
      rw [hL] at hj'
      dsimp only at e
      rw [hat, hat] at e
      exact lone_index (by rw [hLE]; exact a) (by rw [hLE]; exact hj') b e
    · obtain ⟨a, b⟩ := hmem j hj
      refine ⟨a, ?_, List.mem_range.2 a, fun n' hn' e => ?_⟩
      · simp [EI, a, tv]
      have hn' := List.mem_range.1 hn'
      refine lone_index (by rw [hLE]; exact a) (by rw [hLE]; exact hn') b ?_
      rw [hg n' hn', e]; exact hat' j
    · rw [Lx, Lt.qs, Lt.qs, ← t2, List.mem_append, List.mem_append, or_comm]
    · rw [Lt.sz, List.length_range, Tr.hardAt]; omega
    · rw [Lt.sz, Lx, Lt.sz, List.length_range, List.length_range]; omega
  | .tip _, _, _, .join .., e => e.elim
  | .join .., _, _, .tip _, e => e.elim
  | .join b n tl tr, k, i, .join es l r s q, e => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
    obtain ⟨a1, a2, a3, a4⟩ := batchP_spec tl (k - 1) (2 * i) l e6
    obtain ⟨b1, b2, b3, b4⟩ := batchP_spec tr (k - 1) (2 * i + 1) r e7
    rw [batchP]
    simp only [asked_bind, evalWithAnswerFn_bind, asked_pure, evalWithAnswerFn_pure, List.append_nil]
    rw [ltP]
    generalize asked h (batchP c tl (k - 1) (2 * i) l) = Al at a2 a3 a4 ⊢
    generalize asked h (batchP c tr (k - 1) (2 * i + 1) r) = Ar at b2 b3 b4 ⊢
    generalize evalWithAnswerFn h (batchP c tl (k - 1) (2 * i) l) = yl at a1 ⊢
    generalize evalWithAnswerFn h (batchP c tr (k - 1) (2 * i + 1) r) = yr at b1 ⊢
    obtain ⟨l', nl, ul⟩ := yl
    obtain ⟨r', nr, ur⟩ := yr
    obtain ⟨c1, c2, c3⟩ := Bt.at h c a1
    obtain ⟨d1, d2, d3⟩ := Bt.at h c b1
    dsimp only at c1 c2 c3 d1 d2 d3 ⊢
    have hnl : nl = (XL h c tl k i).length := a1.len.trans (EI_len ..)
    have hnr : nr = (XR h c tr k i).length := b1.len.trans (EI_len ..)
    rw [c1, d1]
    generalize hm : es.length = m at e1 e2 e3 e5 ⊢
    subst e2 e5
    obtain ⟨m1, m2⟩ := more_spec h c plain (b := b) (n := n) (EI_v h c tl (k - 1) (2 * i)) (EI_v h c tr (k - 1) (2 * i + 1)) c3 d3 (n + nl + nr) m s e1 e3 e4 (by omega)
    rw [m1]
    generalize asked h (moreP c b n k i l' r' _ _ _ _ _ _) = Am at m2 ⊢
    -- the complete list, by index
    set I := (dA h c b tl tr k i).take n with hI
    have iI : ∀ p ∈ I, p.1 < (XL h c tl k i).length ∧ p.2 < (XR h c tr k i).length := fun p hp => by
      obtain ⟨-, -, x, -, y⟩ := mem_dI _ _ _ (List.mem_of_mem_take hp); exact ⟨x, y⟩
    let V : Nat × Nat → Node × Node := fun p => (l'.at' p.1, r'.at' p.2)
    have vI : ∀ p ∈ I, V p = vp (XL h c tl k i) (XR h c tr k i) p := fun p hp => Prod.ext (c3 _ (iI p hp).1) (d3 _ (iI p hp).2)
    have hF : EI h c (.join b n tl tr) k i = I.map (mk2 h c k i l' r') := by
      rw [EI]
      refine List.map_congr_left fun p hp => ?_
      have := vI p hp
      rw [mkE, mk2, ← this]
    have hD : (D h c b tl tr k i).take n = I.map V := by
      rw [D_eq, ← List.map_take]; exact List.map_congr_left fun p hp => (vI p hp).symm
    have nI : I.Nodup := (nodup_dI _ _ _ _).sublist (List.take_sublist _ _)
    -- the pairs of usable entries
    set C := (pairsP b l' r' ul ur).take n with hC
    have mC : ∀ p ∈ C, p.1 ∈ ul ∧ p.2 ∈ ur ∧ agree b (l'.at' p.1) (r'.at' p.2) = true := fun p hp =>
      (mem_prs (fun x y => agree b (l'.at' x) (r'.at' y)) ul ur p).1 (List.mem_of_mem_take hp)
    have nC : C.Nodup := (prs_nodup (fun x y => agree b (l'.at' x) (r'.at' y)) ul ur a1.nd b1.nd).sublist (List.take_sublist _ _)
    have hG : (prs (agree b) (UV h c tl (k - 1) (2 * i)) (UV h c tr (k - 1) (2 * i + 1))).take n = C.map V := by
      rw [← a1.uv, ← b1.uv, prs_map2, ← List.map_take]; rfl
    obtain ⟨O, o1, o2, o3⟩ := use_spec h c plain k i l' r' I C [] []
    rw [List.append_nil, ← hF] at o1 o2 o3
    rw [o1, o2]
    set N := C.filter (· ∉ I) with hN
    have mN : ∀ p, p ∈ I ++ N ↔ p ∈ I ∨ p ∈ C := fun p => by
      rw [List.mem_append, hN, List.mem_filter, decide_eq_true_eq]
      by_cases hp : p ∈ I <;> simp [hp]
    have nN : (I ++ N).Nodup := List.nodup_append'.2 ⟨nI, nC.filter _, fun p hp hp' => by
      have := (List.mem_filter.1 hp').2; simp [hp] at this⟩
    have hES : EI h c (.join b n tl tr) k i ++ N.map (mk2 h c k i l' r') = (I ++ N).map (mk2 h c k i l' r') := by rw [List.map_append, hF]
    rw [hES] at o3 ⊢
    rw [List.nil_append]
    -- a pair of usable entries has no second index pair
    have key : ∀ p ∈ C, ∀ p' ∈ I ++ N, V p' = V p → p' = p := fun p hp p' hp' e => by
      obtain ⟨x1, x2, -⟩ := mC p hp
      have lt' : p'.1 < l'.es.length ∧ p'.2 < r'.es.length := by
        rcases (mN p').1 hp' with a | a
        · exact ⟨(iI p' a).1.trans_le c2, (iI p' a).2.trans_le d2⟩
        · exact ⟨a1.lt _ (mC p' a).1, b1.lt _ (mC p' a).2.1⟩
      exact Prod.ext (a1.one _ x1 _ lt'.1 (Prod.ext_iff.1 e).1) (b1.one _ x2 _ lt'.2 (Prod.ext_iff.1 e).2)
    set J := ((D h c b tl tr k i).take n ++ (prs (agree b) (UV h c tl (k - 1) (2 * i)) (UV h c tr (k - 1) (2 * i + 1))).take n).dedup with hJ
    have mJ : ∀ x, x ∈ J ↔ x ∈ (I ++ N).map V := fun x => by
      rw [hJ, List.mem_dedup, hD, hG, List.mem_append, List.mem_map, List.mem_map, List.mem_map]
      constructor
      · rintro (⟨p, hp, e⟩ | ⟨p, hp, e⟩)
        · exact ⟨p, (mN p).2 (.inl hp), e⟩
        · exact ⟨p, (mN p).2 (.inr hp), e⟩
      · rintro ⟨p, hp, e⟩
        exact ((mN p).1 hp).imp (fun a => ⟨p, a, e⟩) fun a => ⟨p, a, e⟩
    have nJ : J.Nodup := List.nodup_dedup _
    have vES : ((I ++ N).map (mk2 h c k i l' r')).map PEnt.v = (I ++ N).map fun p => jv h c k i (V p) := by rw [List.map_map]; rfl
    have cnt : ∀ p ∈ C, ((I ++ N).map fun p => jv h c k i (V p)).count (jv h c k i (V p)) = 1 ↔ (J.map (jv h c k i)).count (jv h c k i (V p)) = 1 := fun p hp => by
      rw [count_map_eq_one (fun p => jv h c k i (V p)) _ nN p ((mN p).2 (.inr hp)), count_map_eq_one (jv h c k i) J nJ (V p) ((mJ _).2 (List.mem_map_of_mem ((mN p).2 (.inr hp))))]
      constructor
      · intro a x hx hne
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 ((mJ x).1 hx)
        exact a p' hp' fun e => hne (by rw [e])
      · intro a p' hp' hne
        exact a _ ((mJ _).2 (List.mem_map_of_mem hp')) fun e => hne (key p hp p' hp' e)
    have hO : ∀ j ∈ O, ∃ p ∈ C, ((I ++ N).map (mk2 h c k i l' r'))[j]? = some (mk2 h c k i l' r' p) := fun j hj => by
      have : ((I ++ N).map (mk2 h c k i l' r'))[j]? ∈ O.map fun j => ((I ++ N).map (mk2 h c k i l' r'))[j]? := List.mem_map_of_mem (f := fun j => ((I ++ N).map (mk2 h c k i l' r'))[j]?) hj
      rw [o3] at this
      obtain ⟨p, hp, e⟩ := List.mem_map.1 this
      exact ⟨p, hp, e.symm⟩
    have gO : ∀ {j p}, ((I ++ N).map (mk2 h c k i l' r'))[j]? = some (mk2 h c k i l' r' p) → ((I ++ N).map (mk2 h c k i l' r')).getD j default = mk2 h c k i l' r' p :=
      fun e => by rw [List.getD_eq_getElem?_getD, e]; rfl
    have atO : ∀ j, (PSt.join ((I ++ N).map (mk2 h c k i l' r')) l' r' s ((dt h c b tl tr k i s).drop m)).at' j = (((I ++ N).map (mk2 h c k i l' r')).getD j default).v := fun _ => rfl
    have hmem : ∀ j ∈ loneP ((I ++ N).map (mk2 h c k i l' r')) O, ∃ p ∈ C, ((I ++ N).map (mk2 h c k i l' r'))[j]? = some (mk2 h c k i l' r' p) ∧
        ((I ++ N).map fun p => jv h c k i (V p)).count (jv h c k i (V p)) = 1 := fun j hj => by
      obtain ⟨x, y⟩ := List.mem_filter.1 hj
      obtain ⟨p, hp, e⟩ := hO j x
      rw [vES, gO e] at y
      exact ⟨p, hp, e, beq_iff_eq.1 y⟩
    have nO : O.Nodup := by
      have : (O.map fun j => ((I ++ N).map (mk2 h c k i l' r'))[j]?).Nodup := by
        rw [o3]; exact nC.map fun p p' e => mk2_inj h c (Option.some.inj e)
      exact this.of_map
    have jl : ∀ {j p}, ((I ++ N).map (mk2 h c k i l' r'))[j]? = some (mk2 h c k i l' r' p) → j < ((I ++ N).map (mk2 h c k i l' r')).length := fun e =>
      (List.getElem?_eq_some_iff.1 e).1
    have lI : I.length ≤ n := List.length_take_le _ _
    have lm := congrArg List.length m2
    have hA : m ≤ (dA h c b tl tr k i).length := e3.trans (prefix_dI _ _ _ e4).length_le
    rw [List.length_append, List.length_map, List.length_map, List.length_take, min_eq_left hA] at lm
    have lN : N.length ≤ C.length := List.length_filter_le _ _
    have lC : C.length ≤ n := List.length_take_le _ _
    have lD : ((D h c b tl tr k i).take m).length = m := by rw [List.length_take, D_len, min_eq_left hA]
    refine ⟨⟨⟨N.map (mk2 h c k i l' r'), hES.symm⟩, rfl, ?_, fun j hj => ?_, fun j hj j' hj' e => ?_, fun j hj => ?_, nO.filter _⟩, fun q => ?_, ?_, fun ht => ?_⟩
    · dsimp only
      have mO : O.map (PSt.join ((I ++ N).map (mk2 h c k i l' r')) l' r' s ((dt h c b tl tr k i s).drop m)).at' = (C.map V).map (jv h c k i) := by
        have := congrArg (List.map fun o : Option PEnt => (o.getD default).v) o3
        rw [List.map_map, List.map_map] at this
        rw [List.map_map]
        refine Eq.trans (List.map_congr_left fun j _ => ?_) this
        rw [atO, List.getD_eq_getElem?_getD]; rfl
      rw [UV, ← hJ, hG, ← mO, lon, List.filter_map, loneP]
      refine congrArg _ (List.filter_congr fun j hj => ?_)
      obtain ⟨p, hp, e⟩ := hO j hj
      rw [vES, Function.comp_apply, atO, gO e, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact cnt p hp
    · obtain ⟨p, _, e, _⟩ := hmem j hj; exact jl e
    · obtain ⟨p, hp, e', hc⟩ := hmem j hj
      dsimp only at e
      rw [at_eq, at_eq, PSt.es, vES] at e
      have hj'' : j' < ((I ++ N).map fun p => jv h c k i (V p)).length := by simpa [PSt.es] using hj'
      have hjj : j < ((I ++ N).map fun p => jv h c k i (V p)).length := by simpa using jl e'
      refine lone_index hjj hj'' ?_ e
      have : ((I ++ N).map fun p => jv h c k i (V p)).getD j 0 = jv h c k i (V p) := by
        rw [← vES, List.getD_eq_getElem?_getD, List.getElem?_map, e']; rfl
      rw [this]; exact hc
    · obtain ⟨p, hp, e', hc⟩ := hmem j hj
      obtain ⟨x1, x2, x3⟩ := mC p hp
      dsimp only
      rw [PSt.pick, gO e', Lx]
      refine ⟨?_, ?_, ?_, fun x hx e => ?_, a1.al _ x1, b1.al _ x2⟩
      · rw [pick_val, pick_val]; exact x3
      · rw [pick_val, pick_val]; rfl
      · rw [pick_val, pick_val]; exact (mJ _).2 (List.mem_map_of_mem (f := V) ((mN p).2 (.inr hp)))
      · rw [pick_val, pick_val]
        by_contra hne
        exact (count_map_eq_one (jv h c k i) J nJ (V p) ((mJ _).2 (List.mem_map_of_mem ((mN p).2 (.inr hp))))).1 ((cnt p hp).1 hc) x hx hne e
    · have q1 : q ∈ J.map (fun p => c.ask k i 0 p.1 p.2) ↔ q ∈ I.map (aq h c tl tr k i) ∨ q ∈ N.map fun p => c.ask k i 0 (l'.at' p.1) (r'.at' p.2) := by
        have : J.map (fun p => c.ask k i 0 p.1 p.2) ⊆ ((I ++ N).map V).map (fun p => c.ask k i 0 p.1 p.2) ∧ ((I ++ N).map V).map (fun p => c.ask k i 0 p.1 p.2) ⊆ J.map (fun p => c.ask k i 0 p.1 p.2) :=
          ⟨List.map_subset _ fun x hx => (mJ x).1 hx, List.map_subset _ fun x hx => (mJ x).2 hx⟩
        have e8 : I.map (aq h c tl tr k i) = I.map fun p => c.ask k i 0 (l'.at' p.1) (r'.at' p.2) := List.map_congr_left fun p hp => by
          rw [aq, ← c3 _ (iI p hp).1, ← d3 _ (iI p hp).2]
        rw [e8, ← List.mem_append, ← List.map_append]
        have e9 : ((I ++ N).map V).map (fun p => c.ask k i 0 p.1 p.2) = (I ++ N).map fun p => c.ask k i 0 (l'.at' p.1) (r'.at' p.2) := by rw [List.map_map]; rfl
        rw [← e9]
        exact ⟨fun a => this.1 a, fun a => this.2 a⟩
      have q2 : q ∈ I.map (aq h c tl tr k i) ↔ q ∈ ((D h c b tl tr k i).take m).map (fun p => c.ask k i 0 p.1 p.2) ∨ q ∈ Am := by
        rw [← m2, List.mem_append, D_eq, ← List.map_take, List.map_map]; rfl
      have q3 := a2 q
      have q4 := b2 q
      rw [Lx, Lt.qs, Lt.qs]
      simp only [List.mem_append] at q3 q4 ⊢
      rw [← hJ, q1, q2, ← q3, ← q4]
      exact or7
    · rw [Lt.sz, lD, Tr.hardAt]
      simp only [List.length_append, List.length_map]
      omega
    · have inj : ((I ++ N).map V).Nodup := by
        have hd : (I.map V).Nodup := by
          rw [← hD]
          exact (disc_nodup _ _ _ (Nt.nodup h c ht.2.1) (Nt.nodup h c ht.2.2) _ : (D h c b tl tr k i).Nodup).sublist (List.take_sublist _ _)
        refine nN.map_on fun p hp p' hp' e => ?_
        rcases (mN p').1 hp' with x | x
        · rcases (mN p).1 hp with y | y
          · exact List.inj_on_of_nodup_map hd y x e
          · exact (key p y p' hp' e.symm).symm
        · exact key p' x p hp e
      have hl := ((List.perm_ext_iff_of_nodup nJ inj).2 mJ).length_eq
      have z1 := a4 ht.2.1
      have z2 := b4 ht.2.2
      rw [Lt.sz, lD, Lx, Lt.sz, ← hJ, hl]
      simp only [List.length_append, List.length_map]
      omega

end
end ShrincsGolfCandidate.S2769.SearchP

end E1SearchP4

section E1SearchP5

/-!
# The program's search and `searchM` (`SearchP5.lean`)

For every hash: same result (`searchP_eq`), same set of inputs (`searchP_mem`), at most `Tr.hard` calls with repeats (`searchP_calls`), at least as many
calls as `searchM` (`searchP_ge`), and equally many without twins (`searchP_len`) or on a good table (`searchP_good`).
-/

namespace ShrincsGolfCandidate.S2769.SearchP

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure)
open ShrincsGolfCandidate.Match (disc prs mem_prs)

attribute [local irreducible] merkleNodeOf

theorem or4 {A B C D : Prop} : (A ∨ B) ∨ C ∨ D ↔ (C ∨ A) ∨ D ∨ B := by tauto

section
variable (h : Hash) (c : Ctx)

/-- A value has one chosen tree below it. -/
theorem alone_uniq : ∀ {t : Tr} {k i : Nat} {L : Lt} {v w : VT}, Alone h c t k i L v → Alone h c t k i L w → v.val = w.val → v = w
  | .tip _, _, _, .tip _, .low v n mid, .low w n' mid', e, e', hv => by
    obtain rfl : v = w := hv
    have hn := e'.2.2.2 n e.2.2.1 (congrArg Prod.fst e.2.1.symm)
    subst n'
    rw [Prod.mk.inj (e.2.1.trans e'.2.1.symm) |>.2]
  | .join .., _, _, .join .., .up v a b mid, .up w a' b' mid', e, e', hv => by
    obtain rfl : v = w := hv
    have hp := Prod.ext_iff.1 (e'.2.2.2.1 _ e.2.2.1 (congrArg Prod.fst e.2.1.symm))
    have ha := alone_uniq e.2.2.2.2.1 e'.2.2.2.2.1 hp.1
    have hb := alone_uniq e.2.2.2.2.2 e'.2.2.2.2.2 hp.2
    subst a' b'
    rw [Prod.mk.inj (e.2.1.trans e'.2.1.symm) |>.2]
  | .tip _, _, _, .tip _, .up .., _, e, _, _ => e.elim
  | .tip _, _, _, .tip _, .low .., .up .., _, e, _ => e.elim
  | .tip _, _, _, .join .., _, _, e, _, _ => e.elim
  | .join .., _, _, .tip _, _, _, e, _, _ => e.elim
  | .join .., _, _, .join .., .low .., _, e, _, _ => e.elim
  | .join .., _, _, .join .., .up .., .low .., _, e, _ => e.elim

/-- Chosen trees of the lazy phase. -/
theorem pick_mk : ∀ {t : Tr} {k i m j : Nat}, Ok h c t k i m → j < m → Mk h c t k i m ((stP h c t k i m).pick j)
  | .tip r, k, i, m, j, e, hj => by
    have e : m ≤ r := e
    refine ⟨hj, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
    simp [EI, tv, show j < r by omega]
  | .join b n l r, k, i, m, j, e, hj => by
    have hd := dt_ta h c e.2.1
    have hj' : j < (dt h c b l r k i (ta h c b l r k i m)).length := by omega
    have hg : (dA h c b l r k i)[j]? = some ((dt h c b l r k i (ta h c b l r k i m))[j]) := by
      obtain ⟨z, hz⟩ := prefix_dI b (XL h c l k i) (XR h c r k i) (ta_le h c b l r k i m)
      rw [dA, dt, ← hz, List.getElem?_append_left hj', List.getElem?_eq_getElem hj']
    obtain ⟨-, b1, -, b3, -⟩ := mem_dI _ _ _ (List.getElem_mem hj')
    generalize (dt h c b l r k i (ta h c b l r k i m))[j] = p at hg b1 b3
    have hE : ((EI h c (.join b n l r) k i).take m).getD j default = mkE h c l r k i p := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, EI, List.getElem?_map, List.getElem?_take_of_lt (by have := e.1; omega), hg]; rfl
    rw [stP, PSt.pick, hE]
    refine ⟨?_, ?_, pick_mk e.2.2.1 b1, pick_mk e.2.2.2 b3⟩
    · rw [pick_val, pick_val, mkE, at_stP h c _ _ _ b1, at_stP h c _ _ _ b3]; rfl
    · rw [pick_val, pick_val, mkE, at_stP h c _ _ _ b1, at_stP h c _ _ _ b3, D_eq, ← List.map_take]
      exact List.mem_map.2 ⟨p, List.mem_of_getElem? ((List.getElem?_take_of_lt hj).trans hg), rfl⟩

/-- Both searches, below any node. -/
def sP (b : Nat) (tl tr : Tr) (k i : Nat) : OracleComp HashSpec (Option (VT × VT)) := do
  let (_, h) ← fillP b (nextP c tl (k - 1) (2 * i)) (nextP c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨PSt.init tl, PSt.init tr, 0, []⟩
  match h.q, h.l.twins || h.r.twins with
  | p :: _, false => pure (some (h.l.pick p.1, h.r.pick p.2))
  | _, _ => do
      let (l, _, ul) ← batchP c tl (k - 1) (2 * i) h.l
      let (r, _, ur) ← batchP c tr (k - 1) (2 * i + 1) h.r
      pure ((pairsP b l r ul ur).head?.map fun p => (l.pick p.1, r.pick p.2))
def sM (b : Nat) (tl tr : Tr) (k i : Nat) : OracleComp HashSpec (Option (VT × VT)) := do
  let (_, h) ← fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨St.init tl, St.init tr, [], [], []⟩
  match h.q with
  | p :: _ => pure (some p)
  | [] => do
      let L ← batchM c tl (k - 1) (2 * i) h.l
      let R ← batchM c tr (k - 1) (2 * i + 1) h.r
      pure (pairs b L.2 R.2).head?

theorem lt_init : ∀ t k i, (lt (St.init t)).qs c k i = []
  | .tip _, _, _ => rfl
  | .join _ _ l r, k, i => by simp [St.init, lt, Lt.qs, lt_init l, lt_init r]
theorem lz_zero (t k i) : (Lz h c t k i 0).qs c k i = [] := by rw [← Inv.lt h c (inv_init h c t k i), lt_init]

/-- The second phases give the same pair. -/
theorem second_eq {b : Nat} {tl tr : Tr} {k i : Nat} {yl yr : PSt × Nat × List Nat} (a : Bt h c tl (k - 1) (2 * i) yl) (a' : Bt h c tr (k - 1) (2 * i + 1) yr)
    {L R : List VT} (l1 : L.map VT.val = UV h c tl (k - 1) (2 * i)) (l2 : ∀ u ∈ L, Alone h c tl (k - 1) (2 * i) (Lx h c tl (k - 1) (2 * i)) u)
    (r1 : R.map VT.val = UV h c tr (k - 1) (2 * i + 1)) (r2 : ∀ u ∈ R, Alone h c tr (k - 1) (2 * i + 1) (Lx h c tr (k - 1) (2 * i + 1)) u) :
    ((pairsP b yl.1 yr.1 yl.2.2 yr.2.2).head?.map fun p => (yl.1.pick p.1, yr.1.pick p.2)) = (pairs b L R).head? := by
  have e1 : (pairsP b yl.1 yr.1 yl.2.2 yr.2.2).map (Prod.map yl.1.at' yr.1.at') = (pairs b L R).map (Prod.map VT.val VT.val) := by
    rw [map_pairs, l1, r1, ← a.uv, ← a'.uv, prs_map2]; rfl
  rcases hp : pairsP b yl.1 yr.1 yl.2.2 yr.2.2 with _ | ⟨p, ps⟩ <;> rcases hq : pairs b L R with _ | ⟨q, qs⟩ <;> rw [hp, hq] at e1
  · rfl
  · cases e1
  · cases e1
  · obtain ⟨e2, -⟩ := List.cons.inj e1
    have m1 : p.1 ∈ yl.2.2 ∧ p.2 ∈ yr.2.2 ∧ _ := (mem_prs (fun x y => agree b (yl.1.at' x) (yr.1.at' y)) yl.2.2 yr.2.2 p).1 (by
      change p ∈ pairsP b yl.1 yr.1 yl.2.2 yr.2.2; rw [hp]; exact List.mem_cons_self ..)
    obtain ⟨n1, n2, -⟩ := mem_pairs (b := b) (L := L) (R := R) (p := q) (by rw [hq]; exact List.mem_cons_self ..)
    have e3 := Prod.ext_iff.1 e2
    refine congrArg some (Prod.ext ?_ ?_)
    · exact alone_uniq h c (a.al _ m1.1) (l2 _ n1) ((pick_val _ _).trans e3.1)
    · exact alone_uniq h c (a'.al _ m1.2.1) (r2 _ n2) ((pick_val _ _).trans e3.2)

variable (plain : Plain c)

include plain in
/-- **Going on after a twin changes nothing.** -/
theorem cmp (b n : Nat) (tl tr : Tr) (k i : Nat) : evalWithAnswerFn h (sP c b tl tr k i) = evalWithAnswerFn h (sM c b tl tr k i) ∧
    ((asked h (sP c b tl tr k i)).Perm (asked h (sM c b tl tr k i)) ∨
      ((asked h (sM c b tl tr k i)).Perm ((Lx h c tl (k - 1) (2 * i)).qs c (k - 1) (2 * i) ++ (Lx h c tr (k - 1) (2 * i + 1)).qs c (k - 1) (2 * i + 1)) ∧
        (∀ q, q ∈ asked h (sP c b tl tr k i) ↔ q ∈ (Lx h c tl (k - 1) (2 * i)).qs c (k - 1) (2 * i) ++ (Lx h c tr (k - 1) (2 * i + 1)).qs c (k - 1) (2 * i + 1)) ∧
        (asked h (sP c b tl tr k i)).length ≤ tl.hardAt + tr.hardAt ∧
        (Nt h c tl (k - 1) (2 * i) → Nt h c tr (k - 1) (2 * i + 1) →
          (asked h (sP c b tl tr k i)).length = (Lx h c tl (k - 1) (2 * i)).sz + (Lx h c tr (k - 1) (2 * i + 1)).sz) ∧
        (WFt (.join b n tl tr) → ¬ Gd h c (.join b n tl tr) k i))) := by
  -- lazy phase of `searchM`
  have i0 : Flt h c b tl tr k i 0 0 ⟨St.init tl, St.init tr, [], [], []⟩ :=
    ⟨inv_init h c tl _ _, inv_init h c tr _ _, rfl, rfl, rfl, by simp, by simp, by simp, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  obtain ⟨p1, p2⟩ := fill_spec h c (b := b) (next_spec h c tl (k - 1) (2 * i)) (next_spec h c tr (k - 1) (2 * i + 1)) 0 (tl.cap + tr.cap)
    ⟨St.init tl, St.init tr, [], [], []⟩ 0 i0 (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.le_add_right _ _)
  have go : ∀ S, Ok h c tl (k - 1) (2 * i) ((S + 1) / 2) → Ok h c tr (k - 1) (2 * i + 1) (S / 2) → Nf h c tl (k - 1) (2 * i) ((S + 1) / 2) →
      Nf h c tr (k - 1) (2 * i + 1) (S / 2) → 0 + 1 ≤ (dt h c b tl tr k i S).length →
      (evalWithAnswerFn h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨St.init tl, St.init tr, [], [], []⟩)).1 = true :=
    fun S o1 o2 n1 n2 hS => fill_go h c (next_spec h c tl (k - 1) (2 * i)) (next_spec h c tr (k - 1) (2 * i + 1)) (next_go h c o1 n1) (next_go h c o2 n2)
      (by rw [len_dI]; exact hS) _ _ 0 i0 (by
        have a1 : (S + 1) / 2 ≤ _ := o1.le
        have a2 : S / 2 ≤ _ := o2.le
        have a3 := E_len h c tl (k - 1) (2 * i)
        have a4 := E_len h c tr (k - 1) (2 * i + 1)
        omega)
  simp only [Lt.log_plain h c plain, lt_init] at p1
  -- lazy phase of the program
  have hh : (⟨PSt.init tl, PSt.init tr, 0, []⟩ : HalfP) = hf h c b tl tr k i 0 0 := by
    have : dt h c b tl tr k i 0 = [] := rfl
    rw [hf, this, ← stP_init h c tl (k - 1) (2 * i), ← stP_init h c tr (k - 1) (2 * i + 1)]; rfl
  obtain ⟨q1, q2⟩ := fillP_spec h c (b := b) (nextP_spec h c tl (k - 1) (2 * i)) (nextP_spec h c tr (k - 1) (2 * i + 1)) 0 (tl.cap + tr.cap) 0
    (ok_zero h c tl _ _) (ok_zero h c tr _ _) (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _) (Nat.le_add_right _ _)
  rw [← hh] at q1 q2
  simp only [Lt.log_plain h c plain, show (0 + 1) / 2 = 0 from rfl, lz_zero] at q1
  rw [sP, sM]
  simp only [asked_bind, evalWithAnswerFn_bind]
  generalize evalWithAnswerFn h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨St.init tl, St.init tr, [], [], []⟩) = y at p1 p2 go ⊢
  generalize asked h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨St.init tl, St.init tr, [], [], []⟩) = A at p1 ⊢
  generalize evalWithAnswerFn h (fillP b (nextP c tl (k - 1) (2 * i)) (nextP c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨PSt.init tl, PSt.init tr, 0, []⟩) = z at q1 q2 ⊢
  generalize asked h (fillP b (nextP c tl (k - 1) (2 * i)) (nextP c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨PSt.init tl, PSt.init tr, 0, []⟩) = B at q1 ⊢
  obtain ⟨ok, ⟨l', r', xs', ys', q'⟩⟩ := y
  obtain ⟨okP, ⟨lP, rP, sS, qP⟩⟩ := z
  rw [List.append_nil, List.append_nil] at p1 q1
  dsimp only at p1 p2 q1 q2 go ⊢
  rcases p2 with ⟨o1, o2, s, f1, f2⟩ | ⟨o1, o2, f1, f2, f3⟩
  · -- `searchM` finds a pair, so no list has a twin
    obtain ⟨t1, t2, t3⟩ := fl_ta h c f1 o2 f2
    obtain ⟨kl, nl⟩ := inv_ok h c f1.l
    obtain ⟨kr, nr⟩ := inv_ok h c f1.r
    rw [len_dI] at t2
    rcases q2 with ⟨S, z1, -, -, -, z5⟩ | ⟨-, -, -, -, -, -, z7⟩
    swap
    · rw [t3] at z7
      exact absurd ⟨t2.trans (prefix_dI _ _ _ t1).length_le, kl, kr⟩ z7
    obtain rfl : S = s := z5.symm.trans t3
    obtain ⟨p, q', rfl⟩ := List.exists_cons_of_ne_nil o2
    simp only [hf, List.drop_zero, Prod.mk.injEq, HalfP.mk.injEq] at z1
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := z1
    have hq := f1.q
    rw [disc_dI, List.drop_zero] at hq
    rcases hc : dt h c b tl tr k i sS with _ | ⟨w, ws⟩
    · change 0 + 1 ≤ (dt h c b tl tr k i sS).length at t2; rw [hc] at t2; exact absurd t2 (by simp)
    rw [show dI b (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) sS = w :: ws from hc, List.map_cons, List.map_cons] at hq
    have hv := Prod.ext_iff.1 (List.cons.inj hq).1
    obtain ⟨-, b1, -, b3, -⟩ := mem_dI b (XL h c tl k i) (XR h c tr k i) (s := sS) (p := w) (by
      change w ∈ dt h c b tl tr k i sS; rw [hc]; exact List.mem_cons_self ..)
    have pm := f1.gq p (List.mem_cons_self ..)
    rw [(twins_iff h c tl (k - 1) (2 * i) _).2 nl, (twins_iff h c tr (k - 1) (2 * i + 1) _).2 nr]
    simp only [Bool.or_false, asked_pure, evalWithAnswerFn_pure, List.append_nil]
    refine ⟨congrArg some (Prod.ext ?_ ?_), .inl ?_⟩
    · refine alone_uniq h c (Inv.alone h c f1.l (pick_mk h c kl b1)) (Inv.alone h c f1.l (f1.gx _ pm.1)) ?_
      rw [pick_val, at_stP h c _ _ _ b1]; exact hv.1.symm
    · refine alone_uniq h c (Inv.alone h c f1.r (pick_mk h c kr b3)) (Inv.alone h c f1.r (f1.gy _ pm.2)) ?_
      rw [pick_val, at_stP h c _ _ _ b3]; exact hv.2.symm
    · rw [Ok.lt h c kl, Ok.lt h c kr] at q1
      have a1 : lt l' = _ := Inv.lt h c f1.l
      have a2 : lt r' = _ := Inv.lt h c f1.r
      rw [a1, a2] at p1
      exact q1.trans p1.symm
  · -- both enter the second phase
    subst o1 o2
    have key : PreP h c tl (k - 1) (2 * i) lP ∧ PreP h c tr (k - 1) (2 * i + 1) rP ∧ (qP = [] ∨ (lP.twins || rP.twins) = true) := by
      rcases q2 with ⟨S, z1, z2, z3, z4, -⟩ | ⟨-, z1, z2, z3, -⟩
      · simp only [hf, Prod.mk.injEq, HalfP.mk.injEq] at z1
        obtain ⟨-, rfl, rfl, -, -⟩ := z1
        refine ⟨Ok.pre h c z2, Ok.pre h c z3, .inr ?_⟩
        by_contra hn
        rw [Bool.not_eq_true, Bool.or_eq_false_iff, twins_iff, twins_iff] at hn
        exact absurd (go S z2 z3 hn.1 hn.2 z4) (by simp)
      · exact ⟨z2, z3, .inl z1⟩
    obtain ⟨k1, k2, k3⟩ := key
    obtain ⟨a1, a2, a3, a4⟩ := batchP_spec h c plain tl (k - 1) (2 * i) lP k1
    obtain ⟨b1, b2, b3, b4⟩ := batchP_spec h c plain tr (k - 1) (2 * i + 1) rP k2
    obtain ⟨-, d2, d3, d4⟩ := batch_spec h c plain tl (k - 1) (2 * i) l' f1
    obtain ⟨-, e2, e3, e4⟩ := batch_spec h c plain tr (k - 1) (2 * i + 1) r' f2
    have hl := q1.length_eq
    rw [List.length_append, Lt.length_qs, Lt.length_qs] at hl
    have hm := fun q => q1.mem_iff (a := q)
    split
    · rename_i x1 x2
      rcases k3 with k3 | k3
      · cases k3
      · rw [x2] at k3; cases k3
    simp only [asked_bind, evalWithAnswerFn_bind, asked_pure, evalWithAnswerFn_pure, List.append_nil]
    refine ⟨second_eq h c a1 b1 d2 d3 e2 e3, .inr ⟨?_, fun q => ?_, ?_, fun n1 n2 => ?_, fun w g => ?_⟩⟩
    · refine List.Perm.trans ?_ (d4.append e4)
      refine (p1.append_right _).trans ?_
      rw [List.perm_iff_count]
      intro a
      simp only [List.count_append]; omega
    · rw [List.mem_append, List.mem_append, List.mem_append, hm q, List.mem_append, ← a2 q, ← b2 q, List.mem_append, List.mem_append]
      exact or4
    · simp only [List.length_append]; omega
    · have := a4 n1; have := b4 n2
      simp only [List.length_append]; omega
    · have := f3 w.2.2.1 w.2.2.2.1 w.2.2.2.2 g.1.1 g.1.2 g.2.1 g.2.2.1
      have := g.2.2.2
      have := w.1
      omega

/-! ### The statements -/

/-- No node below the root has two examined inputs with the same value. -/
def NoTwin : Tr → Nat → Prop
  | .tip _, _ => True
  | .join _ _ l r, k => Nt h c l (k - 1) 0 ∧ Nt h c r (k - 1) 1

include plain in
/-- **Same result.** -/
theorem searchP_eq : ∀ t k, evalWithAnswerFn h (searchP c t k) = evalWithAnswerFn h (searchM c t k)
  | .tip _, _ => rfl
  | .join b n tl tr, k => (cmp h c plain b n tl tr k 0).1

include plain in
/-- **Same set of inputs.** -/
theorem searchP_mem : ∀ t k q, q ∈ asked h (searchP c t k) ↔ q ∈ asked h (searchM c t k)
  | .tip _, _, _ => Iff.rfl
  | .join b n tl tr, k, q => by
    rcases (cmp h c plain b n tl tr k 0).2 with a | ⟨a1, a2, -⟩
    · exact a.mem_iff
    · exact (a2 q).trans a1.mem_iff.symm

include plain in
/-- **Hard cap**, with repeats. -/
theorem searchP_calls : ∀ t k, (asked h (searchP c t k)).length ≤ t.hard
  | .tip _, _ => Nat.zero_le _
  | .join b n tl tr, k => by
    rcases (cmp h c plain b n tl tr k 0).2 with a | ⟨-, -, a, -⟩
    · exact a.length_eq.trans_le (search2_calls h c plain (.join b n tl tr) k)
    · exact a

include plain in
/-- **At least the calls of `searchM`.** -/
theorem searchP_ge {t : Tr} {k : Nat} (hc : AskInjAt c t k 0) (ht : Fits t k) : (asked h (searchM c t k)).length ≤ (asked h (searchP c t k)).length :=
  ((search2_nodup h c plain t k hc ht).subperm fun q hq => (searchP_mem h c plain t k q).2 hq).length_le

include plain in
/-- **Without twins, the same number of calls.** -/
theorem searchP_len : ∀ t k, NoTwin h c t k → (asked h (searchP c t k)).length = (asked h (searchM c t k)).length
  | .tip _, _, _ => rfl
  | .join b n tl tr, k, e => by
    rcases (cmp h c plain b n tl tr k 0).2 with a | ⟨a1, -, -, a, -⟩
    · exact a.length_eq
    · refine (a e.1 e.2).trans (Eq.symm (a1.length_eq.trans ?_))
      rw [List.length_append, Lt.length_qs, Lt.length_qs]

include plain in
/-- **On a good table, the same calls.** -/
theorem searchP_good : ∀ t k, WFt t → Gd h c t k 0 → (asked h (searchP c t k)).Perm (asked h (searchM c t k))
  | .tip _, _, _, _ => List.Perm.refl _
  | .join b n tl tr, k, w, g => by
    rcases (cmp h c plain b n tl tr k 0).2 with a | ⟨-, -, -, -, a⟩
    · exact a
    · exact absurd g (a w)

end
end ShrincsGolfCandidate.S2769.SearchP

end E1SearchP5
