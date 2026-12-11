import ShrincsGolfCandidate.Match.SearchP3
import ShrincsGolfCandidate.Match.SearchP4
import ShrincsGolfCandidate.Match.SignerLog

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
  | .tip _, _, _, .tip _, .low v n, .low w n', e, e', hv => by
    obtain rfl : v = w := hv
    rw [e'.2.2.2 n e.2.2.1 e.2.1.symm]
  | .join .., _, _, .join .., .up v a b, .up w a' b', e, e', hv => by
    obtain rfl : v = w := hv
    have hp := Prod.ext_iff.1 (e'.2.2.2.1 _ e.2.2.1 e.2.1.symm)
    rw [alone_uniq e.2.2.2.2.1 e'.2.2.2.2.1 hp.1, alone_uniq e.2.2.2.2.2 e'.2.2.2.2.2 hp.2]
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
    simp [EI, show j < r by omega]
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
  rw [lt_init, lt_init] at p1
  -- lazy phase of the program
  have hh : (⟨PSt.init tl, PSt.init tr, 0, []⟩ : HalfP) = hf h c b tl tr k i 0 0 := by
    have : dt h c b tl tr k i 0 = [] := rfl
    rw [hf, this, ← stP_init h c tl (k - 1) (2 * i), ← stP_init h c tr (k - 1) (2 * i + 1)]; rfl
  obtain ⟨q1, q2⟩ := fillP_spec h c (b := b) (nextP_spec h c tl (k - 1) (2 * i)) (nextP_spec h c tr (k - 1) (2 * i + 1)) 0 (tl.cap + tr.cap) 0
    (ok_zero h c tl _ _) (ok_zero h c tr _ _) (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _) (Nat.le_add_right _ _)
  rw [← hh] at q1 q2
  rw [show (0 + 1) / 2 = 0 from rfl, lz_zero, lz_zero] at q1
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
    obtain ⟨a1, a2, a3, a4⟩ := batchP_spec h c tl (k - 1) (2 * i) lP k1
    obtain ⟨b1, b2, b3, b4⟩ := batchP_spec h c tr (k - 1) (2 * i + 1) rP k2
    obtain ⟨-, d2, d3, d4⟩ := batch_spec h c tl (k - 1) (2 * i) l' f1
    obtain ⟨-, e2, e3, e4⟩ := batch_spec h c tr (k - 1) (2 * i + 1) r' f2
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

/-- **Same result.** -/
theorem searchP_eq : ∀ t k, evalWithAnswerFn h (searchP c t k) = evalWithAnswerFn h (searchM c t k)
  | .tip _, _ => rfl
  | .join b n tl tr, k => (cmp h c b n tl tr k 0).1

/-- **Same set of inputs.** -/
theorem searchP_mem : ∀ t k q, q ∈ asked h (searchP c t k) ↔ q ∈ asked h (searchM c t k)
  | .tip _, _, _ => Iff.rfl
  | .join b n tl tr, k, q => by
    rcases (cmp h c b n tl tr k 0).2 with a | ⟨a1, a2, -⟩
    · exact a.mem_iff
    · exact (a2 q).trans a1.mem_iff.symm

/-- **Hard cap**, with repeats. -/
theorem searchP_calls : ∀ t k, (asked h (searchP c t k)).length ≤ t.hard
  | .tip _, _ => Nat.zero_le _
  | .join b n tl tr, k => by
    rcases (cmp h c b n tl tr k 0).2 with a | ⟨-, -, a, -⟩
    · exact a.length_eq.trans_le (search2_calls h c (.join b n tl tr) k)
    · exact a

/-- **At least the calls of `searchM`.** -/
theorem searchP_ge {t : Tr} {k : Nat} (hc : AskInjAt c t k 0) (ht : Fits t k) : (asked h (searchM c t k)).length ≤ (asked h (searchP c t k)).length :=
  ((search2_nodup h c t k hc ht).subperm fun q hq => (searchP_mem h c t k q).2 hq).length_le

/-- **Without twins, the same number of calls.** -/
theorem searchP_len : ∀ t k, NoTwin h c t k → (asked h (searchP c t k)).length = (asked h (searchM c t k)).length
  | .tip _, _, _ => rfl
  | .join b n tl tr, k, e => by
    rcases (cmp h c b n tl tr k 0).2 with a | ⟨a1, -, -, a, -⟩
    · exact a.length_eq
    · refine (a e.1 e.2).trans (Eq.symm (a1.length_eq.trans ?_))
      rw [List.length_append, Lt.length_qs, Lt.length_qs]

/-- **On a good table, the same calls.** -/
theorem searchP_good : ∀ t k, WFt t → Gd h c t k 0 → (asked h (searchP c t k)).Perm (asked h (searchM c t k))
  | .tip _, _, _, _ => List.Perm.refl _
  | .join b n tl tr, k, w, g => by
    rcases (cmp h c b n tl tr k 0).2 with a | ⟨-, -, -, -, a⟩
    · exact a
    · exact absurd g (a w)

end
end ShrincsGolfCandidate.S2769.SearchP
