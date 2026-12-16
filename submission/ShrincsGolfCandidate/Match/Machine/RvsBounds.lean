-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.Machine.SignTop

/-! # Path, chain and nonce bounds for F and HT openings (`RvsBounds.lean`) -/

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)

namespace RvsBounds

private def wayR : Tr → List Bool → Option Nat
  | .tip r, [] => some r
  | .join _ _ a b, x :: xs => wayR (if x then b else a) xs
  | _, _ => none

private theorem route_len (n i : Nat) : (route n i).length = n := by
  simp [route]

private theorem route_succ (n i : Nat) :
    route (n + 1) i = i.testBit n :: route n i := by
  simp [route, List.range_succ]

private theorem div_pow_step (x k : Nat) :
    (if x.testBit k then 2 * (x / 2 ^ (k + 1)) + 1 else 2 * (x / 2 ^ (k + 1))) = x / 2 ^ k := by
  have h1 : x / 2 ^ (k + 1) = (x / 2 ^ k) / 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
  have h2 : x.testBit k = decide ((x / 2 ^ k) % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [h1, h2]
  split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega

private theorem way_deep {t : Nat} (ht : t ≠ 4) (nd x : Nat) (hx : x < nd) :
    ∀ m d, wayR (shape t nd m d (x / 2 ^ m)) (route m x) = some (mNonce t)
  | 0, d => by
    simp [shape, ht, route, wayR]
  | m + 1, d => by
    have hcond : ¬ (t ≠ 4 ∧ m = 0 ∧ nd ≤ 2 * (x / 2 ^ (m + 1))) := by
      rintro ⟨_, rfl, hle⟩
      change nd ≤ 2 * (x / 2) at hle
      omega
    rw [shape, if_neg hcond, route_succ, wayR]
    have step := div_pow_step x m
    cases hb : x.testBit m <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at step ⊢
    · rw [step]; exact way_deep ht nd x hx m (d + 1)
    · rw [step]; exact way_deep ht nd x hx m (d + 1)

private theorem way_shallow {t : Nat} (ht : t ≠ 4) (nd x : Nat) (hx : nd ≤ 2 * x) :
    ∀ k d, wayR (shape t nd (k + 1) d (x / 2 ^ k)) (route k x) = some (mNonce t)
  | 0, d => by
    simp [shape, ht, hx, route, wayR]
  | k + 1, d => by
    have hcond : ¬ (t ≠ 4 ∧ k + 1 = 0 ∧ nd ≤ 2 * (x / 2 ^ (k + 1))) := by omega
    rw [shape, if_neg hcond, route_succ, wayR]
    have step := div_pow_step x k
    cases hb : x.testBit k <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at step ⊢
    · rw [step]; exact way_shallow ht nd x hx k (d + 1)
    · rw [step]; exact way_shallow ht nd x hx k (d + 1)

private theorem way_ht {l lf : Nat} (hl : l < 4) (hlf : lf < htN l) :
    wayR (htShape l) (leafRoute l lf) = some (mNonce l) := by
  have ht : l ≠ 4 := by omega
  have hfull := tree_full l hl
  have hH : 1 ≤ htHeight l := by interval_cases l <;> decide
  have hD : htDeep l ≤ 2 ^ htHeight l := by interval_cases l <;> decide
  unfold htShape leafRoute pathLen shallow leafIdx
  by_cases hs : htDeep l ≤ lf
  · rw [if_pos hs, if_pos hs]
    have h2 : htDeep l ≤ 2 * (htDeep l / 2 + (lf - htDeep l)) := by omega
    have hlt : htDeep l / 2 + (lf - htDeep l) < 2 ^ (htHeight l - 1) := by omega
    have hdiv : (htDeep l / 2 + (lf - htDeep l)) / 2 ^ (htHeight l - 1) = 0 :=
      Nat.div_eq_of_lt hlt
    have heq : (htHeight l - 1) + 1 = htHeight l := by omega
    have hw := way_shallow ht (htDeep l) (htDeep l / 2 + (lf - htDeep l)) h2 (htHeight l - 1) 0
    rwa [heq, hdiv] at hw
  · rw [if_neg hs, if_neg hs, Nat.sub_zero]
    have hlt : lf < 2 ^ htHeight l := by omega
    have hdiv : lf / 2 ^ htHeight l = 0 := Nat.div_eq_of_lt hlt
    have hw := way_deep ht (htDeep l) lf (by omega) (htHeight l) 0
    rwa [hdiv] at hw

private theorem fit_val {t : Tr} {x : VT} (h : Fit t x) : InMerkle x.val := by
  cases t <;> cases x <;> first | exact h.1 | exact h.elim

private theorem path_fit : ∀ (bs : List Bool) (t : Tr) (x : VT) (R : Nat),
    Fit t x → wayR t bs = some R →
    (x.path bs).1.length = bs.length ∧ (∀ y ∈ (x.path bs).1, InMerkle y) ∧ (x.path bs).2 < R
  | [], .tip r, .low v n _, R, h, hw => by
    cases hw; exact ⟨rfl, (fun _ hm => nomatch hm), h.2⟩
  | [], .join _ _ _ _, _, _, _, hw => by cases hw
  | _ :: _, .tip _, _, _, _, hw => by cases hw
  | _, .tip _, .up _ _ _ _, _, h, _ => h.elim
  | _, .join _ _ _ _, .low _ _ _, _, h, _ => h.elim
  | b :: bs, .join _ _ t1 t2, .up v x y _, R, h, hw => by
    cases b
    · have ih := path_fit bs t1 x R h.2.1 hw
      refine ⟨by simp [VT.path, ih.1], fun z hz => ?_, ih.2.2⟩
      rcases List.mem_append.1 hz with hz | hz
      · exact ih.2.1 z hz
      · rw [List.mem_singleton.1 hz]; exact fit_val h.2.2
    · have ih := path_fit bs t2 y R h.2.2 hw
      refine ⟨by simp [VT.path, ih.1], fun z hz => ?_, ih.2.2⟩
      rcases List.mem_append.1 hz with hz | hz
      · exact ih.2.1 z hz
      · rw [List.mem_singleton.1 hz]; exact fit_val h.2.1

private theorem open_fit {t : Tr} {p : VT × VT} {bs : List Bool} {R : Nat}
    (h : FitPair t p) (hw : wayR t bs = some R) :
    (openPair p bs).1.length = bs.length ∧
      (∀ y ∈ (openPair p bs).1, InMerkle y) ∧ (openPair p bs).2 < R := by
  cases t with
  | tip r => exact h.elim
  | join b n t1 t2 =>
    cases bs with
    | nil => cases hw
    | cons x xs =>
      exact path_fit (x :: xs) (.join b n t1 t2) (.up 0 p.1 p.2 0) R ⟨by decide, h.1, h.2⟩ hw

private theorem auth_fit {l : Nat} (p : HTPos) (hl : l < 4) {q : VT × VT}
    (hq : FitPair (htShape l) q) :
    (authPath l (p.leafAt l) q).1.length = pathLen l (p.leafAt l) ∧
    (∀ x ∈ (authPath l (p.leafAt l) q).1, InMerkle x) ∧
    (authPath l (p.leafAt l) q).2 < mNonce l := by
  have hlf : p.leafAt l < htN l := by
    interval_cases l
    · exact p.lf0.isLt
    · exact p.lf1.isLt
    · exact p.lf2.isLt
    · exact p.lf3.isLt
  have h := open_fit hq (way_ht hl hlf)
  exact ⟨h.1.trans (route_len _ _), h.2.1, h.2.2⟩

private theorem fWay (nd : Nat) : ∀ (u d i : Nat) (bs : List Bool), bs.length = u + 3 →
    wayR (shape 4 nd u d i) bs = some (mNonce 4)
  | 0, d, i, bs, h => by
    rcases bs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
    · simp at h
    · simp at h
    · simp at h
    · simp only [shape, ite_true, ownerShape, wayR]
      cases a <;> cases b <;> cases c <;> rfl
    · simp at h
  | _ + 1, _, _, [], h => by simp at h
  | u + 1, d, i, a :: bs, h => by
    simp only [shape, ne_eq, not_true_eq_false, false_and, if_false, wayR]
    cases a <;> exact fWay nd u _ _ bs (by simp at h; omega)

private def Value (k : Nat) (v m : Node) : Prop :=
  if k < 3 then InChain m else InMerkle v

private theorem value_of_ffit {k : Nat} {t : Tr} {x : VT} (h : FFit k t x) :
    Value k x.val x.mid := by
  cases k with
  | zero =>
    cases t <;> cases x <;> first | exact h.elim | exact h.2.2
  | succ k =>
    cases t <;> cases x <;> try exact h.elim
    cases k with
    | zero => exact h.1.2
    | succ k =>
      cases k with
      | zero => exact h.1.2
      | succ k => exact h.1

private structure RouteOk (n : Nat) (o : List Node × Nat) (ms : List Node) : Prop where
  nonce : o.2 < mNonce 4
  len : o.1.length = n
  saved : ms.length = n
  vals : ∀ k < n, Value k (o.1.getD k 0) (ms.getD k 0)

private theorem RouteOk.snoc {n : Nat} {o : List Node × Nat} {ms : List Node} {z m : Node}
    (h : RouteOk n o ms) (hz : Value n z m) :
    RouteOk (n + 1) (o.1 ++ [z], o.2) (ms ++ [m]) := by
  refine ⟨h.nonce, by simp [h.len], by simp [h.saved], fun k hk => ?_⟩
  have push (xs : List Node) (a : Node) (hl : xs.length = n) :
      (xs ++ [a]).getD k 0 = if k < n then xs.getD k 0 else a := by
    by_cases h' : k < n
    · rw [if_pos h', List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]; rfl
    · rw [if_neg h', List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        show k - xs.length = 0 by omega]; rfl
  dsimp only
  rw [push _ _ h.len, push _ _ h.saved]
  split
  · exact h.vals k (by omega)
  · obtain rfl : k = n := by omega
    exact hz

private theorem routeOk : ∀ {k : Nat} {t : Tr} {x : VT} {bs : List Bool}, FFit k t x →
    wayR t bs = some (mNonce 4) → RouteOk k (x.path bs) (x.openings bs)
  | 0, .tip _, .low .., [], h, w => by
    rw [wayR] at w; cases w; exact ⟨h.2.1, rfl, rfl, by simp⟩
  | 0, .tip _, .low .., _ :: _, _, w => by cases w
  | 0, .join .., _, _, h, _ => h.elim
  | 0, .tip _, .up .., _, h, _ => h.elim
  | _ + 1, .tip _, _, _, h, _ => h.elim
  | _ + 1, .join .., .low .., _, h, _ => h.elim
  | _ + 1, .join .., .up .., [], _, w => by cases w
  | k + 1, .join .., .up .., b :: bs, h, w => by
    cases b
    · exact (routeOk h.2.1 (bs := bs) w).snoc (value_of_ffit h.2.2)
    · exact (routeOk h.2.2 (bs := bs) w).snoc (value_of_ffit h.2.1)

private def savedPath (q : VT × VT) : List Bool → List Node
  | [] => []
  | b :: bs => (if b then q.2 else q.1).openings bs

private theorem pairRoute {n : Nat} {t : Tr} {q : VT × VT} {bs : List Bool}
    (h : Guard.FitsPair (n + 2) t q) (w : wayR t bs = some (mNonce 4)) :
    ∃ m, RouteOk (n + 3) (openPair q bs) (savedPath q bs ++ [m]) := by
  cases t with
  | tip => exact h.elim
  | join b m l r =>
    cases bs with
    | nil => cases w
    | cons a bs =>
      have good : FFit (n + 3) (.join b m l r) (.up 0 q.1 q.2 0) :=
        ⟨by simp; decide, h.1, h.2⟩
      exact ⟨(if a then q.1 else q.2).mid, routeOk good (bs := a :: bs) w⟩

end RvsBounds

theorem opening_bounds : OpeningBounds := by
  intro gd o q top w2 w1 w0 a2 a1 a0 ds hOwn hEdsLen hFts hCache
    hFit3 hFit2 hFit1 hFit0 hVal2 hVal1 hVal0
  let bs := route gd.pos.uLog (gd.owner 0) ++ route 3 (gd.ch.leaf 0 / 2)
  have hbsLen : bs.length = gd.pos.uLog + 3 := by
    simp [bs, RvsBounds.route_len]
  have hu : 4 ≤ gd.pos.uLog := by
    have := FtsSignP.uLog_mem gd.pos
    omega
  obtain ⟨m, hok⟩ := RvsBounds.pairRoute hFts (RvsBounds.fWay (2 ^ gd.pos.uLog) _ 0 0 bs hbsLen)
  have hsaved : ∀ k < 3, InChain ((RvsBounds.savedPath q bs).getD k 0) := by
    intro k hk
    have hval := hok.vals k (by omega)
    have hlen := hok.saved
    rw [List.length_append, List.length_singleton] at hlen
    rw [RvsBounds.Value, if_pos hk, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)] at hval
    exact hval
  have hEdgesEq : (openFts gd q o.2.1 o.2.2).edges =
      [(RvsBounds.savedPath q bs).getD 2 0, (RvsBounds.savedPath q bs).getD 1 0,
       (RvsBounds.savedPath q bs).getD 0 0] ++ o.2.2 := by
    unfold openFts; dsimp only; unfold bs
    cases route gd.pos.uLog (gd.owner 0) ++ route 3 (gd.ch.leaf 0 / 2) <;> rfl
  have hAuth0 := RvsBounds.auth_fit gd.pos (by decide : 0 < 4) hFit0
  have hAuth1 := RvsBounds.auth_fit gd.pos (by decide : 1 < 4) hFit1
  have hAuth2 := RvsBounds.auth_fit gd.pos (by decide : 2 < 4) hFit2
  have hAuth3 := RvsBounds.auth_fit gd.pos (by decide : 3 < 4) hFit3
  refine ⟨hOwn.1, ?_, ?_, hok.nonce, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [hEdgesEq]; simp [hEdsLen], ?_⟩
    rw [hEdgesEq]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro x ((rfl | rfl | rfl) | hx)
    · exact hsaved 2 (by decide)
    · exact hsaved 1 (by decide)
    · exact hsaved 0 (by decide)
    · exact hOwn.2 x hx
  · refine ⟨?_, ?_⟩
    · change ((openPair q bs).1.drop 3).length = gd.pos.uLog
      rw [List.length_drop, hok.len]; omega
    · intro x hx
      change x ∈ (openPair q bs).1.drop 3 at hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
      rw [List.length_drop, hok.len] at hj
      have hval := hok.vals (3 + j) (by omega)
      rw [RvsBounds.Value, if_neg (by omega)] at hval
      simpa only [List.getD_eq_getElem?_getD, List.getElem_drop,
        List.getElem?_eq_getElem (by rw [hok.len]; omega : 3 + j < (openPair q bs).1.length),
        Option.getD_some] using hval
  · intro l hl
    interval_cases l
    · exact hAuth0.1
    · exact hAuth1.1
    · exact hAuth2.1
    · exact hAuth3.1
  · intro l hl
    interval_cases l
    · exact hAuth0.2.1
    · exact hAuth1.2.1
    · exact hAuth2.2.1
    · exact hAuth3.2.1
  · intro l hl
    interval_cases l
    · exact Range.opened gd.pos 0 w0 a0 ds hVal0
    · exact Range.opened gd.pos 1 w1 a1 w0.word hVal1
    · exact Range.opened gd.pos 2 w2 a2 w1.word hVal2
    · simp only [layers, topLayer, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some, Range.Opened,
        List.length_map, List.length_range, List.forall_mem_map, true_and]
      exact fun c _ => hCache _ c _
  · intro l hl
    interval_cases l <;> rfl
  · intro l hl
    interval_cases l
    · exact hAuth0.2.2
    · exact hAuth1.2.2
    · exact hAuth2.2.2
    · exact hAuth3.2.2

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
