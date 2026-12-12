import ShrincsGolfCandidate.Match.Unsent4
import ShrincsGolfCandidate.Match.UnsentPlantCalls

/-! # The search below a leaf of layers 1 to 3 on a stream (`UnsentPlantUp.lean`): number of calls, last call, good nodes; for `RedPlantUp2.lean` -/

namespace ShrincsGolfCandidate.S2769.Red.Unsent4

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red ShrincsGolfCandidate.S2769.Red.PkB
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (asked asked_bind)

/-! ### Number of calls -/

theorem asked_runS_aux {α : Type} {f : Nat → BitVec 256} (p : OracleComp HashSpec α) {h : Hash} : ∀ i, (∀ (j : Nat) (q : Query), (runS f p i).2[j]? = some q → h q = f (i + j)) →
    asked h p = (runS f p i).2 := by
  induction p using OracleComp.inductionOn with
  | pure a => intro i _; rfl
  | query_bind q k ih =>
    intro i hh
    have e : runS f ((liftM (HashSpec.query q) : OracleComp HashSpec (BitVec 256)) >>= k) i = _ := runS_query q k i
    have step : asked h ((liftM (HashSpec.query q) : OracleComp HashSpec (BitVec 256)) >>= k) = q :: asked h (k (h q)) := asked_bind h (hQuery q) k
    erw [e] at hh ⊢
    erw [step]
    have h0 : h q = f i := hh 0 q rfl
    rw [h0, ih (f i) (i + 1) fun j q' hj => by rw [hh (j + 1) q' hj]; congr 1; omega]
/-- A hash with the stream's answers makes the stream's calls. -/
theorem asked_runS {α : Type} {f : Nat → BitVec 256} (p : OracleComp HashSpec α) {h : Hash} (hh : ∀ (j : Nat) (q : Query), (runS f p 0).2[j]? = some q → h q = f j) :
    asked h p = (runS f p 0).2 := asked_runS_aux p 0 fun j q hj => by rw [hh j q hj, Nat.zero_add]

section
variable {ok : List Nat → Bool} {f : Nat → BitVec 256} {w : WotsLeaf}

theorem callsU_len (ok : List Nat → Bool) (v : CircuitVals) (f : Nat → BitVec 256) (w : WotsLeaf) : (callsU ok v f w).length ≤ w.sub.shape.cap + w.sub.shape.hard := by
  classical
  have e : asked (fun q => f ((callsU ok v f w).idxOf q)) (fullU (ctxU w (ctxOf v w.sub)) (accU ok w.l.val 0) w.sub.shape w.sub.height) = callsU ok v f w :=
    asked_runS _ fun j q hj => by
      change (callsU ok v f w)[j]? = some q at hj
      obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hj
      rw [(once_U ok v f w).idxOf_getElem]
  rw [← e]
  obtain ⟨b, n, tl, tr, hs, -, -⟩ := geo_top w.sub
  rw [hs]
  exact Signer.fullU_calls _ _ _ b n tl tr _

/-! ### The last call -/

/-- If `p` finds a pair, its last call is the root call of that pair, and the answer is accepted. -/
def Lst (c : Ctx) (A : Judge) (k : Nat) (p : OracleComp HashSpec (Option (VT × VT))) : Prop := ∀ f i x, (runS f p i).1 = some x →
  ∃ L, (runS f p i).2 = L ++ [c.ask k 0 0 x.1.val x.2.val] ∧ A (f (i + L.length)) = true

theorem Lst.none (c : Ctx) (A : Judge) (k : Nat) : Lst c A k (pure none) := fun _ _ _ e => by cases e
theorem Lst.bind {α : Type} {c : Ctx} {A : Judge} {k : Nat} (p : OracleComp HashSpec α) {g : α → OracleComp HashSpec (Option (VT × VT))} (h : ∀ a, Lst c A k (g a)) : Lst c A k (p >>= g) := by
  intro f i x e
  rw [runS_bind] at e ⊢
  obtain ⟨L, e1, e2⟩ := h _ f _ x e
  refine ⟨(runS f p i).2 ++ L, ?_, ?_⟩
  · dsimp only; rw [e1, List.append_assoc]
  · rw [List.length_append, ← Nat.add_assoc]; exact e2
/-- One offer. -/
theorem Lst.offer {c : Ctx} {A : Judge} {k : Nat} (p : VT × VT) (j : Nat) {g : BitVec 256 → OracleComp HashSpec (Option (VT × VT))} (h : ∀ a, Lst c A k (g a)) :
    Lst c A k (hQuery (c.ask k 0 0 p.1.val p.2.val) >>= fun a => if A a then pure (some p) else if A.stop j a then pure Option.none else g a) := by
  intro f i x e
  rw [runS_bind, runS_hQuery] at e ⊢
  dsimp only [List.length_singleton] at e ⊢
  by_cases ha : A (f i) = true
  · rw [if_pos ha] at e ⊢
    obtain rfl := Option.some.inj e
    exact ⟨[], rfl, ha⟩
  · by_cases hs : A.stop j (f i) = true
    · rw [if_neg ha, if_pos hs] at e; cases e
    rw [if_neg ha, if_neg hs] at e ⊢
    obtain ⟨L, e1, e2⟩ := h _ f _ x e
    refine ⟨c.ask k 0 0 p.1.val p.2.val :: L, by rw [e1]; rfl, ?_⟩
    rw [List.length_cons, show i + (L.length + 1) = i + 1 + L.length by omega]; exact e2

theorem lst_last (c : Ctx) (A : Judge) (k : Nat) : ∀ ps j, Lst c A k (lastM c A k j ps)
  | [], _ => Lst.none c A k
  | p :: ps, j => Lst.offer p j fun _ => lst_last c A k ps _
theorem lst_try (c : Ctx) (A : Judge) (k b m : Nat) (tl tr : Tr) : ∀ n j H, Lst c A k (tryM c A (restU c A b m tl tr k) b tl tr k n j H)
  | 0, _, _ => Lst.none c A k
  | n + 1, j, H => by
    unfold tryM
    refine Lst.bind _ fun x => ?_
    split
    · unfold restU
      split_ifs
      exacts [Lst.bind _ fun _ => Lst.bind _ fun _ => lst_last c A k _ _, Lst.none c A k]
    · exact Lst.offer _ j fun _ => lst_try c A k b m tl tr n _ _
theorem lst_full (c : Ctx) (A : Judge) (t : Tr) (k : Nat) : Lst c A k (fullU c A t k) := by
  cases t with
  | tip => exact Lst.none c A k
  | join b n tl tr => exact lst_try c A k b n tl tr n _ _

/-- The last call of a successful search is the message call of the chosen pair. -/
theorem last_call (v : CircuitVals) {p : VT × VT} (h : pairU ok f w = some p) : (callsU ok v f w)[(callsU ok v f w).length - 1]? = some (msgQ w p.1.val p.2.val) ∧
    accU ok w.l.val 0 (f ((callsU ok v f w).length - 1)) = true := by
  have e : (runS f (fullU (ctxU w (ctxOf v w.sub)) (accU ok w.l.val 0) w.sub.shape w.sub.height) 0).1 = some p := (sim_full _ _ _ _ _ f 0).1.trans h
  obtain ⟨L, e1, e2⟩ := lst_full _ _ _ _ f 0 p e
  have e1 : callsU ok v f w = L ++ [msgQ w p.1.val p.2.val] := e1.trans (by rw [ask_root])
  rw [e1, List.length_append, List.length_singleton, Nat.add_sub_cancel]
  rw [Nat.zero_add] at e2
  exact ⟨by simp, e2⟩
theorem wordU_eq (v : CircuitVals) {p : VT × VT} (h : pairU ok f w = some p) : wordU ok f w = decodeHWotsTarget w.l.val 0 (f ((callsU ok v f w).length - 1)) := by
  unfold wordU
  rw [h, Option.bind_some]
  congr 3
  exact (sim_full _ _ _ _ _ f 0).2

/-! ### Good nodes -/

theorem pairU_good (v : CircuitVals) {h : Hash} {p : VT × VT} (e : pairU ok f w = some p)
    (hh : ∀ (i : Nat) (q : Query) (c : NodeCall), (callsU ok v f w)[i]? = some q → c.Ok → c.q = q → h q = f i) : PairGood h (ctxOf v w.sub) w.sub.shape w.sub.height p := by
  obtain ⟨b, n, tl, tr, hs, gl, gr⟩ := geo_top w.sub
  obtain ⟨l, r, N, G, hp, u⟩ := full_spec (ctxU w (ctxOf v w.sub)) (accU ok w.l.val 0) b n tl tr w.sub.height f 0
  have ec : (runS f (fullU (ctxU w (ctxOf v w.sub)) (accU ok w.l.val 0) (.join b n tl tr) w.sub.height) 0).2 = callsU ok v f w := by unfold callsU; rw [hs]
  have ep : (runS f (fullU (ctxU w (ctxOf v w.sub)) (accU ok w.l.val 0) (.join b n tl tr) w.sub.height) 0).1 = some p := by
    rw [← e]; unfold pairU; rw [hs]; exact (sim_full _ _ _ _ _ f 0).1
  rw [ec] at hp
  rw [ep, List.nil_append, List.nil_append] at u
  obtain ⟨e1, e2, e3, -⟩ := u.ent p rfl
  have key : ∀ z : Rec, (z.call v w.sub).Ok → (z.call v w.sub).q = (ctxOf v w.sub).ask z.k z.i z.n z.a z.b →
      Rec.out (ctxU w (ctxOf v w.sub)) z ∈ N.map nv → z.v = merkleNodeOf (h ((ctxU w (ctxOf v w.sub)).ask z.k z.i z.n z.a z.b)) := fun z o hzq hz => by
    obtain ⟨x, hx, ex⟩ := List.mem_map.1 hz
    obtain ⟨x1, x2⟩ := Prod.mk.inj ex
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (hp.mem_iff.2 (List.mem_append_left _ hx))
    rw [lr_get] at hj
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hj
    dsimp only at x1 x2
    rw [Nat.zero_add] at x2
    rw [← x1, hh j q _ hq o ((ask_rec o hzq).symm.trans x1.symm)]
    exact x2.symm
  have hk : 0 < w.sub.height := (Nat.zero_le _).trans_lt (hasNode_le (by
    cases tl with
    | tip => exact gl.1
    | join => exact gl.1)).1
  rw [hs]
  have hlvr : (ctxU w (ctxOf v w.sub)).lv = (ctxOf v w.sub).lv := rfl
  have g : PairGood h (ctxU w (ctxOf v w.sub)) (.join b n tl tr) w.sub.height p := ⟨e3,
    good_of u.wl e1 fun z hz => let hz' := recs_lv hlvr _ _ _ _ ▸ hz; let o := recs_ok v gl u.wl z hz'; key z o.1 o.2.1 (u.node.mem_iff.1 (List.mem_append_left _ (List.mem_map_of_mem hz))),
    good_of u.wr e2 fun z hz => let hz' := recs_lv hlvr _ _ _ _ ▸ hz; let o := recs_ok v gr u.wr z hz'; key z o.1 o.2.1 (u.node.mem_iff.1 (List.mem_append_right _ (List.mem_map_of_mem hz)))⟩
  refine Signer.pair_congr h (c := ctxU w (ctxOf v w.sub)) (c' := ctxOf v w.sub) rfl hk (fun j hj => ?_) g
  funext i n a b
  exact if_neg hj.ne
end

end ShrincsGolfCandidate.S2769.Red.Unsent4
