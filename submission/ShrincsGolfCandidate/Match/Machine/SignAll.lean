import ShrincsGolfCandidate.Match.Machine.SignVmWalk
import ShrincsGolfCandidate.Match.Bind2Wire
import ShrincsGolfCandidate.Match.Machine.RvsSearch
import ShrincsGolfCandidate.Match.Machine.RvsFOpen
import ShrincsGolfCandidate.Match.Machine.VerifyOk
import ShrincsGolfCandidate.Match.Machine.S54KgMerged
set_option debug.skipKernelTC true
section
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
open PairedVerify (Item signRounds)
namespace RvsRange
private theorem pathInv_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) :
    PathInv Q (pure a) := h
private theorem zero_chain : InChain 0 := by decide
private theorem chain_step1 {x : Node} (hx : InChain x) : InStep1 x :=
  lt_of_lt_of_le hx (Nat.mul_le_mul_right _ (by decide))
private theorem inChain_chainNodeOf (a : BitVec 256) : InChain (chainNodeOf a) := by
  have lo := (a.extractLsb' 0 121).isLt
  have hi := Nat.mod_lt (a.extractLsb' 128 64).toNat (show HI_A > 0 by decide)
  unfold InChain chainNodeOf CHAIN_RADIX
  rw [BitVec.toNat_ofNat]
  apply (Nat.mod_le _ _).trans_lt
  omega
private theorem inStep1_step1NodeOf (a : BitVec 256) : InStep1 (step1NodeOf a) := by
  have lo := (a.extractLsb' 0 121).isLt
  have hi := Nat.mod_lt (a.extractLsb' 128 64).toNat (show HI_1 > 0 by decide)
  unfold InStep1 step1NodeOf STEP1_RADIX
  rw [BitVec.toNat_ofNat]
  apply (Nat.mod_le _ _).trans_lt
  omega
private theorem seed_in (x : BitVec 128) : InStep1 (seedNode x) := by
  unfold InStep1 seedNode
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (x.isLt.trans (by decide))]
  exact x.isLt.trans (by decide)
private theorem ftsRed_step1 (r d st : Nat) (a : BitVec 256) : InStep1 (ftsRed r d st a) := by
  unfold ftsRed
  split
  · exact inStep1_step1NodeOf a
  · exact chain_step1 (inChain_chainNodeOf a)
private theorem ftsChain_step1 (pos r ow d idx : Nat) :
    ∀ n st nd, InStep1 nd → PathInv InStep1 (ftsChainM pos r ow d idx st n nd)
  | 0, _, _, h => h
  | n + 1, st, _, _ =>
      PathInv.bind (Out.all _) fun a _ =>
        ftsChain_step1 pos r ow d idx n (st + 1) _ (ftsRed_step1 r d st a)
private theorem ftsChain_in (pos r ow d idx : Nat) :
    ∀ n st nd, (n = 0 → InChain nd) → (r = 14 ∧ d = 2 → 2 ≤ st + n) →
      PathInv InChain (ftsChainM pos r ow d idx st n nd)
  | 0, _, _, h, _ => h rfl
  | n + 1, st, _, _, h2 =>
      PathInv.bind (Out.all _) fun a _ =>
        ftsChain_in pos r ow d idx n (st + 1) _
          (fun hn => by
            unfold ftsRed
            rw [if_neg fun h => by have := h2 ⟨h.1, h.2.1⟩; omega]
            exact inChain_chainNodeOf a)
          (fun h => by have := h2 h; omega)
private theorem ftsSave_in (U pos r ow d idx e : Nat) (nd : Node) (h : InChain nd)
    (hd : ¬(r = 14 ∧ d = 2)) :
    PathInv (fun x => InChain x.1 ∧ InChain x.2) (ftsChainSaveM U pos r ow d idx e nd) :=
  PathInv.bind (ftsChain_in pos r ow d idx _ 0 nd (fun _ => h) (fun h' => absurd h' hd))
    fun _ hm =>
      PathInv.bind (ftsChain_in pos r ow d idx _ _ _ (fun _ => hm) (fun h' => absurd h' hd))
        fun _ hf => ⟨hf, hm⟩
private theorem ftsGuard_in (U pos ow idx e : Nat) (nd : Node) (h : InStep1 nd) :
    PathInv (fun x => InChain x.1 ∧ InStep1 x.2) (ftsChainSaveM U pos 14 ow 2 idx e nd) := by
  have hc : CodeW.capAt U ow 14 2 = 17 := rfl
  unfold ftsChainSaveM
  rw [hc]
  by_cases he : e = 0
  · subst he
    exact PathInv.bind
      (ftsChain_in pos 14 ow 2 idx 17 0 nd (fun h => absurd h (by decide)) (fun _ => by decide))
      fun _ hm =>
        PathInv.bind
          (ftsChain_in pos 14 ow 2 idx 0 17 _ (fun _ => hm) (fun _ => by decide))
          fun _ hf => ⟨hf, chain_step1 hm⟩
  · exact PathInv.bind (ftsChain_step1 pos 14 ow 2 idx (17 - e) 0 nd h) fun _ hm =>
      PathInv.bind
        (ftsChain_in pos 14 ow 2 idx e (17 - e) _ (fun h => absurd h he) (fun _ => by omega))
        fun _ hf => ⟨hf, hm⟩
private theorem ftsGroup_in (U pos r g : Nat) (tp : Node × Node) :
    PathInv (fun xs => ∀ x ∈ xs, InChain x) (ftsGroupM U pos r g tp) := by
  unfold ftsGroupM
  split
  · refine PathInv.bind (Out.all _) fun _ _ x hx => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact inChain_smValue _ j
  · exact Range.each _ InChain
      (fun _ => by
        rw [map_eq_bind_pure_comp]
        exact PathInv.bind (Out.all _) fun a _ => inChain_chainNodeOf a) 8 0
private theorem ftsMergeRow_in (pos U r : Nat) (tops : List (Node × Node)) :
    PathInv (fun mg => ∀ g ∈ mg, ∀ x ∈ g, InChain x) (ftsMergeRowM pos U r tops) :=
  Range.each _ _ (fun g => ftsGroup_in U pos r g _) _ 0
private theorem seedRow_in (n : Nat) (ds : List Nat) : ∀ x ∈ seedRow n ds, InStep1 x := by
  induction n generalizing ds with
  | zero => simp [seedRow]
  | succ n ih =>
    cases n with
    | zero => simpa [seedRow] using seed_in (BitVec.ofNat 128 (ds.headD 0))
    | succ n =>
      rw [seedRow]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact seed_in _
      · exact ih _ x hx
private theorem rowProgram (n : Nat) (a : OracleComp HashSpec (List (BitVec 256))) :
    PathInv (fun xs => ∀ x ∈ xs, InStep1 x) (a >>= fun xs => pure (seedRow n (seedDiffs xs))) :=
  PathInv.bind (Out.all a) fun xs _ => pathInv_pure (seedRow_in n (seedDiffs xs))
private theorem ftsSeeds_in (seed : BitVec 128) (pos r : Nat) :
    PathInv (fun xs => ∀ x ∈ xs, InStep1 x) (if r = 14 then ftsSeedsM seed pos else pure []) := by
  split
  · exact rowProgram 2048 _
  · exact pathInv_pure (fun _ h => nomatch h)
private theorem ftsLeaves_in (U : Nat) (seeds : List Node) (hs : ∀ x ∈ seeds, InStep1 x)
    (pos r ow : Nat) (tops : List (Node × Node)) (mg : List (List Node))
    (hm : ∀ g ∈ mg, ∀ x ∈ g, InChain x) (e : Nat) :
    PathInv (fun xs => ∀ x ∈ xs, InChain x.1 ∧ InStep1 x.2)
      (ftsLeavesM U seeds pos r ow tops mg e) := by
  unfold ftsLeavesM
  split
  · exact Range.each _ _
      (fun x => ftsGuard_in U pos ow x e _ (Range.getD (chain_step1 zero_chain) hs _)) 4 0
  split
  · refine pathInv_pure fun x hx => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    refine ⟨Range.getD zero_chain ?_ _, chain_step1 zero_chain⟩
    exact Range.getD (d := []) (P := fun g => ∀ y ∈ g, InChain y) (fun _ h => nomatch h) hm _
  · exact Range.each _ _
      (fun _ => PathInv.bind (Out.all _) fun a _ =>
        pathInv_pure ⟨inChain_chainNodeOf a, chain_step1 zero_chain⟩) _ 0
private theorem ftsNode_in (pos r ow d idx : Nat) (a b : Node) :
    PathInv InChain (ftsNodeM pos r ow d idx 0 a b) :=
  PathInv.bind (Out.all _) fun v _ => inChain_chainNodeOf v
private theorem ftsClimb_in (U pos r ow lf : Nat) (ds : List Nat) :
    ∀ d cur, (∀ x ∈ cur, InChain x) → (r = 14 → d ≤ 2) →
      PathInv (fun o => ∀ x ∈ o.2, InChain x) (ftsClimbM U pos r ow lf ds d cur)
  | 0, _, _, _ => fun _ h => nomatch h
  | d + 1, cur, h, hd => by
    rw [ftsClimbM]
    refine PathInv.bind
      (Range.each _ _ (fun j =>
        ftsSave_in U pos r ow d j _ (cur.getD j 0) (Range.getD zero_chain h j)
          (fun h' => by have := hd h'.1; omega)) _ 0)
      fun ch hch => ?_
    have ed : InChain (ch.getD (lf / 2 ^ (roundL r - 1 - d) ^^^ 1) 0).2 :=
      (Range.getD (d := (0 : Node × Node)) (P := fun p => InChain p.1 ∧ InChain p.2)
        ⟨zero_chain, zero_chain⟩ hch _).2
    split
    · intro x hx
      rw [List.mem_singleton.mp hx]
      exact ed
    · refine PathInv.bind (Range.each _ _ (fun _ => ftsNode_in pos r ow d _ _ _) _ 0)
        fun nxt hn =>
          PathInv.bind (ftsClimb_in U pos r ow lf ds d nxt hn (by omega)) fun o ho x hx => ?_
      rcases List.mem_append.mp hx with hx | hx
      · exact ho x hx
      · rw [List.mem_singleton.mp hx]
        exact ed
private theorem ftsOwner_in (U : Nat) (seeds : List Node) (hs : ∀ x ∈ seeds, InStep1 x)
    (pos r : Nat) (tops : List (Node × Node)) (mg : List (List Node))
    (hm : ∀ g ∈ mg, ∀ x ∈ g, InChain x) (lf : Nat) (ds : List Nat) (ow : Nat) :
    PathInv OwnerOK (ftsOwnerM U seeds pos r tops mg lf ds ow) := by
  unfold ftsOwnerM
  refine PathInv.bind (ftsLeaves_in U seeds hs pos r ow tops mg hm (ds.getD 2 0)) fun lv hlv => ?_
  refine PathInv.bind
    (ftsClimb_in U pos r ow lf ds (roundL r) (lv.map Prod.fst)
      (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact (hlv y hy).1)
      (by rintro rfl; decide))
    fun _ ho => ?_
  refine ⟨?_, ho⟩
  exact (Range.getD (d := (0 : Node × Node)) (P := fun p => InChain p.1 ∧ InStep1 p.2)
    ⟨zero_chain, chain_step1 zero_chain⟩ hlv lf).2
private theorem pathInv_ite_bind {α β : Type} {P : α → Prop} {Q : β → Prop} {c : Prop}
    [Decidable c] {a b : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    (h : PathInv P (if c then a else b)) (hf : ∀ x, P x → PathInv Q (f x)) :
    PathInv Q (if c then a >>= f else b >>= f) := by
  split_ifs at * <;> exact PathInv.bind h hf
private theorem ftsRounds_in (seed : BitVec 128) (gd : Item) :
    ∀ n tops, PathInv OwnerOK (signRounds seed gd n tops)
  | 0, _ => ⟨chain_step1 zero_chain, fun _ h => nomatch h⟩
  | r + 1, tops => by
    rw [signRounds]
    refine pathInv_ite_bind (ftsSeeds_in seed gd.pos.nat r) fun seeds hs => ?_
    refine PathInv.bind (ftsMergeRow_in gd.pos.nat gd.pos.U r tops) fun mg hm => ?_
    refine PathInv.bind
      (Range.each _ OwnerOK (fun ow =>
        ftsOwner_in gd.pos.U seeds hs gd.pos.nat r tops mg hm (gd.ch.leaf r) _ ow) _ 0)
      fun os hos => ?_
    have ho : OwnerOK (os.getD (gd.owner r) ([], 0, [])) :=
      Range.getD (d := ([], 0, [])) ⟨chain_step1 zero_chain, fun _ h => nomatch h⟩ hos _
    refine PathInv.bind (ftsRounds_in seed gd r (os.flatMap Prod.fst)) fun t ht => ?_
    refine ⟨?_, ?_⟩
    · dsimp only
      split
      · exact ho.1
      · exact ht.1
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact ht.2 z hz
      · exact ho.2 z hz
end RvsRange
attribute [local irreducible] ShrincsGolfCandidate.S2795.Scheme.seqM signRounds ftsMergeRowM
theorem owner_range : OwnerRange := by
  intro seed gd
  exact RvsRange.ftsRounds_in seed gd ROUNDS []
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
end
section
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
  have hEdgesEq : (openFts (PairedVerify.old gd) q o.2.1 o.2.2).edges =
      [(RvsBounds.savedPath q bs).getD 2 0, (RvsBounds.savedPath q bs).getD 1 0,
       (RvsBounds.savedPath q bs).getD 0 0] ++ o.2.2 := by
    unfold openFts; unfold bs; dsimp only [PairedVerify.old,GoodDigest.owner,PairedVerify.Item.owner]
    cases route gd.pos.uLog (CodeW.owner gd.pos.U gd.ch 0) ++ route 3 (gd.ch.leaf 0 / 2) <;> rfl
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
end
section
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
private theorem getD_in {P : Node → Prop} (h0 : P 0) {L : List Node}
    (hL : ∀ x ∈ L, P x) (i : Nat) : P (L.getD i 0) := by
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem _ _ hi]; exact hL _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; exact h0
private theorem block_getD {α : Type} (z : α) (E : List α) (c : Nat → List α)
    (off len : Nat → Nat) (h0 : E.length = off 0)
    (hs : ∀ l < 4, off (l + 1) = off l + len l) (hc : ∀ l < 4, (c l).length = len l)
    {l : Nat} (hl : l < 4) {j : Nat} (hj : j < len l) :
    (E ++ c 0 ++ c 1 ++ c 2 ++ c 3).getD (off l + j) z = (c l).getD j z := by
  have s0 := hs 0 (by decide); have s1 := hs 1 (by decide)
  have s2 := hs 2 (by decide); have s3 := hs 3 (by decide)
  have c0 := hc 0 (by decide); have c1 := hc 1 (by decide)
  have c2 := hc 2 (by decide); have c3 := hc 3 (by decide)
  simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1 s2 s3
  have right {A B : List α} {n j : Nat} (hA : A.length = n) :
      (A ++ B).getD (n + j) z = B.getD j z := by
    rw [List.getD_append_right _ _ _ _ (by omega), hA, Nat.add_sub_cancel_left]
  interval_cases l
  · rw [List.append_assoc, List.append_assoc, List.append_assoc, right h0,
      List.getD_append _ _ _ _ (by omega)]
  · rw [List.append_assoc, List.append_assoc,
      right (n := off 1) (by simp only [List.length_append]; omega),
      List.getD_append _ _ _ _ (by omega)]
  · rw [List.append_assoc,
      right (n := off 2) (by simp only [List.length_append]; omega),
      List.getD_append _ _ _ _ (by omega)]
  · rw [right (n := off 3) (by simp only [List.length_append]; omega)]
private def blk (os : Nat → LayerOut) (l : Nat) : List Node :=
  if l = 3 then ((os 3).path.drop 1).dropLast else (os l).path.drop 1
private theorem sent_eq (f : FtsOut) (os : Nat → LayerOut) :
    sentNodes f os = f.path ++ blk os 0 ++ blk os 1 ++ blk os 2 ++ blk os 3 := rfl
private theorem laySlot_four (p : HTPos) : laySlot p 4 = N_MERKLE := by
  rw [← Bind2.slotBits_length p]
  simp only [slotBits, List.length_append, List.length_map, List.length_range, List.length_flatMap,
    laySlot, show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega
private theorem blk_len {gd : PairedVerify.Item} {f : FtsOut} {os : Nat → LayerOut}
    (lim : Limits gd f os) {l : Nat} (hl : l < 4) : (blk os l).length = layLen gd.pos l := by
  have e := lim.lengths l hl
  unfold blk layLen
  split_ifs with h3
  · subst h3; rw [List.length_dropLast, List.length_drop, e]
  · rw [List.length_drop, e]; omega
private theorem blk_getD {gd : PairedVerify.Item} {f : FtsOut} {os : Nat → LayerOut}
    (lim : Limits gd f os) {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) :
    (blk os l).getD j 0 = (os l).path.getD (j + 1) 0 := by
  have e := blk_len lim hl
  have e2 : (blk os l).getD j 0 = ((os l).path.drop 1).getD j 0 := by
    unfold blk at e ⊢
    split_ifs at e ⊢ with h3
    · subst h3
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_dropLast, List.getD_eq_getElem]
    · rfl
  rw [e2]
  simp [List.getD_eq_getElem?_getD]
private theorem sent_lay {gd : PairedVerify.Item} {f : FtsOut} {os : Nat → LayerOut}
    (lim : Limits gd f os) {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) :
    (sentNodes f os).getD (laySlot gd.pos l + j) 0 = (os l).path.getD (j + 1) 0 := by
  rw [sent_eq, block_getD 0 _ (blk os) (laySlot gd.pos) (layLen gd.pos) lim.path.1
    (fun _ _ => rfl) (fun l hl => blk_len lim hl) hl hj, blk_getD lim hl hj]
private theorem sent_fts {gd : PairedVerify.Item} {f : FtsOut} {os : Nat → LayerOut}
    (lim : Limits gd f os) {j : Nat} (hj : j < gd.pos.uLog) :
    (sentNodes f os).getD j 0 = f.path.getD j 0 := by
  rw [sent_eq]; simp only [List.append_assoc]
  exact List.getD_append _ _ _ _ (by rw [lim.path.1]; exact hj)
private theorem sig_edge {gd : PairedVerify.Item} {f : FtsOut} {os : Nat → LayerOut}
    (r : MRVal) (lim : Limits gd f os) {i : Nat} (hi : i < 46) :
    (mkSig r gd.pos f os).chainLike (1 + i) = f.edges.getD i 0 := by
  have hn : i < N_CHAINS := hi.trans (by decide)
  unfold ParsedSig.chainLike
  rw [if_neg (by omega), dif_pos (by omega)]
  unfold mkSig
  dsimp only
  rw [Nat.add_sub_cancel_left]
  simp only [List.append_assoc]
  exact List.getD_append _ _ _ _ (by rw [lim.edges.1]; exact hi)
private theorem sig_chain {gd : PairedVerify.Item} {f : FtsOut} {os : Nat → LayerOut}
    (r : MRVal) (lim : Limits gd f os) {l : Nat} (hl : l < 4) {c : Nat} (hc : c < htL l) :
    (mkSig r gd.pos f os).chainLike (1 + htChainOff l + c) = (os l).chains.getD c 0 := by
  have hoff : ∀ l < 4, htChainOff l + htL l ≤ N_CHAINS := by decide
  have hn : htChainOff l + c < N_CHAINS := lt_of_lt_of_le (Nat.add_lt_add_left hc _) (hoff l hl)
  have e := block_getD 0 f.edges (fun l => (os l).chains) htChainOff htL lim.edges.1
    (fun _ _ => rfl) (fun l hl => (lim.chains l hl).1) hl hc
  unfold ParsedSig.chainLike
  rw [if_neg (by omega), dif_pos (by omega)]
  unfold mkSig
  dsimp only
  rw [show 1 + htChainOff l + c - 1 = htChainOff l + c by omega]
  exact e
private theorem sent_in {gd : PairedVerify.Item} {f : FtsOut} {os : Nat → LayerOut}
    (lim : Limits gd f os) : ∀ x ∈ sentNodes f os, InMerkle x := by
  intro x hx
  have hb : ∀ l < 4, ∀ x ∈ blk os l, InMerkle x := fun l hl x hx => by
    unfold blk at hx
    split_ifs at hx with h3
    · exact lim.values 3 (by decide) x (List.mem_of_mem_drop (List.mem_of_mem_dropLast hx))
    · exact lim.values l hl x (List.mem_of_mem_drop hx)
  rw [sent_eq] at hx
  simp only [List.mem_append] at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  exacts [lim.path.2 x hx, hb 0 (by decide) x hx, hb 1 (by decide) x hx,
    hb 2 (by decide) x hx, hb 3 (by decide) x hx]
private theorem auth0_rem {l : Nat} (hl : l < 4) {x : Node} (hx : InMerkle x) :
    (auth0Strip l x).1 < htAuth0HiRadix l * 2 ^ AUTH0_LO := by
  have h : ∀ l < 4, MERKLE_RADIX ≤ htCarryT l * (htAuth0HiRadix l * 2 ^ AUTH0_LO) := by
    intro l hl; interval_cases l <;> decide
  unfold auth0Strip
  dsimp only
  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hx (h l hl))
private theorem sig_encodable {gd : PairedVerify.Item} {f : FtsOut} {os : Nat → LayerOut} {r : MRVal}
    (lim : Limits gd f os) (hr : r.toNat < SALT_P) : Encodable (mkSig r gd.pos f os) := by
  have hT : InMerkle ((os 3).path.getLastD 0) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD]
    exact getD_in (by decide) (lim.values 3 (by decide)) _
  refine ⟨fun l => ?_, fun t => ?_, authTopStripR5_rem hT, fun l => ?_, lim.guard, fun i => ?_,
    fun j => ?_, hr⟩
  · change (os l.val).ctr < htMaxCtr l.val
    rw [lim.ctr l.val l.isLt]
    exact Nat.one_pos
  · change (if t.val < 4 then (os t.val).nonce else f.nonce) < mNonce t.val
    split_ifs with ht
    · exact lim.nonces t.val ht
    · rw [show t.val = 4 by omega]; exact lim.nonce
  · exact auth0_rem l.isLt (getD_in (by decide) (lim.values l.val l.isLt) 0)
  · refine getD_in (by decide : InChain 0) (fun x hx => ?_) _
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    exacts [lim.edges.2 x hx, (lim.chains 0 (by decide)).2 x hx, (lim.chains 1 (by decide)).2 x hx,
      (lim.chains 2 (by decide)).2 x hx, (lim.chains 3 (by decide)).2 x hx]
  · exact Bind2.highOf_lt gd.pos (sentNodes f os) j (getD_in (by decide) (sent_in lim) _)
private theorem chain_cases {i : Nat} (hi : i < 132) :
    i < 46 ∨ ∃ l < 4, ∃ c < htL l, i = htChainOff l + c := by
  by_cases h0 : i < 46
  · exact Or.inl h0
  refine Or.inr ?_
  by_cases h1 : i < 67
  · exact ⟨0, by decide, i - 46, by change _ < 21; omega, by change i = 46 + _; omega⟩
  by_cases h2 : i < 89
  · exact ⟨1, by decide, i - 67, by change _ < 22; omega, by change i = 67 + _; omega⟩
  by_cases h3 : i < 110
  · exact ⟨2, by decide, i - 89, by change _ < 21; omega, by change i = 89 + _; omega⟩
  · exact ⟨3, by decide, i - 110, by change _ < 22; omega, by change i = 110 + _; omega⟩
private theorem node_cases (p : HTPos) {j : Nat} (hj : j < 36) :
    j < p.uLog ∨ ∃ l < 4, ∃ i < layLen p l, j = laySlot p l + i := by
  have h4 : laySlot p 4 = 36 := laySlot_four p
  by_cases h0 : j < laySlot p 0
  · exact Or.inl h0
  refine Or.inr ?_
  simp only [laySlot] at h4 h0
  by_cases h1 : j < laySlot p 1
  · exact ⟨0, by decide, j - laySlot p 0, by simp only [laySlot] at *; omega,
      by simp only [laySlot] at *; omega⟩
  by_cases h2 : j < laySlot p 2
  · exact ⟨1, by decide, j - laySlot p 1, by simp only [laySlot] at *; omega,
      by simp only [laySlot] at *; omega⟩
  by_cases h3 : j < laySlot p 3
  · exact ⟨2, by decide, j - laySlot p 2, by simp only [laySlot] at *; omega,
      by simp only [laySlot] at *; omega⟩
  · exact ⟨3, by decide, j - laySlot p 3, by simp only [laySlot] at *; omega,
      by simp only [laySlot] at *; omega⟩
private theorem sig_packMem {gd : PairedVerify.Item} {f : FtsOut} {os : Nat → LayerOut} {r : MRVal}
    {s : MachineState} (lim : Limits gd f os) (hf : FtsInMem s (PairedVerify.old gd) f)
    (hl : ∀ l < 4, LayerInMem s gd.pos l (os l))
    (hr0 : s.getMem ADDR_R97 = r.extractLsb' 0 64)
    (hr1 : s.getMem (ADDR_R97 + 8) = (r.extractLsb' 64 SALT_HI).setWidth 64)
    (htop : W2At s ADDR_CARRY (authTopStrip ((os 3).path.getLastD 0)).1) :
    PackMem s (mkSig r gd.pos f os) (sentNodes f os) where
  r0 := hr0
  r1 := hr1
  ctr l h := by rw [dif_pos h]; exact (hl l h).ctr
  top := htop
  carried l h := by unfold ParsedSig.carried; rw [dif_pos h]; exact (hl l h).rem
  chains i hi := by
    cases i with
    | zero => exact hf.guard
    | succ i =>
      rw [Nat.add_comm i 1]
      rcases chain_cases (by omega : i < 132) with h | ⟨l, hl', c, hc, h⟩
      · rw [sig_edge r lim h]; exact hf.edges i h
      · rw [h, ← Nat.add_assoc, sig_chain r lim hl' hc]; exact (hl l hl').chains c hc
  nonce t ht := by
    have e : (mkSig r gd.pos f os).non t = if t < 4 then (os t).nonce else f.nonce := by
      unfold ParsedSig.non; rw [dif_pos ht]; rfl
    rw [e]; split_ifs with h
    · exact (hl t h).nonce
    · rw [show t = 4 by omega]; exact hf.nonce
  nodes j hj := by
    rcases node_cases gd.pos hj with h | ⟨l, hl', i, hi, h⟩
    · rw [sent_fts lim h]; exact hf.path j h
    · rw [h, sent_lay lim hl' hi]; exact (hl l hl').path i (by unfold layLen at hi; omega)
theorem fields : FieldsSpec := fun lim hr hf hl hr0 hr1 htop =>
  ⟨sig_encodable lim hr, sent_in lim, sig_packMem lim hf hl hr0 hr1 htop⟩
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
end
section
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Wave2B
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node skSeedOf skPrfOf)
open ShrincsGolfCandidate.S2795.Wire (wirePrfMsg)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Machine.RodInit (seed_lo seed_hi)
open ShrincsGolfCandidate.S2769.Machine.SignVmSafe
open ShrincsGolfCandidate.S2769.Machine.SignVm
open ShrincsGolfCandidate.S2769.Machine.SignVmAtt
open ShrincsGolfCandidate.S2769.Machine.SignVmTree
open ShrincsGolfCandidate.S2769.Machine.SignVmFts
open ShrincsGolfCandidate.S2769.Machine.SignVmPrep
open ShrincsGolfCandidate.S2769.Machine.SignVmWalk
open ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolfCandidate.S2769.Machine.Survive.Loop
open ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
open ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open _root_.ShrincsGolfCandidate.S2769.Machine.Survive.Starts (Parts)
open _root_.ShrincsGolfCandidate.S2769.Machine.Survive.Fold91 (split_code)
set_option maxRecDepth 16384
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
def signerParts : Parts :=
  { scan := [19#32]
    batch := SignVmTree.convNativeCode
    fail := 0xb9cff06f#32
    win := 0x804ff06f#32
    goSelect := 0xb7cfe06f#32
    stop := 0xb84fe06f#32
    exit := Loop.Row.exit
    hostRest := Walk.code ++ (Route.code ++ searchCode)
    extra := Mid.Pack.pool }
private theorem searchCode_len : searchCode.length = 4 := by decide
theorem signer_fits : signerParts.Fits where
  space := by simp [signerParts, SignVmTree.convNativeCode_len]
  small := by simp [signerParts, Mid.Pack.pool_len]
  align := by simp [signerParts, Mid.Pack.pool_len]
  rest_len := by
    simp only [signerParts, List.length_append, Walk.length, Route.length, searchCode_len]
  stored := Mid.Pack.pool_len
  concrete := rfl
abbrev signIm : Image := signerParts.image
def E : VmEngine signIm SignVm.signGuestImage SignVm.PC_VM_RETURN SignVm.PC_VM_ENTER_AT :=
  SignVm.signVmEngine (signerParts.codeAt_vmSignCode signer_fits)
private theorem hvmCode : CodeAt signIm SignVm.VM_CODE_BASE SignVm.vmSignCode :=
  signerParts.codeAt_vmSignCode signer_fits
private theorem hret_even : SignVm.PC_VM_RETURN &&& ~~~1#64 = SignVm.PC_VM_RETURN := by decide
private theorem hret_mod2 : SignVm.PC_VM_RETURN.toNat % 2 = 0 := by decide
private theorem host_link : signerParts.LinkAt signIm := signerParts.link signer_fits
private theorem loopGate_eq :
    Fold91.Trace.Compact.ownerHoleA1 ++ Fold91.Trace.Compact.wbWords = Loop.code ++ Loop.Gate.codeVm := by
  decide +kernel
private theorem ownerHoleA2_chain :
    Fold91.Trace.Compact.ownerHoleA2.take 45 = CODE_run_chain := by
  decide +kernel
private theorem host_loopGate : CodeAt signIm 0x27b8 (Loop.code ++ Loop.Gate.codeVm) :=
  loopGate_eq ▸ Fold91.Trace.Compact.loopGate_at host_link.lower.folds.bank
private theorem host_loop : CodeAt signIm 0x27b8 Loop.code :=
  (split_code host_loopGate).1
private theorem host_gate : Loop.Gate.At signIm 0x27b8 0x7740006f#32 :=
  Loop.Gate.placedVm (split_code host_loopGate).2
private theorem host_ownerAt : Mid.Sign.OwnerAt signIm := by
  have hhole := host_link.lower.folds.hole
  have hbody : CodeAt signIm 0x2b4c Mid.Sign.ownerCode := (split_code hhole).1
  have hchain_raw := Fold91.Trace.Compact.ownerHoleA2_at host_link.lower.folds.bank
  have hchain : CodeAt signIm 0x295c CODE_run_chain := by
    have hsub := CodeAt.sub hchain_raw 0 45 (by decide)
    rw [BitVec.add_zero, List.drop_zero, ownerHoleA2_chain] at hsub
    exact hsub
  exact ⟨hbody, hchain, host_link.guard.merge, host_link.guard.reduce⟩
private theorem host_ownerNative : OwnerNative signIm SignVm.PC_VM_RETURN 0x2b4c#64 :=
  Mid.Sign.owner_run_at hret_even host_ownerAt
private theorem host_trampFields : CodeAt signIm 0x2ff8 Link.trampFields := by
  have h1 := (split_code host_link.lower.folds.hole).2
  have h2 := (split_code h1).2
  exact (split_code h2).1
private theorem host_routed :
    Sr.TopE.Route signIm 0x3238 0x17fc#64 ∧
    CodeAt signIm 0x3484 [signerParts.stop] ∧
    CodeAt signIm 0x3488 signerParts.hostRest := by
  have hr := Sr.UO.Retry.Lower.routedVm host_link.lower host_link.route
    (d := 0x1fe37c#21) rfl
  simpa [show (0x3480#64 : Word) + signExtend21 0x1fe37c#21 = 0x17fc#64 by decide] using hr
private theorem host_walk : Walk.At signIm :=
  Walk.linked (split_code host_routed.2.2).1
private theorem host_route_rest : CodeAt signIm 0x36fc (Route.code ++ searchCode) := by
  have h := (split_code host_routed.2.2).2
  rw [Fold91.next, Walk.length] at h; exact h
private theorem host_route : Route.At signIm :=
  Route.linked (split_code host_route_rest).1
private theorem host_search_code : CodeAt signIm 0x393c searchCode := by
  have h := (split_code host_route_rest).2
  rw [Fold91.next, Route.length] at h; exact h
private theorem host_search : SearchSpec signIm :=
  search_run host_search_code (signerParts.codeAt_searchHitCode signer_fits)
private theorem host_fail :
    ∃ d, CodeAt signIm Sr.UO.Retry.outPC [signerParts.fail] ∧
      decodeInstruction signerParts.fail = some (.base (.JAL .x0 d)) ∧
      Sr.UO.Retry.outPC + signExtend21 d = SignVm.PC_VM_RETURN :=
  ⟨0x1ff39c#21, host_link.failAt, rfl, by decide⟩
private theorem host_win :
    ∃ d, CodeAt signIm 0x26d0 [signerParts.win] ∧
      decodeInstruction signerParts.win = some (.base (.JAL .x0 d)) ∧
      0x26d0 + signExtend21 d = SignVm.PC_VM_RETURN :=
  ⟨0x1ff004#21, host_link.winAt, rfl, by decide⟩
shrincs_block trampFieldsBlk := symRun {} Link.trampFields 0x2ff8#64 3
shrincs_block trampRetryBlk  := symRun {} Route.trampRetry 0x3760#64 3
private theorem trampFields_run {s : MachineState} (hp : s.pc = 0x2ff8#64) :
    ∃ t, Steps signIm s 3 3 t ∧ t.pc = SignVm.PC_VM_ENTER_AT ∧ t.getReg .x5 = 0x4768#64 ∧
      (∀ r : Reg, r ≠ .x0 → r ≠ .x1 → r ≠ .x5 → t.getReg r = s.getReg r) ∧
      ∀ q, t.getMem q = s.getMem q :=
  ⟨_, symRun_sound trampFieldsBlk host_trampFields s hp trivial, rfl, rfl,
    fun r _ _ h5 => by cases r <;> first | exact absurd rfl h5 | rfl, fun _ => rfl⟩
private theorem trampRetry_run {s : MachineState} (hp : s.pc = 0x3760#64) :
    ∃ t, Steps signIm s 3 3 t ∧ t.pc = SignVm.PC_VM_ENTER_AT ∧ t.getReg .x5 = 0x673c#64 ∧
      (∀ r : Reg, r ≠ .x0 → r ≠ .x1 → r ≠ .x5 → t.getReg r = s.getReg r) ∧
      ∀ q, t.getMem q = s.getMem q :=
  ⟨_, symRun_sound trampRetryBlk host_route.hole s hp trivial, rfl, rfl,
    fun r _ _ h5 => by cases r <;> first | exact absurd rfl h5 | rfl, fun _ => rfl⟩
private theorem guest_code_at (idx len : Nat) (xs : List (BitVec 32))
    (h : (SignVm.signGuestCode.drop idx).take len = xs) (hbound : idx + len ≤ 5765) :
    CodeAt SignVm.signGuestImage (0x1000#64 + BitVec.ofNat 64 (4 * idx)) xs := by
  have h0 : CodeAt SignVm.signGuestImage 0x1000#64 SignVm.signGuestCode :=
    ⟨by decide, by decide, by rw [SignVm.signGuestCode_len]; decide,
      by simp [SignVm.signGuestImage]⟩
  have hsub := CodeAt.sub h0 idx len (by rw [SignVm.signGuestCode_len]; exact hbound)
  rwa [h] at hsub
private theorem guest_prf : CodeAt SignVm.signGuestImage Link.coefPrfEntry TreeField.prfCode :=
  guest_code_at 248 23 TreeField.prfCode (by decide +kernel) (by decide)
private theorem guest_prf_ret : CodeAt SignVm.signGuestImage (Link.coefPrfEntry + 92) [0x00008067#32] :=
  guest_code_at 271 1 [0x00008067#32] (by decide +kernel) (by decide)
private theorem guest_shortHead (l : Fin 4) :
    CodeAt SignVm.signGuestImage (TreeField.sharedEntry l) (TreeField.shortHead l) := by
  fin_cases l
  · exact guest_code_at 273 4 (TreeField.shortHead 0) (by decide +kernel) (by decide)
  · exact guest_code_at 277 4 (TreeField.shortHead 1) (by decide +kernel) (by decide)
  · exact guest_code_at 281 4 (TreeField.shortHead 2) (by decide +kernel) (by decide)
  · exact guest_code_at 285 4 (TreeField.shortHead 3) (by decide +kernel) (by decide)
private theorem guest_shortInit : CodeAt SignVm.signGuestImage 0x1484 TreeField.shortInit :=
  guest_code_at 289 6 TreeField.shortInit (by decide +kernel) (by decide)
private theorem guest_convBridge :
    CodeAt SignVm.signGuestImage 0x149c [callNativeWord 0x1c48#64, 0x00008067#32] :=
  guest_code_at 295 2 [callNativeWord 0x1c48#64, 0x00008067#32] (by decide +kernel) (by decide)
private theorem guest_fOpen : CodeAt SignVm.signGuestImage 0x1b70#64 fOpenGuest :=
  guest_code_at 732 45 fOpenGuest (by decide +kernel) (by decide)
private theorem guest_paths : CodeAt SignVm.signGuestImage 0x1c24#64 pathsCode :=
  guest_code_at 777 89 pathsCode (by decide +kernel) (by decide)
private theorem guest_chains : CodeAt SignVm.signGuestImage 0x1d88#64 chainsCode :=
  guest_code_at 866 92 chainsCode (by decide +kernel) (by decide)
private theorem guest_header : CodeAt SignVm.signGuestImage 0x1ef8#64 headerCode :=
  guest_code_at 958 36 headerCode (by decide +kernel) (by decide)
private theorem guest_carry : CodeAt SignVm.signGuestImage 0x1f88#64 carryCode :=
  guest_code_at 994 25 carryCode (by decide +kernel) (by decide)
private theorem guest_pack : CodeAt SignVm.signGuestImage 0x1fec#64 packCodeSign :=
  guest_code_at 1019 258 packCodeSign (by decide +kernel) (by decide)
private theorem guest_twins : CodeAt SignVm.signGuestImage 0x23f4#64 twinsCodeVm :=
  guest_code_at 1277 112 twinsCodeVm (by decide +kernel) (by decide)
private theorem guest_select :
    CodeAt SignVm.signGuestImage 0x3488#64
      (Sr.TopE.Select.code (callNativeWord 0x3484#64) [0x2240006f#32]) :=
  guest_code_at 2338 201 _ (by decide +kernel) (by decide)
private theorem guest_drivers :
    CodeAt SignVm.signGuestImage 0x37ac#64 (SignVmTree.driversVm Loop.Row.exit []) :=
  guest_code_at 2539 132 _ (by decide +kernel) (by decide)
private theorem guest_signerTail :
    CodeAt SignVm.signGuestImage 0x39cc#64 Sr.TopE.Select.Fallback.signerTail :=
  guest_code_at 2675 632 _ (by decide +kernel) (by decide)
private def releaseStripVm : List (BitVec 32) :=
  Release.code ++ (Begin.code ++ (Strip.table ++ (Strip.enter.take 9 ++ [callNativeWord 0x2808#64])))
private theorem guest_releaseStrip : CodeAt SignVm.signGuestImage 0x43ac#64 releaseStripVm :=
  guest_code_at 3307 136 releaseStripVm (by decide +kernel) (by decide)
private theorem guest_retLoop : CallNativeAt SignVm.signGuestImage 0x45cc#64 0x27b8#64 :=
  ⟨guest_code_at 3443 1 [callNativeWord 0x27b8#64] (by decide +kernel) (by decide),
    by decide, by decide, by decide⟩
private theorem guest_attHead :
    CodeAt SignVm.signGuestImage 0x4768#64 (Loop.Fields.start ++ (Loop.Short.code ++ Loop.Resume.code)) :=
  guest_code_at 3546 192 _ (by decide +kernel) (by decide)
private theorem guest_rowBody : CodeAt SignVm.signGuestImage 0x4a68#64 SignVmAtt.rowBodyVm :=
  guest_code_at 3738 661 SignVmAtt.rowBodyVm (by decide +kernel) (by decide)
private theorem guest_controller : SignVmFts.AtVm SignVm.signGuestImage 0x2b4c#64 :=
  guest_code_at 4399 86 (SignVmFts.controllerVm 0x2b4c#64) (by decide +kernel) (by decide)
private theorem guest_prepare : SignVmPrep.PaVm SignVm.signGuestImage 0x1774#64 :=
  guest_code_at 4485 424 (SignVmPrep.prepareCodeVm 0x1774#64) (by decide +kernel) (by decide)
private theorem guest_setup : CodeAt SignVm.signGuestImage 0x6174#64 Loop.Row.Final.setup :=
  guest_code_at 5213 24 Loop.Row.Final.setup (by decide +kernel) (by decide)
private theorem guest_unpack : CodeAt SignVm.signGuestImage 0x61d4#64 Mid.Unpack.code :=
  guest_code_at 5237 22 Mid.Unpack.code (by decide +kernel) (by decide)
private theorem guest_reread : CodeAt SignVm.signGuestImage 0x6694#64 SignVmWalk.rereadCodeVm :=
  guest_code_at 5541 24 SignVmWalk.rereadCodeVm (by decide +kernel) (by decide)
private theorem guest_retry : CodeAt SignVm.signGuestImage 0x673c#64 Loop.Row.Final.retryCode :=
  guest_code_at 5583 2 Loop.Row.Final.retryCode (by decide +kernel) (by decide)
private theorem guest_grid :
    CodeAt SignVm.signGuestImage 0x6744#64 (Sr.UO.Guard.Grid.code ++ [callNativeWord 0x3488#64]) :=
  guest_code_at 5585 53 _ (by decide +kernel) (by decide)
private theorem guest_fieldsFinish : CodeAt SignVm.signGuestImage 0x69d8#64 Loop.Fields.finish :=
  guest_code_at 5750 15 Loop.Fields.finish (by decide +kernel) (by decide)
private theorem drivers_placed :
    (∀ l : Fin 4, PlacedVm SignVm.signGuestImage signIm 0x1c48#64 l) ∧
    (∀ l : Fin 3, CodeAt SignVm.signGuestImage (Starts.pc (Loop.Winner.layer l) 128) [signerParts.exit l]) ∧
    CallNativeAt SignVm.signGuestImage (Starts.pc 3 128) 0x30c0#64 := by
  have hd := guest_drivers
  unfold SignVmTree.driversVm at hd
  obtain ⟨b0, hd⟩ := split_code hd
  rw [Fold91.next, blockVm_len] at hd
  obtain ⟨e0, hd⟩ := split_code hd
  obtain ⟨b1, hd⟩ := split_code hd
  rw [Fold91.next, blockVm_len] at hd
  obtain ⟨e1, hd⟩ := split_code hd
  obtain ⟨b2, hd⟩ := split_code hd
  rw [Fold91.next, blockVm_len] at hd
  obtain ⟨e2, hd⟩ := split_code hd
  obtain ⟨b3, hd⟩ := split_code hd
  rw [Fold91.next, blockVm_len] at hd
  obtain ⟨ex3, _⟩ := split_code hd
  have mkPlaced (l : Fin 4) (hb : CodeAt SignVm.signGuestImage (Starts.pc l) (blockVm l)) :
      PlacedVm SignVm.signGuestImage signIm 0x1c48#64 l := by
    unfold blockVm at hb
    obtain ⟨st, r⟩ := split_code hb
    have hst : (Starts.launch l).length = 4 := by fin_cases l <;> rfl
    rw [Fold91.next, hst] at r
    obtain ⟨cv, r⟩ := split_code r
    have hcv : (Starts.convert l).length = 1 := by fin_cases l <;> rfl
    rw [Fold91.next, hcv] at r
    obtain ⟨rs, r⟩ := split_code r
    obtain ⟨ar, r⟩ := split_code r
    rw [Fold91.next, argsVm_len] at r
    obtain ⟨cp, r⟩ := split_code r
    have hcp : (Starts.cursors l).length = 6 := by fin_cases l <;> rfl
    rw [Fold91.next, hcp] at r
    obtain ⟨mv, nx⟩ := split_code r
    refine ⟨signerParts.codeAt_nttCore signer_fits,
      signerParts.codeAt_batch signer_fits SignVmTree.convNativeCode_len,
      ⟨by decide, by decide, by decide⟩,
      guest_prf, guest_prf_ret, guest_shortHead l, guest_shortInit, guest_convBridge,
      st, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases l <;> exact cv
    · fin_cases l <;> exact rs
    · fin_cases l <;> exact ar
    · fin_cases l <;> exact cp
    · fin_cases l <;> exact mv
    · fin_cases l <;> exact nx
  refine ⟨fun l => ?_, fun l => ?_, ⟨ex3, by decide, by decide, by decide⟩⟩
  · fin_cases l
    · exact mkPlaced 0 b0
    · exact mkPlaced 1 b1
    · exact mkPlaced 2 b2
    · exact mkPlaced 3 b3
  · fin_cases l
    · exact e0
    · exact e1
    · exact e2
private theorem row_linked :
    (∀ k : Fin 3, RowVmLinked SignVm.signGuestImage signIm signerParts SignVm.PC_VM_RETURN k) ∧
    CodeAt SignVm.signGuestImage 0x544c (Loop.Carry.code 0) :=
  SignVmAtt.rowBodyVm_linked rfl guest_rowBody drivers_placed.2.1 host_link.lower host_fail host_win
private theorem att_linked :
    Loop.Fields.At SignVm.signGuestImage 0x45cc#64 ∧
    Loop.Short.At SignVm.signGuestImage 0x45cc#64 ∧
    Loop.Resume.At SignVm.signGuestImage 0x45cc#64 := by
  obtain ⟨hf, hr⟩ := split_code guest_attHead
  obtain ⟨hs, hres⟩ := split_code hr
  obtain ⟨hen, hbd⟩ := split_code hf
  obtain ⟨hfin, hrk⟩ := split_code guest_fieldsFinish
  exact ⟨⟨hen, hbd, hfin, hrk⟩, Loop.Short.placed hs, Loop.Resume.placed hres⟩
private theorem release_strip_linked :
    CodeAt SignVm.signGuestImage 0x43ac#64 Release.code ∧
    CodeAt SignVm.signGuestImage 0x43f4#64 Begin.code ∧
    CodeAt SignVm.signGuestImage 0x4500#64 Strip.table ∧
    CodeAt SignVm.signGuestImage 0x45a4#64 (Strip.enter.take 9) ∧
    CallNativeAt SignVm.signGuestImage 0x45c8#64 0x2808#64 := by
  have h := guest_releaseStrip
  unfold releaseStripVm at h
  obtain ⟨hr, h⟩ := split_code h
  obtain ⟨hb, h⟩ := split_code h
  obtain ⟨ht, h⟩ := split_code h
  obtain ⟨he, hx⟩ := split_code h
  exact ⟨hr, hb, ht, he, ⟨hx, by decide, by decide, by decide⟩⟩
private theorem done_of_guest {h g : MachineState} {out : Option Sig}
    (hm : SignVm.HostMatches SignVm.signUops64 h g) (hd : Loop.Done SignVm.signGuestImage g out) :
    ∃ he k, k ≤ 20 ∧ Steps signIm h k k he ∧ Loop.Done signIm he out := by
  cases out with
  | none =>
    obtain ⟨he, k, hk, st, hfe, h5, h10, _⟩ :=
      SignVm.emu_ecall_halt hvmCode (n := 0) (by decide) hm hd.1 hd.2.1 hd.2.2.1 rfl
    exact ⟨he, k, hk, st, hfe, h5, h10, fun _ h => nomatch h⟩
  | some sig =>
    obtain ⟨he, k, hk, st, hfe, h5, h10, hbuf⟩ :=
      SignVm.emu_ecall_halt hvmCode (n := S_BYTES) (by decide) hm hd.1 hd.2.1 hd.2.2.1 (hd.2.2.2 sig rfl)
    exact ⟨he, k, hk, st, hfe, h5, h10, fun s hs => Option.some.inj hs ▸ hbuf⟩
private theorem inputs_of_safe {s t : MachineState} {sk : SecretKey} {msg : Message}
    (inp : signerParts.Inputs s sk msg) (hvm : SignVm.VmState t)
    (hmem : ∀ a : Word, SafeWord a → t.getMem a = s.getMem a) :
    signerParts.Inputs t sk msg := by
  have hbase : dataBase signerParts.runtime = 0xfd7940 := signerParts.base_addr signer_fits
  have hlen : signerParts.runtime.data.length = 165568 := (signerParts.lengths signer_fits).2.1
  have hrt : RouteTabAt t := fun f => by
    have hf := f.isLt
    refine ⟨fun j hj => (hmem _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI; omega))).trans ((inp.2.2.2.route f).1 j hj),
      (hmem _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI; omega))).trans (inp.2.2.2.route f).2⟩
  refine ⟨fun i hi => (hmem _ (Or.inr (by
      rw [hbase, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI; omega))).trans (inp.1 i hi),
    fun i hi => (hmem _ (Or.inl (by rw [w, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (inp.2.1 i hi),
    fun i hi => (hmem _ (Or.inl (by rw [w, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (inp.2.2.1 i hi),
    ⟨hvm, hrt⟩⟩
private theorem live_of_safe {s t : MachineState} {sk : SecretKey} {msg : Message}
    {top : Scheme.Top} {x : BitVec 256} {fuel i j : Nat} {cache : PrefixCache}
    (a : Loop.Live signerParts s sk msg top x fuel i j cache) (hvm : SignVm.VmState t)
    (hregs : ∀ r : Reg, r ≠ .x0 → r ≠ .x1 → t.getReg r = s.getReg r)
    (hmem : ∀ q : Word, SafeWord q → t.getMem q = s.getMem q) :
    Loop.Live signerParts t sk msg top x fuel i j cache := by
  have hlo (q : Nat) (hq : q < VM_LO) : t.getMem (w q) = s.getMem (w q) :=
    hmem _ (Or.inl (by rw [w, bv_ofNat_toNat_of_lt (by unfold VM_LO at hq; omega)]; exact hq))
  refine ⟨inputs_of_safe a.inp hvm hmem,
    Release.pair (a := 0x20000) (b := 0x20000) (s := s) (by decide)
      (fun k hk => hlo _ (by change k < 4096 at hk; unfold VM_LO; omega)) a.heap,
    a.saves.keep (fun q _ hi => hmem q (Or.inl (by change q.toNat < 0x6fe5d0 at hi; unfold VM_LO; omega))),
    a.bans.keep (fun q hq => hlo _ (by unfold VM_LO; omega)),
    fun lf hlf => (hlo _ (by unfold VM_LO; omega)).trans (a.carries lf hlf),
    ⟨fun k hk => (hmem _ (Or.inl (by interval_cases k <;> decide))).trans (a.suffixAt.1 k hk),
     (hmem _ (Or.inl (by decide))).trans a.suffixAt.2⟩,
    ?_,
    (hregs .x2 (by decide) (by decide)).trans a.stack,
    (hregs .x20 (by decide) (by decide)).trans a.remaining,
    (hregs .x21 (by decide) (by decide)).trans a.rejected,
    (hregs .x22 (by decide) (by decide)).trans a.base,
    (hregs .x23 (by decide) (by decide)).trans a.upper,
    (hregs .x24 (by decide) (by decide)).trans a.lower,
    (hregs .x25 (by decide) (by decide)).trans a.short,
    (hregs .x26 (by decide) (by decide)).trans a.table⟩
  unfold StrideRun.Holds
  rw [hregs .x8 (by decide) (by decide), hregs .x9 (by decide) (by decide),
      hregs .x18 (by decide) (by decide), hregs .x19 (by decide) (by decide)]
  exact a.salt
private theorem retained_of_safe {s t : MachineState} {gd : PairedVerify.Item}
    {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
    {fuel i j : Nat} {c : PrefixCache} {w2 w1 w0 : Selected} {a2 a1 a0 : Active}
    (inp : Retained signerParts gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s)
    (hvm : SignVm.VmState t)
    (hmem : ∀ q : Word, SafeWord q → t.getMem q = s.getMem q) :
    Retained signerParts gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t := by
  have hlo (q : Word) (hq : q.toNat < VM_LO) : t.getMem q = s.getMem q := hmem q (Or.inl hq)
  have hheld {r : Fin 3} {win : Selected} {act : Active}
      (h : Held r gd win act s (s.getMem (Loop.Carry.slot r.castSucc))) :
      Held r gd win act t (t.getMem (Loop.Carry.slot r.castSucc)) := by
    rw [hlo _ (by fin_cases r <;> decide)]
    apply h.keep
    · have := Loop.FreshRows.slab_room r; intro q _ hi; exact hlo q (by unfold VM_LO; omega)
    · intro k hk q hq; obtain ⟨_, _, lim, _⟩ := Loop.Store.bounds r hk
      exact hlo q (by unfold VM_LO; omega)
  have hbase : dataBase signerParts.runtime = 0xfd7940 := signerParts.base_addr signer_fits
  refine ⟨⟨⟨by rw [show Retry.cell t 0x1a000 = Retry.cell s 0x1a000 from hlo _ (by decide),
                    show Retry.cell t 0x1a008 = Retry.cell s 0x1a008 from hlo _ (by decide)]; exact inp.saved.spill.salt,
            by rw [show Retry.cell t 0x1a010 = Retry.cell s 0x1a010 from hlo _ (by decide),
                    show Retry.cell t 0x1a018 = Retry.cell s 0x1a018 from hlo _ (by decide)]; exact inp.saved.spill.step,
            (hlo _ (by decide)).trans inp.saved.spill.remaining,
            (hlo _ (by decide)).trans inp.saved.spill.rejected,
            (hlo _ (by decide)).trans inp.saved.spill.key⟩,
      inputs_of_safe inp.saved.inp hvm hmem,
      Release.pair (a := 0x20000) (b := 0x20000) (s := s) (by decide)
        (fun k hk => hlo _ (by rw [bv_ofNat_toNat_of_lt (by change k < 4096 at hk; omega)]; change k < 4096 at hk; unfold VM_LO; omega)) inp.saved.heap,
      inp.saved.saves.keep (fun q _ hi => hlo q (by change q.toNat < 0x6fe5d0 at hi; unfold VM_LO; omega)),
      fun lf hlf => (hlo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)).trans (inp.saved.carries lf hlf)⟩,
    ⟨inp.pending.prefixAt.keep (fun a ha => hlo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)),
      inp.pending.one, inp.pending.zero⟩,
    Loop.Winner.digest_keep inp.digest (fun q _ hi => hlo q (by unfold VM_LO; omega)),
    hheld inp.two, hheld inp.one, hheld inp.zero,
    (hlo _ (by decide)).trans inp.carry⟩
private theorem doneVm_upper {stCyc : Fin 3 → Nat} {l r : Fin 3} {gd : PairedVerify.Item}
    {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
    {fuel i j : Nat} {cache c : PrefixCache} {s t : MachineState} {w' win : Selected}
    {act active : Active} {ptr : Word} {cost : ExecCost}
    (h : DoneVm signerParts stCyc l gd sk msg top x fuel i j cache s t (some (w', act, c)) cost)
    (hr : l.val < r.val) (hn : (Retry.wins l cache.wins).length < 26)
    (old : Held r gd win active s ptr) : Held r gd win active t ptr := by
  have a := Loop.FreshRows.slab_room l
  have b := Loop.FreshRows.slab_room r
  have ne : l.val ≠ 3 := by omega
  apply old.keep
  · intro z lo hi
    have order : SFit.activeBase (l.val + 1) ≤ SFit.activeBase r := by
      fin_cases l <;> fin_cases r <;> first | contradiction | decide
    obtain ⟨ll, lr, _, _⟩ := Loop.Store.bounds l hn
    apply h.mem
    simp [Loop.Row.frame, Loop.Store.effects, Loop.FreshRows.workFrame, SFit.treeFrame, ne,
      Loop.FreshRows.searchFrame, Loop.Store.frame, Loop.Store.count]; omega
  · intro k hk z hz
    obtain ⟨ll, lr, lim, _⟩ := Loop.Store.bounds r hk
    have fr := Loop.Row.upper_frame hr hn hk z hz
    apply h.mem
    simp only [Loop.Store.effects, List.forall_mem_append]
    refine ⟨?_, ⟨?_, ?_⟩, fr⟩ <;>
      simp [Loop.Row.frame, Loop.FreshRows.workFrame, SFit.treeFrame, ne, Loop.FreshRows.searchFrame] <;> omega
private theorem doneVm_slot_keep {stCyc : Fin 3 → Nat} {gd : PairedVerify.Item}
    {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
    {fuel i j : Nat} {cache c : PrefixCache} {s t : MachineState} {w' : Selected}
    {act : Active} {cost : ExecCost}
    (h : DoneVm signerParts stCyc 0 gd sk msg top x fuel i j cache s t (some (w', act, c)) cost)
    (hn : (Retry.wins 0 cache.wins).length < 26) :
    t.getMem (Loop.Carry.slot 2) = s.getMem (Loop.Carry.slot 2) := by
  obtain ⟨ll, lr, _, _⟩ := Loop.Store.bounds 0 hn
  apply h.mem
  simp [Loop.Row.frame, Loop.Store.effects, Loop.FreshRows.workFrame, SFit.treeFrame,
    Loop.FreshRows.searchFrame, SFit.activeBase, Loop.Store.frame, Loop.Store.count, Loop.Carry.slot, w] at *
  omega
abbrev TRY_CAP_VM : Nat := 2115000000
private def AttemptVm : Prop :=
  ∀ {sk msg top x fuel i j cache s t ans} {gd : PairedVerify.Item},
    Loop.CacheRange top.cache → Loop.ReadAt signerParts 0x27b8 sk msg top x fuel i j cache s t ans →
    PairedVerify.target (Loop.target top) ans = some gd → cache.banned gd.pos = false →
    SimRun signIm t (pairedAttempt searchP (againU fullUP) (skSeedOf sk) top
      (saltAt (saltSeed x) i) gd cache) (95 + TRY_CAP_VM) fun u y c =>
        c.cycles ≤ 95 + TRY_CAP_VM ∧ match y with
          | .inr sig => Loop.Done signIm u (some sig)
          | .inl cache' =>
            if j + 1 > REJ_CAP then Loop.Done signIm u none
            else u.pc = 0x27b8 ∧ Loop.Live signerParts u sk msg top x (fuel + 1) i (j + 1) cache'
private def budgetVm (fuel j : Nat) : Nat :=
  fuel * SFit.trial + (REJ_CAP + 1 - j) * TRY_CAP_VM + (if fuel = 0 then 0 else 2)
private theorem charges_vm (fuel j : Nat) (hj : j ≤ REJ_CAP) :
    138 + 95 + Loop.back fuel + budgetVm fuel j = budgetVm (fuel + 1) j ∧
    TRY_CAP_VM + budgetVm fuel (j + 1) = budgetVm fuel j := by
  unfold budgetVm
  rw [show REJ_CAP + 1 - j = (REJ_CAP + 1 - (j + 1)) + 1 by omega, Nat.succ_mul, Nat.succ_mul]
  unfold SFit.trial Loop.back
  rw [if_neg (show fuel + 1 ≠ 0 by omega)]
  split <;> omega
private theorem loop_run_vm (attempt : AttemptVm)
    {sk msg top x fuel i j cache s} (range : Loop.CacheRange top.cache)
    (hf : i + fuel = M_FTS) (hj : j ≤ REJ_CAP)
    (head : Loop.Head signerParts 0x27b8 sk msg top x fuel i j cache s) :
    SimRun signIm s (Loop.loop sk msg top x fuel i j cache)
      (budgetVm fuel j) (Loop.Post signIm (budgetVm fuel j)) := by
  have miss : Loop.Miss signerParts 0x27b8 := Loop.Gate.miss signer_fits host_gate
  induction fuel generalizing i j s cache with
  | zero =>
    exact (SimRun.of_steps_val (none : Option Sig) (Steps.refl s)).conseq
      (Nat.zero_le _) (by rintro _ _ _ ⟨rfl, rfl, rfl⟩ _; exact ⟨head, Nat.zero_le _⟩)
  | succ fuel ih =>
    obtain ⟨pos, live⟩ : s.pc = 0x27b8 + 80 ∧ Loop.Live signerParts s sk msg top x (fuel + 1) i j cache := head
    have facts := charges_vm fuel j hj
    have ft : fuel < M_FTS := by omega
    obtain ⟨_, q⟩ := split_code host_loop
    obtain ⟨_, q⟩ := split_code q
    obtain ⟨_, dig⟩ := split_code q
    change CodeAt signIm (0x27b8 + 60 + 8 + 12) StrideRun.trialCode at dig
    rw [BitVec.add_assoc, BitVec.add_assoc] at dig
    have run := StrideRun.trial_run dig s pos live.base x i live.salt msg live.suffixAt
    unfold Loop.loop
    rw [pairedLoop]
    have hresume : ∀ {j' c' u}, j' ≤ REJ_CAP → u.pc = 0x27b8 →
        Loop.Live signerParts u sk msg top x (fuel + 1) i j' c' →
        SimRun signIm u (Loop.loop sk msg top x fuel (i + 1) j' c')
          (Loop.back fuel + budgetVm fuel j') (Loop.Post signIm (Loop.back fuel + budgetVm fuel j')) := by
      intro j' c' u hj' up lv
      obtain ⟨k, t, hk, step, hd⟩ := Loop.next_run host_loop up ft lv
      refine (SimRun.steps_then step (ih (by omega) hj' hd)).conseq (Nat.add_le_add_right hk _) ?_
      rintro _ _ _ ⟨_, ⟨dn, cp⟩, _, rfl⟩ _; exact ⟨dn, Nat.add_le_add hk cp⟩
    refine SimRun.conseq (m₁ := 9 + (95 + (Loop.back fuel + budgetVm fuel j))) ?_ (by omega) (fun _ _ _ h _ => h)
    refine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.SimRun.bind_flat run ?_
    rintro t ans c ⟨rfl, last, answer, salt, suf, reg, fr⟩ _
    have read : Loop.ReadAt signerParts 0x27b8 sk msg top x fuel i j cache s t ans :=
      ⟨live, hf, hj, last.trans (BitVec.add_assoc 0x27b8 80 36), answer, salt, suf, reg, fr⟩
    have skip (bad : match PairedVerify.target (Loop.target top) ans with
        | none => True | some gd => cache.banned gd.pos = true) :
        SimRun signIm t (Loop.loop sk msg top x fuel (i + 1) j cache) (95 + (Loop.back fuel + budgetVm fuel j))
          (fun v o k => Loop.Post signIm (budgetVm (fuel + 1) j) v o ((ExecCost.mk 9 138 1 1).add k)) := by
      obtain ⟨n, k, u, ns, ks, step, up, next⟩ := miss read bad
      refine (SimRun.steps_then step (hresume hj up next)).conseq (by omega) ?_
      rintro _ _ _ ⟨_, ⟨dn, cp⟩, _, rfl⟩ _
      exact ⟨dn, by simp only [ExecCost.add]; omega⟩
    cases hd : PairedVerify.target (fun lf => (authTopStrip (topSib top lf)).2) ans with
    | none => exact skip (by unfold Loop.target; rw [hd]; trivial)
    | some gd =>
      dsimp only
      by_cases ban : cache.banned gd.pos = true
      · rw [if_pos ban]; exact skip (by unfold Loop.target; rw [hd]; exact ban)
      rw [if_neg ban]
      have act := attempt range read hd (by simpa using ban)
      refine SimRun.conseq (m₁ := 95 + TRY_CAP_VM + (Loop.back fuel + budgetVm fuel (j + 1))) ?_ (by omega)
        (fun _ _ _ h _ => h)
      refine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.SimRun.bind_flat act ?_
      rintro u y c ⟨cap, post⟩ _
      cases y with
      | inr sig =>
        refine (SimRun.of_steps_val (some sig) (Steps.refl u)).conseq (Nat.zero_le _) ?_
        rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
        exact ⟨post, by simp only [ExecCost.add]; omega⟩
      | inl c' =>
        dsimp only at post ⊢
        split
        next exceeded =>
          rw [if_pos exceeded] at post
          refine (SimRun.of_steps_val (none : Option Sig) (Steps.refl u)).conseq (Nat.zero_le _) ?_
          rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
          exact ⟨post, by simp only [ExecCost.add]; omega⟩
        next more =>
          rw [if_neg more] at post
          refine (hresume (by omega) post.1 post.2).conseq le_rfl ?_
          rintro _ _ _ ⟨dn, lim⟩ _
          exact ⟨dn, by simp only [ExecCost.add]; omega⟩
private theorem close_run_guest {gd : PairedVerify.Item} {sk : SecretKey} {msg : Message}
    {top : Scheme.Top} {x : BitVec 256} {fuel i j : Nat} {c : PrefixCache}
    {w2 w1 w0 : Selected} {a2 a1 a0 : Active} {o : Mid.Sign.OwnerOut}
    {s : MachineState} {q : VT × VT} {ds : List Nat}
    (input : Retained signerParts gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s)
    (pc : s.pc = 0x1b70#64) (pair : PairFAt s 0x60000 gd.pos.uLog q)
    (guard : NodeAt s (w (slotA 0)) o.2.1)
    (edges : ∀ k < 43, NodeAt s (w (slotA (4 + k))) (o.2.2.getD k 0))
    (lim : Limits gd (openFts (PairedVerify.old gd) q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds))
    (wd : WDigs s ds (htL 0)) (ok : ZeroWord ds) :
    ∃ g4 k b, k ≤ 102200 ∧ b ≤ 102200 ∧ SafeSteps SignVm.signGuestImage s k b g4 ∧
      Loop.Done SignVm.signGuestImage g4 (some (encodeSig (mkSig (saltAt (saltSeed x) i) gd.pos
        (openFts (PairedVerify.old gd) q o.2.1 o.2.2) (layers gd.pos top w2 w1 w0 a2 a1 a0 ds)))) := by
  obtain ⟨v, n0, b0, hn0, hb0, s0, pc0, f0, mem⟩ :=
    fOpen_run guest_fOpen pc input.digest pair guard edges
  have iv := input.keep signer_fits (t := v) (by
    intro z hz; apply f0; simp [fWrites, slotA, mnodeA]; omega)
    (Mid.Sign.dig_frame f0 (by intro a ha hb hd; simp [fWrites, slotA, mnodeA]; omega) input.digest)
  obtain ⟨u, n1, b1, hn1, hb1, s1, pc1, f1, path⟩ := paths_run guest_paths guest_carry ds iv pc0
  have lg := FtsSignP.uLog_mem gd.pos
  have iu := iv.keep signer_fits (t := u) (by
    intro z hz; apply f1; simp [pathWrites, mnodeA]; omega)
    (Mid.Sign.dig_frame f1 (by intro a ha hb hd; simp [pathWrites, mnodeA]; omega) iv.digest)
  have dig := digits_keep (across f0 f1)
    (by intro a ha hb; simp [fWrites, pathWrites, mnodeA, slotA]; omega) wd
  obtain ⟨z, n2, b2, hn2, hb2, s2, pc2, f2, chain⟩ := chains_run guest_chains iu pc1 dig ok
  have iz := iu.keep signer_fits (t := z) (by
    intro r hr; apply f2; simp [chainWrites, slotA]; omega)
    (Mid.Sign.dig_frame f2 (by intro a ha hb hd; simp [chainWrites, slotA]; omega) iu.digest)
  obtain ⟨g4, n3, b3, hn3, hb3, s3, done4⟩ := header_run guest_header fields (pack_run_safe guest_pack)
    pc2 (signerParts.data_at signer_fits iz.saved.inp.1).2.1 iz.saved.inp.2.2.2.route iz.saved.spill iz.digest lim
    (fts_keep (across f1 f2) mem) (layers_keep f2 path chain)
  exact ⟨g4, n0 + n1 + n2 + n3, b0 + b1 + b2 + b3, by omega, by omega,
    ((s0.trans s1).trans s2).trans s3, done4⟩
private theorem resume_fail_to_host {h g : MachineState} {sk : SecretKey} {msg : Message}
    {top : Scheme.Top} {x : BitVec 256} {fuel i j l : Nat} {c : PrefixCache} {pos : HTPos}
    (hm : SignVm.HostMatches SignVm.signUops64 h g) (hl : l < 4)
    (hpc : g.pc = Loop.Resume.exitPC 0x45cc l) (cap : j ≤ REJ_CAP)
    (sv : Loop.Resume.Saved signerParts g sk msg top x (fuel + 1) i j pos)
    (pend : Loop.Resume.Pending g j c) :
    ∃ u k b, k ≤ 1400 ∧ b ≤ 1400 ∧ Steps signIm h k b u ∧
      if j + 1 > REJ_CAP then Loop.Done signIm u none
      else u.pc = 0x27b8 ∧ Loop.Live signerParts u sk msg top x (fuel + 1) i (j + 1) (c.mark pos l) := by
  obtain ⟨g1, kg, hkg, sg, hout⟩ :=
    SignVmAtt.resume_failure_safe signer_fits att_linked.2.2 hl hpc cap sv pend
  obtain ⟨h1, k1, c1, hk1, hc1, st1, hm1⟩ := SignVm.emu_steps hvmCode sg hm
  by_cases hex : j + 1 > REJ_CAP
  · rw [if_pos hex] at hout
    obtain ⟨he, k2, hk2, st2, hd⟩ := done_of_guest hm1 hout
    exact ⟨he, k1 + k2, c1 + k2, by omega, by omega, st1.trans st2, by rw [if_pos hex]; exact hd⟩
  · rw [if_neg hex] at hout
    obtain ⟨h_nat, k2, hk2, st2, hpc2, _, hregs2, hmem2, hsav2⟩ := E.exit (hout.1 ▸ guest_retLoop) hm1
    exact ⟨h_nat, k1 + k2, c1 + k2, by omega, by omega, st1.trans st2,
      by rw [if_neg hex]; exact ⟨hpc2, live_of_safe hout.2 hsav2 hregs2 hmem2⟩⟩
private theorem finish_attempt_host {sk : SecretKey} {msg : Message} {top : Scheme.Top}
    {x : BitVec 256} {fuel i j : Nat} {gd : PairedVerify.Item} {c : PrefixCache}
    {w2 w1 w0 : Selected} {a2 a1 a0 : Active} {o : Mid.Sign.OwnerOut} {s0 h g : MachineState}
    (range : Loop.CacheRange top.cache) (cap : j ≤ REJ_CAP) (ok : OwnerOK o)
    (hm : SignVm.HostMatches SignVm.signUops64 h g)
    (input : Retained signerParts gd sk msg top x (fuel + 1) i j c w2 w1 w0 a2 a1 a0 g)
    (ready : Mid.Sign.Ready s0 g gd o) :
    SimRun signIm h (after sk top x i gd c w2 w1 w0 a2 a1 a0 o) 380000000 fun u y cost =>
      cost.cycles ≤ 335000000 ∧ match y with
        | .inr sig => Loop.Done signIm u (some sig)
        | .inl cache' =>
          if j + 1 > REJ_CAP then Loop.Done signIm u none
          else u.pc = 0x27b8 ∧ Loop.Live signerParts u sk msg top x (fuel + 1) i (j + 1) cache' := by
  have u_mem := FtsSignP.uLog_mem gd.pos
  obtain ⟨g_tab, h_desc, h_digs, h_tops⟩ := search_inputs signer_fits input ready
  obtain ⟨g1, st_set, hp1, hsp1, hfr1, pack1⟩ :=
    SignVmWalk.setup_run_safe signer_fits guest_setup ready.pos input
  have ig1 := input.keep signer_fits (t := g1) (fun q hq => hfr1 q (by simp [UB]; omega))
    (Mid.Sign.dig_frame hfr1 (by intro a _ _ _; simp [UB]; omega) input.digest)
  have htab1 : DataAt (fTable gd.pos.uLog) (fAddr gd.pos.uLog) g1 :=
    f_loaded signer_fits ig1.saved.inp.1 u_mem
  obtain ⟨hgrid_c, hgrid_exit⟩ := split_code guest_grid
  obtain ⟨g2, st_gr, hp2, built⟩ :=
    SignVmWalk.grid_run_safe hgrid_c hp1 (by omega) (by omega) ig1.digest.uLog htab1
  have hfr2 : MemEqOutside Sr.UO.Guard.Grid.writes g1 g2 := built.frame
  have ig2 := ig1.keep signer_fits (t := g2) (fun q hq => hfr2 q (by simp [Sr.UO.Guard.Grid.writes]; omega))
    (Mid.Sign.dig_frame hfr2 (by intro a _ _ _; simp [Sr.UO.Guard.Grid.writes]; omega) ig1.digest)
  have pack2 : Packet g2 gd w0 :=
    pack1.keep (fun k hk => hfr2 _ (by rw [bv_ofNat_toNat_of_lt (by unfold UB; omega)]; simp [Sr.UO.Guard.Grid.writes, UB]; omega))
      (signerParts.data_at signer_fits ig2.saved.inp.1).2.1
      (signerParts.table_at signer_fits ig2.saved.inp.1).2.1
      (signerParts.table_at signer_fits ig2.saved.inp.1).2.2.2
  have hgr_cost : Sr.UO.Guard.Grid.charge gd.pos.uLog ≤ 161000 := by
    rcases u_mem with h | h | h <;> rw [h] <;> decide
  obtain ⟨h1, k1, c1, hk1, hc1, st1, hm1⟩ := SignVm.emu_steps hvmCode (st_set.trans st_gr) hm
  have hcn : CallNativeAt SignVm.signGuestImage g2.pc 0x3488#64 :=
    ⟨hp2 ▸ hgrid_exit, by decide, by decide, by decide⟩
  obtain ⟨h2, k2, hk2, st2, hpc2, _, hregs2, hmem2, hsav2⟩ := E.exit hcn hm1
  have hlo (q : Word) (hq : q.toNat < VM_LO) : h2.getMem q = g2.getMem q := hmem2 q (Or.inl hq)
  have ih2 := retained_of_safe ig2 hsav2 hmem2
  have pack_h2 : Packet h2 gd w0 :=
    pack2.keep (fun k hk => hlo _ (by rw [bv_ofNat_toNat_of_lt (by unfold UB; omega)]; unfold UB VM_LO; omega))
      (signerParts.data_at signer_fits ih2.saved.inp.1).2.1
      (signerParts.table_at signer_fits ih2.saved.inp.1).2.1
      (signerParts.table_at signer_fits ih2.saved.inp.1).2.2.2
  have sr_h2 : SearchReady gd o h2 := by
    have hfr12 (q : Word) (h1' : q.toNat < UB ∨ UB + 128 ≤ q.toNat)
        (h2' : ∀ r ∈ Sr.UO.Guard.Grid.writes, q.toNat < r.1 ∨ r.2 ≤ q.toNat)
        (h3' : q.toNat < VM_LO) : h2.getMem q = g.getMem q :=
      (hlo q h3').trans ((hfr2 q h2').trans (hfr1 q (by simpa using h1')))
    have hnd (a : Nat) (ha : a + 16 < 0x100000) (h1' : a + 16 < UB ∨ UB + 128 ≤ a)
        (h2' : ∀ r ∈ Sr.UO.Guard.Grid.writes, a + 16 < r.1 ∨ r.2 ≤ a) {nd} :
        NodeAt g (w a) nd → NodeAt h2 (w a) nd := fun h => by
      have f : ∀ off, off ≤ 16 → h2.getMem (w a + w off) = g.getMem (w a + w off) := fun off hoff =>
        hfr12 _ (by rw [w, w, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
          (fun r hr => by rw [w, w, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; have := h2' r hr; omega)
          (by rw [w, w, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)
      have f0 := f 0 (by decide)
      rw [show (w 0 : Word) = 0#64 from rfl, BitVec.add_zero] at f0
      exact ⟨f0.trans h.1, (f 8 (by decide)).trans h.2.1, (f 16 (by decide)).trans h.2.2⟩
    have hrows_h2 : ∀ d < gd.pos.uLog + 4, ∀ z < 2 ^ d, Sr.UO.Guard.Grid.Row h2 gd.pos.uLog d z := by
      intro d hd z hz
      have hlim := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d + 1 ≤ gd.pos.uLog + 4)).trans (Sr.UO.Guard.Grid.width (by omega) (by omega)).1
      rw [pow_succ] at hlim
      exact (built.rows d hd z hz).keep (fun q _ hi => hlo q (by unfold stateAddr at hi; unfold VM_LO; omega)) (by omega)
    have hclear_h2 : ∀ k < 49152, h2.getMem (BitVec.ofNat 64 (0x9e0000 + 8 * k)) = 0 :=
      fun k hk => (hlo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)).trans (built.clear k hk)
    have hbuilt_h2 : Built h2 h2 gd.pos.uLog := ⟨hrows_h2, hclear_h2, rfl, fun _ _ => rfl⟩
    refine ⟨hpc2, (hregs2 .x2 (by decide) (by decide)).trans (built.sp.trans (hsp1.trans ready.stack)),
      hbuilt_h2.descriptors (by omega) (by omega),
      hbuilt_h2.tree (by omega) (by omega),
      fun d hd => ⟨(h_digs d hd).1, (hfr12 _ (by interval_cases d <;> decide)
        (by interval_cases d <;> decide) (by interval_cases d <;> decide)).trans (h_digs d hd).2⟩,
      fun k hk => by
        have hlt : k < fTips gd.pos.uLog := by
          have h1 : k < 8 * gd.pos.U := ready.length ▸ hk
          exact h1
        have hmax : fTips gd.pos.uLog ≤ 512 := by rcases u_mem with h | h | h <;> rw [h] <;> decide
        have ht := h_tops k hlt
        refine ⟨hnd _ (by omega) (by unfold UB; omega) (by simp [Sr.UO.Guard.Grid.writes]; omega) ht.1, ?_⟩
        rw [show 786432 + 64 * k + 32 = 786464 + 64 * k by omega]
        exact hnd _ (by omega) (by unfold UB; omega) (by simp [Sr.UO.Guard.Grid.writes]; omega) ht.2,
      ready.length,
      hnd _ (by decide) (by unfold UB; decide) (by simp [Sr.UO.Guard.Grid.writes]; decide) ready.guard,
      ready.size,
      fun k hk => hnd _ (by unfold slotA; omega) (by unfold slotA UB; omega) (by simp [Sr.UO.Guard.Grid.writes, slotA]; omega) (ready.edges k hk),
      hrows_h2, hclear_h2⟩
  obtain ⟨h3, st3, hfr3, ih3, wr3⟩ := walk_entry_frame signer_fits host_walk ih2 sr_h2
  have pack_h3 : Packet h3 gd w0 :=
    pack_h2.keep (fun k hk => hfr3 _ (by rw [bv_ofNat_toNat_of_lt (by unfold UB; omega)]; simp [UB]; omega))
      (signerParts.data_at signer_fits ih3.saved.inp.1).2.1
      (signerParts.table_at signer_fits ih3.saved.inp.1).2.1
      (signerParts.table_at signer_fits ih3.saved.inp.1).2.2.2
  have hrun := msUF_vm (E := E) signer_fits host_walk host_route host_search hret_even
    (twins_run_vm E guest_twins)
    (fun {u} hpc => by obtain ⟨v, st, hp, h5, _, hm⟩ := trampRetry_run hpc; exact ⟨v, st, hp, h5, hm⟩)
    (fun {u tgt} hp h5 hvm => SignVm.emu_enter_at hvmCode hp h5 hvm)
    ih3.saved.inp.2.2.2.vm wr3 (Nat.mod_lt _ (by decide)) pack_h3.fix pack_h3.count pack_h3.skip
  have hpre_steps := (st1.trans st2).trans st3
  have hpost : SimRun signIm h3 (after sk top x i gd c w2 w1 w0 a2 a1 a0 o) 373200100 fun u y cost =>
      cost.cycles + (c1 + k2 + 10) ≤ 335000000 ∧ match y with
        | .inr sig => Loop.Done signIm u (some sig)
        | .inl cache' =>
          if j + 1 > REJ_CAP then Loop.Done signIm u none
          else u.pc = 0x27b8 ∧ Loop.Live signerParts u sk msg top x (fuel + 1) i (j + 1) cache' := by
    rw [after]
    refine Mid.Sign.passBind hrun (m := 373200100) (m₂ := 3200000) ?_ (by decide)
    rintro h4 y c4 ⟨g4, hm4, bill, frame4, hy⟩
    have ig4 := ih3.keep signer_fits (t := g4)
      (fun z hz => frame4 z (by simp [searchWrites, twinWrites]; omega))
      (Mid.Sign.dig_frame frame4 (by intro a _ _ _; simp [searchWrites, twinWrites]; omega) ih3.digest)
    cases y with
    | none =>
      simp only [Option.map_none, askFts, pure_bind]
      obtain ⟨g7, st_rt, hp7, _, ig7⟩ := SignVmWalk.retry_run_safe signer_fits guest_retry ig4 hy
      obtain ⟨h7, k7, c7, hk7, hc7, st7, hm7⟩ := SignVm.emu_steps hvmCode st_rt hm4
      obtain ⟨u, k8, c8, hk8, hc8, st8, hout8⟩ :=
        resume_fail_to_host hm7 (by decide) hp7 cap ig7.saved ig7.pending
      refine (SimRun.of_steps_val _ (st7.trans st8)).conseq (by omega) ?_
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨by simp only [ExecCost.add]; omega, hout8⟩
    | some val =>
      obtain ⟨q, ans⟩ := val
      let ds := (HT0.checked (carry0 gd w0) ans).getD []
      obtain ⟨hp4, pair4, wd4, valid4⟩ := hy
      have lim := opening opening_bounds ig4 range ok wr3.size pair4 ds
      have hrr := SignVmWalk.reread_run_vm E guest_reread (g := o.2.1) (es := o.2.2) (ds := ds)
        hp4 ig4.digest pair4 h4 hm4
      simp only [Option.map_some]
      refine Mid.Sign.passBind hrr (m := 3200000) (m₂ := 3100000) ?_ (by decide)
      rintro h7 z c7 ⟨g7, hm7, hrr_c, hp7, rfl, mem7⟩
      change MemEqOutside againWrites g4 g7 at mem7
      have ig7 := ig4.keep signer_fits (fun z hz => mem7 z (by simp [againWrites]; omega))
        (Mid.Sign.dig_frame mem7 (by intro a _ _ _; simp [againWrites]; omega) ig4.digest)
      have hnode {n a} (lo : 0x2000 ≤ n) (hi : n + 16 < 0x3000) :
          NodeAt h3 (w n) a → NodeAt g7 (w n) a :=
        FtsSignP.node_frame (across frame4 mem7)
          (by omega) (by simp [searchWrites, twinWrites, againWrites]; omega)
      obtain ⟨g8, k8, b8, hk8, hb8, st8, done8⟩ :=
        close_run_guest ig7 hp7 (move_pair mem7 pair4)
          (hnode (by decide) (by decide) wr3.guard)
          (fun k hk => hnode (by unfold slotA; omega) (by unfold slotA; omega) (wr3.edges k hk))
          lim (digits_keep mem7 (by intro n _ _; simp [againWrites]; omega) wd4) valid4
      obtain ⟨h8, k9, c9, hk9, hc9, st9, hm9⟩ := SignVm.emu_steps hvmCode st8 hm7
      obtain ⟨u, k10, hk10, st10, done10⟩ := done_of_guest hm9 done8
      simp only [signTopM, Sparse.openM, pure_bind]
      refine (SimRun.of_steps_val _ (st9.trans st10)).conseq (by omega) ?_
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨by simp only [ExecCost.add]; omega, done10⟩
  refine (SimRun.steps_then hpre_steps hpost).conseq (by omega) ?_
  rintro u y c ⟨c', ⟨hcyc, hout⟩, _, rfl⟩ _
  exact ⟨by simp only [ExecCost.add]; omega, hout⟩
private theorem attempt_vm_cycles :
    SignVmAtt.rowChargeVm (fun l => SignVmTree.startsCyclesVm (Loop.Winner.layer l)) 2 +
    (SignVmAtt.rowChargeVm (fun l => SignVmTree.startsCyclesVm (Loop.Winner.layer l)) 1 +
    (SignVmAtt.rowChargeVm (fun l => SignVmTree.startsCyclesVm (Loop.Winner.layer l)) 0 +
    (30 * 43 + ((150 + SignVmFts.rKVm SignVmPrep.rowKVm 15 + ORACLE_QUERY_RISCV_CYCLES * 858175) + 335000000)))) +
    (96 + 3 + 40 + 30 * (292 + 322 + 10)) ≤ 95 + TRY_CAP_VM := by
  decide +kernel
private theorem attempt_vm_steps :
    (74 + 3 + 40 + 30 * (292 + 322 + 10)) +
    (SignVmAtt.rowStepsVm (fun l => SignVmTree.startsStepsVm (Loop.Winner.layer l)) 2 +
    (SignVmAtt.rowStepsVm (fun l => SignVmTree.startsStepsVm (Loop.Winner.layer l)) 1 +
    (SignVmAtt.rowStepsVm (fun l => SignVmTree.startsStepsVm (Loop.Winner.layer l)) 0 +
    (30 * 28 + (120 + SignVmFts.rKVm SignVmPrep.rowKVm 15 + 30) + 380000000)))) ≤ 95 + TRY_CAP_VM := by
  decide +kernel
private theorem attempt_vm_steps_le {k_ad k3 kf ks k4 : Nat}
    (h1 : k_ad ≤ 74) (h2 : k3 ≤ 40) (h3 : kf ≤ 292) (h4 : ks ≤ 322) (h5 : k4 ≤ 30 * (kf + ks + 10)) :
    k_ad + 3 + k3 + k4 +
      (SignVmAtt.rowStepsVm (fun l => SignVmTree.startsStepsVm (Loop.Winner.layer l)) 2 +
      (SignVmAtt.rowStepsVm (fun l => SignVmTree.startsStepsVm (Loop.Winner.layer l)) 1 +
      (SignVmAtt.rowStepsVm (fun l => SignVmTree.startsStepsVm (Loop.Winner.layer l)) 0 +
      (30 * 28 + (120 + SignVmFts.rKVm SignVmPrep.rowKVm 15 + 30) + 380000000)))) ≤ 95 + TRY_CAP_VM :=
  le_trans (Nat.add_le_add_right (by omega : k_ad + 3 + k3 + k4 ≤ 74 + 3 + 40 + 30 * (292 + 322 + 10)) _) attempt_vm_steps
private theorem attempt_vm_cycles_le {c_ad k3 kf ks c4 cr2 cr1 cr0 c8 cf ca : Nat}
    (h1 : c_ad ≤ 96) (h2 : k3 ≤ 40) (h3 : kf ≤ 292) (h4 : ks ≤ 322) (h5 : c4 ≤ 30 * (kf + ks + 10))
    (h6 : cr2 ≤ SignVmAtt.rowChargeVm (fun l => SignVmTree.startsCyclesVm (Loop.Winner.layer l)) 2)
    (h7 : cr1 ≤ SignVmAtt.rowChargeVm (fun l => SignVmTree.startsCyclesVm (Loop.Winner.layer l)) 1)
    (h8 : cr0 ≤ SignVmAtt.rowChargeVm (fun l => SignVmTree.startsCyclesVm (Loop.Winner.layer l)) 0)
    (h9 : c8 ≤ 30 * 43)
    (h10 : cf ≤ 150 + SignVmFts.rKVm SignVmPrep.rowKVm 15 + ORACLE_QUERY_RISCV_CYCLES * 858175)
    (h11 : ca ≤ 335000000) :
    cr2 + (cr1 + (cr0 + (c8 + (cf + ca)))) + (c_ad + 3 + k3 + c4) ≤ 95 + TRY_CAP_VM :=
  le_trans
    (Nat.add_le_add
      (Nat.add_le_add h6 (Nat.add_le_add h7 (Nat.add_le_add h8 (Nat.add_le_add h9 (Nat.add_le_add h10 h11)))))
      (by omega : c_ad + 3 + k3 + c4 ≤ 96 + 3 + 40 + 30 * (292 + 322 + 10)))
    attempt_vm_cycles
private theorem pairedAttempt_unfold (sk : SecretKey) (top : Scheme.Top) (x : BitVec 256) (i : Nat)
    (gd : PairedVerify.Item) (cache : PrefixCache) :
    pairedAttempt searchP (againU fullUP) (skSeedOf sk) top (saltAt (saltSeed x) i) gd cache =
      if cache.failed gd.pos = true then pure (.inl cache)
      else pairedTreeS (againU fullUP) (skSeedOf sk) gd.pos 2 (sibling gd.pos 3 top.pair) cache >>= fun
        | none => pure (.inl (cache.mark gd.pos 3))
        | some (w2, a2, c2) => pairedTreeS (againU fullUP) (skSeedOf sk) gd.pos 1 (sibling gd.pos 2 w2.pair) c2 >>= fun
          | none => pure (.inl (c2.mark gd.pos 2))
          | some (w1, a1, c1) => pairedTreeS (againU fullUP) (skSeedOf sk) gd.pos 0 (sibling gd.pos 1 w1.pair) c1 >>= fun
            | none => pure (.inl (c1.mark gd.pos 1))
            | some (w0, a0, c0) => Loop.Row.last sk top x i gd c0 w2 w1 w0 a2 a1 a0 := by
  unfold pairedAttempt
  dsimp only
  split_ifs with h
  · rfl
  · refine bind_congr fun y2 => ?_; rcases y2 with _ | ⟨w2, a2, c2⟩; · rfl
    refine bind_congr fun y1 => ?_; rcases y1 with _ | ⟨w1, a1, c1⟩; · rfl
    refine bind_congr fun y0 => ?_; rcases y0 with _ | ⟨w0, a0, c0⟩; · rfl
    rfl
attribute [local irreducible] SignVmAtt.rowStepsVm SignVmAtt.rowChargeVm SignVmFts.rKVm
  ShrincsGolfCandidate.S2769.PairedVerify.signRounds
private theorem attempt_vm : AttemptVm := by
  intro sk msg top x fuel i j cache s t ans gd range read ok ban
  have hstarts : SignVmAtt.StartsLowerVm E signerParts
      (fun l => SignVmTree.startsStepsVm (Loop.Winner.layer l))
      (fun l => SignVmTree.startsCyclesVm (Loop.Winner.layer l)) :=
    SignVmTree.starts_lower_vm E hret_even signer_fits (fun l => drivers_placed.1 (Loop.Winner.layer l))
  have hprep : SignVmFts.RowRunVm E SignVmPrep.rowKVm :=
    SignVmPrep.prepare_run_vm E guest_prepare (by decide) (by decide) (by decide)
      hret_even (signerParts.codeAt_sEmit signer_fits)
  obtain ⟨k_ad, c_ad, h1, hk_ad, hc_ad, st_ad, hp1, lv1, hout1, hdec1, _, _, hx12, hx13⟩ :=
    Loop.Gate.admittedVm signer_fits host_gate read ok ban
  obtain ⟨h2, st_tf, hp2, hx5_2, hregs2, hmem2⟩ := trampFields_run hp1
  obtain ⟨h3, k3, hk3, st3, g0, hm0, gpc0, gregs0, gmem0⟩ :=
    SignVm.emu_enter_at hvmCode hp2 hx5_2 (lv1.inp.2.2.2.vm.of_mem_eq hmem2)
  have hmem_g0 (a : Word) : g0.getMem a = h1.getMem a := (gmem0 a).trans (hmem2 a)
  have hreg_g0 (r : Reg) (h0 : r ≠ .x0) (h1r : r ≠ .x1) (h5 : r ≠ .x5) : g0.getReg r = h1.getReg r :=
    (gregs0 r h0 h1r).trans (hregs2 r h0 h1r h5)
  have lv_g0' : Loop.Live signerParts g0 sk msg top x (fuel + 1) i j cache :=
    ⟨⟨fun k hk => (hmem_g0 _).trans (lv1.inp.1 k hk),
      fun k hk => (hmem_g0 _).trans (lv1.inp.2.1 k hk),
      fun k hk => (hmem_g0 _).trans (lv1.inp.2.2.1 k hk),
      lv1.inp.2.2.2.of_mem_eq hmem_g0⟩,
     Release.pair (a := 0x20000) (b := 0x20000) (s := h1) (by decide) (fun _ _ => hmem_g0 _) lv1.heap,
     lv1.saves.keep (fun q _ _ => hmem_g0 q),
     Loop.same_bans hmem_g0 lv1.bans,
     fun lf hlf => (hmem_g0 _).trans (lv1.carries lf hlf),
     ⟨fun k hk => (hmem_g0 _).trans (lv1.suffixAt.1 k hk), (hmem_g0 _).trans lv1.suffixAt.2⟩,
     by unfold StrideRun.Holds
        rw [hreg_g0 .x8 (by decide) (by decide) (by decide), hreg_g0 .x9 (by decide) (by decide) (by decide),
            hreg_g0 .x18 (by decide) (by decide) (by decide), hreg_g0 .x19 (by decide) (by decide) (by decide)]
        exact lv1.salt,
     (hreg_g0 .x2 (by decide) (by decide) (by decide)).trans lv1.stack,
     (hreg_g0 .x20 (by decide) (by decide) (by decide)).trans lv1.remaining,
     (hreg_g0 .x21 (by decide) (by decide) (by decide)).trans lv1.rejected,
     (hreg_g0 .x22 (by decide) (by decide) (by decide)).trans lv1.base,
     (hreg_g0 .x23 (by decide) (by decide) (by decide)).trans lv1.upper,
     (hreg_g0 .x24 (by decide) (by decide) (by decide)).trans lv1.lower,
     (hreg_g0 .x25 (by decide) (by decide) (by decide)).trans lv1.short,
     (hreg_g0 .x26 (by decide) (by decide) (by decide)).trans lv1.table⟩
  obtain ⟨kf, cf, g1, hkf, hcf, sf1, hp_g1, lv_g1, dig1⟩ :=
    SignVmAtt.fields_run_safe signer_fits rfl guest_unpack att_linked.1 gpc0 lv_g0'
      (fun k hk => (hmem_g0 _).trans (hout1 k hk)) hdec1
      ((hreg_g0 .x12 (by decide) (by decide) (by decide)).trans hx12)
      ((hreg_g0 .x13 (by decide) (by decide) (by decide)).trans hx13)
  obtain ⟨g2, ks, hks, sf2, rg2, mg2, hp_g2⟩ :=
    SignVmAtt.short_route_safe att_linked.2.1 hp_g1 lv_g1 dig1
  have lv_g2 : Loop.Live signerParts g2 sk msg top x (fuel + 1) i j cache :=
    lv_g1.keep signer_fits rg2 (fun q _ => mg2 q)
      ⟨fun k hk => (mg2 _).trans (lv_g1.suffixAt.1 k hk), (mg2 _).trans lv_g1.suffixAt.2⟩
  have dig2 : Mid.DigMem g2 gd := Loop.Winner.digest_keep dig1 (fun q _ _ => mg2 q)
  have hpre_ad := (st_ad.trans st_tf).trans st3
  have hcap : j ≤ 25 := read.cap
  by_cases hfail_c : cache.failed gd.pos = true
  · rw [pairedAttempt_unfold, if_pos hfail_c]
    rw [if_pos hfail_c] at hp_g2
    obtain ⟨g3, kst, hkst, sf3, hout3⟩ := SignVmAtt.short_stale_safe att_linked.2.1 hp_g2 read.cap lv_g2
    obtain ⟨h4, k4, c4, hk4, hc4, st4, hm4⟩ := SignVm.emu_steps hvmCode ((sf1.trans sf2).trans sf3) hm0
    by_cases hex : j + 1 > REJ_CAP
    · rw [if_pos hex] at hout3
      obtain ⟨he, k5, hk5, st5, hd5⟩ := done_of_guest hm4 hout3
      refine (SimRun.of_steps_val _ ((hpre_ad.trans st4).trans st5)).conseq (by unfold TRY_CAP_VM; omega) ?_
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨by simp only [ExecCost.add]; unfold TRY_CAP_VM; omega, by dsimp only; rw [if_pos hex]; exact hd5⟩
    · rw [if_neg hex] at hout3
      obtain ⟨h_nat, k5, hk5, st5, hp5, _, hr5, hm5, hsav5⟩ := E.exit (hout3.1 ▸ guest_retLoop) hm4
      refine (SimRun.of_steps_val _ ((hpre_ad.trans st4).trans st5)).conseq (by unfold TRY_CAP_VM; omega) ?_
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨by simp only [ExecCost.add]; unfold TRY_CAP_VM; omega, by dsimp only; rw [if_neg hex]; exact ⟨hp5, live_of_safe hout3.2 hsav5 hr5 hm5⟩⟩
  · rw [if_neg hfail_c] at hp_g2
    obtain ⟨g3, sf3, hp_g3, sv3, bans3, dig3, _⟩ :=
      SignVmAtt.resume_begin_safe signer_fits att_linked.2.2 hp_g2 lv_g2 dig2
    obtain ⟨h4, k4, c4, hk4, hc4, st4, hm4⟩ := SignVm.emu_steps hvmCode ((sf1.trans sf2).trans sf3) hm0
    have hpend3 : Loop.Resume.Pending g3 j cache := Loop.Resume.Pending.start bans3 read.cap
    have hready2 : Loop.Store.Ready g3 j 2 cache :=
      ⟨hpend3, fun k hk => (bans3.win k (by omega)).1⟩
    have hrow2 := SignVmAtt.row_run_vm E hret_even hstarts signer_fits (row_linked.1 2) read.cap
      hp_g3 (n := 0) (by decide) (fun h => absurd rfl h) sv3.heap sv3 dig3 hready2 h4 hm4
    have hstep_all := hpre_ad.trans st4
    let S2 := SignVmAtt.rowStepsVm (fun l => SignVmTree.startsStepsVm (Loop.Winner.layer l)) 2
    let S1 := SignVmAtt.rowStepsVm (fun l => SignVmTree.startsStepsVm (Loop.Winner.layer l)) 1
    let S0 := SignVmAtt.rowStepsVm (fun l => SignVmTree.startsStepsVm (Loop.Winner.layer l)) 0
    let St := 30 * 28 + (120 + SignVmFts.rKVm SignVmPrep.rowKVm 15 + 30) + 380000000
    have hrows_all : SimRun signIm h4
        (pairedAttempt searchP (againU fullUP) (skSeedOf sk) top (saltAt (saltSeed x) i) gd cache)
        (S2 + (S1 + (S0 + St)))
        (fun u y c => c.cycles + (c_ad + 3 + k3 + c4) ≤ 95 + TRY_CAP_VM ∧ match y with
          | .inr sig => Loop.Done signIm u (some sig)
          | .inl cache' =>
            if j + 1 > REJ_CAP then Loop.Done signIm u none
            else u.pc = 0x27b8 ∧ Loop.Live signerParts u sk msg top x (fuel + 1) i (j + 1) cache') := by
      rw [pairedAttempt_unfold, if_neg hfail_c]
      refine Mid.Sign.passBind hrow2 (m := S2 + (S1 + (S0 + St))) (m₂ := S1 + (S0 + St)) ?_ le_rfl
      rintro h5 y2 c_r2 ⟨g_r2, hm_r2, dr2⟩
      cases y2 with
      | none =>
        obtain ⟨hp_r2, pend_r2⟩ := dr2.out
        obtain ⟨u, ku, cu, hku, hcu, stu, hout⟩ :=
          resume_fail_to_host hm_r2 (by decide) hp_r2 read.cap dr2.checkpoint pend_r2
        have hku_le : ku ≤ S1 + (S0 + St) :=
          le_trans hku (Nat.le_add_left_of_le (Nat.le_add_left_of_le (Nat.le_add_left_of_le (by decide))))
        refine (SimRun.of_steps_val _ stu).conseq hku_le ?_
        rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
        have hcy := attempt_vm_cycles_le hc_ad hk3 hkf hks hc4 dr2.cycles (Nat.zero_le _) (Nat.zero_le _)
          (Nat.zero_le _) (Nat.zero_le _) (le_trans hcu (by decide))
        exact ⟨by simp only [ExecCost.add]; omega, hout⟩
      | some z2 =>
        obtain ⟨w2, a2, c2⟩ := z2
        obtain ⟨hp_r2, pend_r2, hwins2, hrec2, htr2⟩ := dr2.out
        obtain ⟨k2, hk2, hx20_2, hwin2⟩ := hrec2
        have held2 : Held 2 gd w2 a2 g_r2 (g_r2.getReg .x20) := ⟨⟨k2, hk2, hx20_2, hwin2⟩, htr2, dr2.valid _ _ _ rfl⟩
        have hready1 : Loop.Store.Ready g_r2 j 1 c2 := ⟨pend_r2, fun l hl => hwins2 l (by omega)⟩
        have hrow1 := SignVmAtt.row_run_vm E hret_even hstarts signer_fits (row_linked.1 1) read.cap
          hp_r2 hk2 (fun _ => hx20_2) hwin2.pair dr2.checkpoint dr2.digest hready1 h5 hm_r2
        refine Mid.Sign.passBind hrow1 (m := S1 + (S0 + St)) (m₂ := S0 + St) ?_ le_rfl
        rintro h6 y1 c_r1 ⟨g_r1, hm_r1, dr1⟩
        cases y1 with
        | none =>
          obtain ⟨hp_r1, pend_r1⟩ := dr1.out
          obtain ⟨u, ku, cu, hku, hcu, stu, hout⟩ :=
            resume_fail_to_host hm_r1 (by decide) hp_r1 read.cap dr1.checkpoint pend_r1
          have hku_le : ku ≤ S0 + St :=
            le_trans hku (Nat.le_add_left_of_le (Nat.le_add_left_of_le (by decide)))
          refine (SimRun.of_steps_val _ stu).conseq hku_le ?_
          rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
          have hcy := attempt_vm_cycles_le hc_ad hk3 hkf hks hc4 dr2.cycles dr1.cycles (Nat.zero_le _)
            (Nat.zero_le _) (Nat.zero_le _) (le_trans hcu (by decide))
          exact ⟨by simp only [ExecCost.add]; omega, hout⟩
        | some z1 =>
          obtain ⟨w1, a1, c1⟩ := z1
          obtain ⟨hp_r1, pend_r1, hwins1, hrec1, htr1⟩ := dr1.out
          obtain ⟨k1, hk1, hx20_1, hwin1⟩ := hrec1
          have held2' : Held 2 gd w2 a2 g_r1 (g_r1.getMem (Loop.Carry.slot 2)) := by
            rw [show Loop.Carry.slot 2 = Loop.Carry.slot (Loop.Row.parent 1) from rfl, dr1.slot]
            have h1_lt : (Retry.wins (1 : Fin 3).val c2.wins).length < 26 := by
              have : (Retry.wins (1 : Fin 3).val c2.wins).length ≤ j := hwins2 1 (by decide)
              omega
            exact doneVm_upper dr1 (by decide) h1_lt held2
          have held1 : Held 1 gd w1 a1 g_r1 (g_r1.getReg .x20) := ⟨⟨k1, hk1, hx20_1, hwin1⟩, htr1, dr1.valid _ _ _ rfl⟩
          have hready0 : Loop.Store.Ready g_r1 j 0 c1 := ⟨pend_r1, fun l hl => hwins1 l (by omega)⟩
          have hrow0 := SignVmAtt.row_run_vm E hret_even hstarts signer_fits (row_linked.1 0) read.cap
            hp_r1 hk1 (fun _ => hx20_1) hwin1.pair dr1.checkpoint dr1.digest hready0 h6 hm_r1
          refine Mid.Sign.passBind hrow0 (m := S0 + St) (m₂ := St) ?_ le_rfl
          rintro h7 y0 c_r0 ⟨g_r0, hm_r0, dr0⟩
          cases y0 with
          | none =>
            obtain ⟨hp_r0, pend_r0⟩ := dr0.out
            obtain ⟨u, ku, cu, hku, hcu, stu, hout⟩ :=
              resume_fail_to_host hm_r0 (by decide) hp_r0 read.cap dr0.checkpoint pend_r0
            have hku_le : ku ≤ St := le_trans hku (Nat.le_add_left_of_le (by decide))
            refine (SimRun.of_steps_val _ stu).conseq hku_le ?_
            rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
            have hcy := attempt_vm_cycles_le hc_ad hk3 hkf hks hc4 dr2.cycles dr1.cycles dr0.cycles
              (Nat.zero_le _) (Nat.zero_le _) (le_trans hcu (by decide))
            exact ⟨by simp only [ExecCost.add]; omega, hout⟩
          | some z0 =>
            obtain ⟨w0, a0, c0⟩ := z0
            obtain ⟨hp_r0, pend_r0, hwins0, hrec0, htr0⟩ := dr0.out
            obtain ⟨k0, hk0, hx20_0, hwin0⟩ := hrec0
            have hn0 : (Retry.wins (0 : Fin 3).val c1.wins).length < 26 := by
              have : (Retry.wins (0 : Fin 3).val c1.wins).length ≤ j := hwins1 0 (by decide)
              omega
            have held2'' : Held 2 gd w2 a2 g_r0 (g_r0.getMem (Loop.Carry.slot 2)) := by
              rw [doneVm_slot_keep dr0 hn0]
              exact doneVm_upper dr0 (by decide) hn0 held2'
            have held1' : Held 1 gd w1 a1 g_r0 (g_r0.getMem (Loop.Carry.slot 1)) := by
              rw [show Loop.Carry.slot 1 = Loop.Carry.slot (Loop.Row.parent 0) from rfl, dr0.slot]
              exact doneVm_upper dr0 (by decide) hn0 held1
            have held0 : Held 0 gd w0 a0 g_r0 (g_r0.getReg .x20) := ⟨⟨k0, hk0, hx20_0, hwin0⟩, htr0, dr0.valid _ _ _ rfl⟩
            obtain ⟨g_c0, st_c0, hp_c0, hcar0, hslot0, hmc0⟩ :=
              SignVmAtt.carry_run_safe row_linked.2 hp_r0 hk0 (fun _ => hx20_0) hwin0.pair dr0.digest
            obtain ⟨h8, k8, c8, hk8, hc8, st8, hm8⟩ := SignVm.emu_steps hvmCode st_c0 hm_r0
            have hkeep_c0 (q : Word) (h1' : q ≠ 0x1a038) (h2' : q ≠ Loop.Carry.slot 0) :
                g_c0.getMem q = g_r0.getMem q := hmc0 q h1' h2'
            have hinp_c0 : Loop.Row.Input signerParts gd sk msg top x (fuel + 1) i j c0 w2 w1 w0 a2 a1 a0 g_c0 :=
              ⟨hp_c0,
               dr0.checkpoint.keep signer_fits (fun q hq => hkeep_c0 q
                 (by rintro rfl; exact absurd hq (by decide))
                 (by rintro rfl; exact absurd hq (by decide))),
               ⟨pend_r0.prefixAt.keep (fun a ha => hkeep_c0 _
                 (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; change a = 0x1a038 at this; omega)
                 (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; change a = (Loop.Carry.slot 0).toNat at this; rw [show (Loop.Carry.slot 0).toNat = 0x1a048 from by decide] at this; omega)),
                pend_r0.one, pend_r0.zero⟩,
               Loop.Winner.digest_keep dr0.digest (fun q lo hi => hkeep_c0 q
                 (by rintro rfl; exact absurd hi (by decide))
                 (by rintro rfl; exact absurd hi (by decide))),
               by rw [hkeep_c0 _ (by decide) (by decide)]; exact held2''.final hkeep_c0,
               by rw [hkeep_c0 _ (by decide) (by decide)]; exact held1'.final hkeep_c0,
               by rw [hslot0]; exact held0.final hkeep_c0,
               hcar0⟩
            have hsd : SkSeedInMem g_c0 (skSeedOf sk) :=
              ⟨(hinp_c0.saved.inp.2.1 2 (by decide)).trans (seed_lo sk),
               (hinp_c0.saved.inp.2.1 3 (by decide)).trans (seed_hi sk)⟩
            have hro_bm : Mid.BookMem g_c0 :=
              ⟨(signerParts.data_at signer_fits hinp_c0.saved.inp.1).2.1,
               (signerParts.table_at signer_fits hinp_c0.saved.inp.1).1⟩
            have hfts := SignVmFts.rounds_run_vm E guest_controller (by decide) (by decide) (by decide)
              host_ownerNative hprep hinp_c0.pc hro_bm hinp_c0.digest hsd h8 hm8
            have hfts_inv := SimRun.inv hfts (owner_range (skSeedOf sk) gd)
            dsimp only
            rw [Loop.Row.last_eq]
            have hfts_after : SimRun signIm h8
                (PairedVerify.signRounds (skSeedOf sk) gd ROUNDS [] >>= after sk top x i gd c0 w2 w1 w0 a2 a1 a0)
                (120 + SignVmFts.rKVm SignVmPrep.rowKVm 15 + 30 + 380000000)
                (fun u y c_fa => (c_r2.add (c_r1.add (c_r0.add (ExecCost.mk k8 c8 0 0 |>.add c_fa)))).cycles + (c_ad + 3 + k3 + c4) ≤ 95 + TRY_CAP_VM ∧ match y with
                  | .inr sig => Loop.Done signIm u (some sig)
                  | .inl cache' =>
                    if j + 1 > REJ_CAP then Loop.Done signIm u none
                    else u.pc = 0x27b8 ∧ Loop.Live signerParts u sk msg top x (fuel + 1) i (j + 1) cache') := by
              refine Mid.Sign.passBind hfts_inv (m := 120 + SignVmFts.rKVm SignVmPrep.rowKVm 15 + 30 + 380000000) (m₂ := 380000000) ?_ le_rfl
              rintro h9 o c_f ⟨⟨g_f, hm_f, hrdy, _, hcy_f⟩, hok_o⟩
              have hret_f := Loop.Row.retain signer_fits hinp_c0 hrdy
              refine (finish_attempt_host range read.cap hok_o hm_f hret_f hrdy).conseq le_rfl ?_
              rintro u y c_a ⟨hcy_a, hout_a⟩ _
              have hcy := attempt_vm_cycles_le hc_ad hk3 hkf hks hc4 dr2.cycles dr1.cycles dr0.cycles
                (le_trans hc8 (by decide)) hcy_f hcy_a
              exact ⟨by simp only [ExecCost.add]; omega, hout_a⟩
            refine (SimRun.steps_then st8 hfts_after).conseq (by
              change k8 + ((120 + SignVmFts.rKVm SignVmPrep.rowKVm 15 + 30) + 380000000) ≤
                (30 * 28 + (120 + SignVmFts.rKVm SignVmPrep.rowKVm 15 + 30)) + 380000000
              rw [Nat.add_assoc (30 * 28)]
              exact Nat.add_le_add_right hk8 _) ?_
            rintro u y c ⟨c', ⟨hcyc, hout⟩, _, rfl⟩ _
            exact ⟨by simp only [ExecCost.add] at hcyc ⊢; omega, hout⟩
    refine (SimRun.steps_then hstep_all hrows_all).conseq (attempt_vm_steps_le hk_ad hk3 hkf hks hk4) ?_
    rintro u y c ⟨c', ⟨hcyc, hout⟩, _, rfl⟩ _
    exact ⟨by simp only [ExecCost.add]; omega, hout⟩
private theorem top_driver_vm :
    Sr.UO.Retry.Lower.DriverVm signIm SignVm.VmState 0xfa0000#64 0x17fc#64 := by
  intro u ys m n l r shape stack hsaved
  obtain ⟨hsel_inst, hsel_jmp⟩ := Sr.TopE.Select.install guest_select (by decide) (by decide) (by decide)
  have hruns : Sr.TopE.Select.Runs E 0x3488 0x39cc 0xfa0000#64 :=
    Sr.TopE.Select.Fallback.signer_runs (E := E) (sp := 0xfa0000#64) host_link.lower.search.sort hret_mod2 guest_signerTail
  have hch : Sr.TopE.Select.Children E 0x3488#64 0xfa0000#64 :=
    Sr.TopE.Select.Runs.children hruns fun w hpc =>
      ⟨1, by simpa [show (14248#64 : Word) + signExtend21 0x224#21 = 0x39cc#64 by decide] using
        SignVmAtt.safe_jump hsel_jmp 0x224#21 rfl hpc, le_rfl⟩
  have henter : ∀ a : MachineState, a.pc = 0x17fc#64 → E.Saved a →
      ∃ a' k, k ≤ 10 ∧ Steps signIm a k k a' ∧ a'.pc = SignVm.PC_VM_ENTER_AT ∧ a'.getReg .x5 = 0x3488#64 ∧
        (∀ r : Reg, r ≠ .x0 → r ≠ .x1 → r ≠ .x5 → a'.getReg r = a.getReg r) ∧
        (∀ p, a'.getMem p = a.getMem p) ∧ E.Saved a' := by
    intro a hpc hsav
    obtain ⟨a', st, hp', h5', hr', hm'⟩ := signerParts.trampSelect_run signer_fits hpc
    exact ⟨a', 3, by decide, st, hp', h5', hr', hm', hsav.of_mem_eq hm'⟩
  exact Sr.TopE.Select.continuation_host E host_link.lower.search.sort hret_mod2 hsel_inst hch henter shape stack hsaved
private theorem wave2b_total_cycles :
    Starts.Parts.preCyclesVm +
    ((40 + (SignVmTree.startsCyclesVm 3 + 52) + 62887040 + Sr.UO.Retry.Lower.vmLists3) +
    ((1 + 3 + 40 + 30 * (1 + 32813 + 20)) +
    ((23 + 30 * 46 + ORACLE_QUERY_RISCV_CYCLES) +
    (30 * (1271 + 9) + 52 + budgetVm M_FTS 0)))) + 1 ≤ Signer.cycleBound := by
  decide +kernel
private theorem wave2b_cycles_le {y0 ctr krel cp cs cl kx clp : Nat}
    (h0 : y0 ≤ Starts.Parts.preCyclesVm)
    (h1 : ctr ≤ 40 + (SignVmTree.startsCyclesVm 3 + 52) + 62887040 + Sr.UO.Retry.Lower.vmLists3)
    (h2 : krel ≤ 40) (h3 : cp ≤ 30 * (1 + 32813 + 20))
    (h4 : cs ≤ 23 + 30 * 46 + ORACLE_QUERY_RISCV_CYCLES)
    (h5 : cl ≤ 30 * (1271 + 9)) (h6 : kx ≤ 52) (h7 : clp ≤ budgetVm M_FTS 0) :
    y0 + (ctr + (1 + 3 + krel + cp + (cs + (cl + kx + clp)))) + 1 ≤ Signer.cycleBound :=
  le_trans
    (Nat.add_le_add_right
      (Nat.add_le_add h0
        (Nat.add_le_add h1
          (Nat.add_le_add (by omega : 1 + 3 + krel + cp ≤ 1 + 3 + 40 + 30 * (1 + 32813 + 20))
            (Nat.add_le_add h4 (Nat.add_le_add (Nat.add_le_add h5 h6) h7)))))
      1)
    wave2b_total_cycles
private abbrev wave2bSteps : Nat :=
  Starts.Parts.preStepsVm + ((40 + (SignVmTree.startsStepsVm 3 + 52) + (12585545 + 3) + Sr.UO.Retry.Lower.vmLists3) +
    (1 + 3 + 40 + 30 * (1 + 32813 + 20 + 1271 + 9) + (23 + 30 * 46) + 52 + budgetVm M_FTS 0))
private theorem wave2b_total_steps : wave2bSteps + 1 ≤ CYCLE_LIMIT := by
  decide +kernel
private theorem vmState_of_preservesVM {h h' : MachineState}
    (hs : SignVm.VmState h) (hp : PreservesVM h h') : SignVm.VmState h' := by
  refine ⟨fun idx hi => ?_, (hp SignVm.VM_REGS (by decide) (by decide)).trans hs.2⟩
  have hlt : idx < SignVm.N_UOPS := by rw [SignVm.signUops64_len] at hi; exact hi
  exact (hp _ (by simp only [SignVm.VM_UOPS, SignVm.N_UOPS, VM_LO, BitVec.toNat_add, BitVec.toNat_ofNat] at hlt ⊢; omega)
    (by simp only [SignVm.VM_UOPS, SignVm.N_UOPS, VM_HI, BitVec.toNat_add, BitVec.toNat_ofNat] at hlt ⊢; omega)).trans (hs.1 idx hi)
private theorem stop_jump {s : MachineState} (hp : s.pc = 0x3484#64) :
    Steps signIm s 1 1 (s.setPC 0x1808#64) := by
  have hf : fetch signIm s = some (.base (.JAL .x0 0x1fe384#21)) :=
    (CodeAt.fetch_at host_routed.2.1 0 signerParts.stop rfl s (hp.trans (BitVec.add_zero _).symm)).trans rfl
  have hpc_eq : (0x3484#64 : Word) + signExtend21 0x1fe384#21 = 0x1808#64 := by decide
  have hs : ordinaryStep s (.base (.JAL .x0 0x1fe384#21)) = some (s.setPC 0x1808#64) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hp, hpc_eq]
    rfl
  exact Steps.step hf hs (Steps.refl _)
private theorem pairedIdeal_eq (sk : SecretKey) (msg : Message) :
    Bud.pairedIdeal searchP (Bud.againU fullUP) sk msg =
      Sparse.treeM searchP (skSeedOf sk) >>= Signer.signRest sk msg := by
  unfold Bud.pairedIdeal Bud.pairedFuel Signer.signRest
  rfl
theorem sign_ok_vm {imgs : Program → Image} (image : imgs .sign = signIm) :
    Signer.Simulation imgs := by
  intro sk msg
  let sub := Top.sub69 layout69 imgs
  obtain ⟨a0, m0, y0, st0, hm0, hy0, ha0_pc, ha0_x5, ha0_x3, ha0_sp, ha0_x18, ha0_inp, _⟩ :=
    signerParts.boot_and_gen_vm signer_fits (sub := sub) rfl image sk msg
  obtain ⟨h1, k1, hk1, st1, g0, hm0_g, g0_pc, g0_regs, g0_mem⟩ :=
    SignVm.emu_enter_at hvmCode ha0_pc ha0_x5 ha0_inp.2.2.2.vm
  have g0_inp : signerParts.Inputs g0 sk msg :=
    ⟨fun k hk => (g0_mem _).trans (ha0_inp.1 k hk),
     fun k hk => (g0_mem _).trans (ha0_inp.2.1 k hk),
     fun k hk => (g0_mem _).trans (ha0_inp.2.2.1 k hk),
     ha0_inp.2.2.2.of_mem_eq g0_mem⟩
  have hro_hi : VM_HI ≤ dataBase signerParts.runtime := by rw [signerParts.base_addr signer_fits]; decide
  obtain ⟨hntt0, hro0, hbk0⟩ := signerParts.data_at signer_fits g0_inp.1
  have hscat_raw := SignVmTree.top_scatter_vm E hret_even (drivers_placed.1 3) drivers_placed.2.2
    (signerParts.layout signer_fits).1 hro_hi hntt0 hro0 (hbk0 3) g0_pc
    ((g0_regs .x3 (by decide) (by decide)).trans ha0_x3)
    ((g0_regs .x18 (by decide) (by decide)).trans ha0_x18)
    (skSeedOf sk)
    ((g0_inp.2.1 2 (by decide)).trans (seed_lo sk))
    ((g0_inp.2.1 3 (by decide)).trans (seed_hi sk)) h1 hm0_g
  have hscat : Sr.UO.Retry.Lower.ScatterVm signIm SignVm.VmState a0 (skSeedOf sk)
      (40 + (SignVmTree.startsStepsVm 3 + 52)) (40 + (SignVmTree.startsCyclesVm 3 + 52)) := by
    refine (SimRun.steps_then st1 hscat_raw).conseq (by omega) ?_
    rintro a co c ⟨c', ⟨hpc, hsp, hfr, hst, hro, hbk, hsav, hcy, hbl⟩, _, rfl⟩ _
    exact ⟨hpc, hsp.trans (g0_regs .x2 (by decide) (by decide)),
      fun q hq => (hfr q hq).trans (g0_mem q),
      hst, hro, hbk, hsav, by simp only [ExecCost.add]; omega,
      by simp only [ExecCost.add]; have h166 : TreeField.prfCalls 3 = 166 := by decide
         omega⟩
  have htree := Sr.UO.Retry.Lower.tree_run_vm vmState_of_preservesVM host_link.lower host_link.route
    (d := 0x1fe37c#21) rfl hscat
    (by rw [ha0_sp, show (0x3480#64 : Word) + signExtend21 0x1fe37c#21 = 0x17fc#64 by decide]; exact top_driver_vm)
  obtain ⟨hgate, hrel1⟩ := split_code release_strip_linked.1
  obtain ⟨hfail, hsaved⟩ := split_code hrel1
  obtain ⟨hpacket, hask_samp⟩ := split_code release_strip_linked.2.1
  have hsim_all : SimRun signIm (initialState sub .sign (sk, msg))
      (Bud.pairedIdeal searchP (Bud.againU fullUP) sk msg)
      wave2bSteps
      (fun u o c => Loop.Done signIm u o ∧ c.cycles + 1 ≤ Signer.cycleBound) := by
    rw [pairedIdeal_eq]
    have htree_rest : SimRun signIm a0
        (Sparse.treeM searchP (skSeedOf sk) >>= Signer.signRest sk msg)
        ((40 + (SignVmTree.startsStepsVm 3 + 52) + (12585545 + 3) + Sr.UO.Retry.Lower.vmLists3) +
          (1 + 3 + 40 + 30 * (1 + 32813 + 20 + 1271 + 9) + (23 + 30 * 46) + 52 + budgetVm M_FTS 0))
        (fun u o c => Loop.Done signIm u o ∧ y0 + c.cycles + 1 ≤ Signer.cycleBound) := by
      refine Mid.Sign.passBind (htree.inv (Out.all _))
        (m := (40 + (SignVmTree.startsStepsVm 3 + 52) + (12585545 + 3) + Sr.UO.Retry.Lower.vmLists3) +
          (1 + 3 + 40 + 30 * (1 + 32813 + 20 + 1271 + 9) + (23 + 30 * 46) + 52 + budgetVm M_FTS 0))
        (m₂ := 1 + 3 + 40 + 30 * (1 + 32813 + 20 + 1271 + 9) + (23 + 30 * 46) + 52 + budgetVm M_FTS 0) ?_ le_rfl
      rintro t z c_tr ⟨⟨picked, hfit, hcache, hfr_t, hvm_t, _, hcy_t⟩, hout_tree⟩
      have st_stop := stop_jump picked.1
      obtain ⟨t2, st_rel, hp2, hx5_2, hregs2, hmem2⟩ :=
        signerParts.trampRelease_run signer_fits (by rfl : (t.setPC 0x1808#64).pc = 0x1808#64)
      obtain ⟨h_rel, k_rel, hk_rel, st_ent, g_rel, hm_rel, g_rel_pc, g_rel_regs, g_rel_mem⟩ :=
        SignVm.emu_enter_at hvmCode hp2 hx5_2 (hvm_t.of_mem_eq hmem2)
      have st_enter := (st_stop.trans st_rel).trans st_ent
      have hg_mem_t (a : Word) : g_rel.getMem a = t.getMem a := (g_rel_mem a).trans (hmem2 a)
      have hg_x2 : g_rel.getReg .x2 = 0xfa0000#64 :=
        (g_rel_regs .x2 (by decide) (by decide)).trans
          ((hregs2 .x2 (by decide) (by decide) (by decide)).trans (picked.2.1.trans ha0_sp))
      have hg_x10 : g_rel.getReg .x10 = t.getReg .x10 :=
        (g_rel_regs .x10 (by decide) (by decide)).trans
          (hregs2 .x10 (by decide) (by decide) (by decide))
      obtain ⟨g_disp, sf_disp, hp_disp, hx2_disp, hmem_disp⟩ := Release.dispatch_safe hgate g_rel_pc
      rw [Signer.signRest]
      cases hz : z.1.top with
      | none =>
        rw [hz] at picked
        have hx10_0 : g_rel.getReg .x10 = 0 := hg_x10.trans picked.2.2
        rw [if_pos hx10_0] at hp_disp
        obtain ⟨g_fail, sf_fail, hf_fail, hx5_fail, hx10_fail⟩ := Release.failure_safe hfail hp_disp
        obtain ⟨h_fail, kf, cf, hkf, hcf, st_f, hm_f⟩ := SignVm.emu_steps hvmCode (sf_disp.trans sf_fail) hm_rel
        obtain ⟨h_end, ke, hke, st_e, hd_end⟩ :=
          done_of_guest (out := none) hm_f ⟨hf_fail, hx5_fail, hx10_fail, fun _ h => nomatch h⟩
        have hstep_f : 1 + 3 + k_rel + kf + ke ≤
            1 + 3 + 40 + 30 * (1 + 32813 + 20 + 1271 + 9) + (23 + 30 * 46) + 52 + budgetVm M_FTS 0 :=
          Nat.le_add_right_of_le (by omega)
        refine (SimRun.of_steps_val (none : Option Sig) ((st_enter.trans st_f).trans st_e)).conseq hstep_f ?_
        rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
        have hcy := wave2b_cycles_le hy0 hcy_t hk_rel (le_trans hcf (by decide)) (Nat.zero_le _)
          (le_trans hke (by decide)) (Nat.zero_le _) (Nat.zero_le _)
        exact ⟨hd_end, by simp only [ExecCost.add]; omega⟩
      | some q =>
        rw [hz] at picked
        have hx10_1 : g_rel.getReg .x10 = 1#64 := hg_x10.trans picked.2.2.1
        rw [if_neg (by rw [hx10_1]; decide)] at hp_disp
        have hpair_disp : PairAt g_disp 0x60000 (htShape 3) q :=
          Release.pair (a := 0x60000) (b := 0x60000) (by decide)
            (fun _ _ => (hmem_disp _).trans (hg_mem_t _))
            ⟨hfit q hz, picked.2.2.2.1, picked.2.2.2.2⟩
        obtain ⟨g_sav, sf_sav, hp_sav, hx2_sav, hfr_sav, hpref_sav, hpair_sav⟩ :=
          Release.saved_safe hsaved (hp_disp.trans (by decide)) hpair_disp
        have ht_inp := signerParts.inputs_keep_vm signer_fits ha0_inp hvm_t hfr_t
        have hg_sav_inp : signerParts.Inputs g_sav sk msg :=
          Release.inputs signer_fits
            ⟨fun k hk => (hg_mem_t _).trans (ht_inp.1 k hk),
             fun k hk => (hg_mem_t _).trans (ht_inp.2.1 k hk),
             fun k hk => (hg_mem_t _).trans (ht_inp.2.2.1 k hk),
             ht_inp.2.2.2.of_mem_eq hg_mem_t⟩
            (fun a ha => (hfr_sav a (by simp [Release.frame]; omega)).trans (hmem_disp a))
        obtain ⟨g_prep, sf_prep, hp_prep, hprep_ok, hx2_prep, hfr_prep⟩ :=
          Begin.prepare_safe hpacket (hp_sav.trans (by decide)) hg_sav_inp
        obtain ⟨h_prep, kp, cp, hkp, hcp, st_p, hm_p⟩ :=
          SignVm.emu_steps hvmCode ((sf_disp.trans sf_sav).trans sf_prep) hm_rel
        have hsamp := Begin.sample_vm E hask_samp (hp_prep.trans (by decide)) hprep_ok h_prep hm_p
        have hsamp_loop : SimRun signIm h_prep
            (hQuery (wirePrfMsg (skPrfOf sk) msg) >>= fun a =>
              Bud.pairedLoop searchP (Bud.againU fullUP) (skSeedOf sk) msg ⟨q, z.2⟩ (saltSeed a) M_FTS 0 0 {})
            ((23 + 30 * 46) + (30 * (1271 + 9) + 52 + budgetVm M_FTS 0))
            (fun u o c_sl => Loop.Done signIm u o ∧ y0 + (c_tr.cycles + (1 + 3 + k_rel + cp + c_sl.cycles)) + 1 ≤ Signer.cycleBound) := by
          refine Mid.Sign.passBind hsamp (m := (23 + 30 * 46) + (30 * (1271 + 9) + 52 + budgetVm M_FTS 0))
            (m₂ := 30 * (1271 + 9) + 52 + budgetVm M_FTS 0) ?_ le_rfl
          rintro h_samp x c_s ⟨g_samp, hm_samp, hp_s, hsalt_s, hsuf_s, hx22_s, hx2_s, hfr_s, _, hcy_s, _, _⟩
          have hpair_s : PairAt g_samp 0x20000 (htShape 3) q :=
            Release.pair (a := 0x20000) (b := 0x20000) (by decide)
              (fun k hk => (hfr_s _ (by rw [bv_ofNat_toNat_of_lt (by change k < 4096 at hk; omega)]; simp [Begin.privateFrame]; omega)).trans
                (hfr_prep _ (by rw [bv_ofNat_toNat_of_lt (by change k < 4096 at hk; omega)]; simp [Begin.privateFrame]; omega)))
              hpair_sav
          obtain ⟨g_tab, sf_tab, hp_tab, hr_tab, hfr_tab, hcar_tab⟩ :=
            Strip.table_run_safe (top := ⟨q, z.2⟩) release_strip_linked.2.2.1 (hp_s.trans (by decide)) hpair_s
          obtain ⟨g_lnch, sf_lnch, hp_lnch, hr_lnch, hmem_lnch, hx20_l, hx21_l, hx23_l, hx24_l, hx25_l, hx26_l⟩ :=
            Strip.launch_vm_safe release_strip_linked.2.2.2.1 (hp_tab.trans (by decide))
          obtain ⟨h_lnch, kl, cl, hkl, hcl, st_l, hm_l⟩ :=
            SignVm.emu_steps hvmCode (sf_tab.trans sf_lnch) hm_samp
          have hpc_lnch : g_lnch.pc = 0x45c8#64 := hp_lnch.trans (by decide)
          obtain ⟨h_loop, kx, hkx, st_x, hp_loop, _, hr_loop, hm_loop, hsav_loop⟩ :=
            E.exit (hpc_lnch ▸ release_strip_linked.2.2.2.2) hm_l
          have hmem_gl_sav (a : Word) (h1 : a.toNat < 0x1000 ∨ (0x1060 ≤ a.toNat ∧ a.toNat < 0x19000) ∨ 0x19ce0 ≤ a.toNat) :
              g_lnch.getMem a = g_sav.getMem a :=
            (hmem_lnch a).trans ((hfr_tab a (by simp; omega)).trans
              ((hfr_s a (by simp [Begin.privateFrame]; omega)).trans (hfr_prep a (by simp [Begin.privateFrame]; omega))))
          have hlive_g : Loop.Live signerParts g_lnch sk msg ⟨q, z.2⟩ x M_FTS 0 0 {} :=
            ⟨Release.inputs signer_fits hg_sav_inp (fun a ha => hmem_gl_sav a (by omega)),
             Release.pair (a := 0x20000) (b := 0x20000) (by decide)
               (fun k hk => hmem_gl_sav _ (by rw [bv_ofNat_toNat_of_lt (by change k < 4096 at hk; omega)]; omega)) hpair_sav,
             hcache.keep (fun a lo _ => (hmem_gl_sav a (by omega)).trans
               ((hfr_sav a (by simp [Release.frame]; omega)).trans ((hmem_disp a).trans (hg_mem_t a)))),
             hpref_sav.keep (fun a ha => hmem_gl_sav _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
             fun lf hlf => (hmem_lnch _).trans (hcar_tab lf hlf),
             ⟨fun k hk => (hmem_lnch _).trans ((hfr_tab _ (by interval_cases k <;> decide)).trans (hsuf_s.1 k hk)),
              (hmem_lnch _).trans ((hfr_tab _ (by decide)).trans hsuf_s.2)⟩,
             by unfold StrideRun.Holds
                rw [hr_lnch .x8 (by decide), hr_tab .x8 (by decide),
                    hr_lnch .x9 (by decide), hr_tab .x9 (by decide),
                    hr_lnch .x18 (by decide), hr_tab .x18 (by decide),
                    hr_lnch .x19 (by decide), hr_tab .x19 (by decide)]
                exact hsalt_s,
             (hr_lnch .x2 (by decide)).trans ((hr_tab .x2 (by decide)).trans (hx2_s.trans (hx2_prep.trans (hx2_sav.trans (hx2_disp.trans hg_x2))))),
             hx20_l, hx21_l,
             (hr_lnch .x22 (by decide)).trans ((hr_tab .x22 (by decide)).trans hx22_s),
             hx23_l, hx24_l, hx25_l, hx26_l⟩
          have hhead : Loop.Head signerParts 0x27b8 sk msg ⟨q, z.2⟩ x M_FTS 0 0 {} h_loop :=
            ⟨hp_loop.trans (by decide), live_of_safe hlive_g hsav_loop hr_loop hm_loop⟩
          have hlp := loop_run_vm attempt_vm (Loop.Range.cache_range hout_tree) (Nat.zero_add M_FTS) (by decide) hhead
          refine (SimRun.steps_then (st_l.trans st_x) hlp).conseq (Nat.add_le_add_right (Nat.add_le_add hkl hkx) _) ?_
          rintro u o c_l ⟨c_l', ⟨hd_l, hcy_l⟩, _, rfl⟩ _
          have hcy := wave2b_cycles_le hy0 hcy_t hk_rel hcp hcy_s hcl hkx hcy_l
          exact ⟨hd_l, by simp only [ExecCost.add]; omega⟩
        refine (SimRun.steps_then (st_enter.trans st_p) hsamp_loop).conseq (by
          generalize budgetVm M_FTS 0 = bm; omega) ?_
        rintro u o c_b ⟨c_b', ⟨hd_b, hcy_b⟩, _, rfl⟩ _
        exact ⟨hd_b, by simp only [ExecCost.add] at hcy_b ⊢; omega⟩
    refine (SimRun.steps_then st0 htree_rest).conseq (Nat.add_le_add_right hm0 _) ?_
    rintro u o c_all ⟨c_all', ⟨hd_all, hcy_all⟩, _, rfl⟩ _
    exact ⟨hd_all, by simp only [ExecCost.add] at hcy_all ⊢; omega⟩
  have hsim : ExecSim (Signer.signHalt signIm 0)
      (execute signIm CYCLE_LIMIT (initialState sub .sign (sk, msg)))
      (Bud.pairedIdeal searchP (Bud.againU fullUP) sk msg) :=
    hsim_all.halt wave2b_total_steps fun u o c ⟨hd, hcy⟩ _ => by
      refine ⟨hd.1, hd.2.1, ⟨⟨?_, rfl, by dsimp only; omega⟩, hd, ?_⟩⟩
      · cases o with
        | none => simp [hd.2.2.1]
        | some sig => simp [hd.2.2.1, hd.2.2.2 sig rfl]
      · cases o <;> simp [hd.2.2.1]
  rw [← image] at hsim
  exact hsim
end ShrincsGolfCandidate.S2769.Machine.Survive.Wave2B
namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf Riscv OracleComp OracleSpec
set_option maxRecDepth 8000
def signImage : Image := Wave2B.signIm
def images69 : Program → Image := S54Kg.images69' signImage
def submission69 : Submission := Top.sub69 layout69 images69
theorem images69_keygen : images69 .keygen = S54Kg.emuKeygenImage := rfl
theorem images69_sign : images69 .sign = signImage := rfl
theorem images69_verify : images69 .verify = verifyImage := rfl
theorem keygen_byteSize : (images69 .keygen).byteSize = 3048 := S54Kg.keygen_byteSize' signImage
theorem sign_byteSize : (images69 .sign).byteSize = 19020 := by
  rw [images69_sign, signImage]
  simpa [SignVm.vmSignData_len] using Wave2B.signerParts.byteSize Wave2B.signer_fits
theorem algorithm_bytes :
    (images69 .keygen).byteSize + (images69 .sign).byteSize + (images69 .verify).byteSize = 31365 := by
  rw [keygen_byteSize, sign_byteSize, images69_verify, verify_byteSize]
theorem admission69 : submission69.Admission := by
  refine ⟨show Red.Sizes69.Valid by decide, ?_⟩
  intro pr
  cases pr with
  | keygen => exact S54Kg.keygen_valid'
  | sign => exact Wave2B.signerParts.valid Wave2B.signer_fits
  | verify => exact verify_valid
theorem sign_ok : Signer.Simulation images69 := Wave2B.sign_ok_vm rfl
theorem sign_all : Signer.PairedSignerOk images69 := sign_ok.ok
def StagedOk (imgs : Program → Image) : Program → Prop
  | .keygen => Top.ProgOkP layout69 imgs .keygen
  | .sign => Signer.PairedSignerOk imgs
  | .verify => PairedVerifierOk imgs
theorem programs_ok : ∀ p, StagedOk images69 p
  | .keygen => S54Kg.keygen_ok signImage
  | .sign => sign_all
  | .verify => verify_ok rfl
theorem sign_cycles (h : Hash) (input : Input Red.Sizes69 .sign) :
    (evalWithAnswerFn h (submission69.run .sign input)).cycles ≤ Signer.cycleBound :=
  sign_ok.cycles_le h input
private theorem trace_eq {β : Type} {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (sim : S2795.Machine.Base.ExecSim R exec ideal) (h : Hash) :
    S2795.Red.asked h exec = S2795.Red.asked h ideal := by
  induction sim with
  | pure _ => rfl
  | @query_bind _ q f g _ ih =>
    change q :: S2795.Red.asked h (f (h q)) = q :: S2795.Red.asked h (g (h q))
    rw [ih (h q)]
theorem sign_trace (h : Hash) (input : Input Red.Sizes69 .sign) :
    S2795.Red.asked h (submission69.run .sign input) =
      S2795.Red.asked h (Bud.pairedIdeal searchP (Bud.againU fullUP) input.1 input.2) := by
  obtain ⟨sk, msg⟩ := input
  unfold Submission.run
  rw [S2795.Red.asked_bind, S2795.Red.asked_pure, List.append_nil]
  exact trace_eq (sign_ok sk msg) h
theorem sign_halt (h : Hash) (input : Input Red.Sizes69 .sign) :
    let e := evalWithAnswerFn h (execute signImage CYCLE_LIMIT (initialState submission69 .sign input))
    let out := evalWithAnswerFn h (Bud.pairedIdeal searchP (Bud.againU fullUP) input.1 input.2)
    Loop.Done signImage e.state out ∧ e.exit = (if out.isSome then .success else .failure) := by
  obtain ⟨sk, msg⟩ := input
  exact ((sign_ok sk msg).eval h).2
end ShrincsGolfCandidate.S2769.Machine.Survive
end
