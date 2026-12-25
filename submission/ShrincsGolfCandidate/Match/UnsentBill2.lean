-- Modified 2026-12-18 by Kasimir for paired history and actual rank decisions.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedPkGSig
import ShrincsGolfCandidate.Match.RedPkI
import ShrincsGolfCandidate.Match.J3Outputs
import ShrincsGolfCandidate.S2795.Closing
set_option debug.skipKernelTC true

/-! Redraw an unpublished hypertree together with its folded leaf outputs.
The signed offers and the visible records at *every* earlier history are
unchanged. A draw in the same success class stays in the same view. -/
namespace ShrincsGolfCandidate.S2769.Red.PkF
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open scoped ENNReal
open Classical

abbrev Strm := TimeN → BitVec 256

namespace HT
abbrev Draw := PkI.Draw

def owns (t : STree) : Site → Prop
  | .htLeaf l tr .. => t = .ht l tr
  | _ => False

noncomputable def patch (t : STree) (a g : Leak.LeafDraw) : Leak.LeafDraw :=
  fun s => if owns t s then g s else a s

noncomputable def put (t : STree) (w : Plant) (x : Draw) : Plant :=
  { w with av := patch t w.av x.1, sr := Function.update w.sr t x.2 }

noncomputable def exchange (t : STree) (z : Plant × Draw) : Plant × Draw :=
  (put t z.1 z.2, patch t z.2.1 z.1.av, z.1.sr t)

theorem twice (t : STree) (z : Plant × Draw) : exchange t (exchange t z) = z := by
  obtain ⟨⟨k,d,b,a,s,r⟩,g,f⟩ := z
  simp only [exchange,put,Function.update_idem,Function.update_self,Function.update_eq_self]
  congr 2
  all_goals funext i; simp only [patch]; split <;> rfl

noncomputable def swap (t : STree) : Plant × Draw ≃ Plant × Draw :=
  ⟨exchange t, exchange t, twice t, twice t⟩

variable {t u : STree} (w : Plant) (x : Draw)

theorem vals (t : STree) :
    (put t w x).vals = Leak.refresh w.vals (patch t w.av x.1) := by
  have he : (Leak.refresh w.vals (patch t w.av x.1)).av = patch t w.av x.1 := by
    funext s; cases s <;> simp [Leak.refresh,patch,owns,Plant.vals,valsOf]
  exact congrArg (CircuitVals.mk w.vals.gs w.vals.st) he.symm

theorem local_run (t : STree) :
    treeRun (put t w x).vals ((put t w x).sr t) t =
      treeRun (Leak.refresh w.vals x.1) x.2 t := by
  rw [vals]
  simp only [put,Function.update_self]
  exact refresh_run _ _ _ _ _ fun l tr lf n he => if_pos he

theorem remote_run (hne : u ≠ t) :
    treeRun (put t w x).vals ((put t w x).sr u) u = treeRun w.vals (w.sr u) u := by
  rw [vals]
  simp only [put,Function.update_of_ne hne]
  exact (refresh_run w.vals (patch t w.av x.1) w.vals.av (w.sr u) u
    fun l tr lf n he => if_neg (fun eq => hne (he.trans eq.symm))).trans
      (by rw [refresh_self])

theorem remote_read (hne : u ≠ t) (q : Query) :
    (put t w x).readAt u q = w.readAt u q := by
  have h : (put t w x).sr u = w.sr u := Function.update_of_ne hne _ _
  unfold Plant.readAt callsOf
  rw [remote_run w x hne,h]

variable {l : Fin 4} {tr : TreeN l.val}
local notation "T" => STree.ht l tr
local notation "W" => put T w x

theorem fts_input (l : Fin 4) (tr : TreeN l.val) (p : PosN) (k i : Nat) :
    (put (.ht l tr) w x).input (.fts p) k i = w.input (.fts p) k i := by
  unfold Plant.input Plant.selected chosenA pairA
  rw [remote_run w x (by simp)]
  congr 1
  funext a
  rw [vals]
  cases a with
  | up => rfl
  | low =>
    simp only [madeOf, STree.inputs]
    split <;> rfl

theorem fts_hash (l : Fin 4) (tr : TreeN l.val) (p : PosN) (q : Query)
    (hq : Unsent4.Inside (.fts p) q) :
    (put (.ht l tr) w x).searchHash (.fts p) q = w.searchHash (.fts p) q := by
  unfold Plant.searchHash callsOf
  rw [remote_run w x (by simp)]
  have he (v : CircuitVals) : fixedLeaf v q = none := by
    rw [← refresh_self v,Leak.slot_eq]
    cases hs : Leak.slot v q with
    | none => rfl
    | some s =>
      obtain ⟨a,b,c,d,rfl⟩ := slot_leaf hs
      cases slot_tree (.inl hq) hs
  change (fixedLeaf _ q).getD _ = (fixedLeaf _ q).getD _
  rw [he,he]
  simp [put]

theorem fts_guard (l : Fin 4) (tr : TreeN l.val) (p : PosN) (o d i st : Nat)
    (hd : d < 3) :
    (put (.ht l tr) w x).guardAt p o d i st = w.guardAt p o d i st := by
  have hs : ∀ k j, (put (.ht l tr) w x).start (.fts p) k j =
      w.start (.fts p) k j := by
    intro k j
    rw [Plant.start,Plant.start,fts_input]
    congr 1
    funext ⟨n,a,b⟩
    exact congrArg chainNodeOf (fts_hash w x l tr p _ (PkACD.node_inside ⟨.fts p,k,j,n,a,b⟩))
  rw [Plant.guardAt,Plant.guardAt]
  rw [hs]
  congr 1
  funext a
  exact Unsent4.eval_congr (fts_hash w x l tr p)
    (BudU.fq_chain (p.isLt.trans (by decide)) _ _ _ (by omega) _ _ _)

variable {sd : List PairedVerify.Item} {sw : Words}

theorem ht_closed (a : Plant) (hu : ¬ Pub sd sw T) (k i n : Nat) (b c : Node) :
    publicReads sd sw a (.inl ⟨T,k,i,n,b,c⟩) = none := by
  simp only [publicReads, EarlyNode, hu, false_and, not_false_eq_true, and_true]
  split
  · rename_i h
    exact if_neg h.2
  · rfl

theorem records (hu : ¬ Pub sd sw T) : publicReads sd sw W = publicReads sd sw w := by
  funext z
  cases z with
  | inl c =>
    by_cases h : c.t = T
    · obtain ⟨u,k,i,n,a,b⟩ := c
      change u = T at h
      subst u
      rw [ht_closed _ hu,ht_closed _ hu]
    have he : EarlyNode sd sw c W = EarlyNode sd sw c w := by
      unfold EarlyNode callsOf
      rw [remote_run w x h]
      cases c.t <;> simp only [fts_input]
    exact if_congr (and_congr Iff.rfl (not_congr (Iff.of_eq he))) (remote_read w x h _) rfl
  | inr a =>
    have he : a.hidden sd W = a.hidden sd w := by
      rw [GuardRead.hidden,GuardRead.hidden,fts_guard w x l tr _ _ _ _ _ a.d.isLt]
    exact if_congr (Iff.of_eq he) rfl (remote_read w x (by simp) _)

/-- The only constraint on the new bank is the success bit of the search. -/
theorem seen (hc : SignedConsistent sd sw) (hu : ¬ Pub sd sw T)
    (hf : (T).up.isSome → (pairA (W).vals ((W).sr T) T).isSome = (pairA w.vals (w.sr T) T).isSome) :
    Seen sd sw w W := by
  have hn {u : STree} (hp : Pub sd sw u) : u ≠ T := fun e => hu (e ▸ hp)
  have he : topTree ≠ T := hn (.inl rfl)
  have hp : pairOf (W).vals ((W).sr topTree) topTree = pairOf w.vals (w.sr topTree) topTree := by
    rw [← pairA_none up_top,← pairA_none up_top,pairA,pairA,remote_run w x he]
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_,?_,fun a b h => Function.update_of_ne (hn h) _ _,
    fun a b h f n => if_neg (hn h).symm,?_,rfl,?_,?_,?_,?_,?_⟩
  · intro s hs
    cases s <;> try exact if_neg (show ¬ False from id)
    case htLeaf a b f n =>
      apply if_neg
      intro eq
      change T = .ht a b at eq
      cases eq
      exact PkE.unpublished_leaf hu _ _ hs.1
  · intro s hs _
    rw [vals]
    cases s <;> try simp [Site.shared] at hs
    all_goals simp only [labelNode,siteValue,Site.sources]; split_ifs <;> rfl
  · intro p _
    refine ⟨?_,fun i => congrArg (Option.map Prod.fst) (fts_input w x l tr p 0 i),?_⟩
    · intro k i _
      unfold Plant.selected chosenA pairA
      rw [remote_run w x (by simp)]
    · intro o d i st _ hd _ _ _
      exact fts_guard w x l tr p o d i st hd
  · simp only [rootPair,topPair,hp]
  · intro f
    by_cases e : f.sub = T
    · rw [e]; exact hf (by rw [← e, sub_up f]; rfl)
    · unfold pairA; rw [remote_run w x e]
  · intro a b h
    unfold pairA; rw [remote_run w x (hn h)]
  · intro f hs a b
    exact remote_read w x (hn ((pub_sub hc f).mpr hs)) _
  · intro ds ws _ hw
    apply records
    rintro (e|⟨lf,hs⟩)
    · exact hu (.inl e)
    · obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hs
      exact hu (.inr ⟨lf,Option.isSome_iff_exists.mpr ⟨z,hw _ z hz⟩⟩)

open S2795.BudF (pr pr_equiv pr_prod pr_mono pr_false sum_div_card_le)
open S2795.Red (Gen.prob_unif)
attribute [local instance 10] Classical.propDecidable

/-- Swap only inside the view. Spare coordinates make the map reversible
even when the old draw and the new one use different physical keys. -/
noncomputable def withinView (S : Plant → Prop) (t : STree)
    (z : {a // S a} × Draw) : {a // S a} × Draw :=
  let b := exchange t (z.1.val,z.2)
  if h : S b.1 then (⟨b.1,h⟩,b.2) else z

theorem withinView_twice (S : Plant → Prop) (t : STree) (z : {a // S a} × Draw) :
    withinView S t (withinView S t z) = z := by
  obtain ⟨⟨a,ha⟩,b⟩ := z
  by_cases hs : S (exchange t (a,b)).1
  · simp only [withinView,dif_pos hs,twice,ha,dif_pos,Prod.mk.eta]
  · simp only [withinView,dif_neg hs]

variable [Fintype Site]

set_option maxHeartbeats 500000 in
/-- Divide a uniform-bank bound by the minimum mass of a redraw
compatible with the observed success bit. -/
theorem cond_le {w0 : Plant} (hc : SignedConsistent sd sw) (hu : ¬ Pub sd sw T)
    (E : Plant → Prop) (m d : ℝ≥0∞) (dz : d ≠ 0) (dt : d ≠ ⊤)
    (lower : ∀ a, Seen sd sw w0 a → 1 / d ≤ pr (fun x : Draw => (T).up.isSome →
      (pairA (Leak.refresh a.vals x.1) x.2 T).isSome = (pairA a.vals (a.sr T) T).isSome))
    (upper : ∀ a, Seen sd sw w0 a → pr (fun x : Draw => E (put T a x)) ≤ m) :
    Pr[E | rem sd sw w0] ≤ d * m := by
  let S := Seen sd sw w0
  let A := {a // S a}
  let _ : Fintype A := Fintype.ofFinite _
  let f : A × Draw ≃ A × Draw := ⟨withinView S T,withinView S T,
    withinView_twice S T,withinView_twice S T⟩
  let F : A × Draw → Prop := fun z => E (put T z.1.val z.2)
  have he : Pr[E | rem sd sw w0] = pr (fun a : A => E a.val) := by
    rw [rem, Gen.prob_unif,pr,← Fintype.card_subtype,← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card]
    rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter S E)]
  rw [he,mul_comm d]
  rw [← ENNReal.div_le_iff dz dt]
  refine le_trans (b := pr fun z => F (f z)) ?_ ?_
  · rw [pr_prod]
    have hsum : (pr fun a : A => E a.val) / d =
        (∑ a : A, if E a.val then 1 / d else 0) / Fintype.card A := by
      rw [pr,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,one_div,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_right_comm]
    rw [hsum]
    apply ENNReal.div_le_div_right
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs with ha
    · refine (lower _ a.property).trans (pr_mono fun b hb => ?_)
      have hv : S (exchange T (a.val,b)).1 := a.property.trans (seen a.val b hc hu (by
        intro hup; unfold pairA; rw [local_run]; exact hb hup))
      simp only [f, Equiv.coe_fn_mk, withinView,dif_pos hv,F]
      change E (exchange T (exchange T (a.val,b))).1
      rw [twice]; exact ha
    · exact bot_le
  · rw [pr_equiv f F,pr_prod]
    exact sum_div_card_le (fun a : A => pr fun b : Draw => F (a,b)) m fun a => upper a.val a.property

end HT
end ShrincsGolfCandidate.S2769.Red.PkF

/-! The success bit of a hidden search costs at most two on success,
and at most 2^60 on failure. Count first reads even on repeated offers. -/
namespace ShrincsGolfCandidate.S2769.Red.PkF.HT

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open S2795.BudF (pr pr_prod pr_add_not pr_mono pr_false Good)
open S2795.Budgets.SignV (qE qE_mono qE_pow)
open scoped ENNReal
attribute [local instance 10] Classical.propDecidable

theorem all_prob (n : Nat) (P : BitVec 256 → Prop) :
    pr (fun f : Fin n → BitVec 256 => ∀ i, P (f i)) = pr P ^ n := by
  let e : {f : Fin n → BitVec 256 // ∀ i, P (f i)} ≃ (Fin n → {u // P u}) :=
    ⟨fun f i => ⟨f.val i,f.property i⟩,fun g => ⟨fun i => (g i).val,fun i => (g i).property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [pr,pr,← Fintype.card_subtype,← Fintype.card_subtype,Fintype.card_congr e,
    Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,
    div_eq_mul_inv,div_eq_mul_inv,mul_pow,ENNReal.inv_pow]

/-- Group the first reads in blocks. No large rational power is expanded. -/
theorem miss_lower {l : Nat} (hl : l < 4) :
    1 / 2^60 ≤ qE (1 - CapU.hit l) ^ 1500000 := by
  have hh : CapU.hit l ≤ 1 / 45000 :=
    (show ∀ i < 4, CapU.hit i ≤ 1 / 45000 by decide +kernel) l hl
  have h : (8:ℚ)/9 ≤ (1 - CapU.hit l) ^ 5000 := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith) 5000)
    push_cast; linarith
  rw [one_div, ← S2795.Security.ofQ_pow_inv,show 1500000 = 5000 * 300 by rfl, pow_mul,
    ← qE_pow (sub_nonneg.mpr (CapU.hit_le hl)), ← qE_pow (pow_nonneg
      (sub_nonneg.mpr (CapU.hit_le hl)) _)]
  exact qE_mono ((show (1:ℚ)/2^60 ≤ (8/9)^300 by decide +kernel).trans
    (pow_le_pow_left₀ (by norm_num) h _))

theorem enough (t : STree) :
    t.shape.cap + t.shape.lazyHard (Memo.weight t) t.height ≤ 1500000 := by
  cases t with
  | ht l tree =>
    exact (show ∀ i : Fin 4, (htShape i.val).cap +
      (htShape i.val).lazyHard (fun _ => 1) (htHeight i.val) ≤ 1500000 by decide +kernel) l
  | fts p =>
    have lo : 4 ≤ posULog p.val := Nat.le_add_right _ _
    have hi := posULog_le p.val
    change (ftsShape (posULog p.val)).cap +
      (ftsShape (posULog p.val)).lazyHard ftsWeight (posULog p.val + 3) ≤ 1500000
    generalize posULog p.val = k at lo hi ⊢
    interval_cases k <;> decide +kernel

abbrev ix (i : Fin 1500000) : TimeN := i.castLE (by decide)

set_option maxRecDepth 8192 in
attribute [local irreducible] HT0.accepted HT0.checked skipOK decodeHWotsTarget in
theorem missed {l : Nat} (hl : l < 4) (ht : 0 < htCarryT l) :
    pr (fun u => ¬ Good (decodeU l 0) (testU (skipOK l) l) u) = qE (1 - CapU.hit l) := by
  by_cases z : l = 0
  · subst l
    rw [show decodeU 0 0 = HT0.checked 0 from funext (decodeU_zero 0), testU, if_pos (rfl : (0 : Nat) = 0)]
    exact HT0.pr_not_good ht
  have eq : decodeU l 0 = decodeHWotsTarget l 0 := by
    funext a
    rw [decodeU, if_neg z]
  rw [eq, testU, if_neg z]
  exact CapU.pr_not_good hl ht

theorem no_accept (v : CircuitVals) (w : WotsLeaf) (f : Strm)
    (h : ∀ i, ¬ Good (decodeU w.l.val 0) (testU (skipOK w.l.val) w.l.val) (f (ix i))) :
    pairU (skipOK w.l.val) v (stream f) w = none := by
  by_contra hn
  obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp hn
  obtain ⟨hq,hok⟩ := Memo.accepted hp
  have hf := Memo.fresh (fixedLeaf v) (stream f) (realU (skipOK w.l.val) v w 0) []
    (by simp) _ hq
  have hi := List.idxOf_lt_length_iff.mpr hq
  have hc : Bud.One (ctxU w (ctxOf v w.sub)) := Bud.one_up (Memo.one v w.sub) _ _ _ _
  have hw : ∀ H, Bud.Weigh H (ctxU w (ctxOf v w.sub)) (Memo.weight w.sub) :=
    fun H => Memo.weigh H v w.sub
  have hb := Memo.fullU_len (fixedLeaf v) (stream f) _ (judgeU (skipOK w.l.val) w.l.val 0)
    _ hc hw w.sub.shape w.sub.height
  have hj := hi.trans_le (hb.1.trans (hb.2.trans (enough _)))
  unfold wordU at hok
  rw [hp,Option.bind_some] at hok
  change fixedLeaf v _ = none at hf
  have he {j : Nat} (hj : j < 1500000) : stream f j = f (ix ⟨j,hj⟩) :=
    congrArg f (Fin.ext (Nat.mod_eq_of_lt (hj.trans_le (by decide : 1500000 ≤ TIMES))))
  rw [Memo.answer,hf,Option.getD_none,he hj] at hok
  exact h ⟨_,hj⟩ (Option.map_eq_some_iff.mp hok)

variable [Fintype Site]

theorem dead (v : CircuitVals) (w : WotsLeaf) :
    1 / 2^60 ≤ pr (fun x : Draw =>
      pairU (skipOK w.l.val) (Leak.refresh v x.1) (stream x.2) w = none) := by
  let P := fun u => ¬ Good (decodeU w.l.val 0) (testU (skipOK w.l.val) w.l.val) u
  have ht : 0 < htCarryT w.l.val := by unfold htCarryT; split <;> decide
  refine (miss_lower w.l.isLt).trans ?_
  rw [← missed w.l.isLt ht, ← all_prob,
    ← CapU.pr_comp ix (fun _ _ h => Fin.ext (congrArg (fun u : TimeN => u.val) h)) (fun g => ∀ i, P (g i)),
    ← CapU.pr_part (Equiv.prodComm Leak.LeafDraw Strm) (fun f => ∀ i, P (f (ix i)))]
  exact pr_mono fun x hx => no_accept _ _ _ hx

omit [Fintype Site] in
theorem small (l : Fin 4) : CapU.pF l.val ≤ 1 / 2 := by
  rw [CapU.pF,← ENNReal.ofReal_one,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_div_of_pos (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  fin_cases l <;> norm_num [Match2769.B, Match2769.q]

theorem alive (v : CircuitVals) (w : WotsLeaf) :
    1 / 2 ≤ pr (fun x : Draw =>
      (pairU (skipOK w.l.val) (Leak.refresh v x.1) (stream x.2) w).isSome) := by
  let P := fun x : Draw =>
    pairU (skipOK w.l.val) (Leak.refresh v x.1) (stream x.2) w = none
  have h : pr P ≤ 1 / 2 := by
    rw [pr_prod]
    have h := Leak.unsent_le_all v w (CapU.listLaws v w)
    rw [probEvent_bind_eq_expectedValue, S2795.Red.Gen.ev_uniform, mul_comm, ← div_eq_mul_inv] at h
    refine le_trans (le_of_eq ?_) (h.trans (small w.l))
    refine congrArg (· / _) (Finset.sum_congr rfl fun b _ => ?_)
    rw [← CapU.pr_unif]
    let f := fun a : Strm => pairU (skipOK w.l.val) (Leak.refresh v b) (stream a) w
    have hm := probEvent_map ($ᵗ Strm) f (fun x => x = none)
    rw [map_eq_bind_pure_comp] at hm
    exact hm.symm
  refine le_trans (b := pr (fun x => ¬ P x)) ?_
    (pr_mono fun _ hx => Option.isSome_iff_ne_none.mpr hx)
  apply (ENNReal.add_le_add_iff_left (by finiteness : (1:ℝ≥0∞) / 2 ≠ ⊤)).mp
  rw [ENNReal.add_halves]
  refine le_trans (pr_add_not P).ge ?_
  exact add_le_add_left h _

open Classical
noncomputable def factor (w : Plant) (t : STree) : ℝ≥0∞ :=
  if t.up.isSome ∧ ¬ (pairA w.vals (w.sr t) t).isSome then 2^60 else 2

variable {sd : List PairedVerify.Item} {sw : Words} {w0 : Plant}

theorem lower (t : STree) {a : Plant} (hs : Seen sd sw w0 a) :
    1 / factor w0 t ≤ pr (fun x : Draw => t.up.isSome →
      (pairA (Leak.refresh a.vals x.1) x.2 t).isSome = (pairA a.vals (a.sr t) t).isSome) := by
  cases h : t.up with
  | none =>
    have he := pr_add_not (fun _ : Draw => False)
    rw [pr_false,zero_add] at he
    simp only [factor,h,Option.isSome_none,Bool.false_eq_true,false_and,if_false,IsEmpty.forall_iff]
    refine le_trans (b := 1) (ENNReal.div_le_iff (by norm_num) (by finiteness) |>.mpr
      (by norm_num)) ?_
    simpa only [not_false_eq_true] using he.ge
  | some f =>
    have ha := hs.al f
    rw [up_some h] at ha
    unfold factor
    rw [h]
    by_cases h0 : (pairA w0.vals (w0.sr t) t).isSome
    · rw [if_neg (fun u => u.2 h0)]
      exact (alive a.vals f).trans (pr_mono fun x hx _ => by
        rw [ha,h0,pairA_some h]; exact hx)
    · rw [if_pos ⟨rfl,h0⟩]
      exact (dead a.vals f).trans (pr_mono fun x hx _ => by
        rw [ha,Bool.eq_false_iff.mpr h0,pairA_some h,hx]; rfl)

theorem hidden {l : Fin 4} {tr : TreeN l.val} (hc : SignedConsistent sd sw)
    (hu : ¬ Pub sd sw (.ht l tr)) (q : Query)
    (h : ∀ v : CircuitVals, pr (fun x : Draw =>
      q ∈ callsOf (Leak.refresh v x.1) x.2 (.ht l tr)) ≤ mG) :
    Pr[fun w => q ∈ callsOf w.vals (w.sr (.ht l tr)) (.ht l tr) | rem sd sw w0] ≤
      factor w0 (.ht l tr) * mG := by
  refine cond_le hc hu _ _ _ (by unfold factor; split <;> norm_num)
    (by unfold factor; split <;> finiteness) (fun _ hs => lower _ hs) ?_
  intro a _
  simp only [callsOf,local_run]
  exact h a.vals

end ShrincsGolfCandidate.S2769.Red.PkF.HT

namespace ShrincsGolfCandidate.S2769.Red.PkF.HT.Trace

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Signer
open S2795.Red (asked asked_bind asked_pure asked_hQuery)
open S2795.Scheme (evalWithAnswerFn_hQuery)
open S2795.BudF (pr pr_mono pr_prod)
open scoped ENNReal
attribute [local instance 10] Classical.propDecidable
/-- Both child values in a non-leaf query can be traced to two
distinct physical questions in the actual log. -/
noncomputable def decoded (q : Query) : Node × Node :=
  match nodeFrame q with
  | some c => (c.a,c.b)
  | none => ((wotsFrame q).map fun a => a.2.2).getD (0,0)

def Source (h : Hash) (q : Query) (qs : List Query) :=
  ∃ x ∈ qs, ∃ y ∈ qs, x ≠ y ∧
    (merkleNodeOf (h x),merkleNodeOf (h y)) = decoded q

variable {h : Hash} {q : Query} {c : Ctx} {k i : Nat}

theorem Source.mono {xs ys : List Query} (ha : Source h q xs) (hs : xs ⊆ ys) :
    Source h q ys := by
  obtain ⟨x,hx,y,hy,e⟩ := ha
  exact ⟨x,hs hx,y,hs hy,e⟩

def Layout (v : CircuitVals) (c : Ctx) : Tr → Nat → Nat → Prop
  | .tip r,k,i => ∀ n < r, fixedLeaf v (c.ask k i n (c.lv k i).1 (c.lv k i).2) ≠ none
  | .join _ _ l r,k,i =>
    (∀ a b, decoded (c.ask k i 0 a b) = (a,b)) ∧
    Layout v c l (k-1) (2*i) ∧ Layout v c r (k-1) (2*i+1)

def BelowRoot (v : CircuitVals) (c : Ctx) : Tr → Nat → Prop
  | .tip _,_ => True
  | .join _ _ l r,k => Layout v c l (k-1) 0 ∧ Layout v c r (k-1) 1

theorem read_value (hp : Plain c) {L : Lt} {x : Node} (hx : x ∈ vs h c k i L) :
    ∃ r ∈ L.qs c k i, merkleNodeOf (h r) = x := by
  cases L with
  | tip ns =>
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
    refine ⟨_,List.mem_map.mpr ⟨n,hn,rfl⟩,?_⟩
    simp only [tv,tipOut,finish_plain h c hp]
  | join ps u v =>
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hx
    refine ⟨_,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p,hp',rfl⟩)),?_⟩
    simp only [jv,joinOut,finish_plain h c hp]

theorem siblings (hp : Plain c) {b n : Nat} {t u : Tr}
    (hi : AskInjAt c (.join b n t u) k i) (hf : Fits (.join b n t u) k)
    {L R : Lt} (hl : Fit h c t (k-1) (2*i) L) (hr : Fit h c u (k-1) (2*i+1) R)
    {x y : Node} (hx : x ∈ vs h c (k-1) (2*i) L) (hy : y ∈ vs h c (k-1) (2*i+1) R)
    (e : decoded q = (x,y)) :
    Source h q (L.qs c (k-1) (2*i) ++ R.qs c (k-1) (2*i+1)) := by
  obtain ⟨a,ha,ea⟩ := read_value hp hx
  obtain ⟨d,hd,ed⟩ := read_value hp hy
  exact ⟨a,List.mem_append_left _ ha,d,List.mem_append_right _ hd,
    fun eq => kids_disjoint h c hi hf hl hr ha (eq.symm ▸ hd),by rw [ea,ed,e]⟩

variable {v : CircuitVals}

theorem trace (hp : Plain c) (hq : fixedLeaf v q = none) :
    ∀ {t k i L}, Layout v c t k i → AskInjAt c t k i → Fits t k → Fit h c t k i L →
      q ∈ L.qs c k i → Source h q (L.qs c k i)
  | .tip _,_,_,.tip _,a,_,_,f,hm => by
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
    exact (a n (f.2.2 n hn) hq).elim
  | .join ..,_,_,.join ps l r,a,hi,hf,f,hm => by
    rw [Lt.qs] at hm ⊢
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hm
      obtain ⟨hx,hy⟩ := f.2.2.1 p hp'
      exact (siblings hp hi hf f.2.2.2.1 f.2.2.2.2 hx hy (a.1 _ _)).mono
        (fun _ hx => List.mem_append_right _ hx)
    rcases List.mem_append.mp hm with hm | hm
    · exact (trace hp hq a.2.1 hi.left hf.2.1 f.2.2.2.1 hm).mono
        (fun _ h => List.mem_append_right _ (List.mem_append_left _ h))
    · exact (trace hp hq a.2.2 hi.right hf.2.2 f.2.2.2.2 hm).mono
        (fun _ h => List.mem_append_right _ (List.mem_append_right _ h))
  | .tip _,_,_,.join ..,_,_,_,f,_ => f.elim
  | .join ..,_,_,.tip _,_,_,_,f,_ => f.elim

theorem subtrace (hp : Plain c) (hq : fixedLeaf v q = none) {b n : Nat} {t u : Tr}
    (lay : BelowRoot v c (.join b n t u) k) (hi : AskInjAt c (.join b n t u) k 0)
    (hf : Fits (.join b n t u) k) {L R : Lt}
    (hl : Fit h c t (k-1) 0 L) (hr : Fit h c u (k-1) 1 R)
    (hm : q ∈ L.qs c (k-1) 0 ++ R.qs c (k-1) 1) :
    Source h q (L.qs c (k-1) 0 ++ R.qs c (k-1) 1) := by
  rcases List.mem_append.mp hm with hm | hm
  · exact (trace hp hq lay.1 hi.left hf.2.1 hl hm).mono (fun _ h => List.mem_append_left _ h)
  · exact (trace hp hq lay.2 hi.right hf.2.2 hr hm).mono (fun _ h => List.mem_append_right _ h)

theorem search_trace (hp : Plain c) (hq : fixedLeaf v q = none) {t : Tr}
    (lay : BelowRoot v c t k) (hi : AskInjAt c t k 0) (hf : Fits t k)
    (hm : q ∈ asked h (searchM c t k)) : Source h q (asked h (searchM c t k)) := by
  cases t with
  | tip => cases hm
  | join b n t u =>
    obtain ⟨l,r,he,hl,hr,_⟩ := search2_log h c hp b n t u k
    exact (subtrace hp hq lay hi hf hl hr (he.mem_iff.mp hm)).mono he.symm.subset

open ShrincsGolfCandidate.Match (disc)

theorem fill_source (hp : Plain c) (hq : fixedLeaf v q = none) {b n : Nat} {t u : Tr}
    (lay : BelowRoot v c (.join b n t u) k) (hi : AskInjAt c (.join b n t u) k 0)
    (hf : Fits (.join b n t u) k) {l r : St}
    (hl : Pre h c t (k-1) 0 l) (hr : Pre h c u (k-1) 1 r)
    (hm : q ∈ (lt l).log h c (k-1) 0 ++ (lt r).log h c (k-1) 1) :
    ∃ qs, Source h q qs := by
  rw [Lt.log_plain h c hp,Lt.log_plain h c hp] at hm
  refine ⟨_,subtrace hp hq lay hi hf (fit_Lx h c ..) (fit_Lx h c ..) ?_⟩
  rcases List.mem_append.mp hm with hm | hm
  · exact List.mem_append_left _ ((batch_spec h c hp _ _ _ l hl).2.2.2.mem_iff.mp
      (List.mem_append_right _ hm))
  · exact List.mem_append_right _ ((batch_spec h c hp _ _ _ r hr).2.2.2.mem_iff.mp
      (List.mem_append_right _ hm))

/-- Include the full transition log, including logged calls on branches that fail. -/
theorem retry (hp : Plain c) (hq : fixedLeaf v q = none) {b N : Nat} {t u : Tr}
    (lay : BelowRoot v c (.join b N t u) k) (hi : AskInjAt c (.join b N t u) k 0)
    (hf : Fits (.join b N t u) k) (root : ∀ a b, decoded (c.ask k 0 0 a b) = (a,b))
    (A : Judge) : ∀ (n j m s : Nat) (H : Half), Flt h c b t u k 0 m s H →
      (∀ s' < s, (disc (agree b) (E h c t (k-1) 0) (E h c u (k-1) 1) s').length ≤ m) →
      q ∈ asked h (tryM c A restU b t u k n j H) → ∃ qs, Source h q qs
  | 0,_,_,_,_,_,_,hm => by cases hm
  | n+1,j,m,s,H,f,hs,hm => by
    obtain ⟨log,hf'⟩ := fill_spec h c (b := b) (next_spec h c t (k-1) (2*0))
      (next_spec h c u (k-1) (2*0+1)) m (t.cap + u.cap) H s f hs (Nat.le_add_right _ _)
    rw [tryM,asked_bind] at hm
    generalize evalWithAnswerFn h (fillM b (nextM c t (k-1) (2*0))
      (nextM c u (k-1) (2*0+1)) (t.cap+u.cap) H) = z at log hf' hm
    obtain ⟨ok,⟨l,r,xs,ys,ps⟩⟩ := z
    rcases List.mem_append.mp hm with hm | hm
    · have hq' := log.mem_iff.mp (List.mem_append_left _ hm)
      rcases hf' with ⟨_,_,_,g,_⟩ | ⟨_,_,gl,gr,_⟩
      · exact fill_source hp hq lay hi hf g.l.pre g.r.pre hq'
      · exact fill_source hp hq lay hi hf gl gr hq'
    rcases hf' with ⟨_,hne,s',g,hs'⟩ | ⟨_,he,_⟩
    · dsimp only at hne g hm
      obtain ⟨p,ps,rfl⟩ := List.exists_cons_of_ne_nil hne
      dsimp only at hm
      rw [asked_bind,asked_hQuery,evalWithAnswerFn_hQuery] at hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain rfl := List.mem_singleton.mp hm
        have hxy := g.gq p (List.mem_cons_self ..)
        refine ⟨_,siblings hp hi hf (fit_Lz h c g.l) (fit_Lz h c g.r) ?_ ?_ (root _ _)⟩
        · rw [vs_Lz h c g.l,← g.xs]; exact List.mem_map.mpr ⟨_,hxy.1,rfl⟩
        · rw [vs_Lz h c g.r,← g.ys]; exact List.mem_map.mpr ⟨_,hxy.2,rfl⟩
      split_ifs at hm
      · cases hm
      · cases hm
      have hh := g.q
      have hlen : m < (disc (agree b) (E h c t (k-1) 0) (E h c u (k-1) 1) s').length := by
        by_contra hn
        rw [List.drop_eq_nil_of_le (le_of_not_gt hn)] at hh
        cases hh
      rw [List.drop_eq_getElem_cons hlen,List.map_cons] at hh
      exact retry hp hq lay hi hf root A n _ (m+1) s' ⟨l,r,xs,ys,ps⟩
        ⟨g.l,g.r,g.xs,g.ys,(List.cons.inj hh).2,g.gx,g.gy,
         fun p h => g.gq p (List.mem_cons_of_mem _ h),g.lx,g.ly,hlen⟩
        (fun j hj => (hs' j hj).trans (Nat.le_succ m)) hm
    · dsimp only at he hm
      subst ps
      cases hm

theorem full_trace (hp : Plain c) (hq : fixedLeaf v q = none) {t : Tr}
    (lay : BelowRoot v c t k) (hi : AskInjAt c t k 0) (hf : Fits t k)
    (root : ∀ a b, decoded (c.ask k 0 0 a b) = (a,b)) (A : Judge)
    (hm : q ∈ asked h (fullU c A t k)) : ∃ qs, Source h q qs := by
  cases t with
  | tip => cases hm
  | join b n t u =>
    have i0 := inv_init h c (.join b n t u) k 0
    have e0 : ta h c b t u k 0 0 = 0 := tauH_eq _ _ _ (Nat.zero_le _)
      (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
    obtain ⟨_,_,_,_,i0⟩ := i0
    rw [e0] at i0
    exact retry hp hq lay hi hf root A n _ 0 0 _ i0 (fun _ h => absurd h (Nat.not_lt_zero _)) hm

section
variable {l : Fin 4} {tr : TreeN l.val}

theorem layout_leaf (hb : PkG.Below v (.ht l tr) c)
    {k i n : Nat} (hk : k < htHeight l.val) (hn : n < mNonce l.val)
    (ht : k = 0 ∨ k = 1 ∧ htDeep l.val ≤ 2*i) (hi : leafAtIdx l.val k i < htN l.val) :
    fixedLeaf v (c.ask k i n (c.lv k i).1 (c.lv k i).2) ≠ none := by
  rw [hb.ask _ hk]
  simp only [ctxOf,htCtx,if_pos ht]
  exact ne_of_eq_of_ne (fixedLeaf_eq v l tr ⟨_,hi⟩ ⟨_,hn⟩) (by simp)

theorem layout_node (hb : PkG.Below v (.ht l tr) c)
    {k i : Nat} (h : (STree.ht l tr).HasNode k i) (a b : Node) :
    decoded (c.ask k i 0 a b) = (a,b) := by
  let z : NodeCall := ⟨.ht l tr,k,i,0,a,b⟩
  have he : c.ask k i 0 a b = z.q := by
    rw [hb.ask _ h.1]
    have hn : ¬ (k = 0 ∨ k = 1 ∧ htDeep l.val ≤ 2*i) := by obtain ⟨_,_,hi⟩ := h; omega
    simp only [z,NodeCall.q,STree.ask,ctxOf,htCtx,if_neg hn]
  rw [he,decoded,PkG.nodeFrame_q (c := z) ⟨h,Nat.zero_lt_one,fun _ => rfl⟩]

theorem layout_aux {l : Fin 4} {tr : TreeN l.val} (hb : PkG.Below v (.ht l tr) c) :
    ∀ k d i, k+d = htHeight l.val → 0 < d → i < 2^d → (k = 0 → i < htDeep l.val) →
      Layout v c (shape l.val (htDeep l.val) k d i) k i
  | 0,d,i,e,hd,hi,hl => by
    have := (PkG.ht_sizes l).2.1
    rw [shape,if_neg (show l.val ≠ 4 from l.isLt.ne)]
    intro n hn
    exact layout_leaf hb (by omega) hn (.inl rfl) (by simp only [leafAtIdx,if_true]; exact (hl rfl).trans_le this)
  | k+1,d,i,e,hd,hi,_ => by
    obtain ⟨_,_,hh,hs,h2⟩ := PkG.ht_sizes l
    have hp : 2^(d+1) = 2*2^d := pow_succ' _ _
    rw [shape]
    split
    · rename_i h; obtain ⟨_,rfl,h⟩ := h
      rw [show d = htHeight l.val-1 by omega] at hi
      intro n hn
      apply layout_leaf hb (by omega) hn (.inr ⟨rfl,h⟩)
      simp only [leafAtIdx, Nat.one_ne_zero,if_false]; omega
    · rename_i h; have h' : k = 0 → 2*i < htDeep l.val := fun hk => Nat.lt_of_not_ge (fun ge => h ⟨l.isLt.ne,hk,ge⟩)
      refine ⟨layout_node hb ⟨by omega,by rw [show htHeight l.val - (k+1) = d by omega]; exact hi,by omega⟩,?_,?_⟩
      · exact layout_aux hb k (d+1) _ (by omega) (by omega) (by omega) (by intro hk; have := h' hk; omega)
      · exact layout_aux hb k (d+1) _ (by omega) (by omega) (by omega) (by intro hk; have := h' hk; omega)

theorem layout_top {l : Fin 4} {tr : TreeN l.val} (hb : PkG.Below v (.ht l tr) c) :
    BelowRoot v c (htShape l.val) (htHeight l.val) := by
  obtain ⟨ha,_,hh,_⟩ := PkG.ht_sizes l
  obtain ⟨m,hm⟩ : ∃ m, htHeight l.val = m+1 := ⟨htHeight l.val-1,by omega⟩
  rw [htShape,hm,shape,if_neg (by omega)]
  exact ⟨layout_aux hb m 1 0 (by omega) (by decide) (by decide) (by omega),
    layout_aux hb m 1 1 (by omega) (by decide) (by decide) (by omega)⟩

theorem decoded_msg (f : WotsLeaf) (a b : Node) : decoded (msgQ f a b) = (a,b) := by
  have hn := (PkG.no_circuit (q := msgQ f a b) (by rw [Unsent4.msg_tag]; decide)).2.1
  rw [decoded,hn,msgQ,PkG.wotsFrame_wotsQuery _ (by decide)]
  rfl

theorem up_trace (f : WotsLeaf) (he : f.sub = STree.ht l tr) (hq : fixedLeaf v q = none)
    (hm : q ∈ asked h (realU (skipOK f.l.val) v f 0)) : ∃ qs, Source h q qs := by
  let C := ctxU f (ctxOf v f.sub)
  have hc : PkG.Below v f.sub C := by
    refine ⟨fun k hk => ?_,rfl⟩
    funext i n a b
    simp only [C,ctxU,upCtx,if_neg hk.ne]
  have hr : ∀ a b, decoded (C.ask f.sub.height 0 0 a b) = (a,b) := by
    intro a b
    rw [show C.ask f.sub.height 0 0 a b = msgQ f a b from Unsent4.ask_root ..,decoded_msg]
  refine full_trace (c := C) ?_ hq ?_ ?_ ?_ hr _ hm
  · unfold C ctxU; rw [he]; exact fun _ _ _ => rfl
  · rw [he] at hc ⊢; exact layout_top hc
  · unfold C ctxU
    rw [he]
    obtain ⟨hin,hfit⟩ := ask_ht _ _ l.isLt (PkACD.tree_lt l.val tr) (leafVals v l tr)
    obtain ⟨_,_,_,ht⟩ := okb_sound (ok_ht _ l.isLt).1
    refine Offer.inj_up (Offer.ht_tag _ _ _) hin ?_ _ _ _
    intro i n ha
    have e := (ha.anc hfit).2
    exact ⟨by simpa using e,(ht _ _ _ _ ha).2.2 (by unfold htHeight; split <;> decide)⟩
  · rw [he]; exact (ask_ht _ _ l.isLt (PkACD.tree_lt l.val tr) (leafVals v l tr)).2

theorem trace_tree (hq : fixedLeaf v q = none)
    (hm : q ∈ asked h (treeProg v (.ht l tr))) : ∃ qs, Source h q qs := by
  unfold treeProg at hm
  cases hu : (STree.ht l tr).up with
  | some f => rw [hu] at hm; exact up_trace f (up_some hu) hq hm
  | none =>
    rw [hu] at hm
    obtain ⟨hi,hf⟩ := ask_ht _ _ l.isLt (PkACD.tree_lt l.val tr) (leafVals v l tr)
    exact ⟨_,search_trace (c := ctxOf v (.ht l tr)) (fun _ _ _ => rfl) hq
      (layout_top (l := l) (tr := tr) ⟨fun _ _ => rfl,rfl⟩) hi hf hm⟩

end
section
variable {α : Type}

/-- Retain the query trace as an output so the joint law of the leaf
bank and the remaining memoized answers applies to every attempt. -/
noncomputable def logCalls : OracleComp HashSpec α → List Query → OracleComp HashSpec (List Query) :=
  OracleComp.construct (fun _ ks => pure ks) fun q _ next ks =>
    (liftM (HashSpec.query q) : OracleComp HashSpec (BitVec 256)) >>= fun a => next a (q::ks)

theorem log_run (C : Memo.Fixed) (f : Nat → Memo.Raw) (p : OracleComp HashSpec α)
    (ks acc : List Query) :
    (Memo.run C f (logCalls p acc) ks).out = (Memo.run C f p ks).tape.reverse ++ acc := by
  induction p using OracleComp.inductionOn generalizing ks acc with
  | pure => rfl
  | query_bind q g ih =>
    change (Memo.run C f (logCalls (g (Memo.answer C f ks q)) (q :: acc)) (Memo.insert C ks q)).out =
      (q :: (Memo.run C f (g (Memo.answer C f ks q)) (Memo.insert C ks q)).tape).reverse ++ acc
    rw [ih,List.reverse_cons,List.append_assoc]; rfl

theorem log_asked (p : OracleComp HashSpec α) (acc : List Query) :
    asked h (logCalls p acc) = asked h p := by
  induction p using OracleComp.inductionOn generalizing acc with
  | pure => rfl
  | query_bind q g ih => exact congrArg (q :: ·) (ih (h q) (q::acc))

theorem mem_tape (C : Memo.Fixed) (f : Nat → Memo.Raw) (p : OracleComp HashSpec α)
    (ks : List Query) (hm : q ∈ (Memo.run C f p ks).keys) :
    q ∈ ks ∨ q ∈ (Memo.run C f p ks).tape := by
  induction p using OracleComp.inductionOn generalizing ks with
  | pure => exact .inl hm
  | query_bind r g ih =>
    erw [Memo.query] at hm ⊢
    rcases ih _ (Memo.insert C ks r) hm with hk | hk
    · simp [Memo.insert] at hk
      split at hk
      · exact .inl hk
      · simp at hk
        exact hk.imp_right fun h => List.mem_cons.mpr (.inl h)
    · exact .inr (List.mem_cons_of_mem _ hk)

end

variable {l : Fin 4} {tr : TreeN l.val}
local notation "T" => STree.ht l tr

theorem room (v : CircuitVals) (C : Memo.Fixed) :
    Memo.Room (logCalls (treeProg v T) []) C 0 := by
  intro H _
  rw [zero_add,log_asked,treeProg]
  cases hu : (T).up with
  | some w =>
    exact (Signer.fullU_calls H _ _ (Memo.weight w.sub)
      (Bud.one_up (Memo.one v w.sub) _ _ _ _) (Memo.weigh H v w.sub) _ _).trans (Memo.room w.sub)
  | none =>
    have hb : ∀ l : Fin 4, (htShape l.val).hard ≤ TIMES := by decide +kernel
    exact (search2_calls H (ctxOf v T) (fun _ _ _ => rfl) _ _).trans (hb l)

variable [Fintype Site]

theorem fresh_log (v : CircuitVals) :
    𝒮[do let x ← $ᵗ Leak.LeafDraw
         let f ← $ᵗ Strm
         pure (treeRun (Leak.refresh v x) f T).tape.reverse] =
    𝒮[do let f ← $ᵗ Strm
         pure (Memo.run (fun _ => none) (stream f) (treeProg v T) []).tape.reverse] := by
  have he := Leak.joint_law v (logCalls (treeProg v T) [])
  rw [Leak.run'_law _ _ (room v _)] at he
  simp only [log_run,List.append_nil] at he
  refine Eq.trans ?_ he.symm
  refine evalSPMF_bind_congr' _ fun g => ?_
  rw [Leak.run'_law _ _ (room v _)]
  have he' : treeProg (Leak.refresh v g) T = treeProg v T := by
    simp only [treeProg,realU,srchM,Leak.refresh_ctx]
  simp only [log_run,List.append_nil,treeRun,he']

theorem log_event (v : CircuitVals) (q : Query) :
    pr (fun x : Draw => q ∈ (treeRun (Leak.refresh v x.1) x.2 T).tape) =
      Pr[fun f => q ∈ (Memo.run (fun _ => none) (stream f) (treeProg v T) []).tape | $ᵗ Strm] := by
  have he := probEvent_congr' (p := fun xs => q ∈ xs) (q := fun xs => q ∈ xs)
    (fun _ _ => Iff.rfl) (fresh_log (l := l) (tr := tr) v)
  simp only [probEvent_bind_eq_expectedValue,probEvent_pure,List.mem_reverse] at he
  refine Eq.trans ?_ (he.trans ?_)
  swap
  · rw [probEvent_eq_tsum_ite,expectedValue_def]
    exact tsum_congr fun f => by split_ifs <;> simp only [mul_zero,mul_one]
  rw [pr_prod,S2795.Red.Gen.ev_uniform,mul_comm,← div_eq_mul_inv]
  refine congrArg (· / _) (Finset.sum_congr rfl fun g _ => ?_)
  rw [← CapU.pr_unif,probEvent_eq_tsum_ite,expectedValue_def]
  exact tsum_congr fun f => by split_ifs <;> simp only [mul_zero,mul_one]

end ShrincsGolfCandidate.S2769.Red.PkF.HT.Trace

namespace ShrincsGolfCandidate.S2769.Red.PkF.HT.Trace
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open S2795.Red (Gen.Free Gen.prob_uniform Gen.prob_unif)
open S2795.BudF (pr pr_mono pr_false)
open scoped ENNReal
attribute [local instance 10] Classical.propDecidable

def TwoIn (f : Strm) (a b : Node) :=
  ∃ i j : TimeN, i ≠ j ∧ merkleNodeOf (f i) = a ∧ merkleNodeOf (f j) = b

/-- Two answers of a uniform stream are independent. -/
theorem answers_unif {i j : TimeN} (hij : i ≠ j) {A B : BitVec 256 → Prop} {a b : ℝ≥0∞} (hA : Pr[A | $ᵗ BitVec 256] ≤ a) (hB : Pr[B | $ᵗ BitVec 256] ≤ b) :
    Pr[fun f : Strm => A (f i) ∧ B (f j) | $ᵗ Strm] ≤ a * b := by
  have F : Gen.Free (Ω := Strm) (fun _ => True) (fun f => (f i, f j)) fun f u => Function.update (Function.update f i u.1) j u.2 := by
    refine ⟨fun f u => ?_, fun f u u' => ?_, fun f => ?_, fun _ _ _ => trivial⟩
    · rw [Function.update_of_ne hij, Function.update_self, Function.update_self]
    · rw [Function.update_comm hij, Function.update_idem, Function.update_comm hij.symm, Function.update_idem]
    · rw [Function.update_eq_self, Function.update_eq_self]
  refine le_trans (le_of_eq ?_) (F.pair_le ⟨fun _ => 0, trivial⟩ hA hB)
  rw [Gen.prob_uniform, Gen.prob_unif, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ : Strm => trivial)]
  simp only [true_and]

theorem union_one {Ω : Type} (m : ProbComp Ω) {n : Nat} (P : Fin n → Ω → Prop) {a : ℝ≥0∞}
    (h : ∀ i, Pr[P i | m] ≤ a) : Pr[fun w => ∃ i, P i w | m] ≤ n * a := by
  refine ((probEvent_mono fun w _ hw => ?_).trans (Bgs4.Ext2899.R97.probEvent_exists_range_le' m
    (fun k w => ∃ hk : k < n, P ⟨k, hk⟩ w) n)).trans ?_
  · obtain ⟨i, hi⟩ := hw; exact ⟨i.val, i.isLt, i.isLt, hi⟩
  · refine (Finset.sum_le_card_nsmul _ _ a fun k hk => ?_).trans (by rw [Finset.card_range, nsmul_eq_mul])
    exact (probEvent_mono fun w _ hw => hw.2).trans (h ⟨k, Finset.mem_range.1 hk⟩)

theorem two_unif (a b : Node) : Pr[fun f : Strm => TwoIn f a b | $ᵗ Strm] ≤ mG := by
  have h : Pr[fun f : Strm => TwoIn f a b | $ᵗ Strm] ≤ TIMES * (TIMES * (mM * mM)) := by
    refine union_one _ _ fun i => union_one _ _ fun j => ?_
    by_cases hij : i = j
    · rw [probEvent_eq_zero_iff.mpr fun w _ h => h.1 hij]; exact bot_le
    · exact (probEvent_mono fun w _ h => h.2).trans (answers_unif hij
        (A := fun x => merkleNodeOf x = a) (B := fun x => merkleNodeOf x = b)
        (J3.Mass.mass_mM a) (J3.Mass.mass_mM b))
  exact h.trans_eq (by unfold mG; ring)

theorem avoid (a b : Node) : ∃ z : BitVec 256, merkleNodeOf z ≠ a ∧ merkleNodeOf z ≠ b := by
  have h01 : merkleNodeOf 0 ≠ merkleNodeOf 1 := by decide +kernel
  have h02 : merkleNodeOf 0 ≠ merkleNodeOf 2 := by decide +kernel
  have h12 : merkleNodeOf 1 ≠ merkleNodeOf 2 := by decide +kernel
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  grind

variable {l : Fin 4} {tr : TreeN l.val}
local notation "T" => STree.ht l tr
open S2795.Red (asked)

/-- A failed lazy phase can be extended to a batch log. Assign a
value avoiding both targets to every unread key before applying the
log argument. Consequently both witnesses were actually read. -/
theorem two_of_tape (f : Strm) (v : CircuitVals) (q : Query) (hq : fixedLeaf v q = none)
    (ht : q ∈ (Memo.run (fun _ => none) (stream f) (treeProg v T) []).tape) :
    TwoIn f (decoded q).1 (decoded q).2 := by
  classical
  let p := treeProg v T
  let empty : Memo.Fixed := fun _ => none
  let r := Memo.run empty (stream f) p []
  obtain ⟨z,hx,hy⟩ := avoid (decoded q).1 (decoded q).2
  let H : Hash := fun a => if a ∈ r.keys then stream f (r.keys.idxOf a) else z
  have hn : r.keys.Nodup := Memo.distinct empty _ _ [] (by simp)
  have he : asked H p = r.tape := by
    refine (Memo.replay empty (stream f) p [] H (fun _ _ _ e => nomatch e) ?_).2
    intro i a ha
    have hm : a ∈ r.keys := List.mem_of_getElem? ha
    change r.keys[i]? = some a at ha
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp ha
    simp only [H,if_pos hm,hn.idxOf_getElem]
  have hl : r.keys.length ≤ TIMES := by
    have hb := room (l := l) (tr := tr) v empty H (by intro a b h; cases h)
    rw [zero_add,log_asked,he] at hb
    exact (Memo.length empty (stream f) p []).trans (by simpa using hb)
  obtain ⟨_,x,_,y,_,hne,eq⟩ := trace_tree (l := l) (tr := tr) (h := H) hq
    (by rw [he]; exact ht)
  obtain ⟨ex,ey⟩ := Prod.ext_iff.mp eq
  have ax : x ∈ r.keys := by by_contra e; rw [show H x = z from if_neg e] at ex; exact hx ex
  have ay : y ∈ r.keys := by by_contra e; rw [show H y = z from if_neg e] at ey; exact hy ey
  refine ⟨⟨_,(List.idxOf_lt_length_iff.mpr ax).trans_le hl⟩,
    ⟨_,(List.idxOf_lt_length_iff.mpr ay).trans_le hl⟩,?_,?_,?_⟩
  · intro e
    have hi : r.keys.idxOf x = r.keys.idxOf y := congrArg (fun i : TimeN => i.val) e
    apply hne
    exact Option.some.inj ((List.getElem?_idxOf ax).symm.trans
      ((congrArg (fun i => r.keys[i]?) hi).trans (List.getElem?_idxOf ay)))
  · have eq : H x = f ⟨_,(List.idxOf_lt_length_iff.mpr ax).trans_le hl⟩ :=
      (if_pos ax).trans (congrArg f (Fin.ext
        (Nat.mod_eq_of_lt ((List.idxOf_lt_length_iff.mpr ax).trans_le hl))))
    rwa [eq] at ex
  · have eq : H y = f ⟨_,(List.idxOf_lt_length_iff.mpr ay).trans_le hl⟩ :=
      (if_pos ay).trans (congrArg f (Fin.ext
        (Nat.mod_eq_of_lt ((List.idxOf_lt_length_iff.mpr ay).trans_le hl))))
    rwa [eq] at ey

variable [Fintype Site]

/-- Any given first-read key in an HT search costs at most the two-input price. -/
theorem fresh (l : Fin 4) (tr : TreeN l.val) (q : Query) (v : CircuitVals) :
    pr (fun x : Draw => q ∈ callsOf (Leak.refresh v x.1) x.2 (.ht l tr)) ≤ mG := by
  by_cases hn : fixedLeaf v q = none
  · refine le_trans (pr_mono ?_) ((log_event (l := l) (tr := tr) v q).trans_le ?_)
    · exact fun x hx => (mem_tape _ _ _ [] hx).resolve_left (by simp)
    · exact (probEvent_mono fun f _ hf => two_of_tape f v q hn hf).trans (two_unif ..)
  · refine le_trans (b := pr (fun _ : Draw => False)) (pr_mono ?_) (pr_false.trans_le bot_le)
    intro x hx
    have he := Memo.callsOf_fresh hx
    rw [Leak.slot_eq] at he
    apply hn
    rw [← refresh_self v,Leak.slot_eq]
    cases hs : Leak.slot v q <;> simp_all

end ShrincsGolfCandidate.S2769.Red.PkF.HT.Trace
