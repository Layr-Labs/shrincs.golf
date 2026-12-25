-- Modified 2026-12-18 by Kasimir for paired history and actual rank decisions.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedPkESite
import ShrincsGolfCandidate.Match.RedBillLaw4
set_option debug.skipKernelTC true

/-! Regular guesses in the detached experiment. An eighth read uses
the actual depth-three input pair, even on a failed search. Only the
remaining single hidden coordinate needs to be guessed. -/
namespace ShrincsGolfCandidate.S2769.Red.PkF
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (Gen.Free decodeBy_spec prfMsgFrame
  probEvent_uniform_skSeed_le probEvent_uniform_skPrf_le)
open PkE (nC nS)
open J8 (regular mergeFrameR1 seedExtra)
open J4 (baseGuess halfBadCharge)
open scoped ENNReal

variable {sd : List PairedVerify.Item} {sw : Words} {w0 w : Plant} {q : Query} {y : BitVec 256}

theorem key_hidden {A : SecretKey → Prop} {a : ℝ≥0∞}
    (hA : Pr[A | $ᵗ BitVec 256] ≤ a) : Pr[fun w => A w.key | rem sd sw w0] ≤ a := by
  have F : Gen.Free (U := BitVec 256) (Seen sd sw w0) (fun w => w.key)
      fun w u => { w with key := u } := by
    refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ => rfl,fun b k h => h.trans ?_⟩
    exact Shift.seen (a := b) (b := {b with key := k}) ⟨rfl,fun _ _ _ _ => rfl⟩
      rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun s _ _ => Eq.refl (siteValue b.av s))
  exact F.prob_le _ hA

theorem keys_class {v u : CircuitVals} {ks js : List Query} (h : Keys v u ks js)
    (hq : q ∈ ks) : Stable q ∨ ∃ a : Tip, q = (a.node v).q := by
  induction h with
  | nil => cases hq
  | cons he _ ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · cases he with
      | same hs => exact .inl hs
      | tip a => exact .inr ⟨a,rfl⟩
    · exact ih hq

theorem eighth_inputs {c : NodeCall} (hc : c.Ok) (hk : c.k = 0)
    (he : EarlyNode sd sw c w) :
    ∃ u, c.t.inputs c.k c.i = some u ∧
      (labelNode w.vals u.1,labelNode w.vals u.2) = (c.a,c.b) := by
  have hs : SameLeaves w.vals w.vals := fun _ _ _ _ => rfl
  rcases keys_class (replay hs c.t (w.sr c.t)).2.1 he.1 with h | ⟨a,ha⟩
  · exact (h.2 _ (PkG.nodeFrame_q hc) hk).elim
  obtain rfl := PkACD.nodeCall_inj hc (a.ok _) ha
  refine ⟨STree.eighth a.p a.i a.hi,?_,?_⟩
  · change (STree.fts a.p).inputs 0 a.i = _
    rw [STree.inputs,dif_pos ⟨rfl,a.hi⟩]
  · change _ = (ownerTops w.vals a.p).getD a.i 0
    rw [ownerTops,List.getD_eq_getElem _ _ (by simpa using a.hi),List.getElem_map,List.getElem_finRange]; rfl

theorem eighth_hidden {c : NodeCall} (hc : c.Ok) (hk : c.k = 0) :
    Pr[EarlyNode sd sw c | rem sd sw w0] ≤ nC := by
  by_cases he : ∃ w, EarlyNode sd sw c w
  swap
  · rw [probEvent_eq_zero_iff.mpr fun w _ h => he ⟨w,h⟩]; exact bot_le
  obtain ⟨w,hw⟩ := he
  obtain ⟨u,hu,_⟩ := eighth_inputs hc hk hw
  have eq (b : Plant) (h : EarlyNode sd sw c b) :
      (labelNode b.vals u.1,labelNode b.vals u.2) = (c.a,c.b) := by
    obtain ⟨u',hu',e⟩ := eighth_inputs hc hk h
    obtain rfl := Option.some.inj (hu'.symm.trans hu)
    exact e
  have hd : ¬ Disclosed sd sw u.1 ∨ ¬ Disclosed sd sw u.2 := by
    by_cases hp : Pub sd sw c.t
    · have h := hw.2
      have hl : ¬ LowOpen sd sw c.t c.k c.i := by
        intro hl
        cases ht : c.t <;> simp only [ht,hk] at h hp hl <;> exact h ⟨hp,hl⟩
      exact not_and_or.mp fun hh => hl fun v hv => Option.some.inj (hu.symm.trans hv) ▸ hh
    · exact .inl (PkE.low_hidden hp hu).1
  obtain ⟨pos,ht,hi,hk',rfl⟩ := PkE.inputs_cases hu
  rcases hd with hd | hd
  · refine (probEvent_mono fun b _ h => congrArg Prod.fst (eq b h)).trans ?_
    exact PkE.site_hidden (s := .bgsEdge ..) trivial hd c.a
  · refine (probEvent_mono fun b _ h => congrArg Prod.snd (eq b h)).trans ?_
    exact PkE.site_hidden (s := .bgsEdge ..) trivial hd c.b


theorem finish_zero (h : Hash) (p o d i : Nat) (x : Node) :
    (evalWithAnswerFn h (ftsChainSaveM 16 p 0 o d i 0 x)).1 =
      evalWithAnswerFn h (ftsChainM p 0 o d i 0 (cap 0 d) x) := by
  simp only [ftsChainSaveM,show CodeW.capAt 16 o 0 d = cap 0 d from rfl,Nat.sub_zero,evalWithAnswerFn_bind,evalWithAnswerFn_pure,
    show ∀ y, ftsChainM p 0 o d i (cap 0 d) 0 y = pure y from fun _ => rfl]

/-- The selected values at the three private levels are exactly the
last guard outputs. This uses the private final memo, including repeats. -/
theorem end_eighth (p : PosN) (o i : Nat) (ho : o < posU p.val) (hi : i < 8)
    {x : VT} (he : w.selected (.fts p) 0 (8*o+i) = some x) :
    w.guardAt p o 2 i (cap 0 2) = some x.val := by
  have hj : 8*o+i < 8 * posU p.val := by omega
  have hu : 8*o+i < 2^(posULog p.val+3-0) := by
    rw [Nat.sub_zero,pow_add,Nat.mul_comm (2^posULog p.val)]; exact hj
  obtain ⟨s,hS,hg⟩ := fts_selected w p 0 _ (Nat.zero_lt_succ _) hu he
  obtain ⟨x,n,m,rfl,_⟩ := low w p _ hj he
  cases s with
  | join => exact hg.elim
  | tip =>
    have hv := congrArg Prod.fst hg.2
    let ab := (ownerTops w.vals p).getD (8*o+i) 0
    change x = (evalWithAnswerFn (w.searchHash (.fts p))
      (ftsChainSaveM 16 p.val 0 ((8*o+i)/8) 2 ((8*o+i)%8) 0 (chainNodeOf (w.searchHash (.fts p)
        ((STree.fts p).ask 0 (8*o+i) n ab.1 ab.2))))).1 at hv
    rw [show (8*o+i)/8 = o by omega,show (8*o+i)%8 = i by omega,finish_zero] at hv
    simp only [Plant.guardAt,Plant.start,Plant.input,show 2^(2+1) = 8 by decide,
      Nat.sub_self,he,Option.bind_some,SignU.low_inputs _ _ hj,Option.map_some]
    exact congrArg some hv.symm

theorem end_quarter (p : PosN) (o i : Nat) (ho : o < posU p.val) (hi : i < 4)
    {x : VT} (he : w.selected (.fts p) 1 (4*o+i) = some x) :
    w.guardAt p o 1 i (cap 0 1) = some x.val := by
  have hu : 4*o+i < 2^(posULog p.val+3-1) := by
    rw [show posULog p.val+3-1 = posULog p.val+2 by omega,pow_add,Nat.mul_comm (2^posULog p.val)]
    change 4*o+i < 4 * posU p.val; omega
  obtain ⟨s,hS,hg⟩ := fts_selected w p 1 _ (by omega) hu he
  cases s with
  | tip => exact absurd hS.2 (by decide)
  | join =>
    cases x with
    | low => exact hg.elim
    | up x l r m =>
      have hv := congrArg Prod.fst hg.2.1
      change x = (evalWithAnswerFn (w.searchHash (.fts p))
        (ftsChainSaveM 16 p.val 0 ((4*o+i)/4) 1 ((4*o+i)%4) 0 (chainNodeOf (w.searchHash (.fts p)
          ((STree.fts p).ask 1 (4*o+i) 0 l.val r.val))))).1 at hv
      rw [show (4*o+i)/4 = o by omega,show (4*o+i)%4 = i by omega,finish_zero] at hv
      simp only [Plant.guardAt,Plant.start,Plant.input,show 2^(1+1) = 4 by decide,
        show 2-1 = 1 by decide,he,Option.bind_some,madeOf,Option.map_some]
      exact congrArg some hv.symm

theorem end_half (p : PosN) (o i : Nat) (ho : o < posU p.val) (hi : i < 2)
    {x : VT} (he : w.selected (.fts p) 2 (2*o+i) = some x) :
    w.guardAt p o 0 i (cap 0 0) = some x.val := by
  have hu : 2*o+i < 2^(posULog p.val+3-2) := by
    rw [show posULog p.val+3-2 = posULog p.val+1 by omega,pow_succ']
    change 2*o+i < 2 * posU p.val; omega
  obtain ⟨s,hS,hg⟩ := fts_selected w p 2 _ (by omega) hu he
  cases s with
  | tip => exact absurd hS.2 (by decide)
  | join =>
    cases x with
    | low => exact hg.elim
    | up x l r m =>
      have hv := congrArg Prod.fst hg.2.1
      change x = (evalWithAnswerFn (w.searchHash (.fts p))
        (ftsChainSaveM 16 p.val 0 ((2*o+i)/2) 0 ((2*o+i)%2) 0 (chainNodeOf (w.searchHash (.fts p)
          ((STree.fts p).ask 2 (2*o+i) 0 l.val r.val))))).1 at hv
      rw [show (2*o+i)/2 = o by omega,show (2*o+i)%2 = i by omega,finish_zero] at hv
      simp only [Plant.guardAt,Plant.start,Plant.input,show 2^(0+1) = 2 by decide,
        Nat.sub_zero,he,Option.bind_some,madeOf,Option.map_some]
      exact congrArg some hv.symm

theorem children {p : PosN} {k i n : Nat} {x y : Node}
    (hk : k+1 < posULog p.val+3) (he : w.input (.fts p) (k+1) i = some (n,x,y)) :
    ∃ l r, w.selected (.fts p) k (2*i) = some l ∧ w.selected (.fts p) k (2*i+1) = some r ∧
      x = l.val ∧ y = r.val := by
  obtain ⟨t,ht,ht'⟩ := Option.bind_eq_some_iff.mp he
  cases t with
  | low => simp [madeOf,STree.inputs] at ht'
  | up v l r m =>
    simp only [madeOf,Option.some.injEq,Prod.mk.injEq] at ht'
    obtain ⟨a,ha,ha'⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨hl,hr⟩ := PkH.sub_child (p := a) (k := k) (i := i) (l := l) (r := r)
      (v := v) (m := m) hk ha'
    refine ⟨l,r,?_,?_,ht'.2.1.symm,ht'.2.2.symm⟩ <;>
      simp only [Plant.selected,chosenA,ha,Option.bind_some] <;> assumption


theorem ends {s : PairSite} {n : Nat} {x y : Node}
    (he : w.input (.fts s.pos) s.k s.i = some (n,x,y)) :
    w.guardAt s.pos s.owner.val s.depth.val (2*s.idx.val) (cap 0 s.depth.val) = some x ∧
    w.guardAt s.pos s.owner.val s.depth.val (2*s.idx.val+1) (cap 0 s.depth.val) = some y := by
  obtain ⟨p,o,d,i⟩ := s
  have ho : o.val < posU p.val := o.isLt
  have hu : 3 < posULog p.val+3 := by unfold posULog; omega
  fin_cases d
  · have eq : i.val = 0 := by have hi := i.isLt; change i.val < 1 at hi; omega
    change w.input (.fts p) 3 (1*o.val+i.val) = _ at he
    rw [eq,one_mul,Nat.add_zero] at he
    obtain ⟨l,r,hl,hr,rfl,rfl⟩ := children (k := 2) hu he
    simp only [eq,Nat.mul_zero]
    exact ⟨end_half p _ 0 ho (by decide) hl,end_half p _ 1 ho (by decide) hr⟩
  · have hi : i.val < 2 := i.isLt
    change w.input (.fts p) 2 (2*o.val+i.val) = _ at he
    obtain ⟨l,r,hl,hr,rfl,rfl⟩ := children (k := 1) (by omega) he
    rw [show 2*(2*o.val+i.val) = 4*o.val+2*i.val by omega] at hl hr
    rw [Nat.add_assoc] at hr
    exact ⟨end_quarter p o.val (2*i.val) ho (by omega) hl,
      end_quarter p o.val (2*i.val+1) ho (by omega) hr⟩

  · have hi : i.val < 4 := i.isLt
    change w.input (.fts p) 1 (4*o.val+i.val) = _ at he
    obtain ⟨l,r,hl,hr,rfl,rfl⟩ := children (k := 0) (by omega) he
    rw [show 2*(4*o.val+i.val) = 8*o.val+2*i.val by omega] at hl hr
    rw [Nat.add_assoc] at hr
    exact ⟨end_eighth p o.val (2*i.val) ho (by omega) hl,
      end_eighth p o.val (2*i.val+1) ho (by omega) hr⟩

/-- The nonce is forced to zero at all three private pair levels. -/
theorem pair_site {c : NodeCall} (hc : c.Ok) {p : PosN} (ht : c.t = .fts p)
    (hk : c.k = 1 ∨ c.k = 2 ∨ c.k = 3) :
    ∃ s : PairSite, c = s.node (c.a,c.b) := by
  obtain ⟨t,k,i,n,a,b⟩ := c
  change t = _ at ht; subst t
  change k = _ ∨ k = _ ∨ k = _ at hk
  have hn := hc.2.2 (by simp [STree.inputs,show k ≠ 0 by omega])
  change n = 0 at hn; subst n
  have hi : i < 2^(posULog p.val+3-k) := hc.1.2
  rcases hk with rfl | rfl | rfl
  · rw [show posULog p.val+3-1 = posULog p.val+2 by omega,pow_add,Nat.mul_comm] at hi
    let o : OwnerN p.val 0 := ⟨i/4, by change i/4 < 2^posULog p.val; norm_num at hi; omega⟩
    refine ⟨⟨p,o,2,⟨i%4,Nat.mod_lt _ (by decide)⟩⟩,?_⟩
    simp [PairSite.node,PairSite.i,PairSite.k,o,show 4*(i/4)+i%4 = i by omega]
  · rw [show posULog p.val+3-2 = posULog p.val+1 by omega,pow_succ'] at hi
    let o : OwnerN p.val 0 := ⟨i/2, by change i/2 < 2^posULog p.val; omega⟩
    refine ⟨⟨p,o,1,⟨i%2,Nat.mod_lt _ (by decide)⟩⟩,?_⟩
    simp [PairSite.node,PairSite.i,PairSite.k,o,show 2*(i/2)+i%2 = i by omega]
  · rw [Nat.add_sub_cancel] at hi
    refine ⟨⟨p,⟨i,hi⟩,0,0⟩,?_⟩
    simp [PairSite.node,PairSite.i,PairSite.k]

/-- The remaining private-stream estimate includes a final value
for an incident pair and every earlier value for a guard read. -/
def GuardBound : Prop :=
  ∀ (sd : List PairedVerify.Item) (sw : Words) (w0 : Plant), SkipOk sw → SignedConsistent sd sw →
    ∀ (p : PosN) (o d i st : Nat) (x : Node), o < posU p.val → d < 3 →
      i < 2^(d+1) → st ≤ cap 0 d → ¬ CodeW.View.EdgeK (posU p.val) (hist sd p.val) 0 o d i st →
        Pr[fun w => w.guardAt p o d i st = some x | rem sd sw w0] ≤ nC

section
variable (guard : GuardBound)
include guard

theorem single (hk : SkipOk sw) (hc : SignedConsistent sd sw) (s : PairSite) (a : Node × Node)
    (hn : ¬ s.hidden sd) :
    Pr[fun w => s.masked .adversary sd w a | rem sd sw w0] ≤ nC := by
  have hi := s.idx.isLt
  have h0 : 2*s.idx.val+1 < 2^(s.depth.val+1) := by rw [pow_succ]; omega
  have bound := guard sd sw w0 hk hc s.pos s.owner.val s.depth.val
  by_cases hl : s.known sd 0
  · by_cases hr : s.known sd 1
    · refine le_trans (b := 0) (le_of_eq (probEvent_eq_zero_iff.mpr fun w _ e => ?_)) bot_le
      obtain ⟨_,_,_,_,hd | hd⟩ := e.2.2
      · exact hd.1 hl
      · exact hd.1 hr
    · refine (probEvent_mono fun w _ e => ?_).trans (bound _ _ a.2 s.owner.isLt s.depth.isLt h0 le_rfl hr)
      obtain ⟨_,x,y,he,hd | hd⟩ := e.2.2
      · exact (hd.1 hl).elim
      · rw [hd.2]; exact (ends (s := s) he).2
  · have hr := of_not_not fun h => hn ⟨hl,h⟩
    refine (probEvent_mono fun w _ e => ?_).trans (bound _ _ a.1 s.owner.isLt s.depth.isLt
      (show 2*s.idx.val < 2^(s.depth.val+1) by omega) le_rfl hl)
    obtain ⟨_,x,y,he,hd | hd⟩ := e.2.2
    · rw [hd.2]; exact (ends (s := s) he).1
    · exact (hd.1 hr).elim


theorem private_pair (hk : SkipOk sw) (hc : SignedConsistent sd sw)
    (hm : mergeFrameR1 q = none) (s : PairSite) (a : Node × Node) (hq : s.wire a = q)
    (he : ∀ w, regular w (sd,sw,q,y) → EarlyNode sd sw (s.node a) w) :
    Pr[fun w => regular w (sd,sw,q,y) | rem sd sw w0] ≤
      J4.nodeGuess w0 (s.node a) + halfBadCharge sd := by
  have mask (w) (h : regular w (sd,sw,q,y)) : s.masked .adversary sd w a :=
    (PairSite.masked_iff sw).mpr ⟨.inl rfl,he w h⟩
  by_cases hr : ∃ w, regular w (sd,sw,q,y)
  swap
  · rw [probEvent_eq_zero_iff.mpr fun w _ h => hr ⟨w,h⟩]; exact bot_le
  obtain ⟨w,h⟩ := hr
  have hn : ¬ s.hidden sd := fun e => h.2 hm (.inl ⟨s,a,hq,e,mask w h⟩)
  refine (probEvent_mono fun b _ g => mask b g).trans ((single guard hk hc s a hn).trans ?_)
  by_cases hz : s.depth.val = 0
  · have hb := PairSite.root_one_hidden hz (mask w h) hn
    rw [halfBadCharge,if_pos hb]
    exact le_add_self
  · have hd : 3 - s.depth.val < 3 := by omega
    simp [J4.nodeGuess,PairSite.node,PairSite.k,hd]

theorem fts (hk : SkipOk sw) (hc : SignedConsistent sd sw)
    (hm : mergeFrameR1 q = none) {c : NodeCall} (hn : nodeFrame q = some c)
    {p : PosN} (ht : c.t = .fts p) (he : ∀ w, regular w (sd,sw,q,y) → EarlyNode sd sw c w) :
    Pr[fun w => regular w (sd,sw,q,y) | rem sd sw w0] ≤ J4.nodeGuess w0 c + halfBadCharge sd := by
  obtain ⟨hok,heq⟩ := decodeBy_spec hn
  by_cases hl : c.k = 0
  · refine (probEvent_mono fun w _ h => he w h).trans ((eighth_hidden hok hl).trans ?_)
    simp [J4.nodeGuess,ht,hl]
  by_cases hu : 4 ≤ c.k
  · rw [probEvent_eq_zero_iff.mpr fun w _ h => regular_top_false hm h hn ht hu (he w h)]
    exact bot_le
  obtain ⟨s,hs⟩ := pair_site hok ht (by omega)
  rw [hs] at he heq ⊢
  exact private_pair guard hk hc hm s _ ((PairSite.node_wire _ _).symm.trans heq) he

open Classical in
theorem private_guard (hk : SkipOk sw) (hc : SignedConsistent sd sw)
    (he : ∀ w, regular w (sd,sw,q,y) → ∃ a : GuardRead, a.q = q ∧ a.hidden sd w) :
    Pr[fun w => regular w (sd,sw,q,y) | rem sd sw w0] ≤
      if ∃ a : GuardRead, a.q = q then nC else 0 := by
  classical
  by_cases hr : ∃ w, regular w (sd,sw,q,y)
  swap
  · rw [probEvent_eq_zero_iff.mpr fun w _ h => hr ⟨w,h⟩]; exact bot_le
  obtain ⟨w,h⟩ := hr
  obtain ⟨a,ha,hd,_⟩ := he w h
  rw [if_pos (show ∃ a : GuardRead, a.q = q from ⟨a,ha⟩)]
  refine (probEvent_mono fun b _ e => ?_).trans
    (guard sd sw w0 hk hc a.pos _ _ _ _ a.x a.owner.isLt a.d.isLt a.i.isLt a.st.isLt.le hd)
  obtain ⟨g,hg,h'⟩ := he b e
  obtain rfl := GuardRead.q_inj (ha.trans hg.symm)
  exact h'.2

end


open S2795.BudF (pr)
open Classical

/-- Unconditioned two-child estimate, before revealing success. Both the
fixed leaves and the fresh stream belong to the same draw. -/
def HT.Fresh [Fintype Site] : Prop :=
  ∀ (l : Fin 4) (tr : TreeN l.val) (q : Query) (v : CircuitVals),
    pr (fun x : HT.Draw => q ∈ callsOf (Leak.refresh v x.1) x.2 (.ht l tr)) ≤ mG

section
variable [Fintype Site] (fresh : HT.Fresh)
include fresh

theorem word (hc : SignedConsistent sd sw) (hm : mergeFrameR1 q = none)
    {f : WotsLeaf} {n : Nat} {a b : Node} (hf : wotsFrame q = some (f,n,a,b))
    (he : ∀ w, regular w (sd,sw,q,y) → EarlyMsg sw f q (a,b) w) :
    Pr[fun w => regular w (sd,sw,q,y) | rem sd sw w0] ≤ J4.wordGuess w0 f := by
  by_cases hz : f.l.val = 0
  · rw [probEvent_eq_zero_iff.mpr fun w _ h => regular_zero_false hc hm h hf hz (he w h)]
    exact bot_le
  obtain ⟨l,tr,ht⟩ : ∃ l tr, f.sub = .ht l tr := by
    rw [WotsLeaf.sub,dif_neg hz]; exact ⟨_,_,rfl⟩
  exact (probEvent_mono fun w _ h => he w h).trans (msg_hidden hc f ht _ _ (fresh l tr q))

variable (guard : GuardBound)
include guard

/-- All the case splits for a regular check. The guard law is used
only at a single hidden value. Both-hidden reads and unpublished top
reads were removed by the definition of regular. -/
theorem other : OtherGuesses := by
  intro sd sw w0 q y hk hc hm
  have he (w) (h : regular w (sd,sw,q,y)) : J3.Guess w (sd,sw,q,y) := h.1
  cases hs : frame q with
  | some sx =>
    obtain ⟨s,xs⟩ := sx
    exact (PkE.regular_site hk hm hs).trans (add_le_add le_self_add le_rfl)
  | none =>
    refine le_trans (b := baseGuess w0 q + halfBadCharge sd) ?_ le_self_add
    simp only [baseGuess,J3.Guess,hs] at he ⊢
    cases hn : nodeFrame q with
    | some c =>
      simp only [hn] at he ⊢
      cases ht : c.t with
      | ht l tr =>
        exact (probEvent_mono fun w _ h => he w h).trans
          ((early_hidden hc ht (fresh l tr c.q)).trans le_self_add)
      | fts p => exact fts guard hk hc hm hn ht he
    | none =>
      refine le_trans ?_ le_self_add
      simp only [hn] at he ⊢
      cases hr : rootFrame q with
      | some r =>
        simp only [hr] at he
        rw [probEvent_eq_zero_iff.mpr fun w _ h => he w h]
      | none =>
        simp only [hr] at he ⊢
        rcases hp : prfAny q with _ | ⟨k,c⟩
        swap
        · simp only [hp] at he ⊢
          exact (probEvent_mono fun w _ h => he w h).trans
            (key_hidden (A := fun z => skSeedOf z = k) (probEvent_uniform_skSeed_le k))
        simp only [hp] at he ⊢
        rcases hu : prfMsgFrame q with _ | ⟨k,c⟩
        swap
        · simp only [hu] at he ⊢
          exact (probEvent_mono fun w _ h => he w h).trans
            (key_hidden (A := fun z => skPrfOf z = k) (probEvent_uniform_skPrf_le k))
        simp only [hu] at he ⊢
        rcases hw : wotsFrame q with _ | ⟨f,n,a,b⟩
        · simp only [hw] at he ⊢
          exact private_guard guard hk hc he
        · simp only [hw] at he ⊢
          exact word fresh hc hm hw he

theorem guess_laws : J8.GuessLaws := Red.guesses (other fresh guard)
end

theorem guesses_of_guard [Fintype Site] (guard : GuardBound) : J8.GuessLaws :=
  guess_laws HT.Trace.fresh guard
end ShrincsGolfCandidate.S2769.Red.PkF
