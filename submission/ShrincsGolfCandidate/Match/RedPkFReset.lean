-- Modified 2026-12-18 by Kasimir for paired history and actual rank decisions.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedPkFMenu
set_option debug.skipKernelTC true

/-! A coordinate reset at the physical producer of an intermediate or
final guard value. The competitors include unqueried candidates. The
original value is removed once per distinct node, even after aliases. -/
namespace ShrincsGolfCandidate.S2769.Red.PkF.Reset

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireBgsGuard)
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
open Gate38 (Raw Pair HalfIndex)
open scoped ENNReal
open Classical
noncomputable section

structure Place where
  p : PosN
  o : ℕ
  d : ℕ
  i : ℕ
  st : ℕ
  ho : o < posU p.val
  hd : d < 3
  hi : i < 2^(d+1)
  hs : st ≤ cap 0 d

namespace Place

variable (a : Place) (w : Plant)

def t := STree.fts a.p
def k := 2-a.d
def j := 2^(a.d+1)*a.o+a.i
def h := w.searchHash a.t
def c := ctxOf w.vals a.t
def atStep (s : ℕ) := w.guardAt a.p a.o a.d a.i s
def value := a.atStep w a.st
def input := w.input a.t a.k a.j
def seed (u : ℕ × Pair) := a.t.ask a.k a.j u.1 u.2.1 u.2.2
def walk (s : ℕ) (x : Node) :=
  evalWithAnswerFn (a.h w) (ftsChainM a.p.val 0 a.o a.d a.i 0 s x)

def ticket (n : HalfIndex) : Nat × Pair :=
  Menu.ticket (a.h w) (a.c w) a.k a.j n

def candidate (s : ℕ) (n : HalfIndex) : Node :=
  a.walk w s (chainNodeOf (a.h w (a.seed (a.ticket w n))))

theorem step_input {u} (hu : a.input w = some u) (s : ℕ) :
    a.atStep w s = some (a.walk w s (chainNodeOf (a.h w (a.seed u)))) := by
  change Option.map _ (Option.map _ (a.input w)) = _
  rw [hu]
  rfl

theorem has_input {x} (hx : a.value w = some x) : ∃ u, a.input w = some u := by
  cases e : a.input w with
  | none =>
    change Option.map _ (Option.map _ (a.input w)) = _ at hx
    rw [e] at hx
    cases hx
  | some u => exact ⟨_,rfl⟩

theorem width : a.j < 2^(posULog a.p.val+3-a.k) := by
  have he : posULog a.p.val+3-a.k = a.d+1+posULog a.p.val := by
    have := a.hd; unfold k; omega
  rw [he,pow_add]
  exact (Nat.add_lt_add_left a.hi _).trans_le
    (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ a.ho)

/-- The selected input and all losing reads use the same menu.
At a tip only the first nonce matters, and at a quarter only the first pair. -/
theorem eighth_selected (p : PosN) (i : ℕ) (hi : i < 8*posU p.val)
    {x : VT} (he : w.selected (.fts p) 0 i = some x) :
    ∃ n, Menu.eighth (w.searchHash (.fts p)) (ctxOf w.vals (.fts p)) i n = x.val := by
  have hu : i < 2^(posULog p.val+3-0) := by
    rw [Nat.sub_zero,pow_add,Nat.mul_comm]; exact hi
  obtain ⟨s,hS,hg⟩ := fts_selected w p 0 i (Nat.zero_lt_succ _) hu he
  obtain ⟨x,n,m,rfl,hn⟩ := low w p i hi he
  cases s with
  | join => exact hg.elim
  | tip => exact ⟨⟨n,hn⟩,(congrArg Prod.fst hg.2).symm⟩

theorem quarter_selected (p : PosN) (i : ℕ) (hi : i < 4*posU p.val)
    {x : VT} (he : w.selected (.fts p) 1 i = some x) :
    ∃ n, Menu.quarter (w.searchHash (.fts p)) (ctxOf w.vals (.fts p)) i n = x.val := by
  have hu : i < 2^(posULog p.val+3-1) := by
    rw [show posULog p.val+3-1 = posULog p.val+2 by omega,pow_add,Nat.mul_comm]; exact hi
  obtain ⟨s,hS,hg⟩ := fts_selected w p 1 i (by omega) hu he
  cases s with
  | tip => exact absurd hS.2 (by decide)
  | join =>
    cases x with
    | low => exact hg.elim
    | up x l r m =>
      have hc : w.input (.fts p) 1 i = some (0,l.val,r.val) := by
        rw [Plant.input,he]; rfl
      obtain ⟨_,_,hl,hr,h1,h2⟩ := children (k := 0) (by omega) hc
      obtain ⟨a,ha⟩ := eighth_selected w p _ (by omega) hl
      obtain ⟨b,hb⟩ := eighth_selected w p _ (by omega) hr
      refine ⟨(a,b),?_⟩
      simp only [Menu.quarter,ha,hb,← h1,← h2]
      exact (congrArg Prod.fst hg.2.1).symm

theorem ticket_of_input {u} (hu : a.input w = some u) : ∃ n, a.ticket w n = u := by
  have hj := a.width
  have hk : a.k < 3 := by unfold k; omega
  unfold input t at hu
  unfold ticket
  match he : a.k with
  | 0 =>
    rw [he,Nat.sub_zero,pow_add,Nat.mul_comm] at hj
    rw [he,Plant.input] at hu
    obtain ⟨x,hx,hs⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨x,n,m,rfl,hn⟩ := low w a.p a.j hj hx
    rw [SignU.low_inputs _ _ hj] at hs
    obtain rfl := Option.some.inj hs
    exact ⟨((⟨n,hn⟩,0),(0,0)),rfl⟩
  | b+1 =>
    rw [he,Plant.input] at hu
    obtain ⟨x,hx,hs⟩ := Option.bind_eq_some_iff.mp hu
    cases x with
    | low => simp [madeOf,STree.inputs] at hs
    | up x l r m =>
      rw [madeOf] at hs
      obtain rfl := Option.some.inj hs
      have hc : w.input (.fts a.p) (b+1) a.j = some (0,l.val,r.val) := by
        rw [Plant.input,hx]; rfl
      obtain ⟨_,_,hl,hr,h1,h2⟩ := children (by omega) hc
      rw [he] at hj
      have hb : b < 2 := by omega
      interval_cases b
      · change a.j < 2^(posULog a.p.val+2) at hj
        rw [pow_add,Nat.mul_comm] at hj
        change a.j < 4*posU a.p.val at hj
        obtain ⟨L,hL⟩ := eighth_selected w a.p _ (by omega) hl
        obtain ⟨R,hR⟩ := eighth_selected w a.p _ (by omega) hr
        exact ⟨((L,R),(0,0)),congrArg (Prod.mk 0) (Prod.ext (hL.trans h1.symm) (hR.trans h2.symm))⟩
      · change a.j < 2^(posULog a.p.val+1) at hj
        rw [pow_succ'] at hj
        change a.j < 2*posU a.p.val at hj
        obtain ⟨L,hL⟩ := quarter_selected w a.p _ (by omega) hl
        obtain ⟨R,hR⟩ := quarter_selected w a.p _ (by omega) hr
        exact ⟨(L,R),congrArg (Prod.mk 0) (Prod.ext (hL.trans h1.symm) (hR.trans h2.symm))⟩

def menu (s : ℕ) := Finset.univ.image (a.candidate w s)
def rivals := (a.menu w a.st).erase ((a.value w).getD 0)

theorem mem {x} (hx : a.value w = some x) : x ∈ a.menu w a.st := by
  obtain ⟨u,hu⟩ := a.has_input w hx
  obtain ⟨n,rfl⟩ := a.ticket_of_input w hu
  exact Finset.mem_image.mpr ⟨n,Finset.mem_univ _,Option.some.inj ((a.step_input w hu _).symm.trans hx)⟩

theorem card {x} (hx : a.value w = some x) : (a.rivals w).card ≤ 80 := by
  rw [rivals,hx,Option.getD_some]
  exact Gate38.rivals_le _ (a.mem w hx)

theorem walk_succ (x : Node) (s : ℕ) :
    a.walk w (s+1) x = chainNodeOf (a.h w
      (wireBgsGuard a.p.val 0 a.o a.d a.i s (a.walk w s x))) := by
  suffices hh : ∀ (m y), evalWithAnswerFn (a.h w)
      (ftsChainM a.p.val 0 a.o a.d a.i m (s+1) y) = chainNodeOf (a.h w
        (wireBgsGuard a.p.val 0 a.o a.d a.i (m+s) (evalWithAnswerFn (a.h w)
          (ftsChainM a.p.val 0 a.o a.d a.i m s y)))) by
    have he := hh 0 x
    rw [Nat.zero_add] at he
    exact he
  induction s with
  | zero =>
    intro m y
    rfl
  | succ s ih =>
    intro m y
    rw [ftsChainM,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,ih,ftsChainM,
      evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,show m+1+s = m+(s+1) by omega]

/-- The selected predecessor is a physical address, including step
zero where it is the half, quarter or eighth node, never a fixed HT leaf. -/
def producer : Query :=
  match a.st with
  | 0 => a.seed ((a.input w).getD (0,0,0))
  | s+1 => wireBgsGuard a.p.val 0 a.o a.d a.i s ((a.atStep w s).getD 0)

theorem produces {x} (hx : a.value w = some x) :
    chainNodeOf (a.h w (a.producer w)) = x := by
  obtain ⟨u,hu⟩ := a.has_input w hx
  have he := Option.some.inj ((a.step_input w hu _).symm.trans hx)
  rw [← he,producer]
  cases a.st with
  | zero => rw [hu]; rfl
  | succ s =>
    simp only [a.walk_succ]
    rw [a.step_input w hu]; rfl

theorem node_ok (n : HalfIndex) :
    NodeCall.Ok ⟨a.t,a.k,a.j,(a.ticket w n).1,(a.ticket w n).2.1,(a.ticket w n).2.2⟩ := by
  refine ⟨⟨?_,a.width⟩,?_,?_⟩
  · change 2-a.d < posULog a.p.val + 3; omega
  · change (a.ticket w n).1 < 3
    rw [ticket,Menu.ticket]; split_ifs
    · exact n.1.1.isLt
    all_goals exact Nat.zero_lt_succ _
  · intro hn
    change (a.ticket w n).1 = 0
    rw [ticket,Menu.ticket]; split_ifs <;> try rfl
    rename_i h
    have hh := a.width
    rw [h,Nat.sub_zero,pow_add,Nat.mul_comm] at hh
    change a.t.inputs a.k a.j = none at hn
    rw [h,t,STree.inputs,dif_pos ⟨rfl,hh⟩] at hn
    cases hn

theorem private_key {x} (hx : a.value w = some x) :
    fixedLeaf w.vals (a.producer w) = none := by
  have he : frame (a.producer w) = none := by
    rw [producer]
    cases hs : a.st with
    | zero =>
      obtain ⟨u,hu⟩ := a.has_input w hx
      obtain ⟨n,rfl⟩ := a.ticket_of_input w hu
      rw [hu]
      exact PkG.frame_node (a.node_ok w n)
    | succ s =>
      have hh := a.hs
      let g : GuardRead := ⟨a.p,⟨a.o,a.ho⟩,⟨a.d,a.hd⟩,⟨a.i,a.hi⟩,
        ⟨s,by change s < cap 0 a.d; omega⟩,(a.atStep w s).getD 0⟩
      exact g.frame_none
  simp [fixedLeaf,he]

def time : TimeN :=
  let keys := callsOf w.vals (w.sr a.t) a.t
  ⟨keys.idxOf (a.producer w) % TIMES,Nat.mod_lt _ (by decide)⟩

def get : Raw := w.sr a.t (a.time w)

def put (r : Raw) : Plant :=
  { w with sr := Function.update w.sr a.t (Function.update (w.sr a.t) (a.time w) r) }

theorem get_value {x} (hx : a.value w = some x) : chainNodeOf (a.get w) = x := by
  have hh := a.produces w hx
  rw [h,Plant.searchHash,Memo.oracle,Memo.answer,a.private_key w hx] at hh
  exact hh

theorem replace {r : Raw} (ht : a.time (a.put w r) = a.time w) :
    a.get (a.put w r) = r ∧ a.put (a.put w r) (a.get w) = w := by
  constructor
  · rw [get,ht]; simp [put]
  · unfold put at *
    rw [ht]
    simp [get]

/-- Once two candidates meet, the remaining physical guard reads
coincide. A tie at an intermediate step is therefore a final tie. -/
theorem merge {s : ℕ} {x y : Node} (he : a.walk w s x = a.walk w s y) :
    ∀ n, s ≤ n → a.walk w n x = a.walk w n y := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact he
  | succ n _ ih => rw [a.walk_succ,a.walk_succ,ih]

theorem save_log (v : CircuitVals) (p : PosN) (o d i : ℕ) (hd : d < 3) (hi : i < 2^(d+1))
    (u : Raw) :
    (ctxOf v (.fts p)).finish (2-d) (2^(d+1)*o+i) u =
      ftsChainSaveM 16 p.val 0 o d i 0 (chainNodeOf u) := by
  interval_cases d
  · change ftsChainSaveM 16 p.val 0 ((2*o+i)/2) 0 ((2*o+i)%2) 0 _ = _
    rw [show (2*o+i)/2 = o by omega,show (2*o+i)%2 = i by omega]
  · change ftsChainSaveM 16 p.val 0 ((4*o+i)/4) 1 ((4*o+i)%4) 0 _ = _
    rw [show (4*o+i)/4 = o by omega,show (4*o+i)%4 = i by omega]

  · change ftsChainSaveM 16 p.val 0 ((8*o+i)/8) 2 ((8*o+i)%8) 0 _ = _
    rw [show (8*o+i)/8 = o by omega,show (8*o+i)%8 = i by omega]

theorem finish (q : Query) :
    (Signer.finishAt (a.h w) (a.c w) a.k a.j q).1 =
      a.walk w (cap 0 a.d) (chainNodeOf (a.h w q)) := by
  rw [Signer.finishAt,c,t,k,j,save_log _ _ _ _ _ a.hd a.hi,finish_zero]
  rfl

theorem endpoint {v} (he : w.selected a.t a.k a.j = some v) :
    a.atStep w (cap 0 a.d) = some v.val := by
  have hi := a.hi
  have hd := a.hd
  rw [t,k,j] at he
  unfold atStep
  rcases (show a.d = 0 ∨ a.d = 1 ∨ a.d = 2 by omega) with e|e|e <;> rw [e] at hi he ⊢
  · exact end_half a.p a.o a.i a.ho hi he
  · exact end_quarter a.p a.o a.i a.ho hi he
  · exact end_eighth a.p a.o a.i a.ho hi he

/-- Only the winning physical query can reach the selected value
at any step. This applies to every actual competitor, including those
read by earlier offers. -/
theorem no_alias {x} (hx : a.value w = some x) (n : HalfIndex)
    (hm : a.seed (a.ticket w n) ∈ callsOf w.vals (w.sr a.t) a.t)
    (he : a.candidate w a.st n = x) : a.input w = some (a.ticket w n) := by
  obtain ⟨u,hu⟩ := a.has_input w hx
  obtain ⟨v,hv,_⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨pair,hp,_⟩ := Option.bind_eq_some_iff.mp hv
  have hw := (a.step_input w hu a.st).symm.trans hx
  have hw' := (a.step_input w hu (cap 0 a.d)).symm.trans (a.endpoint w hv)
  have hq := Menu.unique (p := a.p) (a.node_ok w n) hp hm
  refine hq v hv ?_
  change (Signer.finishAt (a.h w) (a.c w) a.k a.j (a.seed (a.ticket w n))).1 = v.val
  rw [a.finish]
  exact (a.merge w (he.trans (Option.some.inj hw).symm) _ a.hs).trans (Option.some.inj hw')

theorem avoid {x} (hx : a.value w = some x) {r : Raw}
    (hr : chainNodeOf r ∉ a.rivals w) (n : HalfIndex)
    (hm : a.seed (a.ticket w n) ∈ callsOf w.vals (w.sr a.t) a.t)
    (hn : a.input w ≠ some (a.ticket w n)) :
    chainNodeOf r ≠ a.candidate w a.st n := by
  intro he
  apply hr
  rw [he,rivals,hx,Option.getD_some]
  exact Finset.mem_erase.mpr ⟨fun eq => hn (a.no_alias w hx n hm eq),
    Finset.mem_image.mpr ⟨n,Finset.mem_univ _,rfl⟩⟩

def Hidden (sd : List PairedVerify.Item) : Prop :=
  ¬ CodeW.View.EdgeK (posU a.p.val) (hist sd a.p.val) 0 a.o a.d a.i a.st

theorem before {sd ds : List PairedVerify.Item} (h : a.Hidden sd) (hd : ∀ g ∈ ds, g ∈ sd) :
    a.Hidden ds := fun e => h (CodeW.View.EdgeK.mono (PkE.hist_mono hd _) e)

def Success := (pairA w.vals (w.sr a.t) a.t).isSome

theorem live {x} (hx : a.value w = some x) : a.Success w := by
  obtain ⟨_,hu⟩ := a.has_input w hx
  obtain ⟨_,he,_⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨_,hh,_⟩ := Option.bind_eq_some_iff.mp he
  exact Option.isSome_iff_exists.mpr ⟨_,hh⟩

theorem pair_input (s : PairSite) (hp : s.pos = a.p) (hs : a.Success w) :
    ∃ n l r, w.input (.fts s.pos) s.k s.i = some (n,l,r) := by
  obtain ⟨p,hp'⟩ := Option.isSome_iff_exists.mp hs
  have hc := PkH.fts_complete (u := posULog a.p.val) (by unfold posULog; omega)
    (PkH.fitsPair_good (pair_good w a.t hp'))
  have hh : 0 < posULog a.p.val := by unfold posULog; omega
  obtain ⟨y,l,r,m,hm⟩ := hc.up (k := s.k) (by unfold PairSite.k; omega)
    (by unfold PairSite.k; omega) s.i
  refine ⟨0,l.val,r.val,?_⟩
  rw [hp,Plant.input,Plant.selected,chosenA]
  unfold t at hp'
  rw [hp',Option.bind_some,STree.height,hm]; rfl

/-- The selected raw producer itself is hidden at step zero. For
an eighth, two disclosed child labels would disclose its start. For
a quarter or half, the pair necessarily meets a hidden selected child. -/
theorem seed_early {sd sw} (hh : a.Hidden sd) {u} (hu : a.input w = some u)
    {c : NodeCall} (hc : c.Ok) (hq : c.q = a.seed u)
    (hm : c.q ∈ callsOf w.vals (w.sr c.t) c.t) : EarlyNode sd sw c w := by
  obtain ⟨n,rfl⟩ := a.ticket_of_input w hu
  obtain rfl := PkACD.nodeCall_inj hc (a.node_ok w n) hq
  refine ⟨hm,?_⟩
  have hd := a.hd
  have hi := a.hi
  by_cases e : a.d = 2
  · have hk : a.k = 0 := by rw [k,e]
    change a.i < 2^(a.d+1) at hi
    rw [e] at hi
    have hj : a.j = 8*a.o+a.i := by rw [j,e]; rfl
    have hj' : a.j < 8*posU a.p.val := by have := a.ho; omega
    rw [hk,t]
    change ¬ (Pub sd sw (.fts a.p) ∧ LowOpen sd sw (.fts a.p) 0 a.j)
    intro hm
    have hl := hm.2 (STree.eighth a.p a.j hj') (by rw [STree.inputs,dif_pos ⟨rfl,hj'⟩])
    have hv := CodeW.View.edgeK_up (s := a.st) (d := 2) (by decide)
      ((PkE.disclosed_edgeEnd ..).mp hl.1) ((PkE.disclosed_edgeEnd ..).mp hl.2)
    change CodeW.View.EdgeK _ _ 0 (a.j/8) 2 (a.j%8) a.st at hv
    rw [show a.j/8 = a.o by omega,show a.j%8 = a.i by omega] at hv
    exact hh (e.symm ▸ hv)
  · have hchild : a.d+1 < 3 := by omega
    have inc (l r : Node) : Incident sd a.p a.o (a.d+1) (2*a.i) l r l r := by
      by_cases h : CodeW.View.EdgeK (posU a.p.val) (hist sd a.p.val) 0 a.o (a.d+1) (2*a.i) (cap 0 (a.d+1))
      · exact .inr ⟨fun h' => hh (CodeW.View.edgeK_up (d := a.d) (by change a.d+1 < 4; omega) h h'),rfl⟩
      · exact .inl ⟨h,rfl⟩
    rw [k,t]
    rw [input,k,t] at hu
    generalize a.ticket w n = u at hu ⊢
    obtain ⟨m,l,r⟩ := u
    have h := inc l r
    rcases (show a.d = 0 ∨ a.d = 1 by omega) with he|he <;>
      rw [he] at h hu hi ⊢ <;> refine ⟨m,l,r,hu,?_⟩
    · have hj : a.j = 2*a.o+a.i := by rw [j,he]; rfl
      change Incident sd a.p (a.j/2) 1 (2*(a.j%2)) l r l r
      rw [show a.j/2 = a.o by omega,show a.j%2 = a.i by omega]; exact h
    · have hj : a.j = 4*a.o+a.i := by rw [j,he]; rfl
      change Incident sd a.p (a.j/4) 2 (2*(a.j%4)) l r l r
      rw [show a.j/4 = a.o by omega,show a.j%4 = a.i by omega]; exact h

/-- Erase the producer and every physical read incident to the one
changed guard. All other physical replies may be compared directly. -/
def Here (p : PosN) (o d i s : ℕ) :=
  p = a.p ∧ o = a.o ∧ d = a.d ∧ i = a.i ∧ s = a.st

def Row (s : PairSite) (b : Pair) : Prop :=
  (a.Here s.pos s.owner.val s.depth.val (2*s.idx.val) (cap 0 s.depth.val) ∧
    a.value w = some b.1) ∨
  (a.Here s.pos s.owner.val s.depth.val (2*s.idx.val+1) (cap 0 s.depth.val) ∧
    a.value w = some b.2)

def Moved (c : NodeCall) : Prop :=
  (a.st = 0 ∧ c.q = a.producer w) ∨
    ∃ s : PairSite, c = s.node (c.a,c.b) ∧ a.Row w s (c.a,c.b)

def Changed (g : GuardRead) : Prop :=
  g.pos = a.p ∧ g.owner.val = a.o ∧ g.d.val = a.d ∧ g.i.val = a.i ∧
    g.st.val ≤ a.st ∧ w.guardAt g.pos g.owner.val g.d.val g.i.val g.st.val = some g.x

theorem row_hidden {sd} (hh : a.Hidden sd) {s b} (hr : a.Row w s b)
    (hu : a.Success w) : s.incident sd w b := by
  have hp : s.pos = a.p := hr.elim (fun h => h.1.1) (fun h => h.1.1)
  obtain ⟨n,l,r,hi⟩ := a.pair_input w s hp hu
  obtain ⟨hl,hr'⟩ := ends (s := s) hi
  refine ⟨n,l,r,hi,?_⟩
  rcases hr with ⟨⟨hp,ho,hd,hi,hs⟩,he⟩ | ⟨⟨hp,ho,hd,hi,hs⟩,he⟩
  · left
    rw [ho,hi,hs,hd,hp] at hl ⊢
    exact ⟨hh,Option.some.inj (he.symm.trans hl)⟩
  · right
    rw [ho,hi,hs,hd,hp] at hr' ⊢
    exact ⟨hh,Option.some.inj (he.symm.trans hr')⟩

theorem moved_early {sd sw} (hh : a.Hidden sd) {c : NodeCall} (hc : c.Ok)
    (hm : a.Moved w c) (hu : a.Success w) (hi : ∃ u, a.input w = some u)
    (he : c.q ∈ callsOf w.vals (w.sr c.t) c.t) : EarlyNode sd sw c w := by
  rcases hm with ⟨hz,hq⟩ | ⟨s,e,hr⟩
  · obtain ⟨u,hi⟩ := hi
    simp only [producer,hz,hi,Option.getD_some] at hq
    exact a.seed_early w hh hi hc hq he
  · rw [e] at he ⊢
    rw [PairSite.node_wire] at he
    exact ((PairSite.masked_iff sw (r := .adversary)).mp
      ⟨.inl rfl,he,a.row_hidden w hh hr hu⟩).2

/-- A deterministic trace comparison. It has no history or probability
parameters. Only the addressed F tree can have a different stream. -/
structure Forward (b : Plant) : Prop where
  node : ∀ c : NodeCall, c.Ok → c.t = a.t → ¬ a.Moved w c → ∀ r,
    w.readAt c.t c.q = some r → ¬ a.Moved b c ∧ b.readAt c.t c.q = some r
  guard : ∀ g : GuardRead, g.pos = a.p → ¬ a.Changed w g → ∀ r,
    w.readAt (.fts g.pos) g.q = some r → ¬ a.Changed b g ∧ b.readAt (.fts g.pos) g.q = some r
  other : ∀ o d i s, o < posU a.p.val → d < 3 → i < 2^(d+1) → s ≤ cap 0 d →
    ¬ a.Here a.p o d i s →
    w.guardAt a.p o d i s = b.guardAt a.p o d i s

variable {a w} {b : Plant} {sd : List PairedVerify.Item} {sw : Words}

theorem changed_hidden (hh : a.Hidden sd) {g : GuardRead} (hg : a.Changed w g) :
    g.hidden sd w := by
  obtain ⟨hp,ho,hd,hi,hs,he⟩ := hg
  refine ⟨?_,he⟩
  intro h
  have he := CodeW.View.EdgeK.later hs h
  rw [ho,hi,hd,hp] at he
  exact hh he

theorem Forward.incident (hf : a.Forward w b) {s : PairSite} {x : Pair}
    (hp : s.pos = a.p) (hu : a.Success w) (hm : ¬ a.Row b s x)
    (hi : s.incident sd b x) : s.incident sd w x := by
  obtain ⟨n,l,r,he,hi⟩ := hi
  obtain ⟨m,L,R,he'⟩ := a.pair_input w s hp hu
  obtain ⟨hl,hr⟩ := ends (s := s) he
  obtain ⟨hL,hR⟩ := ends (s := s) he'
  have ho : s.owner.val < posU a.p.val := hp ▸ (show s.owner.val < posU s.pos.val from s.owner.isLt)
  have hj : 2*s.idx.val+1 < 2^(s.depth.val+1) := by rw [pow_succ]; have := s.idx.isLt; omega
  have move {i y z u} (hi : i < 2^(s.depth.val+1))
      (hs : b.guardAt s.pos s.owner.val s.depth.val i (cap 0 s.depth.val) = some y)
      (ht : w.guardAt s.pos s.owner.val s.depth.val i (cap 0 s.depth.val) = some z)
      (hu : u = y)
      (hx : ¬ (a.Here s.pos s.owner.val s.depth.val i (cap 0 s.depth.val) ∧
        a.value b = some u)) : u = z := by
    have hh : ¬ a.Here a.p s.owner.val s.depth.val i (cap 0 s.depth.val) := by
      rintro ⟨_,ho,hd,hi,hc⟩
      refine hx ⟨⟨hp,ho,hd,hi,hc⟩,?_⟩
      rw [ho,hi,hc,hd,hp] at hs
      rw [hu]; exact hs
    have e := hf.other _ _ _ _ ho s.depth.isLt hi le_rfl hh
    rw [← hp] at e
    exact hu.trans (Option.some.inj (hs.symm.trans (e.symm.trans ht)))
  refine ⟨m,L,R,he',?_⟩
  rcases hi with ⟨hk,e⟩ | ⟨hk,e⟩
  · exact .inl ⟨hk,move (by omega) hl hL e (fun h => hm (.inl h))⟩
  · exact .inr ⟨hk,move hj hr hR e (fun h => hm (.inr h))⟩

theorem read_key {t : STree} {q : Query} {r : Raw} (h : w.readAt t q = some r) :
    q ∈ callsOf w.vals (w.sr t) t := by
  simp only [Plant.readAt] at h
  split at h
  · assumption
  · cases h

theorem early_else {c : NodeCall} (hk : ¬ (c.k = 1 ∨ c.k = 2 ∨ c.k = 3))
    (he : c.q ∈ callsOf w.vals (w.sr c.t) c.t) (hi : EarlyNode sd sw c b) :
    EarlyNode sd sw c w := by
  have hh := hi.2
  refine ⟨he,?_⟩
  have hn : ¬ (Pub sd sw c.t ∧ LowOpen sd sw c.t c.k c.i) := by
    cases ht : c.t with
    | ht => rw [ht] at hh; exact hh
    | fts =>
      rw [ht] at hh
      match hk' : c.k with
      | 0 => rw [hk'] at hh; exact hh
      | 1 => exact (hk (.inl hk')).elim
      | 2 => exact (hk (.inr (.inl hk'))).elim
      | 3 => exact (hk (.inr (.inr hk'))).elim
      | _+4 => rw [hk'] at hh; exact hh
  cases ht : c.t with
  | ht => rw [ht] at hn; exact hn
  | fts =>
    rw [ht] at hn
    match hk' : c.k with
    | 0 => rw [hk'] at hn; exact hn
    | 1 => exact (hk (.inl hk')).elim
    | 2 => exact (hk (.inr (.inl hk'))).elim
    | 3 => exact (hk (.inr (.inr hk'))).elim
    | _+4 => rw [hk'] at hn; exact hn

theorem Forward.early (hf : a.Forward w b) (hu : a.Success w) {c : NodeCall}
    (hc : c.Ok) (ht : c.t = a.t) (hm : ¬ a.Moved b c)
    (he : c.q ∈ callsOf w.vals (w.sr c.t) c.t) (hi : EarlyNode sd sw c b) :
    EarlyNode sd sw c w := by
  by_cases hk : c.k = 1 ∨ c.k = 2 ∨ c.k = 3
  · obtain ⟨s,hs⟩ := pair_site hc ht hk
    have hp : s.pos = a.p := STree.fts.inj ((congrArg NodeCall.t hs).symm.trans ht)
    rw [hs] at he hi ⊢
    rw [PairSite.node_wire] at he
    have hh := (PairSite.masked_iff sw (r := .adversary)).mpr ⟨.inl rfl,hi⟩
    exact ((PairSite.masked_iff sw (r := .adversary)).mp
      ⟨.inl rfl,he,hf.incident hp hu (fun h => hm (.inr ⟨s,hs,h⟩)) hh.2.2⟩).2
  · exact early_else hk he hi

theorem Forward.record_node (hf : a.Forward w b)
    (hh : a.Hidden sd) (hu : a.Success w) (hi : ∃ u, a.input w = some u)
    {c : NodeCall} (ht : c.t = a.t) {r : Raw}
    (he : publicReads sd sw w (.inl c) = some r) : publicReads sd sw b (.inl c) = some r := by
  rw [publicReads] at he ⊢
  split at he
  · rename_i h
    have hk := read_key he
    obtain ⟨hm,hr⟩ := hf.node c h.1 ht (fun h' => h.2 (a.moved_early w hh h.1 h' hu hi hk)) _ he
    exact (if_pos ⟨h.1,fun h' => h.2 (hf.early hu h.1 ht hm hk h')⟩).trans hr
  · cases he

theorem Forward.record_guard (hf : a.Forward w b)
    (hh : a.Hidden sd) {g : GuardRead} (hp : g.pos = a.p) {r : Raw}
    (he : publicReads sd sw w (.inr g) = some r) : publicReads sd sw b (.inr g) = some r := by
  rw [publicReads] at he ⊢
  split at he
  · cases he
  rename_i h
  obtain ⟨hm,hr⟩ := hf.guard g hp (fun h' => h (changed_hidden hh h')) _ he
  refine (if_neg ?_).trans hr
  rintro ⟨hk,hg⟩
  have hh' : ¬ a.Here a.p g.owner.val g.d.val g.i.val g.st.val := by
    rintro ⟨_,ho,hd,hi,hs⟩
    exact hm ⟨hp,ho,hd,hi,hs.le,hg⟩
  have ho : g.owner.val < posU a.p.val := hp ▸ (show g.owner.val < posU g.pos.val from g.owner.isLt)
  have e := hf.other _ _ _ _ ho g.d.isLt g.i.isLt g.st.isLt.le hh'
  rw [← hp] at e
  exact h ⟨hk,e.trans hg⟩

/-- The selected upper values and unaffected
replies that must be preserved by a successful menu replay. -/
structure Replay (a : Place) (w b : Plant) : Prop where
  live : ∃ x, a.value b = some x
  upper : ∀ k i, 3 ≤ k →
    (b.selected a.t k i).map VT.val = (w.selected a.t k i).map VT.val
  nonce : ∀ i, (b.input a.t 0 i).map Prod.fst = (w.input a.t 0 i).map Prod.fst
  offers : ∀ f : WotsLeaf, f.sub = a.t → ∀ x y,
    b.readAt f.sub (msgQ f x y) = w.readAt f.sub (msgQ f x y)
  forward : a.Forward w b
  backward : a.Forward b w

theorem Replay.view (hr : a.Replay w b) (hh : a.Hidden sd) : FView sd a.p w b := by
  refine ⟨hr.upper,hr.nonce,?_⟩
  intro o d i s ho hd hi hs he
  refine hr.backward.other _ _ _ _ ho hd hi hs ?_
  rintro ⟨_,rfl,rfl,rfl,rfl⟩
  exact hh he

theorem opt_ext {x y : Option Raw} (h : ∀ r, x = some r → y = some r)
    (k : ∀ r, y = some r → x = some r) : x = y := by
  cases x with
  | some r => exact (h r rfl).symm
  | none => cases y with
    | none => rfl
    | some r => exact k r rfl

variable (a w) (r : Raw)

theorem short (v : CircuitVals) (f : TimeN → Raw) (p : PosN) :
    (callsOf v f (.fts p)).length < TIMES := by
  let u := ftsLeaf p
  have hc : Bud.One (ctxU u (ctxOf v u.sub)) := Bud.one_up (Memo.one v u.sub) _ _ _ _
  have hw : ∀ h, Bud.Weigh h (ctxU u (ctxOf v u.sub)) (Memo.weight u.sub) :=
    fun h => Memo.weigh h v u.sub
  have hh := Memo.fullU_len (fixedLeaf v) (stream f) _ (judgeU (skipOK u.l.val) u.l.val 0)
    _ hc hw u.sub.shape u.sub.height
  unfold callsOf treeRun treeProg
  rw [up_fts]
  refine lt_of_le_of_lt (hh.1.trans hh.2) ?_
  unfold u
  rw [ftsLeaf_sub]
  have lo : 4 ≤ posULog p.val := Nat.le_add_right _ _
  have hi := posULog_le p.val
  change (ftsShape (posULog p.val)).cap +
      (ftsShape (posULog p.val)).lazyHard ftsWeight (posULog p.val + 3) < TIMES
  generalize posULog p.val = k at lo hi ⊢
  interval_cases k <;> decide +kernel

theorem index_le {ks ls : List Query} (q : Query) (hl : ls.Nodup)
    (he : ks[ks.idxOf q]? = ls[ks.idxOf q]?) : ls.idxOf q ≤ ks.idxOf q := by
  by_cases hm : q ∈ ks
  · obtain ⟨hi,hq⟩ := List.getElem?_eq_some_iff.mp (he.symm.trans (List.getElem?_idxOf hm))
    have he := hl.idxOf_getElem _ hi
    rw [hq] at he
    exact he.le
  · rw [List.idxOf_eq_length hm] at he ⊢
    rw [List.getElem?_eq_none_iff.mpr le_rfl] at he
    exact List.idxOf_le_length.trans (List.getElem?_eq_none_iff.mp he.symm)

/-- Only answers strictly before the first read determine its key.
The strict tape cap excludes wraparound even for an absent address. -/
theorem time_eq (hp : a.producer (a.put w r) = a.producer w) :
    a.time (a.put w r) = a.time w := by
  let ks := callsOf w.vals (w.sr a.t) a.t
  let ls := callsOf w.vals ((a.put w r).sr a.t) a.t
  let q := a.producer w
  have ht : ks.idxOf q < TIMES := lt_of_le_of_lt List.idxOf_le_length (short ..)
  have he (n : ℕ) (hn : n ≤ ks.idxOf q) : ks[n]? = ls[n]? := by
    refine Memo.callsOf_dep (fun i hi => ?_)
    have hu : i < ks.idxOf q := lt_of_lt_of_le hi hn
    have ne : (⟨i % TIMES,Nat.mod_lt _ (by decide)⟩ : TimeN) ≠ a.time w := by
      intro hx
      have hh := congrArg Fin.val hx
      change i % TIMES = ks.idxOf q % TIMES at hh
      rw [Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt (hu.trans ht)] at hh
      exact hu.ne hh
    simp [stream,put,Function.update_of_ne ne]
  have h1 : ls.idxOf q ≤ ks.idxOf q := index_le q (Memo.callsOf_once ..) (he _ le_rfl)
  have h2 : ks.idxOf q ≤ ls.idxOf q := index_le q (Memo.callsOf_once ..) (he _ h1).symm
  apply Fin.ext
  change ls.idxOf (a.producer (a.put w r)) % TIMES = ks.idxOf q % TIMES
  rw [hp]
  exact congrArg (· % TIMES) (le_antisymm h1 h2)

theorem same_input {x} (hx : a.value w = some x) (hr : a.Replay w (a.put w r)) :
    a.input (a.put w r) = a.input w := by
  obtain ⟨_,hy⟩ := hr.live
  obtain ⟨⟨n,l,u⟩,hu⟩ := a.has_input w hx
  obtain ⟨⟨m,L,U⟩,hv⟩ := a.has_input _ hy
  rw [hu,hv]
  obtain ⟨t,ht⟩ := a.ticket_of_input w hu
  obtain ⟨t',ht'⟩ := a.ticket_of_input _ hv
  have hd := a.hd
  by_cases e : a.k = 0
  · rw [ticket,Menu.ticket,if_pos e] at ht ht'
    have hh := hr.nonce a.j
    rw [input,e] at hu hv
    rw [hu,hv,Option.map_some,Option.map_some] at hh
    have hb := congrArg Prod.snd ht
    exact congrArg some (Prod.ext (Option.some.inj hh)
      ((congrArg Prod.snd ht').symm.trans hb))
  · have hd' : a.d+1 < 3 := by unfold k at e; omega
    have zero (w : Plant) (i : HalfIndex) : (a.ticket w i).1 = 0 := by
      rw [ticket,Menu.ticket,if_neg e]; split <;> rfl
    have en : m = n := (congrArg Prod.fst ht').symm.trans
      ((zero _ _).trans ((zero _ _).symm.trans (congrArg Prod.fst ht)))
    let s : PairSite := ⟨a.p,⟨a.o,a.ho⟩,⟨a.d+1,hd'⟩,⟨a.i,a.hi⟩⟩
    have hk : a.k = s.k := by change 2-a.d = 3-(a.d+1); omega
    rw [input,hk] at hu hv
    obtain ⟨hl,hu'⟩ := ends (s := s) hu
    obtain ⟨hL,hU'⟩ := ends (s := s) hv
    have keep (i : ℕ) (hi : i < 2^(a.d+1+1)) :=
      hr.backward.other a.o (a.d+1) i (cap 0 (a.d+1)) a.ho hd' hi le_rfl
        (fun h => absurd h.2.2.1 (by omega))
    have hi := a.hi
    rw [pow_succ 2 (a.d+1)] at keep
    exact congrArg some (Prod.ext en (Prod.ext
      (Option.some.inj (hL.symm.trans ((keep (2*a.i) (by omega)).trans hl)))
      (Option.some.inj (hU'.symm.trans ((keep (2*a.i+1) (by omega)).trans hu')))))

theorem same_producer {x} (hx : a.value w = some x) (hr : a.Replay w (a.put w r)) :
    a.producer (a.put w r) = a.producer w := by
  unfold producer
  cases hs : a.st with
  | zero => rw [a.same_input w r hx hr]
  | succ s =>
    have e := hr.backward.other a.o a.d a.i s a.ho a.hd a.hi
      (by have := a.hs; omega) (fun h => absurd h.2.2.2.2 (by omega))
    simp only [atStep,e]

theorem remote {t} (ht : t ≠ a.t) : (a.put w r).sr t = w.sr t :=
  Function.update_of_ne ht _ _

theorem read_remote {t} (ht : t ≠ a.t) (q : Query) :
    (a.put w r).readAt t q = w.readAt t q := by
  unfold Plant.readAt
  rw [a.remote w r ht]
  rfl

theorem guard_remote {p} (hp : p ≠ a.p) (o d i s : ℕ) :
    (a.put w r).guardAt p o d i s = w.guardAt p o d i s := by
  have ht : STree.fts p ≠ a.t := fun e => hp (STree.fts.inj e)
  simp only [Plant.guardAt,Plant.start,Plant.input,Plant.selected,chosenA,Plant.searchHash]
  rw [a.remote w r ht]
  rfl

theorem records {x} (hx : a.value w = some x) (hh : a.Hidden sd)
    (hr : a.Replay w (a.put w r)) : publicReads sd sw (a.put w r) = publicReads sd sw w := by
  obtain ⟨y,hy⟩ := hr.live
  funext z
  cases z with
  | inl c =>
    by_cases ht : c.t = a.t
    · exact opt_ext (fun _ => hr.backward.record_node hh (a.live _ hy) (a.has_input _ hy) ht)
        (fun _ => hr.forward.record_node hh (a.live w hx) (a.has_input w hx) ht)
    have he : EarlyNode sd sw c (a.put w r) = EarlyNode sd sw c w := by
      unfold EarlyNode Plant.input Plant.selected chosenA
      rw [a.remote w r ht]; rfl
    exact if_congr (and_congr Iff.rfl (not_congr (Iff.of_eq he))) (a.read_remote w r ht _) rfl
  | inr g =>
    by_cases hp : g.pos = a.p
    · exact opt_ext (fun _ => hr.backward.record_guard hh hp)
        (fun _ => hr.forward.record_guard hh hp)
    have he : g.hidden sd (a.put w r) = g.hidden sd w := by
      rw [GuardRead.hidden,GuardRead.hidden,a.guard_remote w r hp]
    exact if_congr (Iff.of_eq he) rfl (a.read_remote w r (fun e => hp (STree.fts.inj e)) _)

theorem seen {x} (hx : a.value w = some x) (hh : a.Hidden sd)
    (hr : a.Replay w (a.put w r)) : Seen sd sw w (a.put w r) := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,
    fun _ _ _ => a.remote w r (by cases a; simp [t]),fun _ _ _ _ _ => rfl,?_,rfl,?_,?_,?_,?_,?_⟩
  · intro p _
    by_cases hp : p = a.p
    · subst p; exact hr.view hh
    have ht : STree.fts p ≠ a.t := fun e => hp (STree.fts.inj e)
    refine ⟨?_,?_,fun o d i s _ _ _ _ _ => a.guard_remote w r hp o d i s⟩
    · intro k i _
      unfold Plant.selected chosenA
      rw [a.remote w r ht]; rfl
    · intro i
      unfold Plant.input Plant.selected chosenA
      rw [a.remote w r ht]; rfl
  · unfold rootPair
    rw [a.remote w r (show topTree ≠ a.t by simp [topTree,t])]; rfl
  · intro f
    by_cases hf : f.sub = a.t
    · obtain ⟨_,hy⟩ := hr.live
      rw [hf]
      exact (a.live _ hy).trans (a.live w hx).symm
    rw [a.remote w r hf]; rfl
  · intro l t' _
    rw [a.remote w r (show STree.ht l t' ≠ a.t by simp [t])]; rfl
  · intro f _ x y
    by_cases hf : f.sub = a.t
    · exact hr.offers f hf x y
    exact a.read_remote w r hf _
  · intro ds ws hd _
    exact a.records w r hx (a.before hh hd) hr

open S2795.Red (asked asked_bind asked_pure asked_hQuery decodeBy_spec decodeBy_none)
open S2795.Scheme (hQuery)
open S2795.Wire (queryTag)
open Transport

/-! Swap the two labels at the affected height only. The permutation
on physical keys moves all incident pairs together. At an interior
step it moves the guard address instead. -/
section
variable (a : Place) (w : Plant) (x y : Node) (r : Raw)

def keys := callsOf w.vals (w.sr a.t) a.t
def perm (k i : ℕ) : Equiv.Perm Node :=
  if k = a.k ∧ i = a.j ∧ cap 0 a.d = a.st then Equiv.swap x y else Equiv.refl _

def turn (o d i s : ℕ) : Equiv.Perm Node :=
  if o = a.o ∧ d = a.d ∧ i = a.i ∧ s = a.st then Equiv.swap x y else Equiv.refl _

def moveNode (c : NodeCall) : NodeCall :=
  if c.k = 0 then c else
    { c with a := a.perm x y (c.k-1) (2*c.i) c.a, b := a.perm x y (c.k-1) (2*c.i+1) c.b }

def moveGuard (g : GuardRead) : GuardRead :=
  { g with x := a.turn x y g.owner.val g.d.val g.i.val g.st.val g.x }

def move (q : Query) : Query :=
  match nodeFrame q with
  | some c => (a.moveNode x y c).q
  | none => match guardFrame q with
    | some g => (a.moveGuard x y g).q
    | none => q

theorem ok {c : NodeCall} (hc : c.Ok) : (a.moveNode x y c).Ok := by
  rw [moveNode]; split <;> exact hc

theorem node {c : NodeCall} (hc : c.Ok) : a.move x y c.q = (a.moveNode x y c).q := by
  rw [move,PkG.nodeFrame_q hc]

theorem edge (g : GuardRead) : a.move x y g.q = (a.moveGuard x y g).q := by
  rw [move,(PkG.guard_apart g).1,guardFrame_q]

theorem msg (f : WotsLeaf) (l u : Node) : a.move x y (msgQ f l u) = msgQ f l u := by
  have hn := (PkG.no_circuit (q := msgQ f l u) (by rw [Unsent4.msg_tag]; decide)).2.1
  have hg : guardFrame (msgQ f l u) = none := by
    refine decodeBy_none fun g _ e => ?_
    exact absurd (((PkG.tag_guard g).symm.trans (congrArg queryTag e)).trans
      (Unsent4.msg_tag ..)) (by decide)
  rw [move,hn,hg]

theorem perm_twice (k i : ℕ) (u : Node) : a.perm x y k i (a.perm x y k i u) = u := by
  unfold perm; split <;> simp

theorem turn_twice (o d i s : ℕ) (u : Node) : a.turn x y o d i s (a.turn x y o d i s u) = u := by
  unfold turn; split <;> simp

theorem revert_node (c : NodeCall) : a.moveNode x y (a.moveNode x y c) = c := by
  by_cases hk : c.k = 0 <;> simp [moveNode,hk,perm_twice]

theorem revert_guard (g : GuardRead) : a.moveGuard x y (a.moveGuard x y g) = g := by
  simp [moveGuard,turn_twice]

theorem invol : Function.Involutive (a.move x y) := by
  intro q
  cases hn : nodeFrame q with
  | some c =>
    obtain ⟨hc,rfl⟩ := decodeBy_spec hn
    rw [a.node _ _ hc,a.node _ _ (a.ok _ _ hc),a.revert_node]
  | none =>
    cases hg : guardFrame q with
    | some g =>
      obtain ⟨_,rfl⟩ := decodeBy_spec hg
      rw [a.edge,a.edge,a.revert_guard]
    | none => simp [move,hn,hg]

theorem leaf (v : CircuitVals) (q : Query) : fixedLeaf v (a.move x y q) = fixedLeaf v q := by
  cases hn : nodeFrame q with
  | some c =>
    obtain ⟨hc,rfl⟩ := decodeBy_spec hn
    simp [a.node x y hc,fixedLeaf,PkG.frame_node hc,PkG.frame_node (a.ok x y hc)]
  | none =>
    cases hg : guardFrame q with
    | some g =>
      obtain ⟨_,rfl⟩ := decodeBy_spec hg
      simp [edge,fixedLeaf,GuardRead.frame_none]
    | none => simp [move,hn,hg]

theorem idx (q : Query) : (a.keys w |>.map (a.move x y)).idxOf (a.move x y q) = (a.keys w).idxOf q := by
  generalize a.keys w = ks
  induction ks with
  | nil => rfl
  | cons u us ih =>
    have e : (a.move x y u == a.move x y q) = (u == q) :=
      Bool.eq_iff_iff.mpr (by simp [(a.invol x y).injective.eq_iff])
    simp only [List.map_cons,List.idxOf_cons,e,ih]

theorem chain_mem (p o d i : ℕ) (h : Hash) (u : Node) (s n : ℕ) (hs : s < n) :
    wireBgsGuard p 0 o d i s (evalWithAnswerFn h (ftsChainM p 0 o d i 0 s u)) ∈
      asked h (ftsChainM p 0 o d i 0 n u) := by
  suffices hh : ∀ t v, wireBgsGuard p 0 o d i (t+s)
      (evalWithAnswerFn h (ftsChainM p 0 o d i t s v)) ∈
      asked h (ftsChainM p 0 o d i t n v) by simpa only [Nat.zero_add] using hh 0 u
  induction s generalizing n with
  | zero =>
    intro t v
    cases n with
    | zero => omega
    | succ => rw [Nat.add_zero,show evalWithAnswerFn h (ftsChainM p 0 o d i t 0 v) = v by rfl,
        ftsChainM,asked_bind,asked_hQuery]; exact List.mem_append_left _ List.mem_cons_self
  | succ s ih =>
    intro t v
    cases n with
    | zero => omega
    | succ n =>
      rw [ftsChainM,asked_bind,ftsChainM,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,
        show t+(s+1) = t+1+s by omega]
      exact List.mem_append_right _ (ih n (by omega) _ _)

theorem active (hx : a.value w = some x) : a.producer w ∈ a.keys w := by
  obtain ⟨⟨n,l,u⟩,hu⟩ := a.has_input w hx
  obtain ⟨j,hj⟩ := a.ticket_of_input w hu
  have hm := Menu.logged (w:=w) (p:=a.p) (k:=a.k) (i:=a.j)
    (by unfold k; omega) a.width hu
  apply Menu.recorded_mem _ (a.private_key w hx)
  · rw [producer]
    cases hs : a.st with
    | zero =>
      rw [hu,Option.getD_some,← hj]
      exact PkG.tag_node ⟨a.t,a.k,a.j,(a.ticket w j).1,(a.ticket w j).2.1,(a.ticket w j).2.2⟩
    | succ s =>
      have := a.hs
      exact PkG.tag_guard ⟨a.p,⟨a.o,a.ho⟩,⟨a.d,a.hd⟩,⟨a.i,a.hi⟩,⟨s,by change s < cap 0 a.d; omega⟩,
        (a.atStep w s).getD 0⟩
  apply hm
  rw [Signer.entryLog,producer]
  cases hs : a.st with
  | zero => rw [hu]; exact List.mem_append_left _ List.mem_cons_self
  | succ s =>
    apply List.mem_append_right
    dsimp only
    rw [a.step_input w hu,Option.getD_some,k,Place.j,save_log _ _ _ _ _ a.hd a.hi,
      SignU.Save.save_tape _ _ _ _ _ _ (Nat.zero_le _)]
    exact chain_mem _ _ _ _ _ _ _ _ (by have := a.hs; omega)

def testHash : Hash := Memo.oracle (fixedLeaf w.vals) (stream ((a.put w r).sr a.t))
  ((a.keys w).map (a.move x (chainNodeOf r)))

theorem answer (hx : a.value w = some x) (q : Query) :
    a.testHash w x r (a.move x (chainNodeOf r) q) =
      if q = a.producer w then r else a.h w q := by
  rw [testHash,Memo.oracle,Memo.answer,a.leaf,a.idx]
  have hi : (a.keys w).length < TIMES := short ..
  by_cases he : q = a.producer w
  · subst q
    rw [if_pos rfl,a.private_key w hx,Option.getD_none]
    simp [stream,put,time,keys]
  rw [if_neg he]
  have hn : (⟨(a.keys w).idxOf q % TIMES,Nat.mod_lt _ (by decide)⟩ : TimeN) ≠ a.time w := by
    intro ht
    have hh : (a.keys w).idxOf q % TIMES = (a.keys w).idxOf (a.producer w) % TIMES :=
      congrArg Fin.val ht
    have hlt : ∀ z, (a.keys w).idxOf z < TIMES := fun _ => lt_of_le_of_lt List.idxOf_le_length hi
    rw [Nat.mod_eq_of_lt (hlt _),Nat.mod_eq_of_lt (hlt _)] at hh
    have hm := List.getElem?_idxOf (a.active w x hx)
    rw [← hh] at hm
    have hq : q ∈ a.keys w := List.idxOf_lt_length_iff.mp (List.getElem?_eq_some_iff.mp hm).choose
    exact he (Option.some.inj ((List.getElem?_idxOf hq).symm.trans hm))
  simp only [stream,put,Function.update_self,Function.update_of_ne hn]
  rfl

def safe (q : Query) : Prop :=
  ∀ g : GuardRead, q = g.q → a.Here g.pos g.owner.val g.d.val g.i.val g.st.val →
    g.x = y → g.x = x

def transfer : Transport.Map where
  node := a.perm x (chainNodeOf r)
  key := a.move x (chainNodeOf r)
  domain q := q ∈ (treeRun w.vals (w.sr a.t) a.t).tape
  safe := a.safe x (chainNodeOf r)

def Accept : Prop := ∀ n, a.seed (a.ticket w n) ∈ a.keys w →
    a.input w ≠ some (a.ticket w n) → chainNodeOf r ≠ a.candidate w a.st n

def Target (q : Query) := ∃ n, q = a.seed (a.ticket w n) ∧ q ∈ a.keys w

theorem avoids (hx : a.value w = some x) (hr : a.Accept w r)
    {q : Query} (h : a.Target w q) :
    let z := a.walk w a.st (chainNodeOf (a.h w q))
    (z = x ↔ ∃ u, a.input w = some u ∧ q = a.seed u) ∧ (z = chainNodeOf r → z = x) := by
  obtain ⟨n,rfl,hm⟩ := h
  have he {u} (hu : a.input w = some u) (eq : a.seed (a.ticket w n) = a.seed u) :
      a.candidate w a.st n = x := by
    rw [candidate,eq]; exact Option.some.inj ((a.step_input w hu _).symm.trans hx)
  exact ⟨⟨fun h => ⟨_,a.no_alias w hx n hm h,rfl⟩,fun ⟨u,hu,eq⟩ => he hu eq⟩,
    fun h => he (Classical.byContradiction fun hn => hr n hm hn h.symm) rfl⟩

theorem turn_last {o d i : ℕ} (hd : d < 3) (hi : i < 2^(d+1)) :
    a.turn x y o d i (cap 0 d) = a.perm x y (2-d) (2^(d+1)*o+i) := by
  have ha := a.hd
  have hb := a.hi
  unfold turn perm k j
  congr 1
  apply propext
  constructor
  · rintro ⟨rfl,rfl,rfl,h⟩; exact ⟨rfl,rfl,h⟩
  · rintro ⟨h,e,hc⟩
    have hh : d = a.d := by omega
    subst d
    rcases (show a.d = 0 ∨ a.d = 1 ∨ a.d = 2 by omega) with h|h|h <;> rw [h] at hi hb e <;> norm_num at hi hb e <;> omega

theorem node_prod (hx : a.value w = some x) {c : NodeCall} (hc : c.Ok) :
    c.q = a.producer w → a.st = 0 ∧ c.k = a.k ∧ c.i = a.j := by
  intro he
  rw [producer] at he
  cases hs : a.st with
  | zero =>
    obtain ⟨u,hu⟩ := a.has_input w hx
    obtain ⟨n,rfl⟩ := a.ticket_of_input w hu
    rw [hs,hu] at he
    obtain rfl := PkACD.nodeCall_inj hc (a.node_ok w n) he
    exact ⟨rfl,rfl,rfl⟩
  | succ s =>
    have := a.hs
    let g : GuardRead := ⟨a.p,⟨a.o,a.ho⟩,⟨a.d,a.hd⟩,⟨a.i,a.hi⟩,
      ⟨s,by change s < cap 0 a.d; omega⟩,(a.atStep w s).getD 0⟩
    rw [hs] at he
    have he : c.q = g.q := he
    have hn := PkG.nodeFrame_q hc
    rw [he,(PkG.guard_apart g).1] at hn
    cases hn

theorem guard_prod (hx : a.value w = some x) (g : GuardRead) :
    g.q = a.producer w → g.pos = a.p ∧ g.owner.val = a.o ∧ g.d.val = a.d ∧
      g.i.val = a.i ∧ g.st.val+1 = a.st ∧ a.atStep w g.st.val = some g.x := by
  intro he
  obtain ⟨u,hu⟩ := a.has_input w hx
  rw [producer] at he
  cases hs : a.st with
  | zero =>
    obtain ⟨n,rfl⟩ := a.ticket_of_input w hu
    rw [hs,hu] at he
    have hn := PkG.nodeFrame_q (a.node_ok w n)
    change nodeFrame (a.seed (a.ticket w n)) = _ at hn
    change g.q = a.seed (a.ticket w n) at he
    rw [← he,(PkG.guard_apart g).1] at hn
    cases hn
  | succ s =>
    have := a.hs
    let b : GuardRead := ⟨a.p,⟨a.o,a.ho⟩,⟨a.d,a.hd⟩,⟨a.i,a.hi⟩,
      ⟨s,by change s < cap 0 a.d; omega⟩,(a.atStep w s).getD 0⟩
    rw [hs] at he
    have hh : g.q = b.q := he
    obtain rfl := GuardRead.q_inj hh
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
    change a.atStep w s = some ((a.atStep w s).getD 0)
    rw [a.step_input w hu]; rfl

theorem node_safe {c : NodeCall} (hc : c.Ok) : a.safe x y c.q := by
  intro g e
  have hh := PkG.nodeFrame_q hc
  rw [e,(PkG.guard_apart g).1] at hh
  cases hh

theorem restored (hx : a.value w = some x) (q : Query) {o d i s : ℕ}
    (h : q = a.producer w → o = a.o ∧ d = a.d ∧ i = a.i ∧ s = a.st)
    (hu : o = a.o → d = a.d → i = a.i → s = a.st →
      (chainNodeOf (a.h w q) = x → q = a.producer w) ∧
      (chainNodeOf (a.h w q) = chainNodeOf r → chainNodeOf (a.h w q) = x)) :
    chainNodeOf (a.testHash w x r (a.move x (chainNodeOf r) q)) =
      a.turn x (chainNodeOf r) o d i s (chainNodeOf (a.h w q)) := by
  rw [a.answer w x r hx,turn]
  split
  · rename_i he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h he
    rw [he,a.produces w hx,if_pos ⟨rfl,rfl,rfl,rfl⟩,Equiv.swap_apply_left]
  · rename_i hn
    split
    · rename_i hh
      obtain ⟨he,hv⟩ := hu hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
      exact (Equiv.swap_apply_of_ne_of_ne (mt he hn) (mt (fun e => he (hv e)) hn)).symm
    · rfl
end

section
variable (a : Place) (w : Plant) (x y : Node) (r : Raw)

def line (q : Query) (o d i s : ℕ) := evalWithAnswerFn (a.h w)
  (ftsChainM a.p.val 0 o d i 0 s (chainNodeOf (a.h w q)))

theorem line_succ (q : Query) (o d i s : ℕ) :
    a.line w q o d i (s+1) = chainNodeOf (a.h w (wireBgsGuard a.p.val 0 o d i s
      (a.line w q o d i s))) := by
  let b := fun (t : ℕ) (u : Node) (n : ℕ) =>
    evalWithAnswerFn (a.h w) (ftsChainM a.p.val 0 o d i t n u)
  suffices hh : ∀ t u, b t u (s+1) = chainNodeOf (a.h w
      (wireBgsGuard a.p.val 0 o d i (t+s) (b t u s))) by
    have he := hh 0 (chainNodeOf (a.h w q))
    rw [Nat.zero_add] at he; exact he
  induction s with
  | zero => intros; rfl
  | succ s ih =>
    intro t u
    unfold b at *
    rw [ftsChainM,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,ih,ftsChainM,
      evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,show t+1+s = t+(s+1) by omega]

theorem chain (hx : a.value w = some x) (hr : a.Accept w r)
    {q : Query} {o d i : ℕ} (ho : o < posU a.p.val) (hd : d < 3) (hi : i < 2^(d+1))
    (ht : o = a.o → d = a.d → i = a.i → a.Target w q) :
    ∀ n s, s+n ≤ cap 0 d → ({a.transfer w x r with domain := fun _ => True} : Transport.Map).Run (a.h w) (a.testHash w x r)
      (ftsChainM a.p.val 0 o d i s n (a.line w q o d i s))
      (ftsChainM a.p.val 0 o d i s n (a.turn x (chainNodeOf r) o d i s (a.line w q o d i s)))
      (a.turn x (chainNodeOf r) o d i (s+n))
  | 0,s,_ => Map.done rfl
  | n+1,s,hn => by
    let u := a.line w q o d i s
    let g : GuardRead := ⟨a.p,⟨o,ho⟩,⟨d,hd⟩,⟨i,hi⟩,⟨s,by change s < cap 0 d; omega⟩,u⟩
    have hu : chainNodeOf (a.testHash w x r (a.move x (chainNodeOf r) g.q)) =
        a.turn x (chainNodeOf r) o d i (s+1) (chainNodeOf (a.h w g.q)) := by
      refine a.restored w x r hx _ (fun h => ?_) ?_
      · obtain ⟨_,h1,h2,h3,h4,_⟩ := a.guard_prod w x hx _ h
        exact ⟨h1,h2,h3,h4⟩
      intro h1 h2 h3 h4
      have hh := a.avoids w x r hx hr (ht h1 h2 h3)
      subst o d i
      have ee : chainNodeOf (a.h w g.q) = a.walk w a.st (chainNodeOf (a.h w q)) := by
        rw [← h4,a.walk_succ]; rfl
      rw [ee]
      refine ⟨fun h => ?_,hh.2⟩
      obtain ⟨z,hz,eq⟩ := hh.1.mp h
      rw [producer,← h4]
      dsimp only
      rw [a.step_input w hz,Option.getD_some]
      unfold GuardRead.q g u line
      rw [eq]; rfl
    have hs : a.safe x (chainNodeOf r) g.q := by
      intro b he h hy
      obtain rfl := GuardRead.q_inj he
      obtain ⟨_,h1,h2,h3,h4⟩ := h
      have hh := a.avoids w x r hx hr (ht h1 h2 h3)
      change o = _ at h1
      change d = _ at h2
      change i = _ at h3
      change s = _ at h4
      change a.line w q o d i s = _ at hy ⊢
      rw [h1,h2,h3,h4] at hy ⊢
      exact hh.2 hy
    intro hp
    rw [ftsChainM,asked_bind,asked_hQuery,evalWithAnswerFn_hQuery] at hp
    have ih := chain hx hr ho hd hi ht n (s+1) (by omega)
    rw [a.line_succ,show s+1+n = s+(n+1) by omega] at ih
    obtain ⟨he,hq,hb⟩ := ih (fun q hq => hp q (List.mem_append_right _ hq))
    rw [a.edge] at hu
    change chainNodeOf (a.testHash w x r (wireBgsGuard a.p.val 0 o d i s
      (a.turn x (chainNodeOf r) o d i s (a.line w q o d i s)))) =
        a.turn x (chainNodeOf r) o d i (s+1) (chainNodeOf (a.h w
          (wireBgsGuard a.p.val 0 o d i s (a.line w q o d i s)))) at hu
    simp only [ftsChainM,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,asked_bind,
      asked_hQuery,ftsRed,hu,List.singleton_append,List.map_cons]
    refine ⟨he,congrArg₂ List.cons (a.edge x _ g).symm hq,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|e
    · exact hs
    · exact hb _ e
theorem same_site {o d i : ℕ} (hd : d < 3) (hi : i < 2^(d+1))
    (hk : 2-d = a.k) (hj : 2^(d+1)*o+i = a.j) : o = a.o ∧ d = a.d ∧ i = a.i := by
  have ha := a.hd
  have hb := a.hi
  unfold k at hk
  unfold j at hj
  have hh : d = a.d := by omega
  subst d
  rcases (show a.d = 0 ∨ a.d = 1 ∨ a.d = 2 by omega) with h|h|h <;>
    rw [h] at hi hb hj <;> norm_num at hi hb hj <;> omega

theorem start_step (hx : a.value w = some x) (hr : a.Accept w r)
    {o d i : ℕ} (hd : d < 3) (hi : i < 2^(d+1))
    {c : NodeCall} (hc : c.Ok) (hk : c.k = 2-d) (hj : c.i = 2^(d+1)*o+i)
    (ht : o = a.o → d = a.d → i = a.i → a.Target w c.q) :
    chainNodeOf (a.testHash w x r (a.move x (chainNodeOf r) c.q)) =
      a.turn x (chainNodeOf r) o d i 0 (chainNodeOf (a.h w c.q)) := by
  apply a.restored w x r hx
  · intro he
    obtain ⟨h0,h1,h2⟩ := a.node_prod w x hx hc he
    obtain ⟨e1,e2,e3⟩ := a.same_site hd hi (hk.symm.trans h1) (hj.symm.trans h2)
    exact ⟨e1,e2,e3,h0.symm⟩
  intro h1 h2 h3 h0
  have hh := a.avoids w x r hx hr (ht h1 h2 h3)
  dsimp only at hh
  rw [← h0] at hh
  refine ⟨fun h => ?_,hh.2⟩
  obtain ⟨u,hu,eq⟩ := hh.1.mp h
  rw [producer,← h0,hu]; exact eq

theorem along (hx : a.value w = some x) (hr : a.Accept w r)
    {o d i : ℕ} (ho : o < posU a.p.val) (hd : d < 3) (hi : i < 2^(d+1))
    {c : NodeCall} (hc : c.Ok) (hk : c.k = 2-d) (hj : c.i = 2^(d+1)*o+i)
    (ht : o = a.o → d = a.d → i = a.i → a.Target w c.q)
    (n : ℕ) (hn : n ≤ cap 0 d) :
    let f := a.transfer w x r
    let prog (h : Hash) (q : Query) := ftsChainM a.p.val 0 o d i 0 n (chainNodeOf (h q))
    let g := a.testHash w x r
    evalWithAnswerFn g (prog g (f.key c.q)) =
        a.turn x (chainNodeOf r) o d i n (evalWithAnswerFn (a.h w) (prog (a.h w) c.q)) ∧
    asked g (prog g (f.key c.q)) = (asked (a.h w) (prog (a.h w) c.q)).map f.key ∧
    ∀ q ∈ asked (a.h w) (prog (a.h w) c.q), f.safe q := by
  have h := a.chain w x r hx hr ho hd hi ht n 0 (by omega) (fun _ _ => trivial)
  have he := a.start_step w x r hx hr hd hi hc hk hj ht
  rw [Nat.zero_add] at h
  dsimp only [transfer]
  rw [he]; exact h

end

section
variable (a : Place) (w : Plant) (x y : Node) (r : Raw)

theorem from_supplied {u} (hs : Menu.Supplied w a.p a.k a.j u) :
    ∃ n, a.seed (a.ticket w n) ∈ a.keys w ∧ a.candidate w (cap 0 a.d) n = u := by
  obtain ⟨n,l,v,hm,he,ht⟩ := hs
  obtain ⟨t,ht⟩ : ∃ t, a.ticket w t = (n,l,v) := ht (by unfold k; omega)
  refine ⟨t,ht.symm ▸ hm,?_⟩
  rw [candidate,ht,← a.finish]; exact he

theorem eighth_witness {i u} (hs : Menu.Supplied w a.p 0 i u) :
    ∃ n, Menu.eighth (a.h w) (a.c w) i n = u := by
  obtain ⟨n,l,v,_,he,ht⟩ := hs
  obtain ⟨j,hj⟩ := ht (by decide)
  simp only [Menu.ticket,if_true,Prod.mk.injEq] at hj
  rw [← hj.1,← show _ = l from congrArg Prod.fst hj.2,← show _ = v from congrArg Prod.snd hj.2] at he
  exact ⟨j.1.1,he⟩

theorem quarter_witness {i u} (hs : Menu.Supplied w a.p 1 i u) :
    ∃ n, Menu.quarter (a.h w) (a.c w) i n = u := by
  obtain ⟨n,l,v,_,he,ht⟩ := hs
  obtain ⟨j,hj⟩ := ht (by decide)
  simp only [Menu.ticket,one_ne_zero,if_false,if_true,Prod.mk.injEq] at hj
  rw [← hj.1,← hj.2.1,← hj.2.2] at he
  exact ⟨j.1,he⟩

def TipOk (c : NodeCall) := c.k = 0 → (c.a,c.b) = (a.c w).lv 0 c.i

theorem target (hx : a.value w = some x) {c : NodeCall} (hc : c.Ok)
    (ht : c.t = a.t) (hb : a.TipOk w c) (hm : c.q ∈ a.keys w)
    (hk : c.k = a.k) (hj : c.i = a.j) : a.Target w c.q := by
  have hd := a.hd
  have eq : ∃ n, a.ticket w n = (c.n,c.a,c.b) := by
    by_cases h0 : c.k = 0
    · have h3 : c.n < 3 := by have hh := hc.2.1; rw [ht] at hh; exact hh
      refine ⟨((⟨_,h3⟩,0),(0,0)),?_⟩
      rw [ticket,← hk,h0,← hj]; exact congrArg (Prod.mk c.n) (hb h0).symm
    · have hn := hc.2.2 (by rw [ht,t]; simp [STree.inputs,h0])
      obtain ⟨pair,hp⟩ := Option.isSome_iff_exists.mp (a.live w hx)
      have hh := Menu.both_inputs hc (by omega) hp hm
      rw [Menu.BothInputs,hj] at hh
      rw [hn]
      unfold ticket
      have hk' : c.k = 1 ∨ c.k = 2 := by unfold k at hk; omega
      rcases hk' with h|h <;> rw [← hk,h] <;> rw [h] at hh
      · obtain ⟨l,hl⟩ := a.eighth_witness w hh.1
        obtain ⟨u,hu⟩ := a.eighth_witness w hh.2
        exact ⟨((l,u),(0,0)),congrArg (Prod.mk 0) (Prod.ext hl hu)⟩
      · obtain ⟨l,hl⟩ := a.quarter_witness w hh.1
        obtain ⟨u,hu⟩ := a.quarter_witness w hh.2
        exact ⟨(l,u),congrArg (Prod.mk 0) (Prod.ext hl hu)⟩
  obtain ⟨n,e⟩ := eq
  exact ⟨n,by rw [e,NodeCall.q,ht,hk,hj]; rfl,hm⟩

local notation "F" => a.transfer w x r
local notation "g" => a.testHash w x r
local notation "C" => Menu.ctx w.vals a.p

theorem finish_save (h : Hash) (p o d i : ℕ) (u : Node) :
    evalWithAnswerFn h (ftsChainSaveM 16 p 0 o d i 0 u) =
      let z := evalWithAnswerFn h (ftsChainM p 0 o d i 0 (cap 0 d) u)
      (z,z) := by
  simp only [ftsChainSaveM,show CodeW.capAt 16 o 0 d = cap 0 d from rfl,Nat.sub_zero,evalWithAnswerFn_bind,evalWithAnswerFn_pure,
    show ∀ y, ftsChainM p 0 o d i (cap 0 d) 0 y = pure y from fun _ => rfl]

theorem entry_low (hx : a.value w = some x) (hr : a.Accept w r)
    {o d i : ℕ} (ho : o < posU a.p.val) (hd : d < 3) (hi : i < 2^(d+1))
    {c : NodeCall} (hc : c.Ok) (hp : c.t = a.t) (hb : a.TipOk w c)
    (hk : c.k = 2-d) (hj : c.i = 2^(d+1)*o+i) :
    (F).Entry (a.h w) g C c.k c.i c.q ((F).key c.q) := by
  intro hd'
  have hm : c.q ∈ a.keys w := by
    apply Memo.on_tape _ _ _ [] _ (by simp [fixedLeaf,PkG.frame_node hc])
    exact hd' _ (List.mem_cons_self)
  have ht : o = a.o → d = a.d → i = a.i → a.Target w c.q := by
    rintro rfl rfl rfl
    exact a.target w x hx hc hp hb hm hk hj
  obtain ⟨he,hq,hs⟩ := a.along w x r hx hr ho hd hi hc hk hj ht _ le_rfl
  rw [a.turn_last _ _ hd hi] at he
  have hh := Menu.below_ctx w.vals a.p
  simp only [Map.nodeAt,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,asked_bind,
    asked_hQuery,hh.finish,hk,hj,save_log _ _ _ _ _ hd hi,finish_save,
    SignU.Save.save_tape _ _ _ _ _ _ (Nat.zero_le _),List.singleton_append,List.map_cons]
  refine ⟨Prod.ext he he,congrArg (_ :: ·) hq,?_⟩
  intro q hq
  rcases List.mem_cons.mp hq with rfl | e
  · exact a.node_safe _ _ hc
  · exact hs _ e

theorem entry_all (hx : a.value w = some x) (hr : a.Accept w r)
    {c : NodeCall} (hc : c.Ok) (ht : c.t = a.t) (hb : a.TipOk w c) :
    (F).Entry (a.h w) g C c.k c.i c.q ((F).key c.q) := by
  have ha := hc.1
  rw [ht,t] at ha
  have hi := ha.2
  change c.i < 2^(posULog a.p.val+3-c.k) at hi
  match hk : c.k with
  | 0 =>
    rw [← hk]
    rw [hk,Nat.sub_zero,pow_add,Nat.mul_comm] at hi
    exact a.entry_low w x r hx hr (o:=c.i/8) (d:=2) (i:=c.i%8) (Nat.div_lt_of_lt_mul hi)
      (by decide) (Nat.mod_lt _ (by decide : 0 < 8)) hc ht hb hk (by norm_num;omega)
  | 1 =>
    rw [← hk]
    rw [hk,show posULog a.p.val+3-1 = posULog a.p.val+2 by omega,pow_add,Nat.mul_comm] at hi
    exact a.entry_low w x r hx hr (o:=c.i/4) (d:=1) (i:=c.i%4) (Nat.div_lt_of_lt_mul hi)
      (by decide) (Nat.mod_lt _ (by decide : 0 < 4)) hc ht hb hk (by norm_num;omega)
  | 2 =>
    rw [← hk]
    rw [hk,show posULog a.p.val+3-2 = posULog a.p.val+1 by omega,pow_succ'] at hi
    exact a.entry_low w x r hx hr (o:=c.i/2) (d:=0) (i:=c.i%2) (Nat.div_lt_of_lt_mul hi)
      (by decide) (Nat.mod_lt _ (by decide : 0 < 2)) hc ht hb hk (by norm_num;omega)
  | k+3 =>
    have hn : c.q ≠ a.producer w := fun e => by
      have hh := (a.node_prod w x hx hc e).2.1
      unfold Place.k at hh; omega
    have he : g ((F).key c.q) = a.h w c.q := (a.answer w x r hx _).trans (if_neg hn)
    have hperm : a.perm x (chainNodeOf r) (k+3) c.i = Equiv.refl _ :=
      if_neg (by unfold Place.k; omega)
    have hh := Menu.below_ctx w.vals a.p
    intro _
    simp only [Map.nodeAt,asked_bind,asked_hQuery,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,
      he,hh.finish]
    refine ⟨?_,rfl,?_⟩
    · change _ = Prod.map (a.perm x (chainNodeOf r) (k+3) c.i) (a.perm x (chainNodeOf r) (k+3) c.i) _
      rw [hperm]; rfl
    · change ∀ q ∈ [c.q], _
      exact fun q hq => (List.mem_singleton.mp hq).symm ▸ a.node_safe x _ hc
theorem high (k i : ℕ) (hk : 3 ≤ k) : a.perm x y k i = Equiv.refl _ :=
  if_neg (by unfold Place.k; omega)

theorem agree_ok (k i b : ℕ) (hb : b = 1 ∨ 4 ≤ k) : (F).respects k i b := by
  intro l u
  rcases hb with rfl|hk
  · simp [agree,Nat.mod_one]
  · simp only [transfer,a.high _ _ (k-1) _ (by omega),Equiv.refl_apply]

def Width : Tr → ℕ → ℕ → Prop
  | .tip n,k,_ => n = mNonce 4 ∧ k = 0
  | .join b _ _ _,k,_ => 0 < k ∧ (b = 1 ∨ 4 ≤ k)

theorem width_ok (nd : ℕ) : ∀ j d i, All Width (shape 4 nd j d i) (j+3) i
  | 0,d,i => by
    rw [shape,if_pos rfl]
    simp [ownerShape,All,Width]
  | j+1,d,i => by
    rw [shape,if_neg (by simp)]
    exact ⟨⟨by omega,.inr (by omega)⟩,width_ok nd j _ _,width_ok nd j _ _⟩

theorem cover (hx : a.value w = some x) (hr : a.Accept w r) :
    ∀ t k i, k < posULog a.p.val+3 → i < 2^(posULog a.p.val+3-k) →
      All Width t k i → (F).Covers (a.h w) g C t k i
  | .tip n,k,i,hk,hi,ht => by
    obtain ⟨rfl,rfl⟩ := ht
    rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
    have hu := Menu.below_ctx w.vals a.p
    intro m hm
    let b : Tip := ⟨a.p,i,m,hi,hm⟩
    have he := a.entry_all w x r hx hr (b.ok w.vals) rfl (fun _ => rfl)
    rw [show (F).key _ = (b.node w.vals).q from a.node _ _ (b.ok w.vals)] at he
    dsimp only
    rw [hu.ask _ hk,hu.lv]
    exact he
  | .join b n l u,k,i,hk,hi,ht => by
    have hk' : 0 < k := ht.1.1
    have hj : 2*i+1 < 2^(posULog a.p.val+3-(k-1)) := by
      rw [show posULog a.p.val+3-(k-1) = posULog a.p.val+3-k+1 by omega,pow_succ]; omega
    refine ⟨a.agree_ok w x r k i b ht.1.2,?_,cover hx hr l _ _ (by omega) (by omega) ht.2.1,
      cover hx hr u _ _ (by omega) hj ht.2.2⟩
    intro z z'
    let c : NodeCall := ⟨a.t,k,i,0,z,z'⟩
    have hc : c.Ok := ⟨⟨hk,hi⟩,STree.nCap_pos _,fun _ => rfl⟩
    have he := a.entry_all w x r hx hr hc rfl (fun h => absurd h hk'.ne')
    have eq : (F).key c.q = (a.moveNode x (chainNodeOf r) c).q := a.node _ _ hc
    rw [eq,moveNode,if_neg (show c.k ≠ 0 from hk'.ne')] at he
    rw [(Menu.below_ctx w.vals a.p).ask _ hk]
    exact he

theorem prod_not_msg (hx : a.value w = some x) (f : WotsLeaf) (l u : Node) :
    msgQ f l u ≠ a.producer w := by
  intro e
  have he : queryTag (a.producer w) = 0 := by
    rw [producer]
    cases hs : a.st with
    | zero =>
      obtain ⟨v,hv⟩ := a.has_input w hx
      rw [hv]
      exact PkG.tag_node ⟨a.t,a.k,a.j,v.1,v.2.1,v.2.2⟩
    | succ s =>
      have := a.hs
      exact PkG.tag_guard ⟨a.p,⟨a.o,a.ho⟩,⟨a.d,a.hd⟩,⟨a.i,a.hi⟩,⟨s,by change s < cap 0 a.d; omega⟩,
        (a.atStep w s).getD 0⟩
  rw [← e,Unsent4.msg_tag] at he
  exact absurd he (by decide)

theorem plan (hx : a.value w = some x) (hr : a.Accept w r) :
    (F).Run (a.h w) g (treeProg w.vals a.t) (treeProg w.vals a.t)
      (Option.map ((F).duo a.t.height 0)) := by
  let A := judgeU (skipOK (ftsLeaf a.p).l.val) (ftsLeaf a.p).l.val 0
  let K := posULog a.p.val+3
  have hu : 4 ≤ posULog a.p.val := Nat.le_add_right _ _
  have eq : treeProg w.vals a.t = fullU C A a.t.shape K := by
    rw [t,treeProg,up_fts]
    simp only [realU,ftsLeaf_sub,Menu.ctx,A]; rfl
  have ht : All Width a.t.shape K 0 := width_ok _ _ _ _
  rw [eq]
  cases et : a.t.shape with
  | tip => rw [et] at ht; exact absurd ht.2 (by unfold K;omega)
  | join b n l u =>
    rw [et] at ht
    have hj : 2^(posULog a.p.val+3-(K-1)) = 2 := by
      rw [show posULog a.p.val+3-(K-1) = 1 by unfold K;omega]; rfl
    refine Map.full A (a.agree_ok w x r K 0 b (.inr (by unfold K;omega)))
      (a.cover w x r hx hr l _ _ (by unfold K;omega) (by rw [hj];decide) ht.2.1)
      (a.cover w x r hx hr u _ _ (by unfold K;omega) (by rw [hj];decide) ht.2.2) ?_
    intro z v _
    have hh := Unsent4.ask_root (ftsLeaf a.p) (ctxOf w.vals a.t) 0 0 z v
    rw [ftsLeaf_sub] at hh
    have hq : (C).ask K 0 0 z v = msgQ (ftsLeaf a.p) z v := hh
    have hg := a.answer w x r hx (msgQ (ftsLeaf a.p) z v)
    rw [a.msg,if_neg (a.prod_not_msg w x hx _ _ _)] at hg
    simp only [transfer,a.high _ _ (K-1) _ (by unfold K;omega),Equiv.refl_apply,hq,asked_hQuery,
      List.map_singleton,a.msg,evalWithAnswerFn_hQuery,hg,id,true_and,List.mem_singleton]
    intro q e b eq
    have hh := (PkG.tag_guard b).symm.trans ((congrArg queryTag (eq.symm.trans e)).trans
      (Unsent4.msg_tag ..))
    exact absurd hh (by decide)

structure Result : Prop where
  hash : a.h (a.put w r) = a.testHash w x r
  chosen : pairA w.vals ((a.put w r).sr a.t) a.t =
    (pairA w.vals (w.sr a.t) a.t).map ((F).duo a.t.height 0)
  reads : a.keys (a.put w r) = (a.keys w).map (F).key
  safe : ∀ q ∈ a.keys w, a.safe x (chainNodeOf r) q

theorem run (hx : a.value w = some x) (hr : a.Accept w r) : a.Result w x r := by
  have hg := Menu.reproduces w a.p
  obtain ⟨he,ht,hs⟩ := a.plan w x r hx hr (fun q hq => by
    change q ∈ (treeRun w.vals (w.sr a.t) a.t).tape
    exact (show asked (a.h w) (treeProg w.vals a.t) = _ from hg.2) ▸ hq)
  obtain ⟨hp,hk⟩ := Transport.rerun (fixedLeaf w.vals) (stream (w.sr a.t)) (treeProg w.vals a.t)
    (stream ((a.put w r).sr a.t)) (F).key (a.invol _ _).injective (a.leaf _ _ _)
    (Option.map ((F).duo a.t.height 0)) g rfl
    (he.trans (congrArg _ hg.1)) (ht.trans (congrArg (List.map (F).key) hg.2))
  refine ⟨?_,hp,hk,fun q hq => hs q ?_⟩
  · exact congrArg (Memo.oracle (fixedLeaf w.vals) (stream ((a.put w r).sr a.t))) hk
  · have hh := (HT.Trace.mem_tape (fixedLeaf w.vals) (stream (w.sr a.t))
      (treeProg w.vals a.t) [] hq).resolve_left List.not_mem_nil
    exact (show asked (a.h w) (treeProg w.vals a.t) = _ from hg.2).symm ▸ hh
end

section
variable (a : Place) (w : Plant) (x y : Node) (r : Raw)

local notation "F" => a.transfer w x r
local notation "B" => a.put w r
local notation "Y" => chainNodeOf r
variable {a w x r}

namespace Result
variable (h : a.Result w x r)
include h

theorem selected (k i : ℕ) {j : ℕ} (hj : ∀ p : VT × VT,
    subAt a.t.height ((F).duo a.t.height 0 p) k i =
    (subAt a.t.height p k i).map ((F).tree k j)) :
    (B).selected a.t k i = (w.selected a.t k i).map ((F).tree k j) := by
  change (pairA w.vals ((B).sr a.t) a.t).bind (fun p => subAt a.t.height p k i) = _
  rw [h.chosen,Plant.selected,chosenA]
  cases pairA w.vals (w.sr a.t) a.t with
  | none => rfl
  | some p => exact hj p

theorem any_selected (k i : ℕ) :
    ∃ j, (B).selected a.t k i = (w.selected a.t k i).map ((F).tree k j) := by
  cases hp : pairA w.vals (w.sr a.t) a.t with
  | none =>
    refine ⟨0,?_⟩
    change (pairA w.vals ((B).sr a.t) a.t).bind (fun p => subAt a.t.height p k i) = _
    rw [h.chosen,Plant.selected,chosenA,hp]; rfl
  | some p =>
    obtain ⟨j,hj⟩ := (F).sub_map p a.t.height k i
    refine ⟨j,?_⟩
    change (pairA w.vals ((B).sr a.t) a.t).bind (fun p => subAt a.t.height p k i) = _
    rw [h.chosen,Plant.selected,chosenA,hp]; exact hj

theorem upper (k i : ℕ) (hk : 3 ≤ k) :
    ((B).selected a.t k i).map VT.val = (w.selected a.t k i).map VT.val := by
  obtain ⟨j,e⟩ := h.any_selected k i
  rw [e,Option.map_map]
  exact congrArg (fun f => Option.map f _) (funext fun z =>
    ((F).val k j z).trans (by simp only [transfer,a.high _ _ _ _ hk,Equiv.refl_apply]))

theorem nonce (i : ℕ) :
    ((B).input a.t 0 i).map Prod.fst = (w.input a.t 0 i).map Prod.fst := by
  obtain ⟨j,e⟩ := h.any_selected 0 i
  rw [Plant.input,Plant.input,e]
  cases w.selected a.t 0 i with
  | none => rfl
  | some z =>
    cases z with
    | up => rfl
    | low =>
      simp only [Option.map_some,Option.bind_some,Map.tree,madeOf,Option.map_map,Function.comp_def]

theorem log_key (q : Query) :
    a.move x Y q ∈ a.keys (B) ↔ q ∈ a.keys w := by
  rw [h.reads]
  exact List.mem_map_of_injective (a.invol x Y).injective

theorem lookup (hx : a.value w = some x) {q : Query} (hne : q ≠ a.producer w) :
    (B).readAt a.t (a.move x Y q) = w.readAt a.t q := by
  have he := (a.answer w x r hx q).trans (if_neg hne)
  rw [← h.hash] at he
  unfold Plant.readAt
  by_cases hm : q ∈ a.keys w
  · have hb := (h.log_key q).mpr hm
    simp only [keys] at hm hb ⊢
    rw [if_pos hb,if_pos hm]
    rw [Place.h,Place.h,Plant.searchHash,Plant.searchHash,Memo.oracle,Memo.oracle,
      Memo.answer,Memo.answer,Memo.callsOf_fresh hb,Memo.callsOf_fresh hm] at he
    exact congrArg some he
  · have hb := mt (h.log_key q).mp hm
    unfold keys at hm hb
    rw [if_neg hb,if_neg hm]

theorem offers (hx : a.value w = some x) (f : WotsLeaf) (he : f.sub = a.t) (l u : Node) :
    (B).readAt f.sub (msgQ f l u) = w.readAt f.sub (msgQ f l u) := by
  have hh := h.lookup hx (a.prod_not_msg w x hx f l u)
  rw [a.msg] at hh
  rw [he]; exact hh

theorem input {c : NodeCall} (_ht : c.t = a.t) (hk : c.k < 3)
    (hi : c.i < 2^(a.t.height-c.k)) (hu : w.input a.t c.k c.i = some (c.n,c.a,c.b)) :
    let b := a.moveNode x Y c
    (B).input a.t c.k c.i = some (b.n,b.a,b.b) := by
  have hh := h.selected c.k c.i (j := c.i) (fun p =>
    (F).sub p (a.t.height-c.k-1) _ _ (by have he : a.t.height = posULog a.p.val+3 := rfl;omega) hi)
  obtain ⟨v,hv,he⟩ := Option.bind_eq_some_iff.mp hu
  rw [Plant.input,hh,hv,Option.map_some,Option.bind_some]
  dsimp only
  by_cases h0 : c.k = 0
  · have hl := hi
    rw [h0,t,STree.height,Nat.sub_zero,pow_add,Nat.mul_comm] at hl
    have hu : w.selected a.t 0 c.i = some v := h0 ▸ hv
    obtain ⟨v,n,m,rfl,_⟩ := low w a.p _ hl hu
    rw [moveNode,if_pos h0,Map.tree,madeOf]
    exact he
  · cases v with
    | low =>
      simp [madeOf,t,STree.inputs,h0] at he
    | up v l u m =>
      rw [moveNode,if_neg h0,Map.tree,madeOf,(F).val,(F).val]
      rw [madeOf] at he
      simp only [Option.some.injEq,Prod.mk.injEq] at he
      rw [he.1,he.2.1,he.2.2]; rfl
end Result

theorem selected_input {o d i : ℕ} (hx : a.value w = some x)
    (ho : o < posU a.p.val) (hd : d < 3) (hi : i < 2^(d+1)) :
    ∃ c : NodeCall, c.Ok ∧ c.t = a.t ∧ c.k = 2-d ∧ c.i = 2^(d+1)*o+i ∧
      w.input a.t c.k c.i = some (c.n,c.a,c.b) := by
  let b : Place := ⟨a.p,o,d,i,0,ho,hd,hi,Nat.zero_le _⟩
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp (a.live w hx)
  have hc := PkH.fts_complete (u := posULog a.p.val) (by unfold posULog; omega)
    (PkH.fitsPair_good (pair_good w a.t hp))
  have hin : ∃ v, b.input w = some v := by
    unfold Place.input
    rw [Place.k,Place.j,Plant.input,Plant.selected,chosenA]
    have hh : b.t = a.t := rfl
    rw [hh,hp,Option.bind_some,t,STree.height]
    change ∃ v, (subAt (posULog a.p.val+3) p (2-d) (2^(d+1)*o+i)).bind _ = some v
    interval_cases d
    · obtain ⟨z,l,u,m,he⟩ := hc.up (k := 2) (by omega) (by omega) (2*o+i)
      refine ⟨(0,l.val,u.val),?_⟩
      change (subAt _ p 2 (2*o+i)).bind _ = _
      rw [he]; rfl
    · obtain ⟨z,l,u,m,he⟩ := hc.up (k := 1) (by omega) (by omega) (4*o+i)
      refine ⟨(0,l.val,u.val),?_⟩
      change (subAt _ p 1 (4*o+i)).bind _ = _
      rw [he]; rfl
    · obtain ⟨z,n,m,he⟩ := hc.low (by omega) (8*o+i)
      refine ⟨(n,(ownerTops w.vals a.p).getD (8*o+i) 0),?_⟩
      change (subAt _ p 0 (8*o+i)).bind (madeOf _ _ 0 (8*o+i)) = _
      rw [he,Option.bind_some,SignU.low_inputs _ _ (by norm_num at hi;omega)]
  obtain ⟨v,hv⟩ := hin
  obtain ⟨n,rfl⟩ := b.ticket_of_input w hv
  exact ⟨_,b.node_ok w n,rfl,rfl,rfl,hv⟩
namespace Result
variable (h : a.Result w x r)
include h
theorem steps (hx : a.value w = some x) (hr : a.Accept w r)
    (o d i s : ℕ) (ho : o < posU a.p.val) (hd : d < 3) (hi : i < 2^(d+1)) (hs : s ≤ cap 0 d) :
    (B).guardAt a.p o d i s = (w.guardAt a.p o d i s).map (a.turn x Y o d i s) := by
  obtain ⟨c,hc,ht,hk,hj,hu⟩ := selected_input hx ho hd hi
  have hh : c.i < 2^(a.t.height-c.k) := by
    have hh := hc.1
    rw [ht,t] at hh
    exact hh.2
  have hb := h.input ht (by omega) hh hu
  have hu' := hu
  rw [hk,hj] at hu' hb
  have hl : o = a.o → d = a.d → i = a.i → a.Target w c.q := by
    intro e1 e2 e3
    rw [e1,e2,e3] at hu'
    have hh : a.input w = some (c.n,c.a,c.b) := hu'
    obtain ⟨j,he⟩ := a.ticket_of_input w hh
    have eq : c.q = a.seed (a.ticket w j) := by
      rw [he,NodeCall.q,ht,hk,hj,e1,e2,e3]; rfl
    refine ⟨j,eq,?_⟩
    have heq : c.q = a.t.ask a.k a.j c.n c.a c.b := by rw [eq,he]; rfl
    have hec := Menu.logged (p := a.p) (k := a.k) (i := a.j)
      (by unfold k; omega) a.width hh (a.t.ask a.k a.j c.n c.a c.b) (List.mem_append_left _ List.mem_cons_self)
    rw [← heq] at hec
    exact Menu.recorded_mem hec (by simp [fixedLeaf,PkG.frame_node hc]) (PkG.tag_node c)
  have he := (a.along w x r hx hr ho hd hi hc hk hj hl s hs).1
  dsimp only [transfer] at he
  rw [← h.hash,a.node _ _ hc] at he
  have eq : (a.moveNode x Y c).t = a.t ∧ (a.moveNode x Y c).k = 2-d ∧
      (a.moveNode x Y c).i = 2^(d+1)*o+i := by
    rw [moveNode]; split <;> exact ⟨ht,hk,hj⟩
  rw [NodeCall.q,eq.1,eq.2.1,eq.2.2,NodeCall.q,ht,hk,hj] at he
  simp only [Plant.guardAt,Plant.start,show STree.fts a.p = a.t from rfl,hu',hb,Option.map_some]
  exact congrArg some he

theorem other (hx : a.value w = some x) (hr : a.Accept w r)
    (o d i s : ℕ) (ho : o < posU a.p.val) (hd : d < 3) (hi : i < 2^(d+1)) (hs : s ≤ cap 0 d)
    (hne : ¬ a.Here a.p o d i s) : (B).guardAt a.p o d i s = w.guardAt a.p o d i s := by
  rw [h.steps hx hr _ _ _ _ ho hd hi hs,turn,if_neg (fun e => hne ⟨rfl,e⟩)]
  exact congrFun Option.map_id _

theorem value (hx : a.value w = some x) (hr : a.Accept w r) : a.value (B) = some Y := by
  have he := h.steps hx hr _ _ _ _ a.ho a.hd a.hi a.hs
  change a.value (B) = (a.value w).map _ at he
  rw [he,hx,Option.map_some,turn,if_pos ⟨rfl,rfl,rfl,rfl⟩,Equiv.swap_apply_left]
end Result
end

section
variable (a : Place) (w : Plant) (x y : Node) (r : Raw)

local notation "F" => a.transfer w x r
local notation "B" => a.put w r
local notation "Y" => chainNodeOf r
variable {a w x r}
def On (a : Place) (k i : ℕ) := k = a.k ∧ i = a.j ∧ cap 0 a.d = a.st

def RowAt (a : Place) (z : Node) (c : NodeCall) :=
  0 < c.k ∧ ((a.On (c.k-1) (2*c.i) ∧ c.a = z) ∨ (a.On (c.k-1) (2*c.i+1) ∧ c.b = z))

theorem site_index (s : PairSite) (hp : s.pos = a.p) (b : ℕ) (hb : b < 2) :
    a.Here s.pos s.owner.val s.depth.val (2*s.idx.val+b) (cap 0 s.depth.val) ↔
      a.On (s.k-1) (2*s.i+b) := by
  have ht : 2*s.idx.val+b < 2^(s.depth.val+1) := by
    have := s.idx.isLt; rw [pow_succ]; omega
  have he : s.k-1 = 2-s.depth.val := by rw [PairSite.k];omega
  have hi : 2*s.i+b = 2^(s.depth.val+1)*s.owner.val+(2*s.idx.val+b) := by
    rw [PairSite.i,pow_succ' 2 s.depth.val,Nat.mul_assoc,Nat.mul_add]; omega
  rw [On,he,hi,Here]
  constructor
  · rintro ⟨_,ho,hd,hi,hs⟩
    rw [ho,hi,hd]; exact ⟨rfl,rfl,hd ▸ hs⟩
  · rintro ⟨hk,hj,hs⟩
    obtain ⟨ho,hd,hi⟩ := a.same_site s.depth.isLt ht hk hj
    exact ⟨hp,ho,hd,hi,by rw [hd]; exact hs⟩

theorem moved_iff (hx : a.value w = some x) {c : NodeCall} (hc : c.Ok) (ht : c.t = a.t) :
    a.Moved w c ↔ c.q = a.producer w ∨ a.RowAt x c := by
  have row (s : PairSite) (e : c = s.node (c.a,c.b)) :
      a.Row w s (c.a,c.b) ↔ a.RowAt x c := by
    have hp : s.pos = a.p := STree.fts.inj ((congrArg NodeCall.t e).symm.trans ht)
    have hk : c.k = s.k := congrArg NodeCall.k e
    have hi : c.i = s.i := congrArg NodeCall.i e
    have hpos : 0 < s.k := by rw [PairSite.k];omega
    have l := site_index s hp 0 (by decide)
    have u := site_index s hp 1 (by decide)
    simp only [Nat.add_zero] at l
    simp only [RowAt,hk,hi,hpos,true_and,Row,hx,Option.some.injEq,l,u,eq_comm (a:=x)]
  constructor
  · rintro (⟨_,h⟩|⟨s,e,h⟩)
    · exact .inl h
    · exact .inr ((row s e).mp h)
  · rintro (he|he)
    · exact .inl ⟨(a.node_prod w x hx hc he).1,he⟩
    have hk : c.k-1 = a.k := he.2.elim (fun h => h.1.1) (fun h => h.1.1)
    have hz := he.1
    unfold Place.k at hk
    obtain ⟨s,hs⟩ := pair_site (p := a.p) hc ht (by omega)
    exact .inr ⟨s,hs,(row s hs).mpr he⟩

theorem row_move (c : NodeCall) (a : Place) (x y : Node) :
    a.RowAt y (a.moveNode x y c) ↔ a.RowAt x c := by
  have ee (k i : ℕ) (u : Node) :
      a.On k i ∧ a.perm x y k i u = y ↔ a.On k i ∧ u = x := by
    by_cases h : a.On k i
    · have hh := h
      unfold On at hh
      rw [perm,if_pos hh]
      exact and_congr_right (fun _ => by
        simpa only [Equiv.swap_apply_left] using (Equiv.swap x y).injective.eq_iff (a := u) (b := x))
    · simp [h]
  rw [moveNode]; split
  · rename_i h; simp [RowAt,h]
  · simp only [RowAt,ee]

theorem fixed_node {c : NodeCall} (hx : ¬ a.RowAt x c) (hy : ¬ a.RowAt y c) :
    a.moveNode x y c = c := by
  rw [moveNode]; split
  · rfl
  · rename_i hn
    have fix (k i : ℕ) (u : Node) (h1 : a.On k i ∧ u = x → False)
        (h2 : a.On k i ∧ u = y → False) : a.perm x y k i u = u := by
      rw [perm]; split
      · rename_i h
        exact Equiv.swap_apply_of_ne_of_ne (fun e => h1 ⟨h,e⟩) (fun e => h2 ⟨h,e⟩)
      · rfl
    have hp := Nat.pos_of_ne_zero hn
    rw [fix _ _ c.a (fun h => hx ⟨hp,.inl h⟩) (fun h => hy ⟨hp,.inl h⟩),
        fix _ _ c.b (fun h => hx ⟨hp,.inr h⟩) (fun h => hy ⟨hp,.inr h⟩)]

theorem no_row (hx : a.value w = some x) (hr : a.Accept w r)
    {c : NodeCall} (hc : c.Ok) (hm : c.q ∈ a.keys w) (h : a.RowAt Y c) : a.RowAt x c := by
  obtain ⟨pair,hp⟩ := Option.isSome_iff_exists.mp (a.live w hx)
  obtain ⟨hl,hu⟩ := Menu.both_inputs hc h.1 hp hm
  have fresh {i z} (hs : Menu.Supplied w a.p (c.k-1) i z) (he : a.On (c.k-1) i)
      (hz : z = Y) : z = x := by
    rw [he.1,he.2.1] at hs
    obtain ⟨n,hm,hn⟩ := a.from_supplied w hs
    rw [he.2.2] at hn
    exact hn ▸ (a.avoids w x r hx hr (q := a.seed (a.ticket w n)) ⟨n,rfl,hm⟩).2 (hn.trans hz)
  refine ⟨h.1,?_⟩
  rcases h.2 with ⟨he,hz⟩ | ⟨he,hz⟩
  · exact .inl ⟨he,fresh hl he hz⟩
  · exact .inr ⟨he,fresh hu he hz⟩

namespace Result
variable (h : a.Result w x r)
include h

theorem producer_eq (hx : a.value w = some x) (hr : a.Accept w r) :
    a.producer (B) = a.producer w := by
  unfold producer
  cases hs : a.st with
  | zero =>
    obtain ⟨c,hc,ht,hk,hj,hu⟩ := selected_input hx a.ho a.hd a.hi
    have hk' : c.k = a.k := hk
    have hj' : c.i = a.j := hj
    have hh := h.input ht (by omega) (by rw [hk',hj'];exact a.width) hu
    have ne (z : Node) : ¬ a.RowAt z c :=
      fun h => by
        have h1 := h.1
        have h2 : c.k-1 = a.k := h.2.elim (fun e => e.1.1) (fun e => e.1.1)
        omega
    rw [fixed_node Y (ne x) (ne Y)] at hh
    rw [Place.input,Place.input,← hk',← hj',hh,hu]
  | succ s =>
    have e := h.other hx hr _ _ _ s a.ho a.hd a.hi
      (by have := a.hs; omega) (fun h => absurd h.2.2.2.2 (by omega))
    simp only [atStep,e]

theorem node_iff (hx : a.value w = some x) (hr : a.Accept w r) {c : NodeCall}
    (hc : c.Ok) (ht : c.t = a.t) :
    a.Moved (B) (a.moveNode x Y c) ↔ a.Moved w c := by
  have hb : (a.moveNode x Y c).t = a.t := by rw [moveNode]; split <;> exact ht
  rw [moved_iff (h.value hx hr) (a.ok x Y hc) hb,moved_iff hx hc ht,row_move,h.producer_eq hx hr]
  by_cases h0 : a.st = 0
  · have hm : a.moveNode x Y c = c := by
      have ne (z : Node) : ¬ a.RowAt z c := fun he => by
        have hh : cap 0 a.d = a.st := he.2.elim (fun e => e.1.2.2) (fun e => e.1.2.2)
        have hd := a.hd
        rcases (show a.d = 0 ∨ a.d = 1 ∨ a.d = 2 by omega) with hv | hv | hv <;> rw [hv,h0] at hh <;> cases hh
      exact fixed_node Y (ne x) (ne Y)
    rw [hm]
  exact or_congr (iff_of_false (fun he => h0 (a.node_prod w x hx (a.ok x Y hc) he).1)
    (fun he => h0 (a.node_prod w x hx hc he).1)) Iff.rfl
theorem node_keep (hx : a.value w = some x) (hr : a.Accept w r)
    {c : NodeCall} (hc : c.Ok) (ht : c.t = a.t) (hm : c.q ∈ a.keys w) (hn : ¬ a.Moved w c) :
    a.moveNode x Y c = c ∧ ¬ a.Moved (B) c ∧ (B).readAt a.t c.q = w.readAt a.t c.q := by
  obtain ⟨he,hz⟩ := not_or.mp (mt (moved_iff hx hc ht).mpr hn)
  have eq := fixed_node Y hz (fun h => hz (no_row hx hr hc hm h))
  have hh := h.lookup hx he
  rw [a.node _ _ hc,eq] at hh
  have hb := mt (h.node_iff hx hr hc ht).mp hn
  rw [eq] at hb
  exact ⟨eq,hb,hh⟩

theorem node_back (hx : a.value w = some x) (hr : a.Accept w r)
    {c : NodeCall} (hc : c.Ok) (ht : c.t = a.t) (hm : c.q ∈ a.keys (B)) (hn : ¬ a.Moved (B) c) :
    ¬ a.Moved w c ∧ w.readAt a.t c.q = (B).readAt a.t c.q := by
  let b := a.moveNode x Y c
  have hb : b.Ok := a.ok _ _ hc
  have ht' : b.t = a.t := by unfold b; rw [moveNode]; split <;> exact ht
  have he : a.moveNode x Y b = c := a.revert_node _ _ _
  have hn' := h.node_iff hx hr hb ht'
  rw [he] at hn'
  have hm' : b.q ∈ a.keys w := (h.log_key _).mp (by rw [a.node _ _ hb,he];exact hm)
  obtain ⟨he',_,hh⟩ := h.node_keep hx hr hb ht' hm' (mt hn'.mpr hn)
  have hb' : b = c := he'.symm.trans he
  exact hb' ▸ (show ¬ a.Moved w b ∧ w.readAt a.t b.q = (B).readAt a.t b.q from ⟨mt hn'.mpr hn,hh.symm⟩)

theorem guard_iff (hx : a.value w = some x) (hr : a.Accept w r)
    (g : GuardRead) (hp : g.pos = a.p) :
    a.Changed (B) (a.moveGuard x Y g) ↔ a.Changed w g := by
  have ho : g.owner.val < posU a.p.val := hp ▸ (show g.owner.val < posU g.pos.val from g.owner.isLt)
  have he := h.steps hx hr _ _ _ _ ho g.d.isLt g.i.isLt g.st.isLt.le
  rw [← hp] at he
  simp only [Changed,moveGuard,he]
  have hi := (a.turn x Y g.owner.val g.d.val g.i.val g.st.val).injective
  simp [Option.map_eq_some_iff,hi.eq_iff]

theorem guard_keep (hx : a.value w = some x) (hr : a.Accept w r)
    (g : GuardRead) (hp : g.pos = a.p) (hm : g.q ∈ a.keys w) (hn : ¬ a.Changed w g) :
    a.moveGuard x Y g = g ∧ ¬ a.Changed (B) g ∧ (B).readAt a.t g.q = w.readAt a.t g.q := by
  have he : g.q ≠ a.producer w := by
    intro e
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := a.guard_prod w x hx _ e
    exact hn ⟨h1,h2,h3,h4,by omega,by simp only [h2,h3,h4,h1];exact h6⟩
  have eq : a.moveGuard x Y g = g := by
    unfold moveGuard turn
    split
    · rename_i h'
      obtain ⟨h1,h2,h3,h4⟩ := h'
      have hne : g.x ≠ x := fun e => hn ⟨hp,h1,h2,h3,h4.le,by simp only [hp,h1,h2,h3,h4,e];exact hx⟩
      have hne' := mt (h.safe _ hm g rfl ⟨hp,h1,h2,h3,h4⟩) hne
      rw [Equiv.swap_apply_of_ne_of_ne hne hne']
    · rfl
  have hh := h.lookup hx he
  rw [a.edge,eq] at hh
  have hb := mt (h.guard_iff hx hr g hp).mp hn
  rw [eq] at hb
  exact ⟨eq,hb,hh⟩

theorem guard_back (hx : a.value w = some x) (hr : a.Accept w r)
    (g : GuardRead) (hp : g.pos = a.p) (hm : g.q ∈ a.keys (B)) (hn : ¬ a.Changed (B) g) :
    ¬ a.Changed w g ∧ w.readAt a.t g.q = (B).readAt a.t g.q := by
  let b := a.moveGuard x Y g
  have he : a.moveGuard x Y b = g := a.revert_guard _ _ _
  have hn' := h.guard_iff hx hr b hp
  rw [he] at hn'
  have hm' : b.q ∈ a.keys w := (h.log_key _).mp (by rw [a.edge,he];exact hm)
  obtain ⟨he',_,hh⟩ := h.guard_keep hx hr b hp hm' (mt hn'.mpr hn)
  have hb' : b = g := he'.symm.trans he
  exact hb' ▸ (show ¬ a.Changed w b ∧ w.readAt a.t b.q = (B).readAt a.t b.q from ⟨mt hn'.mpr hn,hh.symm⟩)

theorem replay (hx : a.value w = some x) (hr : a.Accept w r) : a.Replay w (B) := by
  refine ⟨⟨Y,h.value hx hr⟩,h.upper,h.nonce,h.offers hx,
    ⟨?_,?_,fun o d i s ho hd hi hs hn => (h.other hx hr o d i s ho hd hi hs hn).symm⟩,⟨?_,?_,h.other hx hr⟩⟩
  · intro c hc ht hn u hu
    rw [ht] at hu ⊢
    obtain ⟨_,hb,he⟩ := h.node_keep hx hr hc ht (read_key hu) hn
    exact ⟨hb,he.trans hu⟩
  · intro g hp hn u hu
    rw [hp] at hu ⊢
    obtain ⟨_,hb,he⟩ := h.guard_keep hx hr g hp (read_key hu) hn
    exact ⟨hb,he.trans hu⟩
  · intro c hc ht hn u hu
    rw [ht] at hu ⊢
    obtain ⟨hb,he⟩ := h.node_back hx hr hc ht (read_key hu) hn
    exact ⟨hb,he.trans hu⟩
  · intro g hp hn u hu
    rw [hp] at hu ⊢
    obtain ⟨hb,he⟩ := h.guard_back hx hr g hp (read_key hu) hn
    exact ⟨hb,he.trans hu⟩

end Result
end

end Place
/-- The search comparison is local to one concrete F tree
and is independent of signing histories, positions visited in other
trees and probabilities. -/
def Replays : Prop :=
  ∀ (a : Place) (w : Plant) (x : Node), a.value w = some x →
    ∀ r : Raw, (∀ n, a.seed (a.ticket w n) ∈ callsOf w.vals (w.sr a.t) a.t →
      a.input w ≠ some (a.ticket w n) → chainNodeOf r ≠ a.candidate w a.st n) →
        a.Replay w (a.put w r)

theorem replays : Replays := fun a w x hx r hr => (a.run w x r hx hr).replay hx hr


theorem generated_gate (a : Place) (w0 : Plant) (sd : List PairedVerify.Item) (sw : Words)
    (hh : a.Hidden sd) (x : Node) :
    Pr[fun w => a.value w = some x | rem sd sw w0] ≤ PkE.nC := by
  refine (Gate38.reset_bound_wide (Seen sd sw w0) ⟨w0,Seen.refl _⟩ _ x 80 le_rfl
    a.rivals a.get a.put ?_).trans Gate38.wide_le
  intro w hs hx
  refine ⟨a.get_value w hx,a.card w hx,?_⟩
  intro r hr
  have he := replays a w x hx r (a.avoid w hx hr)
  exact ⟨hs.trans (a.seen w r hx hh he),a.replace w (a.time_eq w r (a.same_producer w r hx he))⟩

theorem guard : GuardBound := by
  intro sd sw w0 _ _ p o d i st x ho hd hi hs hh
  exact generated_gate ⟨p,o,d,i,st,ho,hd,hi,hs⟩ w0 sd sw hh x

end
end ShrincsGolfCandidate.S2769.Red.PkF.Reset

namespace ShrincsGolfCandidate.S2769.Red

theorem guess_laws : J8.GuessLaws := guesses_guard PkF.Reset.guard

end ShrincsGolfCandidate.S2769.Red
