-- Modified 2026-12-18 by Kasimir to use paired digest selections and owner-dependent digits.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedBillLaw2
set_option debug.skipKernelTC true

/-! The physical mask and the reveal law for the eighth-nonce view. -/
namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireCircuit_inj bgsWord1_lt)
open ShrincsGolfCandidate.S2795.Red (Gen.unif_tower)
open scoped ENNReal

namespace PairSite

variable {s t : PairSite} {a b : Node × Node} {r r' : Reader}
  {sd sd' : List PairedVerify.Item} {w w' : Plant}

theorem idx_lt (s : PairSite) : s.idx.val < 4 := by
  exact s.idx.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show s.depth.val ≤ 2 from Nat.le_of_lt_succ s.depth.isLt))

/-- Different partners, sites or positions cannot share a physical reply. -/
theorem wire_inj (h : s.wire a = t.wire b) : s = t ∧ a = b := by
  unfold wire S2795.Wire.wireBgsNode at h
  obtain ⟨_,_,_,hw,hi,hd,_,hx⟩ := wireCircuit_inj (by decide) (by decide)
    (by decide) (by decide) (bgsWord1_lt _ _ _) (bgsWord1_lt _ _ _)
    (s.idx_lt.trans (by decide)) (t.idx_lt.trans (by decide))
    (s.depth.isLt.trans (by decide)) (t.depth.isLt.trans (by decide))
    (by decide) (by decide) (by simp) (by simp) (by simp) h
  obtain ⟨hp,ho⟩ := PkACD.w1_inj (PkACD.owner_lt s.owner) (PkACD.owner_lt t.owner) hw
  refine ⟨?_, Prod.ext_iff.mpr (by simpa using hx)⟩
  obtain ⟨p,o,d,i⟩ := s
  obtain ⟨p',o',d',i'⟩ := t
  dsimp only at hp ho hd hi
  cases hp
  cases Fin.ext ho
  cases Fin.ext hd
  cases Fin.ext hi
  rfl

theorem node_wire (s : PairSite) (a : Node × Node) : (s.node a).q = s.wire a := by
  rcases s with ⟨p,o,d,i⟩
  fin_cases d
  · have e : i.val = 0 := by have hi := i.isLt; change i.val < 1 at hi; omega
    change wireRootN p.val (1 * o.val + i.val) 0 a.1 a.2 = S2795.Wire.wireBgsNode p.val 0 o.val 0 i.val a.1 a.2
    rw [e, one_mul, add_zero]; rfl
  · have hi : i.val < 2 := i.isLt
    change S2795.Wire.wireBgsNode p.val 0 ((2 * o.val + i.val) / 2) 1
      ((2 * o.val + i.val) % 2) a.1 a.2 = S2795.Wire.wireBgsNode p.val 0 o.val 1 i.val a.1 a.2
    rw [show (2 * o.val + i.val) / 2 = o.val by omega,
      show (2 * o.val + i.val) % 2 = i.val by omega]

  · have hi : i.val < 4 := i.isLt
    change S2795.Wire.wireBgsNode p.val 0 ((4 * o.val + i.val) / 4) 2
      ((4 * o.val + i.val) % 4) a.1 a.2 = S2795.Wire.wireBgsNode p.val 0 o.val 2 i.val a.1 a.2
    rw [show (4 * o.val + i.val) / 4 = o.val by omega,
      show (4 * o.val + i.val) % 4 = i.val by omega]

/-- Masking is restricted to evaluated pairs incident to the winner. -/
theorem masked_iff (sw : Words) :
    s.masked r sd w a ↔ r.tests ∧ EarlyNode sd sw (s.node a) w := by
  unfold masked evaluated
  rw [EarlyNode, node_wire]
  rcases s with ⟨p,o,d,i⟩
  fin_cases d
  · simp [node,incident,k,PairSite.i]
  · have hi : i.val < 2 := i.isLt
    have e : (2 * o.val + i.val) / 2 = o.val := by omega
    have e' : (2 * o.val + i.val) % 2 = i.val := by omega
    simp [node,incident,k,PairSite.i,e,e']

  · have hi : i.val < 4 := i.isLt
    have e : (4 * o.val + i.val) / 4 = o.val := by omega
    have e' : (4 * o.val + i.val) % 4 = i.val := by omega
    simp [node,incident,k,PairSite.i,e,e']

theorem same_partner (ha : s.masked r sd w a) (hb : t.masked r' sd' w' b)
    (eq : s.wire a = t.wire b) (H H' spare : Hash) :
    s.reply r sd w H spare a = t.reply r' sd' w' H' spare b := by
  rw [reply,reply,if_pos ha,if_pos hb,eq]

theorem honest_read (hr : ¬ r.tests) (H spare : Hash) :
    s.reply r sd w H spare a = H (s.wire a) := by
  rw [reply, if_neg (fun h => hr h.1)]

theorem unvisited (hn : ¬s.evaluated w a) (H spare : Hash) :
    s.reply r sd w H spare a = H (s.wire a) := by
  rw [reply, if_neg (fun h => hn h.2.1)]

theorem hidden_before (hm : ∀ g ∈ sd, g ∈ sd') (hh : s.hidden sd') : s.hidden sd :=
  ⟨fun h => hh.1 (CodeW.View.EdgeK.mono (PkE.hist_mono hm _) h),
   fun h => hh.2 (CodeW.View.EdgeK.mono (PkE.hist_mono hm _) h)⟩

theorem root_one_hidden (h0 : s.depth.val = 0) (hm : s.masked r sd w a)
    (h : ¬s.hidden sd) : halfEvent sd := by
  obtain ⟨p,o,d,i⟩ := s
  have hd : d = 0 := Fin.ext h0
  subst d
  have hi : i = 0 := Fin.ext (by have he := i.isLt; change i.val < 1 at he; change i.val = 0; omega)
  subst i
  apply low_half p o
  intro e
  obtain ⟨n,x,y,_,he⟩ := hm.2.2
  apply h
  rcases he with ⟨hx,_⟩ | ⟨hy,_⟩
  · exact ⟨hx,fun b => hx (e.mpr b)⟩
  · exact ⟨fun b => hy (e.mp b),hy⟩

theorem output_strike {y : BitVec 256} (ho : s.output w a y) : HitNode (s.node a) y w := ho.2
end PairSite

namespace Seen

variable {sd : List PairedVerify.Item} {sw : Words} {w0 : Plant}

theorem symm {a b : Plant} (h : Seen sd sw a b) : Seen sd sw b a :=
  ⟨fun g k => (h.gs g k).symm, fun c k => (h.fe c k).symm, fun g k => (h.av g k).symm,
    fun s hs k => (h.merge s hs k).symm, fun l t k => (h.sr l t k).symm,
    fun l t k f n => (h.leaves l t k f n).symm,
    fun p k => ⟨fun j i hj => ((h.fts p k).1 j i hj).symm,
      fun i => ((h.fts p k).2.1 i).symm,
      fun o d i st ho hd hi hs he => ((h.fts p k).2.2 o d i st ho hd hi hs he).symm⟩,
    h.rt.symm, h.top.symm, fun f => (h.al f).symm,
    fun l t k => (h.htPair l t k).symm,fun f k x y => (h.offers f k x y).symm,
    fun ds ws hd hw => (h.records ds ws hd hw).symm⟩

theorem trans {a b c : Plant} (h : Seen sd sw a b) (h' : Seen sd sw b c) : Seen sd sw a c := by
  refine ⟨fun g k => (h'.gs g k).trans (h.gs g k), fun g k => (h'.fe g k).trans (h.fe g k),
    fun g k => (h'.av g k).trans (h.av g k), fun s hs k => (h'.merge s hs k).trans (h.merge s hs k),
    fun l t k => (h'.sr l t k).trans (h.sr l t k),
    fun l t k f n => (h'.leaves l t k f n).trans (h.leaves l t k f n), ?_,
    h'.rt.trans h.rt, h'.top.trans h.top, fun f => (h'.al f).trans (h.al f),
    fun l t k => (h'.htPair l t k).trans (h.htPair l t k),
    fun f k x y => (h'.offers f k x y).trans (h.offers f k x y),
    fun ds ws hd hw => (h'.records ds ws hd hw).trans (h.records ds ws hd hw)⟩
  intro p k
  obtain ⟨a1,a2,a3⟩ := h.fts p k
  obtain ⟨b1,b2,b3⟩ := h'.fts p k
  exact ⟨fun j i hj => (b1 j i hj).trans (a1 j i hj),
    fun i => (b2 i).trans (a2 i), fun o d i st ho hd hi hs he =>
      (b3 o d i st ho hd hi hs he).trans (a3 o d i st ho hd hi hs he)⟩

/-- Revealing one more signature refines every previous observation. -/
theorem reveal {sd' : List PairedVerify.Item} {sw' : Words}
    (hd : ∀ g ∈ sd, g ∈ sd') (hw : ∀ w ds, sw w = some ds → sw' w = some ds)
    (f : Plant → Plant → ℝ≥0∞) (hf : ∀ a b, Seen sd' sw' a b → f a = f b) :
    expectedValue (rem sd sw w0) (fun w => expectedValue (rem sd' sw' w) (f w)) =
      expectedValue (rem sd sw w0) fun w => f w w :=
  Gen.unif_tower _ _ (Seen sd' sw') Seen.refl
    (fun _ _ h => funext fun _ => propext ⟨trans h, trans h.symm⟩)
    (fun _ _ h h' => trans h (h'.restrict hd hw)) f hf

end Seen
end ShrincsGolfCandidate.S2769.Red
