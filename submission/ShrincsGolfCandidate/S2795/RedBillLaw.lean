-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedBillMass
import ShrincsGolfCandidate.S2795.RedBias
import ShrincsGolfCandidate.S2795.RedDiscUse

/-!
# Hidden secrets given everything the forger has seen (`RedBillLaw.lean`)

`Plant` holds all secrets of the planted game: the key, guard chain starts, the coefficients of all leaf groups, and the answers of all sites.
`Seen sd sw w0` is the class of plants that agree with `w0` on everything disclosed, and `rem` is the uniform law on it.

`known_le`: every signed word shows at most 2 starts, so of a group with `2 n + 1` coefficients at most `2 n` starts are ever known.
Hence every hidden start is uniform below `P_F`, however many of its group are known (`start_hidden`).
Hidden guard starts, site answers and first answers of doubled nodes are uniform, and two hidden sites are independent.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open scoped ENNReal

/-! ### The class -/

structure Plant where
  key : SecretKey
  gs : GuardSeed → BitVec 128
  co : CoefTab
  av : Site → BitVec 256
  mv : Site → BitVec 256

theorem finite_plant : Finite Plant := by
  have := finite_bitVec256; have := finite_site; have := finite_guardSeed
  have : Finite (BitVec 128) := Finite.of_injective BitVec.toFin fun _ _ h => BitVec.eq_of_toFin_eq h
  have : Finite SecretKey := finite_bitVec256
  exact Finite.of_injective (fun w : Plant => (w.key, w.gs, w.co, w.av, w.mv)) fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; rfl
noncomputable instance : Finite Plant := finite_plant

/-- Start of a chain. -/
def Plant.fe (w : Plant) (c : ChainSeed) : Fe := startF (w.co c.grp) c.pt
def Plant.vals (w : Plant) : CircuitVals := ⟨w.gs, fun c => feNode (w.fe c), w.av, fun x => w.mv x.1⟩

/-- All inputs of `s` are disclosed: the forger may ask for its calls. -/
def MidDisclosed (sd : List GoodDigest) (sw : Words) (s : Site) : Prop := ∀ u ∈ parents s, Disclosed sd sw u

/-- `w` agrees with `w0` on everything disclosed. -/
structure Seen (sd : List GoodDigest) (sw : Words) (w0 w : Plant) : Prop where
  gs : ∀ g, Disclosed sd sw (.inl (.inl g)) → w.gs g = w0.gs g
  fe : ∀ c, Disclosed sd sw (.inl (.inr c)) → w.fe c = w0.fe c
  av : ∀ s, Disclosed sd sw (.inr s) → w.av s = w0.av s
  mv : ∀ s, MidDisclosed sd sw s → w.mv s = w0.mv s

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

theorem Seen.refl (w : Plant) : Seen sd sw w w := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem Seen.symm {a b : Plant} (h : Seen sd sw a b) : Seen sd sw b a :=
  ⟨fun g k => (h.gs g k).symm, fun g k => (h.fe g k).symm, fun g k => (h.av g k).symm, fun g k => (h.mv g k).symm⟩
theorem Seen.trans {a b c : Plant} (h : Seen sd sw a b) (h' : Seen sd sw b c) : Seen sd sw a c :=
  ⟨fun g k => (h'.gs g k).trans (h.gs g k), fun g k => (h'.fe g k).trans (h.fe g k), fun g k => (h'.av g k).trans (h.av g k),
    fun g k => (h'.mv g k).trans (h.mv g k)⟩
theorem Seen.mono {sd' : List GoodDigest} {sw' : Words} (hm : ∀ u, Disclosed sd sw u → Disclosed sd' sw' u) {a b : Plant} (h : Seen sd' sw' a b) :
    Seen sd sw a b := ⟨fun g k => h.gs g (hm _ k), fun g k => h.fe g (hm _ k), fun g k => h.av g (hm _ k), fun g k => h.mv g fun u hu => hm u (k u hu)⟩

/-- **Secrets given the seen values.** -/
noncomputable def rem (sd : List GoodDigest) (sw : Words) (w0 : Plant) : ProbComp Plant := Gen.unif (Seen sd sw w0) ⟨w0, Seen.refl w0⟩

/-! ### At most `2 n` starts of a group are known -/

theorem card_getD_eq (a : Nat) : ∀ l : List Nat, ((Finset.range l.length).filter fun i => l.getD i 0 = a).card = l.count a
  | [] => rfl
  | x :: l => by
    rw [Finset.card_filter, List.length_cons, Finset.sum_range_succ', List.count_cons, ← card_getD_eq a l, Finset.card_filter]
    simp only [List.getD_cons_succ, List.getD_cons_zero, beq_iff_eq]

/-! ### Hidden values -/

theorem site_hidden {s : Site} (hs : ¬ Disclosed sd sw (.inr s)) {A : BitVec 256 → Prop} {a : ℝ≥0∞} (hA : Pr[A | $ᵗ BitVec 256] ≤ a) :
    Pr[fun w => A (w.av s) | rem sd sw w0] ≤ a := by
  classical
  have F : Gen.Free (Seen sd sw w0) (fun w => w.av s) fun w u => { w with av := Function.update w.av s u } :=
    ⟨fun w u => Function.update_self .., fun w u u' => by simp only [Function.update_idem], fun w => by simp only [Function.update_eq_self],
      fun w u h => ⟨h.gs, h.fe, fun d hd => (Function.update_of_ne (fun e : d = s => hs (e ▸ hd)) _ _).trans (h.av d hd), h.mv⟩⟩
  exact F.prob_le _ hA

end ShrincsGolfCandidate.S2795.Red
