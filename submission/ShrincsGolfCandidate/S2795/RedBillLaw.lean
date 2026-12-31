import ShrincsGolfCandidate.S2795.RedBillMass
import ShrincsGolfCandidate.S2795.RedBias
import ShrincsGolfCandidate.S2795.RedDiscUse
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open scoped ENNReal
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
def Plant.fe (w : Plant) (c : ChainSeed) : Fe := startF (w.co c.grp) c.pt
def Plant.vals (w : Plant) : CircuitVals := ⟨w.gs, fun c => feNode (w.fe c), w.av, fun x => w.mv x.1⟩
def MidDisclosed (sd : List GoodDigest) (sw : Words) (s : Site) : Prop := ∀ u ∈ parents s, Disclosed sd sw u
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
noncomputable def rem (sd : List GoodDigest) (sw : Words) (w0 : Plant) : ProbComp Plant := Gen.unif (Seen sd sw w0) ⟨w0, Seen.refl w0⟩
def SkipOk (sw : Words) : Prop := ∀ w ds, sw w = some ds → WotsOK w.l.val ds ∧ startsOf w.l.val ds ≤ START_MAX
theorem card_getD_eq (a : Nat) : ∀ l : List Nat, ((Finset.range l.length).filter fun i => l.getD i 0 = a).card = l.count a
  | [] => rfl
  | x :: l => by
    rw [Finset.card_filter, List.length_cons, Finset.sum_range_succ', List.count_cons, ← card_getD_eq a l, Finset.card_filter]
    simp only [List.getD_cons_succ, List.getD_cons_zero, beq_iff_eq]
open Classical in
noncomputable def knownPts (sd : List GoodDigest) (sw : Words) (g : Grp) : Finset GPt :=
  Finset.univ.filter fun x => ∃ c : ChainSeed, c.grp = g ∧ c.pt = x ∧ Disclosed sd sw (.inl (.inr c))
end ShrincsGolfCandidate.S2795.Red
