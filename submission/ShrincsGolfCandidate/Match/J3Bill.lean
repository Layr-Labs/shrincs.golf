-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.J3Obstruction

/-! Facts shared by the trace projection and the stride experiment. -/
namespace ShrincsGolfCandidate.J3

open ShrincsGolf OracleComp OracleSpec Bgs4.Ext2899.R97 S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open J8.Shared (Opening)

variable (ans : Opening) (w : Plant) (raw : CtrTab)

noncomputable def callT (H : Hash) (st : DetSt) (q : Query) : BitVec 256 × DetSt :=
  match ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
  | some a => (a, st)
  | none => (H q, st.record (wordsOf w.vals w.sr raw) q (H q))

theorem record_hMsg (W : CWords) (st : DetSt) {q : Query} {r : MRVal} {m : Message} (h : hMsgFrameM q = some (r, m)) (y : BitVec 256) :
    st.record W q y = { st with msgs := (r, m, y) :: st.msgs } := by unfold DetSt.record; rw [h]

def Agrees (g : Hash) (st : DetSt) : Prop := ∀ ch ∈ st.checks, g ch.2.2.1 = ch.2.2.2

theorem agrees_record (g : Hash) (st : DetSt) (h : Agrees g st) (W : CWords) (q : Query) :
    Agrees g (st.record W q (g q)) := by
  classical
  unfold DetSt.record
  split
  · exact h
  · split
    · exact h
    · intro ch hc
      rcases List.mem_cons.1 hc with rfl | hc
      · rfl
      · exact h _ hc

/-- All direct hash queries in the forger and verifier, including all answer branches. -/
noncomputable def points {α : Type} : OracleComp FSpec α → Finset Query := by
  classical
  exact OracleComp.construct (fun _ => ∅) fun q _ tails =>
    match q, tails with
    | .inl (.inr q), tails => insert q (Finset.univ.biUnion tails)
    | .inl (.inl _), tails => Finset.univ.biUnion tails
    | .inr _, tails => Finset.univ.biUnion tails

def Recorded (S : Finset Query) (st : DetSt) : Prop :=
  ∀ x ∈ S, ∃ ch ∈ st.checks, ch.2.2.1 = x

variable {G M D : Type} [DecidableEq G] [DecidableEq M]

def NewTag (covered : List D → D → Prop) (C : List D) (s s' : St G M D) : Prop :=
  ∃ e, s'.core.tag3 = e :: s.core.tag3 ∧ covered C e.2.2

open Classical in
noncomputable def tagFlag (covered : List D → D → Prop) (C : List D) (s s' : St G M D) :=
  decide (NewTag covered C s s')

def EarlyException (cov : List D → D → Prop) (b e : List D) (c : Core G M D) : Prop :=
  e.length < c.early.length ∨ ∃ k < c.early.length, Xk cov b e k

def HasTag (cov : List D → D → Prop) (C : List D) (c : Core G M D) : Prop :=
  ∃ x ∈ c.tag3, cov C x.2.2

def Observed (cov : List D → D → Prop) (b e : List D) (c : Core G M D) : Prop :=
  HasTag cov (b ++ e) c ∨ EarlyException cov b e c

theorem hidden_observed (cov : List D → D → Prop)
    (mono : ∀ a b g, (∀ y ∈ a, y ∈ b) → cov a g → cov b g)
    {b e : List D} {l : ℕ} {s : St G M D} (hi : Inv b e l s)
    (bad : detBadH cov s.core) : Observed cov b e s.core := by
  by_cases h : s.core.early.length ≤ e.length
  · exact (detBadH_imp cov mono hi h bad).imp_right Or.inr
  · exact .inr (.inl (by omega))

end ShrincsGolfCandidate.J3
