-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedProjKey
import ShrincsGolfCandidate.S2795.RedDetDef

/-!
# Projection: the forger as a player of the digest game (`RedProjRun.lean`)

With the hash, the salts and the coins fixed, the detached game is the function `runV`. `player` is the same forger in the digest game: a
call of the message hash is a digest query, every other call is an `other` step, and it answers itself from the secrets `w`, the counter
tables and the other answers `g`, and the answers `fib`. Both use one unit of budget per step. `lock`: the two runs stay in step (`J`).
-/

namespace ShrincsGolfCandidate.S2795.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv Core advSeen isHonestSig emptyCore)
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Eager ShrincsGolfCandidate.S2795.Red
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (Sizes95)
open ShrincsGolfCandidate.S2795.Cost (detBadH)
open scoped ENNReal

namespace Proj

abbrev FSpec : OracleSpec ((ℕ ⊕ Query) ⊕ Message) := World + SigningSpec Sizes95

/-- Coins: entry `(i, n)` serves coin number `i` if it has `n + 1` sides. -/
abbrev Tape : Type := ℕ × ℕ → ℕ
def coinOf (tp : Tape) (i n : ℕ) : Fin (n + 1) := ⟨tp (i, n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- The decoder of the key `w`, `raw`. -/
noncomputable abbrev dK (w : Plant) (raw : CtrTab) : BitVec 256 → Option GoodDigest := decKey (l3CarryOf w.vals) (wordsOf raw)

section
variable (w : Plant) (pm : MsgTab) (raw : CtrTab)

/-- `detCall` on the hash `H`. -/
noncomputable def callV (H : Hash) (st : DetSt) (q : Query) : BitVec 256 × DetSt :=
  match openAns w.vals raw st.sd (st.sw raw) q with
  | some a => (a, st)
  | none => (H q, st.record raw q (H q))

/-- `detSign` on the hash `H`. -/
noncomputable def signV (H : Hash) (st : DetSt) (m : Message) : Option Sig × DetSt :=
  signDone w raw st m ((firstV (fun i => dK w raw (H (wireHMsg (rAt (rOfAns (pm m)) i) m))) M_FTS 0).map fun y => (rAt (rOfAns (pm m)) y.1, y.2))

/-- `detRun` on the hash `H` and the coins `tp`: the state at the end. -/
noncomputable def runV (H : Hash) (tp : Tape) {α : Type} : OracleComp FSpec α → ℕ → ℕ → ℕ → DetSt → DetSt :=
  OracleComp.construct (fun _ _ _ _ st => st) fun q _ next i rem srem st =>
    match q, next with
    | .inl (.inl n), next => next (coinOf tp i n) (i + 1) rem srem st
    | .inl (.inr q), next => match rem with
      | 0 => st
      | rem + 1 => next (callV w raw H st q).1 i rem srem (callV w raw H st q).2
    | .inr m, next => match rem, srem with
      | rem + 1, srem + 1 => next (signV w pm raw H st m).1 i rem srem (signV w pm raw H st m).2
      | _, _ => st

/-- **The forger in the digest game.** -/
noncomputable def player (g : Hash) (fib : FibTab) (tp : Tape) {α : Type} : OracleComp FSpec α → ℕ → DetSt → Adv Salt Message GoodDigest :=
  OracleComp.construct (fun _ _ _ => .done) fun q _ next i st =>
    match q, next with
    | .inl (.inl n), next => next (coinOf tp i n) (i + 1) st
    | .inl (.inr q), next => match hMsgFrame q with
      | some (r, m) => .hq (ofR r) m fun o => next (fib ((r, m), o)) i (st.record raw q (fib ((r, m), o)))
      | none => .other (next (callV w raw g st q).1 i (callV w raw g st q).2)
    | .inr m, next => .sign m fun o => next (signDone w raw st m (o.map fun y => (toR y.1, y.2))).1 i (signDone w raw st m (o.map fun y => (toR y.1, y.2))).2
end

/-! ### States in step -/

theorem openAns_hMsg {v : CircuitVals} {raw : CtrTab} {sd : List GoodDigest} {sw : Words} {q : Query} {a : RVal × Message} (h : hMsgFrame q = some a) :
    openAns v raw sd sw q = none := by
  have ht := queryTag_of_hMsgFrame h
  have h1 : frame q = none := frame_none_of_tag (by rw [ht]; decide)
  have h2 : repFrame q = none := repFrame_none_of_tag (by rw [ht]; decide)
  have h3 : wotsFrame q = none := by
    cases e : wotsFrame q with
    | none => rfl
    | some b => have := queryTag_of_wotsFrame e; rw [ht] at this; exact absurd this (by decide)
  unfold openAns; rw [h1, h2, h3]

theorem record_hMsg (raw : CtrTab) (st : DetSt) {q : Query} {r : RVal} {m : Message} (h : hMsgFrame q = some (r, m)) (y : BitVec 256) :
    st.record raw q y = { st with msgs := (r, m, y) :: st.msgs } := by unfold DetSt.record; rw [h]

/-- The two runs agree on what the forger saw and what was signed. -/
structure J (w : Plant) (pm : MsgTab) (raw : CtrTab) (T : DigTab) (st : DetSt) (c : Core Salt Message GoodDigest) : Prop where
  tinv : TInv (decPrm (dK w raw)) (r0Of pm) T c
  msgs : ∀ r m y, (r, m, y) ∈ st.msgs → dK w raw y = T (ofR r, m) ∧ ∀ g, T (ofR r, m) = some g → (ofR r, m, g) ∈ advSeen c ∨ IsSignedAt c m (ofR r)
  signed : ∀ m x, IsSignedAt c m x → ∃ g, (m, toR x, g) ∈ st.sigs
  sigs : ∀ x ∈ st.sigs, x.2.2 ∈ c.sd

section
variable {w : Plant} {pm : MsgTab} {raw : CtrTab} {T : DigTab}

theorem J.empty : J w pm raw T ⟨[], [], []⟩ emptyCore where
  tinv := tinv_empty _ _ _
  msgs _ _ _ h := by cases h
  signed m x h := by obtain ⟨g, h | ⟨k, h⟩⟩ := h <;> simp [emptyCore] at h
  sigs _ h := by cases h

theorem J.sd {st : DetSt} {c : Core Salt Message GoodDigest} (j : J w pm raw T st c) : ∀ y ∈ st.sd, y ∈ c.sd := fun x hx => by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx; exact j.sigs s hs

/-- One digest query. -/
theorem J.hash {st : DetSt} {c : Core Salt Message GoodDigest} (j : J w pm raw T st c) (r : RVal) (m : Message) (y : BitVec 256) (hy : dK w raw y = T (ofR r, m)) :
    (ehqLookup T (ofR r) m (etouch (decPrm (dK w raw)) m (r0Of pm) T c)).1 = T (ofR r, m) ∧
      J w pm raw T { st with msgs := (r, m, y) :: st.msgs } (ehqLookup T (ofR r) m (etouch (decPrm (dK w raw)) m (r0Of pm) T c)).2 := by
  obtain ⟨t1, t2, t3, t4⟩ := etouch_props (decPrm (dK w raw)) m (r0Of pm) T c j.tinv
  obtain ⟨q1, q2, q3, q4, q5⟩ := ehqLookup_props t1 (ofR r) m t2
  have G := t3.trans q3
  refine ⟨q1, q2, fun r' m' y' h => ?_, fun m' x h => j.signed m' x (t4 m' x (q4 m' x h)), fun x hx => G.sd _ (j.sigs x hx)⟩
  rcases List.mem_cons.1 h with h | h
  · cases h; exact ⟨hy, q5⟩
  · obtain ⟨a, b⟩ := j.msgs r' m' y' h
    exact ⟨a, fun g hg => (b g hg).imp (G.seen _) (G.signed _ _)⟩

theorem addSig_mem (st : DetSt) (x y : Signed) : y ∈ (st.addSig x).sigs ↔ y = x ∨ y ∈ st.sigs := by
  unfold DetSt.addSig
  split_ifs with h
  · exact ⟨.inr, fun a => a.elim (fun e => e ▸ h) id⟩
  · exact List.mem_cons
theorem addSig_rest (st : DetSt) (x : Signed) : (st.addSig x).msgs = st.msgs ∧ (st.addSig x).checks = st.checks := by
  unfold DetSt.addSig; split_ifs <;> exact ⟨rfl, rfl⟩

/-- One signature: both signers stop at the same salt and digest. -/
theorem J.sign {H : Hash} (hH : ∀ r m, dK w raw (H (wireHMsg r m)) = T (ofR r, m)) {st : DetSt} {c : Core Salt Message GoodDigest}
    (j : J w pm raw T st c) (m : Message) :
    signDone w raw st m ((esignLookup T m (etouch (decPrm (dK w raw)) m (r0Of pm) T c)).1.map fun y => (toR y.1, y.2)) = signV w pm raw H st m ∧
      J w pm raw T (signV w pm raw H st m).2 (esignLookup T m (etouch (decPrm (dK w raw)) m (r0Of pm) T c)).2 := by
  obtain ⟨t1, t2, t3, t4⟩ := etouch_props (decPrm (dK w raw)) m (r0Of pm) T c j.tinv
  set c1 := etouch (decPrm (dK w raw)) m (r0Of pm) T c
  obtain ⟨q1, q2, q3, q4, q5⟩ := esignLookup_props t1 m t2
  have G := t3.trans q3
  have hh := t1.hon m t2
  rw [show (decPrm (dK w raw)).T = M_FTS from rfl] at hh
  have e1 : (esignLookup T m c1).1.map (fun y => (toR y.1, y.2)) =
      (firstV (fun i => dK w raw (H (wireHMsg (rAt (rOfAns (pm m)) i) m))) M_FTS 0).map fun y => (rAt (rOfAns (pm m)) y.1, y.2) := by
    rw [q1, hh, walk_first m (r0Of pm m) T M_FTS 0 _ fun p hp => absurd rfl hp, Option.map_map]
    have eL : ∀ i, (decPrm (dK w raw)).line (r0Of pm m) i = ofR (rAt (rOfAns (pm m)) i) := fun i => (ofR_rAt _ _).symm
    simp only [eL, ← hH]
    congr 1; funext y; simp only [Function.comp, toR_ofR]
  have e2 : signDone w raw st m ((esignLookup T m c1).1.map fun y => (toR y.1, y.2)) = signV w pm raw H st m := by rw [e1]; rfl
  refine ⟨e2, e2 ▸ ?_⟩
  cases ho : (esignLookup T m c1).1 with
  | none =>
    refine ⟨q2, fun r' m' y' h => ?_, fun m' x h => ?_, fun x hx => G.sd _ (j.sigs x hx)⟩
    · obtain ⟨a, b⟩ := j.msgs r' m' y' h
      exact ⟨a, fun g hg => (b g hg).imp (G.seen _) (G.signed _ _)⟩
    · rcases q4 m' x h with h | ⟨rfl, h⟩
      · exact j.signed m' x (t4 m' x h)
      · obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (ewalk_some_acc _ _ _ _ _ _ _ x (hh.symm.trans h))
        rw [q1, h, Option.bind_some, hg] at ho; cases ho
  | some y =>
    obtain ⟨x0, g0⟩ := y
    obtain ⟨a1, a2⟩ := q5 x0 g0 ho
    have hon : (c1.mst m).hon = some x0 := by
      rw [q1] at ho
      obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.1 ho
      obtain ⟨g, -, hy⟩ := Option.map_eq_some_iff.1 hy
      rw [hx, (Prod.mk.inj hy).1]
    change J w pm raw T (st.addSig (m, toR x0, g0)) _
    refine ⟨q2, fun r' m' y' h => ?_, fun m' x h => ?_, fun x hx => ?_⟩
    · rw [(addSig_rest _ _).1] at h
      obtain ⟨a, b⟩ := j.msgs r' m' y' h
      exact ⟨a, fun g hg => (b g hg).imp (G.seen _) (G.signed _ _)⟩
    · rcases q4 m' x h with h | ⟨rfl, h⟩
      · obtain ⟨g, hg⟩ := j.signed m' x (t4 m' x h)
        exact ⟨g, (addSig_mem _ _ _).2 (.inr hg)⟩
      · rw [hon] at h; obtain rfl := Option.some.inj h
        exact ⟨g0, (addSig_mem _ _ _).2 (.inl rfl)⟩
    · rcases (addSig_mem _ _ _).1 hx with rfl | hx
      · exact a2
      · exact G.sd _ (j.sigs x hx)

end

end Proj

end ShrincsGolfCandidate.S2795.Security
