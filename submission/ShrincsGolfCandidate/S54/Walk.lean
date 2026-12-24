-- Modified 2026-12-18 by Kasimir for the paired digest law and encoded program.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S54.Bridge
import ShrincsGolfCandidate.Match.RedPkJKey
import ShrincsGolfCandidate.Match.J4Early
set_option debug.skipKernelTC true

/-! The digest distribution of a stride key has the same coverage and
second moment as a sequential key with the same acceptance and digest laws.
The adapter preserves all functionals of the digest tapes. -/
namespace ShrincsGolfCandidate.S54

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769 (HTPos  wgt WIRE_MULT M_FTS)
open CodeW.Paired (Selection)
open scoped ENNReal

noncomputable def coverageParams (P : Params S2769.PairedVerify.Item) :
    Bgs4.Ext2899.R97.Prm S2769.SaltCore.Salt S2769.PairedVerify.Item :=
  ⟨S2769.SaltCore.lineG, P.T, S2769.SaltCore.r0Dist, P.acc, P.dist, P.oth⟩

structure IsKey (S : Finset HTPos) (P : Params S2769.PairedVerify.Item) : Prop where
  line : P.line = lineG
  r0 : P.r0Dist = r0Dist
  attempts : P.T ≤ 2^26
  acc : P.accProb = ((wgt S * Fintype.card Selection * WIRE_MULT : Nat) : ℝ≥0∞) / 2 ^ 256
  dist : 0 < wgt S → ∀ g : S2769.PairedVerify.Item, Pr[= g | P.dist] =
    if g.pos ∈ S then (g.pos.slot : ℝ≥0∞) / ((wgt S * Fintype.card Selection : Nat) : ℝ≥0∞) else 0

theorem IsKey.digest {S : Finset HTPos} {P : Params S2769.PairedVerify.Item} (h : IsKey S P) :
    S2769.Red.PkJ.DigestLaw S (coverageParams P) := ⟨h.acc, h.dist⟩

theorem IsKey.acc_le {S : Finset HTPos} {P : Params S2769.PairedVerify.Item} (h : IsKey S P) :
    P.accProb.toReal ≤ 1 / 2^16 := h.digest.acc_le

end ShrincsGolfCandidate.S54

/-! Projection of fresh replies onto private seeds and public digest tables.
All tables are indexed by canonical field elements, so no additional bits of
the secret reply are accessible through the message hash. -/
namespace ShrincsGolfCandidate.S54

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899
open S2769 (HTPos WIRE_T M_FTS)
open S2769.Red (AliveAt CWords MsgTab)
open S2769.Red.PkJ (decKey accB decDist)
open S2795.Security.Proj (tab tab_absorb mem_support_tab swap2 HashAbsorbs absorbs_unique
  absorbs_tableDraw unifFiber mem_support_unifFiber unif_fiber_split_bind)
open S2795.Wire (wireHMsg)
open S2795.Budgets (extend tableDraw)
open scoped ENNReal

structure Tabs (G Msg D R : Type) where
  r0 : Msg → R
  T : G × Msg → Option D
  Gd : G × Msg → D

def accDist {G D R : Type} (P : Prm G D R) : ProbComp (Option D) :=
  P.acc >>= fun b => if b then P.dist >>= fun g => pure (some g) else pure none

variable {G Msg D R : Type} [DecidableEq G] [DecidableEq Msg]

structure Absorbs (P : Prm G D R) (S : ProbComp (Tabs G Msg D R)) : Prop where
  r0 : ∀ (m : Msg) (γ : Type) (k : Tabs G Msg D R → ProbComp γ),
    𝒮[P.r0Dist >>= fun v => S >>= fun t => k { t with r0 := Function.update t.r0 m v }] = 𝒮[S >>= k]
  T : ∀ (p : G × Msg) (γ : Type) (k : Tabs G Msg D R → ProbComp γ),
    𝒮[accDist P >>= fun v => S >>= fun t => k { t with T := Function.update t.T p v }] = 𝒮[S >>= k]
  Gd : ∀ (p : G × Msg) (γ : Type) (k : Tabs G Msg D R → ProbComp γ),
    𝒮[P.dist >>= fun v => S >>= fun t => k { t with Gd := Function.update t.Gd p v }] = 𝒮[S >>= k]


variable (dec : BitVec 256 → Option S2769.PairedVerify.Item)

noncomputable def decPrm : Params S2769.PairedVerify.Item :=
  ⟨lineG, M_FTS, r0Dist, accB dec <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256)), decDist dec, pure false⟩

theorem accDist_decPrm :
    𝒮[accDist (decPrm dec)] = 𝒮[dec <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] :=
  S2769.Red.PkJ.accDist_decPrm dec

theorem isKey_decKey {car : Nat → Nat} {W : CWords} {S : Finset HTPos}
    (hc : ∀ lf, car lf < WIRE_T) (hS : ∀ p, p ∈ S ↔ AliveAt W p) :
    IsKey S (decPrm (decKey car W)) := by
  have h := S2769.Red.PkJ.isKey_decKey hc hS
  exact ⟨rfl, rfl, show M_FTS ≤ 2^26 by decide, h.acc, h.dist⟩

/-- What `dec` returns at every salt and message. -/
abbrev DigTab : Type := Salt × Message → Option S2769.PairedVerify.Item
/-- An answer for every salt, message and result. -/
abbrev FibTab : Type := (Salt × Message) × Option S2769.PairedVerify.Item → BitVec 256

noncomputable def ST : ProbComp DigTab := tab fun _ => accDist (decPrm dec)
noncomputable def SF : ProbComp FibTab := tab fun k => unifFiber dec k.2

/-- The hash with the digest answers given by `fib` and `T`. -/
noncomputable def mergeH (g : Hash) (fib : FibTab) (T : DigTab) : Hash := fun q =>
  match hMsgFrameM q with
  | some (r, m) => fib ((r, m), T (r, m))
  | none => g q

theorem mergeH_hMsg (g : Hash) (fib : FibTab) (T : DigTab) (r : Salt) (m : Message) : mergeH g fib T (wireHMsg (widen r) m) = fib ((r, m), T (r, m)) := by
  unfold mergeH; rw [hMsgFrameM_wireHMsg]
theorem mergeH_other (g : Hash) (fib : FibTab) (T : DigTab) {q : Query} (h : hMsgFrameM q = none) : mergeH g fib T q = g q := by
  unfold mergeH; rw [h]

theorem mergeH_update_N (g : Hash) (fib : FibTab) (T : DigTab) {q : Query} (hq : hMsgFrameM q = none) (u : BitVec 256) :
    Function.update (mergeH g fib T) q u = mergeH (Function.update g q u) fib T := by
  funext x
  by_cases e : x = q
  · subst e; rw [Function.update_self, mergeH_other _ _ _ hq, Function.update_self]
  · rw [Function.update_of_ne e]; unfold mergeH
    cases hMsgFrameM x with
    | none => dsimp only; rw [Function.update_of_ne e]
    | some a => rfl

theorem mergeH_update_H (g : Hash) (fib : FibTab) (T : DigTab) (r : Salt) (m : Message) (o : Option S2769.PairedVerify.Item) (v : BitVec 256) :
    Function.update (mergeH g fib T) (wireHMsg (widen r) m) v = mergeH g (Function.update fib ((r, m), o) v) (Function.update T (r, m) o) := by
  funext x
  by_cases e : x = wireHMsg (widen r) m
  · subst e; rw [Function.update_self, mergeH_hMsg, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne e]
    cases hx : hMsgFrameM x with
    | none => rw [mergeH_other _ _ _ hx, mergeH_other _ _ _ hx]
    | some a =>
      obtain ⟨r', m'⟩ := a
      obtain rfl := wireHMsg_of_hMsgFrameM hx
      have hne : (r', m') ≠ (r, m) := fun h => e (by cases h; rfl)
      rw [mergeH_hMsg, mergeH_hMsg, Function.update_of_ne hne, Function.update_of_ne fun h => hne (congrArg Prod.fst h)]

/-- The fresh answers, digest table first. -/
noncomputable def SH (D : Finset Query) : ProbComp Hash := tableDraw D >>= fun g => SF dec >>= fun fib => ST dec >>= fun T => pure (mergeH (extend D ∅ g) fib T)

theorem absorbs_SH (D : Finset Query) : HashAbsorbs D (SH dec D) := by
  intro q hqD γ k
  unfold SH
  simp only [bind_assoc, pure_bind]
  cases hmq : hMsgFrameM q with
  | none =>
    simp only [mergeH_update_N _ _ _ hmq]
    have h := absorbs_tableDraw D q hqD γ fun h => SF dec >>= fun fib => ST dec >>= fun T => k (mergeH h fib T)
    simpa only [bind_assoc, pure_bind] using h
  | some rm =>
    obtain ⟨r, m⟩ := rm
    obtain rfl := wireHMsg_of_hMsgFrameM hmq
    rw [unif_fiber_split_bind dec, R97ProbBase.evalSPMF_bind_left (accDist_decPrm dec).symm]
    trans 𝒮[accDist (decPrm dec) >>= fun o => tableDraw D >>= fun g => unifFiber dec o >>= fun v => SF dec >>= fun fib => ST dec >>= fun T =>
      k (mergeH (extend D ∅ g) (Function.update fib ((r, m), o) v) (Function.update T (r, m) o))]
    · apply evalSPMF_bind_congr'; intro o
      rw [swap2]
      apply evalSPMF_bind_congr'; intro g
      apply evalSPMF_bind_congr'; intro v
      apply evalSPMF_bind_congr'; intro fib
      apply evalSPMF_bind_congr'; intro T
      rw [mergeH_update_H _ _ _ _ _ o]
    trans 𝒮[accDist (decPrm dec) >>= fun o => tableDraw D >>= fun g => SF dec >>= fun fib => ST dec >>= fun T =>
      k (mergeH (extend D ∅ g) fib (Function.update T (r, m) o))]
    · apply evalSPMF_bind_congr'; intro o
      apply evalSPMF_bind_congr'; intro g
      exact tab_absorb (fun k : (Salt × Message) × Option S2769.PairedVerify.Item => unifFiber dec k.2) ((r, m), o)
        fun fib => ST dec >>= fun T => k (mergeH (extend D ∅ g) fib (Function.update T (r, m) o))
    rw [swap2]
    apply evalSPMF_bind_congr'; intro g
    rw [swap2]
    apply evalSPMF_bind_congr'; intro fib
    exact tab_absorb (fun _ : Salt × Message => accDist (decPrm dec)) (r, m) fun T => k (mergeH (extend D ∅ g) fib T)

/-- **The fresh answers, drawn through the digest table.** `k` may read the hash only on `D`. -/
theorem hash_split (D : Finset Query) {γ : Type} (k : Hash → ProbComp γ) (hk : ∀ h h' : Hash, (∀ q ∈ D, h q = h' q) → 𝒮[k h] = 𝒮[k h']) :
    𝒮[tableDraw D >>= fun g => k (extend D ∅ g)] =
      𝒮[tableDraw D >>= fun g => SF dec >>= fun fib => ST dec >>= fun T => k (mergeH (extend D ∅ g) fib T)] := by
  have h := absorbs_unique (absorbs_tableDraw D) (absorbs_SH dec D) k hk
  unfold SH at h
  simpa only [bind_assoc, pure_bind] using h

/-- On the support the answers decode to the digest table. -/
theorem dec_fib {fib : FibTab} {T : DigTab} (hf : fib ∈ support (SF dec)) (hT : T ∈ support (ST dec)) (r : Salt) (m : Message) :
    dec (fib ((r, m), T (r, m))) = T (r, m) := by
  refine mem_support_unifFiber dec ?_ (mem_support_tab hf ((r, m), T (r, m)))
  have h := mem_support_tab hT (r, m)
  have h' : T (r, m) ∈ support (dec <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))) := by
    rw [mem_support_iff, ← probOutput_evalSPMF, ← accDist_decPrm, probOutput_evalSPMF, ← mem_support_iff]; exact h
  rw [support_map] at h'
  obtain ⟨a, _, e⟩ := h'
  exact ⟨a, e⟩


/-- The private 256-bit reply is fixed per message. -/
noncomputable def r0Of (pm : MsgTab) : Message → Seed := fun m => seedOf (pm m)

noncomputable def SR : ProbComp (Tabs Salt Message S2769.PairedVerify.Item Seed) :=
  ($ᵗ MsgTab) >>= fun pm => ST dec >>= fun T => tab (fun _ : Salt × Message => decDist dec) >>= fun Gd => pure ⟨r0Of pm, T, Gd⟩

theorem absorbs_SR : Absorbs (decPrm dec) (SR dec) where
  r0 := by
    intro m γ k
    unfold SR
    simp only [bind_assoc, pure_bind]
    change 𝒮[r0Dist >>= _] = _
    unfold r0Dist
    rw [map_eq_bind_pure_comp, bind_assoc]
    simp only [Function.comp, pure_bind]
    have hupd : ∀ (pm : MsgTab) (u : BitVec 256), Function.update (r0Of pm) m (seedOf u) = r0Of (Function.update pm m u) := by
      intro pm u; funext m'
      by_cases e : m' = m
      · subst e; simp [r0Of]
      · simp [r0Of, Function.update_of_ne e]
    simp only [hupd]
    let _ : Fintype Message := Fintype.ofFinite _
    exact S2795.Budgets.absorb m fun pm => ST dec >>= fun T => tab (fun _ : Salt × Message => decDist dec) >>= fun Gd => k ⟨r0Of pm, T, Gd⟩
  T := by
    intro p γ k
    unfold SR; simp only [bind_assoc, pure_bind]; rw [swap2]
    apply evalSPMF_bind_congr'; intro pm
    exact tab_absorb (fun _ => accDist (decPrm dec)) p fun T => tab (fun _ : Salt × Message => decDist dec) >>= fun Gd => k ⟨r0Of pm, T, Gd⟩
  Gd := by
    intro p γ k
    unfold SR; simp only [bind_assoc, pure_bind]; rw [swap2]
    apply evalSPMF_bind_congr'; intro pm
    rw [swap2]
    apply evalSPMF_bind_congr'; intro T
    exact tab_absorb (fun _ => decDist dec) p fun Gd => k ⟨r0Of pm, T, Gd⟩



end ShrincsGolfCandidate.S54

/-! The deterministic table walk uses a separate seed type. Its public
result is the first success in the decoded message-hash table. -/
namespace ShrincsGolfCandidate.S54

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769 (M_FTS)
open S2769.Red (MsgTab)
open S2769.Red.PkJ (firstV)
open S2795.Wire (wireHMsg)

variable {G D R Msg : Type} [DecidableEq G] [DecidableEq Msg]

def ewalk (P : Prm G D R) (m : Msg) (r0 : R) (V : G × Msg → Option D) :
    Nat → Nat → (G × Msg → Option (Option D)) → Option G × (G × Msg → Option (Option D))
  | 0, _, cache => (none, cache)
  | n + 1, i, cache =>
      match cache (P.line r0 i, m) with
      | some _ => ewalk P m r0 V n (i + 1) cache
      | none =>
        match V (P.line r0 i, m) with
        | some _ => (some (P.line r0 i), cache)
        | none => ewalk P m r0 V n (i + 1) (Function.update cache (P.line r0 i, m) (some none))

theorem walk_first (P : Params S2769.PairedVerify.Item) (m : Message) (r0 : Seed) (V : DigTab) : ∀ (n i : Nat) (κ : Salt × Message → Option (Option S2769.PairedVerify.Item)),
    (∀ p, κ p ≠ none → V p = none) →
      ((ewalk P m r0 V n i κ).1.bind fun x => (V (x, m)).map fun g => (x, g)) = (firstV (fun i => V (P.line r0 i, m)) n i).map fun y => (P.line r0 y.1, y.2)
  | 0, _, _, _ => rfl
  | n + 1, i, κ, hκ => by
    simp only [ewalk, firstV]
    cases hv : V (P.line r0 i, m) with
    | some g =>
      have hc : κ (P.line r0 i, m) = none := by by_contra h; rw [hκ _ h] at hv; cases hv
      simp only [hc, hv, Option.bind_some, Option.map_some]
    | none =>
      cases hc : κ (P.line r0 i, m) with
      | some a => exact walk_first P m r0 V n (i + 1) κ hκ
      | none =>
        refine walk_first P m r0 V n (i + 1) _ fun p hp => ?_
        by_cases e : p = (P.line r0 i, m)
        · subst e; exact hv
        · rw [Function.update_of_ne e] at hp; exact hκ p hp



/-- On supported hash tables the public point and its digest agree with
the first decoded success along the line determined by the private reply. -/
theorem decoded_first (dec : BitVec 256 → Option S2769.PairedVerify.Item) (pm : MsgTab)
    (m : Message) (g : Hash) {fib : FibTab} {V : DigTab}
    (hf : fib ∈ support (SF dec)) (hV : V ∈ support (ST dec)) :
    ((ewalk (decPrm dec) m (r0Of pm m) V M_FTS 0 (fun _ => none)).1.bind
      fun x => (V (x, m)).map fun d => (x, d)) =
      (firstV (fun j => dec (mergeH g fib V
        (wireHMsg (widen (lineG (seedOf (pm m)) j)) m))) M_FTS 0).map
        fun y => (lineG (seedOf (pm m)) y.1, y.2) := by
  rw [walk_first _ _ _ _ _ _ _ (by simp)]
  simp_rw [mergeH_hMsg, dec_fib dec hf hV]
  rfl


end ShrincsGolfCandidate.S54

/-! Stream coupling and early-digest freshness with private seeds.
The coverage functional reads only the digest law. -/
namespace ShrincsGolfCandidate.S54

open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv Core St MState HqPre SgPre emptyCore initSt sampleList popOr signLookup earlyUpd freshUpd)

open Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (sampleList_pop_law signLookup_early probEvent_bind_congr_supp ind XkT
  take_eraseIdx_self ev_congr_S ev_swap ev_const_mul ev_const ev_map_pure sampleList_pick_law
  probEvent_eq_ev_ind expectedValue_finset_sum' sum_ind_lt_eq sampleList_length_of_mem
  Xk_iff_XkT probEvent_exists_range_le' ind_of ind_of_not mul_le_amgm)
open J3 (EarlyException)
set_option linter.unusedSectionVars false
variable {R : Type}
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase (evalSPMF_bind_const_of_probFailure_zero evalSPMF_bind_left)
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-! ### 1. Stream substitution (the coupling) -/

private theorem swap3 {α β γ δ : Type} (A : ProbComp α) (B : ProbComp β) (X : ProbComp γ)
    (f : α → β → γ → ProbComp δ) :
    𝒮[A >>= fun a => B >>= fun b => X >>= fun x => f a b x] =
      𝒮[X >>= fun x => A >>= fun a => B >>= fun b => f a b x] := by
  rw [evalSPMF_bind_congr' A (fun a => evalSPMF_bind_bind_swap B X (f a))]
  exact evalSPMF_bind_bind_swap A X _

private theorem const2 {α β δ : Type} (A : ProbComp α) (B : ProbComp β) (Y : ProbComp δ) :
    𝒮[A >>= fun _ => B >>= fun _ => Y] = 𝒮[Y] := by
  rw [evalSPMF_bind_congr' A (fun _ => evalSPMF_bind_const_of_probFailure_zero B (by simp) Y)]
  exact evalSPMF_bind_const_of_probFailure_zero A (by simp) Y

/-- **Stream-substitution coupling.** Running from pre-sampled iid streams of any lengths `nb`, `ne`
    has the same core law as running with empty streams (all digests fresh). -/
theorem run_stream_law (P : Prm G D R) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (c : Core G Msg D) (nb ne : Nat),
      𝒮[sampleList P.dist nb >>= fun bR => sampleList P.dist ne >>= fun eR =>
          run P adv rem srem ⟨c, bR, eR⟩ >>= fun s => pure s.core] =
      𝒮[run P adv rem srem ⟨c, [], []⟩ >>= fun s => pure s.core] := by
  intro adv
  induction adv with
  | done =>
    intro rem srem c nb ne
    simp only [run, pure_bind]
    exact const2 _ _ _
  | hq r m k ih =>
    intro rem srem c nb ne
    cases rem with
    | zero => simp only [run, pure_bind]; exact const2 _ _ _
    | succ rem =>
      simp only [run, hqStep, bind_assoc]
      rw [swap3]
      apply evalSPMF_bind_congr'; intro pre
      cases pre with
      | fin a c1 =>
        simp only [pure_bind]
        exact ih a rem srem c1 nb ne
      | early x c1 =>
        simp only [bind_assoc, pure_bind]
        rw [evalSPMF_bind_congr' _ (fun bR => sampleList_pop_law P.dist ne
          (fun p => run P (k (some p.1)) rem srem ⟨earlyUpd m x p.1 c1, bR, p.2⟩ >>= fun s => pure s.core))]
        rw [evalSPMF_bind_bind_swap]
        simp only [popOr, bind_assoc, pure_bind]
        apply evalSPMF_bind_congr'; intro g
        exact ih (some g) rem srem (earlyUpd m x g c1) nb (ne - 1)
  | sign m k ih =>
    intro rem srem c nb ne
    cases rem with
    | zero => simp only [run, pure_bind]; exact const2 _ _ _
    | succ rem =>
      cases srem with
      | zero => simp only [run, pure_bind]; exact const2 _ _ _
      | succ srem =>
        simp only [run, signStep, bind_assoc]
        rw [swap3]
        apply evalSPMF_bind_congr'; intro pre
        cases pre with
        | fin a c1 =>
          simp only [pure_bind]
          exact ih a rem srem c1 nb ne
        | fresh x c1 =>
          simp only [bind_assoc, pure_bind]
          rw [evalSPMF_bind_congr' _ (fun a => evalSPMF_bind_bind_swap (sampleList P.dist ne)
            (popOr P.dist a) (fun eR p =>
              run P (k (some (x, p.1))) rem srem ⟨freshUpd m x p.1 c1, p.2, eR⟩ >>= fun s => pure s.core))]
          rw [sampleList_pop_law P.dist nb
            (fun p => sampleList P.dist ne >>= fun eR =>
              run P (k (some (x, p.1))) rem srem ⟨freshUpd m x p.1 c1, p.2, eR⟩ >>= fun s => pure s.core)]
          simp only [popOr, bind_assoc, pure_bind]
          apply evalSPMF_bind_congr'; intro g
          exact ih (some (x, g)) rem srem (freshUpd m x g c1) (nb - 1) ne
  | other k ih =>
    intro rem srem c nb ne
    cases rem with
    | zero => simp only [run, pure_bind]; exact const2 _ _ _
    | succ rem =>
      simp only [run, otherStep, bind_assoc, pure_bind]
      rw [swap3]
      apply evalSPMF_bind_congr'; intro b
      exact ih rem srem _ nb ne

/-- Corollary: the detached game is the blind game read through its core. -/
theorem detGame_eq_blind (P : Prm G D R) (adv : Adv G Msg D) (Q L N : Nat) :
    𝒮[detGame P adv Q L] =
      𝒮[sampleList P.dist L >>= fun b => sampleList P.dist N >>= fun e =>
          run P adv Q L (initSt b e) >>= fun s => pure s.core] :=
  (run_stream_law P adv Q L emptyCore L N).symm


/-- Adapter for existing lookup and coverage lemmas. They do not use the
search line or the law of its starting point. -/
def lookupParams (P : Prm G D R) : R97.Prm G D :=
  ⟨fun x _ => x, P.T, (fun z => P.line z 0) <$> P.r0Dist, P.acc, P.dist, P.oth⟩

/-- Support of the stream-free lookup: the core only changes in `cache`/`tag3`, and an early
    pre-result comes from a hidden honest point. -/
theorem hqLookup_support (P : Prm G D R) (r : G) (m : Msg) (c : Core G Msg D) :
    ∀ pre ∈ support (hqLookup P r m c),
      (∃ a c2, pre = .fin a c2 ∧ c2.sd = c.sd ∧ c2.basePops = c.basePops ∧ c2.early = c.early ∧
        c2.mst = c.mst ∧ c2.otherBad = c.otherBad) ∨
      (∃ x, pre = .early x c ∧ c.mst m = .hidden x) := by
  have he : hqLookup P r m c = R97.hqLookup (lookupParams P) r m c := by
    unfold hqLookup R97.hqLookup
    cases c.mst m <;> rfl
  rw [he]
  exact R97.hqLookup_support (lookupParams P) r m c

theorem hqStep_early_mono (P : Prm G D R) (r : G) (m : Msg) (s : St G Msg D) :
    ∀ p ∈ support (hqStep P r m s), s.core.early.length ≤ p.2.core.early.length := by
  intro p hp
  unfold hqStep hqPre at hp
  simp only [mem_support_bind_iff] at hp
  obtain ⟨pre, hpre, hfin⟩ := hp
  obtain ⟨c1, hc1, hpre1⟩ := hpre
  obtain ⟨_, _, _, hearly1, _, _, _, _⟩ := touch_support P m s.core c1 hc1
  rcases hqLookup_support P r m c1 pre hpre1 with ⟨a, c2, rfl, _, _, hearly2, _, _⟩ |
      ⟨x, rfl, _⟩
  · simp only [support_pure, Set.mem_singleton_iff] at hfin
    subst hfin
    show s.core.early.length ≤ c2.early.length
    rw [hearly2, hearly1]
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hfin
    obtain ⟨q, _, rfl⟩ := hfin
    show s.core.early.length ≤ (earlyUpd m x q.1 c1).early.length
    simp only [earlyUpd, List.length_append, List.length_singleton]
    rw [hearly1]; omega

theorem signStep_early_mono (P : Prm G D R) (m : Msg) (s : St G Msg D) :
    ∀ p ∈ support (signStep P m s), s.core.early.length ≤ p.2.core.early.length := by
  intro p hp
  unfold signStep sgPre at hp
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨pre, ⟨c1, hc1, rfl⟩, hfin⟩ := hp
  obtain ⟨_, _, _, hearly1, _, _, _, _⟩ := touch_support P m s.core c1 hc1
  obtain ⟨hfinE, hfreshE⟩ := signLookup_early m c1
  cases hsl : signLookup m c1 with
  | fin a c2 =>
    rw [hsl] at hfin
    simp only [support_pure, Set.mem_singleton_iff] at hfin
    subst hfin
    show s.core.early.length ≤ c2.early.length
    rw [hfinE a c2 hsl, hearly1]
  | fresh x c2 =>
    rw [hsl] at hfin
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hfin
    obtain ⟨q, _, rfl⟩ := hfin
    have h2 := hfreshE x c2 hsl
    subst h2
    show s.core.early.length ≤ (freshUpd m x q.1 c2).early.length
    simp only [freshUpd]; rw [hearly1]

theorem run_early_mono (P : Prm G D R) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (s : St G Msg D),
      ∀ s' ∈ support (run P adv rem srem s), s.core.early.length ≤ s'.core.early.length := by
  intro adv
  induction adv with
  | done =>
    intro rem srem s s' hs'
    simp only [run, support_pure, Set.mem_singleton_iff] at hs'
    subst hs'; exact le_rfl
  | hq r m k ih =>
    intro rem srem s s' hs'
    cases rem with
    | zero =>
      simp only [run, support_pure, Set.mem_singleton_iff] at hs'
      subst hs'; exact le_rfl
    | succ rem =>
      simp only [run, mem_support_bind_iff] at hs'
      obtain ⟨p, hp, hs'⟩ := hs'
      exact (hqStep_early_mono P r m s p hp).trans (ih p.1 rem srem p.2 s' hs')
  | sign m k ih =>
    intro rem srem s s' hs'
    cases rem with
    | zero =>
      simp only [run, support_pure, Set.mem_singleton_iff] at hs'
      subst hs'; exact le_rfl
    | succ rem =>
      cases srem with
      | zero =>
        simp only [run, support_pure, Set.mem_singleton_iff] at hs'
        subst hs'; exact le_rfl
      | succ srem =>
        simp only [run, mem_support_bind_iff] at hs'
        obtain ⟨p, hp, hs'⟩ := hs'
        exact (signStep_early_mono P m s p hp).trans (ih p.1 rem srem p.2 s' hs')
  | other k ih =>
    intro rem srem s s' hs'
    cases rem with
    | zero =>
      simp only [run, support_pure, Set.mem_singleton_iff] at hs'
      subst hs'; exact le_rfl
    | succ rem =>
      simp only [run, mem_support_bind_iff] at hs'
      obtain ⟨s1, hs1, hs'⟩ := hs'
      unfold otherStep at hs1
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hs1
      obtain ⟨b, _, rfl⟩ := hs1
      have h := ih rem srem _ s' hs'
      exact h

/-- Once more than `k` early hits happened, the event `k < K` holds surely. -/
theorem bind_run_event_one (P : Prm G D R) {α : Type} (mx : ProbComp α) (a : α → Adv G Msg D)
    (f : α → St G Msg D) (rem srem k : Nat) (h : ∀ x ∈ support mx, k < (f x).core.early.length) :
    Pr[fun s => k < s.core.early.length | mx >>= fun x => run P (a x) rem srem (f x)] = 1 := by
  rw [probEvent_eq_one_iff]
  refine ⟨by simp, fun s hs => ?_⟩
  simp only [mem_support_bind_iff] at hs
  obtain ⟨x, hx, hs⟩ := hs
  exact lt_of_lt_of_le (h x hx) (run_early_mono P (a x) rem srem (f x) s hs)

/-! ### 2. Freshness: `Pr[k < K]` reads only the first `k` early digests -/

private theorem take_pos_nil {l : List D} {n : Nat} (hn : 0 < n) (h : ([] : List D).take n = l.take n) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons a t =>
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp at h

/-- **Freshness of the early stream.** From a state whose early log has length `j`, the probability of
    `k < K` is the same for two early streams that agree on their first `k − j` entries. -/
theorem run_early_take (P : Prm G D R) (k : Nat) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (c : Core G Msg D) (br er er' : List D),
      er.take (k - c.early.length) = er'.take (k - c.early.length) →
      Pr[fun s => k < s.core.early.length | run P adv rem srem ⟨c, br, er⟩] =
        Pr[fun s => k < s.core.early.length | run P adv rem srem ⟨c, br, er'⟩] := by
  intro adv
  induction adv with
  | done =>
    intro rem srem c br er er' _
    simp only [run, probEvent_pure]
  | hq r m kk ih =>
    intro rem srem c br er er' hag
    cases rem with
    | zero => simp only [run, probEvent_pure]
    | succ rem =>
      simp only [run, hqStep, bind_assoc]
      apply probEvent_bind_congr_supp
      intro pre hpre
      unfold hqPre at hpre
      simp only [mem_support_bind_iff] at hpre
      obtain ⟨c1, hc1, hpre1⟩ := hpre
      obtain ⟨_, _, _, hearly1, _, _, _, _⟩ := touch_support P m c c1 hc1
      rcases hqLookup_support P r m c1 pre hpre1 with ⟨a, c2, rfl, _, _, hearly2, _, _⟩ |
          ⟨x, rfl, _⟩
      · simp only [pure_bind]
        apply ih a rem srem c2 br er er'
        rw [hearly2, hearly1]; exact hag
      · simp only [bind_assoc, pure_bind]
        by_cases hjk : c.early.length < k
        · have hpos : 0 < k - c.early.length := by omega
          cases er with
          | nil =>
            have h' : er' = [] := take_pos_nil hpos hag
            subst h'; rfl
          | cons g t =>
            cases er' with
            | nil =>
              exfalso
              obtain ⟨n, hn⟩ : ∃ n, k - c.early.length = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
              rw [hn] at hag; simp at hag
            | cons g' t' =>
              obtain ⟨n, hn⟩ : ∃ n, k - c.early.length = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
              rw [hn, List.take_succ_cons, List.take_succ_cons] at hag
              obtain ⟨rfl, htail⟩ := List.cons.inj hag
              simp only [popOr, pure_bind]
              apply ih (some g) rem srem (earlyUpd m x g c1) br t t'
              have hlen : (earlyUpd m x g c1).early.length = c.early.length + 1 := by
                simp only [earlyUpd, List.length_append, List.length_singleton]; rw [hearly1]
              rw [hlen, show k - (c.early.length + 1) = n by omega]
              exact htail
        · have hlt : ∀ (e0 : List D), ∀ p ∈ support (popOr P.dist e0),
              k < (⟨earlyUpd m x p.1 c1, br, p.2⟩ : St G Msg D).core.early.length := by
            intro e0 p _
            show k < (earlyUpd m x p.1 c1).early.length
            simp only [earlyUpd, List.length_append, List.length_singleton]
            rw [hearly1]; omega
          rw [bind_run_event_one P (popOr P.dist er) (fun p => kk (some p.1))
              (fun p => ⟨earlyUpd m x p.1 c1, br, p.2⟩) rem srem k (hlt er),
            bind_run_event_one P (popOr P.dist er') (fun p => kk (some p.1))
              (fun p => ⟨earlyUpd m x p.1 c1, br, p.2⟩) rem srem k (hlt er')]
  | sign m kk ih =>
    intro rem srem c br er er' hag
    cases rem with
    | zero => simp only [run, probEvent_pure]
    | succ rem =>
      cases srem with
      | zero => simp only [run, probEvent_pure]
      | succ srem =>
        simp only [run, signStep, bind_assoc]
        apply probEvent_bind_congr_supp
        intro pre hpre
        unfold sgPre at hpre
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hpre
        obtain ⟨c1, hc1, rfl⟩ := hpre
        obtain ⟨_, _, _, hearly1, _, _, _, _⟩ := touch_support P m c c1 hc1
        obtain ⟨hfinE, hfreshE⟩ := signLookup_early m c1
        cases hsl : signLookup m c1 with
        | fin a c2 =>
          simp only [pure_bind]
          apply ih a rem srem c2 br er er'
          rw [hfinE a c2 hsl, hearly1]; exact hag
        | fresh x c2 =>
          have h2 := hfreshE x c2 hsl
          subst h2
          simp only [bind_assoc, pure_bind]
          apply probEvent_bind_congr_supp
          intro p _
          apply ih (some (x, p.1)) rem srem (freshUpd m x p.1 c2) p.2 er er'
          show er.take (k - (freshUpd m x p.1 c2).early.length) =
            er'.take (k - (freshUpd m x p.1 c2).early.length)
          simp only [freshUpd]; rw [hearly1]; exact hag
  | other kk ih =>
    intro rem srem c br er er' hag
    cases rem with
    | zero => simp only [run, probEvent_pure]
    | succ rem =>
      simp only [run, otherStep, bind_assoc, pure_bind]
      apply probEvent_bind_congr_supp
      intro b _
      exact ih rem srem _ br er er' hag

/-! ### 3. Replacing the unsigned-early-hit indicator by the coverage density -/

/-- `Pr[k < K]` from the tapes `(b, e)`. -/
noncomputable def fK (P : Prm G D R) (adv : Adv G Msg D) (Q L k : Nat) (b e : List D) : ℝ≥0∞ :=
  Pr[fun s => k < s.core.early.length | run P adv Q L (initSt b e)]

theorem fK_take (P : Prm G D R) (adv : Adv G Msg D) (Q L k : Nat) (b e : List D) :
    fK P adv Q L k b e = fK P adv Q L k b (e.take k) := by
  unfold fK initSt
  apply run_early_take P k adv Q L emptyCore b e (e.take k)
  simp [emptyCore, List.take_take]

/-! ### First hit with fixed digest tapes

Until the first early hit, a successful signing request either reveals a
new point or repeats a known one. A detached adversary can therefore feed
the observer any fixed base stream, remembering substitutions for repeated
signature and hash requests. The early stream is never inspected before
the event. This argument bounds the chance of *any* early hit, not the
conditional law of subsequent hits. -/
namespace FirstHit

private def answer (f : Msg → Option (G × D)) (m : Msg) (r : G) (a : Option D) :=
  match f m with
  | none => a
  | some (x, g) => if r = x then some g else a

def replay : Adv G Msg D → (Msg → Option (G × D)) → List D → Adv G Msg D
  | .done, _, _ => .done
  | .other k, f, b => .other (replay k f b)
  | .hq r m k, f, b => .hq r m fun a => replay (k (answer f m r a)) f b
  | .sign m k, f, b => .sign m fun a =>
      match a with
      | none => replay (k none) f b
      | some (x,y) =>
        match f m with
        | some z => replay (k (some z)) f b
        | none =>
          let z := (x, b.headD y)
          replay (k (some z)) (Function.update f m (some z)) b.tail

private inductive Pair : MState G D → MState G D → Option (G × D) → Prop
  | idle : Pair .untouched .untouched none
  | failed : Pair .noHon .noHon none
  | hidden (x) : Pair (.hidden x) (.hidden x) none
  | signed (x a b) : Pair (.signedFresh x a) (.signedFresh x b) (some (x,a))

private structure Sync (c d : Core G Msg D) (f : Msg → Option (G × D)) : Prop where
  cache : c.cache = d.cache
  early : c.early = d.early
  atMsg : ∀ m, Pair (c.mst m) (d.mst m) (f m)

private abbrev hit (s : St G Msg D) := 0 < s.core.early.length

private theorem touch_sync (P : Prm G D R) (m : Msg) {c d : Core G Msg D}
    {f : Msg → Option (G × D)} (h : Sync c d f)
    (u v : Core G Msg D → ProbComp (St G Msg D))
    (step : ∀ c' d', Sync c' d' f → Pr[hit | u c'] = Pr[hit | v d']) :
    Pr[hit | touch P m c >>= u] = Pr[hit | touch P m d >>= v] := by
  have hp := h.atMsg m
  unfold touch
  generalize hc : c.mst m = a, hd : d.mst m = b, hf : f m = z at hp ⊢
  cases hp
  · simp only [bind_assoc, pure_bind, h.cache]
    apply probEvent_bind_congr_supp
    intro z _
    apply probEvent_bind_congr_supp
    intro w _
    apply step
    refine ⟨rfl, h.early, fun i => ?_⟩
    by_cases ei : i = m
    · subst i
      simp only [Function.update_self, hf]
      cases w.1
      · exact .failed
      · exact .hidden _
    · simp only [Function.update_of_ne ei]
      exact h.atMsg i
  all_goals simp only [pure_bind]; exact step c d h

private theorem run_sync (P : Prm G D R) (A : Adv G Msg D) :
    ∀ (Q L : ℕ) (c d : Core G Msg D) (f : Msg → Option (G × D)) (b : List D),
      Sync c d f →
      Pr[hit | run P A Q L ⟨c,b,[]⟩] =
        Pr[hit | run P (replay A f b) Q L ⟨d,[],[]⟩] := by
  induction A with
  | done =>
    intro Q L c d f b h
    simp only [replay, run, probEvent_pure, hit, h.early]
  | other k ih =>
    intro Q L c d f b h
    cases Q with
    | zero => simp only [replay, run, probEvent_pure, hit, h.early]
    | succ Q =>
      simp only [replay, run, otherStep, bind_assoc, pure_bind]
      apply probEvent_bind_congr_supp
      intro a _
      exact ih Q L _ _ f b ⟨h.cache, h.early, h.atMsg⟩
  | hq r m k ih =>
    intro Q L c d f b h
    cases Q with
    | zero => simp only [replay, run, probEvent_pure, hit, h.early]
    | succ Q =>
      simp only [replay, run, hqStep, hqPre, bind_assoc]
      apply touch_sync P m h
      intro c' d' h'
      have hp := h'.atMsg m
      unfold hqLookup answer
      generalize hc : c'.mst m = a, hd : d'.mst m = a', hf : f m = z at hp ⊢
      cases hp
      case' hidden x =>
        by_cases e : r = x
        · simp only [if_pos e, pure_bind, bind_assoc]
          unfold hit
          rw [bind_run_event_one P (popOr P.dist []) (fun p => k (some p.1))
            (fun p => ⟨earlyUpd m x p.1 c',b,p.2⟩) Q L 0 (by simp [earlyUpd]),
            bind_run_event_one P (popOr P.dist []) (fun p => replay (k (some p.1)) f b)
            (fun p => ⟨earlyUpd m x p.1 d',[],p.2⟩) Q L 0 (by simp [earlyUpd])]
        simp only [if_neg e]
      case' signed x g g' =>
        by_cases e : r = x
        · simp only [if_pos e, pure_bind]
          exact ih (some g) Q L c' d' f b h'
        simp only [if_neg e]
      all_goals
        unfold hqLookup.hqFresh
        rw [h'.cache]
        cases d'.cache (r,m) with
        | some a =>
          simp only [pure_bind]
          exact ih a Q L c' d' f b h'
        | none =>
          simp only [bind_assoc]
          apply probEvent_bind_congr_supp
          intro a _
          cases a
          · simp only [Bool.false_eq_true, if_false, pure_bind]
            exact ih none Q L _ _ f b ⟨by simp,h'.early,h'.atMsg⟩
          · simp only [if_true, bind_assoc, pure_bind]
            apply probEvent_bind_congr_supp
            intro g _
            exact ih (some g) Q L _ _ f b ⟨by simp,h'.early,h'.atMsg⟩
  | sign m k ih =>
    intro Q L c d f b h
    cases Q with
    | zero => simp only [replay, run, probEvent_pure, hit, h.early]
    | succ Q =>
      cases L with
      | zero => simp only [replay, run, probEvent_pure, hit, h.early]
      | succ L =>
        simp only [replay, run, signStep, sgPre, bind_assoc, pure_bind]
        apply touch_sync P m h
        intro c' d' h'
        have hp := h'.atMsg m
        unfold signLookup
        generalize hc : c'.mst m = a, hd : d'.mst m = a', hf : f m = z at hp ⊢
        cases hp with
        | signed x g g' =>
          simp only [pure_bind]
          exact ih (some (x,g)) Q L c' d' f b h'
        | hidden x =>
          have next (g y : D) (t : List D) :=
            ih (some (x,g)) Q L (freshUpd m x g c') (freshUpd m x y d')
              (Function.update f m (some (x,g))) t (by
                refine ⟨h'.cache,h'.early,fun i => ?_⟩
                by_cases e : i = m
                · subst i
                  simp only [freshUpd, Function.update_self]
                  exact .signed _ _ _
                · simp only [freshUpd, Function.update_of_ne e]
                  exact h'.atMsg i)
          cases b with
          | nil =>
            simp only [popOr, bind_assoc, pure_bind, List.headD, List.tail_nil]
            apply probEvent_bind_congr_supp
            intro y _
            exact next y y []
          | cons g t =>
            simp only [popOr, bind_assoc, pure_bind, List.headD, List.tail_cons]
            have const (u : ProbComp (St G Msg D)) :
                Pr[hit | u] = Pr[hit | P.dist >>= fun _ => u] := by
              rw [probEvent_bind_const]; simp
            rw [const]
            apply probEvent_bind_congr_supp
            intro y _
            exact next g y t
        | _ =>
          simp only [pure_bind]
          exact ih none Q L c' d' f b h'

theorem first_eq (P : Prm G D R) (A : Adv G Msg D) (Q L : ℕ) (b e : List D) :
    fK P A Q L 0 b e =
      Pr[fun c => 0 < c.early.length | detGame P (replay A (fun _ => none) b) Q L] := by
  rw [fK_take, List.take_zero, detGame]
  erw [probEvent_bind_pure_comp _ St.core]
  exact run_sync P A Q L emptyCore emptyCore (fun _ => none) b ⟨rfl,rfl,fun _ => .idle⟩

end FirstHit

/-- `fK` on the concatenated tape is a function of its first `L + k` entries. -/
noncomputable def hK (P : Prm G D R) (adv : Adv G Msg D) (Q L k : Nat) (w : List D) : ℝ≥0∞ :=
  fK P adv Q L k (w.take L) (w.drop L)

theorem fK_eq_hK (P : Prm G D R) (adv : Adv G Msg D) (Q L k : Nat) (t : List D) :
    fK P adv Q L k (t.take L) (t.drop L) = hK P adv Q L k (t.take (L + k)) := by
  unfold hK
  rw [fK_take P adv Q L k (t.take L) (t.drop L),
    fK_take P adv Q L k ((t.take (L + k)).take L) ((t.take (L + k)).drop L)]
  have h1 : (t.take (L + k)).take L = t.take L := by
    rw [List.take_take]; congr 1; omega
  have h2 : ((t.take (L + k)).drop L).take k = (t.drop L).take k := by
    rw [List.drop_take, List.take_take]; congr 1; omega
  rw [h1, h2]


/-- **The unsigned-early-hit charge, averaged.** For `k < N`, on the concatenated tape
    `t ← sampleList (L + N)`:
    `E_t[Pr[k < K | t]·[XkT L t k]] ≤ E_t[Pr[k < K | t]·cov t]`.
    The early digest `t[L + k]` is fresh when the `(k+1)`-th early hit happens (`run_early_take`), so
    it is covered by the rest of the tape with probability `cov` of that rest. -/
theorem ev_fK_XkT_le (P : Prm G D R) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N k : Nat) (hk : k < N) :
    expectedValue (sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) * ind (XkT covered L t k)) ≤
      expectedValue (sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) * R97.cov (lookupParams P) covered t) := by
  classical
  set j := L + k with hj
  have hjn : j < L + N := by omega
  -- the pick law, read as an equality of expectations
  have hpick : ∀ F : Option D × List D → ℝ≥0∞,
      expectedValue (sampleList P.dist (L + N)) (fun t => F (t[j]?, t.eraseIdx j)) =
        expectedValue P.dist (fun g => expectedValue (sampleList P.dist (L + N - 1))
          (fun u => F (some g, u))) := by
    intro F
    rw [← ev_map_pure (sampleList P.dist (L + N)) (fun t => (t[j]?, t.eraseIdx j)) F,
      ev_congr_S (sampleList_pick_law P.dist j (L + N) hjn) F, expectedValue_bind]
    apply congrArg; funext g
    rw [ev_map_pure]
  -- the common value
  set V := expectedValue (sampleList P.dist (L + N - 1))
      (fun u => hK P adv Q L k (u.take j) * R97.cov (lookupParams P) covered u) with hV
  have hL : expectedValue (sampleList P.dist (L + N))
      (fun t => fK P adv Q L k (t.take L) (t.drop L) * ind (XkT covered L t k)) = V := by
    have h1 : (fun t : List D => fK P adv Q L k (t.take L) (t.drop L) * ind (XkT covered L t k)) =
        (fun t => hK P adv Q L k ((t.eraseIdx j).take j) *
          ind (∃ g, t[j]? = some g ∧ covered (t.eraseIdx j) g)) := by
      funext t
      rw [fK_eq_hK, take_eraseIdx_self]
      rfl
    rw [h1, hpick (fun o : Option D × List D =>
      hK P adv Q L k (o.2.take j) * ind (∃ g, o.1 = some g ∧ covered o.2 g))]
    simp only [Option.some.injEq, exists_eq_left']
    rw [ev_swap]
    apply congrArg; funext u
    rw [ev_const_mul]
    rfl
  have hR : V ≤ expectedValue (sampleList P.dist (L + N))
      (fun t => fK P adv Q L k (t.take L) (t.drop L) * R97.cov (lookupParams P) covered t) := by
    calc V = expectedValue P.dist (fun _ => V) := (ev_const _ _).symm
      _ = expectedValue (sampleList P.dist (L + N))
            (fun t => hK P adv Q L k ((t.eraseIdx j).take j) * R97.cov (lookupParams P) covered (t.eraseIdx j)) := by
          rw [hpick (fun o => hK P adv Q L k (o.2.take j) * R97.cov (lookupParams P) covered o.2)]
      _ ≤ _ := by
          apply expectedValue_mono; intro t
          rw [take_eraseIdx_self, ← fK_eq_hK]
          exact mul_le_mul' le_rfl (R97.cov_mono (lookupParams P) covered hmono (fun y hy => (List.eraseIdx_sublist t j).subset hy))
  rw [hL]; exact hR

/-- `Σ_{k<N} Pr[k < K] ≤ E[K]`. -/
theorem sum_fK_le (P : Prm G D R) (adv : Adv G Msg D) (Q L N : Nat) (b e : List D) :
    ∑ k ∈ Finset.range N, fK P adv Q L k b e ≤
      expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞)) := by
  unfold fK
  simp_rw [probEvent_eq_ev_ind]
  rw [← expectedValue_finset_sum']
  apply expectedValue_mono; intro s
  rw [sum_ind_lt_eq]
  exact_mod_cast Nat.min_le_right _ _

/-- Keep the factor four in the weighted square bound. This lets a
single longer digest tape pay for several smaller coverage moments. -/
theorem mul_le_quarter (x y θ : ℝ≥0∞) (h0 : θ ≠ 0) (ht : θ ≠ ⊤) :
    x * y ≤ θ * x ^ 2 + (4 * θ)⁻¹ * y ^ 2 := by
  have hc : 4 * θ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) ht
  have hi : (4 * θ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (mul_ne_zero (by norm_num) h0)
  rcases eq_or_ne x ⊤ with hx | hx
  · simp [hx, ENNReal.mul_top h0]
  rcases eq_or_ne y ⊤ with hy | hy
  · simp [hy, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hc)]
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hx hy)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ht (ENNReal.pow_ne_top hx),
      ENNReal.mul_ne_top hi (ENNReal.pow_ne_top hy)⟩)).mp
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ht (ENNReal.pow_ne_top hx))
      (ENNReal.mul_ne_top hi (ENNReal.pow_ne_top hy))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  have hp := ENNReal.toReal_pos h0 ht
  field_simp
  nlinarith only [sq_nonneg (2 * θ.toReal * x.toReal - y.toReal)]

private theorem earlyException_run_le_sum (P : Prm G D R) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N M : ℕ) (hm : M ≤ N) :
    expectedValue (sampleList P.dist L) (fun b =>
      expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => EarlyException covered b e s.core | run P adv Q L (initSt b e)])) ≤
      Pr[fun c => M < c.early.length | detGame P adv Q L] +
      ∑ k ∈ Finset.range M, expectedValue (sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) * R97.cov (lookupParams P) covered t) := by
  classical
  have hJ := detGame_eq_blind P adv Q L N
  have hPr : ∀ q : Core G Msg D → Prop, Pr[q | detGame P adv Q L] =
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => q s.core | run P adv Q L (initSt b e)])) := fun q => by
    rw [probEvent_eq_ev_ind, ev_congr_S hJ, expectedValue_bind]
    apply congrArg; funext b; rw [expectedValue_bind]
    apply congrArg; funext e; rw [expectedValue_bind, probEvent_eq_ev_ind]
    apply congrArg; funext s; rw [expectedValue_pure]
  rw [hPr (fun c => M < c.early.length)]
  let F : List D → List D → ℝ≥0∞ := fun b e =>
    Pr[fun s => M < s.core.early.length | run P adv Q L (initSt b e)] +
      ∑ k ∈ Finset.range M, fK P adv Q L k b e * ind (XkT covered L (b ++ e) k)
  have hper : ∀ b ∈ support (sampleList P.dist L), ∀ e ∈ support (sampleList P.dist N),
      Pr[fun s => EarlyException covered b e s.core | run P adv Q L (initSt b e)] ≤ F b e := by
    intro b hb e he
    have hbl : b.length = L := sampleList_length_of_mem P.dist L b hb
    have hel : e.length = N := sampleList_length_of_mem P.dist N e he
    let Bv : St G Msg D → Prop := fun s => M < s.core.early.length
    let Cv : St G Msg D → Prop := fun s => ∃ k, k < M ∧ (k < s.core.early.length ∧ XkT covered L (b ++ e) k)
    have hincl : ∀ s ∈ support (run P adv Q L (initSt b e)), EarlyException covered b e s.core → Bv s ∨ Cv s := by
      intro s _ hex
      rcases hex with hov | ⟨k, hk, hX⟩
      · exact .inl (by rw [hel] at hov; exact hm.trans_lt hov)
      · by_cases hK : s.core.early.length ≤ M
        · refine .inr ⟨k, lt_of_lt_of_le hk hK, hk, ?_⟩
          rw [← hbl]; exact (Xk_iff_XkT covered k).mp hX
        · exact .inl (Nat.lt_of_not_le hK)
    calc Pr[fun s => EarlyException covered b e s.core | run P adv Q L (initSt b e)]
        ≤ Pr[fun s => Bv s ∨ Cv s | run P adv Q L (initSt b e)] := probEvent_mono hincl
      _ ≤ Pr[Bv | run P adv Q L (initSt b e)] + Pr[Cv | run P adv Q L (initSt b e)] :=
            probEvent_or_le _ _ _
      _ ≤ F b e := by
            refine add_le_add le_rfl ?_
            calc Pr[Cv | run P adv Q L (initSt b e)]
                ≤ ∑ k ∈ Finset.range M, Pr[fun s => k < s.core.early.length ∧ XkT covered L (b ++ e) k |
                    run P adv Q L (initSt b e)] :=
                  probEvent_exists_range_le' _
                    (fun k (s : St G Msg D) => k < s.core.early.length ∧ XkT covered L (b ++ e) k) M
              _ ≤ ∑ k ∈ Finset.range M, fK P adv Q L k b e * ind (XkT covered L (b ++ e) k) := by
                  apply Finset.sum_le_sum; intro k _
                  by_cases hX : XkT covered L (b ++ e) k
                  · rw [ind_of hX, mul_one]; exact probEvent_mono fun s _ h => h.1
                  · rw [ind_of_not hX, mul_zero, nonpos_iff_eq_zero, probEvent_eq_zero_iff]
                    intro s _ h; exact hX h.2
  have hstep : expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => EarlyException covered b e s.core | run P adv Q L (initSt b e)])) ≤
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e => F b e)) :=
    expectedValue_mono_of_support fun b hb => expectedValue_mono_of_support fun e he => hper b hb e he
  refine hstep.trans ?_
  have hsplit : expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e => F b e)) =
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => M < s.core.early.length | run P adv Q L (initSt b e)])) +
      ∑ k ∈ Finset.range M, expectedValue (sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) * ind (XkT covered L t k)) := by
    have e1 : ∀ b, expectedValue (sampleList P.dist N) (fun e => F b e) =
        expectedValue (sampleList P.dist N) (fun e =>
          Pr[fun s => M < s.core.early.length | run P adv Q L (initSt b e)]) +
        expectedValue (sampleList P.dist N) (fun e =>
          ∑ k ∈ Finset.range M, fK P adv Q L k b e * ind (XkT covered L (b ++ e) k)) := fun b =>
      expectedValue_add ..
    simp_rw [e1]
    rw [expectedValue_add]
    congr 1
    simp_rw [expectedValue_finset_sum']
    refine Finset.sum_congr rfl fun k _ => ?_
    erw [R97.ev_cat2 (lookupParams P) L N (fun b e => fK P adv Q L k b e * ind (XkT covered L (b ++ e) k))]
    apply expectedValue_congr_of_support; intro t _
    rw [List.take_append_drop]
  rw [hsplit]
  refine add_le_add le_rfl ?_
  calc ∑ k ∈ Finset.range M, expectedValue (sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) * ind (XkT covered L t k))
      ≤ ∑ k ∈ Finset.range M, expectedValue (sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) * R97.cov (lookupParams P) covered t) :=
        Finset.sum_le_sum fun k hk => ev_fK_XkT_le P covered hmono adv Q L N k ((Finset.mem_range.mp hk).trans_le hm)


/-- Truncate the union at M while retaining the whole tape for coverage.
The same first-hit bound applies to each index, even on a fixed tape. -/
theorem earlyException_run_le_first (P : Prm G D R) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N M : ℕ) (hm : M ≤ N)
    {p : ℝ≥0∞} (first : ∀ b e, fK P adv Q L 0 b e ≤ p) :
    expectedValue (sampleList P.dist L) (fun b =>
      expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => EarlyException covered b e s.core | run P adv Q L (initSt b e)])) ≤
      Pr[fun c => M < c.early.length | detGame P adv Q L] +
      M * (p * expectedValue (sampleList P.dist (L + N)) (R97.cov (lookupParams P) covered)) := by
  refine (earlyException_run_le_sum P covered hmono adv Q L N M hm).trans (add_le_add le_rfl ?_)
  rw [← ev_const_mul]
  refine le_trans (b := ∑ _k ∈ Finset.range M, expectedValue (sampleList P.dist (L + N))
    (fun t => p * R97.cov (lookupParams P) covered t)) ?_
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  refine Finset.sum_le_sum fun k _ => expectedValue_mono _ fun t => mul_le_mul' ?_ le_rfl
  exact le_trans (probEvent_mono fun _ _ h => Nat.zero_lt_of_lt h)
    (first (t.take L) (t.drop L))

/-- After charging overflow, each possible early index contributes at
most the mean coverage of the whole tape. No second moment is needed. -/
theorem earlyException_run_le_mean (P : Prm G D R) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N : ℕ) :
    expectedValue (sampleList P.dist L) (fun b =>
      expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => EarlyException covered b e s.core | run P adv Q L (initSt b e)])) ≤
      Pr[fun c => N < c.early.length | detGame P adv Q L] +
      N * expectedValue (sampleList P.dist (L + N)) (R97.cov (lookupParams P) covered) := by
  simpa only [one_mul] using
    earlyException_run_le_first P covered hmono adv Q L N N le_rfl
      (p := 1) (fun _ _ => probEvent_le_one)

/-- For any R97 adversary `adv`, the tape-averaged probability of `EarlyException` in `run`
is bounded by the detached-game overflow tail plus the AM-GM early-hit / coverage-second-moment
terms, for every `0 < θ < ∞`. -/
theorem earlyException_run_le_quarter (P : Prm G D R) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N : ℕ) (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    expectedValue (sampleList P.dist L) (fun b =>
      expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => EarlyException covered b e s.core | run P adv Q L (initSt b e)])) ≤
      Pr[fun c => N < c.early.length | detGame P adv Q L] +
      (θ * expectedValue (detGame P adv Q L) (fun c => (c.early.length : ℝ≥0∞) ^ 2) +
        (4 * θ)⁻¹ * expectedValue (sampleList P.dist (L + N)) (fun t => R97.cov (lookupParams P) covered t ^ 2)) := by
  have hJ := detGame_eq_blind P adv Q L N
  have hEv : ∀ F : Core G Msg D → ℝ≥0∞, expectedValue (detGame P adv Q L) F =
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
        expectedValue (run P adv Q L (initSt b e)) (fun s => F s.core))) := fun F => by
    rw [ev_congr_S hJ, expectedValue_bind]
    apply congrArg; funext b; rw [expectedValue_bind]
    apply congrArg; funext e; rw [expectedValue_bind]
    apply congrArg; funext s; rw [expectedValue_pure]
  rw [hEv]
  refine (earlyException_run_le_sum P covered hmono adv Q L N N le_rfl).trans (add_le_add le_rfl ?_)
  calc ∑ k ∈ Finset.range N, expectedValue (sampleList P.dist (L + N))
        (fun t => fK P adv Q L k (t.take L) (t.drop L) * R97.cov (lookupParams P) covered t)
      = expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
          (∑ k ∈ Finset.range N, fK P adv Q L k b e) * R97.cov (lookupParams P) covered (b ++ e))) := by
        erw [R97.ev_cat2 (lookupParams P) L N (fun b e => (∑ k ∈ Finset.range N, fK P adv Q L k b e) * R97.cov (lookupParams P) covered (b ++ e)),
          ← expectedValue_finset_sum']
        apply expectedValue_congr_of_support; intro t _
        rw [Finset.sum_mul, List.take_append_drop]
    _ ≤ expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e =>
          θ * expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2) +
            (4 * θ)⁻¹ * R97.cov (lookupParams P) covered (b ++ e) ^ 2)) := by
        refine expectedValue_mono _ fun b => expectedValue_mono _ fun e => ?_
        calc (∑ k ∈ Finset.range N, fK P adv Q L k b e) * R97.cov (lookupParams P) covered (b ++ e)
            ≤ expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞)) *
                R97.cov (lookupParams P) covered (b ++ e) := mul_le_mul' (sum_fK_le P adv Q L N b e) le_rfl
          _ = expectedValue (run P adv Q L (initSt b e))
                (fun s => (s.core.early.length : ℝ≥0∞) * R97.cov (lookupParams P) covered (b ++ e)) :=
              (expectedValue_mul_const _ _ _).symm
          _ ≤ expectedValue (run P adv Q L (initSt b e))
                (fun s => θ * (s.core.early.length : ℝ≥0∞) ^ 2 + (4 * θ)⁻¹ * R97.cov (lookupParams P) covered (b ++ e) ^ 2) :=
              expectedValue_mono _ fun x => mul_le_quarter _ _ θ hθ0 hθt
          _ = _ := by rw [expectedValue_add, ev_const_mul, ev_const]
    _ = _ := by
        rw [show (fun b => expectedValue (sampleList P.dist N) (fun e =>
              θ * expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2) +
                (4 * θ)⁻¹ * R97.cov (lookupParams P) covered (b ++ e) ^ 2)) =
            (fun b => θ * expectedValue (sampleList P.dist N) (fun e =>
              expectedValue (run P adv Q L (initSt b e)) (fun s => (s.core.early.length : ℝ≥0∞) ^ 2)) +
              (4 * θ)⁻¹ * expectedValue (sampleList P.dist N) (fun e => R97.cov (lookupParams P) covered (b ++ e) ^ 2)) by
            funext b; rw [expectedValue_add, ev_const_mul, ev_const_mul]]
        erw [expectedValue_add, ev_const_mul, ev_const_mul,
          R97.ev_cat (lookupParams P) L N (fun t => R97.cov (lookupParams P) covered t ^ 2)]
        rfl

theorem earlyException_run_le_avg (P : Prm G D R) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N : ℕ) (θ : ℝ≥0∞) (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤) :
    expectedValue (sampleList P.dist L) (fun b =>
      expectedValue (sampleList P.dist N) (fun e =>
        Pr[fun s => EarlyException covered b e s.core | run P adv Q L (initSt b e)])) ≤
      Pr[fun c => N < c.early.length | detGame P adv Q L] +
      (θ * expectedValue (detGame P adv Q L) (fun c => (c.early.length : ℝ≥0∞) ^ 2) +
        θ⁻¹ * expectedValue (sampleList P.dist (L + N)) (fun t => R97.cov (lookupParams P) covered t ^ 2)) := by
  refine (earlyException_run_le_quarter P covered hmono adv Q L N θ hθ0 hθt).trans
    (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul' ?_ le_rfl)))
  apply ENNReal.inv_le_inv.mpr
  simpa only [one_mul] using mul_le_mul' (by norm_num : (1 : ℝ≥0∞) ≤ 4) (le_refl θ)

end ShrincsGolfCandidate.S54
