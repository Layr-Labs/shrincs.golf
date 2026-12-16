-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SaltCore
import ShrincsGolfCandidate.Match.RedBillDet7
import ShrincsGolfCandidate.Match.RedPkJKey
import ShrincsGolfCandidate.Match.RedPkJMain
import ShrincsGolfCandidate.Match.J4Cert

/-! Sample the coin tape before the detached stride run. The physical replay
uses the same fixed signer and verifier as the adaptive interaction. -/
namespace ShrincsGolfCandidate.S2769.Red.PkJ

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769 S2769.Scheme S2769.Red
open Bgs4.Ext2899
open S2795.Security.Proj (Tape coinOf coinLaw TS TS_absorb coinOf_update fixed_hash)
open S2795.Transfer

abbrev FSpec : OracleSpec ((ℕ ⊕ Query) ⊕ Message) := World + SigningSpec Sizes69

section
variable (w : Plant) (pm : MsgTab) (raw : CtrTab)

/-- `detCall` on the hash `H`. -/
noncomputable def callT (H : Hash) (st : DetSt) (q : Query) : BitVec 256 × DetSt :=
  match openAns w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
  | some a => (a, st)
  | none => (H q, st.record (wordsOf w.vals w.sr raw) q (H q))

noncomputable abbrev runV (H : Hash) (tp : Tape) {α : Type} (p : OracleComp FSpec α) :=
  J4.runFixed openAns w raw H (signV w pm raw H) tp p
end

/-! ### Coins -/

/-- Number of coins, and of sides of a coin, that a program can use. -/
noncomputable def cb {α : Type} : OracleComp FSpec α → ℕ :=
  OracleComp.construct (fun _ => 0) fun q _ next =>
    match q, next with
    | .inl (.inl n), next => max (n + 1) (1 + Finset.univ.sup fun x : Fin (n + 1) => next x)
    | .inl (.inr _), next => Finset.univ.sup fun x : BitVec 256 => next x
    | .inr _, next => Finset.univ.sup fun x : Option (Bytes Sizes69.signature) => next x

theorem cb_coin {α : Type} (n : ℕ) (k : FSpec.Range (.inl (.inl n)) → OracleComp FSpec α) :
    cb ((liftM (OracleSpec.query (spec := FSpec) (.inl (.inl n))) : OracleComp FSpec _) >>= k) =
      max (n + 1) (1 + Finset.univ.sup fun x : Fin (n + 1) => cb (k x)) := by simp [cb]
theorem cb_hash {α : Type} (q : Query) (k : FSpec.Range (.inl (.inr q)) → OracleComp FSpec α) :
    cb ((liftM (OracleSpec.query (spec := FSpec) (.inl (.inr q))) : OracleComp FSpec _) >>= k) = Finset.univ.sup fun x : BitVec 256 => cb (k x) := by simp [cb]
theorem cb_sign {α : Type} (m : Message) (k : FSpec.Range (.inr m) → OracleComp FSpec α) :
    cb ((liftM (OracleSpec.query (spec := FSpec) (.inr m)) : OracleComp FSpec _) >>= k) =
      Finset.univ.sup fun x : Option (Bytes Sizes69.signature) => cb (k x) := by simp [cb]

section
variable (w : Plant) (pm : MsgTab) (raw : CtrTab) (H : Hash)

/-- Used coins do not matter. -/
theorem runV_congr {α : Type} (p : OracleComp FSpec α) : ∀ (i rem srem : ℕ) (st : DetSt) (tp tp' : Tape), (∀ j n, i ≤ j → tp (j, n) = tp' (j, n)) →
    runV w pm raw H tp p i rem srem st = runV w pm raw H tp' p i rem srem st := by
  induction p using OracleComp.inductionOn with
  | pure a => intros; rfl
  | query_bind q k ih =>
    intro i rem srem st tp tp' h
    rcases q with (n | q) | m
    · have hc : coinOf tp i n = coinOf tp' i n := Fin.ext (by unfold coinOf; dsimp only; rw [h i n le_rfl])
      change runV w pm raw H tp (k (coinOf tp i n)) (i + 1) rem srem st = runV w pm raw H tp' (k (coinOf tp' i n)) (i + 1) rem srem st
      rw [hc]; exact ih _ (i + 1) rem srem st tp tp' fun j n' hj => h j n' (by omega)
    · cases rem with
      | zero => rfl
      | succ rem => exact ih _ i rem srem _ tp tp' h
    · cases rem with
      | zero => rfl
      | succ rem => cases srem with
        | zero => rfl
        | succ srem => exact ih _ i rem srem _ tp tp' h

theorem fixed_detCall (st : DetSt) (q : Query) : simulateQ (fixed H) (detCall w raw st q) = pure (callT w raw H st q) := by
  unfold detCall callT
  cases openAns w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
  | some a => rfl
  | none => dsimp only; rw [fixed_hash, simulateQ_pure]

/-- **The detached run draws its coins first.** -/
theorem detRun_tape (K : ℕ) {α : Type} (p : OracleComp FSpec α) : ∀ (i rem srem : ℕ) (st : DetSt), i + cb p ≤ K →
    𝒮[simulateQ (fixed H) (detRun w pm raw p rem srem st) >>= fun o => pure o.2] = 𝒮[TS K >>= fun tp => pure (runV w pm raw H tp p i rem srem st)] := by
  have const : ∀ st : DetSt, 𝒮[(pure st : ProbComp DetSt)] = 𝒮[TS K >>= fun _ => pure st] := fun st =>
    (R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _).symm
  induction p using OracleComp.inductionOn with
  | pure a => intro i rem srem st _; rw [detRun_pure, simulateQ_pure, pure_bind]; exact const st
  | query_bind q k ih =>
    intro i rem srem st hK
    rcases q with (n | q) | m
    · rw [cb_coin] at hK
      have hk : ∀ x : Fin (n + 1), i + 1 + cb (k x) ≤ K := fun x => by
        have := Finset.le_sup (f := fun x : Fin (n + 1) => cb (k x)) (Finset.mem_univ x)
        omega
      refine Eq.trans (b := 𝒮[(query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun x => simulateQ (fixed H) (detRun w pm raw (k x) rem srem st) >>= fun o => pure o.2]) ?_ ?_
      · rw [detRun_coin]
        simp only [simulateQ_bind, simulateQ_spec_query, bind_assoc]; rfl
      · change _ = 𝒮[TS K >>= fun tp => pure (runV w pm raw H tp (k (coinOf tp i n)) (i + 1) rem srem st)]
        rw [← TS_absorb (i := i) (n := n) (by omega) (by omega)]
        unfold coinLaw
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp]
        apply evalSPMF_bind_congr'; intro x
        rw [ih x (i + 1) rem srem st (hk x)]
        apply evalSPMF_bind_congr'; intro tp
        rw [coinOf_update, runV_congr w pm raw H (k x) (i + 1) rem srem st (Function.update tp (i, n) x.val) tp fun j n' hj => ?_]
        rw [Function.update_of_ne fun h => by have := congrArg Prod.fst h; simp at this; omega]
    · rw [cb_hash] at hK
      have hk : ∀ u : BitVec 256, i + cb (k u) ≤ K := fun u => by
        have := Finset.le_sup (f := fun x : BitVec 256 => cb (k x)) (Finset.mem_univ u); omega
      cases rem with
      | zero => rw [detRun_hash_zero, simulateQ_pure, pure_bind]; exact const st
      | succ rem =>
        rw [detRun_hash, simulateQ_bind, fixed_detCall, pure_bind]
        exact ih _ i rem srem _ (hk _)
    · rw [cb_sign] at hK
      have hk : ∀ u : Option (Bytes Sizes69.signature), i + cb (k u) ≤ K := fun u => by
        have := Finset.le_sup (f := fun x : Option (Bytes Sizes69.signature) => cb (k x)) (Finset.mem_univ u); omega
      cases rem with
      | zero => rw [detRun_sign_stop _ _ _ _ _ _ _ _ (.inl rfl), simulateQ_pure, pure_bind]; exact const st
      | succ rem => cases srem with
        | zero => rw [detRun_sign_stop _ _ _ _ _ _ _ _ (.inr rfl), simulateQ_pure, pure_bind]; exact const st
        | succ srem =>
          rw [detRun_sign, simulateQ_bind, fixed_detSign, pure_bind]
          exact ih _ i rem srem _ (hk _)
end

/-! ### The detached game -/

/-- The forger with the verifier after it, for the key `w`. -/
noncomputable abbrev prog (adv : Adversary Sizes69) (w : Plant) : OracleComp FSpec Unit := withVerify adv w.pk

/-- The same coin tape length can be used for every planted key. -/
theorem det_law (w : Plant) (pm : MsgTab) (raw : CtrTab) (Q : ℕ)
    (adv : Adversary Sizes69) (H : Hash) {K : ℕ} (hk : cb (prog adv w) ≤ K) :
    𝒮[simulateQ (fixed H) (detGame w pm raw Q adv)] =
      𝒮[TS K >>= fun tp => pure (runV w pm raw H tp (prog adv w) 0 Q LIFETIME ⟨[],[],[]⟩)] := by
  rw [← detRun_tape w pm raw H K (prog adv w) 0 Q LIFETIME ⟨[],[],[]⟩ (by omega)]
  unfold detGame
  rw [simulateQ_map, map_eq_bind_pure_comp]
  rfl

end ShrincsGolfCandidate.S2769.Red.PkJ
