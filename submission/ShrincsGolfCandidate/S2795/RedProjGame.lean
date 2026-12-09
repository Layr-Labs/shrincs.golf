import ShrincsGolfCandidate.S2795.RedProjRun

/-!
# Projection: the two games as averages over the same tables (`RedProjGame.lean`)

`det_law`: the detached game draws the other answers, the answers `fib`, the coins and the digest table `T`, and then runs `runV`.
`game_law`: the digest game draws salts and `T`, and then runs `erun`.
-/

namespace ShrincsGolfCandidate.S2795.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv Core emptyCore initSt ev_congr_S)
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Eager ShrincsGolfCandidate.S2795.Red
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (Sizes95 extend tableDraw)
open ShrincsGolfCandidate.S2795.Cost (detGameO)
open scoped ENNReal

namespace Proj

/-! ### The digest game -/

/-- **The digest game on tables.** -/
theorem game_law (dec : BitVec 256 → Option GoodDigest) (A : Adv Salt Message GoodDigest) (Q L : ℕ) (F : Core Salt Message GoodDigest × ℕ → ℝ≥0∞)
    (hF : ∀ c b n, F ({ c with otherBad := b }, n) = F (c, n)) : expectedValue (detGameO (decPrm dec) A Q L) F =
      expectedValue ($ᵗ MsgTab) fun pm => expectedValue (ST dec) fun T => F (erun (decPrm dec) (r0Of pm) T A Q L emptyCore) := by
  have h := ev_congr_S (runO_eager (absorbs_SR dec) A Q L emptyCore F hF) id
  simp only [expectedValue_bind, expectedValue_pure, ext_empty, id] at h
  unfold detGameO
  simp only [expectedValue_bind, expectedValue_pure]
  refine h.trans ?_
  unfold SR
  simp only [expectedValue_bind, expectedValue_pure, R97.ev_const]

/-! ### Coins -/

/-- Number of coins, and of sides of a coin, that a program can use. -/
noncomputable def cb {α : Type} : OracleComp FSpec α → ℕ :=
  OracleComp.construct (fun _ => 0) fun q _ next =>
    match q, next with
    | .inl (.inl n), next => max (n + 1) (1 + Finset.univ.sup fun x : Fin (n + 1) => next x)
    | .inl (.inr _), next => Finset.univ.sup fun x : BitVec 256 => next x
    | .inr _, next => Finset.univ.sup fun x : Option (Bytes Sizes95.signature) => next x

theorem cb_coin {α : Type} (n : ℕ) (k : FSpec.Range (.inl (.inl n)) → OracleComp FSpec α) :
    cb ((liftM (OracleSpec.query (spec := FSpec) (.inl (.inl n))) : OracleComp FSpec _) >>= k) =
      max (n + 1) (1 + Finset.univ.sup fun x : Fin (n + 1) => cb (k x)) := by simp [cb]
theorem cb_hash {α : Type} (q : Query) (k : FSpec.Range (.inl (.inr q)) → OracleComp FSpec α) :
    cb ((liftM (OracleSpec.query (spec := FSpec) (.inl (.inr q))) : OracleComp FSpec _) >>= k) = Finset.univ.sup fun x : BitVec 256 => cb (k x) := by simp [cb]
theorem cb_sign {α : Type} (m : Message) (k : FSpec.Range (.inr m) → OracleComp FSpec α) :
    cb ((liftM (OracleSpec.query (spec := FSpec) (.inr m)) : OracleComp FSpec _) >>= k) =
      Finset.univ.sup fun x : Option (Bytes Sizes95.signature) => cb (k x) := by simp [cb]

def tapeList (K : ℕ) : List (ℕ × ℕ) := (List.range K) ×ˢ (List.range K)
noncomputable def coinLaw (k : ℕ × ℕ) : ProbComp ℕ := (fun x : Fin (k.2 + 1) => x.val) <$> (query (spec := unifSpec) k.2 : ProbComp (Fin (k.2 + 1)))
/-- Coins for `K` steps. -/
noncomputable def TS (K : ℕ) : ProbComp Tape := sampleFnD (tapeList K) 0 coinLaw

theorem TS_absorb {K i n : ℕ} (hi : i < K) (hn : n < K) {γ : Type} (k : Tape → ProbComp γ) :
    𝒮[coinLaw (i, n) >>= fun v => TS K >>= fun tp => k (Function.update tp (i, n) v)] = 𝒮[TS K >>= k] :=
  sampleFnD_absorb (tapeList K) (List.nodup_range.product List.nodup_range) 0 coinLaw (i, n) (by unfold tapeList; simp [List.mem_product, hi, hn]) k

theorem coinOf_update (tp : Tape) (i n : ℕ) (x : Fin (n + 1)) : coinOf (Function.update tp (i, n) x.val) i n = x := by
  apply Fin.ext; simp [coinOf, Nat.mod_eq_of_lt x.isLt]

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

theorem fixed_hash {β : Type} (q : Query) (k : BitVec 256 → OracleComp World β) :
    simulateQ (fixed H) ((liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= k) = simulateQ (fixed H) (k (H q)) := by
  simp only [simulateQ_bind, simulateQ_spec_query]; exact pure_bind _ _

theorem fixed_detCall (st : DetSt) (q : Query) : simulateQ (fixed H) (detCall w raw st q) = pure (callV w raw H st q) := by
  unfold detCall callV
  cases openAns w.vals raw st.sd (st.sw raw) q with
  | some a => rfl
  | none => dsimp only; rw [fixed_hash, simulateQ_pure]

theorem fixed_findM (t3 : Nat → Nat) (W : CWords) (r0 : RVal) (m : Message) : ∀ n i, simulateQ (fixed H) (findM t3 W r0 m n i) =
    pure ((firstV (fun i => decKey t3 W (H (wireHMsg (rAt r0 i) m))) n i).map fun y => (rAt r0 y.1, y.2))
  | 0, _ => rfl
  | n + 1, i => by
    classical
    rw [findM, fixed_hash, firstV]
    have ih := fixed_findM t3 W r0 m n (i + 1)
    cases hd : decodeHMsgTarget t3 (H (wireHMsg (rAt r0 i) m)) with
    | none =>
      have e : decKey t3 W (H (wireHMsg (rAt r0 i) m)) = none := by unfold decKey; rw [hd]; rfl
      rw [e]; exact ih
    | some g =>
      by_cases ha : AliveAt W g.pos
      · have e : decKey t3 W (H (wireHMsg (rAt r0 i) m)) = some g := decKey_iff.2 ⟨hd, ha⟩
        rw [e]; dsimp only; rw [if_pos ha]; rfl
      · have e : decKey t3 W (H (wireHMsg (rAt r0 i) m)) = none := by
          rw [Option.eq_none_iff_forall_ne_some]; intro g' h'
          obtain ⟨h1, h2⟩ := decKey_iff.1 h'
          rw [hd] at h1; exact ha (Option.some.inj h1 ▸ h2)
        rw [e]; dsimp only; rw [if_neg ha]; exact ih

theorem fixed_detSign (st : DetSt) (m : Message) : simulateQ (fixed H) (detSign w pm raw st m) = pure (signV w pm raw H st m) := by
  unfold detSign signV
  rw [simulateQ_bind, fixed_findM, pure_bind, simulateQ_pure]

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
      have hk : ∀ u : Option (Bytes Sizes95.signature), i + cb (k u) ≤ K := fun u => by
        have := Finset.le_sup (f := fun x : Option (Bytes Sizes95.signature) => cb (k x)) (Finset.mem_univ u); omega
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
noncomputable abbrev prog (adv : Adversary Sizes95) (w : Plant) : OracleComp FSpec Unit := withVerify adv (pkRootOf (w.av topRootSite))

/-- **The detached game on tables.** -/
theorem det_law (w : Plant) (pm : MsgTab) (raw : CtrTab) (Q : ℕ) (adv : Adversary Sizes95) (D : Finset Query) (hD : footprint (detGame w pm raw Q adv) ⊆ D)
    (F : DetSt → ℝ≥0∞) : expectedValue ((simulateQ shared (detGame w pm raw Q adv)).run' ∅) F =
      expectedValue (tableDraw D) fun g => expectedValue (SF (dK w raw)) fun fib => expectedValue (ST (dK w raw)) fun T =>
        expectedValue (TS (cb (prog adv w))) fun tp =>
          F (runV w pm raw (mergeH (extend D ∅ g) fib T) tp (prog adv w) 0 Q LIFETIME ⟨[], [], []⟩) := by
  have h1 := shared_eager (detGame w pm raw Q adv) D hD ∅
  have h2 := hash_split (dK w raw) D (fun h => simulateQ (fixed h) (detGame w pm raw Q adv)) fun h h' e =>
    congrArg _ (simulateQ_fixed_congr _ fun q hq => e q (hD hq))
  have h3 : ∀ H, 𝒮[simulateQ (fixed H) (detGame w pm raw Q adv)] =
      𝒮[TS (cb (prog adv w)) >>= fun tp => pure (runV w pm raw H tp (prog adv w) 0 Q LIFETIME ⟨[], [], []⟩)] := fun H => by
    rw [← detRun_tape w pm raw H _ (prog adv w) 0 Q LIFETIME ⟨[], [], []⟩ (by omega)]
    unfold detGame
    rw [simulateQ_map, map_eq_bind_pure_comp]; rfl
  rw [ev_congr_S (h1.trans h2)]
  simp only [expectedValue_bind, ev_congr_S (h3 _), expectedValue_pure]

end Proj

end ShrincsGolfCandidate.S2795.Security
