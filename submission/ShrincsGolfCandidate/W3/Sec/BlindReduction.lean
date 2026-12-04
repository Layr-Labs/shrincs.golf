import ShrincsGolfCandidate.W3.Sec.BlindScheme

/-!
# End-to-End Generic Adaptive Blind Reduction (`BlindReduction`)

Assembles the full Wave 3 adaptive security machine over selective-disclosure `MarkedSpec C.Sig`
and `BlindSpec C.Source`:
1. `digestCProjOfSplit`: constructs a `BalancedProj` for Wave 3 WOTS+C (`b0 = 8`, 20 × 6-bit
   digits = 128 bits) from any `splitDigestC : BitVec 256 ≃ BitVec 8 × (Fin 20 → BitVec 6) × BitVec 128`.
2. `prob_mem_skGuesses_le` & `probEvent_indep_swap`: 256-bit secret-key guess union bound
   directly over `$ᵗ SecretKey`.
3. `BlindConfig` / `State` / `blindStep` / `visibleStep` / `compileBlind`: the unified single-pass
   selective-disclosure blind interpreter handling `.coin`, `.honestKeygen` (discloses ONLY `pk`),
   `.honestSignR`, `.honestSignPow`, `.honestSignBody` (discloses ONLY the returned signature's
   exact wire sources, or zero sources on failure!), and `.pub`.
4. All 5 structural & per-event fee bounds proved on the **exact same** observable execution:
   - `visible_probes_le_sub_qkg` (`probes.length < Q` via `HasReservedHonest`)
   - `blind_binding_le_fee` (`Pr[blindHit] ≤ E[(probes.map bindingRate).sum]`)
   - `visible_key_le_fee` (`Pr[sk ∈ skGuesses] ≤ E[(probes.map keyRate).sum]`)
   - `visible_advance_le_fee` (`Pr[advanceHit] ≤ E[(probes.map advanceRate).sum]`)
   - `visible_cov_le_fee` (`Pr[covHit] ≤ E[(probes.map (coverageRate t)).sum]`)
5. `blind_security_of_coupling`: master theorem combining all 4 bounds + `Events.master_security_bound`
   to conclude `Pr[won ∧ calls ≤ Q] ≤ Q / 2^127` for all `Q ≥ 1`.
-/

namespace ShrincsGolfCandidate.W3.Sec.BlindReduction

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.W3.Sec.Occupancy
open ShrincsGolfCandidate.W3.Sec.FtsCoverage
open ShrincsGolfCandidate.W3.Sec.WotsC
open ShrincsGolfCandidate.W3.Sec.Advance
open ShrincsGolfCandidate.W3.Sec.BlindCore
open ShrincsGolfCandidate.W3.Sec.Events
open ShrincsGolfCandidate.W3.Sec.Circuit
open ShrincsGolfCandidate.W3.Sec.BlindScheme
open scoped ENNReal
set_option linter.constructorNameAsVariable false

/-! ### 1. Balanced 128-bit WOTS+C Digest Projection (`b0 || 20 × 6-bit digits`) -/

def packDigits6 : (k : Nat) → (Fin k → BitVec 6) → BitVec (6 * k)
  | 0, _ => 0#0
  | k + 1, f =>
      BitVec.cast (by omega) (packDigits6 k (fun i => f i.succ) ++ f 0)

theorem packDigits6_getLsbD (k : Nat) (f : Fin k → BitVec 6) (i : Nat) :
    (packDigits6 k f).getLsbD i =
      if h : i < 6 * k then (f ⟨i / 6, by omega⟩).getLsbD (i % 6) else false := by
  induction k generalizing i with
  | zero => simp [packDigits6]
  | succ k ih =>
      simp only [packDigits6, BitVec.getLsbD_cast, BitVec.getLsbD_append]
      by_cases h6 : i < 6
      · have hlt : i < 6 * (k + 1) := by omega
        have hdiv : i / 6 = 0 := Nat.div_eq_of_lt h6
        have hmod : i % 6 = i := Nat.mod_eq_of_lt h6
        simp only [h6, ↓reduceIte, hlt, dite_true, hmod]
        congr 2; exact Fin.ext hdiv.symm
      · simp only [h6, ↓reduceIte, ih (fun j => f j.succ) (i - 6)]
        by_cases hlt : i < 6 * (k + 1)
        · have hsub : i - 6 < 6 * k := by omega
          have hdiv : (i - 6) / 6 + 1 = i / 6 := by omega
          have hmod : (i - 6) % 6 = i % 6 := by omega
          simp only [hsub, hlt, dite_true, hmod]
          congr 2; exact Fin.ext hdiv
        · have hge : ¬ (i - 6 < 6 * k) := by omega
          simp [hge, hlt]

def packDigestC128 : BitVec 8 × (Fin 20 → BitVec 6) ≃ BitVec 128 where
  toFun := fun (b0, d) =>
    BitVec.cast (by norm_num) (packDigits6 20 d ++ b0)
  invFun := fun x =>
    (x.extractLsb' 0 8, fun j : Fin 20 => x.extractLsb' (8 + 6 * j.val) 6)
  left_inv := fun (b0, d) => by
    refine Prod.ext ?_ ?_
    · apply BitVec.eq_of_getLsbD_eq; intro i
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
      by_cases hi : i < 8 <;> simp [hi]
    · funext j
      apply BitVec.eq_of_getLsbD_eq; intro i
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
      by_cases hi : i < 6
      · have hge : ¬ (8 + 6 * j.val + i < 8) := by omega
        have hlt : 8 + 6 * j.val + i - 8 < 6 * 20 := by omega
        have hfin : (⟨(8 + 6 * j.val + i - 8) / 6, by omega⟩ : Fin 20) = j := Fin.ext (by dsimp only; omega)
        have hmod : (8 + 6 * j.val + i - 8) % 6 = i := by omega
        simp only [hi, decide_true, Bool.true_and, hge, ↓reduceIte, packDigits6_getLsbD, hlt,
          dite_true, hmod]
        rw [hfin]
        exact fun _ => rfl
      · simp [hi]
  right_inv := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases h8 : i < 8
    · simp [h8]
    · by_cases h128 : i < 128
      · have hlt : i - 8 < 6 * 20 := by omega
        have hmod : (i - 8) % 6 < 6 := by omega
        have hrec : 8 + 6 * ((i - 8) / 6) + (i - 8) % 6 = i := by omega
        simp only [h8, ↓reduceIte, packDigits6_getLsbD, hlt, dite_true]
        simp only [BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and, hrec]
        exact fun _ => trivial
      · have hge : ¬ (i - 8 < 6 * 20) := by omega
        simp [h8, packDigits6_getLsbD, hge, show ¬ (i < 128) from h128]

private def split128Equiv : BitVec 128 × BitVec 128 ≃ BitVec 256 where
  toFun p := BitVec.cast (by norm_num) (p.2 ++ p.1)
  invFun y := (y.extractLsb' 0 128, y.extractLsb' 128 128)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · apply BitVec.eq_of_getLsbD_eq; intro i
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
      by_cases hi : i < 128 <;> simp [hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
      by_cases hi : i < 128
      · have hge : ¬ (128 + i < 128) := by omega
        have hsub : 128 + i - 128 = i := by omega
        simp [hi, hge, hsub]
      · simp [hi]
  right_inv y := by
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases h128 : i < 128
    · simp [h128]
    · by_cases h256 : i < 256
      · have hlt : i - 128 < 128 := by omega
        have hadd : 128 + (i - 128) = i := by omega
        simp [h128, hlt, hadd]
      · have hge : ¬ (i - 128 < 128) := by omega
        simp [h128, hge, show ¬ (i < 256) from h256]

def digestCProjOfSplit
    (split : BitVec 256 ≃ BitVec 8 × (Fin 20 → BitVec 6) × BitVec 128) : BalancedProj where
  proj := fun y =>
    let s := split y
    packDigestC128 (s.1, s.2.1)
  uniform := fun tgt => by
    let e : BitVec 256 ≃ BitVec 256 :=
      (split.trans (Equiv.prodAssoc (BitVec 8) (Fin 20 → BitVec 6) (BitVec 128)).symm).trans
        ((Equiv.prodCongr packDigestC128 (Equiv.refl (BitVec 128))).trans split128Equiv)
    have hlow : ∀ y : BitVec 256, low128Proj.proj (e y) = packDigestC128 ((split y).1, (split y).2.1) := by
      intro y
      change (split128Equiv (packDigestC128 ((split y).1, (split y).2.1), (split y).2.2)).extractLsb' 0 128 = _
      exact congrArg Prod.fst (split128Equiv.left_inv (packDigestC128 ((split y).1, (split y).2.1), (split y).2.2))
    have hpred : (fun y : BitVec 256 => packDigestC128 ((split y).1, (split y).2.1) = tgt) =
        (fun y : BitVec 256 => low128Proj.proj (e y) = tgt) := by
      funext y; rw [hlow]
    rw [hpred]
    change Pr[(fun z => low128Proj.proj z = tgt) ∘ e | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = _
    rw [← probEvent_map ($ᵗ BitVec 256 : ProbComp (BitVec 256)) e (fun z => low128Proj.proj z = tgt)]
    have hsame : evalSPMF (e <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))) =
        evalSPMF ($ᵗ BitVec 256 : ProbComp (BitVec 256)) :=
      evalSPMF_map_bijective_uniform_cross (α := BitVec 256) e e.bijective
    have hprob : Pr[fun z => low128Proj.proj z = tgt | e <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
        Pr[fun z => low128Proj.proj z = tgt | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
      simp only [probEvent_eq_tsum_ite]
      refine tsum_congr fun z => ?_
      by_cases h : low128Proj.proj z = tgt
      · simp only [h, ↓reduceIte]
        exact evalSPMF_ext_iff.mp hsame z
      · simp only [h, ↓reduceIte]
    rw [hprob]
    exact low128Proj.uniform tgt

/-! ### 2. Secret-Key Guess List Bound & Independent Sampling Swap -/

theorem prob_mem_skGuesses_le (gs : List SecretKey) :
    Pr[fun sk : SecretKey => sk ∈ gs | ($ᵗ SecretKey : ProbComp SecretKey)] ≤
      (gs.length : ENNReal) * ((2 : ENNReal) ^ 256)⁻¹ := by
  induction gs with
  | nil =>
      rw [probEvent_eq_zero (fun _ _ h => by simp at h)]
      exact zero_le
  | cons x xs ih =>
      have hsub : Pr[fun sk : SecretKey => sk ∈ x :: xs | ($ᵗ SecretKey : ProbComp SecretKey)] ≤
          Pr[fun sk : SecretKey => sk = x | ($ᵗ SecretKey : ProbComp SecretKey)] +
          Pr[fun sk : SecretKey => sk ∈ xs | ($ᵗ SecretKey : ProbComp SecretKey)] := by
        simpa only [List.mem_cons] using probEvent_or_le ($ᵗ SecretKey : ProbComp SecretKey)
          (fun sk => sk = x) (fun sk => sk ∈ xs)
      refine hsub.trans ?_
      rw [prob_guess_sk, List.length_cons, Nat.cast_add_one, add_mul, one_mul]
      exact (add_le_add le_rfl ih).trans_eq (add_comm _ _)

theorem count_skKeyed_mul_eq_sum_keyRate (ps : List DomainTag) :
    ((ps.filter fun d => d == .skKeyed).length : ENNReal) * ((2 : ENNReal) ^ 256)⁻¹ =
      (ps.map keyRate).sum := by
  induction ps with
  | nil => simp
  | cons d ds ih =>
      cases d <;> simp [keyRate, ← ih, add_mul, one_mul, add_comm]

theorem probEvent_indep_swap {A B : Type} (ma : ProbComp A) (mb : ProbComp B) (P : A → B → Prop) :
    expectedValue ma (fun a => Pr[fun b => P a b | mb]) =
    expectedValue mb (fun b => Pr[fun a => P a b | ma]) := by
  classical
  have h1 : expectedValue ma (fun a => Pr[fun b => P a b | mb]) =
      Pr[fun z : A × B => P z.1 z.2 | ma >>= fun a => mb >>= fun b => pure (a, b)] := by
    rw [probEvent_bind_eq_expectedValue]
    congr 1; funext a
    rw [probEvent_bind_eq_expectedValue, probEvent_eq_tsum_ite, expectedValue_def]
    congr 1; funext b
    by_cases h : P a b <;> simp [h]
  have h2 : expectedValue mb (fun b => Pr[fun a => P a b | ma]) =
      Pr[fun z : A × B => P z.1 z.2 | mb >>= fun b => ma >>= fun a => pure (a, b)] := by
    rw [probEvent_bind_eq_expectedValue]
    congr 1; funext b
    rw [probEvent_bind_eq_expectedValue, probEvent_eq_tsum_ite, expectedValue_def]
    congr 1; funext a
    by_cases h : P a b <;> simp [h]
  rw [h1, h2, probEvent_bind_bind_swap]

private theorem extractLsb132_combine (hi : BitVec 124) (lo : BitVec 132) :
    (BitVec.cast (by norm_num) (hi ++ lo) : BitVec 256).extractLsb' 0 132 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases hi132 : i < 132 <;> simp [hi132]

/-! ### 3. Unified Selective-Disclosure Blind Interpreter -/

structure BlindConfig where
  Sig : Type
  SecretPair : Type
  PublicSite : Type
  WotsId : Type
  [finSecret : Fintype SecretPair]
  [decSecret : DecidableEq SecretPair]
  [finSite : Fintype PublicSite]
  [decSite : DecidableEq PublicSite]
  [finWots : Fintype WotsId]
  [decWots : DecidableEq WotsId]
  parents : PublicSite → List ((SecretPair × Bool) ⊕ PublicSite)
  childRoot : WotsId → (SecretPair × Bool) ⊕ PublicSite
  pkSource : (SecretPair × Bool) ⊕ PublicSite
  /-- Given `wotsPrefix`, returns `none` if any of the 5 WOTS+C layers fails grinding, or
  `some (disclosedSources, buildSig)` disclosing ONLY the returned wire signature's exact sources! -/
  signBodyPlan : (WotsId → List (BitVec 256)) → Pos → CporsIdx → CporsH →
    BitVec 132 → BitVec 28 →
    Option (List ((SecretPair × Bool) ⊕ PublicSite) ×
      (((SecretPair × Bool) ⊕ PublicSite → BitVec 128) → Sig))
  idxAccept : CporsIdx → Bool
  idxAccept_nonempty : ∃ s, idxAccept s = true
  splitHmsg : BitVec 256 ≃ Pos × BitVec 16 × CporsIdx × CporsH × BitVec 35
  splitDigestC : BitVec 256 ≃ BitVec 8 × (Fin 20 → BitVec 6) × BitVec 128
  qHmsg : BitVec 28 → Message → BitVec 132 → Query
  domainOf : Query → DomainTag
  parseSkKeyed : Query → Option SecretKey
  parseHmsg : Query → Option (BitVec 28 × Message × BitVec 132)
  parseDigestC : Query → Option (WotsId × Bytes 16 × Bytes 3)
  parseSite : Query → Option (PublicSite × List (Bytes 16))
  domainOf_skKeyed : ∀ q sk, parseSkKeyed q = some sk → domainOf q = .skKeyed
  domainOf_hmsg : ∀ q x, parseHmsg q = some x → domainOf q = .hmsg
  domainOf_digestC : ∀ q x, parseDigestC q = some x → domainOf q = .digestC
  domainOf_site : ∀ q x, parseSite q = some x → domainOf q = .circuit

namespace BlindConfig
variable (C : BlindConfig)

abbrev Source := (C.SecretPair × Bool) ⊕ C.PublicSite

local instance : Fintype C.SecretPair := C.finSecret
local instance : DecidableEq C.SecretPair := C.decSecret
local instance : Fintype C.PublicSite := C.finSite
local instance : DecidableEq C.PublicSite := C.decSite
local instance : Fintype C.WotsId := C.finWots
local instance : DecidableEq C.WotsId := C.decWots

def combine128 (lo hi : BitVec 128) : BitVec 256 :=
  BitVec.cast (by norm_num) (hi ++ lo)

structure AuxEnv (C : BlindConfig) where
  hi : C.PublicSite → BitVec 128
  wotsPrefix : C.WotsId → List (BitVec 256)
  wotsTarget : C.WotsId → BitVec 128
  tape : DigestTape

structure State (C : BlindConfig) where
  seen : Record C.Source
  cache : QueryCache HashSpec
  signedR : Message → Option (BitVec 256)
  tapeRem : DigestTape
  rLedger : RLedger
  probes : List DomainTag
  skGuesses : List SecretKey
  advanceHit : Bool
  covHit : Bool

def initState (tape : DigestTape) : State C where
  seen := fun _ => none
  cache := ∅
  signedR := fun _ => none
  tapeRem := tape
  rLedger := []
  probes := []
  skGuesses := []
  advanceHit := false
  covHit := false

/-! #### Atomic `BlindSpec` Operations -/

def liftCoins {α : Type} (p : ProbComp α) : OracleComp (BlindSpec C.Source) α :=
  OracleComp.construct pure (fun n _ rec =>
    (liftM (OracleSpec.query (spec := BlindSpec C.Source) (.inl (.inl (.inl n)))) :
      OracleComp (BlindSpec C.Source) _) >>= rec) p

def discloseSource (u : C.Source) (st : State C) :
    OracleComp (BlindSpec C.Source) (BitVec 128 × State C) := do
  let y ← (liftM (OracleSpec.query (spec := BlindSpec C.Source) (.inl (.inr (.inl u)))) :
    OracleComp (BlindSpec C.Source) (BitVec 128))
  pure (y, { st with seen := Function.update st.seen u (some y) })

/-- Pure helper recording a list of disclosed sources into a `Record`. -/
def recordList (g : Table C.Source) : List C.Source → Record C.Source → Record C.Source
  | [], r => r
  | u :: us, r => recordList g us (Function.update r u (some (g u)))

/-- Disclose a list of sources in order (`0` blind units). -/
def discloseList : List C.Source → State C → OracleComp (BlindSpec C.Source) (State C)
  | [], st => pure st
  | u :: us, st => do
      let (_, st1) ← C.discloseSource u st
      discloseList us st1

def emitGuess (u : C.Source) (x : BitVec 128) : OracleComp (BlindSpec C.Source) Unit :=
  liftM (OracleSpec.query (spec := BlindSpec C.Source) (.inl (.inr (.inr (u, x)))))

def serveResidual (q : Query)
    (testOpt : Option ((BalancedProj × C.Source) ⊕ (BalancedProj × BitVec 128)))
    (st : State C) : OracleComp (BlindSpec C.Source) (BitVec 256 × State C) :=
  match st.cache q with
  | some y => pure (y, st)
  | none => do
      let y ← match testOpt with
        | none =>
            (liftM (OracleSpec.query (spec := BlindSpec C.Source) (.inl (.inl (.inr q)))) :
              OracleComp (BlindSpec C.Source) (BitVec 256))
        | some test =>
            (liftM (OracleSpec.query (spec := BlindSpec C.Source) (.inr test)) :
              OracleComp (BlindSpec C.Source) (BitVec 256))
      pure (y, { st with cache := st.cache.cacheQuery q y })

def freshRaw (q : Query) : OracleComp (BlindSpec C.Source) (BitVec 256) :=
  liftM (OracleSpec.query (spec := BlindSpec C.Source) (.inl (.inl (.inr q))))

theorem blindAnswer_liftCoins {α : Type} (g : Table C.Source) (p : ProbComp α) :
    simulateQ (blindAnswer g) (C.liftCoins p) = p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [liftCoins]
  | query_bind n k ih =>
      simp only [liftCoins, OracleComp.construct_query_bind, simulateQ_query_bind, blindAnswer,
        observeWorld]
      congr 1; funext y; exact ih y

theorem blindAnswer_discloseSource (g : Table C.Source) (u : C.Source) (st : State C) :
    simulateQ (blindAnswer g) (C.discloseSource u st) =
      pure (g u, { st with seen := Function.update st.seen u (some (g u)) }) := by
  simp [discloseSource, blindAnswer]

theorem blindAnswer_discloseList (g : Table C.Source) (us : List C.Source) (st : State C) :
    simulateQ (blindAnswer g) (C.discloseList us st) =
      pure { st with seen := C.recordList g us st.seen } := by
  induction us generalizing st with
  | nil => simp [discloseList, recordList]
  | cons u us ih =>
      simp only [discloseList, simulateQ_bind, blindAnswer_discloseSource, pure_bind, ih, recordList]

theorem blindAnswer_emitGuess (g : Table C.Source) (u : C.Source) (x : BitVec 128) :
    simulateQ (blindAnswer g) (C.emitGuess u x) = pure () := by
  simp [emitGuess, blindAnswer]

theorem blindAnswer_freshRaw (g : Table C.Source) (q : Query) :
    simulateQ (blindAnswer g) (C.freshRaw q) = ($ᵗ BitVec 256 : ProbComp (BitVec 256)) := by
  simp [freshRaw, blindAnswer, observeWorld]

theorem blindAnswer_serveResidual (g : Table C.Source) (q : Query)
    (testOpt : Option ((BalancedProj × C.Source) ⊕ (BalancedProj × BitVec 128))) (st : State C) :
    simulateQ (blindAnswer g) (C.serveResidual q testOpt st) =
      match st.cache q with
      | some y => pure (y, st)
      | none => (fun y => (y, { st with cache := st.cache.cacheQuery q y })) <$>
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) := by
  unfold serveResidual
  cases st.cache q with
  | some y => simp
  | none =>
      cases testOpt with
      | none => simp [blindAnswer, observeWorld, map_eq_bind_pure_comp]
      | some test => simp [blindAnswer, map_eq_bind_pure_comp]

private theorem blindUnitBound_pure {α : Type} (a : α) (b : Nat) :
    BlindUnitBound (pure a : OracleComp (BlindSpec C.Source) α) b := trivial

private theorem blindUnitBound_query (q : (BlindSpec C.Source).Domain) (b : Nat)
    (hb : blindUnits q ≤ b) :
    BlindUnitBound (liftM (OracleSpec.query q) : OracleComp (BlindSpec C.Source) _) b := by
  change blindUnits q ≤ b ∧ ∀ _, True
  exact ⟨hb, fun _ => trivial⟩

private theorem blindUnitBound_query_bind {α : Type} (q : (BlindSpec C.Source).Domain)
    (k : (BlindSpec C.Source).Range q → OracleComp (BlindSpec C.Source) α) (b : Nat) :
    BlindUnitBound (liftM (OracleSpec.query q) >>= k) b ↔
      blindUnits q ≤ b ∧ ∀ y, BlindUnitBound (k y) (b - blindUnits q) := by
  change (blindUnits q ≤ b ∧ ∀ y, BlindUnitBound (pure y >>= k) (b - blindUnits q)) ↔ _
  simp only [pure_bind]

private theorem blindUnitBound_mono {α : Type} (r : OracleComp (BlindSpec C.Source) α)
    {m₁ m₂ : Nat} (hle : m₁ ≤ m₂) (hm : BlindUnitBound r m₁) : BlindUnitBound r m₂ := by
  induction r using OracleComp.inductionOn generalizing m₁ m₂ with
  | pure _ => trivial
  | query_bind q k ih =>
      change blindUnits q ≤ m₁ ∧ ∀ y, BlindUnitBound (k y) (m₁ - blindUnits q) at hm
      change blindUnits q ≤ m₂ ∧ ∀ y, BlindUnitBound (k y) (m₂ - blindUnits q)
      exact ⟨hm.1.trans hle, fun y => ih y (Nat.sub_le_sub_right hle _) (hm.2 y)⟩

private theorem blindUnits_bind {α β : Type} {p : OracleComp (BlindSpec C.Source) α}
    {k : α → OracleComp (BlindSpec C.Source) β} {b₁ b₂ : Nat}
    (hp : BlindUnitBound p b₁) (hk : ∀ a, BlindUnitBound (k a) b₂) :
    BlindUnitBound (p >>= k) (b₁ + b₂) := by
  induction p using OracleComp.inductionOn generalizing b₁ with
  | pure a =>
      rw [pure_bind]
      exact C.blindUnitBound_mono (k a) (Nat.le_add_left b₂ b₁) (hk a)
  | query_bind q next ih =>
      change blindUnits q ≤ b₁ ∧ ∀ y, BlindUnitBound (next y) (b₁ - blindUnits q) at hp
      rw [bind_assoc, blindUnitBound_query_bind]
      refine ⟨hp.1.trans (Nat.le_add_right b₁ b₂), fun y => ?_⟩
      have hsub : b₁ + b₂ - blindUnits q = (b₁ - blindUnits q) + b₂ := by omega
      rw [hsub]
      exact ih y (hp.2 y)

theorem blindUnits_liftCoins {α : Type} (p : ProbComp α) (b : Nat) :
    BlindUnitBound (C.liftCoins p) b := by
  induction p using OracleComp.inductionOn generalizing b with
  | pure a => exact C.blindUnitBound_pure a b
  | query_bind n k ih =>
      simp only [liftCoins, OracleComp.construct_query_bind]
      rw [blindUnitBound_query_bind]
      refine ⟨Nat.zero_le b, fun y => ?_⟩
      change BlindUnitBound (C.liftCoins (k y)) (b - 0)
      simpa using ih y b

private theorem discloseSource_units (u : C.Source) (st : State C) (b : Nat) :
    BlindUnitBound (C.discloseSource u st) b := by
  unfold discloseSource
  rw [blindUnitBound_query_bind]
  exact ⟨Nat.zero_le b, fun _ => C.blindUnitBound_pure _ _⟩

private theorem discloseList_units (us : List C.Source) (st : State C) (b : Nat) :
    BlindUnitBound (C.discloseList us st) b := by
  induction us generalizing st with
  | nil => exact C.blindUnitBound_pure st b
  | cons u us ih =>
      unfold discloseList
      simpa only [Nat.zero_add] using
        C.blindUnits_bind (b₁ := 0) (b₂ := b) (C.discloseSource_units u st 0) fun z => ih z.2

private theorem emitGuess_units (u : C.Source) (x : BitVec 128) :
    BlindUnitBound (C.emitGuess u x) 1 :=
  C.blindUnitBound_query _ 1 le_rfl

private theorem freshRaw_units (q : Query) (b : Nat) :
    BlindUnitBound (C.freshRaw q) b :=
  C.blindUnitBound_query _ b (Nat.zero_le b)

private theorem serveResidual_units (q : Query)
    (testOpt : Option ((BalancedProj × C.Source) ⊕ (BalancedProj × BitVec 128)))
    (st : State C) (b : Nat) (hb : (if testOpt.isSome then 1 else 0) ≤ b) :
    BlindUnitBound (C.serveResidual q testOpt st) b := by
  unfold serveResidual
  cases st.cache q with
  | some y => exact C.blindUnitBound_pure (y, st) b
  | none =>
      cases testOpt with
      | none =>
          rw [blindUnitBound_query_bind]
          exact ⟨Nat.zero_le b, fun _ => C.blindUnitBound_pure _ _⟩
      | some test =>
          simp only [Option.isSome_some, ↓reduceIte] at hb
          rw [blindUnitBound_query_bind]
          exact ⟨hb, fun _ => C.blindUnitBound_pure _ _⟩

/-! #### Single-step Selective-Disclosure Blind Interpreter -/

noncomputable def blindStep (env : AuxEnv C) :
    QueryImpl (MarkedSpec C.Sig) (StateT (State C) (OracleComp (BlindSpec C.Source)))
  | .coin n => fun st => do
      let y ← (liftM (OracleSpec.query (spec := BlindSpec C.Source) (.inl (.inl (.inl n)))) :
        OracleComp (BlindSpec C.Source) _)
      pure (y, st)
  | .honestKeygen => fun st => C.discloseSource C.pkSource st
  | .honestSignR m => fun st =>
      match st.signedR m with
      | some y =>
          pure (y, { st with rLedger := withdraw m st.rLedger })
      | none => do
          let r ← C.liftCoins ($ᵗ BitVec 132 : ProbComp (BitVec 132))
          let hi124 ← C.liftCoins ($ᵗ BitVec 124 : ProbComp (BitVec 124))
          let y : BitVec 256 := BitVec.cast (by norm_num) (hi124 ++ r)
          let hit := decide (r ∈ targetsFor st.rLedger m)
          pure (y,
            { st with
              signedR := Function.update st.signedR m (some y)
              rLedger := withdraw m st.rLedger
              advanceHit := st.advanceHit || hit })
  | .honestSignPow m r ctr => fun st =>
      let q := C.qHmsg ctr m r
      match st.cache q with
      | some y => pure (y, st)
      | none => do
          let powBits ← C.liftCoins ($ᵗ BitVec 16 : ProbComp (BitVec 16))
          let idxRaw ← C.liftCoins ($ᵗ CporsIdx : ProbComp CporsIdx)
          let restBits ← C.liftCoins ($ᵗ BitVec 35 : ProbComp (BitVec 35))
          if powOk powBits && C.idxAccept idxRaw then
            match st.tapeRem with
            | row :: rem =>
                let y := C.splitHmsg.symm (row.1, powBits, row.2.1, row.2.2, restBits)
                pure (y, { st with cache := st.cache.cacheQuery q y, tapeRem := rem })
            | [] => do
                let pos ← C.liftCoins ($ᵗ Pos : ProbComp Pos)
                let h ← C.liftCoins ($ᵗ CporsH : ProbComp CporsH)
                let y := C.splitHmsg.symm (pos, powBits, idxRaw, h, restBits)
                pure (y, { st with cache := st.cache.cacheQuery q y })
          else do
            let pos ← C.liftCoins ($ᵗ Pos : ProbComp Pos)
            let h ← C.liftCoins ($ᵗ CporsH : ProbComp CporsH)
            let y := C.splitHmsg.symm (pos, powBits, idxRaw, h, restBits)
            pure (y, { st with cache := st.cache.cacheQuery q y })
  | .honestSignBody pos idxs hs r powCtr => fun st =>
      match C.signBodyPlan env.wotsPrefix pos idxs hs r powCtr with
      | none => pure (none, st)
      | some (us, buildSig) => do
          let st1 ← C.discloseList us st
          pure (some (buildSig (fun u => (st1.seen u).getD 0#128)), st1)
  | .pub q => fun st =>
      let d := C.domainOf q
      let st0 := { st with probes := d :: st.probes }
      match C.parseSkKeyed q with
      | some skCand =>
          let st1 := { st0 with skGuesses := skCand :: st0.skGuesses }
          C.serveResidual q none st1
      | none =>
        match C.parseHmsg q with
        | some (_, m, rStar) =>
            let st1 := { st0 with rLedger := deposit m rStar st0.rLedger }
            match st1.cache q with
            | some y => pure (y, st1)
            | none => do
                let y ← C.freshRaw q
                let h := C.splitHmsg y
                letI := Classical.propDecidable (distinctIdx h.2.2.1 ∧ covered env.tape h.1 h.2.2.1 h.2.2.2.1)
                let cov := powOk h.2.1 && decide (distinctIdx h.2.2.1 ∧ covered env.tape h.1 h.2.2.1 h.2.2.2.1)
                pure (y, { st1 with
                  cache := st1.cache.cacheQuery q y
                  covHit := st1.covHit || cov })
        | none =>
          match C.parseDigestC q with
          | some (wid, msgRoot, ctr) =>
              match st0.seen (C.childRoot wid) with
              | none => do
                  C.emitGuess (C.childRoot wid) msgRoot
                  C.serveResidual q (some (.inr (digestCProjOfSplit C.splitDigestC, env.wotsTarget wid))) st0
              | some rHon =>
                  if msgRoot == rHon then
                    match (env.wotsPrefix wid)[ctr.toNat]? with
                    | some y => pure (y, st0)
                    | none =>
                        C.serveResidual q (some (.inr (digestCProjOfSplit C.splitDigestC, env.wotsTarget wid))) st0
                  else
                    C.serveResidual q (some (.inr (digestCProjOfSplit C.splitDigestC, env.wotsTarget wid))) st0
          | none =>
            match C.parseSite q with
            | some (v, xs) =>
                match inspectParents st0.seen (C.parents v) xs with
                | .known => do
                    let (lo, st1) ← C.discloseSource (.inr v) st0
                    pure (combine128 lo (env.hi v), st1)
                | .different =>
                    C.serveResidual q (some (.inl (low128Proj, .inr v))) st0
                | .guess u x => do
                    C.emitGuess u x
                    C.serveResidual q (some (.inl (low128Proj, .inr v))) st0
            | none => C.serveResidual q none st0

noncomputable def visibleStep (env : AuxEnv C) (g : Table C.Source) :
    QueryImpl (MarkedSpec C.Sig) (StateT (State C) ProbComp) :=
  fun q st => simulateQ (blindAnswer g) ((C.blindStep env q).run st)

noncomputable def compileBlind {α : Type} (env : AuxEnv C) (p : OracleComp (MarkedSpec C.Sig) α)
    (st : State C) : OracleComp (BlindSpec C.Source) (α × State C) :=
  (simulateQ (C.blindStep env) p).run st

theorem simulateQ_blindAnswer_compileBlind {α : Type} (env : AuxEnv C) (g : Table C.Source)
    (p : OracleComp (MarkedSpec C.Sig) α) (st : State C) :
    simulateQ (blindAnswer g) (C.compileBlind env p st) =
      (simulateQ (C.visibleStep env g) p).run st := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure a => simp [compileBlind]
  | query_bind q k ih =>
      change simulateQ (blindAnswer g) ((simulateQ (C.blindStep env) (liftM (OracleSpec.query q) >>= k)).run st) =
        (simulateQ (C.visibleStep env g) (liftM (OracleSpec.query q) >>= k)).run st
      rw [run_simulateQ_query_bind, simulateQ_bind, run_simulateQ_query_bind]
      exact bind_congr fun z => ih z.1 z.2

/-! ### 4. Named Step Helpers & Structural Invariants -/

def stepAllowance : MarkedDomain C.Sig → Nat
  | .pub raw => bindingUnits (C.domainOf raw)
  | _ => 0

def stepTag : MarkedDomain C.Sig → Option DomainTag
  | .pub raw => some (C.domainOf raw)
  | _ => none

def stepProbes (q : MarkedDomain C.Sig) (ps : List DomainTag) : List DomainTag :=
  match C.stepTag q with
  | some d => d :: ps
  | none => ps

private theorem mem_support_serveResidual {g : Table C.Source} {q : Query}
    {testOpt : Option ((BalancedProj × C.Source) ⊕ (BalancedProj × BitVec 128))} {st : State C}
    {z : BitVec 256 × State C}
    (hz : z ∈ support (simulateQ (blindAnswer g) (C.serveResidual q testOpt st))) :
    z.2.probes = st.probes ∧ z.2.skGuesses = st.skGuesses ∧ z.2.rLedger = st.rLedger ∧
      z.2.advanceHit = st.advanceHit ∧ z.2.covHit = st.covHit := by
  rw [blindAnswer_serveResidual] at hz
  cases h : st.cache q with
  | some y =>
      rw [h] at hz; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; simp
  | none =>
      rw [h] at hz; simp only [support_map, Set.mem_image] at hz
      obtain ⟨y, _, rfl⟩ := hz; simp

theorem visibleStep_probes (env : AuxEnv C) (g : Table C.Source) (q : MarkedDomain C.Sig) (st : State C) :
    ∀ z ∈ support ((C.visibleStep env g q).run st),
      z.2.probes = C.stepProbes q st.probes := by
  intro z hz
  cases q with
  | coin n =>
      dsimp only [visibleStep, blindStep, StateT.run] at hz
      simp only [simulateQ_bind, simulateQ_query, blindAnswer, observeWorld, simulateQ_pure,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz; rfl
  | honestKeygen =>
      change z ∈ support (simulateQ (blindAnswer g) (C.discloseSource C.pkSource st)) at hz
      rw [blindAnswer_discloseSource] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; rfl
  | honestSignR m =>
      dsimp only [visibleStep, blindStep, StateT.run] at hz
      rcases h : st.signedR m with _ | y
      · rw [h] at hz
        simp only [simulateQ_bind, blindAnswer_liftCoins, simulateQ_pure, mem_support_bind_iff,
          support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, _, _, _, rfl⟩ := hz; rfl
      · rw [h] at hz
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; rfl
  | honestSignPow m r ctr =>
      dsimp only [visibleStep, blindStep, StateT.run] at hz
      rcases hc : st.cache (C.qHmsg ctr m r) with _ | y
      · rw [hc] at hz
        simp only [simulateQ_bind, blindAnswer_liftCoins, mem_support_bind_iff] at hz
        obtain ⟨powBits, _, idxRaw, _, restBits, _, hz⟩ := hz
        split_ifs at hz
        · rcases ht : st.tapeRem with _ | ⟨row, rem⟩
          · rw [ht] at hz
            simp only [simulateQ_bind, blindAnswer_liftCoins, simulateQ_pure, mem_support_bind_iff,
              support_pure, Set.mem_singleton_iff] at hz
            obtain ⟨_, _, _, _, rfl⟩ := hz; rfl
          · rw [ht] at hz
            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
            subst hz; rfl
        · simp only [simulateQ_bind, blindAnswer_liftCoins, simulateQ_pure, mem_support_bind_iff,
            support_pure, Set.mem_singleton_iff] at hz
          obtain ⟨_, _, _, _, rfl⟩ := hz; rfl
      · rw [hc] at hz
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; rfl
  | honestSignBody pos idxs hs r powCtr =>
      dsimp only [visibleStep, blindStep, StateT.run] at hz
      rcases h : C.signBodyPlan env.wotsPrefix pos idxs hs r powCtr with _ | ⟨us, buildSig⟩
      · rw [h] at hz
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; rfl
      · rw [h] at hz; dsimp only at hz
        simp only [simulateQ_bind, blindAnswer_discloseList, pure_bind, simulateQ_pure,
          support_pure, Set.mem_singleton_iff] at hz
        subst hz; rfl
  | pub raw =>
      dsimp only [visibleStep, blindStep, StateT.run] at hz
      rcases hsk : C.parseSkKeyed raw with _ | skCand
      · rw [hsk] at hz; dsimp only at hz
        rcases hhm : C.parseHmsg raw with _ | ⟨ctr, m, rStar⟩
        · rw [hhm] at hz; dsimp only at hz
          rcases hdc : C.parseDigestC raw with _ | ⟨wid, msgRoot, ctr⟩
          · rw [hdc] at hz; dsimp only at hz
            rcases hst : C.parseSite raw with _ | ⟨v, xs⟩
            · rw [hst] at hz; exact (C.mem_support_serveResidual hz).1
            · rw [hst] at hz; dsimp only at hz
              rcases hi : inspectParents st.seen (C.parents v) xs with _ | _ | ⟨u, x⟩
              · rw [hi] at hz
                simp only [simulateQ_bind, blindAnswer_discloseSource, pure_bind, simulateQ_pure,
                  support_pure, Set.mem_singleton_iff] at hz
                subst hz; rfl
              · rw [hi] at hz; exact (C.mem_support_serveResidual hz).1
              · rw [hi] at hz
                simp only [simulateQ_bind, blindAnswer_emitGuess, pure_bind] at hz
                exact (C.mem_support_serveResidual hz).1
          · rw [hdc] at hz; dsimp only at hz
            rcases hs : st.seen (C.childRoot wid) with _ | rHon
            · rw [hs] at hz
              simp only [simulateQ_bind, blindAnswer_emitGuess, pure_bind] at hz
              exact (C.mem_support_serveResidual hz).1
            · rw [hs] at hz; dsimp only at hz
              split_ifs at hz
              · rcases hp : (env.wotsPrefix wid)[ctr.toNat]? with _ | y
                · rw [hp] at hz; exact (C.mem_support_serveResidual hz).1
                · rw [hp] at hz
                  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
                  subst hz; rfl
              · exact (C.mem_support_serveResidual hz).1
        · rw [hhm] at hz; dsimp only at hz
          rcases hc : st.cache raw with _ | y
          · rw [hc] at hz
            simp only [simulateQ_bind, blindAnswer_freshRaw, simulateQ_pure, mem_support_bind_iff,
              support_pure, Set.mem_singleton_iff] at hz
            obtain ⟨_, _, rfl⟩ := hz; rfl
          · rw [hc] at hz
            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
            subst hz; rfl
      · rw [hsk] at hz; exact (C.mem_support_serveResidual hz).1

theorem visible_probes_le_sub_qkg {α : Type} (env : AuxEnv C) (g : Table C.Source)
    (p : OracleComp (MarkedSpec C.Sig) α) (hkg : StartsWithKeygen p) (Q : Nat) (hQ : Q_KG ≤ Q) :
    ∀ z ∈ support ((simulateQ (C.visibleStep env g) (cut markedCost p Q)).run (C.initState env.tape)),
      z.2.probes.length + Q_KG ≤ Q := by
  have hstep : ∀ q s, ∀ z ∈ support ((C.visibleStep env g q).run s),
      z.2.probes.length = s.probes.length + (if isPub q then 1 else 0) := by
    intro q s z hz
    rw [C.visibleStep_probes env g q s z hz]
    cases q <;> simp [stepProbes, stepTag, isPub]
  have hb := probes_length_of_pub_bound (C.visibleStep env g) (fun s => s.probes) hstep
    (cut markedCost p Q) (Q - Q_KG) (cut_pub_bound_sub_qkg p hkg Q hQ) (C.initState env.tape)
  intro z hz
  have hle := hb z hz
  simp only [initState, List.length_nil, zero_add] at hle
  omega

/-! ### 5. Binding Fee Bound (`blind_binding_le_fee`) -/

theorem blindStep_units (env : AuxEnv C) (q : MarkedDomain C.Sig) (st : State C) :
    BlindUnitBound ((C.blindStep env q).run st) (C.stepAllowance q) := by
  cases q with
  | coin n =>
      dsimp only [blindStep, StateT.run, stepAllowance]
      rw [blindUnitBound_query_bind]
      exact ⟨Nat.zero_le 0, fun _ => C.blindUnitBound_pure _ _⟩
  | honestKeygen =>
      exact C.discloseSource_units C.pkSource st 0
  | honestSignR m =>
      dsimp only [blindStep, StateT.run, stepAllowance]
      cases st.signedR m with
      | some y => exact C.blindUnitBound_pure _ _
      | none =>
          exact C.blindUnits_bind (b₁ := 0) (b₂ := 0) (C.blindUnits_liftCoins _ 0)
            fun _ => C.blindUnits_bind (b₁ := 0) (b₂ := 0) (C.blindUnits_liftCoins _ 0)
              fun _ => C.blindUnitBound_pure _ _
  | honestSignPow m r ctr =>
      dsimp only [blindStep, StateT.run, stepAllowance]
      cases st.cache (C.qHmsg ctr m r) with
      | some y => exact C.blindUnitBound_pure _ _
      | none =>
          refine C.blindUnits_bind (b₁ := 0) (b₂ := 0) (C.blindUnits_liftCoins _ 0) fun powBits => ?_
          refine C.blindUnits_bind (b₁ := 0) (b₂ := 0) (C.blindUnits_liftCoins _ 0) fun idxRaw => ?_
          refine C.blindUnits_bind (b₁ := 0) (b₂ := 0) (C.blindUnits_liftCoins _ 0) fun restBits => ?_
          split_ifs
          · cases st.tapeRem with
            | cons _ _ => exact C.blindUnitBound_pure _ _
            | nil =>
                exact C.blindUnits_bind (b₁ := 0) (b₂ := 0) (C.blindUnits_liftCoins _ 0)
                  fun _ => C.blindUnits_bind (b₁ := 0) (b₂ := 0) (C.blindUnits_liftCoins _ 0)
                    fun _ => C.blindUnitBound_pure _ _
          · exact C.blindUnits_bind (b₁ := 0) (b₂ := 0) (C.blindUnits_liftCoins _ 0)
              fun _ => C.blindUnits_bind (b₁ := 0) (b₂ := 0) (C.blindUnits_liftCoins _ 0)
                fun _ => C.blindUnitBound_pure _ _
  | honestSignBody pos idxs hs r powCtr =>
      dsimp only [blindStep, StateT.run, stepAllowance]
      rcases h : C.signBodyPlan env.wotsPrefix pos idxs hs r powCtr with _ | ⟨us, buildSig⟩
      · exact C.blindUnitBound_pure _ _
      · dsimp only
        exact C.blindUnits_bind (b₁ := 0) (b₂ := 0) (C.discloseList_units us st 0)
          fun _ => C.blindUnitBound_pure _ _
  | pub raw =>
      dsimp only [blindStep, StateT.run, stepAllowance]
      rcases hsk : C.parseSkKeyed raw with _ | skCand
      · dsimp only
        rcases hhm : C.parseHmsg raw with _ | ⟨ctr, m, rStar⟩
        · dsimp only
          rcases hdc : C.parseDigestC raw with _ | ⟨wid, msgRoot, ctr⟩
          · dsimp only
            rcases hst : C.parseSite raw with _ | ⟨v, xs⟩
            · exact C.serveResidual_units raw none _ _ (by simp)
            · dsimp only
              have hdom : bindingUnits (C.domainOf raw) = 2 := by
                rw [C.domainOf_site raw (v, xs) hst]; rfl
              rw [hdom]
              cases inspectParents st.seen (C.parents v) xs with
              | known =>
                  exact C.blindUnits_bind (b₁ := 0) (b₂ := 2) (C.discloseSource_units _ _ 0)
                    fun _ => C.blindUnitBound_pure _ _
              | different =>
                  exact C.serveResidual_units raw _ _ 2 (by simp)
              | guess u x =>
                  exact C.blindUnits_bind (b₁ := 1) (b₂ := 1) (C.emitGuess_units u x)
                    fun _ => C.serveResidual_units raw _ _ 1 (by simp)
          · dsimp only
            have hdom : bindingUnits (C.domainOf raw) = 2 := by
              rw [C.domainOf_digestC raw (wid, msgRoot, ctr) hdc]; rfl
            rw [hdom]
            rcases hs : st.seen (C.childRoot wid) with _ | rHon
            · exact C.blindUnits_bind (b₁ := 1) (b₂ := 1) (C.emitGuess_units _ _)
                fun _ => C.serveResidual_units raw _ _ 1 (by simp)
            · dsimp only
              split_ifs
              · cases (env.wotsPrefix wid)[ctr.toNat]? with
                | some y => exact C.blindUnitBound_pure _ _
                | none => exact C.serveResidual_units raw _ _ 2 (by simp)
              · exact C.serveResidual_units raw _ _ 2 (by simp)
        · dsimp only
          cases st.cache raw with
          | some y => exact C.blindUnitBound_pure _ _
          | none =>
              simpa only [Nat.zero_add] using
                C.blindUnits_bind (b₁ := 0) (b₂ := bindingUnits (C.domainOf raw))
                  (C.freshRaw_units raw 0) fun _ => C.blindUnitBound_pure _ _
      · exact C.serveResidual_units raw none _ _ (by simp)

theorem blindBilled_le_probes_units {α : Type} (env : AuxEnv C) (g : Table C.Source)
    (p : OracleComp (MarkedSpec C.Sig) α) (st : State C) :
    ∀ out ∈ support (blindBilled g (C.compileBlind env p st)),
      out.2 + (st.probes.map bindingUnits).sum ≤ (out.1.2.probes.map bindingUnits).sum := by
  have hmeter : ∀ (p : OracleComp (MarkedSpec C.Sig) α) (st : State C) (n : Nat),
      ∀ z ∈ support ((simulateQ (blindMeter g) (C.compileBlind env p st)).run n),
        z.2 + (st.probes.map bindingUnits).sum ≤ n + (z.1.2.probes.map bindingUnits).sum := by
    intro p
    induction p using OracleComp.inductionOn with
    | pure a =>
        intro st n z hz
        simp only [compileBlind, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; dsimp only; omega
    | query_bind q k ih =>
        intro st n z hz
        change z ∈ support ((simulateQ (blindMeter g)
          ((simulateQ (C.blindStep env) (liftM (OracleSpec.query q) >>= k)).run st)).run n) at hz
        rw [run_simulateQ_query_bind, simulateQ_bind, StateT.run_bind] at hz
        rw [mem_support_bind_iff] at hz
        obtain ⟨mid, hmid, hrest⟩ := hz
        have hallow := blindMeter_spent g ((C.blindStep env q).run st) (C.stepAllowance q) n
          (C.blindStep_units env q st) mid hmid
        have hvis : mid.1 ∈ support ((C.visibleStep env g q).run st) := by
          have hm : mid.1 ∈ support (Prod.fst <$> (simulateQ (blindMeter g) ((C.blindStep env q).run st)).run n) := by
            rw [support_map]; exact Set.mem_image_of_mem _ hmid
          rw [blindMeter_eq_billed, Functor.map_map] at hm
          change mid.1 ∈ support (Prod.fst <$> blindBilled g ((C.blindStep env q).run st)) at hm
          rw [blindBilled_fst] at hm
          exact hm
        have hp := C.visibleStep_probes env g q st mid.1 hvis
        have htail := ih mid.1.1 mid.1.2 mid.2 z hrest
        cases q with
        | pub raw =>
            simp only [hp, stepProbes, stepTag, stepAllowance, List.map_cons, List.sum_cons] at htail hallow ⊢
            omega
        | coin _ | honestKeygen | honestSignR _ | honestSignPow _ _ _ | honestSignBody _ _ _ _ _ =>
            simp only [hp, stepProbes, stepTag, stepAllowance] at htail hallow ⊢
            omega
  intro out hout
  have hm : (out.1, 0 + out.2) ∈ support ((simulateQ (blindMeter g) (C.compileBlind env p st)).run 0) := by
    rw [blindMeter_eq_billed, support_map]
    exact Set.mem_image_of_mem _ hout
  have hle := hmeter p st 0 (out.1, 0 + out.2) hm
  simpa using hle

theorem blind_binding_le_fee {α : Type} [SampleableType (Table C.Source)]
    (env : AuxEnv C) (p : OracleComp (MarkedSpec C.Sig) α) :
    Pr[fun z => z.2.2 = true |
        (($ᵗ Table C.Source : ProbComp (Table C.Source)) >>= fun g =>
          (simulateQ (blindMonitor g) (C.compileBlind env p (C.initState env.tape))).run (fun _ => none, false))] ≤
    expectedValue (($ᵗ Table C.Source : ProbComp (Table C.Source)) >>= fun g =>
        (simulateQ (C.visibleStep env g) p).run (C.initState env.tape))
      (fun z => (z.2.probes.map bindingRate).sum) := by
  refine (blind_charged_empty (C.compileBlind env p (C.initState env.tape))).trans ?_
  rw [expectedValue_bind, expectedValue_bind]
  apply expectedValue_mono; intro g
  rw [← C.simulateQ_blindAnswer_compileBlind env g p (C.initState env.tape),
    ← blindBilled_fst, expectedValue_map]
  apply expectedValue_mono_of_support
  intro out hout
  have hle := C.blindBilled_le_probes_units env g p (C.initState env.tape) out hout
  simp only [initState, List.map_nil, List.sum_nil, add_zero] at hle
  rw [← sum_bindingUnits_mul_risk128]
  exact mul_le_mul' (by exact_mod_cast hle) le_rfl

/-! ### 6. Key-Guess Fee Bound (`visible_key_le_fee`) -/

theorem visibleStep_skGuesses (env : AuxEnv C) (g : Table C.Source) (q : MarkedDomain C.Sig) (st : State C) :
    ∀ z ∈ support ((C.visibleStep env g q).run st),
      z.2.skGuesses.length + (st.probes.filter fun d => d == .skKeyed).length ≤
        st.skGuesses.length + (z.2.probes.filter fun d => d == .skKeyed).length := by
  intro z hz
  have hp := C.visibleStep_probes env g q st z hz
  cases q with
  | pub raw =>
      dsimp only [visibleStep, blindStep, StateT.run] at hz
      rcases hsk : C.parseSkKeyed raw with _ | skCand
      · have hsame : z.2.skGuesses = st.skGuesses := by
          rw [hsk] at hz; dsimp only at hz
          rcases hhm : C.parseHmsg raw with _ | ⟨ctr, m, rStar⟩
          · rw [hhm] at hz; dsimp only at hz
            rcases hdc : C.parseDigestC raw with _ | ⟨wid, msgRoot, ctr⟩
            · rw [hdc] at hz; dsimp only at hz
              rcases hst : C.parseSite raw with _ | ⟨v, xs⟩
              · rw [hst] at hz; exact (C.mem_support_serveResidual hz).2.1
              · rw [hst] at hz; dsimp only at hz
                rcases hi : inspectParents st.seen (C.parents v) xs with _ | _ | ⟨u, x⟩
                · rw [hi] at hz
                  simp only [simulateQ_bind, blindAnswer_discloseSource, pure_bind, simulateQ_pure,
                    support_pure, Set.mem_singleton_iff] at hz
                  subst hz; rfl
                · rw [hi] at hz; exact (C.mem_support_serveResidual hz).2.1
                · rw [hi] at hz
                  simp only [simulateQ_bind, blindAnswer_emitGuess, pure_bind] at hz
                  exact (C.mem_support_serveResidual hz).2.1
            · rw [hdc] at hz; dsimp only at hz
              rcases hs : st.seen (C.childRoot wid) with _ | rHon
              · rw [hs] at hz
                simp only [simulateQ_bind, blindAnswer_emitGuess, pure_bind] at hz
                exact (C.mem_support_serveResidual hz).2.1
              · rw [hs] at hz; dsimp only at hz
                split_ifs at hz
                · rcases hp' : (env.wotsPrefix wid)[ctr.toNat]? with _ | y
                  · rw [hp'] at hz; exact (C.mem_support_serveResidual hz).2.1
                  · rw [hp'] at hz
                    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
                    subst hz; rfl
                · exact (C.mem_support_serveResidual hz).2.1
          · rw [hhm] at hz; dsimp only at hz
            rcases hc : st.cache raw with _ | y
            · rw [hc] at hz
              simp only [simulateQ_bind, blindAnswer_freshRaw, simulateQ_pure, mem_support_bind_iff,
                support_pure, Set.mem_singleton_iff] at hz
              obtain ⟨_, _, rfl⟩ := hz; rfl
            · rw [hc] at hz
              simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
              subst hz; rfl
        rw [hsame, hp]; simp only [stepProbes, stepTag, List.filter_cons]
        split_ifs <;> simp
      · rw [hsk] at hz; dsimp only at hz
        have hlen := (C.mem_support_serveResidual hz).2.1
        have hdom := C.domainOf_skKeyed raw skCand hsk
        rw [hlen, hp]
        simp only [stepProbes, stepTag, hdom, List.length_cons, List.filter_cons, beq_self_eq_true, ↓reduceIte]
        omega
  | coin n =>
      dsimp only [visibleStep, blindStep, StateT.run] at hz
      simp only [simulateQ_bind, simulateQ_query, blindAnswer, observeWorld, simulateQ_pure,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz; simp
  | honestKeygen =>
      change z ∈ support (simulateQ (blindAnswer g) (C.discloseSource C.pkSource st)) at hz
      rw [blindAnswer_discloseSource] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; simp
  | honestSignR m =>
      dsimp only [visibleStep, blindStep, StateT.run] at hz
      rcases h : st.signedR m with _ | y
      · rw [h] at hz
        simp only [simulateQ_bind, blindAnswer_liftCoins, simulateQ_pure, mem_support_bind_iff,
          support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, _, _, _, rfl⟩ := hz; simp
      · rw [h] at hz
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; simp
  | honestSignPow m r ctr =>
      dsimp only [visibleStep, blindStep, StateT.run] at hz
      rcases hc : st.cache (C.qHmsg ctr m r) with _ | y
      · rw [hc] at hz
        simp only [simulateQ_bind, blindAnswer_liftCoins, mem_support_bind_iff] at hz
        obtain ⟨powBits, _, idxRaw, _, restBits, _, hz⟩ := hz
        split_ifs at hz
        · rcases ht : st.tapeRem with _ | ⟨row, rem⟩
          · rw [ht] at hz
            simp only [simulateQ_bind, blindAnswer_liftCoins, simulateQ_pure, mem_support_bind_iff,
              support_pure, Set.mem_singleton_iff] at hz
            obtain ⟨_, _, _, _, rfl⟩ := hz; simp
          · rw [ht] at hz
            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
            subst hz; simp
        · simp only [simulateQ_bind, blindAnswer_liftCoins, simulateQ_pure, mem_support_bind_iff,
            support_pure, Set.mem_singleton_iff] at hz
          obtain ⟨_, _, _, _, rfl⟩ := hz; simp
      · rw [hc] at hz
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; simp
  | honestSignBody pos idxs hs r powCtr =>
      dsimp only [visibleStep, blindStep, StateT.run] at hz
      rcases h : C.signBodyPlan env.wotsPrefix pos idxs hs r powCtr with _ | ⟨us, buildSig⟩
      · rw [h] at hz
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; simp
      · rw [h] at hz; dsimp only at hz
        simp only [simulateQ_bind, blindAnswer_discloseList, pure_bind, simulateQ_pure,
          support_pure, Set.mem_singleton_iff] at hz
        subst hz; simp

theorem visible_skGuesses_le {α : Type} (env : AuxEnv C) (g : Table C.Source)
    (p : OracleComp (MarkedSpec C.Sig) α) (st : State C) :
    ∀ z ∈ support ((simulateQ (C.visibleStep env g) p).run st),
      z.2.skGuesses.length + (st.probes.filter fun d => d == .skKeyed).length ≤
        st.skGuesses.length + (z.2.probes.filter fun d => d == .skKeyed).length := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure a =>
      intro z hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; dsimp only; omega
  | query_bind q k ih =>
      rw [run_simulateQ_query_bind]
      intro z hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨mid, hmid, hrest⟩ := hz
      have h1 := C.visibleStep_skGuesses env g q st mid hmid
      have h2 := ih mid.1 mid.2 z hrest
      omega

theorem visible_key_le_fee {α : Type} (env : AuxEnv C) (g : Table C.Source)
    (p : OracleComp (MarkedSpec C.Sig) α) :
    expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
      (fun sk => Pr[fun z => sk ∈ z.2.skGuesses |
        (simulateQ (C.visibleStep env g) p).run (C.initState env.tape)]) ≤
    expectedValue ((simulateQ (C.visibleStep env g) p).run (C.initState env.tape))
      (fun z => (z.2.probes.map keyRate).sum) := by
  rw [probEvent_indep_swap]
  apply expectedValue_mono_of_support
  intro z hz
  refine (prob_mem_skGuesses_le z.2.skGuesses).trans ?_
  have hlen := C.visible_skGuesses_le env g p (C.initState env.tape) z hz
  simp only [initState, List.length_nil, List.filter_nil, add_zero, zero_add] at hlen
  rw [← count_skKeyed_mul_eq_sum_keyRate]
  exact mul_le_mul' (by exact_mod_cast hlen) le_rfl

/-! ### 7. Advance Fee Bound (`visible_advance_le_fee`) -/

private def advanceLedgerNext (C : BlindConfig) : MarkedDomain C.Sig → RLedger → RLedger
  | .honestSignR m => fun l => withdraw m l
  | .pub raw => fun l =>
      match C.parseSkKeyed raw, C.parseHmsg raw with
      | none, some (_, m, rStar) => deposit m rStar l
      | _, _ => l
  | _ => fun l => l

private def advanceStepHit (C : BlindConfig) :
    (q : MarkedDomain C.Sig) → State C → (MarkedSpec C.Sig).Range q → Bool
  | .honestSignR m => fun st out =>
      if (st.signedR m).isNone then decide (out.extractLsb' 0 132 ∈ targetsFor st.rLedger m) else false
  | _ => fun _ _ => false

private noncomputable def advanceStepRisk {Sig : Type} : MarkedDomain Sig → RLedger → ENNReal
  | .honestSignR m => fun l => ((targetsFor l m).length : ENNReal) * advanceFee
  | _ => fun _ => 0

private noncomputable def advanceStepPaid (C : BlindConfig) : MarkedDomain C.Sig → ENNReal
  | .pub raw => advanceRate (C.domainOf raw)
  | _ => 0

theorem visible_advance_le_fee {α : Type} (env : AuxEnv C) (g : Table C.Source)
    (p : OracleComp (MarkedSpec C.Sig) α) :
    Pr[fun z => z.2.advanceHit = true | (simulateQ (C.visibleStep env g) p).run (C.initState env.tape)] ≤
    expectedValue ((simulateQ (C.visibleStep env g) p).run (C.initState env.tape))
      (fun z => (z.2.probes.map advanceRate).sum) := by
  apply Advance.amortized_flag_le (C.visibleStep env g) (fun s => s.advanceHit)
    (fun s => (s.probes.map advanceRate).sum) (fun s l => s.rLedger = l)
    C.advanceLedgerNext Advance.pending advanceStepRisk C.advanceStepPaid
    C.advanceStepHit (l₀ := [])
  · intro q st l hinv
    cases q with
    | honestSignR m =>
        dsimp only [visibleStep, blindStep, StateT.run, advanceStepHit, advanceStepRisk]
        rcases hsr : st.signedR m with _ | y
        · simp only [Option.isNone_none, ↓reduceIte, simulateQ_bind, blindAnswer_liftCoins,
            simulateQ_pure]
          rw [probEvent_bind_eq_expectedValue]
          have hinner : ∀ r : BitVec 132,
              Pr[fun x : BitVec 256 × State C => decide (x.1.extractLsb' 0 132 ∈ targetsFor st.rLedger m) = true |
                ($ᵗ BitVec 124 : ProbComp (BitVec 124)) >>= fun hi124 =>
                  pure (BitVec.cast (by norm_num) (hi124 ++ r),
                    { st with
                      signedR := Function.update st.signedR m (some (BitVec.cast (by norm_num) (hi124 ++ r)))
                      rLedger := withdraw m st.rLedger
                      advanceHit := st.advanceHit || decide (r ∈ targetsFor st.rLedger m) })] =
              if r ∈ targetsFor l m then 1 else 0 := by
            intro r
            rw [probEvent_bind_eq_expectedValue]
            have hconst : ∀ hi124 : BitVec 124,
                Pr[fun x : BitVec 256 × State C => decide (x.1.extractLsb' 0 132 ∈ targetsFor st.rLedger m) = true |
                  (pure (BitVec.cast (by norm_num) (hi124 ++ r),
                    { st with
                      signedR := Function.update st.signedR m (some (BitVec.cast (by norm_num) (hi124 ++ r)))
                      rLedger := withdraw m st.rLedger
                      advanceHit := st.advanceHit || decide (r ∈ targetsFor st.rLedger m) }) : ProbComp _)] =
                if r ∈ targetsFor l m then 1 else 0 := by
              intro hi124
              rw [probEvent_pure, extractLsb132_combine, hinv]
              by_cases hr : r ∈ targetsFor l m <;> simp [hr]
            simp_rw [hconst]
            exact expectedValue_const probFailure_eq_zero _
          simp_rw [hinner]
          have hconv : expectedValue ($ᵗ BitVec 132 : ProbComp (BitVec 132))
              (fun r => if r ∈ targetsFor l m then (1 : ENNReal) else 0) =
              Pr[fun r => r ∈ targetsFor l m | ($ᵗ BitVec 132 : ProbComp (BitVec 132))] := by
            rw [expectedValue_def, probEvent_eq_tsum_ite]
            congr 1; funext r; by_cases hr : r ∈ targetsFor l m <;> simp [hr]
          rw [hconv]
          exact prob_mem_list_bv132 (targetsFor l m)
        · simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
          rw [probEvent_eq_zero (fun _ _ h => by simp at h)]
          exact zero_le
    | coin _ | honestKeygen | honestSignPow _ _ _ | honestSignBody _ _ _ _ _ | pub _ =>
        dsimp only [advanceStepHit, advanceStepRisk]
        rw [probEvent_eq_zero (fun _ _ h => by simp at h)]
  · intro q st l hinv z hz
    cases q with
    | coin n =>
        dsimp only [visibleStep, blindStep, StateT.run] at hz
        simp only [simulateQ_bind, simulateQ_query, blindAnswer, observeWorld, simulateQ_pure,
          mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, _, rfl⟩ := hz
        exact ⟨hinv, by simp [advanceStepHit]⟩
    | honestKeygen =>
        change z ∈ support (simulateQ (blindAnswer g) (C.discloseSource C.pkSource st)) at hz
        rw [blindAnswer_discloseSource] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact ⟨hinv, by simp [advanceStepHit]⟩
    | honestSignR m =>
        dsimp only [visibleStep, blindStep, StateT.run] at hz
        rcases hsr : st.signedR m with _ | y
        · rw [hsr] at hz
          simp only [simulateQ_bind, blindAnswer_liftCoins, simulateQ_pure, mem_support_bind_iff,
            support_pure, Set.mem_singleton_iff] at hz
          obtain ⟨r', _, hi124, _, rfl⟩ := hz
          refine ⟨by simp [advanceLedgerNext, hinv], ?_⟩
          dsimp only [advanceStepHit]
          rw [hsr, extractLsb132_combine]
          simp
        · rw [hsr] at hz
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact ⟨by simp [advanceLedgerNext, hinv], by simp [advanceStepHit, hsr]⟩
    | honestSignPow m r ctr =>
        dsimp only [visibleStep, blindStep, StateT.run] at hz
        rcases hc : st.cache (C.qHmsg ctr m r) with _ | y
        · rw [hc] at hz
          simp only [simulateQ_bind, blindAnswer_liftCoins, mem_support_bind_iff] at hz
          obtain ⟨powBits, _, idxRaw, _, restBits, _, hz⟩ := hz
          split_ifs at hz
          · rcases ht : st.tapeRem with _ | ⟨row, rem⟩
            · rw [ht] at hz
              simp only [simulateQ_bind, blindAnswer_liftCoins, simulateQ_pure, mem_support_bind_iff,
                support_pure, Set.mem_singleton_iff] at hz
              obtain ⟨_, _, _, _, rfl⟩ := hz; exact ⟨hinv, by simp [advanceStepHit]⟩
            · rw [ht] at hz
              simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
              subst hz; exact ⟨hinv, by simp [advanceStepHit]⟩
          · simp only [simulateQ_bind, blindAnswer_liftCoins, simulateQ_pure, mem_support_bind_iff,
              support_pure, Set.mem_singleton_iff] at hz
            obtain ⟨_, _, _, _, rfl⟩ := hz; exact ⟨hinv, by simp [advanceStepHit]⟩
        · rw [hc] at hz
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact ⟨hinv, by simp [advanceStepHit]⟩
    | honestSignBody pos idxs hs r powCtr =>
        dsimp only [visibleStep, blindStep, StateT.run] at hz
        rcases h : C.signBodyPlan env.wotsPrefix pos idxs hs r powCtr with _ | ⟨us, buildSig⟩
        · rw [h] at hz
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact ⟨hinv, by simp [advanceStepHit]⟩
        · rw [h] at hz; dsimp only at hz
          simp only [simulateQ_bind, blindAnswer_discloseList, pure_bind, simulateQ_pure,
            support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact ⟨hinv, by simp [advanceStepHit]⟩
    | pub raw =>
        dsimp only [visibleStep, blindStep, StateT.run] at hz
        rcases hsk : C.parseSkKeyed raw with _ | skCand
        · rw [hsk] at hz; dsimp only at hz
          rcases hhm : C.parseHmsg raw with _ | ⟨ctr, m, rStar⟩
          · rw [hhm] at hz; dsimp only at hz
            have hnext : C.advanceLedgerNext (.pub raw) l = l := by simp [advanceLedgerNext, hsk, hhm]
            rw [hnext]
            rcases hdc : C.parseDigestC raw with _ | ⟨wid, msgRoot, ctr⟩
            · rw [hdc] at hz; dsimp only at hz
              rcases hst : C.parseSite raw with _ | ⟨v, xs⟩
              · rw [hst] at hz
                have hsr := C.mem_support_serveResidual hz
                exact ⟨hsr.2.2.1.trans hinv, by simp [hsr.2.2.2.1, advanceStepHit]⟩
              · rw [hst] at hz; dsimp only at hz
                rcases hi : inspectParents st.seen (C.parents v) xs with _ | _ | ⟨u, x⟩
                · rw [hi] at hz
                  simp only [simulateQ_bind, blindAnswer_discloseSource, pure_bind, simulateQ_pure,
                    support_pure, Set.mem_singleton_iff] at hz
                  subst hz; exact ⟨hinv, by simp [advanceStepHit]⟩
                · rw [hi] at hz
                  have hsr := C.mem_support_serveResidual hz
                  exact ⟨hsr.2.2.1.trans hinv, by simp [hsr.2.2.2.1, advanceStepHit]⟩
                · rw [hi] at hz
                  simp only [simulateQ_bind, blindAnswer_emitGuess, pure_bind] at hz
                  have hsr := C.mem_support_serveResidual hz
                  exact ⟨hsr.2.2.1.trans hinv, by simp [hsr.2.2.2.1, advanceStepHit]⟩
            · rw [hdc] at hz; dsimp only at hz
              rcases hs : st.seen (C.childRoot wid) with _ | rHon
              · rw [hs] at hz
                simp only [simulateQ_bind, blindAnswer_emitGuess, pure_bind] at hz
                have hsr := C.mem_support_serveResidual hz
                exact ⟨hsr.2.2.1.trans hinv, by simp [hsr.2.2.2.1, advanceStepHit]⟩
              · rw [hs] at hz; dsimp only at hz
                split_ifs at hz
                · rcases hp' : (env.wotsPrefix wid)[ctr.toNat]? with _ | y
                  · rw [hp'] at hz
                    have hsr := C.mem_support_serveResidual hz
                    exact ⟨hsr.2.2.1.trans hinv, by simp [hsr.2.2.2.1, advanceStepHit]⟩
                  · rw [hp'] at hz
                    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
                    subst hz; exact ⟨hinv, by simp [advanceStepHit]⟩
                · have hsr := C.mem_support_serveResidual hz
                  exact ⟨hsr.2.2.1.trans hinv, by simp [hsr.2.2.2.1, advanceStepHit]⟩
          · rw [hhm] at hz; dsimp only at hz
            have hnext : C.advanceLedgerNext (.pub raw) l = deposit m rStar l := by
              simp [advanceLedgerNext, hsk, hhm]
            rw [hnext]
            rcases hc : st.cache raw with _ | y
            · rw [hc] at hz
              simp only [simulateQ_bind, blindAnswer_freshRaw, simulateQ_pure, mem_support_bind_iff,
                support_pure, Set.mem_singleton_iff] at hz
              obtain ⟨_, _, rfl⟩ := hz
              exact ⟨by simp [hinv], by simp [advanceStepHit]⟩
            · rw [hc] at hz
              simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
              subst hz; exact ⟨by simp [hinv], by simp [advanceStepHit]⟩
        · rw [hsk] at hz
          have hsr := C.mem_support_serveResidual hz
          have hnext : C.advanceLedgerNext (.pub raw) l = l := by simp [advanceLedgerNext, hsk]
          exact ⟨by rw [hnext]; exact hsr.2.2.1.trans hinv, by simp [hsr.2.2.2.1, advanceStepHit]⟩
  · intro q l
    cases q with
    | honestSignR m =>
        simpa only [advanceStepRisk, advanceLedgerNext, advanceStepPaid] using credit_withdraw m l
    | pub raw =>
        dsimp only [advanceStepRisk, advanceLedgerNext, advanceStepPaid]
        rcases hsk : C.parseSkKeyed raw with _ | skCand
        · rcases hhm : C.parseHmsg raw with _ | ⟨ctr, m, rStar⟩
          · rw [zero_add]; exact le_add_of_nonneg_left zero_le
          · have hdom := C.domainOf_hmsg raw (ctr, m, rStar) hhm
            simpa only [hdom, advanceRate] using credit_deposit m rStar l
        · rw [zero_add]; exact le_add_of_nonneg_left zero_le
    | coin _ | honestKeygen | honestSignPow _ _ _ | honestSignBody _ _ _ _ _ =>
        simp [advanceStepRisk, advanceLedgerNext, advanceStepPaid]
  · intro q st z hz
    rw [C.visibleStep_probes env g q st z hz]
    cases q <;> simp [stepProbes, stepTag, advanceStepPaid]
  · rfl
  · rfl
  · simp [pending]
  · simp [initState]

/-! ### 8. FORS Coverage Fee Bound (`visible_cov_le_fee`) -/

private noncomputable def covStepHit (C : BlindConfig) (tape : DigestTape) :
    (q : MarkedDomain C.Sig) → State C → (MarkedSpec C.Sig).Range q → Bool
  | .pub raw => fun st out =>
      match C.parseSkKeyed raw, C.parseHmsg raw, st.cache raw with
      | none, some _, none =>
          let h := C.splitHmsg out
          letI := Classical.propDecidable (distinctIdx h.2.2.1 ∧ covered tape h.1 h.2.2.1 h.2.2.2.1)
          powOk h.2.1 && decide (distinctIdx h.2.2.1 ∧ covered tape h.1 h.2.2.1 h.2.2.2.1)
      | _, _, _ => false
  | _ => fun _ _ => false

theorem visible_cov_le_fee {α : Type} (env : AuxEnv C) (g : Table C.Source)
    (p : OracleComp (MarkedSpec C.Sig) α) :
    Pr[fun z => z.2.covHit = true | (simulateQ (C.visibleStep env g) p).run (C.initState env.tape)] ≤
    expectedValue ((simulateQ (C.visibleStep env g) p).run (C.initState env.tape))
      (fun z => (z.2.probes.map (coverageRate env.tape)).sum) := by
  classical
  apply Circuit.probe_flag_le (C.visibleStep env g) (fun s => s.covHit) (fun s => s.probes)
    C.stepTag (coverageRate env.tape) (C.covStepHit env.tape)
  · intro q st
    cases q with
    | pub raw =>
        dsimp only [visibleStep, blindStep, StateT.run, covStepHit, stepTag]
        rcases hsk : C.parseSkKeyed raw with _ | skCand
        · rcases hhm : C.parseHmsg raw with _ | ⟨ctr, m, rStar⟩
          · rw [probEvent_eq_zero (fun _ _ h => by simp at h)]; exact zero_le
          · rcases hc : st.cache raw with _ | y
            · simp only [simulateQ_bind, blindAnswer_freshRaw, simulateQ_pure]
              let st1 : State C := { st with
                probes := C.domainOf raw :: st.probes
                rLedger := deposit m rStar st.rLedger }
              have hmap : Pr[fun x : BitVec 256 × State C =>
                    (let h := C.splitHmsg x.1
                     letI := Classical.propDecidable (distinctIdx h.2.2.1 ∧ covered env.tape h.1 h.2.2.1 h.2.2.2.1)
                     powOk h.2.1 && decide (distinctIdx h.2.2.1 ∧ covered env.tape h.1 h.2.2.1 h.2.2.2.1)) = true |
                    ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
                      pure (y, { st1 with
                        cache := st1.cache.cacheQuery raw y
                        covHit := st1.covHit ||
                          (let h := C.splitHmsg y
                           letI := Classical.propDecidable (distinctIdx h.2.2.1 ∧ covered env.tape h.1 h.2.2.1 h.2.2.2.1)
                           powOk h.2.1 && decide (distinctIdx h.2.2.1 ∧ covered env.tape h.1 h.2.2.1 h.2.2.2.1)) })] =
                  Pr[fun y : BitVec 256 =>
                    powOk (C.splitHmsg y).2.1 = true ∧ distinctIdx (C.splitHmsg y).2.2.1 ∧ covered env.tape (C.splitHmsg y).1 (C.splitHmsg y).2.2.1 (C.splitHmsg y).2.2.2.1 |
                    ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
                rw [probEvent_bind_eq_expectedValue]
                have hpt : ∀ y : BitVec 256,
                    Pr[fun x : BitVec 256 × State C =>
                        (let h := C.splitHmsg x.1
                         letI := Classical.propDecidable (distinctIdx h.2.2.1 ∧ covered env.tape h.1 h.2.2.1 h.2.2.2.1)
                         powOk h.2.1 && decide (distinctIdx h.2.2.1 ∧ covered env.tape h.1 h.2.2.1 h.2.2.2.1)) = true |
                        (pure (y, { st1 with
                          cache := st1.cache.cacheQuery raw y
                          covHit := st1.covHit ||
                            (let h := C.splitHmsg y
                             letI := Classical.propDecidable (distinctIdx h.2.2.1 ∧ covered env.tape h.1 h.2.2.1 h.2.2.2.1)
                             powOk h.2.1 && decide (distinctIdx h.2.2.1 ∧ covered env.tape h.1 h.2.2.1 h.2.2.2.1)) }) : ProbComp _)] =
                      if powOk (C.splitHmsg y).2.1 = true ∧ distinctIdx (C.splitHmsg y).2.2.1 ∧ covered env.tape (C.splitHmsg y).1 (C.splitHmsg y).2.2.1 (C.splitHmsg y).2.2.2.1 then 1 else 0 := by
                  intro y
                  rw [probEvent_pure]
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                simp_rw [hpt]
                rw [expectedValue_def, probEvent_eq_tsum_ite]
                congr 1; funext y
                by_cases hy : powOk (C.splitHmsg y).2.1 = true ∧ distinctIdx (C.splitHmsg y).2.2.1 ∧ covered env.tape (C.splitHmsg y).1 (C.splitHmsg y).2.2.1 (C.splitHmsg y).2.2.2.1 <;>
                  simp [hy]
              rw [hmap, C.domainOf_hmsg raw (ctr, m, rStar) hhm]
              exact cpors_coverage_rate_le C.splitHmsg env.tape
            · rw [probEvent_eq_zero (fun _ _ h => by simp at h)]; exact zero_le
        · rw [probEvent_eq_zero (fun _ _ h => by simp at h)]; exact zero_le
    | coin _ | honestKeygen | honestSignR _ | honestSignPow _ _ _ | honestSignBody _ _ _ _ _ =>
        dsimp only [covStepHit, stepTag]
        rw [probEvent_eq_zero (fun _ _ h => by simp at h)]
  · intro q st z hz
    cases q with
    | coin n =>
        dsimp only [visibleStep, blindStep, StateT.run] at hz
        simp only [simulateQ_bind, simulateQ_query, blindAnswer, observeWorld, simulateQ_pure,
          mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, _, rfl⟩ := hz; simp [covStepHit]
    | honestKeygen =>
        change z ∈ support (simulateQ (blindAnswer g) (C.discloseSource C.pkSource st)) at hz
        rw [blindAnswer_discloseSource] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz; simp [covStepHit]
    | honestSignR m =>
        dsimp only [visibleStep, blindStep, StateT.run] at hz
        rcases h : st.signedR m with _ | y
        · rw [h] at hz
          simp only [simulateQ_bind, blindAnswer_liftCoins, simulateQ_pure, mem_support_bind_iff,
            support_pure, Set.mem_singleton_iff] at hz
          obtain ⟨_, _, _, _, rfl⟩ := hz; simp [covStepHit]
        · rw [h] at hz
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; simp [covStepHit]
    | honestSignPow m r ctr =>
        dsimp only [visibleStep, blindStep, StateT.run] at hz
        rcases hc : st.cache (C.qHmsg ctr m r) with _ | y
        · rw [hc] at hz
          simp only [simulateQ_bind, blindAnswer_liftCoins, mem_support_bind_iff] at hz
          obtain ⟨powBits, _, idxRaw, _, restBits, _, hz⟩ := hz
          split_ifs at hz
          · rcases ht : st.tapeRem with _ | ⟨row, rem⟩
            · rw [ht] at hz
              simp only [simulateQ_bind, blindAnswer_liftCoins, simulateQ_pure, mem_support_bind_iff,
                support_pure, Set.mem_singleton_iff] at hz
              obtain ⟨_, _, _, _, rfl⟩ := hz; simp [covStepHit]
            · rw [ht] at hz
              simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
              subst hz; simp [covStepHit]
          · simp only [simulateQ_bind, blindAnswer_liftCoins, simulateQ_pure, mem_support_bind_iff,
              support_pure, Set.mem_singleton_iff] at hz
            obtain ⟨_, _, _, _, rfl⟩ := hz; simp [covStepHit]
        · rw [hc] at hz
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; simp [covStepHit]
    | honestSignBody pos idxs hs r powCtr =>
        dsimp only [visibleStep, blindStep, StateT.run] at hz
        rcases h : C.signBodyPlan env.wotsPrefix pos idxs hs r powCtr with _ | ⟨us, buildSig⟩
        · rw [h] at hz
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; simp [covStepHit]
        · rw [h] at hz; dsimp only at hz
          simp only [simulateQ_bind, blindAnswer_discloseList, pure_bind, simulateQ_pure,
            support_pure, Set.mem_singleton_iff] at hz
          subst hz; simp [covStepHit]
    | pub raw =>
        dsimp only [visibleStep, blindStep, StateT.run] at hz
        rcases hsk : C.parseSkKeyed raw with _ | skCand
        · rw [hsk] at hz; dsimp only at hz
          rcases hhm : C.parseHmsg raw with _ | ⟨ctr, m, rStar⟩
          · rw [hhm] at hz; dsimp only at hz
            have hcov0 : C.covStepHit env.tape (.pub raw) st z.1 = false := by
              simp [covStepHit, hsk, hhm]
            rw [hcov0, Bool.or_false]
            rcases hdc : C.parseDigestC raw with _ | ⟨wid, msgRoot, ctr⟩
            · rw [hdc] at hz; dsimp only at hz
              rcases hst : C.parseSite raw with _ | ⟨v, xs⟩
              · rw [hst] at hz; exact (C.mem_support_serveResidual hz).2.2.2.2
              · rw [hst] at hz; dsimp only at hz
                rcases hi : inspectParents st.seen (C.parents v) xs with _ | _ | ⟨u, x⟩
                · rw [hi] at hz
                  simp only [simulateQ_bind, blindAnswer_discloseSource, pure_bind, simulateQ_pure,
                    support_pure, Set.mem_singleton_iff] at hz
                  subst hz; rfl
                · rw [hi] at hz; exact (C.mem_support_serveResidual hz).2.2.2.2
                · rw [hi] at hz
                  simp only [simulateQ_bind, blindAnswer_emitGuess, pure_bind] at hz
                  exact (C.mem_support_serveResidual hz).2.2.2.2
            · rw [hdc] at hz; dsimp only at hz
              rcases hs : st.seen (C.childRoot wid) with _ | rHon
              · rw [hs] at hz
                simp only [simulateQ_bind, blindAnswer_emitGuess, pure_bind] at hz
                exact (C.mem_support_serveResidual hz).2.2.2.2
              · rw [hs] at hz; dsimp only at hz
                split_ifs at hz
                · rcases hp' : (env.wotsPrefix wid)[ctr.toNat]? with _ | y
                  · rw [hp'] at hz; exact (C.mem_support_serveResidual hz).2.2.2.2
                  · rw [hp'] at hz
                    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
                    subst hz; rfl
                · exact (C.mem_support_serveResidual hz).2.2.2.2
          · rw [hhm] at hz; dsimp only at hz
            rcases hc : st.cache raw with _ | y
            · rw [hc] at hz
              simp only [simulateQ_bind, blindAnswer_freshRaw, simulateQ_pure, mem_support_bind_iff,
                support_pure, Set.mem_singleton_iff] at hz
              obtain ⟨y', _, rfl⟩ := hz
              simp [covStepHit, hsk, hhm, hc]
            · rw [hc] at hz
              simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
              subst hz; simp [covStepHit, hsk, hhm, hc]
        · rw [hsk] at hz
          simp [(C.mem_support_serveResidual hz).2.2.2.2, covStepHit, hsk]
  · intro q s z hz
    exact C.visibleStep_probes env g q s z hz
  · rfl
  · rfl

/-! ### 9. Master Adaptive Security Reduction (`blind_security_of_coupling`) -/

abbrev BlindOutcome (C : BlindConfig) :=
  SecretKey × ((Option Bool × State C) × (Record C.Source × Bool))

noncomputable def tapeBlindLaw {AuxRest : Type} [SampleableType (Table C.Source)]
    (restLaw : ProbComp AuxRest) (mkEnv : DigestTape → AuxRest → AuxEnv C)
    (p : OracleComp (MarkedSpec C.Sig) Bool) (Q : Nat) (tape : DigestTape) :
    ProbComp (BlindOutcome C) := do
  let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
  let rest ← restLaw
  let g ← ($ᵗ Table C.Source : ProbComp (Table C.Source))
  let res ← (simulateQ (blindMonitor g)
    (C.compileBlind (mkEnv tape rest) (cut markedCost p Q) (C.initState tape))).run (fun _ => none, false)
  pure (sk, res)

theorem blind_security_of_coupling {AuxRest : Type} [SampleableType (Table C.Source)]
    (experiment : ProbComp (Bool × Nat))
    (restLaw : ProbComp AuxRest) (mkEnv : DigestTape → AuxRest → AuxEnv C)
    (hmk : ∀ t r, (mkEnv t r).tape = t)
    (p : OracleComp (MarkedSpec C.Sig) Bool) (hkg : StartsWithKeygen p)
    (Q : Nat)
    (hzero : Q < Q_KG → Pr[fun (won, calls) => won = true ∧ calls ≤ Q | experiment] = 0)
    (hcouple : Q_KG ≤ Q → Q ≤ 2 ^ 127 →
      Pr[fun z => z.1 = true ∧ z.2 ≤ Q | experiment] ≤
        Pr[fun z : BlindOutcome C =>
            z.1 ∈ z.2.1.2.skGuesses ∨ z.2.1.2.advanceHit = true ∨
              z.2.1.2.covHit = true ∨ z.2.2.2 = true |
          sampleDigestTape (condIdxDist C.idxAccept C.idxAccept_nonempty) N_LIFE >>=
            C.tapeBlindLaw restLaw mkEnv p Q]) :
    Pr[fun (won, calls) => won = true ∧ calls ≤ Q | experiment] ≤
      (Q : ENNReal) / (2 : ENNReal) ^ SECURITY_BITS := by
  apply Events.master_security_bound (condIdxDist C.idxAccept C.idxAccept_nonempty) experiment Q hzero
  intro hQ hmax
  refine ⟨C.tapeBlindLaw restLaw mkEnv p Q,
    fun z => z.2.1.2.probes,
    fun z => z.1 ∈ z.2.1.2.skGuesses,
    fun z => z.2.1.2.advanceHit = true,
    fun _ z => z.2.1.2.covHit = true,
    fun z => z.2.2.2 = true,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t z hz
    simp only [tapeBlindLaw, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨sk, _, rest, _, g, _, res, hres_mem, rfl⟩ := hz
    have hvis : res.1 ∈ support ((simulateQ (C.visibleStep (mkEnv t rest) g)
        (cut markedCost p Q)).run (C.initState (mkEnv t rest).tape)) := by
      have hm : res.1 ∈ support (Prod.fst <$> (simulateQ (blindMonitor g)
          (C.compileBlind (mkEnv t rest) (cut markedCost p Q) (C.initState t))).run (fun _ => none, false)) := by
        rw [support_map]; exact Set.mem_image_of_mem _ hres_mem
      have hinit : C.initState t = C.initState (mkEnv t rest).tape := congrArg C.initState (hmk t rest).symm
      rw [blindMonitor_fst, C.simulateQ_blindAnswer_compileBlind, hinit] at hm
      exact hm
    exact C.visible_probes_le_sub_qkg (mkEnv t rest) g p hkg Q hQ res.1 hvis
  · refine (hcouple hQ hmax).trans ?_
    rw [probEvent_bind_eq_expectedValue]
    have hpt : ∀ t : DigestTape,
        Pr[fun z : BlindOutcome C =>
            z.1 ∈ z.2.1.2.skGuesses ∨ z.2.1.2.advanceHit = true ∨
              z.2.1.2.covHit = true ∨ z.2.2.2 = true | C.tapeBlindLaw restLaw mkEnv p Q t] ≤
          Pr[fun z : BlindOutcome C => z.1 ∈ z.2.1.2.skGuesses | C.tapeBlindLaw restLaw mkEnv p Q t] +
          Pr[fun z : BlindOutcome C => z.2.1.2.advanceHit = true | C.tapeBlindLaw restLaw mkEnv p Q t] +
          Pr[fun z : BlindOutcome C => z.2.1.2.covHit = true | C.tapeBlindLaw restLaw mkEnv p Q t] +
          Pr[fun z : BlindOutcome C => z.2.2.2 = true | C.tapeBlindLaw restLaw mkEnv p Q t] := by
      intro t
      let μ := C.tapeBlindLaw restLaw mkEnv p Q t
      have h1 := probEvent_or_le μ (fun z => z.1 ∈ z.2.1.2.skGuesses)
        (fun z => z.2.1.2.advanceHit = true ∨ z.2.1.2.covHit = true ∨ z.2.2.2 = true)
      have h2 := probEvent_or_le μ (fun z => z.2.1.2.advanceHit = true)
        (fun z => z.2.1.2.covHit = true ∨ z.2.2.2 = true)
      have h3 := probEvent_or_le μ (fun z => z.2.1.2.covHit = true)
        (fun z => z.2.2.2 = true)
      refine h1.trans ?_
      refine (add_le_add le_rfl (h2.trans (add_le_add le_rfl h3))).trans_eq ?_
      simp only [add_assoc]; rfl
    refine (expectedValue_mono _ hpt).trans_eq ?_
    simp only [expectedValue_add]
  · apply expectedValue_mono; intro t
    have hlhs : Pr[fun z : BlindOutcome C => z.1 ∈ z.2.1.2.skGuesses | C.tapeBlindLaw restLaw mkEnv p Q t] =
        expectedValue restLaw fun rest =>
          expectedValue ($ᵗ Table C.Source : ProbComp (Table C.Source)) fun g =>
            expectedValue ($ᵗ SecretKey : ProbComp SecretKey) fun sk =>
              Pr[fun z => sk ∈ z.2.skGuesses |
                (simulateQ (C.visibleStep (mkEnv t rest) g) (cut markedCost p Q)).run (C.initState (mkEnv t rest).tape)] := by
      dsimp only [tapeBlindLaw]
      rw [probEvent_bind_bind_swap, probEvent_bind_eq_expectedValue]
      congr 1; funext rest
      rw [probEvent_bind_bind_swap, probEvent_bind_eq_expectedValue]
      congr 1; funext g
      rw [probEvent_bind_eq_expectedValue]
      congr 1; funext sk
      have hmap : Pr[fun z : BlindOutcome C => z.1 ∈ z.2.1.2.skGuesses |
            (simulateQ (blindMonitor g)
              (C.compileBlind (mkEnv t rest) (cut markedCost p Q) (C.initState t))).run (fun _ => none, false) >>=
              fun res => pure (sk, res)] =
          Pr[fun vis : Option Bool × State C => sk ∈ vis.2.skGuesses |
            Prod.fst <$> (simulateQ (blindMonitor g)
              (C.compileBlind (mkEnv t rest) (cut markedCost p Q) (C.initState t))).run (fun _ => none, false)] := by
        rw [probEvent_bind_eq_expectedValue, probEvent_map, probEvent_eq_tsum_ite, expectedValue_def]
        congr 1; funext res
        by_cases h : sk ∈ res.1.2.skGuesses <;> simp [h]
      have hinit : C.initState t = C.initState (mkEnv t rest).tape := congrArg C.initState (hmk t rest).symm
      rw [hmap, blindMonitor_fst, C.simulateQ_blindAnswer_compileBlind, hinit]
    have hrhs : expectedValue (C.tapeBlindLaw restLaw mkEnv p Q t)
          (fun z => (z.2.1.2.probes.map keyRate).sum) =
        expectedValue restLaw fun rest =>
          expectedValue ($ᵗ Table C.Source : ProbComp (Table C.Source)) fun g =>
            expectedValue ((simulateQ (C.visibleStep (mkEnv t rest) g) (cut markedCost p Q)).run
              (C.initState (mkEnv t rest).tape))
              (fun z => (z.2.probes.map keyRate).sum) := by
      dsimp only [tapeBlindLaw]
      rw [expectedValue_bind]
      have hconst : ∀ sk : SecretKey,
          expectedValue (restLaw >>= fun rest => ($ᵗ Table C.Source : ProbComp (Table C.Source)) >>= fun g =>
            (simulateQ (blindMonitor g)
              (C.compileBlind (mkEnv t rest) (cut markedCost p Q) (C.initState t))).run (fun _ => none, false) >>=
              fun res => pure (sk, res)) (fun z => (z.2.1.2.probes.map keyRate).sum) =
          expectedValue restLaw fun rest =>
            expectedValue ($ᵗ Table C.Source : ProbComp (Table C.Source)) fun g =>
              expectedValue ((simulateQ (C.visibleStep (mkEnv t rest) g) (cut markedCost p Q)).run
                (C.initState (mkEnv t rest).tape))
                (fun z => (z.2.probes.map keyRate).sum) := by
        intro sk
        rw [expectedValue_bind]; congr 1; funext rest
        rw [expectedValue_bind]; congr 1; funext g
        rw [expectedValue_bind]
        simp only [expectedValue_pure]
        have hf : expectedValue ((simulateQ (blindMonitor g)
              (C.compileBlind (mkEnv t rest) (cut markedCost p Q) (C.initState t))).run (fun _ => none, false))
            (fun res => (res.1.2.probes.map keyRate).sum) =
            expectedValue (Prod.fst <$> (simulateQ (blindMonitor g)
              (C.compileBlind (mkEnv t rest) (cut markedCost p Q) (C.initState t))).run (fun _ => none, false))
              (fun z => (z.2.probes.map keyRate).sum) := by
          rw [expectedValue_map]
        have hinit : C.initState t = C.initState (mkEnv t rest).tape := congrArg C.initState (hmk t rest).symm
        rw [hf, blindMonitor_fst, C.simulateQ_blindAnswer_compileBlind, hinit]
      simp_rw [hconst]
      exact expectedValue_const probFailure_eq_zero _
    rw [hlhs, hrhs]
    refine expectedValue_mono _ fun rest => expectedValue_mono _ fun g => ?_
    exact C.visible_key_le_fee (mkEnv t rest) g (cut markedCost p Q)
  · apply expectedValue_mono; intro t
    dsimp only [tapeBlindLaw]
    rw [probEvent_bind_eq_expectedValue, expectedValue_bind]
    refine expectedValue_mono _ fun sk => ?_
    rw [probEvent_bind_eq_expectedValue, expectedValue_bind]
    refine expectedValue_mono _ fun rest => ?_
    rw [probEvent_bind_eq_expectedValue, expectedValue_bind]
    refine expectedValue_mono _ fun g => ?_
    have hL : Pr[fun z : BlindOutcome C => z.2.1.2.advanceHit = true |
        (simulateQ (blindMonitor g)
          (C.compileBlind (mkEnv t rest) (cut markedCost p Q) (C.initState t))).run (fun _ => none, false) >>=
          fun res => pure (sk, res)] =
        Pr[fun z : Option Bool × State C => z.2.advanceHit = true |
          Prod.fst <$> (simulateQ (blindMonitor g)
            (C.compileBlind (mkEnv t rest) (cut markedCost p Q) (C.initState t))).run (fun _ => none, false)] := by
      rw [probEvent_bind_eq_expectedValue, probEvent_map, probEvent_eq_tsum_ite, expectedValue_def]
      congr 1; funext res
      by_cases h : res.1.2.advanceHit = true <;> simp [h]
    have hR : expectedValue ((simulateQ (blindMonitor g)
          (C.compileBlind (mkEnv t rest) (cut markedCost p Q) (C.initState t))).run (fun _ => none, false) >>=
          fun res => pure (sk, res))
        (fun z => (z.2.1.2.probes.map advanceRate).sum) =
        expectedValue (Prod.fst <$> (simulateQ (blindMonitor g)
          (C.compileBlind (mkEnv t rest) (cut markedCost p Q) (C.initState t))).run (fun _ => none, false))
          (fun z => (z.2.probes.map advanceRate).sum) := by
      rw [expectedValue_bind]; simp only [expectedValue_pure, expectedValue_map]
    have hinit : C.initState t = C.initState (mkEnv t rest).tape := congrArg C.initState (hmk t rest).symm
    rw [hL, hR, blindMonitor_fst, C.simulateQ_blindAnswer_compileBlind, hinit]
    exact C.visible_advance_le_fee (mkEnv t rest) g (cut markedCost p Q)
  · apply expectedValue_mono; intro t
    dsimp only [tapeBlindLaw]
    rw [probEvent_bind_eq_expectedValue, expectedValue_bind]
    refine expectedValue_mono _ fun sk => ?_
    rw [probEvent_bind_eq_expectedValue, expectedValue_bind]
    refine expectedValue_mono _ fun rest => ?_
    rw [probEvent_bind_eq_expectedValue, expectedValue_bind]
    refine expectedValue_mono _ fun g => ?_
    have hL : Pr[fun z : BlindOutcome C => z.2.1.2.covHit = true |
        (simulateQ (blindMonitor g)
          (C.compileBlind (mkEnv t rest) (cut markedCost p Q) (C.initState t))).run (fun _ => none, false) >>=
          fun res => pure (sk, res)] =
        Pr[fun z : Option Bool × State C => z.2.covHit = true |
          Prod.fst <$> (simulateQ (blindMonitor g)
            (C.compileBlind (mkEnv t rest) (cut markedCost p Q) (C.initState t))).run (fun _ => none, false)] := by
      rw [probEvent_bind_eq_expectedValue, probEvent_map, probEvent_eq_tsum_ite, expectedValue_def]
      congr 1; funext res
      by_cases h : res.1.2.covHit = true <;> simp [h]
    have hR : expectedValue ((simulateQ (blindMonitor g)
          (C.compileBlind (mkEnv t rest) (cut markedCost p Q) (C.initState t))).run (fun _ => none, false) >>=
          fun res => pure (sk, res))
        (fun z => (z.2.1.2.probes.map (coverageRate t)).sum) =
        expectedValue (Prod.fst <$> (simulateQ (blindMonitor g)
          (C.compileBlind (mkEnv t rest) (cut markedCost p Q) (C.initState t))).run (fun _ => none, false))
          (fun z => (z.2.probes.map (coverageRate t)).sum) := by
      rw [expectedValue_bind]; simp only [expectedValue_pure, expectedValue_map]
    have hinit : C.initState t = C.initState (mkEnv t rest).tape := congrArg C.initState (hmk t rest).symm
    have hcov : coverageRate t = coverageRate (mkEnv t rest).tape := congrArg coverageRate (hmk t rest).symm
    rw [hL, hR, blindMonitor_fst, C.simulateQ_blindAnswer_compileBlind, hinit, hcov]
    exact C.visible_cov_le_fee (mkEnv t rest) g (cut markedCost p Q)
  · apply expectedValue_mono; intro t
    dsimp only [tapeBlindLaw]
    rw [probEvent_bind_eq_expectedValue, expectedValue_bind]
    refine expectedValue_mono _ fun sk => ?_
    rw [probEvent_bind_eq_expectedValue, expectedValue_bind]
    refine expectedValue_mono _ fun rest => ?_
    have hL : Pr[fun z : BlindOutcome C => z.2.2.2 = true |
        ($ᵗ Table C.Source : ProbComp (Table C.Source)) >>= fun g =>
          (simulateQ (blindMonitor g)
            (C.compileBlind (mkEnv t rest) (cut markedCost p Q) (C.initState t))).run (fun _ => none, false) >>=
            fun res => pure (sk, res)] =
        Pr[fun res : (Option Bool × State C) × (Record C.Source × Bool) => res.2.2 = true |
          ($ᵗ Table C.Source : ProbComp (Table C.Source)) >>= fun g =>
            (simulateQ (blindMonitor g)
              (C.compileBlind (mkEnv t rest) (cut markedCost p Q) (C.initState (mkEnv t rest).tape))).run
                (fun _ => none, false)] := by
      rw [probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
      congr 1; funext g
      have hinit : C.initState t = C.initState (mkEnv t rest).tape := congrArg C.initState (hmk t rest).symm
      rw [probEvent_bind_eq_expectedValue, probEvent_eq_tsum_ite, expectedValue_def, hinit]
      congr 1; funext res
      by_cases h : res.2.2 = true <;> simp [h]
    have hR : expectedValue (($ᵗ Table C.Source : ProbComp (Table C.Source)) >>= fun g =>
          (simulateQ (blindMonitor g)
            (C.compileBlind (mkEnv t rest) (cut markedCost p Q) (C.initState t))).run (fun _ => none, false) >>=
            fun res => pure (sk, res))
          (fun z => (z.2.1.2.probes.map bindingRate).sum) =
        expectedValue (($ᵗ Table C.Source : ProbComp (Table C.Source)) >>= fun g =>
          (simulateQ (C.visibleStep (mkEnv t rest) g) (cut markedCost p Q)).run
            (C.initState (mkEnv t rest).tape))
          (fun z => (z.2.probes.map bindingRate).sum) := by
      rw [expectedValue_bind, expectedValue_bind]
      congr 1; funext g
      rw [expectedValue_bind]; simp only [expectedValue_pure]
      have hf : expectedValue ((simulateQ (blindMonitor g)
            (C.compileBlind (mkEnv t rest) (cut markedCost p Q) (C.initState t))).run (fun _ => none, false))
          (fun res => (res.1.2.probes.map bindingRate).sum) =
          expectedValue (Prod.fst <$> (simulateQ (blindMonitor g)
            (C.compileBlind (mkEnv t rest) (cut markedCost p Q) (C.initState t))).run (fun _ => none, false))
            (fun z => (z.2.probes.map bindingRate).sum) := by
        rw [expectedValue_map]
      have hinit : C.initState t = C.initState (mkEnv t rest).tape := congrArg C.initState (hmk t rest).symm
      rw [hf, blindMonitor_fst, C.simulateQ_blindAnswer_compileBlind, hinit]
    rw [hL, hR]
    exact C.blind_binding_le_fee (mkEnv t rest) (cut markedCost p Q)

end BlindConfig

end ShrincsGolfCandidate.W3.Sec.BlindReduction

#print axioms ShrincsGolfCandidate.W3.Sec.BlindReduction.digestCProjOfSplit
#print axioms ShrincsGolfCandidate.W3.Sec.BlindReduction.BlindConfig.visible_probes_le_sub_qkg
#print axioms ShrincsGolfCandidate.W3.Sec.BlindReduction.BlindConfig.blind_binding_le_fee
#print axioms ShrincsGolfCandidate.W3.Sec.BlindReduction.BlindConfig.visible_key_le_fee
#print axioms ShrincsGolfCandidate.W3.Sec.BlindReduction.BlindConfig.visible_advance_le_fee
#print axioms ShrincsGolfCandidate.W3.Sec.BlindReduction.BlindConfig.visible_cov_le_fee
#print axioms ShrincsGolfCandidate.W3.Sec.BlindReduction.BlindConfig.blind_security_of_coupling
