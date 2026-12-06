import ShrincsGolfCandidate.Bgs4.Ext2899.BlindProjHSim2899

/-!
# EXT-15C-H · `BlindProjHLock2899.lean`: the projected R97 adversary and the lock-step

`Aof E adv Q` is a deterministic R97 adversary built from one mixture point `E` (the non-`PRF_msg` secrets, the
non-`H_msg` table, the residual fibers, the coin tape). It runs the detached game itself: hash answers come from
`E` (planted, non-`H_msg`) or from R97's `H_msg` oracle through the fibers; signatures from R97's `(R_acc, digest)`.
It emits an R97 `other` step exactly for a first-time Case-2 non-`H_msg` query (the shared `otherCount`).

`lock_final`: under the coupling of the tables, the detached game of `advT E.tp adv` and the eager R97 run of
`Aof E adv Q` satisfy: detached `H_msg` failure ⇒ `detBadH covGT`, and `otherCount` = R97's `#other`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjH

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BB2899
open ShrincsGolfCandidate.Bgs4.Ext2899.ProjHGen
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Core Adv advSeen isHonestSig)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97.Eager
open ShrincsGolfCandidate.Bgs4.Ext2899.R97.Refined (detBadH)
open scoped ENNReal

set_option maxHeartbeats 1000000
set_option maxRecDepth 65536
set_option linter.constructorNameAsVariable false
attribute [local irreducible] footprint tableDraw extend
attribute [local irreducible] keygenIdeal signIdeal verifyIdeal M_FTS M_WOTS

/-- One mixture point. `e.prfMsg` is never read. -/
structure Env where
  e : Sec
  gN : Query → BitVec 256
  fib : (RVal × Message) × Option GoodDigest → BitVec 256
  tp : Tape

/-- The signer's answer from R97's `(R_acc, digest)`. -/
noncomputable def signA (e : Sec) (st : DetState) (msg : Message) (o : Option (G97 × GoodDigest)) :
    Option (Bytes S_BYTES) × DetState :=
  match o with
  | none => signFromFound e st msg none none
  | some (x, gd) => sff (plantedWots e) (toR x) st msg gd (psf (plantedWots e) e.v (toR x) gd)

/-- One hash step of the projection (`rem` already charged). -/
noncomputable def Astep {β : Type} (E : Env) (q : Query) (st : DetState)
    (recur : BitVec 256 → DetState → Adv G97 Message GoodDigest) : Adv G97 Message GoodDigest := by
  classical
  exact
    match allowedAns E.e st q with
    | some ans => recur ans st
    | none =>
      match hMsgFrame q with
      | some (r, m) => .hq (ofR r) m (fun o =>
          recur (E.fib ((r, m), o)) (recordBadDet E.e st q (E.fib ((r, m), o))))
      | none =>
        if q ∈ st.seenCase2 then recur (E.gN q) (recordBadDet E.e st q (E.gN q))
        else .other (recur (E.gN q) (recordBadDet E.e st q (E.gN q)))

/-- The projection of the interaction (continuation-passing, mirroring `detachedInteract` on `tapeRun`). -/
noncomputable def Acomp {α : Type} (E : Env) :
    OracleComp Spec α → ℕ → ℕ → ℕ → DetState →
      (Option (α × ℕ) × DetState → Adv G97 Message GoodDigest) → Adv G97 Message GoodDigest :=
  OracleComp.construct (fun a _ rem _ st k => k (some (a, rem), st))
    (fun q _ recur i rem srem st k =>
      match q, recur with
      | .inl (.inl n), recur => recur (coinOf E.tp i n) (i + 1) rem srem st k
      | .inl (.inr hq), recur =>
          if rem = 0 then k (none, st)
          else Astep (β := Unit) E hq st (fun y st' => recur y i (rem - 1) srem st' k)
      | .inr msg, recur =>
          if rem = 0 ∨ srem = 0 then k (none, st)
          else .sign msg (fun o => recur (signA E.e st msg o).1 i (rem - 1) (srem - 1) (signA E.e st msg o).2 k))

/-- The projection of a hash-only computation (the verification). -/
noncomputable def Ahash {β : Type} (E : Env) :
    OracleComp HashSpec β → DetState → (β × DetState → Adv G97 Message GoodDigest) → Adv G97 Message GoodDigest :=
  OracleComp.construct (fun b st k => k (b, st))
    (fun q _ recur st k => Astep (β := Unit) E q st (fun y st' => recur y st' k))

/-- **The projected R97 adversary** of a 2,899 B adversary at mixture point `E`. -/
noncomputable def Aof (E : Env) (adv : Adversary bgs4Sizes) (Q : ℕ) : Adv G97 Message GoodDigest :=
  let pk := pkRootOf (E.e.v.av topRootSite)
  Acomp E (adv pk) 0 Q (min Q LIFETIME) initDetState (fun r =>
    match r with
    | (some (some forgery, remAfter), st1) =>
        if st1.log.Contains forgery.message forgery.signature then .done
        else Ahash E (cut (fun _ => 1) (verifyIdeal (forgery.message, pk, forgery.signature)) remAfter) st1
          (fun _ => .done)
    | _ => .done)

theorem Acomp_pure {α : Type} (E : Env) (a : α) (i rem srem : ℕ) (st : DetState)
    (k : Option (α × ℕ) × DetState → Adv G97 Message GoodDigest) :
    Acomp E (pure a) i rem srem st k = k (some (a, rem), st) := rfl

theorem Acomp_coin {α : Type} (E : Env) (n : ℕ) (q : Spec.Range (.inl (.inl n)) → OracleComp Spec α)
    (i rem srem : ℕ) (st : DetState) (k : Option (α × ℕ) × DetState → Adv G97 Message GoodDigest) :
    Acomp E ((liftM (OracleSpec.query (spec := Spec) (.inl (.inl n))) : OracleComp Spec _) >>= q) i rem srem st k =
      Acomp E (q (coinOf E.tp i n)) (i + 1) rem srem st k := rfl

theorem Acomp_hash {α : Type} (E : Env) (hq : Query) (q : Spec.Range (.inl (.inr hq)) → OracleComp Spec α)
    (i rem srem : ℕ) (st : DetState) (k : Option (α × ℕ) × DetState → Adv G97 Message GoodDigest) :
    Acomp E ((liftM (OracleSpec.query (spec := Spec) (.inl (.inr hq)))  : OracleComp Spec _) >>= q) i rem srem st k =
      if rem = 0 then k (none, st)
      else Astep (β := Unit) E hq st (fun y st' => Acomp E (q y) i (rem - 1) srem st' k) := rfl

theorem Acomp_sign {α : Type} (E : Env) (msg : Message) (q : Spec.Range (.inr msg) → OracleComp Spec α)
    (i rem srem : ℕ) (st : DetState) (k : Option (α × ℕ) × DetState → Adv G97 Message GoodDigest) :
    Acomp E ((liftM (OracleSpec.query (spec := Spec) (.inr msg)))  >>= q) i rem srem st k =
      if rem = 0 ∨ srem = 0 then k (none, st)
      else .sign msg (fun o => Acomp E (q (signA E.e st msg o).1) i (rem - 1) (srem - 1) (signA E.e st msg o).2 k) :=
  rfl

theorem Ahash_pure {β : Type} (E : Env) (b : β) (st : DetState) (k : β × DetState → Adv G97 Message GoodDigest) :
    Ahash E (pure b) st k = k (b, st) := rfl

theorem Ahash_query {β : Type} (E : Env) (q : Query) (oa : BitVec 256 → OracleComp HashSpec β) (st : DetState)
    (k : β × DetState → Adv G97 Message GoodDigest) :
    Ahash E ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= oa) st k =
      Astep (β := Unit) E q st (fun y st' => Ahash E (oa y) st' k) := rfl

/-! ### The lock-step -/

/-- **The shared `otherCount`** (same text as EXT-15C-O's): first-time Case-2 non-`H_msg` queries of the detached
    game (adversary and verifier queries; the signer's `overlayRun` / `honestRunHash` queries never enter
    `seenCase2`). -/
noncomputable def otherCount (st : DetState) : Nat :=
  (st.seenCase2.filter (fun q => (hMsgFrame q).isNone)).length

def nrm (st : DetState) : DetState := { st with honestH := [] }

/-- The secrets of the detached game at mixture point `E` with `PRF_msg` table `pm`. -/
def secOf (E : Env) (pm : Message → BitVec 256) : Sec := { E.e with prfMsg := pm }

noncomputable def Hof (E : Env) (T : G97 × Message → Option GoodDigest) : Hash := mergeH E.gN E.fib T

def r0Of (pm : Message → BitVec 256) : Message → G97 := fun m => ofR (rOfAns (pm m))

/-- What the eager R97 run and the detached game are compared on. -/
def Good (X : ProbComp DetState) (r : Core G97 Message GoodDigest × ℕ) (b : ℕ) : Prop :=
  ∀ s ∈ support X, (finalBadH s = true → detBadH covGT r.1) ∧ otherCount s = b + r.2

theorem Good.shift {X : ProbComp DetState} {c : Core G97 Message GoodDigest} {n b : ℕ} (h : Good X (c, n) (b + 1)) :
    Good X (c, n + 1) b := fun s hs => ⟨(h s hs).1, by rw [(h s hs).2]; dsimp only; omega⟩

theorem otherCount_eq_of_seen {st st' : DetState} (h : st'.seenCase2 = st.seenCase2) : otherCount st' = otherCount st := by
  unfold otherCount; rw [h]

theorem otherCount_cons {st st' : DetState} {q : Query} (h : st'.seenCase2 = q :: st.seenCase2) :
    otherCount st' = otherCount st + (if (hMsgFrame q).isNone then 1 else 0) := by
  unfold otherCount; rw [h]
  cases hq : (hMsgFrame q).isNone <;> simp [List.filter_cons, hq]

theorem cinv_of {e : Sec} {r0t : Message → G97} {T : G97 × Message → Option GoodDigest} {st st' : DetState}
    {c c' : Core G97 Message GoodDigest} (hI : CInv e r0t T st c) (ht : TInv (Pfam e) r0t T c') (hg : Grow c c')
    (hsig : ∀ m x, IsSignedAt c' m x → IsSignedAt c m x) (hsd : st'.sd = st.sd) (hsp : st'.sigPt = st.sigPt)
    (htag : ∀ e' ∈ st'.tag3, e' ∈ st.tag3 ∨ ∀ gd, e'.2.2 = some gd → accOK e gd = true →
      (ofR e'.1, e'.2.1, gd) ∈ advSeen c' ∨ IsSignedAt c' e'.2.1 (ofR e'.1)) :
    CInv e r0t T st' c' where
  tinv := ht
  sd := fun y hy => hg.sd y (hI.sd y (hsd ▸ hy))
  sdok := fun y hy => hI.sdok y (hsd ▸ hy)
  sig := fun m x h => by rw [hsp]; exact hI.sig m x (hsig m x h)
  tag := fun e' he' gd hd hacc => by
    rcases htag e' he' with h | h
    · rcases hI.tag e' h gd hd hacc with h1 | h1
      · exact Or.inl (hg.seen _ h1)
      · exact Or.inr (hg.signed _ _ h1)
    · exact h gd hd hacc

theorem lock_hash (E : Env) (pm : Message → BitVec 256) (T : G97 × Message → Option GoodDigest)
    (hdec : ∀ r m, decFam E.e (E.fib ((r, m), T (ofR r, m))) = T (ofR r, m))
    (st : DetState) (c : Core G97 Message GoodDigest) (hI : CInv E.e (r0Of pm) T st c) (q : Query)
    (r97 s97 : ℕ) (hr : 1 ≤ r97)
    (Kd : BitVec 256 × DetState → ProbComp DetState) (Kr : BitVec 256 → DetState → Adv G97 Message GoodDigest)
    (HK : ∀ c' r97', CInv E.e (r0Of pm) T (detQF (Hof E T) (secOf E pm) st q).2 c' → r97 - 1 ≤ r97' →
      Good (Kd (detQF (Hof E T) (secOf E pm) st q))
        (erun (Pfam E.e) (r0Of pm) T (Kr (detQF (Hof E T) (secOf E pm) st q).1
          (nrm (detQF (Hof E T) (secOf E pm) st q).2)) r97' s97 c')
        (otherCount (detQF (Hof E T) (secOf E pm) st q).2)) :
    Good (Kd (detQF (Hof E T) (secOf E pm) st q))
      (erun (Pfam E.e) (r0Of pm) T (Astep (β := Unit) E q (nrm st) Kr) r97 s97 c) (otherCount st) := by
  classical
  obtain ⟨r97', rfl⟩ : ∃ r', r97 = r' + 1 := ⟨r97 - 1, by omega⟩
  have hA : allowedAns E.e (nrm st) q = allowedAns (secOf E pm) st q := rfl
  unfold Astep
  rw [hA]
  unfold detQF at HK ⊢
  cases hAl : allowedAns (secOf E pm) st q with
  | some ans =>
    simp only [hAl] at HK ⊢
    exact HK c (r97' + 1) hI (by omega)
  | none =>
    simp only [hAl] at HK ⊢
    cases hm : hMsgFrame q with
    | some rm =>
      obtain ⟨r, m⟩ := rm
      have hHq : Hof E T q = E.fib ((r, m), T (ofR r, m)) := by unfold Hof; rw [mergeH_apply, hm]
      simp only [erun]
      have ht := etouch_props (Pfam E.e) m (r0Of pm) T c hI.tinv
      have hl := ehqLookup_props ht.1 (ofR r) m ht.2.1
      rw [hl.1]
      rw [hHq] at HK ⊢
      have hrb : recordBadDet E.e (nrm st) q (E.fib ((r, m), T (ofR r, m))) =
          nrm (recordBadDet (secOf E pm) st q (E.fib ((r, m), T (ofR r, m)))) :=
        recordBadDet_honestH _ _ _ _ _
      rw [hrb]
      have hrec := recordBadDet_hmsg (secOf E pm) st hm (E.fib ((r, m), T (ofR r, m)))
      have hc : otherCount (recordBadDet (secOf E pm) st q (E.fib ((r, m), T (ofR r, m)))) = otherCount st := by
        rw [hrec]; split
        · rfl
        · rw [otherCount_cons (q := q) rfl, hm]; rfl
      rw [← hc]
      refine HK _ r97' ?_ (by omega)
      refine cinv_of hI hl.2.1 (ht.2.2.1.trans hl.2.2.1) (fun m' x h => ht.2.2.2 m' x (hl.2.2.2.1 m' x h))
        (by rw [hrec]; split <;> rfl) (by rw [hrec]; split <;> rfl) (fun e' he' => ?_)
      rw [hrec] at he'
      split at he'
      · exact Or.inl he'
      · rcases List.mem_cons.mp he' with rfl | h1
        · right; intro gd hgd hacc
          have hdec' : decFam E.e (E.fib ((r, m), T (ofR r, m))) = some gd := by
            rw [decFam_eq]
            change (match decodeHMsgTarget (l3CarryOf (secOf E pm).v) (E.fib ((r, m), T (ofR r, m))) with
              | none => none | some g => if accOK E.e g = true then some g else none) = some gd
            dsimp only at hgd; rw [hgd]; simp [hacc]
          have : T (ofR r, m) = some gd := by rw [← hdec]; exact hdec'
          exact hl.2.2.2.2 gd this
        · exact Or.inl h1
    | none =>
      have hHq : Hof E T q = E.gN q := by unfold Hof; rw [mergeH_apply, hm]
      rw [hHq] at HK ⊢
      have hrb : recordBadDet E.e (nrm st) q (E.gN q) = nrm (recordBadDet (secOf E pm) st q (E.gN q)) :=
        recordBadDet_honestH _ _ _ _ _
      have hnH := recordBadDet_nonH (secOf E pm) st hm (E.gN q)
      have hseen : q ∈ (nrm st).seenCase2 ↔ q ∈ st.seenCase2 := Iff.rfl
      have hcinv : CInv E.e (r0Of pm) T (recordBadDet (secOf E pm) st q (E.gN q)) c :=
        cinv_of hI hI.tinv (Grow.refl c) (fun _ _ h => h) hnH.1 hnH.2.1 (fun e' he' => Or.inl (hnH.2.2.2.1 ▸ he'))
      dsimp only
      by_cases hs : q ∈ st.seenCase2
      · rw [if_pos (hseen.mpr hs), hrb]
        have hc := otherCount_eq_of_seen (st := st) (st' := recordBadDet (secOf E pm) st q (E.gN q))
          (by rw [hnH.2.2.2.2, if_pos hs])
        have := HK c (r97' + 1) hcinv (by omega)
        rw [hc] at this; exact this
      · rw [if_neg (fun h => hs (hseen.mp h)), hrb]
        simp only [erun]
        have hc := otherCount_cons (st := st) (st' := recordBadDet (secOf E pm) st q (E.gN q)) (q := q)
          (by rw [hnH.2.2.2.2, if_neg hs])
        rw [hm] at hc
        have := HK c r97' hcinv (by omega)
        rw [hc] at this
        exact Good.shift this

/-- **Complete signers**: the output is the plain line search's planted signature (EXT-15C-O's `SignOutDet` with
    `keep ≡ true`; `signPlain` and EXT-11's memo signer). -/
def SignComplete (sgn : SignProg) : Prop :=
  ∀ (base : Hash) (ω : Sec) (msg : Message),
    evalWithAnswerFn (fullOverlay base ω) (sgn (ω.sk, msg)) =
      (evalWithAnswerFn base (prSearch ω msg M_FTS 0)).bind (fun p => plantedSig ω msg p.1 p.2)

theorem signComplete_plain : SignComplete signPlain := fun base ω msg =>
  (eval_signIdealPlain_fullOverlay base ω msg).trans (signLoopFromSecrets_eq_prSearch base ω msg M_FTS 0)

theorem sff_honestH (pw : Fin D_LAYERS → Fin (2 ^ H_TOTAL) → Option (Nat × WotsDigits)) (R : RVal) (st : DetState)
    (msg : Message) (gd : GoodDigest) (o : Option (Bytes S_BYTES)) (h : List Query) :
    sff pw R { st with honestH := h } msg gd o = ((sff pw R st msg gd o).1, { (sff pw R st msg gd o).2 with honestH := h }) := by
  unfold sff
  rcases o with _ | sig
  · rfl
  · dsimp only; split <;> rfl

theorem sff_some {pw : Fin D_LAYERS → Fin (2 ^ H_TOTAL) → Option (Nat × WotsDigits)} {v : CircuitVals} {R : RVal}
    {gd : GoodDigest} {sig : Bytes S_BYTES} (hp : psf pw v R gd = some sig) (st : DetState) (msg : Message) :
    (sff pw R st msg gd (some sig)).1 = some sig ∧ (sff pw R st msg gd (some sig)).2.sd = gd :: st.sd ∧
      (sff pw R st msg gd (some sig)).2.sigPt = Function.update st.sigPt msg (some R) ∧
      (sff pw R st msg gd (some sig)).2.tag3 = st.tag3 ∧
      (sff pw R st msg gd (some sig)).2.seenCase2 = st.seenCase2 := by
  unfold psf at hp
  unfold sff
  dsimp only at hp ⊢
  generalize pw ⟨0, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩ = o0 at hp ⊢
  generalize pw ⟨1, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩ = o1 at hp ⊢
  generalize pw ⟨2, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩ = o2 at hp ⊢
  generalize pw ⟨3, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩ = o3 at hp ⊢
  rcases o0 with _ | ⟨c0, cw0⟩ <;> rcases o1 with _ | ⟨c1, cw1⟩ <;> rcases o2 with _ | ⟨c2, cw2⟩ <;>
    rcases o3 with _ | ⟨c3, cw3⟩ <;> simp at hp ⊢

theorem detachedRunHash_pure {β : Type} (ω : Sec) (b : β) (st : DetState) :
    detachedRunHash ω (pure b) st = pure (b, st) := by simp [detachedRunHash]

theorem detachedRunHash_query {β : Type} (ω : Sec) (q : Query) (k : BitVec 256 → OracleComp HashSpec β)
    (st : DetState) :
    detachedRunHash ω ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec _) >>= k) st =
      detachedQuery ω st q >>= fun p => detachedRunHash ω (k p.1) p.2 := by simp [detachedRunHash]

theorem isSigned_hon {c : Core G97 Message GoodDigest} {m : Message} {x : G97} (h : IsSignedAt c m x) :
    (c.mst m).hon = some x := by
  obtain ⟨g, h | ⟨k, h⟩⟩ := h <;> rw [h] <;> rfl

theorem isSigned_touched {c : Core G97 Message GoodDigest} {m : Message} {x : G97} (h : IsSignedAt c m x) :
    c.mst m ≠ .untouched := by
  obtain ⟨g, h | ⟨k, h⟩⟩ := h <;> rw [h] <;> simp

theorem lock_sign (sgn : SignProg) (hS : SignComplete sgn) (E : Env) (pm : Message → BitVec 256)
    (T : G97 × Message → Option GoodDigest) (hdec : ∀ r m, decFam E.e (E.fib ((r, m), T (ofR r, m))) = T (ofR r, m))
    (st : DetState) (c : Core G97 Message GoodDigest) (hI : CInv E.e (r0Of pm) T st c) (msg : Message) :
    (signA E.e (nrm st) msg (esignLookup T msg (etouch (Pfam E.e) msg (r0Of pm) T c)).1).1 =
        (signStepDetFixed sgn (secOf E pm) (Hof E T) st msg).1 ∧
      (signA E.e (nrm st) msg (esignLookup T msg (etouch (Pfam E.e) msg (r0Of pm) T c)).1).2 =
        nrm (signStepDetFixed sgn (secOf E pm) (Hof E T) st msg).2 ∧
      CInv E.e (r0Of pm) T (signStepDetFixed sgn (secOf E pm) (Hof E T) st msg).2
        (esignLookup T msg (etouch (Pfam E.e) msg (r0Of pm) T c)).2 ∧
      otherCount (signStepDetFixed sgn (secOf E pm) (Hof E T) st msg).2 = otherCount st := by
  have ht := etouch_props (Pfam E.e) msg (r0Of pm) T c hI.tinv
  have hs := esignLookup_props ht.1 msg ht.2.1
  set c1 := etouch (Pfam E.e) msg (r0Of pm) T c with hc1
  set R0 := rOfAns (pm msg) with hR0
  have hT : ∀ r m, T (ofR r, m) = decFam (secOf E pm) (Hof E T (wireHMsg r m)) := by
    intro r m; unfold Hof; rw [mergeH_apply, hMsgFrame_wireHMsg]; exact (hdec r m).symm
  have hw := ewalk_prSearch (secOf E pm) (Hof E T) T hT msg M_FTS 0 (fun _ => none) (fun z h => absurd rfl h)
  set found := evalWithAnswerFn (Hof E T) (prSearch (secOf E pm) msg M_FTS 0) with hfound
  have hhon : (c1.mst msg).hon = found.map (fun p => lineG (ofR R0) p.1) := by
    rw [ht.1.hon msg ht.2.1]; exact hw.1
  have hd : signStepDetFixed sgn (secOf E pm) (Hof E T) st msg =
      signFromFound (secOf E pm)
        { st with honestH := queriedOn (Hof E T) (prSearch (secOf E pm) msg M_FTS 0) ++ st.honestH } msg found
        (found.bind (fun p => plantedSig (secOf E pm) msg p.1 p.2)) := by
    unfold signStepDetFixed; rw [hS]
  rw [hd]
  rw [hs.1, hhon]
  set X := queriedOn (Hof E T) (prSearch (secOf E pm) msg M_FTS 0) ++ st.honestH
  cases hf : found with
  | none =>
    simp only [Option.map_none, Option.bind_none]
    refine ⟨rfl, rfl, ?_, rfl⟩
    refine cinv_of hI hs.2.1 (ht.2.2.1.trans hs.2.2.1) (fun m x h => ?_) rfl rfl (fun e' he' => Or.inl he')
    rcases hs.2.2.2.1 m x h with h1 | ⟨_, h1⟩
    · exact ht.2.2.2 m x h1
    · rw [hhon, hf] at h1; cases h1
  | some p =>
    obtain ⟨j, gd⟩ := p
    have hTx : T (lineG (ofR R0) j, msg) = some gd := hw.2 j gd hf
    have hps := (prSearch_some (Hof E T) (secOf E pm) msg M_FTS 0 j gd hf).2.2.2.2
    obtain ⟨sig, hsig⟩ := Option.isSome_iff_exists.mp hps
    have hR : toR (lineG (ofR R0) j) = rAt R0 j := by rw [toR_lineG, toR_ofR]
    have hpsf : psf (plantedWots E.e) E.e.v (toR (lineG (ofR R0) j)) gd = some sig := by
      rw [hR, ← hsig, plantedSig_eq_psf]; rfl
    have hfd : signFromFound (secOf E pm) { st with honestH := X } msg (some (j, gd)) (some sig) =
        sff (plantedWots E.e) (toR (lineG (ofR R0) j)) { st with honestH := X } msg gd (some sig) := by
      rw [signFromFound_eq_sff, hR]; rfl
    simp only [Option.map_some, Option.bind_some, hTx, hsig]
    unfold signA
    dsimp only
    rw [hpsf, hfd]
    have hsome := sff_some hpsf st msg
    rw [show nrm st = { st with honestH := [] } from rfl,
      sff_honestH (plantedWots E.e) (toR (lineG (ofR R0) j)) st msg gd (some sig) [],
      sff_honestH (plantedWots E.e) (toR (lineG (ofR R0) j)) st msg gd (some sig) X]
    refine ⟨rfl, rfl, ⟨hs.2.1, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro y hy
      change y ∈ (sff (plantedWots E.e) (toR (lineG (ofR R0) j)) st msg gd (some sig)).2.sd at hy
      rw [hsome.2.1] at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (hs.2.2.2.2 (lineG (ofR R0) j) y (by rw [hs.1, hhon, hf]; simp [hTx])).2
      · exact (ht.2.2.1.trans hs.2.2.1).sd y (hI.sd y hy)
    · intro y hy
      change y ∈ (sff (plantedWots E.e) (toR (lineG (ofR R0) j)) st msg gd (some sig)).2.sd at hy
      rw [hsome.2.1] at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · have := plantedSig_isSome_eq (secOf E pm) msg j y
        rw [hps] at this; exact this.symm
      · exact hI.sdok y hy
    · intro m' x' h
      change (sff (plantedWots E.e) (toR (lineG (ofR R0) j)) st msg gd (some sig)).2.sigPt m' = _
      rw [hsome.2.2.1]
      have hx' : m' = msg → x' = lineG (ofR R0) j := by
        intro e; subst e
        rcases hs.2.2.2.1 m' x' h with h1 | ⟨_, h1⟩
        · have h2 := ht.2.2.2 m' x' h1
          have h3 := isSigned_hon h2
          rw [hI.tinv.hon m' (isSigned_touched h2), ← ht.1.hon m' ht.2.1, hhon, hf] at h3
          simp at h3; exact h3.symm
        · rw [hhon, hf] at h1; simp at h1; exact h1.symm
      by_cases e : m' = msg
      · subst e; rw [Function.update_self, hx' rfl]
      · rw [Function.update_of_ne e]
        rcases hs.2.2.2.1 m' x' h with h1 | ⟨h1, _⟩
        · exact hI.sig m' x' (ht.2.2.2 m' x' h1)
        · exact absurd h1 e
    · intro e' he' gd' hgd hacc
      change e' ∈ (sff (plantedWots E.e) (toR (lineG (ofR R0) j)) st msg gd (some sig)).2.tag3 at he'
      rw [hsome.2.2.2.1] at he'
      rcases hI.tag e' he' gd' hgd hacc with h1 | h1
      · exact Or.inl ((ht.2.2.1.trans hs.2.2.1).seen _ h1)
      · exact Or.inr ((ht.2.2.1.trans hs.2.2.1).signed _ _ h1)
    · exact otherCount_eq_of_seen hsome.2.2.2.2

theorem lock_interact (sgn : SignProg) (hS : SignComplete sgn) (E : Env) (pm : Message → BitVec 256)
    (T : G97 × Message → Option GoodDigest) (hdec : ∀ r m, decFam E.e (E.fib ((r, m), T (ofR r, m))) = T (ofR r, m))
    {α : Type} (p : OracleComp Spec α) :
    ∀ (i rem srem : ℕ) (st : DetState) (c : Core G97 Message GoodDigest) (r97 s97 : ℕ)
      (Kd : Option (α × ℕ) × DetState → ProbComp DetState)
      (Ka : Option (α × ℕ) × DetState → Adv G97 Message GoodDigest),
      CInv E.e (r0Of pm) T st c → rem ≤ r97 → srem ≤ s97 →
      (∀ res st1 c1 r1 s1, CInv E.e (r0Of pm) T st1 c1 → (∀ a ra, res = some (a, ra) → ra ≤ r1) →
        Good (Kd (res, st1)) (erun (Pfam E.e) (r0Of pm) T (Ka (res, nrm st1)) r1 s1 c1) (otherCount st1)) →
      Good (simulateQ (fixed (Hof E T)) (detachedInteract sgn (secOf E pm) (tapeRun E.tp p i) rem srem st) >>= Kd)
        (erun (Pfam E.e) (r0Of pm) T (Acomp E p i rem srem (nrm st) Ka) r97 s97 c) (otherCount st) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro i rem srem st c r97 s97 Kd Ka hI hr _ HK
    simp only [tapeRun_pure, detachedInteract_pure, simulateQ_pure, pure_bind, Acomp_pure]
    exact HK _ st c r97 s97 hI (fun a2 ra h => by cases h; exact hr)
  | query_bind q k ih =>
    intro i rem srem st c r97 s97 Kd Ka hI hr hsr HK
    rcases q with (n | hq) | msg
    · simp only [tapeRun_coin, Acomp_coin]
      exact ih _ (i + 1) rem srem st c r97 s97 Kd Ka hI hr hsr HK
    · simp only [tapeRun_hash, detachedInteract_query, Acomp_hash]
      by_cases h0 : rem = 0
      · simp only [h0, if_true, simulateQ_pure, pure_bind]
        exact HK none st c r97 s97 hI (fun a ra h => by cases h)
      · simp only [h0, if_false, simulateQ_bind, simulateQ_fixed_detachedQuery, pure_bind, bind_assoc]
        refine lock_hash E pm T hdec st c hI hq r97 s97 (by omega)
          (fun x => simulateQ (fixed (Hof E T))
            (detachedInteract sgn (secOf E pm) (tapeRun E.tp (k x.1) i) (rem - 1) srem x.2) >>= Kd)
          (fun y st1 => Acomp E (k y) i (rem - 1) srem st1 Ka) ?_
        intro c1 r1 hc1 hr1
        exact ih _ i (rem - 1) srem _ c1 r1 s97 Kd Ka hc1 (by omega) hsr HK
    · simp only [tapeRun_sign, detachedInteract_query, Acomp_sign]
      by_cases h0 : rem = 0 ∨ srem = 0
      · simp only [h0, if_true, simulateQ_pure, pure_bind]
        exact HK none st c r97 s97 hI (fun a ra h => by cases h)
      · simp only [h0, if_false, simulateQ_bind, simulateQ_fixed_signStepDet, pure_bind]
        obtain ⟨r1, rfl⟩ : ∃ r, r97 = r + 1 := ⟨r97 - 1, by omega⟩
        obtain ⟨s1, rfl⟩ : ∃ s, s97 = s + 1 := ⟨s97 - 1, by omega⟩
        simp only [erun]
        have hl := lock_sign sgn hS E pm T hdec st c hI msg
        rw [hl.1, hl.2.1]
        rw [← hl.2.2.2]
        exact ih _ i (rem - 1) (srem - 1) _ _ r1 s1 Kd Ka hl.2.2.1 (by omega) (by omega) HK

theorem lock_verify (E : Env) (pm : Message → BitVec 256) (T : G97 × Message → Option GoodDigest)
    (hdec : ∀ r m, decFam E.e (E.fib ((r, m), T (ofR r, m))) = T (ofR r, m)) {β : Type} (vp : OracleComp HashSpec β) :
    ∀ (b : ℕ) (st : DetState) (c : Core G97 Message GoodDigest) (r97 s97 : ℕ)
      (Kd : Option β × DetState → ProbComp DetState) (Ka : Option β × DetState → Adv G97 Message GoodDigest),
      CInv E.e (r0Of pm) T st c → b ≤ r97 →
      (∀ x st1 c1 r1, CInv E.e (r0Of pm) T st1 c1 →
        Good (Kd (x, st1)) (erun (Pfam E.e) (r0Of pm) T (Ka (x, nrm st1)) r1 s97 c1) (otherCount st1)) →
      Good (simulateQ (fixed (Hof E T)) (detachedRunHash (secOf E pm) (cut (fun _ => 1) vp b) st) >>= Kd)
        (erun (Pfam E.e) (r0Of pm) T (Ahash E (cut (fun _ => 1) vp b) (nrm st) Ka) r97 s97 c) (otherCount st) := by
  induction vp using OracleComp.inductionOn with
  | pure x =>
    intro b st c r97 s97 Kd Ka hI _ HK
    simp only [cut_pure, detachedRunHash_pure, simulateQ_pure, pure_bind, Ahash_pure]
    exact HK _ st c r97 hI
  | query_bind q k ih =>
    intro b st c r97 s97 Kd Ka hI hb HK
    rw [cut_query]
    by_cases h1 : (fun _ => 1 : Query → ℕ) q ≤ b
    · rw [if_pos h1]
      simp only [detachedRunHash_query, Ahash_query, simulateQ_bind, simulateQ_fixed_detachedQuery, pure_bind,
        bind_assoc]
      have h1' : 1 ≤ b := h1
      refine lock_hash E pm T hdec st c hI q r97 s97 (by omega)
        (fun x => simulateQ (fixed (Hof E T))
          (detachedRunHash (secOf E pm) (cut (fun _ => 1) (k x.1) (b - 1)) x.2) >>= Kd)
        (fun y st1 => Ahash E (cut (fun _ => 1) (k y) (b - 1)) st1 Ka) ?_
      intro c1 r1 hc1 hr1
      exact ih _ (b - 1) _ c1 r1 s97 Kd Ka hc1 (by omega) HK
    · rw [if_neg h1]
      simp only [detachedRunHash_pure, simulateQ_pure, pure_bind, Ahash_pure]
      exact HK _ st c r97 hI

theorem good_pure_final {e : Sec} {r0t : Message → G97} {T : G97 × Message → Option GoodDigest} {st : DetState}
    {c : Core G97 Message GoodDigest} (hI : CInv e r0t T st c) :
    Good (pure st) (c, 0) (otherCount st) := by
  intro s hs
  rw [support_pure, Set.mem_singleton_iff] at hs
  subst hs
  exact ⟨fun hb => final_bad_imp hI hb, rfl⟩

theorem cinv_init (e : Sec) (r0t : Message → G97) (T : G97 × Message → Option GoodDigest) :
    CInv e r0t T initDetState R97.emptyCore where
  tinv := tinv_empty _ _ _
  sd := fun y hy => by simp [initDetState] at hy
  sdok := fun y hy => by simp [initDetState] at hy
  sig := fun m x h => by obtain ⟨g, h | ⟨k, h⟩⟩ := h <;> simp [R97.emptyCore] at h
  tag := fun e1 he => by simp [initDetState] at he

/-- **The lock-step, whole game.** -/
theorem lock_final (sgn : SignProg) (hS : SignComplete sgn) (E : Env) (pm : Message → BitVec 256)
    (T : G97 × Message → Option GoodDigest) (hdec : ∀ r m, decFam E.e (E.fib ((r, m), T (ofR r, m))) = T (ofR r, m))
    (adv : Adversary bgs4Sizes) (Q : ℕ) :
    Good (simulateQ (fixed (Hof E T)) (detachedFinal sgn (secOf E pm) Q (advT E.tp adv)))
      (erun (Pfam E.e) (r0Of pm) T (Aof E adv Q) Q L2899 R97.emptyCore) 0 := by
  unfold detachedFinal Aof advT
  simp only [simulateQ_bind]
  have h0 : otherCount initDetState = 0 := rfl
  rw [← h0]
  refine lock_interact sgn hS E pm T hdec _ 0 Q (min Q LIFETIME) initDetState R97.emptyCore Q L2899 _ _
    (cinv_init E.e (r0Of pm) T) le_rfl (by unfold L2899; omega) ?_
  intro res st1 c1 r1 s1 hc hbud
  rcases res with _ | ⟨_ | forgery, remAfter⟩
  · exact good_pure_final hc
  · exact good_pure_final hc
  · dsimp only
    by_cases hlog : st1.log.Contains forgery.message forgery.signature
    · have hlog2 : (nrm st1).log.Contains forgery.message forgery.signature := hlog
      simp only [hlog, hlog2, if_true, simulateQ_pure]
      exact good_pure_final hc
    · have hlog2 : ¬ (nrm st1).log.Contains forgery.message forgery.signature := hlog
      simp only [hlog, hlog2, if_false, simulateQ_bind]
      refine lock_verify E pm T hdec _ remAfter st1 c1 r1 s1 _ _ hc (hbud _ _ rfl) ?_
      intro x st2 c2 r2 hc2
      exact good_pure_final hc2

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjH
