import ShrincsGolfCandidate.W3.Prob.Geometric

/-!
# Domain-Separation `AvoidsQuery` Lemmas & Lazy-RO Support/Replay Helpers

Proves:
* `evalWithAnswerFn_eq_of_support_extends`: every outcome produced under `simulateQ randomOracle`
  agrees with `evalWithAnswerFn` for ANY future extension of the final cache.
* `simulateQ_randomOracle_replay_fst`: if `Prod.fst <$> c = c'`, caching a run of `c` makes `c'`
  replay deterministically to the same `.1` on every cache extension.
* `hmsgGrindLoop_support_some`: if `hmsgGrindLoop` returns `some (ctr, dig)`, then
  `qHmsg rlo (rhcOf rhi ctr) msg` is cached with `some dig` and `cpAccept dig = true`.
* `AvoidsQuery` lemmas for every Wave 3 component (`hash*`, `wotsChain`, `wotsLeafGen`, `xmssTree`,
  `keygenCore`, `cpSign`, `cpVerify`, `hmsgGrind`, `wotsGrind`, `wotsVerify`, `xmssClimb`,
  `htLayerVerify`, `htVerify`), cleanly separating `TAG_HMSG`, `TAG_DIGESTC` (per layer & per
  `(layer, treeIdx, leafIdx)`), and all tree/PRF/chain tags.
-/

namespace ShrincsGolfCandidate.W3.Prob
open OracleComp OracleSpec ShrincsGolf OracleComp.EvalDist ShrincsGolfCandidate.W3.Spec

/-! ### 1. Lazy-RO support / replay helpers -/

/-- Generalization of `simulateQ_randomOracle_evalWithAnswerFn` to any future extension `σ₃` of the
post-cache `σ₂`. -/
theorem evalWithAnswerFn_eq_of_support_extends {α : Type} (c : OracleComp HashSpec α)
    {σ₁ σ₂ σ₃ : QueryCache HashSpec} {x : α}
    (hmem : (x, σ₂) ∈ support ((simulateQ HashSpec.randomOracle c).run σ₁))
    (hext : CacheExtends σ₂ σ₃) :
    evalWithAnswerFn (fun q => (σ₃ q).getD 0#256) c = x :=
  simulateQ_randomOracle_evalWithAnswerFn c σ₁ x σ₂ hmem (fun q => (σ₃ q).getD 0#256)
    fun q u hq => by rw [hext q u hq]; rfl

/-- If `Prod.fst <$> c = c'` as `OracleComp`, then after running `c` to `((x, y), σ₂)`,
running `c'` from any extension `σ'` of `σ₂` deterministically replays to `(x, σ')`. -/
theorem simulateQ_randomOracle_replay_fst {α β : Type}
    {c : OracleComp HashSpec (α × β)} {c' : OracleComp HashSpec α}
    (hfst : Prod.fst <$> c = c')
    {σ₁ σ₂ : QueryCache HashSpec} {x : α} {y : β}
    (hmem : ((x, y), σ₂) ∈ support ((simulateQ HashSpec.randomOracle c).run σ₁))
    {σ' : QueryCache HashSpec} (hext : CacheExtends σ₂ σ') :
    (simulateQ HashSpec.randomOracle c').run σ' = pure (x, σ') := by
  have hrep := simulateQ_randomOracle_replay c σ₁ (x, y) σ₂ hmem σ' hext
  rw [← hfst, simulateQ_map, StateT.run_map, hrep, map_pure]

/-- `AvoidsQuery` lifts directly to `Fresh` preservation. -/
theorem avoidsQuery_preserves_fresh {α : Type} {c : OracleComp HashSpec α}
    {inp : ℕ → Query} {T s : ℕ}
    (hav : ∀ k, k < T → AvoidsQuery (inp (s + k)) c)
    {σ σ' : QueryCache HashSpec} {x : α}
    (hfresh : Fresh inp T s σ)
    (hmem : (x, σ') ∈ support ((simulateQ HashSpec.randomOracle c).run σ)) :
    Fresh inp T s σ' := by
  intro k hk
  exact (hav k hk σ (x, σ') hmem).trans (hfresh k hk)

theorem avoidsQuery_ite {q : Query} {α : Type} (b : Prop) [Decidable b]
    {c₁ c₂ : OracleComp HashSpec α}
    (h₁ : b → AvoidsQuery q c₁) (h₂ : ¬b → AvoidsQuery q c₂) :
    AvoidsQuery q (if b then c₁ else c₂) := by
  split_ifs with h
  · exact h₁ h
  · exact h₂ h

theorem avoidsQuery_dite {q : Query} {α : Type} (b : Prop) [Decidable b]
    {c₁ : b → OracleComp HashSpec α} {c₂ : ¬b → OracleComp HashSpec α}
    (h₁ : ∀ h : b, AvoidsQuery q (c₁ h)) (h₂ : ∀ h : ¬b, AvoidsQuery q (c₂ h)) :
    AvoidsQuery q (if h : b then c₁ h else c₂ h) := by
  split_ifs with h
  · exact h₁ h
  · exact h₂ h

/-- If `hmsgGrindLoop` returns `some (ctr, dig)`, then `qHmsg rlo (rhcOf rhi ctr) msg` is cached
with `some dig` and `cpAccept dig = true`. -/
theorem hmsgGrindLoop_support_some (msg : Message) (rlo : Bytes 16) (rhi : BitVec 4) :
    ∀ (T c : ℕ) {σ σ' : QueryCache HashSpec} {powCtr : ℕ} {dig : BitVec 256} {trials : ℕ},
      ((some (powCtr, dig), trials), σ') ∈
          support ((simulateQ HashSpec.randomOracle (hmsgGrindLoop msg rlo rhi T c)).run σ) →
        σ' (qHmsg rlo (rhcOf rhi powCtr) msg) = some dig ∧ cpAccept dig = true
  | 0, c, σ, σ', powCtr, dig, trials, hmem => by
      simp only [hmsgGrindLoop, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq, reduceCtorEq, false_and] at hmem
  | T + 1, c, σ, σ', powCtr, dig, trials, hmem => by
      simp only [hmsgGrindLoop, hashHmsg] at hmem
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hmem
      cases hσ : σ (qHmsg rlo (rhcOf rhi c) msg) with
      | some d =>
          rw [QueryImpl.withCaching_run_some _ hσ, pure_bind] at hmem
          by_cases hgood : cpAccept d = true
          · simp only [hgood, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
              Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq] at hmem
            rcases hmem with ⟨⟨⟨rfl, rfl⟩, _⟩, rfl⟩
            exact ⟨hσ, hgood⟩
          · simp only [hgood, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
              support_bind, Set.mem_iUnion] at hmem
            obtain ⟨⟨⟨opt, t'⟩, σ₂⟩, hrec, hret⟩ := hmem
            simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
              Prod.mk.injEq] at hret
            rcases hret with ⟨⟨rfl, _⟩, rfl⟩
            exact hmsgGrindLoop_support_some msg rlo rhi T (c + 1) hrec
      | none =>
          rw [randomOracle.run_eq, hσ, bind_assoc] at hmem
          simp only [pure_bind, support_bind, Set.mem_iUnion] at hmem
          obtain ⟨d, _, hcont⟩ := hmem
          have hcached : (σ.cacheQuery (qHmsg rlo (rhcOf rhi c) msg) d)
              (qHmsg rlo (rhcOf rhi c) msg) = some d :=
            QueryCache.cacheQuery_self σ _ d
          by_cases hgood : cpAccept d = true
          · simp only [hgood, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
              Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq] at hcont
            rcases hcont with ⟨⟨⟨rfl, rfl⟩, _⟩, rfl⟩
            exact ⟨hcached, hgood⟩
          · simp only [hgood, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
              support_bind, Set.mem_iUnion] at hcont
            obtain ⟨⟨⟨opt, t'⟩, σ₂⟩, hrec, hret⟩ := hcont
            simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
              Prod.mk.injEq] at hret
            rcases hret with ⟨⟨rfl, _⟩, rfl⟩
            exact hmsgGrindLoop_support_some msg rlo rhi T (c + 1) hrec

/-! ### 2. Single-query tag avoidance lemmas -/

theorem avoidsQuery_hashR {q : Query} (sk : SecretKey) (msg : Message)
    (h : queryTag q ≠ TAG_R) : AvoidsQuery q (hashR sk msg) := by
  unfold hashR
  exact avoidsQuery_map _ (avoidsQuery_of_tag_ne (by rw [queryTag_qR]; exact h))

theorem avoidsQuery_hashHmsg {q : Query} (rlo : Bytes 16) (rhc : Bytes 4) (msg : Message)
    (h : queryTag q ≠ TAG_HMSG) : AvoidsQuery q (hashHmsg rlo rhc msg) := by
  unfold hashHmsg
  exact avoidsQuery_of_tag_ne (by rw [queryTag_qHmsg]; exact h)

theorem avoidsQuery_hashHmsg_of_ne {q : Query} (rlo : Bytes 16) (rhc : Bytes 4) (msg : Message)
    (h : q ≠ qHmsg rlo rhc msg) : AvoidsQuery q (hashHmsg rlo rhc msg) :=
  avoidsQuery_query h

theorem avoidsQuery_hashPrf2Wots {q : Query} (l : Fin 5) (tr lf pr : Nat) (sk : SecretKey)
    (h : queryTag q ≠ TAG_PRF2_WOTS) : AvoidsQuery q (hashPrf2Wots l tr lf pr sk) := by
  unfold hashPrf2Wots
  exact avoidsQuery_map _ (avoidsQuery_of_tag_ne (by rw [queryTag_qPrf2Wots]; exact h))

theorem avoidsQuery_hashChain {q : Query} (l : Fin 5) (tr lf ch st : Nat) (val : Bytes 16)
    (h : queryTag q ≠ TAG_CHAIN) : AvoidsQuery q (hashChain l tr lf ch st val) := by
  unfold hashChain
  exact avoidsQuery_map _ (avoidsQuery_of_tag_ne (by rw [queryTag_qChain]; exact h))

theorem avoidsQuery_hashWotsPk {q : Query} (l : Fin 5) (tr lf : Nat) (ends : Fin 20 → Bytes 16)
    (h : queryTag q ≠ TAG_WOTSPK) : AvoidsQuery q (hashWotsPk l tr lf ends) := by
  unfold hashWotsPk
  exact avoidsQuery_map _ (avoidsQuery_of_tag_ne (by rw [queryTag_qWotsPk]; exact h))

theorem avoidsQuery_hashXmssNode {q : Query} (l : Fin 5) (tr ht nd : Nat) (left right : Bytes 16)
    (h : queryTag q ≠ TAG_XMSS_NODE) : AvoidsQuery q (hashXmssNode l tr ht nd left right) := by
  unfold hashXmssNode
  exact avoidsQuery_map _ (avoidsQuery_of_tag_ne (by rw [queryTag_qXmssNode]; exact h))

theorem avoidsQuery_hashDigestC {q : Query} (l : Fin 5) (tr lf : Nat) (msgRoot : Bytes 16)
    (ctr : Bytes 3) (h : queryTag q ≠ TAG_DIGESTC) :
    AvoidsQuery q (hashDigestC l tr lf msgRoot ctr) := by
  unfold hashDigestC
  exact avoidsQuery_of_tag_ne (by rw [queryTag_qDigestC]; exact h)

theorem avoidsQuery_hashDigestC_of_ne {q : Query} (l : Fin 5) (tr lf : Nat) (msgRoot : Bytes 16)
    (ctr : Bytes 3)
    (h : q ≠ qDigestC (layerByte l) (addr48 tr) (addr16 lf) msgRoot ctr) :
    AvoidsQuery q (hashDigestC l tr lf msgRoot ctr) :=
  avoidsQuery_query h

theorem avoidsQuery_hashPrf2Cp {q : Query} (pos : BitVec 43) (pr : Nat) (sk : SecretKey)
    (h : queryTag q ≠ TAG_PRF2_CP) : AvoidsQuery q (hashPrf2Cp pos pr sk) := by
  unfold hashPrf2Cp
  exact avoidsQuery_map _ (avoidsQuery_of_tag_ne (by rw [queryTag_qPrf2Cp]; exact h))

theorem avoidsQuery_hashCpChain {q : Query} (pos : BitVec 43) (lf st : Nat) (x : Bytes 16)
    (h : queryTag q ≠ TAG_CP_CHAIN) : AvoidsQuery q (hashCpChain pos lf st x) := by
  unfold hashCpChain
  exact avoidsQuery_map _ (avoidsQuery_of_tag_ne (by rw [queryTag_qCpChain]; exact h))

theorem avoidsQuery_hashCpNode {q : Query} (pos : BitVec 43) (ht nd : Nat) (left right : Bytes 16)
    (h : queryTag q ≠ TAG_CP_NODE) : AvoidsQuery q (hashCpNode pos ht nd left right) := by
  unfold hashCpNode
  exact avoidsQuery_map _ (avoidsQuery_of_tag_ne (by rw [queryTag_qCpNode]; exact h))

def NotXmssTag (q : Query) : Prop :=
  queryTag q ≠ TAG_PRF2_WOTS ∧ queryTag q ≠ TAG_CHAIN ∧
    queryTag q ≠ TAG_WOTSPK ∧ queryTag q ≠ TAG_XMSS_NODE

theorem notXmssTag_of_hmsg {q : Query} (h : queryTag q = TAG_HMSG) : NotXmssTag q := by
  rw [NotXmssTag, h]; decide

theorem notXmssTag_of_digestC {q : Query} (h : queryTag q = TAG_DIGESTC) : NotXmssTag q := by
  rw [NotXmssTag, h]; decide

/-- Predicate characterizing tags not used by FORS (`{0x08..0x0B}`). -/
def NotCpTag (q : Query) : Prop :=
  queryTag q ≠ TAG_PRF2_CP ∧ queryTag q ≠ TAG_CP_CHAIN ∧ queryTag q ≠ TAG_CP_NODE

theorem notCpTag_of_hmsg {q : Query} (h : queryTag q = TAG_HMSG) : NotCpTag q := by
  rw [NotCpTag, h]; decide

theorem notCpTag_of_digestC {q : Query} (h : queryTag q = TAG_DIGESTC) : NotCpTag q := by
  rw [NotCpTag, h]; decide

theorem avoidsQuery_wotsChain {q : Query} (hq : queryTag q ≠ TAG_CHAIN)
    (l : Fin 5) (tr lf ch : Nat) :
    ∀ (st steps : Nat) (val : Bytes 16), AvoidsQuery q (wotsChain l tr lf ch st steps val)
  | _, 0, _ => avoidsQuery_pure q _
  | st, steps + 1, val =>
      avoidsQuery_bind (avoidsQuery_hashChain l tr lf ch st val hq) fun nxt =>
        avoidsQuery_wotsChain hq l tr lf ch (st + 1) steps nxt

theorem avoidsQuery_wotsChainHarvest {q : Query} (hq : queryTag q ≠ TAG_CHAIN)
    (l : Fin 5) (tr lf ch target : Nat) :
    ∀ (st steps : Nat) (val harvested : Bytes 16),
      AvoidsQuery q (wotsChainHarvest l tr lf ch target st steps val harvested)
  | _, 0, _, _ => avoidsQuery_pure q _
  | st, steps + 1, val, _ =>
      avoidsQuery_bind (avoidsQuery_hashChain l tr lf ch st val hq) fun nxt =>
        avoidsQuery_wotsChainHarvest hq l tr lf ch target (st + 1) steps nxt _

theorem avoidsQuery_wotsLeafPairs {q : Query} (hq : NotXmssTag q)
    (l : Fin 5) (tr lf : Nat) (sk : SecretKey) (hd : Option (Fin 20 → BitVec 6)) :
    ∀ (rem pairIdx : Nat) (ends sigs : Fin 20 → Bytes 16),
      AvoidsQuery q (wotsLeafPairs l tr lf sk hd rem pairIdx ends sigs)
  | 0, _, _, _ => avoidsQuery_pure q _
  | rem + 1, pairIdx, _, _ =>
      avoidsQuery_bind (avoidsQuery_hashPrf2Wots l tr lf pairIdx sk hq.1) fun _ =>
      avoidsQuery_bind (avoidsQuery_wotsChainHarvest hq.2.1 l tr lf (2 * pairIdx) _ 0 _ _ _) fun _ =>
      avoidsQuery_bind (avoidsQuery_wotsChainHarvest hq.2.1 l tr lf (2 * pairIdx + 1) _ 0 _ _ _) fun _ =>
        avoidsQuery_wotsLeafPairs hq l tr lf sk hd rem (pairIdx + 1) _ _

theorem avoidsQuery_wotsLeafGen {q : Query} (hq : NotXmssTag q)
    (l : Fin 5) (tr lf : Nat) (sk : SecretKey) (hd : Option (Fin 20 → BitVec 6)) :
    AvoidsQuery q (wotsLeafGen l tr lf sk hd) :=
  avoidsQuery_bind (avoidsQuery_wotsLeafPairs hq l tr lf sk hd _ 0 _ _) fun _ =>
  avoidsQuery_bind (avoidsQuery_hashWotsPk l tr lf _ hq.2.2.1) fun _ =>
    avoidsQuery_pure q _

theorem avoidsQuery_xmssTree {q : Query} (hq : NotXmssTag q)
    (l : Fin 5) (tr : Nat) (sk : SecretKey) (targetLeaf : Nat) (hd : Option (Fin 20 → BitVec 6)) :
    ∀ (h idx : Nat), AvoidsQuery q (xmssTree l tr sk targetLeaf hd h idx)
  | 0, idx =>
      avoidsQuery_bind (avoidsQuery_wotsLeafGen hq l tr idx sk _) fun _ =>
        avoidsQuery_pure q _
  | h + 1, idx =>
      avoidsQuery_bind (avoidsQuery_xmssTree hq l tr sk targetLeaf hd h idx) fun _ =>
      avoidsQuery_bind (avoidsQuery_xmssTree hq l tr sk targetLeaf hd h (idx + 2 ^ h)) fun _ =>
      avoidsQuery_bind (avoidsQuery_hashXmssNode l tr (h + 1) (idx / 2 ^ (h + 1)) _ _ hq.2.2.2) fun _ =>
        avoidsQuery_pure q _

theorem avoidsQuery_xmssTreeRoot {q : Query} (hq : NotXmssTag q)
    (l : Fin 5) (tr : Nat) (sk : SecretKey) (h idx : Nat) :
    AvoidsQuery q (xmssTreeRoot l tr sk h idx) := by
  rw [← xmssTree_fst_eq_root l tr sk 0 none h idx]
  exact avoidsQuery_map _ (avoidsQuery_xmssTree hq l tr sk 0 none h idx)

theorem avoidsQuery_keygenCore {q : Query} (hq : NotXmssTag q) (sk : SecretKey) :
    AvoidsQuery q (keygenCore sk) :=
  avoidsQuery_xmssTreeRoot hq (4 : Fin 5) 0 sk 8 0

theorem avoidsQuery_keygenTrace {q : Query} (hq : NotXmssTag q) (sk : SecretKey) :
    AvoidsQuery q (keygenTrace sk) :=
  avoidsQuery_bind (avoidsQuery_keygenCore hq sk) fun _ => avoidsQuery_pure q _

theorem avoidsQuery_cpLeaf {q : Query} (hq : NotCpTag q) (pos : BitVec 43) (g : Nat)
    (x0 : Bytes 16) : AvoidsQuery q (cpLeaf pos g x0) :=
  avoidsQuery_bind (avoidsQuery_hashCpChain pos g 0 _ hq.2.1) fun _ =>
  avoidsQuery_bind (avoidsQuery_hashCpChain pos g 1 _ hq.2.1) fun _ =>
    avoidsQuery_pure q _

theorem avoidsQuery_cpTree {q : Query} (hq : NotCpTag q) (pos : BitVec 43) (sk : SecretKey) :
    ∀ (t sp : Nat), AvoidsQuery q (cpTree pos sk t sp)
  | 0, sp =>
      avoidsQuery_bind (avoidsQuery_hashPrf2Cp pos sp sk hq.1) fun _ =>
      avoidsQuery_bind (avoidsQuery_cpLeaf hq pos (2 * sp) _) fun _ =>
      avoidsQuery_bind (avoidsQuery_cpLeaf hq pos (2 * sp + 1) _) fun _ =>
      avoidsQuery_bind (avoidsQuery_hashCpNode pos 1 sp _ _ hq.2.2) fun _ =>
        avoidsQuery_pure q _
  | t + 1, sp =>
      avoidsQuery_bind (avoidsQuery_cpTree hq pos sk t sp) fun _ =>
      avoidsQuery_bind (avoidsQuery_cpTree hq pos sk t (sp + 2 ^ t)) fun _ =>
      avoidsQuery_bind (avoidsQuery_hashCpNode pos (t + 2) (sp / 2 ^ (t + 1)) _ _ hq.2.2) fun _ =>
        avoidsQuery_pure q _

theorem avoidsQuery_cpSign {q : Query} (hq : NotCpTag q) (pos : BitVec 43) (sorted : List Nat)
    (sk : SecretKey) : AvoidsQuery q (cpSign pos sorted sk) :=
  avoidsQuery_bind (avoidsQuery_cpTree hq pos sk _ 0) fun _ => avoidsQuery_pure q _

theorem avoidsQuery_cpChain {q : Query} (hq : queryTag q ≠ TAG_CP_CHAIN) (pos : BitVec 43)
    (g : Nat) : ∀ (start steps : Nat) (x : Bytes 16), AvoidsQuery q (cpChain pos g start steps x)
  | _, 0, _ => avoidsQuery_pure q _
  | start, steps + 1, x =>
      avoidsQuery_bind (avoidsQuery_hashCpChain pos g start x hq) fun _ =>
        avoidsQuery_cpChain hq pos g (start + 1) steps _

theorem avoidsQuery_cpLeavesV {q : Query} (hq : queryTag q ≠ TAG_CP_CHAIN) (pos : BitVec 43)
    (chain : Fin 9 → Bytes 16) :
    ∀ (sorted : List Nat) (j : Nat), AvoidsQuery q (cpLeavesV pos chain sorted j)
  | [], _ => avoidsQuery_pure q _
  | _ :: rest, j =>
      avoidsQuery_bind (avoidsQuery_cpChain hq pos _ _ _ _) fun _ =>
      avoidsQuery_bind (avoidsQuery_cpLeavesV hq pos chain rest (j + 1)) fun _ =>
        avoidsQuery_pure q _

theorem avoidsQuery_octLevel {q : Query} (hq : queryTag q ≠ TAG_CP_NODE) (pos : BitVec 43)
    (l : Nat) : ∀ (nodes : List (Nat × Bytes 16)) (auth : List (Bytes 16)),
      AvoidsQuery q (octLevel pos l nodes auth)
  | [], auth => by rw [octLevel]; exact avoidsQuery_pure q _
  | [(x, v)], auth => by
      rw [octLevel]
      dsimp only
      split_ifs
      · exact avoidsQuery_bind (avoidsQuery_hashCpNode pos _ _ _ _ hq) fun _ => avoidsQuery_pure q _
      · exact avoidsQuery_bind (avoidsQuery_hashCpNode pos _ _ _ _ hq) fun _ => avoidsQuery_pure q _
  | (x, v) :: (y, w) :: rest, auth => by
      rw [octLevel]
      dsimp only
      split_ifs
      · exact avoidsQuery_bind (avoidsQuery_hashCpNode pos _ _ _ _ hq) fun _ =>
          avoidsQuery_bind (avoidsQuery_octLevel hq pos l rest auth) fun _ => avoidsQuery_pure q _
      · exact avoidsQuery_bind (avoidsQuery_hashCpNode pos _ _ _ _ hq) fun _ =>
          avoidsQuery_bind (avoidsQuery_octLevel hq pos l ((y, w) :: rest) auth.tail) fun _ =>
            avoidsQuery_pure q _
      · exact avoidsQuery_bind (avoidsQuery_hashCpNode pos _ _ _ _ hq) fun _ =>
          avoidsQuery_bind (avoidsQuery_octLevel hq pos l ((y, w) :: rest) auth.tail) fun _ =>
            avoidsQuery_pure q _
termination_by nodes _ => nodes.length

theorem avoidsQuery_octClimb {q : Query} (hq : queryTag q ≠ TAG_CP_NODE) (pos : BitVec 43) :
    ∀ (rem l : Nat) (nodes : List (Nat × Bytes 16)) (auth : List (Bytes 16)),
      AvoidsQuery q (octClimb pos rem l nodes auth)
  | 0, _, _, _ => avoidsQuery_pure q _
  | rem + 1, l, nodes, auth =>
      avoidsQuery_bind (avoidsQuery_octLevel hq pos l nodes auth) fun _ =>
        avoidsQuery_octClimb hq pos rem (l + 1) _ _

theorem avoidsQuery_cpVerify {q : Query} (hq : NotCpTag q) (pos : BitVec 43) (sorted : List Nat)
    (sig : CpSig) : AvoidsQuery q (cpVerify pos sorted sig) :=
  avoidsQuery_bind (avoidsQuery_cpLeavesV hq.2.1 pos sig.chain sorted 0) fun _ =>
  avoidsQuery_bind (avoidsQuery_octClimb hq.2.2 pos _ 0 _ _) fun _ => avoidsQuery_pure q _

theorem avoidsQuery_hmsgGrindLoop {q : Query} (msg : Message) (rlo : Bytes 16) (rhi : BitVec 4)
    (hq : ∀ c : Bytes 4, q ≠ qHmsg rlo c msg) :
    ∀ (T c : ℕ), AvoidsQuery q (hmsgGrindLoop msg rlo rhi T c)
  | 0, _ => avoidsQuery_pure q _
  | T + 1, c =>
      avoidsQuery_bind (avoidsQuery_hashHmsg_of_ne rlo (rhcOf rhi c) msg (hq _)) fun d =>
        avoidsQuery_ite (cpAccept d = true)
          (fun _ => avoidsQuery_pure q _)
          (fun _ => avoidsQuery_bind (avoidsQuery_hmsgGrindLoop msg rlo rhi hq T (c + 1)) fun _ =>
            avoidsQuery_pure q _)

theorem avoidsQuery_hmsgGrind {q : Query} (msg : Message) (rlo : Bytes 16) (rhi : BitVec 4)
    (hq : ∀ c : Bytes 4, q ≠ qHmsg rlo c msg) :
    AvoidsQuery q (hmsgGrind msg rlo rhi) :=
  avoidsQuery_hmsgGrindLoop msg rlo rhi hq T_CPORS 0

theorem avoidsQuery_hmsgGrind_of_tag {q : Query} (msg : Message) (rlo : Bytes 16) (rhi : BitVec 4)
    (h : queryTag q ≠ TAG_HMSG) : AvoidsQuery q (hmsgGrind msg rlo rhi) :=
  avoidsQuery_hmsgGrind msg rlo rhi fun _ => query_ne_of_tag_ne (by rw [queryTag_qHmsg]; exact h)

theorem avoidsQuery_hmsgGrind_of_msg_ne {rlo' : Bytes 16} {c' : Bytes 4} {msg' msg : Message}
    {rlo : Bytes 16} {rhi : BitVec 4}
    (hne : msg' ≠ msg) : AvoidsQuery (qHmsg rlo' c' msg') (hmsgGrind msg rlo rhi) :=
  avoidsQuery_hmsgGrind msg rlo rhi fun _ heq => hne (qHmsg_inj.mp heq).2.2

theorem avoidsQuery_wotsGrindLoop {q : Query} (l : Fin 5) (tr lf : Nat) (msgRoot : Bytes 16)
    (hq : ∀ c : Bytes 3, q ≠ qDigestC (layerByte l) (addr48 tr) (addr16 lf) msgRoot c) :
    ∀ (T c : ℕ), AvoidsQuery q (wotsGrindLoop l tr lf msgRoot T c)
  | 0, _ => avoidsQuery_pure q _
  | T + 1, c =>
      avoidsQuery_bind
        (avoidsQuery_hashDigestC_of_ne l tr lf msgRoot (BitVec.ofNat 24 c) (hq _)) fun d =>
        avoidsQuery_ite (wotsDigestGood d = true)
          (fun _ => avoidsQuery_pure q _)
          (fun _ => avoidsQuery_bind (avoidsQuery_wotsGrindLoop l tr lf msgRoot hq T (c + 1))
            fun _ => avoidsQuery_pure q _)

theorem avoidsQuery_wotsGrind {q : Query} (l : Fin 5) (tr lf : Nat) (msgRoot : Bytes 16)
    (hq : ∀ c : Bytes 3, q ≠ qDigestC (layerByte l) (addr48 tr) (addr16 lf) msgRoot c) :
    AvoidsQuery q (wotsGrind l tr lf msgRoot) :=
  avoidsQuery_wotsGrindLoop l tr lf msgRoot hq T_WOTS 0

theorem avoidsQuery_wotsGrind_of_tag {q : Query} (l : Fin 5) (tr lf : Nat) (msgRoot : Bytes 16)
    (h : queryTag q ≠ TAG_DIGESTC) : AvoidsQuery q (wotsGrind l tr lf msgRoot) :=
  avoidsQuery_wotsGrind l tr lf msgRoot fun _ =>
    query_ne_of_tag_ne (by rw [queryTag_qDigestC]; exact h)

theorem avoidsQuery_wotsGrind_of_layer_ne {l' l : Fin 5} (hne : l' ≠ l)
    (tr' : BitVec 48) (lf' : BitVec 16) (mr' : Bytes 16) (c' : Bytes 3)
    (tr lf : Nat) (msgRoot : Bytes 16) :
    AvoidsQuery (qDigestC (layerByte l') tr' lf' mr' c') (wotsGrind l tr lf msgRoot) :=
  avoidsQuery_wotsGrind l tr lf msgRoot fun _ heq =>
    hne (layerByte_inj (qDigestC_inj.mp heq).1)

theorem avoidsQuery_wotsVerifyOneChain {q : Query} (hq : queryTag q ≠ TAG_CHAIN)
    (l : Fin 5) (tr lf idx : Nat) (dig : BitVec 256) (sig : Fin 20 → Bytes 16) :
    AvoidsQuery q (wotsVerifyOneChain l tr lf idx dig sig) := by
  unfold wotsVerifyOneChain
  exact avoidsQuery_dite (idx < 20)
    (fun h => avoidsQuery_wotsChain hq l tr lf idx _ _ _)
    (fun _ => avoidsQuery_pure q _)

theorem avoidsQuery_wotsVerifyChains {q : Query} (hq : queryTag q ≠ TAG_CHAIN)
    (l : Fin 5) (tr lf : Nat) (dig : BitVec 256) (sig : Fin 20 → Bytes 16) :
    ∀ (rem idx : Nat) (acc : Fin 20 → Bytes 16),
      AvoidsQuery q (wotsVerifyChains l tr lf dig sig rem idx acc)
  | 0, _, _ => avoidsQuery_pure q _
  | rem + 1, idx, _ =>
      avoidsQuery_bind (avoidsQuery_wotsVerifyOneChain hq l tr lf idx dig sig) fun _ =>
        avoidsQuery_wotsVerifyChains hq l tr lf dig sig rem (idx + 1) _

theorem avoidsQuery_wotsVerify {q : Query} (hq : NotXmssTag q)
    (l : Fin 5) (tr lf : Nat) (msgRoot : Bytes 16) (wotsCtr : Bytes 3)
    (wotsSig : Fin 20 → Bytes 16)
    (hdig : q ≠ qDigestC (layerByte l) (addr48 tr) (addr16 lf) msgRoot wotsCtr) :
    AvoidsQuery q (wotsVerify l tr lf msgRoot wotsCtr wotsSig) := by
  unfold wotsVerify
  refine avoidsQuery_bind (avoidsQuery_hashDigestC_of_ne l tr lf msgRoot wotsCtr hdig) fun d => ?_
  exact avoidsQuery_ite ((!wotsDigestGood d) = true)
    (fun _ => avoidsQuery_pure q _)
    (fun _ =>
      avoidsQuery_bind (avoidsQuery_wotsVerifyChains hq.2.1 l tr lf d wotsSig _ 0 _) fun _ =>
      avoidsQuery_bind (avoidsQuery_hashWotsPk l tr lf _ hq.2.2.1) fun _ =>
        avoidsQuery_pure q _)

theorem avoidsQuery_xmssClimbAux {q : Query} (hq : queryTag q ≠ TAG_XMSS_NODE)
    (l : Fin 5) (tr : Nat) :
    ∀ (rem height idx : Nat) (node : Bytes 16) (auth : Fin rem → Bytes 16),
      AvoidsQuery q (xmssClimbAux l tr rem height idx node auth)
  | 0, _, _, _, _ => avoidsQuery_pure q _
  | rem + 1, height, idx, node, auth => by
      unfold xmssClimbAux
      dsimp only
      split_ifs
      · exact avoidsQuery_bind (avoidsQuery_hashXmssNode l tr height (idx / 2) _ _ hq) fun parent =>
          avoidsQuery_xmssClimbAux hq l tr rem (height + 1) (idx / 2) parent _
      · exact avoidsQuery_bind (avoidsQuery_hashXmssNode l tr height (idx / 2) _ _ hq) fun parent =>
          avoidsQuery_xmssClimbAux hq l tr rem (height + 1) (idx / 2) parent _

theorem avoidsQuery_xmssClimb {q : Query} (hq : queryTag q ≠ TAG_XMSS_NODE)
    (l : Fin 5) (tr h lf : Nat) (leaf : Bytes 16) (auth : Fin h → Bytes 16) :
    AvoidsQuery q (xmssClimb l tr h lf leaf auth) :=
  avoidsQuery_xmssClimbAux hq l tr h 1 lf leaf auth

theorem avoidsQuery_htLayerVerify {q : Query} (hq : NotXmssTag q)
    (l : Fin 5) (hp tr lf : Nat) (msgRoot : Bytes 16) (lsig : LayerSig hp)
    (hdig : q ≠ qDigestC (layerByte l) (addr48 tr) (addr16 lf) msgRoot lsig.wotsCtr) :
    AvoidsQuery q (htLayerVerify l hp tr lf msgRoot lsig) := by
  unfold htLayerVerify
  refine avoidsQuery_bind
    (avoidsQuery_wotsVerify hq l tr lf msgRoot lsig.wotsCtr lsig.wotsSig hdig) fun r => ?_
  rcases r with ⟨pkOpt, wcomp⟩
  cases pkOpt with
  | none => exact avoidsQuery_pure q _
  | some pk =>
      exact avoidsQuery_bind (avoidsQuery_xmssClimb hq.2.2.2 l tr hp lf pk lsig.xmssAuth)
        fun _ => avoidsQuery_pure q _

theorem avoidsQuery_htVerify {q : Query} (hq : NotXmssTag q)
    (pos : BitVec 43) (forsRoot : Bytes 16) (ht : HtSig)
    (hdig : ∀ (l : Fin 5) (mr : Bytes 16) (c : Bytes 3),
      q ≠ qDigestC (layerByte l) (addr48 (layerTreeIdx pos l))
        (addr16 (layerLeafIdx pos l)) mr c) :
    AvoidsQuery q (htVerify pos forsRoot ht) := by
  unfold htVerify
  refine avoidsQuery_bind (avoidsQuery_htLayerVerify hq 0 9 _ _ _ _ (hdig 0 _ _)) fun r0 => ?_
  rcases r0 with ⟨o0, c0⟩
  cases o0 with
  | none => exact avoidsQuery_pure q _
  | some root0 =>
    refine avoidsQuery_bind (avoidsQuery_htLayerVerify hq 1 9 _ _ _ _ (hdig 1 _ _)) fun r1 => ?_
    rcases r1 with ⟨o1, c1⟩
    cases o1 with
    | none => exact avoidsQuery_pure q _
    | some root1 =>
      refine avoidsQuery_bind (avoidsQuery_htLayerVerify hq 2 9 _ _ _ _ (hdig 2 _ _)) fun r2 => ?_
      rcases r2 with ⟨o2, c2⟩
      cases o2 with
      | none => exact avoidsQuery_pure q _
      | some root2 =>
        refine avoidsQuery_bind (avoidsQuery_htLayerVerify hq 3 8 _ _ _ _ (hdig 3 _ _)) fun r3 => ?_
        rcases r3 with ⟨o3, c3⟩
        cases o3 with
        | none => exact avoidsQuery_pure q _
        | some root3 =>
          refine avoidsQuery_bind (avoidsQuery_htLayerVerify hq 4 8 _ _ _ _ (hdig 4 _ _)) fun r4 => ?_
          rcases r4 with ⟨o4, c4⟩
          cases o4 with
          | none => exact avoidsQuery_pure q _
          | some _ => exact avoidsQuery_pure q _

end ShrincsGolfCandidate.W3.Prob
