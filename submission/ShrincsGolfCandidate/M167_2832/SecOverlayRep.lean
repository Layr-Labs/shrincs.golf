import ShrincsGolfCandidate.M167_2832.SecOverlay

/-!
# `M167_2832` Planting Linked Calls (`SecOverlayRep.lean`)

`patchAll` writes the value `c k` of every key `k ∈ L` at the query `loc c k`. When no location still to be
written depends on the value drawn first, the writes are absorbed by a uniform table (`peel_patchAll`).
`callLoc` instantiates this with all calls of the circuit sites, middle answers `mv` included.
-/

namespace ShrincsGolfCandidate.M167_2832.SecOverlay

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.Budgets (tableDraw extend)
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000

/-! ### 1. `sampleFn` on permuted lists and on sum types -/

theorem sampleFn_perm {α β : Type} [DecidableEq α] {L L' : List α} (h : L.Perm L') (hnd : L.Nodup)
    (dflt : β) (m : ProbComp β) : 𝒮[sampleFn L dflt m] = 𝒮[sampleFn L' dflt m] := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    simp only [sampleFn]
    exact evalSPMF_bind_congr' _ fun v => evalSPMF_bind_left (ih (List.nodup_cons.mp hnd).2) _
  | swap a b l =>
    have hab : b ≠ a := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    simp only [sampleFn, bind_assoc, pure_bind]
    rw [evalSPMF_bind_bind_swap]
    refine evalSPMF_bind_congr' _ fun va => evalSPMF_bind_congr' _ fun vb => evalSPMF_bind_congr' _ fun f => ?_
    rw [Function.update_comm hab]
  | trans h1 _ ih1 ih2 => exact (ih1 hnd).trans (ih2 (h1.nodup_iff.mp hnd))

theorem sampleFn_inr {α β γ δ : Type} [DecidableEq α] [DecidableEq β] (M : List β) (dflt : γ)
    (m : ProbComp γ) (k : (α ⊕ β → γ) → ProbComp δ) :
    sampleFn (M.map Sum.inr) dflt m >>= k =
      sampleFn M dflt m >>= fun mv => k (Sum.elim (fun _ => dflt) mv) := by
  induction M generalizing k with
  | nil =>
    simp only [List.map_nil, sampleFn, pure_bind]
    congr 1; funext x; cases x <;> rfl
  | cons b rest ih =>
    simp only [List.map_cons, sampleFn, bind_assoc, pure_bind]
    congr 1; funext v
    rw [ih]; congr 1; funext f; congr 1
    exact Sum.update_elim_inr

/-- Independent draws on `L` and on `M` are one draw on the disjoint union. -/
theorem sampleFn_sum {α β γ δ : Type} [DecidableEq α] [DecidableEq β] (L : List α) (M : List β) (dflt : γ)
    (m : ProbComp γ) (k : (α ⊕ β → γ) → ProbComp δ) :
    sampleFn (L.map Sum.inl ++ M.map Sum.inr) dflt m >>= k =
      sampleFn L dflt m >>= fun av => sampleFn M dflt m >>= fun mv => k (Sum.elim av mv) := by
  induction L generalizing k with
  | nil => simp only [List.map_nil, List.nil_append, sampleFn, pure_bind]; exact sampleFn_inr M dflt m k
  | cons a rest ih =>
    simp only [List.map_cons, List.cons_append, sampleFn, bind_assoc, pure_bind]
    congr 1; funext v
    rw [ih]; congr 1; funext f; congr 1; funext mv; congr 1
    exact Sum.update_elim_inl

/-! ### 2. Writing values at value-dependent locations -/

section Patch
variable {K : Type} [DecidableEq K]

def patchAll (D : Finset Query) (loc : (K → BitVec 256) → K → Query) (c : K → BitVec 256) :
    List K → (D → BitVec 256) → D → BitVec 256
  | [], g => g
  | k :: rest, g =>
      if hq : loc c k ∈ D then Function.update (patchAll D loc c rest g) ⟨loc c k, hq⟩ (c k)
      else patchAll D loc c rest g

theorem patchAll_cons_of_ne (D : Finset Query) (loc : (K → BitVec 256) → K → Query) (c : K → BitVec 256)
    (k : K) (rest : List K) (g : D → BitVec 256) (q : D) (h : loc c k ≠ q.val) :
    patchAll D loc c (k :: rest) g q = patchAll D loc c rest g q := by
  rw [patchAll]
  split_ifs with hq
  · exact Function.update_of_ne (fun he => h (congrArg Subtype.val he).symm) _ _
  · rfl

theorem patchAll_of_not (D : Finset Query) (loc : (K → BitVec 256) → K → Query) (c : K → BitVec 256)
    (L : List K) (g : D → BitVec 256) (q : D) (h : ∀ k ∈ L, loc c k ≠ q.val) :
    patchAll D loc c L g q = g q := by
  induction L with
  | nil => rfl
  | cons k rest ih =>
    rw [patchAll_cons_of_ne _ _ _ _ _ _ _ (h k List.mem_cons_self)]
    exact ih fun k' hk' => h k' (List.mem_cons_of_mem _ hk')

theorem patchAll_of_mem (D : Finset Query) (loc : (K → BitVec 256) → K → Query) (c : K → BitVec 256)
    (L : List K) (hinj : ∀ k ∈ L, ∀ k' ∈ L, loc c k = loc c k' → k = k')
    (g : D → BitVec 256) (q : D) (k : K) (hk : k ∈ L) (h : loc c k = q.val) :
    patchAll D loc c L g q = c k := by
  induction L with
  | nil => cases hk
  | cons k0 rest ih =>
    by_cases h0 : loc c k0 = q.val
    · obtain rfl := hinj k0 List.mem_cons_self k hk (h0.trans h.symm)
      have hq : loc c k0 ∈ D := h0 ▸ q.property
      obtain rfl : q = ⟨loc c k0, hq⟩ := Subtype.ext h0.symm
      rw [patchAll, dif_pos hq, Function.update_self]
    · rw [patchAll_cons_of_ne _ _ _ _ _ _ _ h0]
      refine ih (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) ?_
      rcases List.mem_cons.mp hk with rfl | hr
      · exact absurd h h0
      · exact hr

theorem patchAll_congr_at (D : Finset Query) (loc : (K → BitVec 256) → K → Query) (c : K → BitVec 256)
    (L : List K) {g g' : D → BitVec 256} {q : D} (h : g q = g' q) :
    patchAll D loc c L g q = patchAll D loc c L g' q := by
  induction L with
  | nil => exact h
  | cons k rest ih =>
    rw [patchAll, patchAll]
    split_ifs with hq
    · by_cases he : q = ⟨loc c k, hq⟩
      · rw [he, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne he, Function.update_of_ne he, ih]
    · exact ih

theorem patchAll_update_val (D : Finset Query) (loc : (K → BitVec 256) → K → Query) (c : K → BitVec 256)
    (k : K) (v : BitVec 256) (L : List K) (hk : k ∉ L)
    (hind : ∀ k' ∈ L, loc (Function.update c k v) k' = loc c k') (g : D → BitVec 256) :
    patchAll D loc (Function.update c k v) L g = patchAll D loc c L g := by
  induction L with
  | nil => rfl
  | cons k0 rest ih =>
    have hne : k0 ≠ k := fun h => hk (h ▸ List.mem_cons_self)
    rw [patchAll, patchAll, ih (fun h => hk (List.mem_cons_of_mem _ h))
      (fun k' hk' => hind k' (List.mem_cons_of_mem _ hk'))]
    simp only [hind k0 List.mem_cons_self, Function.update_of_ne hne]

/-- **Peeling**: if each location in the list is independent of the value at every earlier key and at its own
key, and locations are distinct, then planting uniform values in a uniform table gives a uniform table. -/
theorem peel_patchAll {α : Type} (D : Finset Query) (loc : (K → BitVec 256) → K → Query)
    (L : List K) (hnd : L.Nodup) (hinj : ∀ c, ∀ k ∈ L, ∀ k' ∈ L, loc c k = loc c k' → k = k')
    (hself : ∀ k ∈ L, ∀ c v, loc (Function.update c k v) k = loc c k)
    (hpw : L.Pairwise fun k k' => ∀ c v, loc (Function.update c k v) k' = loc c k')
    (F : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFn L 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c =>
      tableDraw D >>= fun g => F (patchAll D loc c L g)] = 𝒮[tableDraw D >>= F] := by
  induction L generalizing F with
  | nil => simp [sampleFn, patchAll]
  | cons k rest ih =>
    obtain ⟨hk, hndR⟩ := List.nodup_cons.mp hnd
    obtain ⟨hkR, hpwR⟩ := List.pairwise_cons.mp hpw
    have hrest : ∀ (v : BitVec 256) (c : K → BitVec 256) (g : D → BitVec 256),
        patchAll D loc (Function.update c k v) (k :: rest) g =
          if hq : loc c k ∈ D then Function.update (patchAll D loc c rest g) ⟨loc c k, hq⟩ v
          else patchAll D loc c rest g := by
      intro v c g
      rw [patchAll, patchAll_update_val D loc c k v rest hk (fun k' hk' => hkR k' hk' c v)]
      simp only [hself k List.mem_cons_self c v, Function.update_self]
    simp only [sampleFn, bind_assoc, pure_bind]
    simp_rw [hrest]
    rw [evalSPMF_bind_bind_swap]
    have hinner : ∀ c : K → BitVec 256,
        𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v => tableDraw D >>= fun g =>
          F (if hq : loc c k ∈ D then Function.update (patchAll D loc c rest g) ⟨loc c k, hq⟩ v
            else patchAll D loc c rest g)] =
        𝒮[tableDraw D >>= fun g => F (patchAll D loc c rest g)] := by
      intro c
      by_cases hq : loc c k ∈ D
      · simp only [hq, ↓reduceDIte]
        have hcomm : ∀ (v : BitVec 256) (g : D → BitVec 256),
            Function.update (patchAll D loc c rest g) ⟨loc c k, hq⟩ v =
              patchAll D loc c rest (Function.update g ⟨loc c k, hq⟩ v) := by
          intro v g; funext q
          by_cases he : q = ⟨loc c k, hq⟩
          · subst he
            rw [Function.update_self, patchAll_of_not, Function.update_self]
            intro k' hk' h
            exact hk (hinj c k' (List.mem_cons_of_mem _ hk') k List.mem_cons_self h ▸ hk')
          · rw [Function.update_of_ne he]
            exact patchAll_congr_at D loc c rest (Function.update_of_ne he v g).symm
        simp_rw [hcomm]
        exact tableDraw_update_absorb D (loc c k) hq (fun g => F (patchAll D loc c rest g))
      · simp only [hq, ↓reduceDIte]
        rw [evalSPMF_bind_const_of_probFailure_zero ($ᵗ BitVec 256) (by simp)]
    rw [evalSPMF_bind_congr' _ hinner]
    exact ih hndR (fun c a ha b hb => hinj c a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (fun a ha => hself a (List.mem_cons_of_mem _ ha)) hpwR F

end Patch

/-! ### 3. The calls of the circuit sites -/

/-- Keys of planted answers: `inl s` is the last answer `av s`, `inr (s, i)` the middle answer `mv (s, i)`. -/
abbrev CallKey := Site ⊕ (Site × Nat)

/-- Query of call `i` of site `s`; its planted answer is `callAns v s i`. -/
def callLoc (v : CircuitVals) (s : Site) : Nat → Query
  | 0 => canonicalQuery v s
  | i + 1 => siteRepQuery s i (callAns v s i)

def keySite : CallKey → Site
  | .inl s => s
  | .inr p => p.1

def keyIdx : CallKey → Nat
  | .inl s => siteExtra s
  | .inr p => p.2

def valsOf (sv : Seed → BitVec 128) (c : CallKey → BitVec 256) : CircuitVals :=
  ⟨sv, fun s => c (.inl s), fun p => c (.inr p)⟩

def keyLoc (sv : Seed → BitVec 128) (c : CallKey → BitVec 256) (k : CallKey) : Query :=
  callLoc (valsOf sv c) (keySite k) (keyIdx k)

/-- Valid keys: a middle index is below `siteExtra`. -/
def KeyOk : CallKey → Prop
  | .inl _ => True
  | .inr p => p.2 < siteExtra p.1

def keyRank (k : CallKey) : Nat := labelDepth (.inr (keySite k)) * (REP_MAX + 1) + keyIdx k

theorem keyIdx_le {k : CallKey} (h : KeyOk k) : keyIdx k ≤ siteExtra (keySite k) := by
  cases k with
  | inl s => exact le_rfl
  | inr p => exact Nat.le_of_lt h

theorem key_ext {k k' : CallKey} (h : KeyOk k) (h' : KeyOk k') (hs : keySite k = keySite k')
    (hi : keyIdx k = keyIdx k') : k = k' := by
  rcases k with s | ⟨s, i⟩ <;> rcases k' with t | ⟨t, j⟩ <;> simp only [keySite, keyIdx, KeyOk] at * <;>
    subst hs
  · rfl
  · omega
  · omega
  · rw [hi]

theorem callAns_key (sv : Seed → BitVec 128) (c : CallKey → BitVec 256) {k : CallKey} (h : KeyOk k) :
    callAns (valsOf sv c) (keySite k) (keyIdx k) = c k := by
  cases k with
  | inl s => exact callAns_last _ s
  | inr p => exact callAns_of_lt _ h

/-- Every call up to the last one has a valid key. -/
theorem exists_key (s : Site) {i : Nat} (hi : i ≤ siteExtra s) :
    ∃ k : CallKey, KeyOk k ∧ keySite k = s ∧ keyIdx k = i := by
  rcases Nat.lt_or_eq_of_le hi with h | rfl
  · exact ⟨.inr (s, i), h, rfl, rfl⟩
  · exact ⟨.inl s, trivial, rfl, rfl⟩

theorem callLoc_inj {v : CircuitVals} {s t : Site} {i j : Nat} (hi : i ≤ siteExtra s) (hj : j ≤ siteExtra t)
    (h : callLoc v s i = callLoc v t j) : s = t ∧ i = j := by
  cases i with
  | zero =>
    have h1 : frame (callLoc v s 0) = some (s, (parents s).map (labelNode v)) :=
      frame_siteQuery s _ (List.length_map _)
    cases j with
    | zero =>
      have h2 : frame (callLoc v t 0) = some (t, (parents t).map (labelNode v)) :=
        frame_siteQuery t _ (List.length_map _)
      rw [h, h2] at h1
      exact ⟨(congrArg Prod.fst (Option.some.inj h1)).symm, rfl⟩
    | succ j =>
      rw [h, show frame (callLoc v t (j + 1)) = none from frame_siteRepQuery t j _] at h1
      cases h1
  | succ i =>
    cases j with
    | zero =>
      have h2 : frame (callLoc v t 0) = some (t, (parents t).map (labelNode v)) :=
        frame_siteQuery t _ (List.length_map _)
      rw [← h, show frame (callLoc v s (i + 1)) = none from frame_siteRepQuery s i _] at h2
      cases h2
    | succ j =>
      obtain ⟨hs, hij, _⟩ := siteRepQuery_inj hi hj h
      exact ⟨hs, by rw [hij]⟩

theorem queryTag_callLoc (v : CircuitVals) (s : Site) (i : Nat) : queryTag (callLoc v s i) = TAG_CIRCUIT := by
  cases i with
  | zero => exact queryTag_eq_zero_of_frame (frame_siteQuery s _ (List.length_map _))
  | succ i => exact queryTag_siteRepQuery s i _

/-- The location of `k'` only depends on answers of strictly smaller rank. -/
theorem keyLoc_update (sv : Seed → BitVec 128) {k k' : CallKey} (hk : KeyOk k) (hk' : KeyOk k')
    (hr : keyRank k' ≤ keyRank k) (c : CallKey → BitVec 256) (x : BitVec 256) :
    keyLoc sv (Function.update c k x) k' = keyLoc sv c k' := by
  have hb' := (keyIdx_le hk').trans (siteExtra_le _)
  unfold keyLoc
  unfold keyRank at hr
  generalize hs : keySite k' = s at *
  have hbs := keyIdx_le hk'
  rw [hs] at hbs
  generalize keyIdx k' = i at *
  cases i with
  | zero =>
    change canonicalQuery _ s = canonicalQuery _ s
    unfold canonicalQuery
    congr 1
    refine List.map_congr_left fun u hu => ?_
    cases u with
    | inl sd => rfl
    | inr p =>
      have hne : (Sum.inl p : CallKey) ≠ k := by
        rintro rfl
        have hlt := labelDepth_parent_lt s hu
        have hp := siteExtra_le p
        simp only [keySite, keyIdx, REP_MAX] at hr hp
        omega
      simp only [labelNode, valsOf, Function.update_of_ne hne]
  | succ i =>
    obtain ⟨k0, hk0, rfl, rfl⟩ := exists_key s (Nat.le_of_succ_le hbs)
    have hne : k0 ≠ k := by rintro rfl; omega
    change siteRepQuery _ _ (callAns _ _ _) = siteRepQuery _ _ (callAns _ _ _)
    rw [callAns_key sv _ hk0, callAns_key sv _ hk0, Function.update_of_ne hne]

/-- All calls of the sites of `D`, by decreasing rank. -/
noncomputable def listCall (D : Finset Query) : List CallKey :=
  ((listSite D).map Sum.inl ++ (listMid D).map Sum.inr).mergeSort
    (fun a b => decide (keyRank b ≤ keyRank a))

theorem listCall_perm (D : Finset Query) :
    (listCall D).Perm ((listSite D).map Sum.inl ++ (listMid D).map Sum.inr) := List.mergeSort_perm _ _

theorem listCall_nodup (D : Finset Query) : (listCall D).Nodup := by
  rw [(listCall_perm D).nodup_iff]
  refine List.Nodup.append ((listSite_nodup D).map Sum.inl_injective) ((listMid_nodup D).map Sum.inr_injective) ?_
  intro x hx hy
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨_, _, h⟩ := List.mem_map.mp hy
  cases h

theorem mem_listCall (D : Finset Query) (k : CallKey) : k ∈ listCall D ↔ keySite k ∈ listSite D ∧ KeyOk k := by
  rw [(listCall_perm D).mem_iff]
  rcases k with s | ⟨s, i⟩
  · simp [keySite, KeyOk]
  · simp [keySite, KeyOk, mem_listMid]

theorem listCall_pairwise (D : Finset Query) : (listCall D).Pairwise fun a b => keyRank b ≤ keyRank a := by
  have hpw := List.pairwise_mergeSort
    (le := fun a b : CallKey => decide (keyRank b ≤ keyRank a))
    (l := (listSite D).map Sum.inl ++ (listMid D).map Sum.inr)
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
  exact hpw.imp fun h => of_decide_eq_true h

theorem keyLoc_inj (sv : Seed → BitVec 128) (D : Finset Query) (c : CallKey → BitVec 256) :
    ∀ k ∈ listCall D, ∀ k' ∈ listCall D, keyLoc sv c k = keyLoc sv c k' → k = k' := by
  intro k hk k' hk' h
  have h1 := ((mem_listCall D k).mp hk).2
  have h2 := ((mem_listCall D k').mp hk').2
  obtain ⟨hs, hi⟩ := callLoc_inj (keyIdx_le h1) (keyIdx_le h2) h
  exact key_ext h1 h2 hs hi

/-- Plant every call of the sites of `D`. -/
noncomputable def layerCalls (D : Finset Query) (v : CircuitVals) (g : D → BitVec 256) : D → BitVec 256 :=
  patchAll D (keyLoc v.sv) (Sum.elim v.av v.mv) (listCall D) g

theorem layerCalls_of_tag (D : Finset Query) (v : CircuitVals) (g : D → BitVec 256) {q : D}
    (h : queryTag q.val ≠ TAG_CIRCUIT) : layerCalls D v g q = g q :=
  patchAll_of_not _ _ _ _ _ _ fun _ _ he => h (he ▸ queryTag_callLoc _ _ _)

theorem layerCalls_congr_at (D : Finset Query) (v : CircuitVals) {g g' : D → BitVec 256} {q : D}
    (h : g q = g' q) : layerCalls D v g q = layerCalls D v g' q := patchAll_congr_at _ _ _ _ h

theorem layerCalls_of_call (D : Finset Query) (v : CircuitVals) (g : D → BitVec 256) {q : D} {s : Site} {i : Nat}
    (hs : s ∈ listSite D) (hi : i ≤ siteExtra s) (h : q.val = callLoc v s i) :
    layerCalls D v g q = callAns v s i := by
  obtain ⟨k, hk, rfl, rfl⟩ := exists_key s hi
  rw [show callAns v (keySite k) (keyIdx k) = Sum.elim v.av v.mv k from
    callAns_key v.sv (Sum.elim v.av v.mv) hk]
  exact patchAll_of_mem _ _ _ _ (keyLoc_inj v.sv D _) _ _ k ((mem_listCall D k).mpr ⟨hs, hk⟩) h.symm

theorem layerCalls_of_not (D : Finset Query) (v : CircuitVals) (g : D → BitVec 256) {q : D}
    (h : ∀ s i, i ≤ siteExtra s → q.val ≠ callLoc v s i) : layerCalls D v g q = g q :=
  patchAll_of_not _ _ _ _ _ _ fun k hk he =>
    h (keySite k) (keyIdx k) (keyIdx_le ((mem_listCall D k).mp hk).2) he.symm

theorem peel_layerCalls {α : Type} (D : Finset Query) (sv : Seed → BitVec 128)
    (F : (D → BitVec 256) → ProbComp α) :
    𝒮[sampleFn (listSite D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun av =>
      sampleFn (listMid D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun mv =>
      tableDraw D >>= fun g => F (layerCalls D ⟨sv, av, mv⟩ g)] = 𝒮[tableDraw D >>= F] := by
  have hok : ∀ k ∈ listCall D, KeyOk k := fun k hk => ((mem_listCall D k).mp hk).2
  have hpeel := peel_patchAll D (keyLoc sv) (listCall D) (listCall_nodup D) (keyLoc_inj sv D)
    (fun k hk c x => keyLoc_update sv (hok k hk) (hok k hk) le_rfl c x)
    ((listCall_pairwise D).imp_of_mem fun ha hb h c x => keyLoc_update sv (hok _ ha) (hok _ hb) h c x) F
  rw [← hpeel, evalSPMF_bind_left (sampleFn_perm (listCall_perm D) (listCall_nodup D) _ _), sampleFn_sum]
  rfl

end ShrincsGolfCandidate.M167_2832.SecOverlay
