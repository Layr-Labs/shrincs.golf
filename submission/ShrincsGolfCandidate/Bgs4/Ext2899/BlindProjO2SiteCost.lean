import ShrincsGolfCandidate.Bgs4.Security.WaveD.SiteMass2899
import ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899C

/-!
# EXT-15C-O2 · `BlindProjO2SiteCost.lean`: Per-query cost bound `≤ c2899` and `sampleFnOnto` laws
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjO2

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.CarryCodebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open ShrincsGolfCandidate.Bgs4.Security.WaveD.SiteMass
open ShrincsGolfCandidate.Bgs4.Security.WaveD.WotsPatch2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BB2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899
open scoped BigOperators ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option linter.constructorNameAsVariable false

attribute [local irreducible] M_FTS M_WOTS sampleVec firstSome

/-! ### 1. `sampleFnOnto`: sampling independent draws onto a base function -/

/-- Sample independent draws from `m` at every key in `L`, updating the base function `f0`. -/
def sampleFnOnto {α β : Type} [DecidableEq α] (L : List α) (f0 : α → β) (m : ProbComp β) :
    ProbComp (α → β) :=
  match L with
  | [] => pure f0
  | a :: rest => do
      let v ← m
      let f ← sampleFnOnto rest f0 m
      return Function.update f a v

@[simp] theorem sampleFnOnto_nil {α β : Type} [DecidableEq α] (f0 : α → β) (m : ProbComp β) :
    sampleFnOnto [] f0 m = pure f0 := rfl

@[simp] theorem probFailure_sampleFnOnto {α β : Type} [DecidableEq α] (L : List α) (f0 : α → β)
    (m : ProbComp β) (hm : Pr[⊥ | m] = 0) :
    Pr[⊥ | sampleFnOnto L f0 m] = 0 := by
  induction L with
  | nil => simp [sampleFnOnto]
  | cons a rest ih => simp [sampleFnOnto, hm, ih]

theorem sampleFnOnto_const_eq_sampleFn {α β : Type} [DecidableEq α] (L : List α) (dflt : β)
    (m : ProbComp β) :
    sampleFnOnto L (fun _ => dflt) m = sampleFn L dflt m := by
  induction L with
  | nil => rfl
  | cons a rest ih => simp only [sampleFnOnto, sampleFn, ih]

theorem sampleFnOnto_apply_not_mem {α β : Type} [DecidableEq α] (L : List α) (f0 : α → β)
    (m : ProbComp β) {a : α} (ha : a ∉ L) {f : α → β} (hf : f ∈ support (sampleFnOnto L f0 m)) :
    f a = f0 a := by
  induction L generalizing f with
  | nil =>
    simp only [sampleFnOnto, support_pure, Set.mem_singleton_iff] at hf
    rw [hf]
  | cons x rest ih =>
    have hne : a ≠ x := fun h => ha (h ▸ List.mem_cons_self)
    have hnot : a ∉ rest := fun h => ha (List.mem_cons_of_mem x h)
    simp only [sampleFnOnto, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hf
    rcases hf with ⟨v, _, f', hf', rfl⟩
    rw [Function.update_of_ne hne]
    exact ih hnot hf'

theorem sampleFnOnto_append {α β : Type} [DecidableEq α] (L1 L2 : List α) (f0 : α → β)
    (m : ProbComp β) :
    𝒮[sampleFnOnto (L1 ++ L2) f0 m] =
      𝒮[sampleFnOnto L2 f0 m >>= fun f1 => sampleFnOnto L1 f1 m] := by
  induction L1 with
  | nil => simp [sampleFnOnto]
  | cons a rest ih =>
    simp only [List.cons_append, sampleFnOnto]
    trans 𝒮[m >>= fun v => sampleFnOnto L2 f0 m >>= fun f1 => sampleFnOnto rest f1 m >>= fun f =>
        pure (Function.update f a v)]
    · apply evalSPMF_bind_congr' _; intro v
      simpa only [bind_assoc, pure_bind] using
        evalSPMF_bind_left ih (fun f => pure (Function.update f a v))
    · rw [evalSPMF_bind_bind_swap]

theorem sampleFnOnto_perm {α β : Type} [DecidableEq α] {L1 L2 : List α} (hp : L1.Perm L2)
    (hnd : L1.Nodup) (f0 : α → β) (m : ProbComp β) :
    𝒮[sampleFnOnto L1 f0 m] = 𝒮[sampleFnOnto L2 f0 m] := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    rw [List.nodup_cons] at hnd
    simp only [sampleFnOnto]
    apply evalSPMF_bind_congr' _; intro v
    exact evalSPMF_bind_left (ih hnd.2) (fun f => pure (Function.update f x v))
  | swap x y rest =>
    rw [List.nodup_cons, List.nodup_cons] at hnd
    have hxy : y ≠ x := fun h => hnd.1 (h ▸ List.mem_cons_self)
    simp only [sampleFnOnto, bind_assoc, pure_bind]
    rw [evalSPMF_bind_bind_swap]
    apply evalSPMF_bind_congr' _; intro vx
    apply evalSPMF_bind_congr' _; intro vy
    apply evalSPMF_bind_congr' _; intro f
    rw [Function.update_comm hxy]
  | trans hp1 _ ih1 ih2 =>
    exact (ih1 hnd).trans (ih2 (hp1.nodup_iff.mp hnd))

theorem list_filter_split_perm {α : Type} (L : List α) (P Q : α → Bool)
    (hPQ : ∀ x, P x = true → Q x = true) :
    (L.filter (fun x => !P x)).Perm
      (L.filter (fun x => !Q x) ++ L.filter (fun x => Q x && !P x)) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    cases hP : P a <;> cases hQ : Q a
    · simp only [List.filter_cons, hP, hQ, Bool.not_false, Bool.false_and, ↓reduceIte,
        Bool.false_eq_true, List.cons_append]
      exact ih.cons a
    · simp only [List.filter_cons, hP, hQ, Bool.not_false, Bool.not_true, Bool.true_and,
        ↓reduceIte, Bool.false_eq_true]
      exact (ih.cons a).trans List.perm_middle.symm
    · exact absurd (hPQ a hP) (by simp [hQ])
    · simp only [List.filter_cons, hP, hQ, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte]
      exact ih

/-- Monotone filter-split law for lazy reveal. -/
theorem sampleFnOnto_split_filter {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (P Q : α → Bool) (hPQ : ∀ x, P x = true → Q x = true) (f0 : α → β) (m : ProbComp β) :
    𝒮[sampleFnOnto (L.filter (fun x => !P x)) f0 m] =
      𝒮[sampleFnOnto (L.filter (fun x => Q x && !P x)) f0 m >>= fun f1 =>
        sampleFnOnto (L.filter (fun x => !Q x)) f1 m] := by
  rw [sampleFnOnto_perm (list_filter_split_perm L P Q hPQ) (hnd.filter _), sampleFnOnto_append]

theorem sampleFnOnto_eval_one {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (f0 : α → β) (m : ProbComp β) (hm : Pr[⊥ | m] = 0) {a : α} (ha : a ∈ L) :
    𝒮[sampleFnOnto L f0 m >>= fun f => pure (f a)] = 𝒮[m] := by
  have hp : L.Perm (a :: L.erase a) := List.perm_cons_erase ha
  rw [evalSPMF_bind_left (sampleFnOnto_perm hp hnd f0 m) (fun f => pure (f a))]
  simp only [sampleFnOnto, bind_assoc, pure_bind, Function.update_self]
  trans 𝒮[m >>= fun v => pure v]
  · apply evalSPMF_bind_congr' _; intro v
    exact evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ hm) _
  · simp

theorem sampleFnOnto_eval_two {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (f0 : α → β) (m : ProbComp β) (hm : Pr[⊥ | m] = 0) {a b : α} (ha : a ∈ L) (hb : b ∈ L)
    (hab : a ≠ b) :
    𝒮[sampleFnOnto L f0 m >>= fun f => pure (f a, f b)] =
      𝒮[m >>= fun va => m >>= fun vb => pure (va, vb)] := by
  have hb' : b ∈ L.erase a := (List.mem_erase_of_ne hab.symm).mpr hb
  have hp : L.Perm (a :: b :: (L.erase a).erase b) :=
    (List.perm_cons_erase ha).trans ((List.perm_cons_erase hb').cons a)
  rw [evalSPMF_bind_left (sampleFnOnto_perm hp hnd f0 m) (fun f => pure (f a, f b))]
  simp only [sampleFnOnto, bind_assoc, pure_bind, Function.update_self, Function.update_of_ne hab.symm]
  apply evalSPMF_bind_congr' _; intro va
  apply evalSPMF_bind_congr' _; intro vb
  exact evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ hm) _

/-! ### 1b. Key-dependent `sampleFnOntoD` and `l3NodeSite` fiber decomposition -/

/-- Sample independent draws from key-dependent `m a` at every key `a ∈ L`, updating `f0`. -/
def sampleFnOntoD {α β : Type} [DecidableEq α] (L : List α) (f0 : α → β) (m : α → ProbComp β) :
    ProbComp (α → β) :=
  match L with
  | [] => pure f0
  | a :: rest => do
      let v ← m a
      let f ← sampleFnOntoD rest f0 m
      return Function.update f a v

@[simp] theorem sampleFnOntoD_nil {α β : Type} [DecidableEq α] (f0 : α → β) (m : α → ProbComp β) :
    sampleFnOntoD [] f0 m = pure f0 := rfl

@[simp] theorem probFailure_sampleFnOntoD {α β : Type} [DecidableEq α] (L : List α) (f0 : α → β)
    (m : α → ProbComp β) (hm : ∀ a, Pr[⊥ | m a] = 0) :
    Pr[⊥ | sampleFnOntoD L f0 m] = 0 := by
  induction L with
  | nil => simp [sampleFnOntoD]
  | cons a rest ih => simp [sampleFnOntoD, hm a, ih]

theorem sampleFnOntoD_const {α β : Type} [DecidableEq α] (L : List α) (f0 : α → β) (m : ProbComp β) :
    sampleFnOntoD L f0 (fun _ => m) = sampleFnOnto L f0 m := by
  induction L with
  | nil => rfl
  | cons a rest ih => simp only [sampleFnOntoD, sampleFnOnto, ih]

theorem sampleFnOntoD_congr {α β : Type} [DecidableEq α] (L : List α) (f0 : α → β)
    {m₁ m₂ : α → ProbComp β} (hm : ∀ a ∈ L, m₁ a = m₂ a) :
    sampleFnOntoD L f0 m₁ = sampleFnOntoD L f0 m₂ := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [sampleFnOntoD, hm a List.mem_cons_self]
    rw [ih (fun x hx => hm x (List.mem_cons_of_mem a hx))]

theorem sampleFnOntoD_apply_not_mem {α β : Type} [DecidableEq α] (L : List α) (f0 : α → β)
    (m : α → ProbComp β) {a : α} (ha : a ∉ L) {f : α → β} (hf : f ∈ support (sampleFnOntoD L f0 m)) :
    f a = f0 a := by
  induction L generalizing f with
  | nil =>
    simp only [sampleFnOntoD, support_pure, Set.mem_singleton_iff] at hf
    rw [hf]
  | cons x rest ih =>
    have hne : a ≠ x := fun h => ha (h ▸ List.mem_cons_self)
    have hnot : a ∉ rest := fun h => ha (List.mem_cons_of_mem x h)
    simp only [sampleFnOntoD, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hf
    rcases hf with ⟨v, _, f', hf', rfl⟩
    rw [Function.update_of_ne hne]
    exact ih hnot hf'

theorem sampleFnOntoD_apply_mem_support {α β : Type} [DecidableEq α] (L : List α) (f0 : α → β)
    (m : α → ProbComp β) {a : α} (ha : a ∈ L) {f : α → β} (hf : f ∈ support (sampleFnOntoD L f0 m)) :
    f a ∈ support (m a) := by
  induction L generalizing f with
  | nil => cases ha
  | cons x rest ih =>
    simp only [sampleFnOntoD, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hf
    rcases hf with ⟨v, hv, f', hf', rfl⟩
    by_cases hax : a = x
    · subst hax; simpa [Function.update_self] using hv
    · rw [Function.update_of_ne hax]
      exact ih ((List.mem_cons.mp ha).resolve_left hax) hf'

theorem sampleFnOntoD_append {α β : Type} [DecidableEq α] (L1 L2 : List α) (f0 : α → β)
    (m : α → ProbComp β) :
    𝒮[sampleFnOntoD (L1 ++ L2) f0 m] =
      𝒮[sampleFnOntoD L2 f0 m >>= fun f1 => sampleFnOntoD L1 f1 m] := by
  induction L1 with
  | nil => simp [sampleFnOntoD]
  | cons a rest ih =>
    simp only [List.cons_append, sampleFnOntoD]
    trans 𝒮[m a >>= fun v => sampleFnOntoD L2 f0 m >>= fun f1 => sampleFnOntoD rest f1 m >>= fun f =>
        pure (Function.update f a v)]
    · apply evalSPMF_bind_congr' _; intro v
      simpa only [bind_assoc, pure_bind] using
        evalSPMF_bind_left ih (fun f => pure (Function.update f a v))
    · rw [evalSPMF_bind_bind_swap]

theorem sampleFnOntoD_perm {α β : Type} [DecidableEq α] {L1 L2 : List α} (hp : L1.Perm L2)
    (hnd : L1.Nodup) (f0 : α → β) (m : α → ProbComp β) :
    𝒮[sampleFnOntoD L1 f0 m] = 𝒮[sampleFnOntoD L2 f0 m] := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    rw [List.nodup_cons] at hnd
    simp only [sampleFnOntoD]
    apply evalSPMF_bind_congr' _; intro v
    exact evalSPMF_bind_left (ih hnd.2) (fun f => pure (Function.update f x v))
  | swap x y rest =>
    rw [List.nodup_cons, List.nodup_cons] at hnd
    have hxy : y ≠ x := fun h => hnd.1 (h ▸ List.mem_cons_self)
    simp only [sampleFnOntoD, bind_assoc, pure_bind]
    rw [evalSPMF_bind_bind_swap]
    apply evalSPMF_bind_congr' _; intro vx
    apply evalSPMF_bind_congr' _; intro vy
    apply evalSPMF_bind_congr' _; intro f
    rw [Function.update_comm hxy]
  | trans hp1 _ ih1 ih2 =>
    exact (ih1 hnd).trans (ih2 (hp1.nodup_iff.mp hnd))

theorem sampleFnOntoD_split_filter {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (P Q : α → Bool) (hPQ : ∀ x, P x = true → Q x = true) (f0 : α → β) (m : α → ProbComp β) :
    𝒮[sampleFnOntoD (L.filter (fun x => !P x)) f0 m] =
      𝒮[sampleFnOntoD (L.filter (fun x => Q x && !P x)) f0 m >>= fun f1 =>
        sampleFnOntoD (L.filter (fun x => !Q x)) f1 m] := by
  rw [sampleFnOntoD_perm (list_filter_split_perm L P Q hPQ) (hnd.filter _), sampleFnOntoD_append]

theorem sampleFnOntoD_eval_one {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (f0 : α → β) (m : α → ProbComp β) (hm : ∀ x, Pr[⊥ | m x] = 0) {a : α} (ha : a ∈ L) :
    𝒮[sampleFnOntoD L f0 m >>= fun f => pure (f a)] = 𝒮[m a] := by
  have hp : L.Perm (a :: L.erase a) := List.perm_cons_erase ha
  rw [evalSPMF_bind_left (sampleFnOntoD_perm hp hnd f0 m) (fun f => pure (f a))]
  simp only [sampleFnOntoD, bind_assoc, pure_bind, Function.update_self]
  trans 𝒮[m a >>= fun v => pure v]
  · apply evalSPMF_bind_congr' _; intro v
    exact evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOntoD _ _ _ hm) _
  · simp

theorem sampleFnOntoD_eval_two {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (f0 : α → β) (m : α → ProbComp β) (hm : ∀ x, Pr[⊥ | m x] = 0) {a b : α} (ha : a ∈ L) (hb : b ∈ L)
    (hab : a ≠ b) :
    𝒮[sampleFnOntoD L f0 m >>= fun f => pure (f a, f b)] =
      𝒮[m a >>= fun va => m b >>= fun vb => pure (va, vb)] := by
  have hb' : b ∈ L.erase a := (List.mem_erase_of_ne hab.symm).mpr hb
  have hp : L.Perm (a :: b :: (L.erase a).erase b) :=
    (List.perm_cons_erase ha).trans ((List.perm_cons_erase hb').cons a)
  rw [evalSPMF_bind_left (sampleFnOntoD_perm hp hnd f0 m) (fun f => pure (f a, f b))]
  simp only [sampleFnOntoD, bind_assoc, pure_bind, Function.update_self, Function.update_of_ne hab.symm]
  apply evalSPMF_bind_congr' _; intro va
  apply evalSPMF_bind_congr' _; intro vb
  exact evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOntoD _ _ _ hm) _

/-- `H_msg` carry residue of a raw 256-bit `T_3[1][k]` pre-image. -/
def l3ResFn (x : BitVec 256) : Nat := (merkleNodeOf x).toNat % Q_MSG

/-- Recognizer for the 208 layer-3 level-1 node sites `l3NodeSite k`. -/
def l3SiteIdx : Site → Option (Fin 208)
  | .htH l tr h idx =>
      if l.val = 3 ∧ tr.val = 0 ∧ h.val = 0 then
        if hk : idx.val < 208 then some ⟨idx.val, hk⟩ else none
      else none
  | _ => none

theorem l3SiteIdx_l3NodeSite (k : Fin 208) : l3SiteIdx (l3NodeSite k) = some k := by
  simp [l3SiteIdx, l3NodeSite]

theorem eq_l3NodeSite_of_l3SiteIdx {s : Site} {k : Fin 208} (h : l3SiteIdx s = some k) :
    s = l3NodeSite k := by
  cases s with
  | htH l tr hh idx =>
    simp only [l3SiteIdx] at h
    split_ifs at h with h1 h2
    · injection h with hk
      rcases h1 with ⟨hl, htr, hhh⟩
      have hlEq : l = ⟨3, by decide⟩ := Fin.ext hl
      subst hlEq
      have htrEq : tr = ⟨0, by decide⟩ := Fin.ext htr
      subst htrEq
      have hhEq : hh = ⟨0, by decide⟩ := Fin.ext hhh
      subst hhEq
      have hidxEq : idx.val = k.val := congrArg Fin.val hk
      unfold l3NodeSite
      congr 1
      exact Fin.ext hidxEq
  | _ => simp [l3SiteIdx] at h

theorem l3NodeSite_inj : Function.Injective l3NodeSite := by
  intro a b h
  have h1 := l3SiteIdx_l3NodeSite a
  rw [h, l3SiteIdx_l3NodeSite] at h1
  exact Option.some.inj h1.symm

/-- Residue function `l3Auth1ModV` reconstructed from the 208 residues `r : Fin 208 → Fin Q_MSG`. -/
def l3ModOfR (r : Fin 208 → Fin Q_MSG) (leaf3 : Nat) : Nat :=
  if h : leaf3 < 416 then
    (r ⟨siblingIdx (leaf3 / 2), by
      have : leaf3 / 2 < 208 := by omega
      unfold siblingIdx; split_ifs <;> omega⟩).val
  else 0

/-- Canonical `CircuitVals` whose `l3NodeSite k` values realize `r`. -/
def vOfR (r : Fin 208 → Fin Q_MSG) : CircuitVals :=
  ⟨fun _ => 0, fun s => match l3SiteIdx s with | some k => BitVec.ofNat 256 (r k).val | none => 0⟩

theorem l3ResFn_ofNat_lt (n : Nat) (hn : n < Q_MSG) : l3ResFn (BitVec.ofNat 256 n) = n := by
  have hlt120 : n < 2 ^ 120 := lt_trans hn (by unfold Q_MSG; norm_num)
  have hlt256 : n < 2 ^ 256 := lt_trans hn (by unfold Q_MSG; norm_num)
  unfold l3ResFn
  rw [merkleNodeOf_toNat, toNat_extract, toNat_extract, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256]
  have hdiv : n / 2 ^ 128 = 0 := Nat.div_eq_of_lt (lt_trans hn (by unfold Q_MSG; norm_num))
  rw [pow_zero, Nat.div_one, hdiv, Nat.zero_mod, Nat.zero_mod, Nat.zero_mul, Nat.add_zero,
    Nat.mod_eq_of_lt hlt120, Nat.mod_eq_of_lt hn]

theorem l3Auth1ModV_vOfR (r : Fin 208 → Fin Q_MSG) : l3Auth1ModV (vOfR r) = l3ModOfR r := by
  funext leaf3
  unfold l3Auth1ModV l3ModOfR
  split_ifs with h
  · simp only [labelNode, CircuitVals.raw_eq, siteRed, vOfR, l3SiteIdx_l3NodeSite]
    exact l3ResFn_ofNat_lt _ (Fin.isLt _)
  · rfl

/-- Invariant: every disclosed `l3NodeSite k` in `v` has residue `r k`. -/
def l3ResConsistent (r : Fin 208 → Fin Q_MSG) (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits)) (v : CircuitVals) : Prop :=
  ∀ k : Fin 208, Disclosed2899 sd sw (.inr (l3NodeSite k)) → l3ResFn (v.av (l3NodeSite k)) = (r k).val

theorem not_disclosed_empty_l3NodeSite (k : Fin 208) :
    ¬ Disclosed2899 [] (fun _ => none) (.inr (l3NodeSite k)) := by
  intro h
  simp only [l3NodeSite, Disclosed2899] at h
  rcases h with htop | ⟨_, hsw, _⟩
  · have hEq := congrArg (fun s => match s with | .htH _ _ hh _ => hh.val | _ => 99) htop
    simp [topRootSite, htHeight] at hEq
  · simp at hsw

theorem l3ResConsistent_empty (r : Fin 208 → Fin Q_MSG) (v : CircuitVals) :
    l3ResConsistent r [] (fun _ => none) v :=
  fun k hk => absurd hk (not_disclosed_empty_l3NodeSite k)

/-- Fiber of 256-bit pre-images with `l3ResFn x = r0`. -/
noncomputable def l3Fiber (r0 : Nat) : Finset (BitVec 256) :=
  Finset.univ.filter (fun x : BitVec 256 => l3ResFn x = r0)

theorem l3Fiber_card_ge (r0 : Fin Q_MSG) :
    2 ^ 136 * (2 ^ 120 / Q_MSG) ≤ (l3Fiber r0.val).card := by
  classical
  let φ : Fin (2 ^ 136) × Fin (2 ^ 120 / Q_MSG) → BitVec 256 := fun p =>
    let B := (((p.1.val / 2 ^ 8) % 2 ^ 64) % 134) * 2 ^ 120
    let t := (Q_MSG + r0.val - B % Q_MSG) % Q_MSG
    let lo := p.2.val * Q_MSG + t
    BitVec.ofNat 256 (lo + p.1.val * 2 ^ 120)
  have hQpos : 0 < Q_MSG := by decide
  have hlo_lt : ∀ p : Fin (2 ^ 136) × Fin (2 ^ 120 / Q_MSG),
      let B := (((p.1.val / 2 ^ 8) % 2 ^ 64) % 134) * 2 ^ 120
      let t := (Q_MSG + r0.val - B % Q_MSG) % Q_MSG
      p.2.val * Q_MSG + t < 2 ^ 120 := by
    intro p
    dsimp only
    have ht : (Q_MSG + r0.val - (((p.1.val / 2 ^ 8) % 2 ^ 64) % 134) * 2 ^ 120 % Q_MSG) % Q_MSG < Q_MSG :=
      Nat.mod_lt _ hQpos
    have hj : (p.2.val + 1) * Q_MSG ≤ (2 ^ 120 / Q_MSG) * Q_MSG :=
      Nat.mul_le_mul_right Q_MSG p.2.isLt
    have hdm : (2 ^ 120 / Q_MSG) * Q_MSG ≤ 2 ^ 120 := Nat.div_mul_le_self _ _
    have hmul : (p.2.val + 1) * Q_MSG = p.2.val * Q_MSG + Q_MSG := by ring
    omega
  have htoNat : ∀ p : Fin (2 ^ 136) × Fin (2 ^ 120 / Q_MSG),
      let B := (((p.1.val / 2 ^ 8) % 2 ^ 64) % 134) * 2 ^ 120
      let t := (Q_MSG + r0.val - B % Q_MSG) % Q_MSG
      (φ p).toNat = (p.2.val * Q_MSG + t) + p.1.val * 2 ^ 120 := by
    intro p
    have hlo := hlo_lt p
    have hsum : (p.2.val * Q_MSG + (Q_MSG + r0.val - (((p.1.val / 2 ^ 8) % 2 ^ 64) % 134) * 2 ^ 120 % Q_MSG) % Q_MSG) +
        p.1.val * 2 ^ 120 < 2 ^ 256 := by
      have h1 : (p.1.val + 1) * 2 ^ 120 ≤ 2 ^ 136 * 2 ^ 120 := Nat.mul_le_mul_right _ p.1.isLt
      have h256 : (2 : Nat) ^ 136 * 2 ^ 120 = 2 ^ 256 := by rw [← pow_add]
      have hmul : (p.1.val + 1) * 2 ^ 120 = 2 ^ 120 + p.1.val * 2 ^ 120 := by ring
      omega
    simp only [φ, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hsum
  have hinj : Function.Injective φ := by
    intro a b hab
    have hn := congrArg BitVec.toNat hab
    rw [htoNat a, htoNat b] at hn
    have haLo := hlo_lt a
    have hbLo := hlo_lt b
    have hq : a.1.val = b.1.val := by
      have hda := congrArg (· / 2 ^ 120) hn
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt haLo, Nat.zero_add,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hbLo, Nat.zero_add] at hda
      exact hda
    have h1 : a.1 = b.1 := Fin.ext hq
    have hloEq : a.2.val * Q_MSG + (Q_MSG + r0.val - (((a.1.val / 2 ^ 8) % 2 ^ 64) % 134) * 2 ^ 120 % Q_MSG) % Q_MSG =
        b.2.val * Q_MSG + (Q_MSG + r0.val - (((b.1.val / 2 ^ 8) % 2 ^ 64) % 134) * 2 ^ 120 % Q_MSG) % Q_MSG := by
      rw [hq] at hn ⊢; omega
    rw [hq] at hloEq
    have hj : a.2.val = b.2.val := by
      have hmul : a.2.val * Q_MSG = b.2.val * Q_MSG := by omega
      exact Nat.eq_of_mul_eq_mul_right hQpos hmul
    exact Prod.ext h1 (Fin.ext hj)
  have hmem : ∀ p, φ p ∈ l3Fiber r0.val := by
    intro p
    rw [l3Fiber, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold l3ResFn
    rw [merkleNodeOf_toNat, toNat_extract, toNat_extract, htoNat p]
    have hlo := hlo_lt p
    have hmod120 : ((p.2.val * Q_MSG + (Q_MSG + r0.val - (((p.1.val / 2 ^ 8) % 2 ^ 64) % 134) * 2 ^ 120 % Q_MSG) % Q_MSG) +
        p.1.val * 2 ^ 120) % 2 ^ 120 =
        p.2.val * Q_MSG + (Q_MSG + r0.val - (((p.1.val / 2 ^ 8) % 2 ^ 64) % 134) * 2 ^ 120 % Q_MSG) % Q_MSG := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
    have hdiv128 : ((p.2.val * Q_MSG + (Q_MSG + r0.val - (((p.1.val / 2 ^ 8) % 2 ^ 64) % 134) * 2 ^ 120 % Q_MSG) % Q_MSG) +
        p.1.val * 2 ^ 120) / 2 ^ 128 = p.1.val / 2 ^ 8 := by
      rw [show (2 : Nat) ^ 128 = 2 ^ 120 * 2 ^ 8 by rw [← pow_add], ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add]
    simp only [pow_zero, Nat.div_one, hmod120, hdiv128]
    set B := (((p.1.val / 2 ^ 8) % 2 ^ 64) % 134) * 2 ^ 120
    have hBm : B % Q_MSG < Q_MSG := Nat.mod_lt _ hQpos
    have hr : r0.val < Q_MSG := r0.isLt
    calc (p.2.val * Q_MSG + (Q_MSG + r0.val - B % Q_MSG) % Q_MSG + B) % Q_MSG
        = ((Q_MSG + r0.val - B % Q_MSG) % Q_MSG + B + p.2.val * Q_MSG) % Q_MSG := by ring_nf
      _ = ((Q_MSG + r0.val - B % Q_MSG) % Q_MSG + B) % Q_MSG := Nat.add_mul_mod_self_right _ _ _
      _ = ((Q_MSG + r0.val - B % Q_MSG) % Q_MSG % Q_MSG + B % Q_MSG) % Q_MSG := Nat.add_mod _ _ _
      _ = ((Q_MSG + r0.val - B % Q_MSG) % Q_MSG + B % Q_MSG) % Q_MSG := by rw [Nat.mod_mod]
      _ = ((Q_MSG + r0.val - B % Q_MSG) + B % Q_MSG) % Q_MSG := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (Q_MSG + r0.val) % Q_MSG := by rw [Nat.sub_add_cancel (by omega)]
      _ = r0.val := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr]
  calc 2 ^ 136 * (2 ^ 120 / Q_MSG)
      = (Finset.univ : Finset (Fin (2 ^ 136) × Fin (2 ^ 120 / Q_MSG))).card := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    _ ≤ (l3Fiber r0.val).card :=
          Finset.card_le_card_of_injOn φ (fun p _ => hmem p) (fun _ _ _ _ h => hinj h)

theorem l3Fiber_card_mul_ge (r0 : Fin Q_MSG) :
    2 ^ 256 ≤ 2 * Q_MSG * (l3Fiber r0.val).card := by
  have h120 : 2 ^ 120 ≤ 2 * Q_MSG * (2 ^ 120 / Q_MSG) := by
    unfold Q_MSG; norm_num
  have h256 : (2 : Nat) ^ 256 = 2 ^ 136 * 2 ^ 120 := by rw [← pow_add]
  calc 2 ^ 256 = 2 ^ 136 * 2 ^ 120 := h256
    _ ≤ 2 ^ 136 * (2 * Q_MSG * (2 ^ 120 / Q_MSG)) := Nat.mul_le_mul_left _ h120
    _ = 2 * Q_MSG * (2 ^ 136 * (2 ^ 120 / Q_MSG)) := by ring
    _ ≤ 2 * Q_MSG * (l3Fiber r0.val).card := Nat.mul_le_mul_left _ (l3Fiber_card_ge r0)

theorem l3Fiber_nonempty (r0 : Fin Q_MSG) : (l3Fiber r0.val).Nonempty := by
  apply Finset.card_pos.mp
  have h := l3Fiber_card_mul_ge r0
  have hpos : 0 < (2 : Nat) ^ 256 := by positivity
  by_contra hc
  have h0 : (l3Fiber r0.val).card = 0 := by omega
  rw [h0, Nat.mul_zero] at h
  omega

attribute [local irreducible] l3Fiber

/-- Exact marginal distribution of `l3ResFn x` for uniform `x : BitVec 256`. -/
noncomputable def sampleL3Res : ProbComp (Fin Q_MSG) :=
  (fun x : BitVec 256 => (⟨l3ResFn x, Nat.mod_lt _ (by decide)⟩ : Fin Q_MSG)) <$>
    ($ᵗ BitVec 256 : ProbComp (BitVec 256))

@[simp] theorem probFailure_sampleL3Res : Pr[⊥ | sampleL3Res] = 0 := by
  simp [sampleL3Res]

/-- Uniform draw on the fiber `l3Fiber r0.val`. -/
noncomputable def unifL3Fiber (r0 : Fin Q_MSG) : ProbComp (BitVec 256) := by
  classical
  have hne := l3Fiber_nonempty r0
  letI : Nonempty { x : BitVec 256 // x ∈ l3Fiber r0.val } := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  exact Subtype.val <$> ($ᵗ { x : BitVec 256 // x ∈ l3Fiber r0.val } : ProbComp _)

@[simp] theorem probFailure_unifL3Fiber (r0 : Fin Q_MSG) : Pr[⊥ | unifL3Fiber r0] = 0 := by
  classical
  unfold unifL3Fiber
  simp

theorem mem_l3Fiber_of_mem_support_unifL3Fiber {r0 : Fin Q_MSG} {x : BitVec 256}
    (hx : x ∈ support (unifL3Fiber r0)) : l3ResFn x = r0.val := by
  classical
  unfold unifL3Fiber at hx
  simp only [support_map, Set.mem_image] at hx
  rcases hx with ⟨⟨y, hy⟩, _, rfl⟩
  unfold l3Fiber at hy
  exact (Finset.mem_filter.mp hy).2

private theorem card_bv256 : Fintype.card (BitVec 256) = 2 ^ 256 := by
  let e : BitVec 256 ≃ Fin (2 ^ 256) :=
    Equiv.ofBijective BitVec.toFin
      ⟨fun _ _ h => BitVec.eq_of_toFin_eq h, fun i => ⟨BitVec.ofFin i, BitVec.toFin_ofFin i⟩⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

theorem probOutput_unifL3Fiber (r0 : Fin Q_MSG) (x : BitVec 256) :
    Pr[= x | unifL3Fiber r0] =
      if l3ResFn x = r0.val then ((l3Fiber r0.val).card : ℝ≥0∞)⁻¹ else 0 := by
  classical
  unfold unifL3Fiber
  rw [probOutput_map_eq_tsum]
  have hcard : Fintype.card { y : BitVec 256 // y ∈ l3Fiber r0.val } = (l3Fiber r0.val).card :=
    Fintype.card_coe (l3Fiber r0.val)
  by_cases hx : l3ResFn x = r0.val
  · have hmem : x ∈ l3Fiber r0.val := by
      unfold l3Fiber; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    rw [if_pos hx, tsum_eq_single (⟨x, hmem⟩ : { y : BitVec 256 // y ∈ l3Fiber r0.val })]
    · simp only [probOutput_pure, ↓reduceIte, mul_one, probOutput_uniformSample, hcard]
    · intro y hy
      have hne : x ≠ y.val := fun he => hy (Subtype.ext he.symm)
      rw [probOutput_pure, if_neg hne, mul_zero]
  · rw [if_neg hx]
    refine ENNReal.tsum_eq_zero.mpr fun y => ?_
    have hy : l3ResFn y.val = r0.val := by
      have h2 := y.2; unfold l3Fiber at h2; exact (Finset.mem_filter.mp h2).2
    have hne : x ≠ y.val := fun he => hx (he ▸ hy)
    rw [probOutput_pure, if_neg hne, mul_zero]

theorem probOutput_sampleL3Res (r0 : Fin Q_MSG) :
    Pr[= r0 | sampleL3Res] = ((l3Fiber r0.val).card : ℝ≥0∞) * ((2 ^ 256 : Nat) : ℝ≥0∞)⁻¹ := by
  classical
  unfold sampleL3Res
  rw [probOutput_map_eq_tsum]
  have h1 : ∀ x : BitVec 256,
      Pr[= x | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] *
        Pr[= r0 | (pure (⟨l3ResFn x, Nat.mod_lt _ (by decide)⟩ : Fin Q_MSG) : ProbComp (Fin Q_MSG))] =
      if x ∈ l3Fiber r0.val then ((2 ^ 256 : Nat) : ℝ≥0∞)⁻¹ else 0 := by
    intro x
    rw [probOutput_pure]
    have hiff : r0 = ⟨l3ResFn x, Nat.mod_lt _ (by decide)⟩ ↔ x ∈ l3Fiber r0.val := by
      unfold l3Fiber
      constructor
      · intro h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (congrArg Fin.val h).symm⟩
      · intro h; exact Fin.ext (Finset.mem_filter.mp h).2.symm
    by_cases h : x ∈ l3Fiber r0.val
    · rw [if_pos (hiff.mpr h), if_pos h, mul_one, probOutput_uniformSample, card_bv256]
    · rw [if_neg (fun hr => h (hiff.mp hr)), if_neg h, mul_zero]
  rw [tsum_congr h1, tsum_fintype, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]

/-- Exact fiber-split identity: uniform `BitVec 256` equals `sampleL3Res >>= unifL3Fiber`. -/
theorem unif256_eq_sampleL3Res_bind_fiber :
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      𝒮[sampleL3Res >>= fun r0 => unifL3Fiber r0] := by
  classical
  apply evalSPMF_ext
  intro x
  rw [probOutput_bind_eq_tsum]
  let rx : Fin Q_MSG := ⟨l3ResFn x, Nat.mod_lt _ (by decide)⟩
  rw [tsum_eq_single rx]
  · rw [probOutput_sampleL3Res rx, probOutput_unifL3Fiber rx x, if_pos rfl]
    have hne0 : ((l3Fiber rx.val).card : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (l3Fiber_nonempty rx)).ne'
    have hneT : ((l3Fiber rx.val).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel hne0 hneT, one_mul,
      probOutput_uniformSample, card_bv256]
  · intro r0 hr0
    rw [probOutput_unifL3Fiber r0 x]
    have hne : l3ResFn x ≠ r0.val := fun h => hr0 (Fin.ext h.symm)
    rw [if_neg hne, mul_zero]

/-- Conditional point-mass blowup on `unifL3Fiber r0` is at most `2 * Q_MSG`. -/
theorem probEvent_unifL3Fiber_le (r0 : Fin Q_MSG) (P : BitVec 256 → Prop) :
    Pr[P | unifL3Fiber r0] ≤ ((2 * Q_MSG : Nat) : ℝ≥0∞) * Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  classical
  rw [probEvent_eq_tsum_ite, probEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hP : P x
  · rw [if_pos hP, if_pos hP, probOutput_unifL3Fiber, probOutput_uniformSample, card_bv256]
    split_ifs with hr
    · have hne0 : ((l3Fiber r0.val).card : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (l3Fiber_nonempty r0)).ne'
      have h256 : ((2 ^ 256 : Nat) : ℝ≥0∞) ≠ 0 := by positivity
      have hmul : ((2 ^ 256 : Nat) : ℝ≥0∞) ≤ ((2 * Q_MSG : Nat) : ℝ≥0∞) * ((l3Fiber r0.val).card : ℝ≥0∞) := by
        rw [← Nat.cast_mul]; exact Nat.cast_le.mpr (l3Fiber_card_mul_ge r0)
      rw [← one_div, ENNReal.div_le_iff hne0 (ENNReal.natCast_ne_top _)]
      calc (1 : ℝ≥0∞) = ((2 ^ 256 : Nat) : ℝ≥0∞)⁻¹ * ((2 ^ 256 : Nat) : ℝ≥0∞) :=
            (ENNReal.inv_mul_cancel h256 (ENNReal.natCast_ne_top _)).symm
        _ ≤ ((2 ^ 256 : Nat) : ℝ≥0∞)⁻¹ * (((2 * Q_MSG : Nat) : ℝ≥0∞) * ((l3Fiber r0.val).card : ℝ≥0∞)) :=
            mul_le_mul' le_rfl hmul
        _ = ((2 * Q_MSG : Nat) : ℝ≥0∞) * ((2 ^ 256 : Nat) : ℝ≥0∞)⁻¹ * ((l3Fiber r0.val).card : ℝ≥0∞) := by ring
    · exact bot_le
  · simp [hP]

attribute [local irreducible] unifL3Fiber sampleL3Res

/-- Per-site sampler given pre-sampled `l3NodeSite` residues `r : Fin 208 → Fin Q_MSG`. -/
noncomputable def siteSampler (r : Fin 208 → Fin Q_MSG) (s : Site) : ProbComp (BitVec 256) :=
  match l3SiteIdx s with
  | some k => unifL3Fiber (r k)
  | none => ($ᵗ BitVec 256 : ProbComp (BitVec 256))

@[simp] theorem probFailure_siteSampler (r : Fin 208 → Fin Q_MSG) (s : Site) :
    Pr[⊥ | siteSampler r s] = 0 := by
  unfold siteSampler
  cases l3SiteIdx s <;> simp

theorem siteSampler_l3NodeSite (r : Fin 208 → Fin Q_MSG) (k : Fin 208) :
    siteSampler r (l3NodeSite k) = unifL3Fiber (r k) := by
  simp [siteSampler, l3SiteIdx_l3NodeSite]

theorem siteSampler_of_none (r : Fin 208 → Fin Q_MSG) {s : Site} (h : l3SiteIdx s = none) :
    siteSampler r s = ($ᵗ BitVec 256 : ProbComp (BitVec 256)) := by
  simp [siteSampler, h]

/-! ### 2. Point-mass constants and arithmetic bounds against `c2899` -/

noncomputable def mS : ℝ≥0∞ := fr 1 (2 ^ 128)
noncomputable def m1 : ℝ≥0∞ := fr 1 (141 * 2 ^ 121) + fr 1 (2 ^ 185)
noncomputable def mC : ℝ≥0∞ := fr 1 (134 * 2 ^ 121) + fr 1 (2 ^ 185)
noncomputable def mA : ℝ≥0∞ := fr 1 (134 * 2 ^ 120) + fr 1 (2 ^ 184)
noncomputable def mW : ℝ≥0∞ := fr 489 (2 ^ 136)
noncomputable def mL3 : ℝ≥0∞ := ((2 * Q_MSG : Nat) : ℝ≥0∞) * mA

theorem mA_le_mL3 : mA ≤ mL3 := by
  unfold mL3
  calc mA = 1 * mA := (one_mul _).symm
    _ ≤ ((2 * Q_MSG : Nat) : ℝ≥0∞) * mA :=
        mul_le_mul' (by exact_mod_cast (show 1 ≤ 2 * Q_MSG by decide)) le_rfl

theorem m1_le_mC : m1 ≤ mC := by
  unfold m1 mC
  exact add_le_add (fr_le_fr (by positivity) (by positivity) (by norm_num)) le_rfl

theorem mC_le_mA : mC ≤ mA := by
  unfold mC mA
  exact add_le_add (fr_le_fr (by positivity) (by positivity) (by norm_num))
    (fr_le_fr (by positivity) (by positivity) (by norm_num))

theorem mS_le_mA : mS ≤ mA := by
  unfold mS mA
  refine le_trans ?_ le_self_add
  exact fr_le_fr (by positivity) (by positivity) (by norm_num)

private theorem mA_le_inv2_127 : mA ≤ fr 1 (2 ^ 127) := by
  unfold mA
  rw [fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by norm_num)

private theorem mA_sq_le : mA * mA ≤ fr 1 (2 ^ 254) := by
  refine (mul_le_mul' mA_le_inv2_127 mA_le_inv2_127).trans ?_
  unfold fr
  simp only [Nat.cast_one, one_div]
  rw [← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← Nat.cast_mul]
  exact le_of_eq (congrArg (fun n : ℕ => ((n : ℝ≥0∞))⁻¹) (by norm_num))

private theorem mL3_sq_le : mL3 * mL3 ≤ fr ((2 * Q_MSG) ^ 2) (2 ^ 254) := by
  have h1 : mL3 * mL3 = ((2 * Q_MSG : Nat) : ℝ≥0∞) * ((2 * Q_MSG : Nat) : ℝ≥0∞) * (mA * mA) := by
    unfold mL3; ring
  rw [h1]
  refine (mul_le_mul' le_rfl mA_sq_le).trans ?_
  unfold fr
  rw [← Nat.cast_mul, ← pow_two, Nat.cast_one, one_div, div_eq_mul_inv]

theorem mA_add_mL3_sq_le_c2899 : mA + mL3 * mL3 ≤ c2899 := by
  refine le_trans (add_le_add le_rfl mL3_sq_le) ?_
  unfold mA c2899 cNum cDen Q_MSG
  rw [add_assoc, fr_add (by positivity) (by positivity), fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by norm_num)

theorem mW_add_mL3_sq_le_c2899 : mW + mL3 * mL3 ≤ c2899 := by
  refine le_trans (add_le_add le_rfl mL3_sq_le) ?_
  unfold mW c2899 cNum cDen Q_MSG
  rw [fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by norm_num)

theorem mC_add_mC_le_c2899 : mC + mC ≤ c2899 := by
  unfold mC c2899 cNum cDen
  rw [show fr 1 (134 * 2 ^ 121) + fr 1 (2 ^ 185) + (fr 1 (134 * 2 ^ 121) + fr 1 (2 ^ 185)) =
      (fr 1 (134 * 2 ^ 121) + fr 1 (134 * 2 ^ 121)) + (fr 1 (2 ^ 185) + fr 1 (2 ^ 185)) by ring]
  rw [fr_add (by positivity) (by positivity), fr_add (by positivity) (by positivity),
    fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by norm_num)

theorem mS_add_m1_le_c2899 : mS + m1 ≤ c2899 := by
  unfold mS m1 c2899 cNum cDen
  rw [← add_assoc, fr_add (by positivity) (by positivity), fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by norm_num)

theorem mA_add_mA_sq_le_c2899 : mA + mA * mA ≤ c2899 := by
  refine le_trans (add_le_add le_rfl mA_sq_le) ?_
  unfold mA c2899 cNum cDen
  rw [add_assoc, fr_add (by positivity) (by positivity), fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by norm_num)

theorem mA_le_c2899 : mA ≤ c2899 := le_trans le_self_add mA_add_mA_sq_le_c2899

theorem mS_le_c2899 : mS ≤ c2899 := mS_le_mA.trans mA_le_c2899

theorem mW_add_mA_sq_le_c2899 : mW + mA * mA ≤ c2899 := by
  refine le_trans (add_le_add le_rfl mA_sq_le) ?_
  unfold mW c2899 cNum cDen
  rw [fr_add (by positivity) (by positivity)]
  exact fr_le_fr (by positivity) (by positivity) (by norm_num)

/-! ### 3. Uniform point-mass lemmas for seeds, keys, and sites -/

theorem probEvent_uniform_bitVec128_eq (g : BitVec 128) :
    Pr[fun x : BitVec 128 => x = g | ($ᵗ BitVec 128 : ProbComp (BitVec 128))] ≤ mS := by
  unfold mS
  refine (probEvent_uniform_toNat_le 128 (fun n => n = g.toNat) (fun x => x = g)
    (fun x hx => hx ▸ rfl)).trans ?_
  have hc : ((Finset.range (2 ^ 128)).filter (fun n => n = g.toNat)).card ≤ 1 := by
    refine le_trans (Finset.card_le_card (t := {g.toNat}) ?_) (by simp)
    intro n hn; simp only [Finset.mem_filter] at hn; simp [hn.2]
  exact fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right _ hc)

theorem probEvent_uniform_seedNode_eq (g : Node) :
    Pr[fun x : BitVec 128 => seedNode x = g | ($ᵗ BitVec 128 : ProbComp (BitVec 128))] ≤ mS := by
  refine (probEvent_mono fun x _ hx => ?_).trans (probEvent_uniform_bitVec128_eq (nodeLo g))
  have h := congrArg nodeLo hx
  rwa [seedNode, nodeLo_mkNode] at h

theorem probEvent_uniform_skPrfOf_eq (g : BitVec 128) :
    Pr[fun sk : SecretKey => skPrfOf sk = g | ($ᵗ SecretKey : ProbComp SecretKey)] ≤ mS :=
  probEvent_uniform_pkRootOf_le g

theorem probEvent_uniform_skSeedOf_eq (g : BitVec 128) :
    Pr[fun sk : SecretKey => skSeedOf sk = g | ($ᵗ SecretKey : ProbComp SecretKey)] ≤ mS := by
  unfold mS
  refine (probEvent_uniform_toNat_le 256 (fun n => n / 2 ^ 128 = g.toNat)
    (fun sk => skSeedOf sk = g) ?_).trans ?_
  · intro sk hsk
    have := congrArg BitVec.toNat hsk
    rw [skSeedOf, toNat_extract] at this
    have hlt : sk.toNat / 2 ^ 128 < 2 ^ 128 := by
      have h256 : sk.toNat < 2 ^ 128 * 2 ^ 128 := by
        simpa only [← pow_add] using sk.isLt
      exact Nat.div_lt_of_lt_mul h256
    rwa [Nat.mod_eq_of_lt hlt] at this
  · have h256 : (2 : Nat) ^ 256 = 2 ^ 128 * 2 ^ 128 := by rw [← pow_add]
    have hc := card_range_mul_filter (2 ^ 128) (fun _ => True) (fun q => q = g.toNat) (2 ^ 128)
    rw [← h256, card_true] at hc
    have h1 : ((Finset.range (2 ^ 128)).filter (fun q => q = g.toNat)).card ≤ 1 := by
      refine le_trans (Finset.card_le_card (t := {g.toNat}) ?_) (by simp)
      intro n hn; simp only [Finset.mem_filter] at hn; simp [hn.2]
    have hcard : ((Finset.range (2 ^ 256)).filter (fun n => n / 2 ^ 128 = g.toNat)).card ≤ 2 ^ 128 := by
      have heq : ((Finset.range (2 ^ 256)).filter (fun n => n / 2 ^ 128 = g.toNat)).card =
          ((Finset.range (2 ^ 256)).filter (fun n => True ∧ n / 2 ^ 128 = g.toNat)).card := by
        simp
      rw [heq, hc]
      calc 2 ^ 128 * ((Finset.range (2 ^ 128)).filter (fun q => q = g.toNat)).card
          ≤ 2 ^ 128 * 1 := Nat.mul_le_mul_left _ h1
        _ = 2 ^ 128 := Nat.mul_one _
    refine (fr_le_fr (by positivity) (by positivity) (Nat.mul_le_mul_right _ hcard)).trans ?_
    apply fr_le_fr (by positivity) (by positivity)
    rw [h256]; ring_nf; exact le_rfl

/-- Per-site upper bound on the point mass of `siteRed s`. -/
noncomputable def siteRedBound : Site → ℝ≥0∞
  | .bgsLeafChain _ _ _ _ step => if step.val = 0 then m1 else mC
  | .bgsLeaf .. => mC
  | .bgsEdgeChain .. => mC
  | .bgsNode _ _ _ depth _ => if depth.val = 0 then mA else mC
  | .bgsMerkle .. => mA
  | .htF _ _ _ _ step => if step.val = 0 then m1 else mC
  | .htLeaf .. => mA
  | .htH .. => mA

theorem siteRedBound_le_mA (s : Site) : siteRedBound s ≤ mA := by
  cases s with
  | bgsLeafChain _ _ _ _ step => simp only [siteRedBound]; split_ifs <;> [exact m1_le_mC.trans mC_le_mA; exact mC_le_mA]
  | bgsLeaf => exact mC_le_mA
  | bgsEdgeChain => exact mC_le_mA
  | bgsNode _ _ _ depth _ => simp only [siteRedBound]; split_ifs <;> [exact le_rfl; exact mC_le_mA]
  | bgsMerkle => exact le_rfl
  | htF _ _ _ _ step => simp only [siteRedBound]; split_ifs <;> [exact m1_le_mC.trans mC_le_mA; exact mC_le_mA]
  | htLeaf => exact le_rfl
  | htH => exact le_rfl

theorem probEvent_siteRed_le (s : Site) (g : Node) :
    Pr[fun x : BitVec 256 => siteRed s x = g | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      siteRedBound s := by
  cases s with
  | bgsLeafChain _ _ _ _ step =>
    simp only [siteRed, siteRedBound]; split_ifs
    · exact probEvent_uniform_step1NodeOf_le g
    · exact probEvent_uniform_chainNodeOf_le g
  | bgsLeaf => exact probEvent_uniform_chainNodeOf_le g
  | bgsEdgeChain => exact probEvent_uniform_chainNodeOf_le g
  | bgsNode _ _ _ depth _ =>
    simp only [siteRed, siteRedBound]; split_ifs
    · exact probEvent_uniform_merkleNodeOf_le g
    · exact probEvent_uniform_chainNodeOf_le g
  | bgsMerkle => exact probEvent_uniform_merkleNodeOf_le g
  | htF _ _ _ _ step =>
    simp only [siteRed, siteRedBound]; split_ifs
    · exact probEvent_uniform_step1NodeOf_le g
    · exact probEvent_uniform_chainNodeOf_le g
  | htLeaf => exact probEvent_uniform_merkleNodeOf_le g
  | htH => exact probEvent_uniform_merkleNodeOf_le g

theorem probEvent_siteSampler_le (r : Fin 208 → Fin Q_MSG) (s : Site) (g : Node) :
    Pr[fun x : BitVec 256 => siteRed s x = g | siteSampler r s] ≤ mL3 := by
  unfold siteSampler
  cases h : l3SiteIdx s with
  | none =>
    exact (probEvent_siteRed_le s g).trans ((siteRedBound_le_mA s).trans mA_le_mL3)
  | some k =>
    refine (probEvent_unifL3Fiber_le (r k) (fun x => siteRed s x = g)).trans ?_
    exact mul_le_mul' le_rfl ((probEvent_siteRed_le s g).trans (siteRedBound_le_mA s))

theorem probEvent_uniform_decodeHWotsFor_le (l p : Nat) (hp : p < htCarryP l) (v : WotsDigits) :
    Pr[fun x : BitVec 256 => decodeHWotsFor l p x = some v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ mW := by
  classical
  have heq : Pr[fun x : BitVec 256 => decodeHWotsFor l p x = some v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      Pr[fun x : BitVec 256 => decodeHWots l x = some v | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
    rw [probEvent_eq_tsum_ite, probEvent_eq_tsum_ite, ← Equiv.tsum_eq (wotsTwist l p hp)]
    refine tsum_congr fun x => ?_
    simp only [probOutput_uniformSample, decodeHWotsFor_wotsTwist l p hp x]
  rw [heq]
  exact probEvent_uniform_decodeHWots_le l v

theorem probEvent_matchesSite_le (s : Site) (v : CircuitVals) :
    Pr[fun y : BitVec 256 => matchesSite v s y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      siteRedBound s := by
  unfold matchesSite
  split_ifs with htop
  · subst htop
    exact (probEvent_uniform_pkRootOf_le _).trans mS_le_mA
  · exact probEvent_siteRed_le s (siteRed s (v.raw s))

/-! ### 4. Structural parent lemmas (EXT-17 secret-padded `Circuit.lean`) -/

theorem signedConsistent_leaf_lt_htN {sd : List GoodDigest}
    {sw : WotsLeaf → Option (Nat × WotsDigits)} (hcons : SignedConsistent sd sw) :
    ∀ w : WotsLeaf, (sw w).isSome → w.leaf.val < htN w.l.val := by
  intro w hw
  obtain ⟨gd, _, heq⟩ := hcons.toDigest w hw
  have hlv : w.leaf.val = (wotsLeafOfPos w.l ⟨gd.pos.toNat, gd.pos.isLt⟩).leaf.val := by
    conv_lhs => rw [heq]
  rw [hlv]
  rcases w with ⟨⟨l, hl⟩, _, _⟩
  have hlCases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hlCases with rfl | rfl | rfl | rfl
  · simp [wotsLeafOfPos, htN, htLeaf, htHeight]
    exact Nat.mod_lt _ (by decide)
  · simp [wotsLeafOfPos, htN, htLeaf, htHeight]
    exact Nat.mod_lt _ (by decide)
  · simp [wotsLeafOfPos, htN, htLeaf, htHeight]
    exact Nat.mod_lt _ (by decide)
  · have hin : gd.pos.toNat < 416 * 2 ^ 28 := by simpa [POS_LIMIT, HT_INST] using gd.inRange
    simp only [wotsLeafOfPos, htN, htLeaf, htHeight, htBitOffset]
    have hdiv : gd.pos.toNat / 2 ^ 28 < 416 := by omega
    rw [Nat.mod_eq_of_lt (by omega : gd.pos.toNat / 2 ^ 28 < 2 ^ 9)]
    exact hdiv

/-- For `bgsLeaf`, if any parent is undisclosed then the guard-end parent (`chainNodeOf`) is undisclosed. -/
theorem bgsLeaf_guardEnd_undisclosed (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits))
    (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner leaf : Fin BGS_T)
    (h : ∃ u ∈ parents (.bgsLeaf pos layer owner leaf), ¬ Disclosed2899 sd sw u) :
    ¬ Disclosed2899 sd sw
      (.inr (.bgsLeafChain pos layer owner leaf ⟨bgsCap BGS_L - 1, by decide⟩)) := by
  intro hgd
  obtain ⟨u, hu, hnot⟩ := h
  unfold parents at hu
  dsimp only at hu
  split_ifs at hu with hlt
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact hnot hgd
    · apply hnot
      rcases hgd with ⟨gd, hmem, hpos, hown, ⟨hlf, _⟩ | ⟨hlast, _⟩⟩
      · simp only [bgsOwnerRootSite, Disclosed2899, ↓reduceIte]
        refine ⟨gd, hmem, hpos, Or.inl ?_, trivial⟩
        unfold openOwner
        have hne : layer.val + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceDIte, Nat.add_sub_cancel]
        exact hlf
      · omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    subst hu
    exact hnot hgd

/-- Every `PairSite` (including EXT-17's secret pad `htLeaf`) has two distinct parents at indices `0` and `1`. -/
theorem pair_site_two_distinct_parents (s : Site) (hs : PairSite s) :
    ∃ u0 u1 : Label,
      (parents s)[0]? = some u0 ∧ (parents s)[1]? = some u1 ∧ u0 ≠ u1 := by
  cases s with
  | bgsNode pos layer owner depth idx =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro h
    simp only [Sum.inr.injEq, Site.bgsEdgeChain.injEq] at h
    have := congrArg Fin.val (eq_of_heq h.2.2.2.2.1)
    dsimp only at this; omega
  | bgsMerkle pos h idx =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro heq
    simp only [Sum.inr.injEq] at heq
    rcases h with ⟨hv, hlt⟩
    cases hv with
    | zero =>
      simp only [bgsMerkleSite, bgsOwnerRootSite, Site.bgsNode.injEq] at heq
      have := congrArg Fin.val heq.2.2.1
      dsimp only at this; omega
    | succ k =>
      simp only [bgsMerkleSite, Site.bgsMerkle.injEq] at heq
      have := congrArg Fin.val (eq_of_heq heq.2.2)
      dsimp only at this; omega
  | htLeaf l tree leaf =>
    have h0 : 0 < htL l.val := by
      rcases l with ⟨_ | _ | _ | _ | n, hl⟩ <;> simp [htL, D_LAYERS] at hl ⊢
    have h1 : 1 < htL l.val := by
      rcases l with ⟨_ | _ | _ | _ | n, hl⟩ <;> simp [htL, D_LAYERS] at hl ⊢
    by_cases hpres : leaf.val < htN l.val
    · refine ⟨htChainLabel l tree leaf ⟨0, h0⟩ (htW l.val - 1) le_rfl,
              htChainLabel l tree leaf ⟨1, h1⟩ (htW l.val - 1) le_rfl, ?_, ?_, ?_⟩
      · rw [parents_htLeaf_present l tree leaf hpres, List.getElem?_map,
          List.getElem?_eq_getElem (by simp [h0])]
        simp
      · rw [parents_htLeaf_present l tree leaf hpres, List.getElem?_map,
          List.getElem?_eq_getElem (by simp [h1])]
        simp
      · intro heq
        have hw : 1 < htW l.val := htW_gt_one' l.val
        have htop : ∀ c : Fin (htL l.val),
            htChainLabel l tree leaf c (htW l.val - 1) le_rfl =
              .inr (.htF l tree leaf c ⟨htW l.val - 2, by omega⟩) := by
          intro c
          have hfn : ∀ st (hst : st ≤ htW l.val - 1) (k : Nat) (hk : k < htW l.val - 1), st = k + 1 →
              htChainLabel l tree leaf c st hst = .inr (.htF l tree leaf c ⟨k, hk⟩) := by
            rintro st hst k hk rfl; rfl
          exact hfn _ _ _ _ (by omega)
        rw [htop, htop] at heq
        simp only [Sum.inr.injEq, Site.htF.injEq] at heq
        have := congrArg Fin.val (eq_of_heq heq.2.2.2.1)
        dsimp only at this; omega
    · refine ⟨.inl (.ht l tree leaf ⟨0, h0⟩), .inl (.ht l tree leaf ⟨1, h1⟩), ?_, ?_, ?_⟩
      · rw [parents_htLeaf_pad l tree leaf hpres]; rfl
      · rw [parents_htLeaf_pad l tree leaf hpres]; rfl
      · intro heq
        simp only [Sum.inl.injEq, Seed.ht.injEq] at heq
        have := congrArg Fin.val (eq_of_heq heq.2.2.2)
        dsimp only at this; omega
  | htH l tree h idx =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro heq
    simp only [Sum.inr.injEq] at heq
    rcases h with ⟨hv, hlt⟩
    cases hv with
    | zero =>
      simp only [htTreeLabel, Site.htLeaf.injEq] at heq
      have := congrArg Fin.val (eq_of_heq heq.2.2)
      dsimp only at this; omega
    | succ k =>
      simp only [htTreeLabel, Site.htH.injEq] at heq
      have := congrArg Fin.val (eq_of_heq heq.2.2.2)
      dsimp only at this; omega
  | _ => exact absurd hs (by simp [PairSite])

theorem honestMsgChild_ne (w : WotsLeaf) : honestMsgChild w 0 ≠ honestMsgChild w 1 := by
  intro heq
  unfold honestMsgChild at heq
  split_ifs at heq with h0
  · simp only [bgsMerkleSite, BGS_U, Nat.reduceSub, Site.bgsMerkle.injEq] at heq
    have := congrArg Fin.val (eq_of_heq heq.2.2)
    dsimp only at this; omega
  · set prevL : Fin D_LAYERS := ⟨w.l.val - 1, by have := w.l.isLt; omega⟩
    have hgt : 1 < htHeight prevL.val := by
      rcases prevL with ⟨_ | _ | _ | _ | n, hp⟩ <;> simp [htHeight, D_LAYERS] at hp ⊢ <;> omega
    have heq' : ∀ (tr : Fin (2 ^ htTreeBits prevL.val)) (lvl : Nat) (hl : lvl ≤ htHeight prevL.val)
        (hpos : 0 < lvl) (a b : Nat) (ha : a < 2 ^ (htHeight prevL.val - lvl))
        (hb : b < 2 ^ (htHeight prevL.val - lvl)),
        htTreeLabel prevL tr lvl a hl ha = htTreeLabel prevL tr lvl b hl hb → a = b := by
      intro tr lvl hl hpos a b ha hb h
      cases lvl with
      | zero => omega
      | succ k =>
        simp only [htTreeLabel, Site.htH.injEq] at h
        exact congrArg Fin.val (eq_of_heq h.2.2.2)
    have := heq' _ (htHeight prevL.val - 1) (Nat.sub_le _ _) (by omega) 0 1 _ _ heq
    omega

/-! ### 5. `sampleRem`, `queryBadO`, and the static one-query cost bound `≤ c2899` -/

/-- Sample the remaining undisclosed secrets (`sk`, undisclosed `sv`, undisclosed `av`) onto `v0`,
    conditioning each undisclosed `l3NodeSite k` on its pre-sampled `H_msg` carry residue `r k`. -/
noncomputable def sampleRem (D : Finset Query) (r : Fin 208 → Fin Q_MSG) (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits)) (v0 : CircuitVals) :
    ProbComp (SecretKey × CircuitVals) := by
  classical
  exact do
    let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
    let sv ← sampleFnOnto ((listSeed D).filter (fun s => !decide (Disclosed2899 sd sw (.inl s))))
      v0.sv ($ᵗ BitVec 128 : ProbComp (BitVec 128))
    let av ← sampleFnOntoD ((listSite D).filter (fun s => !decide (Disclosed2899 sd sw (.inr s))))
      v0.av (siteSampler r)
    return (sk, ⟨sv, av⟩)

@[simp] theorem probFailure_sampleRem (D : Finset Query) (r : Fin 208 → Fin Q_MSG) (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits)) (v0 : CircuitVals) :
    Pr[⊥ | sampleRem D r sd sw v0] = 0 := by
  classical
  simp [sampleRem]

theorem l3Auth1ModV_of_mem_support_sampleRem {D : Finset Query} (hSite : ∀ s : Site, s ∈ domSite D)
    {r : Fin 208 → Fin Q_MSG} {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {v0 : CircuitVals} (hl3 : l3ResConsistent r sd sw v0) {p : SecretKey × CircuitVals}
    (hp : p ∈ support (sampleRem D r sd sw v0)) :
    l3Auth1ModV p.2 = l3ModOfR r := by
  classical
  unfold sampleRem at hp
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  rcases hp with ⟨sk, _, sv, _, av, hav, rfl⟩
  funext leaf3
  unfold l3Auth1ModV l3ModOfR
  split_ifs with hlt
  · set k : Fin 208 := ⟨siblingIdx (leaf3 / 2), by
      have : leaf3 / 2 < 208 := by omega
      unfold siblingIdx; split_ifs <;> omega⟩
    simp only [labelNode, CircuitVals.raw_eq, siteRed]
    change l3ResFn (av (l3NodeSite k)) = (r k).val
    by_cases hdisc : Disclosed2899 sd sw (.inr (l3NodeSite k))
    · have hnot : l3NodeSite k ∉ (listSite D).filter (fun s => !decide (Disclosed2899 sd sw (.inr s))) := by
        simp [List.mem_filter, hdisc]
      rw [sampleFnOntoD_apply_not_mem _ _ _ hnot hav]
      exact hl3 k hdisc
    · have hmem : l3NodeSite k ∈ (listSite D).filter (fun s => !decide (Disclosed2899 sd sw (.inr s))) := by
        rw [List.mem_filter]
        exact ⟨(mem_listSite D _).mpr (hSite _), by simp [hdisc]⟩
      have hsup := sampleFnOntoD_apply_mem_support _ _ _ hmem hav
      rw [siteSampler_l3NodeSite] at hsup
      exact mem_l3Fiber_of_mem_support_unifL3Fiber hsup
  · rfl

/-- Fixed WOTS target `(ctr, cw)` determined solely by `wotsRaw w`. -/
noncomputable def wotsTarget (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (w : WotsLeaf) :
    Option (Nat × WotsDigits) :=
  firstSome (decodeHWots w.l.val) (htSearchCap M_WOTS w.l.val)
    (vecPrefix (htSearchCap M_WOTS w.l.val) (htSearchCap_le M_WOTS w.l.val) (wotsRaw w))

/-- Per-query non-`H_msg` bad event (checked on fresh `y` and secrets `(sk, v)`). -/
def queryBadO (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256) (sd : List GoodDigest)
    (sw : WotsLeaf → Option (Nat × WotsDigits)) (q : Query) (y : BitVec 256)
    (sk : SecretKey) (v : CircuitVals) : Prop :=
  match frame q with
  | some (s, xs) => UndisclosedParentsMatch v sd sw s xs ∨ matchesSite v s y
  | none =>
    if queryTag q = TAG_PRF then extractSkSeed q = skSeedOf sk
    else if queryTag q = TAG_PRF_MSG then extractSkPrf q = skPrfOf sk
    else
      match wotsFrame q with
      | some (w, _, lt, rt) =>
          (sw w = none ∧ (lt, rt) = honestMsgPair v w) ∨
          (match wotsTarget wotsRaw w with
           | some (_, cw0) => decodeHWotsFor w.l.val (wotsCarryTarget v w) y = some cw0
           | none => False)
      | none => False

theorem probEvent_of_evalSPMF_eq {α : Type} {m₁ m₂ : ProbComp α} (h : 𝒮[m₁] = 𝒮[m₂]) (P : α → Prop) :
    Pr[P | m₁] = Pr[P | m₂] := by
  classical
  rw [probEvent_eq_tsum_ite, probEvent_eq_tsum_ite]
  refine tsum_congr fun x => ?_
  have ho : Pr[= x | m₁] = Pr[= x | m₂] := by
    change (evalSPMF m₁).toPMF (some x) = (evalSPMF m₂).toPMF (some x)
    rw [h]
  simp [ho]

theorem probEvent_comp_of_bind_eq {α β : Type} {m : ProbComp α} {m' : ProbComp β}
    {f : α → β} (h : 𝒮[m >>= fun x => pure (f x)] = 𝒮[m']) (Q : β → Prop) :
    Pr[fun x => Q (f x) | m] = Pr[Q | m'] := by
  classical
  have h1 : Pr[fun x => Q (f x) | m] = Pr[Q | m >>= fun x => pure (f x)] := by
    rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
    refine tsum_congr fun x => ?_
    by_cases hx : Q (f x) <;> simp [hx]
  rw [h1]
  exact probEvent_of_evalSPMF_eq h Q

private theorem probEvent_sampleRem_seed {D : Finset Query} (hSeed : ∀ s : Seed, s ∈ domSeed D)
    {r : Fin 208 → Fin Q_MSG} {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {v0 : CircuitVals} {s : Seed} (hnot : ¬ Disclosed2899 sd sw (.inl s)) (g : Node) :
    Pr[fun p : SecretKey × CircuitVals => labelNode p.2 (.inl s) = g | sampleRem D r sd sw v0] ≤ mS := by
  classical
  have hmem : s ∈ (listSeed D).filter (fun s' => !decide (Disclosed2899 sd sw (.inl s'))) := by
    rw [List.mem_filter]; exact ⟨(mem_listSeed D s).mpr (hSeed s), by simp [hnot]⟩
  have hnd : ((listSeed D).filter (fun s' => !decide (Disclosed2899 sd sw (.inl s')))).Nodup :=
    (listSeed_nodup D).filter _
  have hlaw : 𝒮[sampleRem D r sd sw v0 >>= fun p => pure (p.2.sv s)] = 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128))] := by
    unfold sampleRem; simp only [bind_assoc, pure_bind]
    rw [evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
    trans 𝒮[sampleFnOnto ((listSeed D).filter (fun s' => !decide (Disclosed2899 sd sw (.inl s'))))
        v0.sv ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv => pure (sv s)]
    · apply evalSPMF_bind_congr' _; intro sv
      exact evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOntoD _ _ _ (probFailure_siteSampler r)) _
    · exact sampleFnOnto_eval_one _ hnd v0.sv _ (by simp) hmem
  simp only [labelNode]
  rw [probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => p.2.sv s) hlaw (fun x => seedNode x = g)]
  exact probEvent_uniform_seedNode_eq g

private theorem probEvent_sampleRem_site {D : Finset Query} (hSite : ∀ s : Site, s ∈ domSite D)
    {r : Fin 208 → Fin Q_MSG} {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {v0 : CircuitVals} {s : Site} (hnot : ¬ Disclosed2899 sd sw (.inr s))
    (hnotL3 : l3SiteIdx s = none) (g : Node) :
    Pr[fun p : SecretKey × CircuitVals => labelNode p.2 (.inr s) = g | sampleRem D r sd sw v0] ≤
      siteRedBound s := by
  classical
  have hmem : s ∈ (listSite D).filter (fun s' => !decide (Disclosed2899 sd sw (.inr s'))) := by
    rw [List.mem_filter]; exact ⟨(mem_listSite D s).mpr (hSite s), by simp [hnot]⟩
  have hnd : ((listSite D).filter (fun s' => !decide (Disclosed2899 sd sw (.inr s')))).Nodup :=
    (listSite_nodup D).filter _
  have hlaw : 𝒮[sampleRem D r sd sw v0 >>= fun p => pure (p.2.av s)] = 𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
    unfold sampleRem; simp only [bind_assoc, pure_bind]
    rw [evalSPMF_bind_const_of_probFailure_zero _ (by simp),
      evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ (by simp))]
    rw [sampleFnOntoD_eval_one _ hnd v0.av (siteSampler r) (probFailure_siteSampler r) hmem,
      siteSampler_of_none r hnotL3]
  simp only [labelNode, CircuitVals.raw_eq]
  rw [probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => p.2.av s) hlaw (fun x => siteRed s x = g)]
  exact probEvent_siteRed_le s g

private theorem probEvent_prod_le {α β : Type} (m1 : ProbComp α) (m2 : ProbComp β)
    (P : α → Prop) (Q : β → Prop) (b1 b2 : ℝ≥0∞) (h1 : Pr[P | m1] ≤ b1) (h2 : Pr[Q | m2] ≤ b2) :
    Pr[fun p : α × β => P p.1 ∧ Q p.2 | m1 >>= fun x => m2 >>= fun y => pure (x, y)] ≤ b1 * b2 := by
  classical
  rw [probEvent_bind_eq_tsum]
  have hterm : ∀ x, Pr[= x | m1] * Pr[fun p : α × β => P p.1 ∧ Q p.2 | m2 >>= fun y => pure (x, y)] ≤
      (if P x then Pr[= x | m1] else 0) * b2 := by
    intro x
    by_cases hx : P x
    · rw [if_pos hx]
      refine mul_le_mul' le_rfl ?_
      have : Pr[fun p : α × β => P p.1 ∧ Q p.2 | m2 >>= fun y => pure (x, y)] = Pr[Q | m2] := by
        rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
        refine tsum_congr fun y => by by_cases hy : Q y <;> simp [hx, hy]
      rw [this]; exact h2
    · rw [if_neg hx, zero_mul]
      have : Pr[fun p : α × β => P p.1 ∧ Q p.2 | m2 >>= fun y => pure (x, y)] = 0 := by
        rw [probEvent_bind_eq_tsum]
        refine ENNReal.tsum_eq_zero.mpr fun y => by simp [hx]
      rw [this, mul_zero]
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_right, ← probEvent_eq_tsum_ite]
  exact mul_le_mul' h1 le_rfl

private theorem probEvent_sampleRem_two_labels {D : Finset Query}
    (hSite : ∀ s : Site, s ∈ domSite D) (hSeed : ∀ s : Seed, s ∈ domSeed D)
    {r : Fin 208 → Fin Q_MSG} {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)}
    {v0 : CircuitVals} {u0 u1 : Label} (hne : u0 ≠ u1)
    (hn0 : ¬ Disclosed2899 sd sw u0) (hn1 : ¬ Disclosed2899 sd sw u1) (g0 g1 : Node) :
    Pr[fun p : SecretKey × CircuitVals => labelNode p.2 u0 = g0 ∧ labelNode p.2 u1 = g1 |
      sampleRem D r sd sw v0] ≤ mL3 * mL3 := by
  classical
  have hndS := (listSeed_nodup D).filter (fun s' => !decide (Disclosed2899 sd sw (.inl s')))
  have hndA := (listSite_nodup D).filter (fun s' => !decide (Disclosed2899 sd sw (.inr s')))
  have hmemS : ∀ s, ¬ Disclosed2899 sd sw (.inl s) →
      s ∈ (listSeed D).filter (fun s' => !decide (Disclosed2899 sd sw (.inl s'))) := fun s hs => by
    rw [List.mem_filter]; exact ⟨(mem_listSeed D s).mpr (hSeed s), by simp [hs]⟩
  have hmemA : ∀ s, ¬ Disclosed2899 sd sw (.inr s) →
      s ∈ (listSite D).filter (fun s' => !decide (Disclosed2899 sd sw (.inr s'))) := fun s hs => by
    rw [List.mem_filter]; exact ⟨(mem_listSite D s).mpr (hSite s), by simp [hs]⟩
  have hmix : ∀ (s0 : Seed) (s1 : Site) (hs0 : ¬ Disclosed2899 sd sw (.inl s0))
      (hs1 : ¬ Disclosed2899 sd sw (.inr s1)),
      𝒮[sampleRem D r sd sw v0 >>= fun p => pure (p.2.sv s0, p.2.av s1)] =
        𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun x =>
          siteSampler r s1 >>= fun y => pure (x, y)] := by
    intro s0 s1 hs0 hs1
    unfold sampleRem; simp only [bind_assoc, pure_bind]
    rw [evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
    trans 𝒮[(sampleFnOnto ((listSeed D).filter (fun s' => !decide (Disclosed2899 sd sw (.inl s'))))
        v0.sv ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv => pure (sv s0)) >>= fun x =>
        (sampleFnOntoD ((listSite D).filter (fun s' => !decide (Disclosed2899 sd sw (.inr s'))))
        v0.av (siteSampler r) >>= fun av => pure (av s1)) >>= fun y =>
        pure (x, y)]
    · simp only [bind_assoc, pure_bind]
    · rw [evalSPMF_bind_left (sampleFnOnto_eval_one _ hndS v0.sv _ (by simp) (hmemS s0 hs0))]
      apply evalSPMF_bind_congr' _; intro x
      exact evalSPMF_bind_left
        (sampleFnOntoD_eval_one _ hndA v0.av (siteSampler r) (probFailure_siteSampler r) (hmemA s1 hs1)) _
  cases u0 with
  | inl s0 =>
    cases u1 with
    | inl s1 =>
      have hne' : s0 ≠ s1 := fun h => hne (h ▸ rfl)
      have hlaw : 𝒮[sampleRem D r sd sw v0 >>= fun p => pure (p.2.sv s0, p.2.sv s1)] =
          𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun x =>
            ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun y => pure (x, y)] := by
        unfold sampleRem; simp only [bind_assoc, pure_bind]
        rw [evalSPMF_bind_const_of_probFailure_zero _ (by simp)]
        trans 𝒮[sampleFnOnto ((listSeed D).filter (fun s' => !decide (Disclosed2899 sd sw (.inl s'))))
            v0.sv ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun sv => pure (sv s0, sv s1)]
        · apply evalSPMF_bind_congr' _; intro sv
          exact evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOntoD _ _ _ (probFailure_siteSampler r)) _
        · exact sampleFnOnto_eval_two _ hndS v0.sv _ (by simp) (hmemS s0 hn0) (hmemS s1 hn1) hne'
      simp only [labelNode]
      rw [probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => (p.2.sv s0, p.2.sv s1)) hlaw
        (fun q => seedNode q.1 = g0 ∧ seedNode q.2 = g1)]
      exact probEvent_prod_le _ _ _ _ mL3 mL3
        ((probEvent_uniform_seedNode_eq g0).trans (mS_le_mA.trans mA_le_mL3))
        ((probEvent_uniform_seedNode_eq g1).trans (mS_le_mA.trans mA_le_mL3))
    | inr s1 =>
      simp only [labelNode, CircuitVals.raw_eq]
      rw [probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => (p.2.sv s0, p.2.av s1))
        (hmix s0 s1 hn0 hn1) (fun q => seedNode q.1 = g0 ∧ siteRed s1 q.2 = g1)]
      exact probEvent_prod_le _ _ _ _ mL3 mL3
        ((probEvent_uniform_seedNode_eq g0).trans (mS_le_mA.trans mA_le_mL3))
        (probEvent_siteSampler_le r s1 g1)
  | inr s0 =>
    cases u1 with
    | inl s1 =>
      have hev : (fun p : SecretKey × CircuitVals => labelNode p.2 (.inr s0) = g0 ∧ labelNode p.2 (.inl s1) = g1) =
          (fun p : SecretKey × CircuitVals => seedNode (p.2.sv s1) = g1 ∧ siteRed s0 (p.2.av s0) = g0) := by
        funext p; exact propext and_comm
      rw [hev, probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => (p.2.sv s1, p.2.av s0))
        (hmix s1 s0 hn1 hn0) (fun q => seedNode q.1 = g1 ∧ siteRed s0 q.2 = g0)]
      exact probEvent_prod_le _ _ _ _ mL3 mL3
        ((probEvent_uniform_seedNode_eq g1).trans (mS_le_mA.trans mA_le_mL3))
        (probEvent_siteSampler_le r s0 g0)
    | inr s1 =>
      have hne' : s0 ≠ s1 := fun h => hne (h ▸ rfl)
      have hlaw : 𝒮[sampleRem D r sd sw v0 >>= fun p => pure (p.2.av s0, p.2.av s1)] =
          𝒮[siteSampler r s0 >>= fun x => siteSampler r s1 >>= fun y => pure (x, y)] := by
        unfold sampleRem; simp only [bind_assoc, pure_bind]
        rw [evalSPMF_bind_const_of_probFailure_zero _ (by simp),
          evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ (by simp))]
        exact sampleFnOntoD_eval_two _ hndA v0.av (siteSampler r) (probFailure_siteSampler r)
          (hmemA s0 hn0) (hmemA s1 hn1) hne'
      simp only [labelNode, CircuitVals.raw_eq]
      rw [probEvent_comp_of_bind_eq (f := fun p : SecretKey × CircuitVals => (p.2.av s0, p.2.av s1)) hlaw
        (fun q => siteRed s0 q.1 = g0 ∧ siteRed s1 q.2 = g1)]
      exact probEvent_prod_le _ _ _ _ mL3 mL3
        (probEvent_siteSampler_le r s0 g0)
        (probEvent_siteSampler_le r s1 g1)

private theorem probEvent_sampleRem_sk {D : Finset Query} {r : Fin 208 → Fin Q_MSG}
    {sd : List GoodDigest} {sw : WotsLeaf → Option (Nat × WotsDigits)} {v0 : CircuitVals}
    (P : SecretKey → Prop) :
    Pr[fun p : SecretKey × CircuitVals => P p.1 | sampleRem D r sd sw v0] =
      Pr[P | ($ᵗ SecretKey : ProbComp SecretKey)] := by
  classical
  have hlaw : 𝒮[sampleRem D r sd sw v0 >>= fun p => pure p.1] = 𝒮[($ᵗ SecretKey : ProbComp SecretKey)] := by
    unfold sampleRem; simp only [bind_assoc, pure_bind]
    trans 𝒮[($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => pure sk]
    · apply evalSPMF_bind_congr' _; intro sk
      rw [evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOnto _ _ _ (by simp)),
        evalSPMF_bind_const_of_probFailure_zero _ (probFailure_sampleFnOntoD _ _ _ (probFailure_siteSampler r))]
    · simp
  exact probEvent_comp_of_bind_eq (f := Prod.fst) hlaw P

private theorem probEvent_fst_le {α : Type} (m : ProbComp α) (hm : Pr[⊥ | m] = 0)
    (P : BitVec 256 → Prop) (b : ℝ≥0∞)
    (hb : Pr[P | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤ b) :
    Pr[fun p : BitVec 256 × α => P p.1 |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => m >>= fun a => pure (y, a)] ≤ b := by
  classical
  rw [probEvent_bind_eq_tsum]
  have hterm : ∀ y, Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] *
      Pr[fun p : BitVec 256 × α => P p.1 | m >>= fun a => pure (y, a)] =
      if P y then Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] else 0 := by
    intro y
    by_cases hy : P y
    · rw [if_pos hy]
      have h1 : Pr[fun p : BitVec 256 × α => P p.1 | m >>= fun a => pure (y, a)] = 1 := by
        rw [probEvent_bind_eq_tsum]
        have : ∀ a, Pr[= a | m] * Pr[fun p : BitVec 256 × α => P p.1 | (pure (y, a) : ProbComp _)] = Pr[= a | m] :=
          fun a => by rw [probEvent_pure]; simp [hy]
        simp_rw [this]
        rw [tsum_probOutput_eq_sub, hm, tsub_zero]
      rw [h1, mul_one]
    · rw [if_neg hy]
      have h0 : Pr[fun p : BitVec 256 × α => P p.1 | m >>= fun a => pure (y, a)] = 0 := by
        rw [probEvent_bind_eq_tsum]
        refine ENNReal.tsum_eq_zero.mpr fun a => by
          change Pr[= a | m] * Pr[fun p : BitVec 256 × α => P p.1 | (pure (y, a) : ProbComp _)] = 0
          rw [probEvent_pure]; simp [hy]
      rw [h0, mul_zero]
  simp_rw [hterm, ← probEvent_eq_tsum_ite]
  exact hb

private theorem probEvent_snd_le {α : Type} (m : ProbComp α) (Q : α → Prop) (b : ℝ≥0∞)
    (hb : Pr[Q | m] ≤ b) :
    Pr[fun p : BitVec 256 × α => Q p.2 |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => m >>= fun a => pure (y, a)] ≤ b := by
  classical
  rw [probEvent_bind_eq_tsum]
  have hterm : ∀ y, Pr[fun p : BitVec 256 × α => Q p.2 | m >>= fun a => pure (y, a)] = Pr[Q | m] := by
    intro y
    rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
    refine tsum_congr fun a => by by_cases ha : Q a <;> simp [ha]
  simp_rw [hterm, ENNReal.tsum_mul_right]
  have h1 : ∑' y, Pr[= y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = 1 := by
    rw [tsum_probOutput_eq_sub, probFailure_uniformSample, tsub_zero]
  rw [h1, one_mul]
  exact hb

private theorem probEvent_matchesSite_joint_le (D : Finset Query) (r : Fin 208 → Fin Q_MSG)
    (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) (v0 : CircuitVals) (s : Site) :
    Pr[fun p : BitVec 256 × SecretKey × CircuitVals => matchesSite p.2.2 s p.1 |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        sampleRem D r sd sw v0 >>= fun sv => pure (y, sv)] ≤ siteRedBound s := by
  classical
  have hswap : 𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
      sampleRem D r sd sw v0 >>= fun sv => pure (y, sv)] =
      𝒮[sampleRem D r sd sw v0 >>= fun sv =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (y, sv)] :=
    evalSPMF_bind_bind_swap _ _ _
  rw [probEvent_of_evalSPMF_eq hswap]
  rw [probEvent_bind_eq_tsum]
  have hterm : ∀ sv : SecretKey × CircuitVals,
      Pr[= sv | sampleRem D r sd sw v0] *
        Pr[fun p : BitVec 256 × SecretKey × CircuitVals => matchesSite p.2.2 s p.1 |
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (y, sv)] ≤
      Pr[= sv | sampleRem D r sd sw v0] * siteRedBound s := by
    intro sv
    refine mul_le_mul' le_rfl ?_
    have hpe : Pr[fun p : BitVec 256 × SecretKey × CircuitVals => matchesSite p.2.2 s p.1 |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (y, sv)] =
        Pr[fun y : BitVec 256 => matchesSite sv.2 s y | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
      rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
      refine tsum_congr fun y => by by_cases hy : matchesSite sv.2 s y <;> simp [hy]
    rw [hpe]
    exact probEvent_matchesSite_le s sv.2
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_sub, probFailure_sampleRem, tsub_zero, one_mul]

private theorem probEvent_decodeHWotsFor_joint_le (D : Finset Query) (r : Fin 208 → Fin Q_MSG)
    (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) (v0 : CircuitVals)
    (w : WotsLeaf) (cw0 : WotsDigits) :
    Pr[fun p : BitVec 256 × SecretKey × CircuitVals =>
        decodeHWotsFor w.l.val (wotsCarryTarget p.2.2 w) p.1 = some cw0 |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        sampleRem D r sd sw v0 >>= fun sv => pure (y, sv)] ≤ mW := by
  classical
  have hswap : 𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
      sampleRem D r sd sw v0 >>= fun sv => pure (y, sv)] =
      𝒮[sampleRem D r sd sw v0 >>= fun sv =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (y, sv)] :=
    evalSPMF_bind_bind_swap _ _ _
  rw [probEvent_of_evalSPMF_eq hswap]
  rw [probEvent_bind_eq_tsum]
  have hterm : ∀ sv : SecretKey × CircuitVals,
      Pr[= sv | sampleRem D r sd sw v0] *
        Pr[fun p : BitVec 256 × SecretKey × CircuitVals =>
            decodeHWotsFor w.l.val (wotsCarryTarget p.2.2 w) p.1 = some cw0 |
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (y, sv)] ≤
      Pr[= sv | sampleRem D r sd sw v0] * mW := by
    intro sv
    refine mul_le_mul' le_rfl ?_
    have hpe : Pr[fun p : BitVec 256 × SecretKey × CircuitVals =>
          decodeHWotsFor w.l.val (wotsCarryTarget p.2.2 w) p.1 = some cw0 |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y => pure (y, sv)] =
        Pr[fun y : BitVec 256 => decodeHWotsFor w.l.val (wotsCarryTarget sv.2 w) y = some cw0 |
          ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
      rw [probEvent_bind_eq_tsum, probEvent_eq_tsum_ite]
      refine tsum_congr fun y => by
        by_cases hy : decodeHWotsFor w.l.val (wotsCarryTarget sv.2 w) y = some cw0 <;> simp [hy]
    rw [hpe]
    exact probEvent_uniform_decodeHWotsFor_le w.l.val (wotsCarryTarget sv.2 w) (wotsCarryTarget_lt sv.2 w) cw0
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_right, tsum_probOutput_eq_sub, probFailure_sampleRem, tsub_zero, one_mul]

private theorem probEvent_parentHit_le
    (D : Finset Query) (hSite : ∀ s : Site, s ∈ domSite D) (hSeed : ∀ s : Seed, s ∈ domSeed D)
    (r : Fin 208 → Fin Q_MSG)
    (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) (hcons : SignedConsistent sd sw)
    (v0 : CircuitVals) (s : Site) (xs : List Node) :
    Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs |
      sampleRem D r sd sw v0] + siteRedBound s ≤ c2899 := by
  have hsingle : ∀ (i : Nat) (u : Label) (b : ℝ≥0∞),
      (parents s)[i]? = some u → ¬ Disclosed2899 sd sw u →
      (∀ g : Node, Pr[fun p : SecretKey × CircuitVals => labelNode p.2 u = g | sampleRem D r sd sw v0] ≤ b) →
      Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs | sampleRem D r sd sw v0] ≤ b := by
    intro i u b hi hnot hbd
    cases hx : xs[i]? with
    | none =>
      have : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs | sampleRem D r sd sw v0] = 0 := by
        rw [probEvent_eq_zero_iff]
        intro p _ hp
        have := hp.2 i u hi hnot
        rw [hx] at this; cases this
      rw [this]; exact bot_le
    | some g =>
      refine (probEvent_mono fun p _ hp => ?_).trans (hbd g)
      have := hp.2 i u hi hnot
      rw [hx, Option.some.injEq] at this
      exact this.symm
  have hpair : PairSite s →
      Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs | sampleRem D r sd sw v0] +
        siteRedBound s ≤ c2899 := by
    intro hp
    have hsw : ∀ w : WotsLeaf, (sw w).isSome → w.leaf.val < htN w.l.val :=
      signedConsistent_leaf_lt_htN hcons
    rcases pair_site_all_or_none sd sw hsw s hp with hall | hnone
    · have h0 : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs | sampleRem D r sd sw v0] = 0 := by
        rw [probEvent_eq_zero_iff]
        intro p _ hpm
        obtain ⟨u, hu, hnot⟩ := hpm.1
        exact hnot (hall u hu)
      rw [h0, zero_add]
      exact (siteRedBound_le_mA s).trans mA_le_c2899
    · obtain ⟨u0, u1, h0, h1, hne⟩ := pair_site_two_distinct_parents s hp
      have hm0 : u0 ∈ parents s := List.mem_of_getElem? h0
      have hm1 : u1 ∈ parents s := List.mem_of_getElem? h1
      have hbd : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs |
          sampleRem D r sd sw v0] ≤ mL3 * mL3 := by
        cases hx0 : xs[0]? with
        | none =>
          have : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs | sampleRem D r sd sw v0] = 0 := by
            rw [probEvent_eq_zero_iff]; intro p _ hpm
            have := hpm.2 0 u0 h0 (hnone u0 hm0); rw [hx0] at this; cases this
          rw [this]; exact bot_le
        | some g0 =>
          cases hx1 : xs[1]? with
          | none =>
            have : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs | sampleRem D r sd sw v0] = 0 := by
              rw [probEvent_eq_zero_iff]; intro p _ hpm
              have := hpm.2 1 u1 h1 (hnone u1 hm1); rw [hx1] at this; cases this
            rw [this]; exact bot_le
          | some g1 =>
            refine (probEvent_mono fun p _ hpm => ?_).trans
              (probEvent_sampleRem_two_labels hSite hSeed hne (hnone u0 hm0) (hnone u1 hm1) g0 g1)
            have e0 := hpm.2 0 u0 h0 (hnone u0 hm0)
            have e1 := hpm.2 1 u1 h1 (hnone u1 hm1)
            rw [hx0, Option.some.injEq] at e0
            rw [hx1, Option.some.injEq] at e1
            exact ⟨e0.symm, e1.symm⟩
      calc Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw s xs | sampleRem D r sd sw v0] +
            siteRedBound s
          ≤ mL3 * mL3 + mA := add_le_add hbd (siteRedBound_le_mA s)
        _ = mA + mL3 * mL3 := add_comm _ _
        _ ≤ c2899 := mA_add_mL3_sq_le_c2899
  cases s with
  | bgsNode => exact hpair trivial
  | bgsMerkle => exact hpair trivial
  | htLeaf => exact hpair trivial
  | htH => exact hpair trivial
  | bgsLeafChain pos layer owner leaf step =>
    by_cases hdisc : Disclosed2899 sd sw (bgsLeafLabel pos layer owner leaf step.val (Nat.le_of_lt step.isLt))
    · have h0 : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw
          (.bgsLeafChain pos layer owner leaf step) xs | sampleRem D r sd sw v0] = 0 := by
        rw [probEvent_eq_zero_iff]; intro p _ hpm
        obtain ⟨u, hu, hnot⟩ := hpm.1
        simp only [parents, List.mem_singleton] at hu; subst hu; exact hnot hdisc
      rw [h0, zero_add]
      exact (siteRedBound_le_mA _).trans mA_le_c2899
    · rcases step with ⟨sv, hsv⟩
      cases sv with
      | zero =>
        have hbd := hsingle 0 (.inl (.bgs pos layer owner leaf)) mS rfl hdisc
          (fun g => probEvent_sampleRem_seed hSeed hdisc g)
        simpa only [siteRedBound, ↓reduceIte] using (add_le_add hbd le_rfl).trans mS_add_m1_le_c2899
      | succ k =>
        have hbd := hsingle 0 (.inr (.bgsLeafChain pos layer owner leaf ⟨k, by omega⟩)) mC rfl hdisc
          (fun g => (probEvent_sampleRem_site hSite hdisc rfl g).trans (by
            simp only [siteRedBound]; split_ifs <;> [exact m1_le_mC; exact le_rfl]))
        simpa only [siteRedBound, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] using
          (add_le_add hbd le_rfl).trans mC_add_mC_le_c2899
  | htF l tree leaf ci step =>
    by_cases hdisc : Disclosed2899 sd sw (htChainLabel l tree leaf ci step.val (by omega))
    · have h0 : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw
          (.htF l tree leaf ci step) xs | sampleRem D r sd sw v0] = 0 := by
        rw [probEvent_eq_zero_iff]; intro p _ hpm
        obtain ⟨u, hu, hnot⟩ := hpm.1
        simp only [parents, List.mem_singleton] at hu; subst hu; exact hnot hdisc
      rw [h0, zero_add]
      exact (siteRedBound_le_mA _).trans mA_le_c2899
    · rcases step with ⟨sv, hsv⟩
      cases sv with
      | zero =>
        have hbd := hsingle 0 (.inl (.ht l tree leaf ci)) mS rfl hdisc
          (fun g => probEvent_sampleRem_seed hSeed hdisc g)
        simpa only [siteRedBound, ↓reduceIte] using (add_le_add hbd le_rfl).trans mS_add_m1_le_c2899
      | succ k =>
        have hbd := hsingle 0 (.inr (.htF l tree leaf ci ⟨k, by omega⟩)) mC rfl hdisc
          (fun g => (probEvent_sampleRem_site hSite hdisc rfl g).trans (by
            simp only [siteRedBound]; split_ifs <;> [exact m1_le_mC; exact le_rfl]))
        simpa only [siteRedBound, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] using
          (add_le_add hbd le_rfl).trans mC_add_mC_le_c2899
  | bgsEdgeChain pos layer owner depth nodeIdx step =>
    by_cases hdisc : Disclosed2899 sd sw (bgsEdgeLabel pos layer owner depth nodeIdx step.val (by omega))
    · have h0 : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw
          (.bgsEdgeChain pos layer owner depth nodeIdx step) xs | sampleRem D r sd sw v0] = 0 := by
        rw [probEvent_eq_zero_iff]; intro p _ hpm
        obtain ⟨u, hu, hnot⟩ := hpm.1
        simp only [parents, List.mem_singleton] at hu; subst hu; exact hnot hdisc
      rw [h0, zero_add]
      exact (siteRedBound_le_mA _).trans mA_le_c2899
    · have hparSite : ∃ ps : Site, bgsEdgeLabel pos layer owner depth nodeIdx step.val (by omega) = .inr ps ∧
          l3SiteIdx ps = none ∧ siteRedBound ps ≤ mC := by
        rcases step with ⟨sv, hsv⟩
        cases sv with
        | zero =>
          unfold bgsEdgeLabel
          split_ifs with h5 hlt
          · exact ⟨_, rfl, rfl, le_rfl⟩
          · exact ⟨_, rfl, rfl, by simp only [siteRedBound]; split_ifs <;> [exact m1_le_mC; exact le_rfl]⟩
          · exact ⟨_, rfl, rfl, by unfold siteRedBound; simp⟩
        | succ k =>
          exact ⟨_, rfl, rfl, le_rfl⟩
      obtain ⟨ps, hps, hnotL3, hpsLe⟩ := hparSite
      have hdisc' : ¬ Disclosed2899 sd sw (.inr ps) := by rwa [← hps]
      have hbd := hsingle 0 (.inr ps) mC (by simp [parents, hps]) hdisc'
        (fun g => (probEvent_sampleRem_site hSite hdisc' hnotL3 g).trans hpsLe)
      exact (add_le_add hbd le_rfl).trans mC_add_mC_le_c2899
  | bgsLeaf pos layer owner leaf =>
    by_cases hex : ∃ u ∈ parents (.bgsLeaf pos layer owner leaf), ¬ Disclosed2899 sd sw u
    · have hgd := bgsLeaf_guardEnd_undisclosed sd sw pos layer owner leaf hex
      have hidx0 : (parents (.bgsLeaf pos layer owner leaf))[0]? =
          some (.inr (.bgsLeafChain pos layer owner leaf ⟨bgsCap BGS_L - 1, by decide⟩)) := by
        unfold parents; dsimp only; split_ifs <;> rfl
      have hbd := hsingle 0 (.inr (.bgsLeafChain pos layer owner leaf ⟨bgsCap BGS_L - 1, by decide⟩)) mC
        hidx0 hgd (fun g => (probEvent_sampleRem_site hSite hgd rfl g).trans (by
          simp only [siteRedBound]; split_ifs <;> [exact m1_le_mC; exact le_rfl]))
      exact (add_le_add hbd le_rfl).trans mC_add_mC_le_c2899
    · have h0 : Pr[fun p : SecretKey × CircuitVals => UndisclosedParentsMatch p.2 sd sw
          (.bgsLeaf pos layer owner leaf) xs | sampleRem D r sd sw v0] = 0 := by
        rw [probEvent_eq_zero_iff]; intro p _ hpm
        exact hex hpm.1
      rw [h0, zero_add]
      exact mC_le_mA.trans mA_le_c2899

/-- **Master per-query cost bound (`≤ c2899`)**. -/
theorem queryBadO_prob_le
    (D : Finset Query) (hSite : ∀ s : Site, s ∈ domSite D) (hSeed : ∀ s : Seed, s ∈ domSeed D)
    (r : Fin 208 → Fin Q_MSG)
    (sd : List GoodDigest) (sw : WotsLeaf → Option (Nat × WotsDigits)) (hcons : SignedConsistent sd sw)
    (v0 : CircuitVals) (wotsRaw : WotsLeaf → Fin M_WOTS → BitVec 256)
    (q : Query) :
    Pr[fun p => queryBadO wotsRaw sd sw q p.1 p.2.1 p.2.2 |
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        sampleRem D r sd sw v0 >>= fun sv => pure (y, sv)] ≤ c2899 := by
  unfold queryBadO
  cases hfr : frame q with
  | some p =>
    rcases p with ⟨s, xs⟩
    refine (probEvent_or_le _ _ _).trans ?_
    have h1 := probEvent_snd_le (sampleRem D r sd sw v0)
      (fun sv => UndisclosedParentsMatch sv.2 sd sw s xs) _ le_rfl
    have h2 := probEvent_matchesSite_joint_le D r sd sw v0 s
    exact (add_le_add h1 h2).trans (probEvent_parentHit_le D hSite hSeed r sd sw hcons v0 s xs)
  | none =>
    split_ifs with hprf hprfMsg
    · refine (probEvent_snd_le (sampleRem D r sd sw v0)
        (fun sv => extractSkSeed q = skSeedOf sv.1) mS ?_).trans mS_le_c2899
      rw [probEvent_sampleRem_sk (fun sk => extractSkSeed q = skSeedOf sk)]
      exact (probEvent_mono fun sk _ h => h.symm).trans (probEvent_uniform_skSeedOf_eq _)
    · refine (probEvent_snd_le (sampleRem D r sd sw v0)
        (fun sv => extractSkPrf q = skPrfOf sv.1) mS ?_).trans mS_le_c2899
      rw [probEvent_sampleRem_sk (fun sk => extractSkPrf q = skPrfOf sk)]
      exact (probEvent_mono fun sk _ h => h.symm).trans (probEvent_uniform_skPrfOf_eq _)
    · cases hwf : wotsFrame q with
      | none =>
        simp
      | some wf =>
        rcases wf with ⟨w, _, lt, rt⟩
        refine (probEvent_or_le _ _ _).trans ?_
        have h1 : Pr[fun p : BitVec 256 × SecretKey × CircuitVals =>
            sw w = none ∧ (lt, rt) = honestMsgPair p.2.2 w |
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
              sampleRem D r sd sw v0 >>= fun sv => pure (y, sv)] ≤ mL3 * mL3 := by
          refine probEvent_snd_le (sampleRem D r sd sw v0)
            (fun sv => sw w = none ∧ (lt, rt) = honestMsgPair sv.2 w) (mL3 * mL3) ?_
          by_cases hnone : sw w = none
          · have hn0 := not_disclosed_honestMsgChild hcons hnone 0
            have hn1 := not_disclosed_honestMsgChild hcons hnone 1
            have hne : (Sum.inr (honestMsgChild w 0) : Label) ≠ Sum.inr (honestMsgChild w 1) :=
              fun h => honestMsgChild_ne w (Sum.inr.inj h)
            refine (probEvent_mono fun sv _ h => ?_).trans
              (probEvent_sampleRem_two_labels hSite hSeed hne hn0 hn1 lt rt)
            have hp := Prod.mk.inj h.2
            exact ⟨hp.1.symm, hp.2.symm⟩
          · have : Pr[fun sv : SecretKey × CircuitVals => sw w = none ∧ (lt, rt) = honestMsgPair sv.2 w |
                sampleRem D r sd sw v0] = 0 := by
              rw [probEvent_eq_zero_iff]; intro _ _ h; exact hnone h.1
            rw [this]; exact bot_le
        have h2 : Pr[fun p : BitVec 256 × SecretKey × CircuitVals =>
            (wotsTarget wotsRaw w).elim False (fun cw => decodeHWotsFor w.l.val (wotsCarryTarget p.2.2 w) p.1 = some cw.2) |
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
              sampleRem D r sd sw v0 >>= fun sv => pure (y, sv)] ≤ mW := by
          cases hwt : wotsTarget wotsRaw w with
          | none => simp
          | some cw =>
            exact probEvent_decodeHWotsFor_joint_le D r sd sw v0 w cw.2
        have h2' : Pr[fun p : BitVec 256 × SecretKey × CircuitVals =>
            (match wotsTarget wotsRaw w with
             | some (_, cw0) => decodeHWotsFor w.l.val (wotsCarryTarget p.2.2 w) p.1 = some cw0
             | none => False) |
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
              sampleRem D r sd sw v0 >>= fun sv => pure (y, sv)] ≤ mW := by
          refine (probEvent_mono fun p _ hp => ?_).trans h2
          cases hwt : wotsTarget wotsRaw w with
          | none => rw [hwt] at hp; exact hp
          | some cw => rw [hwt] at hp; simpa [hwt] using hp
        calc _ ≤ mL3 * mL3 + mW := add_le_add h1 h2'
          _ = mW + mL3 * mL3 := add_comm _ _
          _ ≤ c2899 := mW_add_mL3_sq_le_c2899

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjO2
