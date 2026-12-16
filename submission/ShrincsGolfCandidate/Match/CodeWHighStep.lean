-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWLiveRank
import ShrincsGolfCandidate.Match.CodeWTables

/-! Unclipped first and second moments. The signed differences defining
rankStep are monotone on continuations at the same load, as seen by going
back to the finite positive average. When the target owner is missing,
all leaves have to be opened, so a small group contributes zero. -/

namespace Pair54.Row.Live.High
open ShrincsGolfCandidate.CodeW Finset Local11
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
variable {U q k : ℕ} {s : Bool} {r : Fin 15} {p : Pop}

def step (U : ℕ) (s : Bool) (k : ℕ) (r : Fin 15) (p : Pop) (f : Pop → ℚ) :=
  rankStep U s r p fun x t => x^k * f t

theorem step_eq (hr : r.val < 14) (κ : State q) (f : Pop → ℚ) :
    step U s k r (population κ) f = umean (Sample q r) fun d =>
      portion U s r κ d ^ k * f (population (nextState r κ d)) := by
  rw [step, ← local_rank U s hr, ← localStep_eq U s hr]

theorem mono (hr : r.val < 14) (hp : load p = q) {f g : Pop → ℚ}
    (h : ∀ t, load t = q → f t ≤ g t) :
    step U s k r p f ≤ step U s k r p g := by
  obtain ⟨κ,rfl⟩ := realize p hp
  rw [step_eq hr,step_eq hr]
  exact umean_mono fun d => mul_le_mul_of_nonneg_left (h _ (population_load _))
    (pow_nonneg (portion_bounds _ _ _ _).1 _)

theorem opened_all {κ : State q} {d : Sample q r} {a : Slot r}
    (hr : r.val < 14) (h0 : population κ 0 = 0) (h : accepts U s r κ d a) :
    2^roundL r.val ≤ population κ 0 + population κ 1 := by
  have missing (i) (hi : κ i = 0) : False := by
    have e : 0 < population κ 0 := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    omega
  rw [← group_size]
  refine le_trans ?_ (card_image_le (s := group κ) (f := fun i => (d.2.1 i).val))
  refine le_trans (card_range (2^roundL r.val)).ge ?_
  apply card_le_card
  intro x hx
  have bx := mem_range.mp hx
  suffices ∃ i, κ i ≤ 1 ∧ (d.2.1 i).val = x by
    obtain ⟨i,hi,e⟩ := this
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,e⟩
  let l := tip r d.1 a
  have bl : l < 2 ^ roundL r.val := by simpa [l,tip,hr] using d.1.isLt
  by_contra miss
  have agree : ∀ j ≤ roundL r.val, agr (roundL r.val) j l x := by
    intro j
    induction j with
    | zero => intro _; simp [agr,Nat.div_eq_of_lt bl,Nat.div_eq_of_lt bx]
    | succ j ih =>
      intro hj
      by_contra bad
      rcases h.2 j (by rw [if_pos hr]; omega) with ⟨i,hi,_⟩ | b
      · exact missing i hi
      · exact miss (b.2 x bx (ih (by omega)) bad)
  have e := agree _ le_rfl
  simp only [agr,Nat.sub_self,pow_zero,Nat.div_one] at e
  subst x
  exact miss ((h.1 hr).resolve_left fun ⟨i,hi⟩ => missing i hi)

theorem empty (hr : r.val < 14) (hk : k ≠ 0) (h0 : p 0 = 0)
    (small : p 1 < 2 ^ roundL r.val) (f : Pop → ℚ) : step U s k r p f = 0 := by
  obtain ⟨κ,e⟩ := realize p (q := load p) rfl
  rw [← e] at h0 small ⊢
  rw [step_eq hr]
  have z (d : Sample (load p) r) : portion U s r κ d = 0 := by
    have no (a : Slot r) : ¬ accepts U s r κ d a := by
      intro ha
      have := opened_all hr h0 ha
      omega
    simp [portion,no,umean]
  simp [z,zero_pow hk,umean_const]

def endpoint (k : ℕ) (p : Pop) :=
  if k = 1 then End15.r1 (p 0) else End15.r2 (p 0)

/-- Only positive owner counts or groups big enough to open all leaves
need an actual local bound. A constant upper bound also handles tails. -/
structure Envelope (U q k : ℕ) (s : Bool) (v : ℕ → Pop → ℚ) : Prop where
  last : ∀ p, load p = q → endpoint k p ≤ v 14 p
  row : ∀ r : Fin 15, r.val < 14 → ∀ p, load p = q →
    1 ≤ v r.val p ∨
    (if p 0 = 0 ∧ p 1 < 2 ^ roundL r.val then 0 else step U s k r p (v (r.val+1))) ≤ v r.val p

def zeroScore : Rule := fun _ _ _ => 0

theorem suffix_le {v : ℕ → Pop → ℚ} (h : Envelope U q k s v) (hk : k = 1 ∨ k = 2)
    {n : ℕ} (rs : Fin (n+1) → Fin 15) (order : ∀ i, (rs i).val + n = 14 + i.val)
    (hp : load p = q) : suffix U q s k zeroScore rs (fun _ => 1) p ≤ v (rs 0).val p := by
  induction n generalizing p with
  | zero =>
    have e : rs = fun _ => 14 := funext fun i => Fin.ext (by
      have := order i
      change (rs i).val = 14
      omega)
    rw [e]
    obtain ⟨κ,rfl⟩ := realize p hp
    refine le_trans (le_of_eq ?_) (h.last _ (population_load κ))
    rcases hk with rfl | rfl
    · exact (last_exact U s κ).1
    · exact (last_exact U s κ).2
  | succ n ih =>
    have ha := order 0
    simp only [Fin.val_zero,Nat.add_zero] at ha
    have hr : (rs 0).val < 14 := by omega
    rcases h.row _ hr p hp with one | next
    · exact (chain_bounds U s k (byPop zeroScore) _ rs (representative q p) (fun _ => 1) 1
        (fun _ => ⟨zero_le_one,le_rfl⟩)).2.trans one
    obtain ⟨κ,rfl⟩ := realize p hp
    rw [suffix_rank U s k zeroScore rs hr]
    refine le_trans (mono (U := U) (s := s) (k := k) hr hp
      (f := suffix U q s k zeroScore (fun i => rs i.succ) (fun _ => 1))
      (g := v ((rs 0).val+1)) ?_) ?_
    · intro t ht
      have e : (rs (Fin.succ 0)).val = (rs 0).val+1 := by
        have := order (Fin.succ 0)
        simp only [Fin.val_succ,Fin.val_zero] at this
        omega
      rw [← e]
      exact ih (fun i => rs i.succ) (fun i => by
        have := order i.succ; simp only [Fin.val_succ] at this; omega) ht
    · split at next
      next b =>
        rw [empty hr (by omega) b.1 b.2]
        exact next
      next => exact next

def mix (U q : ℕ) (v : Bool → ℕ → Pop → ℚ) :=
  (3 * seed U (v true 0) q 0 + 5 * seed U (v false 0) q 0) / 8

theorem marginal_le (hu : Lane.Route U) (hk : k = 1 ∨ k = 2)
    {v : Bool → ℕ → Pop → ℚ} (h : ∀ s, Envelope U q k s (v s)) :
    marginal U q k ≤ mix U q v := by
  have lane (s) : seed U (eval U q s k zeroScore fun _ => 1) q 0 ≤ seed U (v s 0) q 0 := by
    rw [← seed_eq hu, ← seed_eq hu]
    refine umean_mono fun d => ?_
    simp only [zero_add]
    exact suffix_le (h s) hk (n := 14) id (fun i => Nat.add_comm _ _) (population_load _)
  rw [moments hu]
  change value U (q := q) k (byPop zeroScore) (fun _ => 1) ≤ _
  rw [value_seed hu,mix]
  exact div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (lane true) (by norm_num))
    (mul_le_mul_of_nonneg_left (lane false) (by norm_num))) (by norm_num)

/-- Uniform local rounding residual. The error is paid once per round
even though rankStep is written with alternating sums. -/
theorem step_error (hr : r.val < 14) (hp : load p = q) {f g : Pop → ℚ}
    {E : ℚ} (hE : 0 ≤ E) (h : ∀ t, load t = q → f t ≤ g t + E) :
    step U s k r p f ≤ step U s k r p g + E := by
  obtain ⟨κ,rfl⟩ := realize p hp
  rw [step_eq hr,step_eq hr]
  have : Nonempty (Branch r) := ⟨origin _⟩
  let _ : NeZero (if r.val < 14 then 1 else 4) := ⟨by split <;> decide⟩
  let _ : NeZero (if r.val < 2 then 512 else 255) := ⟨by split <;> decide⟩
  rw [← umean_const (Sample q r) E, ← umean_add]
  refine umean_mono fun d => ?_
  have b := portion_bounds U s κ d
  refine le_trans (mul_le_mul_of_nonneg_left (h _ (population_load _)) (pow_nonneg b.1 _)) ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left hE (pow_le_one₀ b.1 b.2))

def Fits (U q k : ℕ) (b : ℚ) : Prop :=
  ∃ v, (∀ s, Envelope U q k s (v s)) ∧ mix U q v ≤ b

theorem Fits.bound {b : ℚ} (h : Fits U q k b) (hu : Lane.Route U) (hk : k = 1 ∨ k = 2) :
    marginal U q k ≤ b := by
  obtain ⟨_,e,b⟩ := h
  exact (marginal_le hu hk e).trans b

theorem highMeans {upper : ℕ → ℕ → ℕ} (h : ∀ i < 3, ∀ q,
    (29 ≤ q ∧ q ≤ 44) ∨ q ∈ [48,52,56,64,128] →
    Fits (owners i) q 1 (Loss.units 200 (upper i q))) : HighMeans upper := by
  intro i hi q hq
  exact (h i hi q hq).bound (PWK.owner_route hi) (.inl rfl)

end
end Pair54.Row.Live.High
