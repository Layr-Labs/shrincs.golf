import ShrincsGolfCandidate.S2795.PairLocA
import ShrincsGolfCandidate.S2795.PairLocB
import ShrincsGolfCandidate.S2795.PairLocC
import ShrincsGolfCandidate.S2795.PairLocD
import ShrincsGolfCandidate.S2795.PairLocE
import ShrincsGolfCandidate.S2795.PairLocF
import ShrincsGolfCandidate.S2795.PairTSOk
import ShrincsGolfCandidate.S2795.PairLastInv
set_option debug.skipKernelTC true
/-! The local laws of the generated tables, and the chain of the twelve middle rounds for any load up to 28. -/
namespace P512S
open PD0
theorem kd28 : KDOK 28 (kdQ KT) := kd_ok (W := 130) (by norm_num) (by norm_num) fun d hd => by
  have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases this with rfl | rfl | rfl
  exacts [kdc0, kdc1, kdc2]
theorem ks28 : KSOK 28 (kdQ KS) := ks_ok (W := 176) (by norm_num) (by norm_num) fun d hd => by
  have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases this with rfl | rfl | rfl
  exacts [ksc0, ksc1, ksc2]
theorem sq28 : SQOK 28 (kdQ KS) M2.SQ := sq_ok sqc28
theorem tj28 : TJOK 28 (tjQ M2.TJ) := tj_ok (W := 176) (by norm_num) tjc28
theorem k2g28 : K2OKm 28 (k2Q MM.K2g) := k2_ok (W := 140) (by norm_num) k2c
theorem ts28 : TSlit 28 MM.TS := ts_ok (W := 140) (by norm_num) (by norm_num) (fun a ha => by
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ts0, ts1, ts2, ts3, ts4, ts5, ts6, ts7]) ts8
/-- **All local laws, for every load up to 28.** -/
theorem loc {q : ℕ} (hq : q ≤ 28) : Loc 28 q KT MM.TS M2.SQ M2.TJ MM.K2g where
  kt := ktc
  sq := sqck
  mt := mtck
  lD := fun Z _ _ M l m x y h hZ => kd28 Z M l m x y h (hZ.trans hq)
  lJ := fun Z _ _ M M' l x h hZ => tj28 Z M M' l x h (hZ.trans hq)
  lS := ⟨kdQ KS, fun Z _ _ M l m x y h hZ => ks28 Z M l m x y h (hZ.trans hq), by
    obtain ⟨w, r, h⟩ := sq28
    exact ⟨w, fun a a' c x u hs => r a a' c x u (hs.trans hq), fun a a' c x u hs => h a a' c x u (hs.trans hq)⟩⟩
  l2 := fun Z _ _ M l x hZ => k2g28 Z M l x (hZ.trans hq)
  lT := by
    obtain ⟨T, r, h⟩ := ts28
    exact ⟨T, fun Z _ _ M l m x z hl hZ => r Z M l m x z hl (hZ.trans hq), fun a b x z hs => h a b x z (hs.trans hq)⟩

variable {I : Type} [Fintype I] [DecidableEq I]
/-- Value of the pair before `n` middle rounds, and its part with `t'` different from `t` for one owner. -/
noncomputable def valP (Φ : (I → Owner) → Owner → Owner → ℚ) (Ψ : (I → Owner) → Owner → ℚ) : ℕ → ((I → Owner) → Owner → Owner → ℚ) × ((I → Owner) → Owner → ℚ)
  | 0 => (Φ, Ψ)
  | n + 1 => (pairRound (valP Φ Ψ n).1, ownRound (valP Φ Ψ n).1 (valP Φ Ψ n).2)
/-- What the middle rounds hand over at round 2: the integers `S` bound the real value of rounds 2 to 14 in all four relations. -/
def Mid2 (q : ℕ) (S : St) : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = q → InvP q KT S (I := I) (valP P512L.lastP P512L.lastO 12).1 (valP P512L.lastP P512L.lastO 12).2
/-- **The last round and the twelve middle rounds at load `q`**, from kernel checks. -/
theorem mid2 {q : ℕ} (hq : q ≤ 28) {S : ℕ → St} {P : ℕ → Par} (s : P512L.startC q (S 12) = true) (c : ∀ r < 12, ChkL q (S (r + 1)) (S r) (P r)) : Mid2 q (S 0) := fun I _ _ hI => by
  have h : ∀ n ≤ 12, InvP q KT (S (12 - n)) (I := I) (valP P512L.lastP P512L.lastO n).1 (valP P512L.lastP P512L.lastO n).2 := by
    intro n
    induction n with
    | zero => exact fun _ => P512L.start_ok le_rfl hq s KT hI
    | succ n ih =>
      intro hn
      have := c (12 - (n + 1)) (by omega)
      rw [show 12 - (n + 1) + 1 = 12 - n by omega] at this
      exact inv_step hq le_rfl (loc hq) this hI (ih (by omega))
  exact h 12 le_rfl
end P512S
