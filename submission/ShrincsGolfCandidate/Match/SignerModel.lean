-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SignerLog

/-! # The search is the model of `SearchAll.lean` (`SignerModel.lean`): same lists, same calls; node values are a near-uniform part of an answer -/

namespace ShrincsGolfCandidate.S2769.Signer

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.Match (bins Shp disc tauH prs lon eqr lst vls luv sel exl scan Goodn Fulln lzy Bal BalAt)

open ShrincsGolfCandidate.Match.Shp (Inp Orc)

attribute [local irreducible] merkleNodeOf

def shp : Tr → Shp
  | .tip r => .tip r
  | .join b n l r => .join b n (shp l) (shp r)

/-- Actual join modulus, including the total Lean convention at zero. -/
def rsd (b : Nat) (x : Node) : Fin (bins b) := ⟨x.toNat % b, by
  by_cases hb : b = 0
  · subst b; simpa [bins] using x.isLt
  · simpa [bins, hb] using Nat.mod_lt x.toNat (Nat.pos_of_ne_zero hb)⟩
theorem agree_eq (b : Nat) : agree b = eqr (rsd b) := by
  funext x y
  rw [Bool.eq_iff_iff]
  simp [agree, eqr, rsd]

abbrev Ans : Type := BitVec 256

section
variable (h : Hash) (c : Ctx)

/-- The functions of the model that a hash gives: below node `(k, i)`, and at it. -/
def orcT : ∀ (t : Tr) (_ _ : Nat), Orc Node Ans (shp t) × (Inp Node (shp t) → Ans)
  | .tip r, k, i => ((), fun n : Fin r => h (c.ask k i n.1 (c.lv k i).1 (c.lv k i).2))
  | .join _ _ l r, k, i => ((orcT l (k - 1) (2 * i), orcT r (k - 1) (2 * i + 1)), fun p : Node × Node => h (c.ask k i 0 p.1 p.2))

theorem cap_shp : ∀ t, (shp t).cap = t.cap
  | .tip _ => rfl
  | .join .. => rfl
theorem WFt.shp : ∀ {t}, WFt t → (Signer.shp t).WF
  | .tip _, _ => trivial
  | .join .., e => ⟨e.1, by rw [cap_shp]; exact e.2.1, by rw [cap_shp, cap_shp]; exact e.2.2.1, e.2.2.2.1.shp, e.2.2.2.2.shp⟩

theorem E_eq (plain : Plain c) : ∀ (t : Tr) (k i : Nat), E h c t k i = vls merkleNodeOf rsd (shp t) (orcT h c t k i)
  | .tip r, k, i => by
    rw [E, ← List.map_coe_finRange_eq_range, List.map_map]
    simp only [Function.comp_def, tv, tipOut, finish_plain h c plain]
    rfl
  | .join b n l r, k, i => by
    rw [E, E_eq plain l, E_eq plain r, dl, agree_eq]
    rw [show jv h c k i = fun p => merkleNodeOf (h (c.ask k i 0 p.1 p.2)) by
      funext p
      rw [jv, joinOut, finish_plain h c plain]]
    rfl

theorem UV_eq (plain : Plain c) : ∀ (t : Tr) (k i : Nat), UV h c t k i = luv merkleNodeOf rsd (shp t) (orcT h c t k i)
  | .tip r, k, i => by
    rw [UV, E_eq h c plain]; rfl
  | .join b n l r, k, i => by
    rw [UV, D, UV_eq plain l, UV_eq plain r, E_eq h c plain l, E_eq h c plain r, agree_eq]
    rw [show jv h c k i = fun p => merkleNodeOf (h (c.ask k i 0 p.1 p.2)) by
      funext p
      rw [jv, joinOut, finish_plain h c plain]]
    rfl

theorem Gd_iff (plain : Plain c) : ∀ (t : Tr) (k i : Nat), Gd h c t k i ↔ Goodn merkleNodeOf rsd (shp t) (orcT h c t k i).1
  | .tip _, _, _ => Iff.rfl
  | .join b n l r, k, i => by
    rw [Gd, D, Gd_iff plain l, Gd_iff plain r, E_eq h c plain l, E_eq h c plain r, agree_eq]; rfl

theorem sz_Lz (plain : Plain c) : ∀ {t : Tr} {k i m : Nat} {s : St}, Inv h c t k i m s → (Lz h c t k i m).sz = m + lzy merkleNodeOf rsd (shp t) m (orcT h c t k i).1
  | .tip _, _, _, m, .tip _, _ => List.length_range
  | .join b n l r, k, i, m, .join .., e => by
    obtain ⟨_, e2, _, _, e⟩ := e
    have ht : ta h c b l r k i m = tauH (eqr (rsd b)) (vls merkleNodeOf rsd (shp l) (orcT h c l (k - 1) (2 * i)))
        (vls merkleNodeOf rsd (shp r) (orcT h c r (k - 1) (2 * i + 1))) m := by rw [ta, E_eq h c plain l, E_eq h c plain r, agree_eq]
    have hz : lzy merkleNodeOf rsd (shp (.join b n l r)) m (orcT h c (.join b n l r) k i).1 = ta h c b l r k i m +
        lzy merkleNodeOf rsd (shp l) ((ta h c b l r k i m + 1) / 2) (orcT h c l (k - 1) (2 * i)).1 +
        lzy merkleNodeOf rsd (shp r) (ta h c b l r k i m / 2) (orcT h c r (k - 1) (2 * i + 1)).1 := by rw [ht]; rfl
    have a1 := sz_Lz plain e.l
    have a2 := sz_Lz plain e.r
    rw [hz, Lz, Lt.sz, a1, a2, List.length_take, min_eq_left e2]
    omega
  | .tip _, _, _, _, .join .., e => e.elim
  | .join .., _, _, _, .tip _, e => e.elim

/-- **Failure is the model's failure.** -/
theorem search2_full (plain : Plain c) (b n : Nat) (tl tr : Tr) (k : Nat) (hn : 0 < n) (e : evalWithAnswerFn h (searchM c (.join b n tl tr) k) = none) :
    ¬ Fulln (scan merkleNodeOf rsd) (shp (.join b n tl tr)) (orcT h c (.join b n tl tr) k 0).1 := by
  intro hF
  obtain ⟨_, _, _, _, h3⟩ := search2_spec h c plain b n tl tr k
  rcases h3 with ⟨_, _, _, _, h3⟩ | ⟨_, _, h3, _⟩
  · rw [e] at h3; cases h3
  · have := h3 e
    rw [UV_eq h c plain, UV_eq h c plain, agree_eq] at this
    exact ShrincsGolfCandidate.Match.full_top merkleNodeOf rsd b n (shp tl) (shp tr) (orcT h c (.join b n tl tr) k 0).1 hn hF this

/-- **On a good hash the calls are the model's lazy calls.** -/
theorem search2_lazy (plain : Plain c) (b n : Nat) (tl tr : Tr) (k : Nat) (hw : WFt (.join b n tl tr))
    (hg : Goodn merkleNodeOf rsd (shp (.join b n tl tr)) (orcT h c (.join b n tl tr) k 0).1) :
    (asked h (searchM c (.join b n tl tr) k)).length = lzy merkleNodeOf rsd (shp (.join b n tl tr)) 1 (orcT h c (.join b n tl tr) k 0).1 := by
  obtain ⟨La, Lb, h1, _, h3⟩ := search2_spec h c plain b n tl tr k
  rcases h3 with ⟨rfl, rfl, ⟨_, i1⟩, ⟨_, i2⟩, _⟩ | ⟨_, _, _, h3⟩
  · have ht : ta h c b tl tr k 0 1 = tauH (eqr (rsd b)) (vls merkleNodeOf rsd (shp tl) (orcT h c tl (k - 1) (2 * 0)))
        (vls merkleNodeOf rsd (shp tr) (orcT h c tr (k - 1) (2 * 0 + 1))) 1 := by rw [ta, E_eq h c plain tl, E_eq h c plain tr, agree_eq]
    have hz : lzy merkleNodeOf rsd (shp (.join b n tl tr)) 1 (orcT h c (.join b n tl tr) k 0).1 = ta h c b tl tr k 0 1 +
        lzy merkleNodeOf rsd (shp tl) ((ta h c b tl tr k 0 1 + 1) / 2) (orcT h c tl (k - 1) 0).1 +
        lzy merkleNodeOf rsd (shp tr) (ta h c b tl tr k 0 1 / 2) (orcT h c tr (k - 1) 1).1 := by rw [ht]; rfl
    rw [h1.length_eq, List.length_append, Lt.length_qs, Lt.length_qs, sz_Lz h c plain i1, sz_Lz h c plain i2, hz]
    omega
  · exact absurd ((Gd_iff h c plain (.join b n tl tr) k 0).2 hg) (h3 hw)

end

/-! ### Node values -/

attribute [local semireducible] merkleNodeOf

theorem toNat_merkle (v : Ans) : (merkleNodeOf v).toNat = v.toNat % 2 ^ 120 + v.toNat / 2 ^ 128 % 2 ^ 64 % HI_A * 2 ^ 120 := by
  have h1 : (v.extractLsb' 0 120).toNat = v.toNat % 2 ^ 120 := by simp [BitVec.extractLsb'_toNat]
  have h2 : (v.extractLsb' 128 64).toNat = v.toNat / 2 ^ 128 % 2 ^ 64 := by simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  unfold merkleNodeOf
  rw [BitVec.toNat_ofNat, h1, h2]
  refine Nat.mod_eq_of_lt ?_
  have := Nat.mod_lt v.toNat (show 0 < 2 ^ 120 by norm_num)
  have := Nat.mod_lt (v.toNat / 2 ^ 128 % 2 ^ 64) (show 0 < HI_A by decide)
  show _ + _ % HI_A * _ < _
  have hA : HI_A = 135 := rfl
  rw [hA] at *
  omega

open Finset in
theorem bal_rsd {b : Nat} (hb : b ≤ 120) : Bal fun v : Ans => rsd (2 ^ b) (merkleNodeOf v) := by
  have hb' : bins (2 ^ b) = 2 ^ b := by simp [bins]
  have hp : 2 ^ (256 - b) * bins (2 ^ b) = 2 ^ 256 := by rw [hb', ← pow_add]; congr 1; omega
  let e : Fin (2 ^ (256 - b)) × Fin (bins (2 ^ b)) ≃ Ans := (finProdFinEquiv.trans (finCongr hp)).trans BitVec.equivFin.symm.toEquiv
  have he : ∀ x, rsd (2 ^ b) (merkleNodeOf (e x)) = x.2 := by
    intro x
    apply Fin.ext
    have hx : (e x).toNat = x.2.1 + bins (2 ^ b) * x.1.1 := rfl
    show (merkleNodeOf (e x)).toNat % 2 ^ b = x.2.1
    rw [toNat_merkle, hx, congrArg (fun z : Nat => z * x.1.1) hb']
    obtain ⟨d, hd⟩ : 2 ^ b ∣ 2 ^ 120 := pow_dvd_pow 2 hb
    have : ∀ u w : Nat, (u % 2 ^ 120 + w * 2 ^ 120) % 2 ^ b = u % 2 ^ b := fun u w => by
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hb), Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 hb).mul_left w), Nat.add_zero, Nat.mod_mod]
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show x.2.1 < 2 ^ b by simpa only [hb'] using x.2.2)]
  intro r
  have : #{v : Ans | rsd (2 ^ b) (merkleNodeOf v) = r} = #{x : Fin (2 ^ (256 - b)) × Fin (bins (2 ^ b)) | x.2 = r} := by
    refine (card_equiv e fun x => ?_).symm
    simp only [mem_filter, mem_univ, true_and, he]
  rw [this, show ({x : Fin (2 ^ (256 - b)) × Fin (bins (2 ^ b)) | x.2 = r} : Finset _) = univ ×ˢ {r} by ext x; simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton], card_product, card_univ, card_singleton,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_bitVec, mul_one, hp]

open Finset in
/-- No node value has more than a share `2 ^ -126` of the answers. -/
theorem share_merkle (y : Node) : (#{v : Ans | merkleNodeOf v = y} : ℝ) ≤ 1 / 2 ^ 126 * Fintype.card Ans := by
  have h1 : #{v : Ans | merkleNodeOf v = y} ≤ #(range (2 ^ 8) ×ˢ (range (2 ^ 57) ×ˢ range (2 ^ 64))) := by
    refine card_le_card_of_injOn (fun v => (v.toNat / 2 ^ 120 % 2 ^ 8, v.toNat / 2 ^ 128 % 2 ^ 64 / HI_A, v.toNat / 2 ^ 192)) (fun v _ => ?_) fun v hv w hw e => ?_
    · have := v.isLt
      simp only [coe_product, Set.mem_prod, coe_range, Set.mem_Iio, show HI_A = 135 from rfl]
      omega
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv hw
      have e1 := congrArg BitVec.toNat (hv.trans hw.symm)
      rw [toNat_merkle, toNat_merkle] at e1
      simp only [Prod.mk.injEq, show HI_A = 135 from rfl] at e e1
      apply BitVec.eq_of_toNat_eq
      omega
  rw [card_product, card_product, card_range, card_range, card_range] at h1
  rw [Fintype.card_bitVec]
  calc (#{v : Ans | merkleNodeOf v = y} : ℝ) ≤ ((2 ^ 8 * (2 ^ 57 * 2 ^ 64) : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ _ := by norm_num

/-- Exact balance is available for power-of-two moduli through 120 bits. -/
def Bits : Tr → Prop
  | .tip _ => True
  | .join b _ l r => (∃ d ≤ 120, b = 2 ^ d) ∧ Bits l ∧ Bits r
theorem Bits.bal : ∀ {t}, Bits t → BalAt merkleNodeOf rsd (shp t)
  | .tip _, _ => trivial
  | .join .., e => by
    obtain ⟨⟨d, hd, rfl⟩, hl, hr⟩ := e
    exact ⟨bal_rsd hd, hl.bal, hr.bal⟩

end ShrincsGolfCandidate.S2769.Signer
