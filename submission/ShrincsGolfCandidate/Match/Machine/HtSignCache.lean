import ShrincsGolfCandidate.Match.Machine.HtSignBase
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.Machine.Hash

/-!
# `CODE_cache_io`, `CODE_hs_ub`, and `CODE_hs_again + 11`

* `CompactVTAt`, `CompactPairAt`, `CompactCache2At`, `CompactCache1At`: exact RAM representation of the `c2`/`c1`
  caches written by `CODE_cache_io` (`save_pair` at `+0`, `load_pair` at `+33`).
* `cacheSave_run`, `cacheLoad_run`: step-level specs of `CODE_cache_io` converting between `PairAt` and `CompactPairAt`.
* `hsUb_run`: step-level spec of `CODE_hs_ub` setting up `UBAt` / `UBFAt`.
* `hdrGo_run`, `againGo_run`: spec of `CODE_hs_again + 11` -> `hash_merge_m + 12` (`hQuery (wireHWots ...)`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Compact RAM representation of cached trees (`c2`, `c1`) -/

def CompactNodeAt (s : MachineState) (a : Word) (nd : Node) : Prop :=
  s.getMem a = nodeLo0 nd ∧ s.getMem (a + 8#64) = nodeLo1 nd

def CompactVTAt (s : MachineState) (entry : Word) (t0 : Nat) : VT → Nat → Prop
  | .low v n, i => CompactNodeAt s (entry + BitVec.ofNat 64 (256 + 16 * i)) v ∧
      s.getMem (entry + BitVec.ofNat 64 (256 + 32 * t0 + 8 * (i - t0))) = BitVec.ofNat 64 n
  | .up v x y, i => CompactNodeAt s (entry + BitVec.ofNat 64 (256 + 16 * i)) v ∧
      CompactVTAt s entry t0 x (2 * i) ∧ CompactVTAt s entry t0 y (2 * i + 1)

structure CompactPairAt (s : MachineState) (entry : Word) (l : Nat) (p : VT × VT) : Prop where
  fit : FitPair (htShape l) p
  left : CompactVTAt s entry (tip0 l) p.1 2
  right : CompactVTAt s entry (tip0 l) p.2 3

/-- RAM cache of succeeded layer-2 trees (`ADDR_C2`, stride `C2_STRIDE = 0x5100`). -/
def CompactCache2At (s : MachineState) (c2 : List (Nat × TreeCache)) : Prop :=
  c2.length ≤ REJ_CAP ∧ s.getMem (BitVec.ofNat 64 ADDR_C2_CNT) = BitVec.ofNat 64 c2.length ∧
  ∀ idx < c2.length, let ent := c2.getD idx (0, ⟨(.low 0 0, .low 0 0), []⟩); let base := ADDR_C2 + idx * C2_STRIDE
    ent.1 < htN 3 ∧
    s.getMem (BitVec.ofNat 64 base) = BitVec.ofNat 64 ent.1 ∧
    (∀ c < htL 3, s.getMem (BitVec.ofNat 64 (base + 8 + 8 * c)) = BitVec.ofNat 64 (ent.2.dsUp.getD c 0)) ∧
    CompactPairAt s (BitVec.ofNat 64 base) 2 ent.2.pair

/-- RAM cache of succeeded layer-1 trees (`ADDR_C1`, stride `C1_STRIDE = 0xa100`, key `(lf3 << 9) | lf2`). -/
def CompactCache1At (s : MachineState) (c1 : List ((Nat × Nat) × TreeCache)) : Prop :=
  c1.length ≤ REJ_CAP ∧ s.getMem (BitVec.ofNat 64 ADDR_C1_CNT) = BitVec.ofNat 64 c1.length ∧
  ∀ idx < c1.length, let ent := c1.getD idx ((0, 0), ⟨(.low 0 0, .low 0 0), []⟩); let base := ADDR_C1 + idx * C1_STRIDE
    ent.1.1 < htN 3 ∧ ent.1.2 < htN 2 ∧
    s.getMem (BitVec.ofNat 64 base) = BitVec.ofNat 64 (ent.1.1 * 2 ^ 9 + ent.1.2) ∧
    (∀ c < htL 2, s.getMem (BitVec.ofNat 64 (base + 8 + 8 * c)) = BitVec.ofNat 64 (ent.2.dsUp.getD c 0)) ∧
    CompactPairAt s (BitVec.ofNat 64 base) 1 ent.2.pair

/-! ### Index-range proof for `Fit (shape ...)` and conversions `PairAt ↔ CompactPairAt` -/

private theorem shape_fit_to_compact {s t : MachineState} {heap entry l : Nat} (hl : l < 4)
    (hH : heap + 64 * tip0 l < 2 ^ 64) (hE : entry + 256 + 40 * tip0 l < 2 ^ 64)
    (hnd : ∀ i, 2 ≤ i → i < 2 * tip0 l →
      t.getMem (BitVec.ofNat 64 (entry + 256 + 16 * i)) = s.getMem (BitVec.ofNat 64 (heap + 32 * i)) ∧
      t.getMem (BitVec.ofNat 64 (entry + 256 + 16 * i + 8)) = s.getMem (BitVec.ofNat 64 (heap + 32 * i + 8)))
    (hnon : ∀ i, tip0 l ≤ i → i < 2 * tip0 l →
      t.getMem (BitVec.ofNat 64 (entry + 256 + 32 * tip0 l + 8 * (i - tip0 l))) = s.getMem (BitVec.ofNat 64 (heap + 32 * i + 24))) :
    ∀ m d i (x : VT), 1 ≤ d → d + m = htHeight l → i < 2 ^ d →
      (m = 0 → i < htDeep l) →
      Fit (shape l (htDeep l) m d i) x →
      VTAt s (BitVec.ofNat 64 heap) x (2 ^ d + i) →
      CompactVTAt t (BitVec.ofNat 64 entry) (tip0 l) x (2 ^ d + i) := by
  have hrel : 2 ^ htHeight l + htDeep l = 2 * tip0 l ∧ 2 ^ (htHeight l - 1) + htDeep l / 2 = tip0 l ∧
      htDeep l % 2 = 0 ∧ htDeep l ≤ 2 ^ htHeight l ∧ 2 ^ (htHeight l - 1) ≤ tip0 l ∧ 2 ≤ htHeight l := by
    interval_cases l <;> decide
  intro m
  induction m with
  | zero =>
    intro d i x hd hdm hi hdeep hfit hvt
    cases x with
    | up _ _ _ => simp [shape, Fit] at hfit
    | low v n =>
      have hdH : d = htHeight l := by omega
      have hidx_lo : tip0 l ≤ 2 ^ d + i := by
        rw [hdH]; have : 2 ^ htHeight l = 2 * 2 ^ (htHeight l - 1) := by rw [← Nat.pow_succ']; congr 1; omega
        omega
      have hidx_hi : 2 ^ d + i < 2 * tip0 l := by rw [hdH]; have := hdeep rfl; omega
      have h2 : 2 ≤ 2 ^ d + i := by have : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2; omega
      obtain ⟨⟨m0, m1, _⟩, mn⟩ := hvt
      simp only [bv_ofNat_add] at m0 m1 mn
      have ⟨e0, e1⟩ := hnd (2 ^ d + i) h2 hidx_hi
      have en := hnon (2 ^ d + i) hidx_lo hidx_hi
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [bv_ofNat_add]; rw [show entry + (256 + 16 * (2 ^ d + i)) = entry + 256 + 16 * (2 ^ d + i) by omega, e0, m0]
      · simp only [bv_ofNat_add]; rw [show entry + (256 + 16 * (2 ^ d + i)) + 8 = entry + 256 + 16 * (2 ^ d + i) + 8 by omega, e1, m1]
      · simp only [bv_ofNat_add]; rw [show entry + (256 + 32 * tip0 l + 8 * (2 ^ d + i - tip0 l)) = entry + 256 + 32 * tip0 l + 8 * (2 ^ d + i - tip0 l) by omega, en, show heap + 32 * (2 ^ d + i) + 24 = heap + (32 * (2 ^ d + i) + 24) by omega, mn]
  | succ m ih =>
    intro d i x hd hdm hi _ hfit hvt
    by_cases hsh : m = 0 ∧ htDeep l ≤ 2 * i
    · rw [shape, if_pos hsh] at hfit
      cases x with
      | up _ _ _ => simp [Fit] at hfit
      | low v n =>
        have hdH : d = htHeight l - 1 := by omega
        have hidx_lo : tip0 l ≤ 2 ^ d + i := by rw [hdH]; omega
        have hidx_hi : 2 ^ d + i < 2 * tip0 l := by
          have : 2 ^ d + i < 2 ^ htHeight l := by
            have : 2 ^ htHeight l = 2 * 2 ^ d := by rw [← Nat.pow_succ']; congr 1; omega
            omega
          omega
        have h2 : 2 ≤ 2 ^ d + i := by have : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2; omega
        obtain ⟨⟨m0, m1, _⟩, mn⟩ := hvt
        simp only [bv_ofNat_add] at m0 m1 mn
        have ⟨e0, e1⟩ := hnd (2 ^ d + i) h2 hidx_hi
        have en := hnon (2 ^ d + i) hidx_lo hidx_hi
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp only [bv_ofNat_add]; rw [show entry + (256 + 16 * (2 ^ d + i)) = entry + 256 + 16 * (2 ^ d + i) by omega, e0, m0]
        · simp only [bv_ofNat_add]; rw [show entry + (256 + 16 * (2 ^ d + i)) + 8 = entry + 256 + 16 * (2 ^ d + i) + 8 by omega, e1, m1]
        · simp only [bv_ofNat_add]; rw [show entry + (256 + 32 * tip0 l + 8 * (2 ^ d + i - tip0 l)) = entry + 256 + 32 * tip0 l + 8 * (2 ^ d + i - tip0 l) by omega, en, show heap + 32 * (2 ^ d + i) + 24 = heap + (32 * (2 ^ d + i) + 24) by omega, mn]
    · rw [shape, if_neg hsh] at hfit
      cases x with
      | low _ _ => simp [Fit] at hfit
      | up v xl xr =>
        obtain ⟨_, fl, fr'⟩ := hfit
        obtain ⟨⟨m0, m1, _⟩, vl, vr⟩ := hvt
        simp only [bv_ofNat_add] at m0 m1
        have h2 : 2 ≤ 2 ^ d + i := by have : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2; omega
        have hidx_hi : 2 ^ d + i < 2 * tip0 l := by
          have hpow : 2 ^ d ≤ 2 ^ (htHeight l - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have ⟨e0, e1⟩ := hnd (2 ^ d + i) h2 hidx_hi
        have hcL : 2 * (2 ^ d + i) = 2 ^ (d + 1) + 2 * i := by rw [Nat.pow_succ']; omega
        have hcR : 2 * (2 ^ d + i) + 1 = 2 ^ (d + 1) + (2 * i + 1) := by rw [Nat.pow_succ']; omega
        have hdeepL : m = 0 → 2 * i < htDeep l := fun hm0 => by omega
        have hdeepR : m = 0 → 2 * i + 1 < htDeep l := fun hm0 => by omega
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · simp only [bv_ofNat_add]; rw [show entry + (256 + 16 * (2 ^ d + i)) = entry + 256 + 16 * (2 ^ d + i) by omega, e0, m0]
        · simp only [bv_ofNat_add]; rw [show entry + (256 + 16 * (2 ^ d + i)) + 8 = entry + 256 + 16 * (2 ^ d + i) + 8 by omega, e1, m1]
        · rw [hcL] at vl ⊢; exact ih (d + 1) (2 * i) xl (by omega) (by omega) (by rw [Nat.pow_succ']; omega) hdeepL fl vl
        · rw [hcR] at vr ⊢; exact ih (d + 1) (2 * i + 1) xr (by omega) (by omega) (by rw [Nat.pow_succ']; omega) hdeepR fr' vr

private theorem shape_compact_to_vt {s t : MachineState} {heap entry l : Nat} (hl : l < 4)
    (hH : heap + 64 * tip0 l < 2 ^ 64) (hE : entry + 256 + 40 * tip0 l < 2 ^ 64)
    (hnd : ∀ i, 2 ≤ i → i < 2 * tip0 l →
      t.getMem (BitVec.ofNat 64 (heap + 32 * i)) = s.getMem (BitVec.ofNat 64 (entry + 256 + 16 * i)) ∧
      t.getMem (BitVec.ofNat 64 (heap + 32 * i + 8)) = s.getMem (BitVec.ofNat 64 (entry + 256 + 16 * i + 8)) ∧
      t.getMem (BitVec.ofNat 64 (heap + 32 * i + 16)) = 0#64)
    (hnon : ∀ i, tip0 l ≤ i → i < 2 * tip0 l →
      t.getMem (BitVec.ofNat 64 (heap + 32 * i + 24)) = s.getMem (BitVec.ofNat 64 (entry + 256 + 32 * tip0 l + 8 * (i - tip0 l)))) :
    ∀ m d i (x : VT), 1 ≤ d → d + m = htHeight l → i < 2 ^ d →
      (m = 0 → i < htDeep l) →
      Fit (shape l (htDeep l) m d i) x →
      CompactVTAt s (BitVec.ofNat 64 entry) (tip0 l) x (2 ^ d + i) →
      VTAt t (BitVec.ofNat 64 heap) x (2 ^ d + i) := by
  have hrel : 2 ^ htHeight l + htDeep l = 2 * tip0 l ∧ 2 ^ (htHeight l - 1) + htDeep l / 2 = tip0 l ∧
      htDeep l % 2 = 0 ∧ htDeep l ≤ 2 ^ htHeight l ∧ 2 ^ (htHeight l - 1) ≤ tip0 l ∧ 2 ≤ htHeight l := by
    interval_cases l <;> decide
  intro m
  induction m with
  | zero =>
    intro d i x hd hdm hi hdeep hfit hcv
    cases x with
    | up _ _ _ => simp [shape, Fit] at hfit
    | low v n =>
      have hdH : d = htHeight l := by omega
      have hidx_lo : tip0 l ≤ 2 ^ d + i := by
        rw [hdH]; have : 2 ^ htHeight l = 2 * 2 ^ (htHeight l - 1) := by rw [← Nat.pow_succ']; congr 1; omega
        omega
      have hidx_hi : 2 ^ d + i < 2 * tip0 l := by rw [hdH]; have := hdeep rfl; omega
      have h2 : 2 ≤ 2 ^ d + i := by have : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2; omega
      obtain ⟨hmk, _⟩ := hfit
      obtain ⟨⟨m0, m1⟩, mn⟩ := hcv
      simp only [bv_ofNat_add] at m0 m1 mn
      have ⟨e0, e1, e2⟩ := hnd (2 ^ d + i) h2 hidx_hi
      have en := hnon (2 ^ d + i) hidx_lo hidx_hi
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · simp only [bv_ofNat_add]; rw [e0, show entry + 256 + 16 * (2 ^ d + i) = entry + (256 + 16 * (2 ^ d + i)) by omega, m0]
      · simp only [bv_ofNat_add]; rw [e1, show entry + 256 + 16 * (2 ^ d + i) + 8 = entry + (256 + 16 * (2 ^ d + i)) + 8 by omega, m1]
      · simp only [bv_ofNat_add, merkle_hiBit_zero hmk]; exact e2
      · simp only [bv_ofNat_add]; rw [show heap + (32 * (2 ^ d + i) + 24) = heap + 32 * (2 ^ d + i) + 24 by omega, en,
          show entry + 256 + 32 * tip0 l + 8 * (2 ^ d + i - tip0 l) = entry + (256 + 32 * tip0 l + 8 * (2 ^ d + i - tip0 l)) by omega, mn]
  | succ m ih =>
    intro d i x hd hdm hi _ hfit hcv
    by_cases hsh : m = 0 ∧ htDeep l ≤ 2 * i
    · rw [shape, if_pos hsh] at hfit
      cases x with
      | up _ _ _ => simp [Fit] at hfit
      | low v n =>
        have hdH : d = htHeight l - 1 := by omega
        have hidx_lo : tip0 l ≤ 2 ^ d + i := by rw [hdH]; omega
        have hidx_hi : 2 ^ d + i < 2 * tip0 l := by
          have : 2 ^ d + i < 2 ^ htHeight l := by
            have : 2 ^ htHeight l = 2 * 2 ^ d := by rw [← Nat.pow_succ']; congr 1; omega
            omega
          omega
        have h2 : 2 ≤ 2 ^ d + i := by have : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2; omega
        obtain ⟨hmk, _⟩ := hfit
        obtain ⟨⟨m0, m1⟩, mn⟩ := hcv
        simp only [bv_ofNat_add] at m0 m1 mn
        have ⟨e0, e1, e2⟩ := hnd (2 ^ d + i) h2 hidx_hi
        have en := hnon (2 ^ d + i) hidx_lo hidx_hi
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · simp only [bv_ofNat_add]; rw [e0, show entry + 256 + 16 * (2 ^ d + i) = entry + (256 + 16 * (2 ^ d + i)) by omega, m0]
        · simp only [bv_ofNat_add]; rw [e1, show entry + 256 + 16 * (2 ^ d + i) + 8 = entry + (256 + 16 * (2 ^ d + i)) + 8 by omega, m1]
        · simp only [bv_ofNat_add, merkle_hiBit_zero hmk]; exact e2
        · simp only [bv_ofNat_add]; rw [show heap + (32 * (2 ^ d + i) + 24) = heap + 32 * (2 ^ d + i) + 24 by omega, en,
            show entry + 256 + 32 * tip0 l + 8 * (2 ^ d + i - tip0 l) = entry + (256 + 32 * tip0 l + 8 * (2 ^ d + i - tip0 l)) by omega, mn]
    · rw [shape, if_neg hsh] at hfit
      cases x with
      | low _ _ => simp [Fit] at hfit
      | up v xl xr =>
        obtain ⟨hmk, fl, fr'⟩ := hfit
        obtain ⟨⟨m0, m1⟩, vl, vr⟩ := hcv
        simp only [bv_ofNat_add] at m0 m1
        have h2 : 2 ≤ 2 ^ d + i := by have : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2; omega
        have hidx_hi : 2 ^ d + i < 2 * tip0 l := by
          have hpow : 2 ^ d ≤ 2 ^ (htHeight l - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have ⟨e0, e1, e2⟩ := hnd (2 ^ d + i) h2 hidx_hi
        have hcL : 2 * (2 ^ d + i) = 2 ^ (d + 1) + 2 * i := by rw [Nat.pow_succ']; omega
        have hcR : 2 * (2 ^ d + i) + 1 = 2 ^ (d + 1) + (2 * i + 1) := by rw [Nat.pow_succ']; omega
        have hdeepL : m = 0 → 2 * i < htDeep l := fun hm0 => by omega
        have hdeepR : m = 0 → 2 * i + 1 < htDeep l := fun hm0 => by omega
        refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · simp only [bv_ofNat_add]; rw [e0, show entry + 256 + 16 * (2 ^ d + i) = entry + (256 + 16 * (2 ^ d + i)) by omega, m0]
        · simp only [bv_ofNat_add]; rw [e1, show entry + 256 + 16 * (2 ^ d + i) + 8 = entry + (256 + 16 * (2 ^ d + i)) + 8 by omega, m1]
        · simp only [bv_ofNat_add, merkle_hiBit_zero hmk]; exact e2
        · rw [hcL] at vl ⊢; exact ih (d + 1) (2 * i) xl (by omega) (by omega) (by rw [Nat.pow_succ']; omega) hdeepL fl vl
        · rw [hcR] at vr ⊢; exact ih (d + 1) (2 * i + 1) xr (by omega) (by omega) (by rw [Nat.pow_succ']; omega) hdeepR fr' vr

private theorem htShape_children {l : Nat} (hl : l < 4) :
    ∃ a b, htShape l = .join a b (shape l (htDeep l) (htHeight l - 1) 1 0) (shape l (htDeep l) (htHeight l - 1) 1 1) := by
  interval_cases l <;> exact ⟨_, _, rfl⟩

theorem pairAt_to_compact {s t : MachineState} {heap entry l : Nat} {p : VT × VT} (hl : l < 4)
    (hH : heap + 64 * tip0 l < 2 ^ 64) (hE : entry + 256 + 40 * tip0 l < 2 ^ 64)
    (hp : PairAt s (BitVec.ofNat 64 heap) (htShape l) p)
    (hnd : ∀ i, 2 ≤ i → i < 2 * tip0 l →
      t.getMem (BitVec.ofNat 64 (entry + 256 + 16 * i)) = s.getMem (BitVec.ofNat 64 (heap + 32 * i)) ∧
      t.getMem (BitVec.ofNat 64 (entry + 256 + 16 * i + 8)) = s.getMem (BitVec.ofNat 64 (heap + 32 * i + 8)))
    (hnon : ∀ i, tip0 l ≤ i → i < 2 * tip0 l →
      t.getMem (BitVec.ofNat 64 (entry + 256 + 32 * tip0 l + 8 * (i - tip0 l))) = s.getMem (BitVec.ofNat 64 (heap + 32 * i + 24))) :
    CompactPairAt t (BitVec.ofNat 64 entry) l p := by
  obtain ⟨a, b, hs⟩ := htShape_children hl
  have hfit := hp.fit
  rw [hs] at hfit
  have hH2 : 2 ≤ htHeight l := by interval_cases l <;> decide
  refine ⟨hp.fit, ?_, ?_⟩
  · exact shape_fit_to_compact hl hH hE hnd hnon (htHeight l - 1) 1 0 p.1 le_rfl (by omega) (by decide) (by omega) hfit.1 hp.left
  · exact shape_fit_to_compact hl hH hE hnd hnon (htHeight l - 1) 1 1 p.2 le_rfl (by omega) (by decide) (by omega) hfit.2 hp.right

theorem compact_to_pairAt {s t : MachineState} {heap entry l : Nat} {p : VT × VT} (hl : l < 4)
    (hH : heap + 64 * tip0 l < 2 ^ 64) (hE : entry + 256 + 40 * tip0 l < 2 ^ 64)
    (hc : CompactPairAt s (BitVec.ofNat 64 entry) l p)
    (hnd : ∀ i, 2 ≤ i → i < 2 * tip0 l →
      t.getMem (BitVec.ofNat 64 (heap + 32 * i)) = s.getMem (BitVec.ofNat 64 (entry + 256 + 16 * i)) ∧
      t.getMem (BitVec.ofNat 64 (heap + 32 * i + 8)) = s.getMem (BitVec.ofNat 64 (entry + 256 + 16 * i + 8)) ∧
      t.getMem (BitVec.ofNat 64 (heap + 32 * i + 16)) = 0#64)
    (hnon : ∀ i, tip0 l ≤ i → i < 2 * tip0 l →
      t.getMem (BitVec.ofNat 64 (heap + 32 * i + 24)) = s.getMem (BitVec.ofNat 64 (entry + 256 + 32 * tip0 l + 8 * (i - tip0 l)))) :
    PairAt t (BitVec.ofNat 64 heap) (htShape l) p := by
  obtain ⟨a, b, hs⟩ := htShape_children hl
  have hfit := hc.fit
  rw [hs] at hfit
  have hH2 : 2 ≤ htHeight l := by interval_cases l <;> decide
  refine ⟨hc.fit, ?_, ?_⟩
  · exact shape_compact_to_vt hl hH hE hnd hnon (htHeight l - 1) 1 0 p.1 le_rfl (by omega) (by decide) (by omega) hfit.1 hc.left
  · exact shape_compact_to_vt hl hH hE hnd hnon (htHeight l - 1) 1 1 p.2 le_rfl (by omega) (by decide) (by omega) hfit.2 hc.right

/-! ### Frame lemmas for `CompactPairAt`, `CompactCache2At`, `CompactCache1At` -/

private theorem compactVT_frame {rs : List (Nat × Nat)} {s t : MachineState} {entry l : Nat}
    (hl : l < 4) (hE : entry + 256 + 40 * tip0 l < 2 ^ 64) (hm : MemEqOutside rs s t)
    (hr : ∀ rng ∈ rs, rng.2 ≤ entry ∨ entry + 256 + 40 * tip0 l ≤ rng.1) :
    ∀ m d i (x : VT), 1 ≤ d → d + m = htHeight l → i < 2 ^ d → (m = 0 → i < htDeep l) →
      Fit (shape l (htDeep l) m d i) x →
      CompactVTAt s (BitVec.ofNat 64 entry) (tip0 l) x (2 ^ d + i) →
      CompactVTAt t (BitVec.ofNat 64 entry) (tip0 l) x (2 ^ d + i) := by
  have hrel : 2 ^ htHeight l + htDeep l = 2 * tip0 l ∧ 2 ^ (htHeight l - 1) + htDeep l / 2 = tip0 l ∧
      htDeep l % 2 = 0 ∧ htDeep l ≤ 2 ^ htHeight l ∧ 2 ^ (htHeight l - 1) ≤ tip0 l ∧ 2 ≤ htHeight l := by
    interval_cases l <;> decide
  intro m
  induction m with
  | zero =>
    intro d i x hd hdm hi hdeep hfit hcv
    cases x with
    | up _ _ _ => simp [shape, Fit] at hfit
    | low v n =>
      have hdH : d = htHeight l := by omega
      have hidx_lo : tip0 l ≤ 2 ^ d + i := by
        rw [hdH]; have : 2 ^ htHeight l = 2 * 2 ^ (htHeight l - 1) := by rw [← Nat.pow_succ']; congr 1; omega
        omega
      have hidx_hi : 2 ^ d + i < 2 * tip0 l := by rw [hdH]; have := hdeep rfl; omega
      obtain ⟨⟨m0, m1⟩, mn⟩ := hcv
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [bv_ofNat_add] at m0 ⊢; exact (fr hm (by omega) (fun r hrm => by have := hr r hrm; omega)).trans m0
      · simp only [bv_ofNat_add] at m1 ⊢; exact (fr hm (by omega) (fun r hrm => by have := hr r hrm; omega)).trans m1
      · simp only [bv_ofNat_add] at mn ⊢; exact (fr hm (by omega) (fun r hrm => by have := hr r hrm; omega)).trans mn
  | succ m ih =>
    intro d i x hd hdm hi _ hfit hcv
    by_cases hsh : m = 0 ∧ htDeep l ≤ 2 * i
    · rw [shape, if_pos hsh] at hfit
      cases x with
      | up _ _ _ => simp [Fit] at hfit
      | low v n =>
        have hdH : d = htHeight l - 1 := by omega
        have hidx_lo : tip0 l ≤ 2 ^ d + i := by rw [hdH]; omega
        have hidx_hi : 2 ^ d + i < 2 * tip0 l := by
          have : 2 ^ d + i < 2 ^ htHeight l := by
            have : 2 ^ htHeight l = 2 * 2 ^ d := by rw [← Nat.pow_succ']; congr 1; omega
            omega
          omega
        obtain ⟨⟨m0, m1⟩, mn⟩ := hcv
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp only [bv_ofNat_add] at m0 ⊢; exact (fr hm (by omega) (fun r hrm => by have := hr r hrm; omega)).trans m0
        · simp only [bv_ofNat_add] at m1 ⊢; exact (fr hm (by omega) (fun r hrm => by have := hr r hrm; omega)).trans m1
        · simp only [bv_ofNat_add] at mn ⊢; exact (fr hm (by omega) (fun r hrm => by have := hr r hrm; omega)).trans mn
    · rw [shape, if_neg hsh] at hfit
      cases x with
      | low _ _ => simp [Fit] at hfit
      | up v xl xr =>
        obtain ⟨_, fl, fr'⟩ := hfit
        obtain ⟨⟨m0, m1⟩, vl, vr⟩ := hcv
        have hidx_hi : 2 ^ d + i < 2 * tip0 l := by
          have hpow : 2 ^ d ≤ 2 ^ (htHeight l - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hcL : 2 * (2 ^ d + i) = 2 ^ (d + 1) + 2 * i := by rw [Nat.pow_succ']; omega
        have hcR : 2 * (2 ^ d + i) + 1 = 2 ^ (d + 1) + (2 * i + 1) := by rw [Nat.pow_succ']; omega
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · simp only [bv_ofNat_add] at m0 ⊢; exact (fr hm (by omega) (fun r hrm => by have := hr r hrm; omega)).trans m0
        · simp only [bv_ofNat_add] at m1 ⊢; exact (fr hm (by omega) (fun r hrm => by have := hr r hrm; omega)).trans m1
        · rw [hcL] at vl ⊢; exact ih (d + 1) (2 * i) xl (by omega) (by omega) (by rw [Nat.pow_succ']; omega) (fun hm0 => by omega) fl vl
        · rw [hcR] at vr ⊢; exact ih (d + 1) (2 * i + 1) xr (by omega) (by omega) (by rw [Nat.pow_succ']; omega) (fun hm0 => by omega) fr' vr

theorem CompactPairAt.frame {rs : List (Nat × Nat)} {s t : MachineState} {entry l : Nat} {p : VT × VT}
    (hl : l < 4) (hE : entry + 256 + 40 * tip0 l < 2 ^ 64) (hm : MemEqOutside rs s t)
    (hc : CompactPairAt s (BitVec.ofNat 64 entry) l p)
    (hr : ∀ rng ∈ rs, rng.2 ≤ entry ∨ entry + 256 + 40 * tip0 l ≤ rng.1) :
    CompactPairAt t (BitVec.ofNat 64 entry) l p := by
  obtain ⟨a, b, hs⟩ := htShape_children hl
  have hfit := hc.fit; rw [hs] at hfit
  have hH2 : 2 ≤ htHeight l := by interval_cases l <;> decide
  exact ⟨hc.fit,
    compactVT_frame hl hE hm hr (htHeight l - 1) 1 0 p.1 le_rfl (by omega) (by decide) (by omega) hfit.1 hc.left,
    compactVT_frame hl hE hm hr (htHeight l - 1) 1 1 p.2 le_rfl (by omega) (by decide) (by omega) hfit.2 hc.right⟩

theorem CompactCache2At.frame {rs : List (Nat × Nat)} {s t : MachineState} {c2 : List (Nat × TreeCache)}
    (hm : MemEqOutside rs s t) (h : CompactCache2At s c2)
    (hcnt : ∀ rng ∈ rs, rng.2 ≤ ADDR_C2_CNT ∨ ADDR_C2_CNT + 8 ≤ rng.1)
    (harr : ∀ rng ∈ rs, rng.2 ≤ ADDR_C2 ∨ ADDR_C2 + c2.length * C2_STRIDE ≤ rng.1) :
    CompactCache2At t c2 := by
  obtain ⟨hlen, hmc, hall⟩ := h
  refine ⟨hlen, (fr hm (by decide) (fun r hr => by have := hcnt r hr; omega)).trans hmc, fun idx hidx => ?_⟩
  obtain ⟨hk, hkey, hds, hcp⟩ := hall idx hidx
  have hbound : ADDR_C2 + idx * C2_STRIDE + 256 + 40 * tip0 2 ≤ ADDR_C2 + c2.length * C2_STRIDE := by
    have hmul : idx * C2_STRIDE + C2_STRIDE ≤ c2.length * C2_STRIDE := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right C2_STRIDE (show idx + 1 ≤ c2.length by omega)
    have ht0 : tip0 2 = 512 := rfl
    have hst : C2_STRIDE = 0x5100 := rfl
    omega
  have hlt64 : ADDR_C2 + idx * C2_STRIDE + 256 + 40 * tip0 2 < 2 ^ 64 := by
    have hmul : c2.length * C2_STRIDE ≤ REJ_CAP * C2_STRIDE := Nat.mul_le_mul_right C2_STRIDE hlen
    have hcap : ADDR_C2 + REJ_CAP * C2_STRIDE < 2 ^ 64 := by decide
    omega
  refine ⟨hk, (fr hm (by omega) (fun r hr => by have := harr r hr; omega)).trans hkey, fun c hc => ?_,
    hcp.frame (by decide) hlt64 hm (fun r hr => by have := harr r hr; omega)⟩
  have hc22 : c < 22 := hc
  exact (fr hm (by omega) (fun r hr => by have := harr r hr; omega)).trans (hds c hc)

theorem CompactCache1At.frame {rs : List (Nat × Nat)} {s t : MachineState} {c1 : List ((Nat × Nat) × TreeCache)}
    (hm : MemEqOutside rs s t) (h : CompactCache1At s c1)
    (hcnt : ∀ rng ∈ rs, rng.2 ≤ ADDR_C1_CNT ∨ ADDR_C1_CNT + 8 ≤ rng.1)
    (harr : ∀ rng ∈ rs, rng.2 ≤ ADDR_C1 ∨ ADDR_C1 + c1.length * C1_STRIDE ≤ rng.1) :
    CompactCache1At t c1 := by
  obtain ⟨hlen, hmc, hall⟩ := h
  refine ⟨hlen, (fr hm (by decide) (fun r hr => by have := hcnt r hr; omega)).trans hmc, fun idx hidx => ?_⟩
  obtain ⟨hk1, hk2, hkey, hds, hcp⟩ := hall idx hidx
  have hbound : ADDR_C1 + idx * C1_STRIDE + 256 + 40 * tip0 1 ≤ ADDR_C1 + c1.length * C1_STRIDE := by
    have hmul : idx * C1_STRIDE + C1_STRIDE ≤ c1.length * C1_STRIDE := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right C1_STRIDE (show idx + 1 ≤ c1.length by omega)
    have ht0 : tip0 1 = 992 := rfl
    have hst : C1_STRIDE = 0xa100 := rfl
    omega
  have hlt64 : ADDR_C1 + idx * C1_STRIDE + 256 + 40 * tip0 1 < 2 ^ 64 := by
    have hmul : c1.length * C1_STRIDE ≤ REJ_CAP * C1_STRIDE := Nat.mul_le_mul_right C1_STRIDE hlen
    have hcap : ADDR_C1 + REJ_CAP * C1_STRIDE < 2 ^ 64 := by decide
    omega
  refine ⟨hk1, hk2, (fr hm (by omega) (fun r hr => by have := harr r hr; omega)).trans hkey, fun c hc => ?_,
    hcp.frame (by decide) hlt64 hm (fun r hr => by have := harr r hr; omega)⟩
  have hc21 : c < 21 := hc
  exact (fr hm (by omega) (fun r hr => by have := harr r hr; omega)).trans (hds c hc)

/-! ### `CODE_cache_io`: `save_pair` (`cioP 0`) and `load_pair` (`cioP 33`) -/

abbrev cioP (i : Nat) : Word := SG_PC_cache_io + BitVec.ofNat 64 (4 * i)
abbrev cioC (i n : Nat) : List (BitVec 32) := (CODE_cache_io.drop i).take n

private theorem cio_steps (i n : Nat) {r : Result} (h : symRun {} (cioC i n) (cioP i) 30 = some r)
    (hin : i + n ≤ CODE_cache_io.length) (s : MachineState) (hpc : s.pc = cioP i) (ho : r.obligs s) :
    Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_cache_io i n hin) s hpc ho

shrincs_block svPre := symRun {} (cioC 0 3) (cioP 0) 30
shrincs_block svDs  := symRun {} (cioC 3 6) (cioP 3) 30
shrincs_block svMd1 := symRun {} (cioC 9 3) (cioP 9) 30
shrincs_block svNd  := symRun {} (cioC 12 10) (cioP 12) 30
shrincs_block svMd2 := symRun {} (cioC 22 3) (cioP 22) 30
shrincs_block svNon := symRun {} (cioC 25 7) (cioP 25) 30
shrincs_block svRet := symRun {} (cioC 32 1) (cioP 32) 30

shrincs_block ldPre := symRun {} (cioC 33 2) (cioP 33) 30
shrincs_block ldDs  := symRun {} (cioC 35 6) (cioP 35) 30
shrincs_block ldMd1 := symRun {} (cioC 41 3) (cioP 41) 30
shrincs_block ldNd  := symRun {} (cioC 44 11) (cioP 44) 30
shrincs_block ldMd2 := symRun {} (cioC 55 3) (cioP 55) 30
shrincs_block ldNon := symRun {} (cioC 58 7) (cioP 58) 30
shrincs_block ldRet := symRun {} (cioC 65 1) (cioP 65) 30

private theorem sv_ds_loop {entry dsSrc : Nat} (hE8 : entry % 8 = 0) (hD8 : dsSrc % 8 = 0)
    (hEhi : entry + 184 ≤ 2 ^ 24) (hDhi : dsSrc + 176 ≤ 2 ^ 24)
    (hdisj : dsSrc + 176 ≤ entry + 8 ∨ entry + 184 ≤ dsSrc) :
    ∀ k j (s : MachineState), j + k = 22 → 1 ≤ k → s.pc = cioP 3 →
      s.getReg .x10 = BitVec.ofNat 64 entry → s.getReg .x13 = BitVec.ofNat 64 dsSrc →
      s.getReg .x5 = BitVec.ofNat 64 (8 * j) → s.getReg .x6 = 176#64 →
      ∃ t, Steps signImage s (6 * k) (6 * k) t ∧ t.pc = cioP 9 ∧
        (∀ c, j ≤ c → c < 22 → t.getMem (BitVec.ofNat 64 (entry + 8 + 8 * c)) = s.getMem (BitVec.ofNat 64 (dsSrc + 8 * c))) ∧
        RegsPreserved [.x5, .x7, .x28] s t ∧ MemEqOutside [(entry + 8 + 8 * j, entry + 184)] s t
  | 0, _, _, _, hk, _, _, _, _, _ => by omega
  | 1, j, s, hjk, _, hpc, h10, h13, h5, h6 => by
    have hj : j = 21 := by omega
    subst hj
    have hs := cio_steps 3 6 svDs (by decide) s hpc (by
      ev [svDs.res, h10, h13, h5, h6]
      exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
    refine ⟨_, hs, ?_, fun c hc1 hc2 => ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
    · ev [svDs.res, h5, h6]; decide
    · obtain rfl : c = 21 := by omega
      ev [svDs.res, h10, h13, h5]; simp
    · ev [svDs.res, h10, h13, h5]; rw [if_neg (ha _ (by omega) (by omega))]
  | k + 2, j, s, hjk, _, hpc, h10, h13, h5, h6 => by
    have hs := cio_steps 3 6 svDs (by decide) s hpc (by
      ev [svDs.res, h10, h13, h5, h6]
      exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
    set u := svDs.res.toState s
    have pu : u.pc = cioP 3 := by
      dsimp only [u]; ev [svDs.res, h5, h6]
      rw [if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 8 * j + 8 < 2 ^ 64 by omega), BitVec.toNat_ofNat, decide_eq_true_eq]; omega)]
    have ru : RegsPreserved [.x5, .x7, .x28] s u := SymState.regsPreserved rfl s _
    have mu : MemEqOutside [(entry + 8 + 8 * j, entry + 8 + 8 * j + 8)] s u := memOne (by omega) fun a ha => by
      dsimp only [u]; ev [svDs.res, h10, h13, h5]; rw [if_neg (ha _ (by omega) (by omega))]
    have wj : u.getMem (BitVec.ofNat 64 (entry + 8 + 8 * j)) = s.getMem (BitVec.ofNat 64 (dsSrc + 8 * j)) := by
      dsimp only [u]; ev [svDs.res, h10, h13, h5]
      rw [if_pos (congrArg (BitVec.ofNat 64) (by omega))]
    have u5 : u.getReg .x5 = BitVec.ofNat 64 (8 * (j + 1)) := by
      dsimp only [u]; ev [svDs.res, h5]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, st, pt, wt, rt, mt⟩ := sv_ds_loop hE8 hD8 hEhi hDhi hdisj (k + 1) (j + 1) u (by omega) (by omega) pu
      ((ru _ (by decide)).trans h10) ((ru _ (by decide)).trans h13) u5 ((ru _ (by decide)).trans h6)
    refine ⟨t, (hs.trans st).of_eq (by simp only [svDs.res]; omega) (by simp only [svDs.res]; omega), pt, fun c hc1 hc2 => ?_,
      ru.trans rt (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
    · by_cases hcj : c = j
      · subst hcj; exact (fr mt (by omega) (by rng; omega)).trans wj
      · exact (wt c (by omega) hc2).trans (fr mu (by omega) (by rng; omega))
    · rngat ha; rw [mt a (by rng; omega), mu a (by rng; omega)]

private theorem sv_nd_loop {entry heap t0 : Nat} (hE8 : entry % 8 = 0) (hH8 : heap % 8 = 0)
    (ht0 : 2 ≤ t0) (ht0hi : t0 ≤ 1024)
    (hEhi : entry + 256 + 32 * t0 ≤ 2 ^ 24) (hHhi : heap + 64 * t0 ≤ 2 ^ 24)
    (hdisj : heap + 64 * t0 ≤ entry + 288 ∨ entry + 256 + 32 * t0 ≤ heap + 64) :
    ∀ k i (s : MachineState), i + k = 2 * t0 → 2 ≤ i → 1 ≤ k → s.pc = cioP 12 →
      s.getReg .x11 = BitVec.ofNat 64 heap → s.getReg .x29 = BitVec.ofNat 64 (entry + 256) →
      s.getReg .x5 = BitVec.ofNat 64 i → s.getReg .x6 = BitVec.ofNat 64 (2 * t0) →
      ∃ t, Steps signImage s (10 * k) (10 * k) t ∧ t.pc = cioP 22 ∧
        (∀ idx, i ≤ idx → idx < 2 * t0 →
          t.getMem (BitVec.ofNat 64 (entry + 256 + 16 * idx)) = s.getMem (BitVec.ofNat 64 (heap + 32 * idx)) ∧
          t.getMem (BitVec.ofNat 64 (entry + 256 + 16 * idx + 8)) = s.getMem (BitVec.ofNat 64 (heap + 32 * idx + 8))) ∧
        RegsPreserved [.x5, .x7, .x28, .x30] s t ∧ MemEqOutside [(entry + 256 + 16 * i, entry + 256 + 32 * t0)] s t := by
  intro k
  induction k with
  | zero => intro _ _ _ _ h; omega
  | succ k ih =>
    intro i s hik hi2 _ hpc h11 h29 h5 h6
    have e5 := shlN (a := i) (k := 5) (by decide) (by omega)
    have e4 := shlN (a := i) (k := 4) (by decide) (by omega)
    have a32 : i * 2 ^ 5 = 32 * i := by omega
    have a16 : i * 2 ^ 4 = 16 * i := by omega
    have hs := cio_steps 12 10 svNd (by decide) s hpc (by
      ev [svNd.res, h11, h29, h5, h6, sh5, sh4, e5, e4, a32, a16]
      exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
    set u := svNd.res.toState s
    have ru : RegsPreserved [.x5, .x7, .x28, .x30] s u := SymState.regsPreserved rfl s _
    have mu : MemEqOutside [(entry + 256 + 16 * i, entry + 256 + 16 * i + 16)] s u := memOne (by omega) fun a ha => by
      dsimp only [u]; ev [svNd.res, h11, h29, h5, sh5, sh4, e5, e4, a32, a16]
      rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]
    have wi0 : u.getMem (BitVec.ofNat 64 (entry + 256 + 16 * i)) = s.getMem (BitVec.ofNat 64 (heap + 32 * i)) := by
      dsimp only [u]; ev [svNd.res, h11, h29, h5, sh5, sh4, e5, e4, a32, a16]
      rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; simp
    have wi1 : u.getMem (BitVec.ofNat 64 (entry + 256 + 16 * i + 8)) = s.getMem (BitVec.ofNat 64 (heap + 32 * i + 8)) := by
      dsimp only [u]; ev [svNd.res, h11, h29, h5, sh5, sh4, e5, e4, a32, a16]; simp
    cases k with
    | zero =>
      have pu : u.pc = cioP 22 := by
        dsimp only [u]; ev [svNd.res, h5, h6]
        rw [if_neg (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show i + 1 < 2 ^ 64 by omega),
          bv_ofNat_toNat_of_lt (show 2 * t0 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]
      refine ⟨u, hs.of_eq (by simp only [svNd.res]) (by simp only [svNd.res]), pu, fun idx h1 h2 => ?_, ru,
        mu.mono fun a ha => by rngat ha; rng; omega⟩
      obtain rfl : idx = i := by omega
      exact ⟨wi0, wi1⟩
    | succ k' =>
      have pu : u.pc = cioP 12 := by
        dsimp only [u]; ev [svNd.res, h5, h6]
        rw [if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show i + 1 < 2 ^ 64 by omega),
          bv_ofNat_toNat_of_lt (show 2 * t0 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]
      have u5 : u.getReg .x5 = BitVec.ofNat 64 (i + 1) := by dsimp only [u]; ev [svNd.res, h5]
      obtain ⟨t, st, pt, wt, rt, mt⟩ := ih (i + 1) u (by omega) (by omega) (by omega) pu
        ((ru _ (by decide)).trans h11) ((ru _ (by decide)).trans h29) u5 ((ru _ (by decide)).trans h6)
      refine ⟨t, (hs.trans st).of_eq (by simp only [svNd.res]; omega) (by simp only [svNd.res]; omega), pt, fun idx h1 h2 => ?_,
        ru.trans rt (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
      · by_cases hi : idx = i
        · subst hi
          exact ⟨(fr mt (by omega) (by rng; omega)).trans wi0, (fr mt (by omega) (by rng; omega)).trans wi1⟩
        · have ⟨w0, w1⟩ := wt idx (by omega) h2
          exact ⟨w0.trans (fr mu (by omega) (by rng; omega)), w1.trans (fr mu (by omega) (by rng; omega))⟩
      · rngat ha; rw [mt a (by rng; omega), mu a (by rng; omega)]

private theorem sv_non_loop {entry heap t0 : Nat} (hE8 : entry % 8 = 0) (hH8 : heap % 8 = 0)
    (ht0 : 2 ≤ t0) (ht0hi : t0 ≤ 1024)
    (hEhi : entry + 256 + 40 * t0 ≤ 2 ^ 24) (hHhi : heap + 64 * t0 ≤ 2 ^ 24)
    (hdisj : heap + 64 * t0 ≤ entry + 256 + 32 * t0 ∨ entry + 256 + 40 * t0 ≤ heap + 32 * t0) :
    ∀ k i (s : MachineState), i + k = 2 * t0 → t0 ≤ i → 1 ≤ k → s.pc = cioP 25 →
      s.getReg .x11 = BitVec.ofNat 64 heap → s.getReg .x29 = BitVec.ofNat 64 (entry + 256 + 32 * t0 + 8 * (i - t0)) →
      s.getReg .x5 = BitVec.ofNat 64 i → s.getReg .x6 = BitVec.ofNat 64 (2 * t0) →
      ∃ t, Steps signImage s (7 * k) (7 * k) t ∧ t.pc = cioP 32 ∧
        (∀ idx, i ≤ idx → idx < 2 * t0 →
          t.getMem (BitVec.ofNat 64 (entry + 256 + 32 * t0 + 8 * (idx - t0))) = s.getMem (BitVec.ofNat 64 (heap + 32 * idx + 24))) ∧
        RegsPreserved [.x5, .x7, .x28, .x29] s t ∧
        MemEqOutside [(entry + 256 + 32 * t0 + 8 * (i - t0), entry + 256 + 40 * t0)] s t := by
  intro k
  induction k with
  | zero => intro _ _ _ _ h; omega
  | succ k ih =>
    intro i s hik hit0 _ hpc h11 h29 h5 h6
    have e5 := shlN (a := i) (k := 5) (by decide) (by omega)
    have a32 : i * 2 ^ 5 = 32 * i := by omega
    have hs := cio_steps 25 7 svNon (by decide) s hpc (by
      ev [svNon.res, h11, h29, h5, h6, sh5, e5, a32]
      exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
    set u := svNon.res.toState s
    have ru : RegsPreserved [.x5, .x7, .x28, .x29] s u := SymState.regsPreserved rfl s _
    have mu : MemEqOutside [(entry + 256 + 32 * t0 + 8 * (i - t0), entry + 256 + 32 * t0 + 8 * (i - t0) + 8)] s u :=
      memOne (by omega) fun a ha => by
        dsimp only [u]; ev [svNon.res, h11, h29, h5, sh5, e5, a32]; rw [if_neg (ha _ (by omega) (by omega))]
    have wi : u.getMem (BitVec.ofNat 64 (entry + 256 + 32 * t0 + 8 * (i - t0))) = s.getMem (BitVec.ofNat 64 (heap + 32 * i + 24)) := by
      dsimp only [u]; ev [svNon.res, h11, h29, h5, sh5, e5, a32]; simp
    cases k with
    | zero =>
      have pu : u.pc = cioP 32 := by
        dsimp only [u]; ev [svNon.res, h5, h6]
        rw [if_neg (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show i + 1 < 2 ^ 64 by omega),
          bv_ofNat_toNat_of_lt (show 2 * t0 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]
      refine ⟨u, hs.of_eq (by simp only [svNon.res]) (by simp only [svNon.res]), pu, fun idx h1 h2 => ?_, ru,
        mu.mono fun a ha => by rngat ha; rng; omega⟩
      obtain rfl : idx = i := by omega
      exact wi
    | succ k' =>
      have pu : u.pc = cioP 25 := by
        dsimp only [u]; ev [svNon.res, h5, h6]
        rw [if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show i + 1 < 2 ^ 64 by omega),
          bv_ofNat_toNat_of_lt (show 2 * t0 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]
      have u5 : u.getReg .x5 = BitVec.ofNat 64 (i + 1) := by dsimp only [u]; ev [svNon.res, h5]
      have u29 : u.getReg .x29 = BitVec.ofNat 64 (entry + 256 + 32 * t0 + 8 * (i + 1 - t0)) := by
        dsimp only [u]; ev [svNon.res, h29]; exact congrArg (BitVec.ofNat 64) (by omega)
      obtain ⟨t, st, pt, wt, rt, mt⟩ := ih (i + 1) u (by omega) (by omega) (by omega) pu
        ((ru _ (by decide)).trans h11) u29 u5 ((ru _ (by decide)).trans h6)
      refine ⟨t, (hs.trans st).of_eq (by simp only [svNon.res]; omega) (by simp only [svNon.res]; omega), pt, fun idx h1 h2 => ?_,
        ru.trans rt (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
      · by_cases hi : idx = i
        · subst hi; exact (fr mt (by omega) (by rng; omega)).trans wi
        · exact (wt idx (by omega) h2).trans (fr mu (by omega) (by rng; omega))
      · rngat ha; rw [mt a (by rng; omega), mu a (by rng; omega)]

/-- **`CODE_cache_io + 0` (`save_pair`)**: saves `key`, 22 `ds` words from `dsSrc`, and `PairAt` at `heap` into `entry` (`CompactPairAt`). -/
theorem cacheSave_run {s : MachineState} {entry heap dsSrc l : Nat} {key : Word} {p : VT × VT}
    (hl : l < 4) (hpc : s.pc = SG_PC_cache_io)
    (hE8 : entry % 8 = 0) (hH8 : heap % 8 = 0) (hD8 : dsSrc % 8 = 0)
    (hEhi : entry + 256 + 40 * tip0 l ≤ 2 ^ 24) (hHhi : heap + 64 * tip0 l ≤ 2 ^ 24) (hDhi : dsSrc + 176 ≤ 2 ^ 24)
    (hDE : dsSrc + 176 ≤ entry ∨ entry + 256 + 40 * tip0 l ≤ dsSrc)
    (hHE : heap + 64 * tip0 l ≤ entry ∨ entry + 256 + 40 * tip0 l ≤ heap)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 entry) (h11 : s.getReg .x11 = BitVec.ofNat 64 heap)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (tip0 l)) (h13 : s.getReg .x13 = BitVec.ofNat 64 dsSrc)
    (h14 : s.getReg .x14 = key) (hp : PairAt s (BitVec.ofNat 64 heap) (htShape l) p) :
    ∃ t, Steps signImage s (122 + 27 * tip0 l) (122 + 27 * tip0 l) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getMem (BitVec.ofNat 64 entry) = key ∧
      (∀ c < 22, t.getMem (BitVec.ofNat 64 (entry + 8 + 8 * c)) = s.getMem (BitVec.ofNat 64 (dsSrc + 8 * c))) ∧
      CompactPairAt t (BitVec.ofNat 64 entry) l p ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s t ∧
      MemEqOutside [(entry, entry + 256 + 40 * tip0 l)] s t := by
  have ht0b : 2 ≤ tip0 l ∧ tip0 l ≤ 1024 := by interval_cases l <;> decide
  set t0 := tip0 l
  -- 1. svPre (3 insns)
  have s0 := cio_steps 0 3 svPre (by decide) s (hpc.trans (by decide)) (by ev [svPre.res, h10]; exact accN0 hE8 (by omega))
  set u0 := svPre.res.toState s
  have r0 : RegsPreserved [.x5, .x6] s u0 := SymState.regsPreserved rfl s _
  have m0 : MemEqOutside [(entry, entry + 8)] s u0 := memOne (by omega) fun a ha => by
    dsimp only [u0]; ev [svPre.res, h10]; rw [if_neg (ha _ (by omega) (by omega))]
  have wk0 : u0.getMem (BitVec.ofNat 64 entry) = key := by
    dsimp only [u0]; ev [svPre.res, h10, h14]; simp
  -- 2. svDs loop (22 * 6 = 132 insns)
  obtain ⟨u1, s1, p1, wds1, r1, m1⟩ := sv_ds_loop hE8 hD8 (by omega) hDhi (by omega) 22 0 u0 (by omega) (by omega)
    (by dsimp only [u0]; ev [svPre.res]) ((r0 _ (by decide)).trans h10) ((r0 _ (by decide)).trans h13)
    (by dsimp only [u0]; ev [svPre.res]) (by dsimp only [u0]; ev [svPre.res])
  -- 3. svMd1 (3 insns)
  have e1 := shlN (a := t0) (k := 1) (by decide) (by omega)
  have s2 := cio_steps 9 3 svMd1 (by decide) u1 p1 trivial
  set u2 := svMd1.res.toState u1
  have r2 : RegsPreserved [.x5, .x6, .x29] u1 u2 := SymState.regsPreserved rfl u1 _
  have m2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
  have R02 : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s u2 :=
    (r0.trans (c := [.x5, .x6, .x7, .x28]) r1 (by decide) (by decide)).trans r2 (by decide) (by decide)
  -- 4. svNd loop (10 * (2*t0 - 2) insns)
  obtain ⟨u3, s3, p3, wnd3, r3, m3⟩ := sv_nd_loop hE8 hH8 ht0b.1 ht0b.2 (by omega) hHhi (by omega) (2 * t0 - 2) 2 u2
    (by omega) le_rfl (by omega) (by dsimp only [u2]; ev [svMd1.res])
    ((R02 _ (by decide)).trans h11)
    (by dsimp only [u2]; ev [svMd1.res, (r1 _ (by decide)).trans ((r0 _ (by decide)).trans h10)])
    (by dsimp only [u2]; ev [svMd1.res])
    (by dsimp only [u2]; ev [svMd1.res, (r1 _ (by decide)).trans ((r0 _ (by decide)).trans h12), sh1, e1]; exact congrArg (BitVec.ofNat 64) (by omega))
  -- 5. svMd2 (3 insns)
  have e5 := shlN (a := t0) (k := 5) (by decide) (by omega)
  have s4 := cio_steps 22 3 svMd2 (by decide) u3 p3 trivial
  set u4 := svMd2.res.toState u3
  have r4 : RegsPreserved [.x5, .x7, .x29] u3 u4 := SymState.regsPreserved rfl u3 _
  have m4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
  have R04 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s u4 :=
    (R02.trans (c := [.x5, .x6, .x7, .x28, .x29, .x30]) r3 (by decide) (by decide)).trans r4 (by decide) (by decide)
  -- 6. svNon loop (7 * t0 insns)
  have u3_29 : u3.getReg .x29 = BitVec.ofNat 64 (entry + 256) :=
    (r3 .x29 (by decide)).trans (by dsimp only [u2]; ev [svMd1.res, (r1 .x10 (by decide)).trans ((r0 .x10 (by decide)).trans h10)])
  have u3_12 : u3.getReg .x12 = BitVec.ofNat 64 t0 := (r3 .x12 (by decide)).trans ((R02 .x12 (by decide)).trans h12)
  have u4_6 : u4.getReg .x6 = BitVec.ofNat 64 (2 * t0) :=
    (r4 .x6 (by decide)).trans ((r3 .x6 (by decide)).trans (by dsimp only [u2]; ev [svMd1.res, (r1 .x12 (by decide)).trans ((r0 .x12 (by decide)).trans h12), sh1, e1]; exact congrArg (BitVec.ofNat 64) (by omega)))
  obtain ⟨u5, s5, p5, wnon5, r5, m5⟩ := sv_non_loop hE8 hH8 ht0b.1 ht0b.2 hEhi hHhi (by omega) t0 t0 u4
    (by omega) le_rfl (by omega) (by dsimp only [u4]; ev [svMd2.res])
    ((R04 .x11 (by decide)).trans h11)
    (by dsimp only [u4]; ev [svMd2.res, u3_29, u3_12, sh5, e5]; exact congrArg (BitVec.ofNat 64) (by omega))
    (by dsimp only [u4]; ev [svMd2.res, u3_12])
    u4_6
  -- 7. svRet (1 insn)
  have s6 := cio_steps 32 1 svRet (by decide) u5 p5 trivial
  set u6 := svRet.res.toState u5
  have r6 : RegsPreserved [] u5 u6 := SymState.regsPreserved rfl u5 _
  have m6 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil rfl u5 _
  have R06 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s u6 :=
    (R04.trans (c := [.x5, .x6, .x7, .x28, .x29, .x30]) r5 (by decide) (by decide)).trans r6 (by decide) (by decide)
  have m02 : MemEqOutside [(entry, entry + 184)] s u2 := fun a ha => by
    rngat ha; rw [m2, m1 a (by rng; omega), m0 a (by rng; omega)]
  have m04 : MemEqOutside [(entry, entry + 256 + 32 * t0)] s u4 := fun a ha => by
    rngat ha; rw [m4, m3 a (by rng; omega), m02 a (by rng; omega)]
  have m06 : MemEqOutside [(entry, entry + 256 + 40 * t0)] s u6 := fun a ha => by
    rngat ha; rw [m6, m5 a (by rng; omega), m04 a (by rng; omega)]
  refine ⟨u6, ((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).of_eq
      (by simp only [svPre.res, svMd1.res, svMd2.res, svRet.res]; omega)
      (by simp only [svPre.res, svMd1.res, svMd2.res, svRet.res]; omega),
    ?_, ?_, fun c hc => ?_, ?_, R06, m06⟩
  · dsimp only [u6]; ev [svRet.res, (r5 .x1 (by decide)).trans (R04 .x1 (by decide))]; rfl
  · rw [m6, fr m5 (by omega) (by rng; omega), m4, fr m3 (by omega) (by rng; omega), m2, fr m1 (by omega) (by rng; omega), wk0]
  · rw [m6, fr m5 (by omega) (by rng; omega), m4, fr m3 (by omega) (by rng; omega), m2, wds1 c (by omega) hc,
      fr m0 (by omega) (by rng; omega)]
  · refine pairAt_to_compact hl (by omega) (by omega) hp (fun i hi2 hi => ?_) (fun i hit0 hi => ?_)
    · have ⟨w0, w1⟩ := wnd3 i hi2 hi
      refine ⟨?_, ?_⟩
      · rw [m6, fr m5 (by omega) (by rng; omega), m4, w0, fr m02 (by omega) (by rng; omega)]
      · rw [m6, fr m5 (by omega) (by rng; omega), m4, w1, fr m02 (by omega) (by rng; omega)]
    · rw [m6, wnon5 i hit0 hi, fr m04 (by omega) (by rng; omega)]

private theorem ld_ds_loop {entry dsDst : Nat} (hE8 : entry % 8 = 0) (hD8 : dsDst % 8 = 0)
    (hEhi : entry + 184 ≤ 2 ^ 24) (hDhi : dsDst + 176 ≤ 2 ^ 24)
    (hdisj : dsDst + 176 ≤ entry + 8 ∨ entry + 184 ≤ dsDst) :
    ∀ k j (s : MachineState), j + k = 22 → 1 ≤ k → s.pc = cioP 35 →
      s.getReg .x10 = BitVec.ofNat 64 entry → s.getReg .x13 = BitVec.ofNat 64 dsDst →
      s.getReg .x5 = BitVec.ofNat 64 (8 * j) → s.getReg .x6 = 176#64 →
      ∃ t, Steps signImage s (6 * k) (6 * k) t ∧ t.pc = cioP 41 ∧
        (∀ c, j ≤ c → c < 22 → t.getMem (BitVec.ofNat 64 (dsDst + 8 * c)) = s.getMem (BitVec.ofNat 64 (entry + 8 + 8 * c))) ∧
        RegsPreserved [.x5, .x7, .x28] s t ∧ MemEqOutside [(dsDst + 8 * j, dsDst + 176)] s t
  | 0, _, _, _, hk, _, _, _, _, _ => by omega
  | 1, j, s, hjk, _, hpc, h10, h13, h5, h6 => by
    have hj : j = 21 := by omega
    subst hj
    have hs := cio_steps 35 6 ldDs (by decide) s hpc (by
      ev [ldDs.res, h10, h13, h5, h6]
      exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
    refine ⟨_, hs, ?_, fun c hc1 hc2 => ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
    · ev [ldDs.res, h5, h6]; decide
    · obtain rfl : c = 21 := by omega
      ev [ldDs.res, h10, h13, h5]; simp
    · ev [ldDs.res, h10, h13, h5]; rw [if_neg (ha _ (by omega) (by omega))]
  | k + 2, j, s, hjk, _, hpc, h10, h13, h5, h6 => by
    have hs := cio_steps 35 6 ldDs (by decide) s hpc (by
      ev [ldDs.res, h10, h13, h5, h6]
      exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
    set u := ldDs.res.toState s
    have pu : u.pc = cioP 35 := by
      dsimp only [u]; ev [ldDs.res, h5, h6]
      rw [if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 8 * j + 8 < 2 ^ 64 by omega), BitVec.toNat_ofNat, decide_eq_true_eq]; omega)]
    have ru : RegsPreserved [.x5, .x7, .x28] s u := SymState.regsPreserved rfl s _
    have mu : MemEqOutside [(dsDst + 8 * j, dsDst + 8 * j + 8)] s u := memOne (by omega) fun a ha => by
      dsimp only [u]; ev [ldDs.res, h10, h13, h5]; rw [if_neg (ha _ (by omega) (by omega))]
    have wj : u.getMem (BitVec.ofNat 64 (dsDst + 8 * j)) = s.getMem (BitVec.ofNat 64 (entry + 8 + 8 * j)) := by
      dsimp only [u]; ev [ldDs.res, h10, h13, h5]; simp; congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
    have u5 : u.getReg .x5 = BitVec.ofNat 64 (8 * (j + 1)) := by
      dsimp only [u]; ev [ldDs.res, h5]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, st, pt, wt, rt, mt⟩ := ld_ds_loop hE8 hD8 hEhi hDhi hdisj (k + 1) (j + 1) u (by omega) (by omega) pu
      ((ru _ (by decide)).trans h10) ((ru _ (by decide)).trans h13) u5 ((ru _ (by decide)).trans h6)
    refine ⟨t, (hs.trans st).of_eq (by simp only [ldDs.res]; omega) (by simp only [ldDs.res]; omega), pt, fun c hc1 hc2 => ?_,
      ru.trans rt (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
    · by_cases hcj : c = j
      · subst hcj; exact (fr mt (by omega) (by rng; omega)).trans wj
      · exact (wt c (by omega) hc2).trans (fr mu (by omega) (by rng; omega))
    · rngat ha; rw [mt a (by rng; omega), mu a (by rng; omega)]

private theorem ld_nd_loop {entry heap t0 : Nat} (hE8 : entry % 8 = 0) (hH8 : heap % 8 = 0)
    (ht0 : 2 ≤ t0) (ht0hi : t0 ≤ 1024)
    (hEhi : entry + 256 + 32 * t0 ≤ 2 ^ 24) (hHhi : heap + 64 * t0 ≤ 2 ^ 24)
    (hdisj : heap + 64 * t0 ≤ entry + 288 ∨ entry + 256 + 32 * t0 ≤ heap + 64) :
    ∀ k i (s : MachineState), i + k = 2 * t0 → 2 ≤ i → 1 ≤ k → s.pc = cioP 44 →
      s.getReg .x11 = BitVec.ofNat 64 heap → s.getReg .x29 = BitVec.ofNat 64 (entry + 256) →
      s.getReg .x5 = BitVec.ofNat 64 i → s.getReg .x6 = BitVec.ofNat 64 (2 * t0) →
      ∃ t, Steps signImage s (11 * k) (11 * k) t ∧ t.pc = cioP 55 ∧
        (∀ idx, i ≤ idx → idx < 2 * t0 →
          t.getMem (BitVec.ofNat 64 (heap + 32 * idx)) = s.getMem (BitVec.ofNat 64 (entry + 256 + 16 * idx)) ∧
          t.getMem (BitVec.ofNat 64 (heap + 32 * idx + 8)) = s.getMem (BitVec.ofNat 64 (entry + 256 + 16 * idx + 8)) ∧
          t.getMem (BitVec.ofNat 64 (heap + 32 * idx + 16)) = 0#64) ∧
        RegsPreserved [.x5, .x7, .x28, .x30] s t ∧ MemEqOutside [(heap + 32 * i, heap + 64 * t0)] s t := by
  intro k
  induction k with
  | zero => intro _ _ _ _ h; omega
  | succ k ih =>
    intro i s hik hi2 _ hpc h11 h29 h5 h6
    have e5 := shlN (a := i) (k := 5) (by decide) (by omega)
    have e4 := shlN (a := i) (k := 4) (by decide) (by omega)
    have a32 : i * 2 ^ 5 = 32 * i := by omega
    have a16 : i * 2 ^ 4 = 16 * i := by omega
    have hs := cio_steps 44 11 ldNd (by decide) s hpc (by
      ev [ldNd.res, h11, h29, h5, h6, sh5, sh4, e5, e4, a32, a16]
      exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
    set u := ldNd.res.toState s
    have ru : RegsPreserved [.x5, .x7, .x28, .x30] s u := SymState.regsPreserved rfl s _
    have mu : MemEqOutside [(heap + 32 * i, heap + 32 * i + 24)] s u := memOne (by omega) fun a ha => by
      dsimp only [u]; ev [ldNd.res, h11, h29, h5, sh5, sh4, e5, e4, a32, a16]
      rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]
    have wi0 : u.getMem (BitVec.ofNat 64 (heap + 32 * i)) = s.getMem (BitVec.ofNat 64 (entry + 256 + 16 * i)) := by
      dsimp only [u]; ev [ldNd.res, h11, h29, h5, sh5, sh4, e5, e4, a32, a16]
      rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega))]; simp
    have wi1 : u.getMem (BitVec.ofNat 64 (heap + 32 * i + 8)) = s.getMem (BitVec.ofNat 64 (entry + 256 + 16 * i + 8)) := by
      dsimp only [u]; ev [ldNd.res, h11, h29, h5, sh5, sh4, e5, e4, a32, a16]
      rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; simp
    have wi2 : u.getMem (BitVec.ofNat 64 (heap + 32 * i + 16)) = 0#64 := by
      dsimp only [u]; ev [ldNd.res, h11, h29, h5, sh5, sh4, e5, e4, a32, a16]; simp
    cases k with
    | zero =>
      have pu : u.pc = cioP 55 := by
        dsimp only [u]; ev [ldNd.res, h5, h6]
        rw [if_neg (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show i + 1 < 2 ^ 64 by omega),
          bv_ofNat_toNat_of_lt (show 2 * t0 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]
      refine ⟨u, hs.of_eq (by simp only [ldNd.res]) (by simp only [ldNd.res]), pu, fun idx h1 h2 => ?_, ru,
        mu.mono fun a ha => by rngat ha; rng; omega⟩
      obtain rfl : idx = i := by omega
      exact ⟨wi0, wi1, wi2⟩
    | succ k' =>
      have pu : u.pc = cioP 44 := by
        dsimp only [u]; ev [ldNd.res, h5, h6]
        rw [if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show i + 1 < 2 ^ 64 by omega),
          bv_ofNat_toNat_of_lt (show 2 * t0 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]
      have u5 : u.getReg .x5 = BitVec.ofNat 64 (i + 1) := by dsimp only [u]; ev [ldNd.res, h5]
      obtain ⟨t, st, pt, wt, rt, mt⟩ := ih (i + 1) u (by omega) (by omega) (by omega) pu
        ((ru _ (by decide)).trans h11) ((ru _ (by decide)).trans h29) u5 ((ru _ (by decide)).trans h6)
      refine ⟨t, (hs.trans st).of_eq (by simp only [ldNd.res]; omega) (by simp only [ldNd.res]; omega), pt, fun idx h1 h2 => ?_,
        ru.trans rt (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
      · by_cases hi : idx = i
        · subst hi
          exact ⟨(fr mt (by omega) (by rng; omega)).trans wi0, (fr mt (by omega) (by rng; omega)).trans wi1,
            (fr mt (by omega) (by rng; omega)).trans wi2⟩
        · have ⟨w0, w1, w2⟩ := wt idx (by omega) h2
          exact ⟨w0.trans (fr mu (by omega) (by rng; omega)), w1.trans (fr mu (by omega) (by rng; omega)), w2⟩
      · rngat ha; rw [mt a (by rng; omega), mu a (by rng; omega)]

private theorem ld_non_loop {entry heap t0 : Nat} (hE8 : entry % 8 = 0) (hH8 : heap % 8 = 0)
    (ht0 : 2 ≤ t0) (ht0hi : t0 ≤ 1024)
    (hEhi : entry + 256 + 40 * t0 ≤ 2 ^ 24) (hHhi : heap + 64 * t0 ≤ 2 ^ 24)
    (hdisj : heap + 64 * t0 ≤ entry + 256 + 32 * t0 ∨ entry + 256 + 40 * t0 ≤ heap + 32 * t0) :
    ∀ k i (s : MachineState), i + k = 2 * t0 → t0 ≤ i → 1 ≤ k → s.pc = cioP 58 →
      s.getReg .x11 = BitVec.ofNat 64 heap → s.getReg .x29 = BitVec.ofNat 64 (entry + 256 + 32 * t0 + 8 * (i - t0)) →
      s.getReg .x5 = BitVec.ofNat 64 i → s.getReg .x6 = BitVec.ofNat 64 (2 * t0) →
      ∃ t, Steps signImage s (7 * k) (7 * k) t ∧ t.pc = cioP 65 ∧
        (∀ idx, i ≤ idx → idx < 2 * t0 →
          t.getMem (BitVec.ofNat 64 (heap + 32 * idx + 24)) = s.getMem (BitVec.ofNat 64 (entry + 256 + 32 * t0 + 8 * (idx - t0)))) ∧
        (∀ a : Word, (∀ idx, i ≤ idx → idx < 2 * t0 → a ≠ BitVec.ofNat 64 (heap + 32 * idx + 24)) → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x5, .x7, .x28, .x29] s t ∧ MemEqOutside [(heap + 32 * i, heap + 64 * t0)] s t := by
  intro k
  induction k with
  | zero => intro _ _ _ _ h; omega
  | succ k ih =>
    intro i s hik hit0 _ hpc h11 h29 h5 h6
    have e5 := shlN (a := i) (k := 5) (by decide) (by omega)
    have a32 : i * 2 ^ 5 = 32 * i := by omega
    have hs := cio_steps 58 7 ldNon (by decide) s hpc (by
      ev [ldNon.res, h11, h29, h5, h6, sh5, e5, a32]
      exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
    set u := ldNon.res.toState s
    have ru : RegsPreserved [.x5, .x7, .x28, .x29] s u := SymState.regsPreserved rfl s _
    have muExact : ∀ a : Word, a ≠ BitVec.ofNat 64 (heap + 32 * i + 24) → u.getMem a = s.getMem a := fun a ha => by
      dsimp only [u]; ev [ldNon.res, h11, h29, h5, sh5, e5, a32]; rw [if_neg ha]
    have mu : MemEqOutside [(heap + 32 * i + 24, heap + 32 * i + 32)] s u := memOne (by omega) fun a ha =>
      muExact a (ha _ (by omega) (by omega))
    have wi : u.getMem (BitVec.ofNat 64 (heap + 32 * i + 24)) = s.getMem (BitVec.ofNat 64 (entry + 256 + 32 * t0 + 8 * (i - t0))) := by
      dsimp only [u]; ev [ldNon.res, h11, h29, h5, sh5, e5, a32]; simp
    cases k with
    | zero =>
      have pu : u.pc = cioP 65 := by
        dsimp only [u]; ev [ldNon.res, h5, h6]
        rw [if_neg (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show i + 1 < 2 ^ 64 by omega),
          bv_ofNat_toNat_of_lt (show 2 * t0 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]
      refine ⟨u, hs.of_eq (by simp only [ldNon.res]) (by simp only [ldNon.res]), pu, fun idx h1 h2 => ?_,
        fun a ha => muExact a (ha i le_rfl (by omega)), ru, mu.mono fun a ha => by rngat ha; rng; omega⟩
      obtain rfl : idx = i := by omega
      exact wi
    | succ k' =>
      have pu : u.pc = cioP 58 := by
        dsimp only [u]; ev [ldNon.res, h5, h6]
        rw [if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show i + 1 < 2 ^ 64 by omega),
          bv_ofNat_toNat_of_lt (show 2 * t0 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]
      have u5 : u.getReg .x5 = BitVec.ofNat 64 (i + 1) := by dsimp only [u]; ev [ldNon.res, h5]
      have u29 : u.getReg .x29 = BitVec.ofNat 64 (entry + 256 + 32 * t0 + 8 * (i + 1 - t0)) := by
        dsimp only [u]; ev [ldNon.res, h29]; exact congrArg (BitVec.ofNat 64) (by omega)
      obtain ⟨t, st, pt, wt, mEx, rt, mt⟩ := ih (i + 1) u (by omega) (by omega) (by omega) pu
        ((ru _ (by decide)).trans h11) u29 u5 ((ru _ (by decide)).trans h6)
      refine ⟨t, (hs.trans st).of_eq (by simp only [ldNon.res]; omega) (by simp only [ldNon.res]; omega), pt, fun idx h1 h2 => ?_,
        fun a ha => (mEx a fun idx h1 h2 => ha idx (by omega) h2).trans (muExact a (ha i le_rfl (by omega))),
        ru.trans rt (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
      · by_cases hi : idx = i
        · subst hi; exact (fr mt (by omega) (by rng; omega)).trans wi
        · exact (wt idx (by omega) h2).trans (fr mu (by omega) (by rng; omega))
      · rngat ha; rw [mt a (by rng; omega), mu a (by rng; omega)]

/-- **`CODE_cache_io + 33` (`load_pair`)**: restores 22 `ds` words into `dsDst` and `CompactPairAt` at `entry` into `PairAt` at `heap`. -/
theorem cacheLoad_run {s : MachineState} {entry heap dsDst l : Nat} {p : VT × VT}
    (hl : l < 4) (hpc : s.pc = cioP 33)
    (hE8 : entry % 8 = 0) (hH8 : heap % 8 = 0) (hD8 : dsDst % 8 = 0)
    (hEhi : entry + 256 + 40 * tip0 l ≤ 2 ^ 24) (hHhi : heap + 64 * tip0 l ≤ 2 ^ 24) (hDhi : dsDst + 176 ≤ 2 ^ 24)
    (hDE : dsDst + 176 ≤ entry ∨ entry + 256 + 40 * tip0 l ≤ dsDst)
    (hHE : heap + 64 * tip0 l ≤ entry ∨ entry + 256 + 40 * tip0 l ≤ heap)
    (hDH : dsDst + 176 ≤ heap + 64 ∨ heap + 64 * tip0 l ≤ dsDst)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 entry) (h11 : s.getReg .x11 = BitVec.ofNat 64 heap)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (tip0 l)) (h13 : s.getReg .x13 = BitVec.ofNat 64 dsDst)
    (hc : CompactPairAt s (BitVec.ofNat 64 entry) l p) :
    ∃ t, Steps signImage s (119 + 29 * tip0 l) (119 + 29 * tip0 l) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ c < 22, t.getMem (BitVec.ofNat 64 (dsDst + 8 * c)) = s.getMem (BitVec.ofNat 64 (entry + 8 + 8 * c))) ∧
      PairAt t (BitVec.ofNat 64 heap) (htShape l) p ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s t ∧
      MemEqOutside [(dsDst, dsDst + 176), (heap + 64, heap + 64 * tip0 l)] s t := by
  have ht0b : 2 ≤ tip0 l ∧ tip0 l ≤ 1024 := by interval_cases l <;> decide
  set t0 := tip0 l
  -- 1. ldPre (2 insns)
  have s0 := cio_steps 33 2 ldPre (by decide) s hpc trivial
  set u0 := ldPre.res.toState s
  have r0 : RegsPreserved [.x5, .x6] s u0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  -- 2. ldDs loop (132 insns)
  obtain ⟨u1, s1, p1, wds1, r1, m1⟩ := ld_ds_loop hE8 hD8 (by omega) hDhi (by omega) 22 0 u0 (by omega) (by omega)
    (by dsimp only [u0]; ev [ldPre.res]) ((r0 _ (by decide)).trans h10) ((r0 _ (by decide)).trans h13)
    (by dsimp only [u0]; ev [ldPre.res]) (by dsimp only [u0]; ev [ldPre.res])
  -- 3. ldMd1 (3 insns)
  have e1 := shlN (a := t0) (k := 1) (by decide) (by omega)
  have s2 := cio_steps 41 3 ldMd1 (by decide) u1 p1 trivial
  set u2 := ldMd1.res.toState u1
  have r2 : RegsPreserved [.x5, .x6, .x29] u1 u2 := SymState.regsPreserved rfl u1 _
  have m2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
  have R02 : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s u2 :=
    (r0.trans (c := [.x5, .x6, .x7, .x28]) r1 (by decide) (by decide)).trans r2 (by decide) (by decide)
  -- 4. ldNd loop (11 * (2*t0 - 2) insns)
  obtain ⟨u3, s3, p3, wnd3, r3, m3⟩ := ld_nd_loop hE8 hH8 ht0b.1 ht0b.2 (by omega) hHhi (by omega) (2 * t0 - 2) 2 u2
    (by omega) le_rfl (by omega) (by dsimp only [u2]; ev [ldMd1.res])
    ((R02 _ (by decide)).trans h11)
    (by dsimp only [u2]; ev [ldMd1.res, (r1 _ (by decide)).trans ((r0 _ (by decide)).trans h10)])
    (by dsimp only [u2]; ev [ldMd1.res])
    (by dsimp only [u2]; ev [ldMd1.res, (r1 _ (by decide)).trans ((r0 _ (by decide)).trans h12), sh1, e1]; exact congrArg (BitVec.ofNat 64) (by omega))
  -- 5. ldMd2 (3 insns)
  have e5 := shlN (a := t0) (k := 5) (by decide) (by omega)
  have s4 := cio_steps 55 3 ldMd2 (by decide) u3 p3 trivial
  set u4 := ldMd2.res.toState u3
  have r4 : RegsPreserved [.x5, .x7, .x29] u3 u4 := SymState.regsPreserved rfl u3 _
  have m4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
  have R04 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s u4 :=
    (R02.trans (c := [.x5, .x6, .x7, .x28, .x29, .x30]) r3 (by decide) (by decide)).trans r4 (by decide) (by decide)
  -- 6. ldNon loop (7 * t0 insns)
  have u3_29 : u3.getReg .x29 = BitVec.ofNat 64 (entry + 256) :=
    (r3 .x29 (by decide)).trans (by dsimp only [u2]; ev [ldMd1.res, (r1 .x10 (by decide)).trans ((r0 .x10 (by decide)).trans h10)])
  have u3_12 : u3.getReg .x12 = BitVec.ofNat 64 t0 := (r3 .x12 (by decide)).trans ((R02 .x12 (by decide)).trans h12)
  have u4_6 : u4.getReg .x6 = BitVec.ofNat 64 (2 * t0) :=
    (r4 .x6 (by decide)).trans ((r3 .x6 (by decide)).trans (by dsimp only [u2]; ev [ldMd1.res, (r1 .x12 (by decide)).trans ((r0 .x12 (by decide)).trans h12), sh1, e1]; exact congrArg (BitVec.ofNat 64) (by omega)))
  obtain ⟨u5, s5, p5, wnon5, mEx5, r5, m5⟩ := ld_non_loop hE8 hH8 ht0b.1 ht0b.2 hEhi hHhi (by omega) t0 t0 u4
    (by omega) le_rfl (by omega) (by dsimp only [u4]; ev [ldMd2.res])
    ((R04 .x11 (by decide)).trans h11)
    (by dsimp only [u4]; ev [ldMd2.res, u3_29, u3_12, sh5, e5]; exact congrArg (BitVec.ofNat 64) (by omega))
    (by dsimp only [u4]; ev [ldMd2.res, u3_12])
    u4_6
  -- 7. ldRet (1 insn)
  have s6 := cio_steps 65 1 ldRet (by decide) u5 p5 trivial
  set u6 := ldRet.res.toState u5
  have r6 : RegsPreserved [] u5 u6 := SymState.regsPreserved rfl u5 _
  have m6 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil rfl u5 _
  have R06 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s u6 :=
    (R04.trans (c := [.x5, .x6, .x7, .x28, .x29, .x30]) r5 (by decide) (by decide)).trans r6 (by decide) (by decide)
  have m02 : MemEqOutside [(dsDst, dsDst + 176)] s u2 := fun a ha => by
    rngat ha; rw [m2, m1 a (by rng; omega), m0]
  have m04 : MemEqOutside [(dsDst, dsDst + 176), (heap + 64, heap + 64 * t0)] s u4 := fun a ha => by
    rngat ha; rw [m4, m3 a (by rng; omega), m02 a (by rng; omega)]
  have m06 : MemEqOutside [(dsDst, dsDst + 176), (heap + 64, heap + 64 * t0)] s u6 := fun a ha => by
    rngat ha; rw [m6, m5 a (by rng; omega), m04 a (by rng; omega)]
  refine ⟨u6, ((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).of_eq
      (by simp only [ldPre.res, ldMd1.res, ldMd2.res, ldRet.res]; omega)
      (by simp only [ldPre.res, ldMd1.res, ldMd2.res, ldRet.res]; omega),
    ?_, fun c hc => ?_, ?_, R06, m06⟩
  · dsimp only [u6]; ev [ldRet.res, (r5 .x1 (by decide)).trans (R04 .x1 (by decide))]; rfl
  · rw [m6, fr m5 (by omega) (by rng; omega), m4, fr m3 (by omega) (by rng; omega), m2, wds1 c (by omega) hc, m0]
  · refine compact_to_pairAt hl (by omega) (by omega) hc (fun i hi2 hi => ?_) (fun i hit0 hi => ?_)
    · have ⟨w0, w1, w2⟩ := wnd3 i hi2 hi
      have hne0 : ∀ idx, t0 ≤ idx → idx < 2 * t0 → BitVec.ofNat 64 (heap + 32 * i) ≠ BitVec.ofNat 64 (heap + 32 * idx + 24) :=
        fun idx _ h => ofNat_ne (by omega) (by omega) (by omega)
      have hne1 : ∀ idx, t0 ≤ idx → idx < 2 * t0 → BitVec.ofNat 64 (heap + 32 * i + 8) ≠ BitVec.ofNat 64 (heap + 32 * idx + 24) :=
        fun idx _ h => ofNat_ne (by omega) (by omega) (by omega)
      have hne2 : ∀ idx, t0 ≤ idx → idx < 2 * t0 → BitVec.ofNat 64 (heap + 32 * i + 16) ≠ BitVec.ofNat 64 (heap + 32 * idx + 24) :=
        fun idx _ h => ofNat_ne (by omega) (by omega) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [m6, mEx5 _ hne0, m4, w0, fr m02 (by omega) (by rng; omega)]
      · rw [m6, mEx5 _ hne1, m4, w1, fr m02 (by omega) (by rng; omega)]
      · rw [m6, mEx5 _ hne2, m4, w2]
    · rw [m6, wnon5 i hit0 hi, fr m04 (by omega) (by rng; omega)]

/-! ### `CODE_hs_ub` and `CODE_hs_again + 11` (`hdr_go`) -/

shrincs_block hub := symRun { noAlias := true } CODE_hs_ub SG_PC_hs_ub 60
shrincs_block hdrGo := symRun {} ((CODE_hs_again.drop 11).take 7) (SG_PC_hs_again + 44#64) 60
shrincs_block hdrPad := symRun {} ((CODE_hash_merge_m.drop 10).take 2) (SG_PC_hash_merge_m + 40#64) 60

theorem hdr_or_all : ∀ l < 4, ∀ lf < 1024, (BitVec.ofNat 64 (l * 2 ^ 8) ||| 4#64) ||| BitVec.ofNat 64 (lf * 2 ^ 12) = BitVec.ofNat 64 (4 + l * 2 ^ 8 + lf * 2 ^ 12) := by
  decide +kernel

theorem hsUb_run {s : MachineState} {l tr lf cr : Nat} {cap : Word} (hpc : s.pc = SG_PC_hs_ub) (hl : l < 4) (hlf : lf < 1024)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tr) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 cr) (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l))
    (hm : s.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * l + 56)) = cap) :
    ∃ t, Steps signImage s 17 17 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getMem (ubA 0) = BitVec.ofNat 64 (4 + l * 2 ^ 8 + lf * 2 ^ 12) ∧ t.getMem (ubA 8) = BitVec.ofNat 64 tr ∧
      t.getMem (ubA 48) = 0#64 ∧ t.getMem (ubA 56) = 0#64 ∧ t.getMem (ubA 96) = BitVec.ofNat 64 cr ∧
      t.getMem (ubA 104) = BitVec.ofNat 64 (RODATA_LO + 128 * l) ∧ t.getMem (ubA 112) = cap ∧
      t.getMem (ubA 120) = BitVec.ofNat 64 SKIP_K ∧ t.getMem (ubA 144) = 0#64 ∧
      RegsPreserved [.x5, .x6, .x7] s t ∧ MemEqOutside [(0x4900, 0x49b8)] s t := by
  have hR : RODATA_LO = 16775792 := rfl
  have e8 := shlN (a := l) (k := 8) (by decide) (by omega)
  have e12 := shlN (a := lf) (k := 12) (by decide) (by omega)
  have eh := hdr_or_all l hl lf hlf
  have s8 : (8#64 : Word).toNat % 64 = 8 := rfl
  have s12 : (12#64 : Word).toNat % 64 = 12 := rfl
  rw [hR] at h27 hm ⊢
  have q : ∀ n : Nat, n < 0x5000 → (BitVec.ofNat 64 (16775792 + 128 * l + 56) = BitVec.ofNat 64 n) = False := fun n hn => eq_false (ofNat_ne (by omega) (by omega) (by omega))
  have q' : ∀ n : Nat, n < 0x5000 → (BitVec.ofNat 64 n = BitVec.ofNat 64 (16775792 + 128 * l + 56)) = False := fun n hn => eq_false (ofNat_ne (by omega) (by omega) (by omega))
  have ac : accessValid (BitVec.ofNat 64 (16775792 + 128 * l + 56)) 8 = true := accN0 (by omega) (by omega)
  have hs := symRun_sound hub codeAt_SG_hs_ub s hpc (by
    ev [hub.res, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh]
    simp [q, q', ac]
    try decide)
  refine ⟨_, hs, by ev [hub.res]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, memOne (by decide) fun a ha => ?_⟩
  · ev [hub.res, ubA, ADDR_UB, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh, hm]; simp
  · ev [hub.res, ubA, ADDR_UB, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh, hm]; simp
  · ev [hub.res, ubA, ADDR_UB, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh, hm]; simp
  · ev [hub.res, ubA, ADDR_UB, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh, hm]; simp
  · ev [hub.res, ubA, ADDR_UB, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh, hm]; simp
  · ev [hub.res, ubA, ADDR_UB, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh, hm]; simp
  · ev [hub.res, ubA, ADDR_UB, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh, hm]; simp
  · ev [hub.res, ubA, ADDR_UB, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh, hm]; simp [SKIP_K]
  · ev [hub.res, ubA, ADDR_UB, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh, hm]; simp
  · have k : ∀ n : Nat, 0x4900 ≤ n → n < 0x49b8 → a ≠ BitVec.ofNat 64 n := ha
    ev [hub.res, h20, h21, h22, h27, h12, s8, s12, e8, e12, eh, hm]
    simp [k]

/-- Shared tail `CODE_hs_again[11..17]` + `hash_merge_m[10..11]` (`hdr_go`): writes header, tree, and zero padding to `ADDR_HBUF` and enters `hash64_go`. -/
theorem hdrGo_run {s : MachineState} {l tr lf : Nat} (hpc : s.pc = SG_PC_hs_again + 44#64) (hgp : s.getReg .x3 = 0x1000#64)
    (hl : l < 4) (hlf : lf < 1024) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tr)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) :
    ∃ t, Steps signImage s 9 9 t ∧ t.pc = SG_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12) ∧
      t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 0)) = BitVec.ofNat 64 (4 + l * 2 ^ 8 + lf * 2 ^ 12) ∧
      t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 1)) = BitVec.ofNat 64 tr ∧
      t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 6)) = 0#64 ∧
      t.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * 7)) = 0#64 ∧
      RegsPreserved [.x6, .x7] s t ∧ MemEqOutside [(0x1000, 0x1010), (0x1030, 0x1040)] s t := by
  have hc : CodeAt signImage (SG_PC_hs_again + 44#64) ((CODE_hs_again.drop 11).take 7) := CodeAt.sub codeAt_SG_hs_again 11 7 (by decide)
  have hc2 : CodeAt signImage (SG_PC_hash_merge_m + 40#64) ((CODE_hash_merge_m.drop 10).take 2) := CodeAt.sub codeAt_SG_hash_merge_m 10 2 (by decide)
  have e8 := shlN (a := l) (k := 8) (by decide) (by omega)
  have e12 := shlN (a := lf) (k := 12) (by decide) (by omega)
  have eh := hdr_or_all l hl lf hlf
  have s8 : (8#64 : Word).toNat % 64 = 8 := rfl
  have s12 : (12#64 : Word).toNat % 64 = 12 := rfl
  have st1 : Steps signImage s 7 7 (hdrGo.res.toState s) := symRun_sound hdrGo hc s hpc (by ev [hdrGo.res, hgp]; decide)
  have p1 : (hdrGo.res.toState s).pc = SG_PC_hash_merge_m + 40#64 := by simp only [Result.toState_pc, hdrGo.res, E.eval]; decide
  have r1 : RegsPreserved [.x6, .x7] s (hdrGo.res.toState s) := SymState.regsPreserved rfl s _
  have st2 : Steps signImage (hdrGo.res.toState s) 2 2 (hdrPad.res.toState (hdrGo.res.toState s)) :=
    symRun_sound hdrPad hc2 (hdrGo.res.toState s) p1 (by ev [hdrPad.res, r1 .x3 (by decide), hgp]; decide)
  have r2 : RegsPreserved [] (hdrGo.res.toState s) (hdrPad.res.toState (hdrGo.res.toState s)) := SymState.regsPreserved rfl _ _
  refine ⟨_, st1.trans st2, by simp only [Result.toState_pc, hdrPad.res, E.eval]; decide, ?_, ?_, ?_, ?_,
    r1.trans r2 (fun _ h => h) (by decide), fun a ha => ?_⟩
  · ev [hdrPad.res, hdrGo.res, r1 .x3 (by decide), hgp, h20, h21, h22, s8, s12, e8, e12, eh, ADDR_HBUF]; simp
  · ev [hdrPad.res, hdrGo.res, r1 .x3 (by decide), hgp, h20, h21, h22, s8, s12, e8, e12, eh, ADDR_HBUF]; simp
  · ev [hdrPad.res, r1 .x3 (by decide), hgp, ADDR_HBUF]; simp
  · ev [hdrPad.res, r1 .x3 (by decide), hgp, ADDR_HBUF]; simp
  · rngat ha
    have h0 : a ≠ 0x1000#64 := fun e => by subst e; simp at ha
    have h1 : a ≠ 0x1008#64 := fun e => by subst e; simp at ha
    have h6 : a ≠ 0x1030#64 := fun e => by subst e; simp at ha
    have h7 : a ≠ 0x1038#64 := fun e => by subst e; simp at ha
    ev [hdrPad.res, hdrGo.res, r1 .x3 (by decide), hgp, h0, h1, h6, h7]; simp [h0, h1, h6, h7]

/-- Calling `SG_PC_hs_again + 44#64` with `a, b` already stored at `0x1010..0x1028` executes `hQuery (wireHWots l tr lf 0 a b)` and returns to `x1 &&& ~~~1`. -/
theorem againGo_run {s : MachineState} {l tr lf : Nat} {a b : Node}
    (hpc : s.pc = SG_PC_hs_again + 44#64) (hgp : s.getReg .x3 = 0x1000#64)
    (hl : l < 4) (hlf : lf < 1024)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h21 : s.getReg .x21 = BitVec.ofNat 64 tr) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf)
    (ha0 : s.getMem (ADDR_HBUF + 16#64) = nodeLo0 a) (ha1 : s.getMem (ADDR_HBUF + 24#64) = nodeLo1 a)
    (hb0 : s.getMem (ADDR_HBUF + 32#64) = nodeLo0 b) (hb1 : s.getMem (ADDR_HBUF + 40#64) = nodeLo1 b)
    (ka : InMerkle a) (kb : InMerkle b) :
    SimRun signImage s (hQuery (wireHWots l tr lf 0 a b)) 16 (fun t _ c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s t ∧
      MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 16 1) := by
  have ew : TAG_H_WOTS + (l % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49 = 4 + l * 2 ^ 8 + lf * 2 ^ 12 := by
    rw [merkle_hiBit_zero ka, merkle_hiBit_zero kb, Nat.mod_eq_of_lt (by omega : l < 16), Nat.mod_eq_of_lt (by omega : lf < 4096)]
    unfold TAG_H_WOTS; omega
  obtain ⟨u, s1, p1, o0, o1, o6, o7, r1, m1⟩ := hdrGo_run hpc hgp hl hlf h20 h21 h22
  have hw : ∀ j < 8, u.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) =
      if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 +
        nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49)
      else if j = 1 then BitVec.ofNat 64 tr else if j = 2 then nodeLo0 a else if j = 3 then nodeLo1 a
      else if j = 4 then nodeLo0 b else if j = 5 then nodeLo1 b else 0 := by
    intro j hj; rw [ew]
    interval_cases j
    · exact o0
    · exact o1
    · rw [m1 _ (by rng; decide)]; exact ha0
    · rw [m1 _ (by rng; decide)]; exact ha1
    · rw [m1 _ (by rng; decide)]; exact hb0
    · rw [m1 _ (by rng; decide)]; exact hb1
    · exact o6
    · exact o7
  have hh := S2769.Machine.hash64Go_spec codeAt_SG_hash_merge_m u p1 ((r1 .x3 (by decide)).trans hgp) _ hw
  have hq : mkQuery 1 le_rfl (fun j => if j = 0 then BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 + (0 % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit a * 2 ^ 48 + nodeHiBit b * 2 ^ 49)
    else if j = 1 then BitVec.ofNat 64 tr else if j = 2 then nodeLo0 a else if j = 3 then nodeLo1 a
    else if j = 4 then nodeLo0 b else if j = 5 then nodeLo1 b else 0) = wireHWots l tr lf 0 a b := rfl
  rw [hq] at hh
  refine srun (m := 7) s1 ?_ (by decide)
  refine hh.conseq (by decide) ?_
  rintro z ans c ⟨hzp, -, -, -, -, -, -, -, -, hzr, hwo, rfl⟩ _
  refine ⟨hzp.trans (by rw [r1 .x1 (by decide)]),
    r1.trans hzr (by decide) (by decide),
    fun a ha => by rngat ha; rw [hwo a (by rng; omega), m1 a (by rng; omega)],
    by simp only [Cost, ExecCost.add]; omega⟩

end ShrincsGolfCandidate.S2769.Machine.HtS
