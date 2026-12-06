import ShrincsGolfCandidate.Cubic3S.Machine.RoDataOps

/-!
# `Cubic3S` `decode_wots` pure `Codebook` / `WotsDigits` helper lemmas (`DecodeWotsPure.lean`)

Exact machine refinement for `decode_wots` (`decodeWotsCode`, `61` insns, zero stack):
- Works on both `verifyImage` and `signImage` via `CodeAt image base decodeWotsCode`.
- Matches `Codebook.decodeHWots l ans` exactly (`a0 = 1` iff `isSome`).
- On acceptance (`decodeHWots l ans = some d`), populates:
  - `DIGITS[ci] = (d ci).val` for all `ci : Fin (htL l)`
  - `CTRS + 32 = wotsStep1Idx l d`
- Proves tight step/cycle bounds (`steps ≤ 440`, `cyc ≤ 520`), register preservation,
  and memory frame `MemEqOutside [(0x1300, 0x1320), (0x1360, 0x1368)]`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.DecodeWots

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem
open ShrincsGolfCandidate.Cubic3S.Machine.RoDataOps

/-! ============================================================================
    SECTION 1: Pure `Codebook` / `WotsDigits` Helper Lemmas
    ============================================================================ -/

def HoutAt (s : MachineState) (a : BitVec 256) : Prop :=
  s.getMem ADDR_HOUT = ansWord a 0 ∧
  s.getMem (ADDR_HOUT + 8#64) = ansWord a 1 ∧
  s.getMem (ADDR_HOUT + 16#64) = ansWord a 2 ∧
  s.getMem (ADDR_HOUT + 24#64) = ansWord a 3

def DigitsAt (s : MachineState) (l : Nat) (d : WotsDigits l) : Prop :=
  ∀ ci : Fin (htL l), s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci.val) = BitVec.ofNat 8 (d ci).val

theorem htWordLim_bounds (l k : Nat) (hl : l < D_LAYERS) (hk : k < 3) :
    0 < htWordLim l k ∧ htWordLim l k ≤ 2 ^ 64 := by
  have hpos := htWordRadix_pos l k hl hk
  have hlt := htWordRadix_lt l k hl hk
  unfold htWordLim htWordQ
  refine ⟨Nat.mul_pos (Nat.div_pos (by omega) hpos) hpos, ?_⟩
  rw [Nat.mul_comm]
  exact Nat.mul_div_le (2 ^ 64) (htWordRadix l k)

theorem htWordMax_lt (l k : Nat) (hl : l < D_LAYERS) (hk : k < 3) :
    htWordMax l k < 2 ^ 64 := by
  have hb := htWordLim_bounds l k hl hk
  unfold htWordMax; omega

theorem htWordMax_iff_lt (l k : Nat) (hl : l < D_LAYERS) (hk : k < 3) (w : Word) :
    BitVec.ult (BitVec.ofNat 64 (htWordMax l k)) w = false ↔ w.toNat < htWordLim l k := by
  have hb := htWordLim_bounds l k hl hk
  have hm := htWordMax_lt l k hl hk
  simp only [BitVec.ult, bv_ofNat_toNat_of_lt hm, decide_eq_false_iff_not]
  unfold htWordMax; omega

theorem htCnt_bounds (l : Nat) (hl : l < D_LAYERS) :
    0 < htCnt0 l ∧ 0 < htCnt1 l ∧ 0 < htCnt2 l ∧
    htCnt0 l + htCnt1 l + htCnt2 l = htL l ∧
    htL l ≤ 23 ∧ htV l < 2 ^ 16 ∧ htWLo l < 128 ∧ htLHi l ≤ htL l := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

theorem htBase_eq_wlo (l ci : Nat) (hl : l < D_LAYERS) :
    htBase l ci = htWLo l + (if ci < htLHi l then 1 else 0) := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> (unfold htBase htWLo htLHi; split_ifs with h1 <;> omega)

theorem htBase_lt_128 (l ci : Nat) (hl : l < D_LAYERS) : htBase l ci < 128 := by
  rw [htBase_eq_wlo l ci hl]
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> (simp only [htWLo]; split_ifs with h1 <;> omega)

theorem bv_toNat_ofNat_mod (n k : Nat) : (BitVec.ofNat n k).toNat = k % 2 ^ n := by
  rw [BitVec.toNat_ofNat]

theorem unpackBases_mod_prod (bs : List Nat) (x : Nat) :
    unpackBases bs (x % bs.prod) = unpackBases bs x := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    simp only [unpackBases, List.prod_cons]
    have h1 : x % (b * bs.prod) % b = x % b := Nat.mod_mul_right_mod x b bs.prod
    have h2 : x % (b * bs.prod) / b = (x / b) % bs.prod := by
      by_cases hb : b = 0
      · subst hb; simp
      · rw [Nat.mod_mul_right_div_self]
    rw [h1, h2, ih]

def dwUnpack (l : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | rem + 1, ci, x =>
    let b := htBase l ci
    (x % b) :: dwUnpack l rem (ci + 1) (x / b)

theorem dwUnpack_eq_unpackBases (l rem ci x : Nat) :
    dwUnpack l rem ci x = unpackBases ((List.range rem).map (fun j => htBase l (ci + j))) x := by
  induction rem generalizing ci x with
  | zero => rfl
  | succ rem ih =>
    rw [dwUnpack, List.range_succ_eq_map, List.map_cons, List.map_map, unpackBases, Nat.add_zero]
    congr 1
    rw [ih (ci + 1) (x / htBase l ci)]
    congr 1
    apply List.map_congr_left
    intro j _; simp only [Function.comp]; congr 1; omega

theorem dwUnpack_length (l rem ci x : Nat) : (dwUnpack l rem ci x).length = rem := by
  rw [dwUnpack_eq_unpackBases, unpackBases_length, List.length_map, List.length_range]

theorem dwUnpack_lt (l rem ci x : Nat) :
    ∀ j < rem, (dwUnpack l rem ci x).getD j 0 < htBase l (ci + j) := by
  induction rem generalizing ci x with
  | zero => intro j hj; omega
  | succ rem ih =>
    intro j hj
    cases j with
    | zero =>
      simp only [dwUnpack, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
      exact Nat.mod_lt x (htBase_pos l ci)
    | succ j' =>
      simp only [dwUnpack, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      simpa [Nat.add_assoc, Nat.add_comm 1 j'] using ih (ci + 1) (x / htBase l ci) j' (by omega)

theorem unpackWotsWords_eq_dwUnpack (l : Nat) (hl : l < D_LAYERS) (w0 w1 w2 : Nat) :
    unpackWotsWords l w0 w1 w2 =
      dwUnpack l (htCnt0 l) 0 w0 ++
      dwUnpack l (htCnt1 l) (htCnt0 l) w1 ++
      dwUnpack l (htCnt2 l) (htCnt0 l + htCnt1 l) w2 := by
  unfold unpackWotsWords
  rw [← htWordBases_prod l 0 hl (by decide), ← htWordBases_prod l 1 hl (by decide),
      ← htWordBases_prod l 2 hl (by decide)]
  rw [unpackBases_mod_prod, unpackBases_mod_prod, unpackBases_mod_prod]
  simp only [htWordBases, dwUnpack_eq_unpackBases, ite_true, ite_false]
  rfl

def dwListSum (l : Nat) (ds : List Nat) : Nat :=
  ds.foldl (· + ·) 0

def dwListS1Cnt (l ci : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | d :: ds, acc => dwListS1Cnt l (ci + 1) ds (if d = htBase l ci - 2 then acc + 1 else acc)

def dwListS1Idx (l ci : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | d :: ds, acc => dwListS1Idx l (ci + 1) ds (if d = htBase l ci - 2 then ci else acc)

theorem foldl_add_shift (ds : List Nat) (a : Nat) :
    ds.foldl (· + ·) a = a + ds.foldl (· + ·) 0 := by
  induction ds generalizing a with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + d), ih d, Nat.add_assoc]

theorem dwListS1Cnt_append (l ci : Nat) (xs ys : List Nat) (acc : Nat) :
    dwListS1Cnt l ci (xs ++ ys) acc = dwListS1Cnt l (ci + xs.length) ys (dwListS1Cnt l ci xs acc) := by
  induction xs generalizing ci acc with
  | nil => simp [dwListS1Cnt]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, dwListS1Cnt]
    rw [ih (ci + 1), show ci + 1 + xs.length = ci + (xs.length + 1) by omega]

theorem dwListS1Idx_append (l ci : Nat) (xs ys : List Nat) (acc : Nat) :
    dwListS1Idx l ci (xs ++ ys) acc = dwListS1Idx l (ci + xs.length) ys (dwListS1Idx l ci xs acc) := by
  induction xs generalizing ci acc with
  | nil => simp [dwListS1Idx]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, dwListS1Idx]
    rw [ih (ci + 1), show ci + 1 + xs.length = ci + (xs.length + 1) by omega]

theorem dwListSum_eq_wotsSum (l : Nat) (ds : List Nat) (hlen : ds.length = htL l)
    (hlt : ∀ j < htL l, ds.getD j 0 < htBase l j) :
    let d : WotsDigits l := fun ci => ⟨ds.getD ci.val 0 % htBase l ci.val, Nat.mod_lt _ (htBase_pos l ci.val)⟩
    ds.foldl (· + ·) 0 = wotsSum l d := by
  intro d
  have hval : ∀ j (hj : j < htL l), (d ⟨j, hj⟩).val = ds.getD j 0 := fun j hj =>
    Nat.mod_eq_of_lt (hlt j hj)
  unfold wotsSum
  have hfin : ∑ ci : Fin (htL l), (d ci).val = ((List.range (htL l)).map (fun j => ds.getD j 0)).foldl (· + ·) 0 := by
    have haux : ∀ n (hn : n ≤ htL l),
        ((List.range n).map (fun j => ds.getD j 0)).foldl (· + ·) 0 =
        ∑ i : Fin n, ds.getD i.val 0 := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
            List.foldl_cons, List.foldl_nil, Fin.sum_univ_castSucc, ih (by omega)]
        rfl
    rw [haux (htL l) (le_refl _)]
    apply Finset.sum_congr rfl
    intro ci _; exact hval ci.val ci.isLt
  rw [hfin]
  have hmap : (List.range (htL l)).map (fun j => ds.getD j 0) = ds := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2, Option.getD_some]
  rw [hmap]

theorem dwListS1Cnt_eq (l : Nat) (ds : List Nat) (hlen : ds.length = htL l)
    (hlt : ∀ j < htL l, ds.getD j 0 < htBase l j) :
    let d : WotsDigits l := fun ci => ⟨ds.getD ci.val 0 % htBase l ci.val, Nat.mod_lt _ (htBase_pos l ci.val)⟩
    dwListS1Cnt l 0 ds 0 = wotsStep1Count l d := by
  intro d
  have hval : ∀ j (hj : j < htL l), (d ⟨j, hj⟩).val = ds.getD j 0 := fun j hj =>
    Nat.mod_eq_of_lt (hlt j hj)
  have haux : ∀ (n : Nat) (hn : n ≤ htL l),
      dwListS1Cnt l 0 (ds.take n) 0 =
      (Finset.univ.filter fun ci : Fin (htL l) => ci.val < n ∧ (d ci).val = htBase l ci.val - 2).card := by
    intro n hn
    induction n with
    | zero =>
      simp [dwListS1Cnt]
    | succ n ih =>
      have hltLen : n < ds.length := by omega
      have htake : ds.take (n + 1) = ds.take n ++ [ds[n]'hltLen] := List.take_succ_eq_append_getElem hltLen
      rw [htake, dwListS1Cnt_append, List.length_take, Nat.min_eq_left (by omega), Nat.zero_add,
          dwListS1Cnt, dwListS1Cnt, ih (by omega)]
      have hgd : ds[n]'hltLen = ds.getD n 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltLen]
      rw [hgd, ← hval n (by omega)]
      let fn : Fin (htL l) := ⟨n, by omega⟩
      have hset :
          (Finset.univ.filter fun ci : Fin (htL l) => ci.val < n + 1 ∧ (d ci).val = htBase l ci.val - 2) =
          if (d fn).val = htBase l n - 2 then
            insert fn (Finset.univ.filter fun ci : Fin (htL l) => ci.val < n ∧ (d ci).val = htBase l ci.val - 2)
          else
            Finset.univ.filter fun ci : Fin (htL l) => ci.val < n ∧ (d ci).val = htBase l ci.val - 2 := by
        split_ifs with hmatch <;> (ext ci; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert])
        · constructor
          · intro ⟨hlt1, hm⟩
            by_cases heq : ci.val = n
            · left; exact Fin.ext heq
            · right; exact ⟨by omega, hm⟩
          · rintro (rfl | ⟨hlt1, hm⟩)
            · exact ⟨by simp [fn], hmatch⟩
            · exact ⟨by omega, hm⟩
        · constructor
          · intro ⟨hlt1, hm⟩
            by_cases heq : ci.val = n
            · exfalso; apply hmatch; have : ci = fn := Fin.ext heq; subst this; exact hm
            · exact ⟨by omega, hm⟩
          · intro ⟨hlt1, hm⟩; exact ⟨by omega, hm⟩
      rw [hset]
      split_ifs with hmatch
      · rw [Finset.card_insert_of_notMem (by simp [fn])]
      · rfl
  have hfull := haux (htL l) (le_refl _)
  rw [show ds.take (htL l) = ds by rw [← hlen, List.take_length]] at hfull
  rw [hfull]; unfold wotsStep1Count
  congr 1; ext ci; simp [ci.isLt]

theorem dwListS1Idx_eq (l : Nat) (ds : List Nat) (hlen : ds.length = htL l)
    (hlt : ∀ j < htL l, ds.getD j 0 < htBase l j) :
    let d : WotsDigits l := fun ci => ⟨ds.getD ci.val 0 % htBase l ci.val, Nat.mod_lt _ (htBase_pos l ci.val)⟩
    dwListS1Idx l 0 ds 0 = wotsStep1Idx l d := by
  intro d
  have hval : ∀ j (hj : j < htL l), (d ⟨j, hj⟩).val = ds.getD j 0 := fun j hj =>
    Nat.mod_eq_of_lt (hlt j hj)
  have haux : ∀ (n : Nat) (hn : n ≤ htL l),
      dwListS1Idx l 0 (ds.take n) 0 =
      (List.range n).foldl (fun acc ci =>
        if h : ci < htL l then if (d ⟨ci, h⟩).val = htBase l ci - 2 then ci else acc else acc) 0 := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      have hltLen : n < ds.length := by omega
      have htake : ds.take (n + 1) = ds.take n ++ [ds[n]'hltLen] := List.take_succ_eq_append_getElem hltLen
      rw [htake, dwListS1Idx_append, List.length_take, Nat.min_eq_left (by omega), Nat.zero_add,
          dwListS1Idx, dwListS1Idx, ih (by omega), List.range_succ, List.foldl_append,
          List.foldl_cons, List.foldl_nil, dif_pos (by omega)]
      have hgd : ds[n]'hltLen = ds.getD n 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltLen]
      rw [hgd, hval n (by omega)]
  have hfull := haux (htL l) (le_refl _)
  rw [show ds.take (htL l) = ds by rw [← hlen, List.take_length]] at hfull
  exact hfull

end ShrincsGolfCandidate.Cubic3S.Machine.DecodeWots
