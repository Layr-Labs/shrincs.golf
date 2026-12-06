import ShrincsGolfCandidate.Cubic3S.Machine.RoDataOps

/-!
# `Cubic3S` `decode_wots` Refinement (`DecodeWots.lean`)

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

def decodeWotsClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

private theorem htWordLim_bounds (l k : Nat) (hl : l < D_LAYERS) (hk : k < 3) :
    0 < htWordLim l k ∧ htWordLim l k ≤ 2 ^ 64 := by
  have hpos := htWordRadix_pos l k hl hk
  have hlt := htWordRadix_lt l k hl hk
  unfold htWordLim htWordQ
  refine ⟨Nat.mul_pos (Nat.div_pos (by omega) hpos) hpos, ?_⟩
  rw [Nat.mul_comm]
  exact Nat.mul_div_le (2 ^ 64) (htWordRadix l k)

private theorem htWordMax_lt (l k : Nat) (hl : l < D_LAYERS) (hk : k < 3) :
    htWordMax l k < 2 ^ 64 := by
  have hb := htWordLim_bounds l k hl hk
  unfold htWordMax; omega

private theorem htWordMax_iff_lt (l k : Nat) (hl : l < D_LAYERS) (hk : k < 3) (w : Word) :
    BitVec.ult (BitVec.ofNat 64 (htWordMax l k)) w = false ↔ w.toNat < htWordLim l k := by
  have hb := htWordLim_bounds l k hl hk
  have hm := htWordMax_lt l k hl hk
  simp only [BitVec.ult, bv_ofNat_toNat_of_lt hm, decide_eq_false_iff_not]
  unfold htWordMax; omega

private theorem htCnt_bounds (l : Nat) (hl : l < D_LAYERS) :
    0 < htCnt0 l ∧ 0 < htCnt1 l ∧ 0 < htCnt2 l ∧
    htCnt0 l + htCnt1 l + htCnt2 l = htL l ∧
    htL l ≤ 23 ∧ htV l < 2 ^ 16 ∧ htWLo l < 128 ∧ htLHi l ≤ htL l := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem htBase_eq_wlo (l ci : Nat) (hl : l < D_LAYERS) :
    htBase l ci = htWLo l + (if ci < htLHi l then 1 else 0) := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> (unfold htBase htWLo htLHi; split_ifs <;> omega)

private theorem htBase_lt_128 (l ci : Nat) (hl : l < D_LAYERS) : htBase l ci < 128 := by
  rw [htBase_eq_wlo l ci hl]
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> (simp only [htWLo]; split_ifs <;> omega)

private theorem unpackBases_mod_prod (bs : List Nat) (x : Nat) :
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

private def dwUnpack (l : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | rem + 1, ci, x =>
    let b := htBase l ci
    (x % b) :: dwUnpack l rem (ci + 1) (x / b)

private theorem dwUnpack_eq_unpackBases (l rem ci x : Nat) :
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

private theorem dwUnpack_length (l rem ci x : Nat) : (dwUnpack l rem ci x).length = rem := by
  rw [dwUnpack_eq_unpackBases, unpackBases_length, List.length_map, List.length_range]

private theorem dwUnpack_lt (l rem ci x : Nat) :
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

private theorem unpackWotsWords_eq_dwUnpack (l : Nat) (hl : l < D_LAYERS) (w0 w1 w2 : Nat) :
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

private def dwListSum (l : Nat) (ds : List Nat) : Nat :=
  ds.foldl (· + ·) 0

private def dwListS1Cnt (l ci : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | d :: ds, acc => dwListS1Cnt l (ci + 1) ds (if d = htBase l ci - 2 then acc + 1 else acc)

private def dwListS1Idx (l ci : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | d :: ds, acc => dwListS1Idx l (ci + 1) ds (if d = htBase l ci - 2 then ci else acc)

private theorem foldl_add_shift (ds : List Nat) (a : Nat) :
    ds.foldl (· + ·) a = a + ds.foldl (· + ·) 0 := by
  induction ds generalizing a with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + d), ih d, Nat.add_assoc]

private theorem dwListS1Cnt_append (l ci : Nat) (xs ys : List Nat) (acc : Nat) :
    dwListS1Cnt l ci (xs ++ ys) acc = dwListS1Cnt l (ci + xs.length) ys (dwListS1Cnt l ci xs acc) := by
  induction xs generalizing ci acc with
  | nil => simp [dwListS1Cnt]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, dwListS1Cnt]
    rw [ih (ci + 1), show ci + 1 + xs.length = ci + (xs.length + 1) by omega]

private theorem dwListS1Idx_append (l ci : Nat) (xs ys : List Nat) (acc : Nat) :
    dwListS1Idx l ci (xs ++ ys) acc = dwListS1Idx l (ci + xs.length) ys (dwListS1Idx l ci xs acc) := by
  induction xs generalizing ci acc with
  | nil => simp [dwListS1Idx]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, dwListS1Idx]
    rw [ih (ci + 1), show ci + 1 + xs.length = ci + (xs.length + 1) by omega]

private theorem dwListSum_eq_wotsSum (l : Nat) (ds : List Nat) (hlen : ds.length = htL l)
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

private theorem dwListS1Cnt_eq (l : Nat) (ds : List Nat) (hlen : ds.length = htL l)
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

private theorem dwListS1Idx_eq (l : Nat) (ds : List Nat) (hlen : ds.length = htL l)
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

/-! ============================================================================
    SECTION 2: Symbolic Basic Blocks of `decode_wots` (`61` insns)
    ============================================================================ -/

private def dwBlk0    : List (BitVec 32) := (decodeWotsCode.drop 0).take 9
private def dwBlk1    : List (BitVec 32) := (decodeWotsCode.drop 9).take 3
private def dwBlk2    : List (BitVec 32) := (decodeWotsCode.drop 12).take 3
private def dwBlk3    : List (BitVec 32) := (decodeWotsCode.drop 15).take 3
private def dwBlkInit : List (BitVec 32) := (decodeWotsCode.drop 21).take 5
private def dwWHead   : List (BitVec 32) := (decodeWotsCode.drop 26).take 4
private def dwDStep0  : List (BitVec 32) := (decodeWotsCode.drop 31).take 6
private def dwDS1     : List (BitVec 32) := (decodeWotsCode.drop 37).take 2
private def dwDAddr   : List (BitVec 32) := (decodeWotsCode.drop 39).take 3
private def dwDTail   : List (BitVec 32) := (decodeWotsCode.drop 43).take 4
private def dwWTail   : List (BitVec 32) := (decodeWotsCode.drop 47).take 3
private def dwChkSum  : List (BitVec 32) := (decodeWotsCode.drop 51).take 1
private def dwChkS1   : List (BitVec 32) := (decodeWotsCode.drop 52).take 2
private def dwOk      : List (BitVec 32) := (decodeWotsCode.drop 54).take 4
private def dwFail    : List (BitVec 32) := (decodeWotsCode.drop 59).take 1

set_option maxRecDepth 100000 in shrincs_block dwSym0    := symRun {} dwBlk0    0x1000#64 12
set_option maxRecDepth 100000 in shrincs_block dwSym1    := symRun {} dwBlk1    0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block dwSym2    := symRun {} dwBlk2    0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block dwSym3    := symRun {} dwBlk3    0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block dwSymInit := symRun {} dwBlkInit 0x1000#64 8
set_option maxRecDepth 100000 in shrincs_block dwSymWH   := symRun {} dwWHead   0x1000#64 8
set_option maxRecDepth 100000 in shrincs_block dwSymDS0  := symRun {} dwDStep0  0x1000#64 10
set_option maxRecDepth 100000 in shrincs_block dwSymDS1  := symRun {} dwDS1     0x1000#64 4
set_option maxRecDepth 100000 in shrincs_block dwSymDA   := symRun {} dwDAddr   0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block dwSymDT   := symRun {} dwDTail   0x1000#64 8
set_option maxRecDepth 100000 in shrincs_block dwSymWT   := symRun {} dwWTail   0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block dwSymSum  := symRun {} dwChkSum  0x1000#64 4
set_option maxRecDepth 100000 in shrincs_block dwSymS1   := symRun {} dwChkS1   0x1000#64 4
set_option maxRecDepth 100000 in shrincs_block dwSymOk   := symRun {} dwOk      0x1000#64 8
set_option maxRecDepth 100000 in shrincs_block dwSymFail := symRun {} dwFail    0x1000#64 4

private theorem dwIndep0    : allPcIndep dwBlk0    = true := rfl
private theorem dwIndep1    : allPcIndep dwBlk1    = true := rfl
private theorem dwIndep2    : allPcIndep dwBlk2    = true := rfl
private theorem dwIndep3    : allPcIndep dwBlk3    = true := rfl
private theorem dwIndepInit : allPcIndep dwBlkInit = true := rfl
private theorem dwIndepWH   : allPcIndep dwWHead   = true := rfl
private theorem dwIndepDS0  : allPcIndep dwDStep0  = true := rfl
private theorem dwIndepDS1  : allPcIndep dwDS1     = true := rfl
private theorem dwIndepDA   : allPcIndep dwDAddr   = true := rfl
private theorem dwIndepDT   : allPcIndep dwDTail   = true := rfl
private theorem dwIndepWT   : allPcIndep dwWTail   = true := rfl
private theorem dwIndepSum  : allPcIndep dwChkSum  = true := rfl
private theorem dwIndepS1   : allPcIndep dwChkS1   = true := rfl
private theorem dwIndepOk   : allPcIndep dwOk      = true := rfl
private theorem dwIndepFail : allPcIndep dwFail    = true := rfl

private theorem dwPres0    : regFilePreserved decodeWotsClob dwSym0.res.st.regs    = true := rfl
private theorem dwPres1    : regFilePreserved decodeWotsClob dwSym1.res.st.regs    = true := rfl
private theorem dwPres2    : regFilePreserved decodeWotsClob dwSym2.res.st.regs    = true := rfl
private theorem dwPres3    : regFilePreserved decodeWotsClob dwSym3.res.st.regs    = true := rfl
private theorem dwPresInit : regFilePreserved decodeWotsClob dwSymInit.res.st.regs = true := rfl
private theorem dwPresWH   : regFilePreserved decodeWotsClob dwSymWH.res.st.regs   = true := rfl
private theorem dwPresDS0  : regFilePreserved decodeWotsClob dwSymDS0.res.st.regs  = true := rfl
private theorem dwPresDS1  : regFilePreserved decodeWotsClob dwSymDS1.res.st.regs  = true := rfl
private theorem dwPresDA   : regFilePreserved decodeWotsClob dwSymDA.res.st.regs   = true := rfl
private theorem dwPresDT   : regFilePreserved decodeWotsClob dwSymDT.res.st.regs   = true := rfl
private theorem dwPresWT   : regFilePreserved decodeWotsClob dwSymWT.res.st.regs   = true := rfl
private theorem dwPresSum  : regFilePreserved decodeWotsClob dwSymSum.res.st.regs  = true := rfl
private theorem dwPresS1   : regFilePreserved decodeWotsClob dwSymS1.res.st.regs   = true := rfl
private theorem dwPresOk   : regFilePreserved decodeWotsClob dwSymOk.res.st.regs   = true := rfl
private theorem dwPresFail : regFilePreserved decodeWotsClob dwSymFail.res.st.regs = true := rfl

private theorem dwNil0    : dwSym0.res.st.mem    = [] := rfl
private theorem dwNil1    : dwSym1.res.st.mem    = [] := rfl
private theorem dwNil2    : dwSym2.res.st.mem    = [] := rfl
private theorem dwNil3    : dwSym3.res.st.mem    = [] := rfl
private theorem dwNilInit : dwSymInit.res.st.mem = [] := rfl
private theorem dwNilWH   : dwSymWH.res.st.mem   = [] := rfl
private theorem dwNilDS0  : dwSymDS0.res.st.mem  = [] := rfl
private theorem dwNilDS1  : dwSymDS1.res.st.mem  = [] := rfl
private theorem dwNilDA   : dwSymDA.res.st.mem   = [] := rfl
private theorem dwNilDT   : dwSymDT.res.st.mem   = [] := rfl
private theorem dwNilWT   : dwSymWT.res.st.mem   = [] := rfl
private theorem dwNilSum  : dwSymSum.res.st.mem  = [] := rfl
private theorem dwNilS1   : dwSymS1.res.st.mem   = [] := rfl
private theorem dwNilFail : dwSymFail.res.st.mem = [] := rfl

set_option maxRecDepth 200000 in private theorem dw_code_len : decodeWotsCode.length = 61 := by decide
set_option maxRecDepth 200000 in private theorem dw_at18 : decodeWotsCode[18]? = some 0x02d2c583#32 := by decide
set_option maxRecDepth 200000 in private theorem dw_at19 : decodeWotsCode[19]? = some 0x02e2c603#32 := by decide
set_option maxRecDepth 200000 in private theorem dw_at20 : decodeWotsCode[20]? = some 0x02c2c683#32 := by decide
set_option maxRecDepth 200000 in private theorem dw_at30 : decodeWotsCode[30]? = some 0x036e4e03#32 := by decide
set_option maxRecDepth 200000 in private theorem dw_at42 : decodeWotsCode[42]? = some 0x01ee8023#32 := by decide
set_option maxRecDepth 200000 in private theorem dw_at50 : decodeWotsCode[50]? = some 0x0302d383#32 := by decide
set_option maxRecDepth 200000 in private theorem dw_at58 : decodeWotsCode[58]? = some 0x00008067#32 := by decide
set_option maxRecDepth 200000 in private theorem dw_at60 : decodeWotsCode[60]? = some 0x00008067#32 := by decide

private theorem dw_sub {image : Image} {base : Word} (hcode : CodeAt image base decodeWotsCode)
    (lo len : Nat) (hle : lo + len ≤ 61) :
    CodeAt image (base + BitVec.ofNat 64 (4 * lo)) ((decodeWotsCode.drop lo).take len) :=
  CodeAt.sub hcode lo len (by rw [dw_code_len]; exact hle)

private theorem htParamAddr_eq (l : Nat) (hl : l < D_LAYERS) (off : Nat) (hoff : off < 64) :
    ((BitVec.ofNat 64 l <<< 6) + 0xffff00#64) + BitVec.ofNat 64 off =
    RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + off) := by
  unfold D_LAYERS at hl
  rcases show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega with rfl | rfl | rfl | rfl <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [show (BitVec.ofNat 64 0 <<< 6) + 0xffff00#64 = 0xffff00#64 from rfl,
      show (BitVec.ofNat 64 1 <<< 6) + 0xffff00#64 = 0xffff40#64 from rfl,
      show (BitVec.ofNat 64 2 <<< 6) + 0xffff00#64 = 0xffff80#64 from rfl,
      show (BitVec.ofNat 64 3 <<< 6) + 0xffff00#64 = 0xffffc0#64 from rfl,
      BitVec.toNat_add, BitVec.toNat_ofNat, RODATA_BASE_toNat, RODATA_LO]
    omega

private theorem htAddr24_eq (l : Nat) :
    (BitVec.ofNat 64 l <<< 6) + 0xffff18#64 = ((BitVec.ofNat 64 l <<< 6) + 0xffff00#64) + 24#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem htParamAddr_valid (l : Nat) (hl : l < D_LAYERS) (off : Nat) (hoff : off + 8 ≤ 64) (hal : off % 8 = 0) :
    accessValid (((BitVec.ofNat 64 l <<< 6) + 0xffff00#64) + BitVec.ofNat 64 off) 8 = true := by
  rw [htParamAddr_eq l hl off (by omega)]
  apply accessValid_of_nat
  · rw [roData_addr_toNat (400 + 64 * l + off) (by unfold D_LAYERS RODATA_LEN at *; omega)]
    simp only [RODATA_LO, MEMORY_BYTES]; unfold D_LAYERS at hl; omega
  · rw [roData_addr_toNat (400 + 64 * l + off) (by unfold D_LAYERS RODATA_LEN at *; omega)]
    simp only [RODATA_LO]; omega

/-! ============================================================================
    SECTION 3: Inner Digit Loop (`dw_dloop`, `[31..47)`)
    ============================================================================ -/

private theorem dw_dloop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (l : Nat) (hl : l < D_LAYERS)
    (rem : Nat) (hremPos : 0 < rem) :
    ∀ (ci x sum0 s1cnt0 s1idx0 : Nat)
      (hci : ci + rem ≤ htL l) (hx : x < 2 ^ 64)
      (hsum : sum0 + 128 * rem < 2 ^ 64) (hs1 : s1cnt0 + rem < 2 ^ 64)
      (ht0 ht1 hk : Word) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 31) →
      s.getReg .x5 = ht0 →
      s.getReg .x6 = ht1 →
      s.getReg .x7 = BitVec.ofNat 64 x →
      s.getReg .x11 = BitVec.ofNat 64 (htWLo l) →
      s.getReg .x12 = BitVec.ofNat 64 (htLHi l) →
      s.getReg .x14 = BitVec.ofNat 64 ci →
      s.getReg .x15 = BitVec.ofNat 64 sum0 →
      s.getReg .x16 = BitVec.ofNat 64 s1cnt0 →
      s.getReg .x17 = BitVec.ofNat 64 s1idx0 →
      s.getReg .x28 = BitVec.ofNat 64 rem →
      s.getReg .x31 = hk →
      ∃ t : MachineState, ∃ st cyc,
        st ≤ 16 * rem ∧ cyc ≤ 22 * rem ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 47) ∧
        t.getReg .x5 = ht0 ∧
        t.getReg .x6 = ht1 ∧
        t.getReg .x11 = BitVec.ofNat 64 (htWLo l) ∧
        t.getReg .x12 = BitVec.ofNat 64 (htLHi l) ∧
        t.getReg .x14 = BitVec.ofNat 64 (ci + rem) ∧
        t.getReg .x15 = BitVec.ofNat 64 (sum0 + (dwUnpack l rem ci x).foldl (· + ·) 0) ∧
        t.getReg .x16 = BitVec.ofNat 64 (dwListS1Cnt l ci (dwUnpack l rem ci x) s1cnt0) ∧
        t.getReg .x17 = BitVec.ofNat 64 (dwListS1Idx l ci (dwUnpack l rem ci x) s1idx0) ∧
        t.getReg .x31 = hk ∧
        (∀ j < rem, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (ci + j)) =
          BitVec.ofNat 8 ((dwUnpack l rem ci x).getD j 0)) ∧
        (∀ a : Word, a.toNat < 0x1300 + ci ∨ 0x1300 + ci + rem ≤ a.toNat → t.getByte a = s.getByte a) ∧
        RegsPreserved decodeWotsClob s t ∧
        MemEqOutside [(0x1300, 0x1320)] s t := by
  have hcb := htCnt_bounds l hl
  induction rem with
  | zero => omega
  | succ rem' ih =>
    intro ci x sum0 s1cnt0 s1idx0 hci hx hsum hs1 ht0 ht1 hk s hpc
      h5 h6 h7 h11 h12 h14 h15 h16 h17 h28 h31
    set b := htBase l ci with hbDef
    have hbPos : 0 < b := htBase_pos l ci
    have hbGe2 : 2 ≤ b := htBase_ge_two l ci
    have hbLt : b < 128 := htBase_lt_128 l ci hl
    have hbEq : b = htWLo l + (if ci < htLHi l then 1 else 0) := htBase_eq_wlo l ci hl
    have hdLt : x % b < b := Nat.mod_lt x hbPos
    -- 1. `dwDStep0` (`[31..37)`, 6 steps, 10 cycles)
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 31)) dwDStep0 := dw_sub hcode 31 6 (by decide)
    have hst0 := symRun_reloc dwSymDS0 dwIndepDS0 hsub0 s hpc trivial
    set u0 := dwSymDS0.res.st.toState s (dwSymDS0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 31) - 0x1000#64)) with hu0
    have hregs0 : RegsPreserved decodeWotsClob s u0 := SymState.regsPreserved dwPresDS0 s _
    have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil dwNilDS0 s _
    have hu0Base : BitVec.ofNat 64 (htWLo l) + (if BitVec.ult (BitVec.ofNat 64 ci) (BitVec.ofNat 64 (htLHi l)) then (1 : Word) else (0 : Word)) =
        BitVec.ofNat 64 b := by
      have hcmp : BitVec.ult (BitVec.ofNat 64 ci) (BitVec.ofNat 64 (htLHi l)) = decide (ci < htLHi l) := by
        simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : ci < 2 ^ 64),
          bv_ofNat_toNat_of_lt (by omega : htLHi l < 2 ^ 64)]
      rw [hcmp, hbEq]
      by_cases hlt : ci < htLHi l
      · simp only [hlt, decide_true, ↓reduceIte]; exact bv_ofNat_add (htWLo l) 1
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
          show (0 : Word) = 0#64 from rfl, BitVec.add_zero]
    have hu0_7 : u0.getReg .x7 = BitVec.ofNat 64 (x / b) := by
      simp only [hu0, SymState.toState_getReg, dwSymDS0.res, RegFile.get, E.eval, BinOp.eval,
        h7, h11, h12, h14, hu0Base]
      exact rv64_divu_ofNat' x b hx hbPos (by omega)
    have hu0_30 : u0.getReg .x30 = BitVec.ofNat 64 (x % b) := by
      simp only [hu0, SymState.toState_getReg, dwSymDS0.res, RegFile.get, E.eval, BinOp.eval,
        h7, h11, h12, h14, hu0Base]
      exact rv64_remu_ofNat' x b hx hbPos (by omega)
    have hu0_29 : u0.getReg .x29 = BitVec.ofNat 64 (b - 2) := by
      simp only [hu0, SymState.toState_getReg, dwSymDS0.res, RegFile.get, E.eval, BinOp.eval,
        h11, h12, h14, hu0Base]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hu0_keep :
        u0.getReg .x5 = ht0 ∧ u0.getReg .x6 = ht1 ∧
        u0.getReg .x11 = BitVec.ofNat 64 (htWLo l) ∧ u0.getReg .x12 = BitVec.ofNat 64 (htLHi l) ∧
        u0.getReg .x14 = BitVec.ofNat 64 ci ∧ u0.getReg .x15 = BitVec.ofNat 64 sum0 ∧
        u0.getReg .x16 = BitVec.ofNat 64 s1cnt0 ∧ u0.getReg .x17 = BitVec.ofNat 64 s1idx0 ∧
        u0.getReg .x28 = BitVec.ofNat 64 (rem' + 1) ∧ u0.getReg .x31 = hk := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [hu0, SymState.toState_getReg, dwSymDS0.res, RegFile.get, E.eval,
          h5, h6, h11, h12, h14, h15, h16, h17, h28, h31]
    -- 2. Branch on `x % b = b - 2` (`dwDS1` if equal, skip if not) -> reaches `dw_ns1` (`off 39`)
    set s1cnt1 := if x % b = b - 2 then s1cnt0 + 1 else s1cnt0
    set s1idx1 := if x % b = b - 2 then ci else s1idx0
    have hns1 : ∃ u1 : MachineState, ∃ st1 cyc1,
        st1 ≤ 8 ∧ cyc1 ≤ 14 ∧
        Steps image s st1 cyc1 u1 ∧
        u1.pc = base + BitVec.ofNat 64 (4 * 39) ∧
        u1.getReg .x5 = ht0 ∧ u1.getReg .x6 = ht1 ∧
        u1.getReg .x7 = BitVec.ofNat 64 (x / b) ∧
        u1.getReg .x11 = BitVec.ofNat 64 (htWLo l) ∧ u1.getReg .x12 = BitVec.ofNat 64 (htLHi l) ∧
        u1.getReg .x14 = BitVec.ofNat 64 ci ∧ u1.getReg .x15 = BitVec.ofNat 64 sum0 ∧
        u1.getReg .x16 = BitVec.ofNat 64 s1cnt1 ∧ u1.getReg .x17 = BitVec.ofNat 64 s1idx1 ∧
        u1.getReg .x28 = BitVec.ofNat 64 (rem' + 1) ∧ u1.getReg .x30 = BitVec.ofNat 64 (x % b) ∧
        u1.getReg .x31 = hk ∧
        RegsPreserved decodeWotsClob s u1 ∧
        (∀ a, u1.getMem a = s.getMem a) := by
      have hbm : (BitVec.ofNat 64 (x % b) != BitVec.ofNat 64 (b - 2)) = decide (x % b ≠ b - 2) := by
        by_cases h : x % b = b - 2
        · simp [h]
        · simp only [h, not_false_eq_true, decide_true, bne_iff_ne, ne_eq]
          intro heq; apply h
          have := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
          exact this
      by_cases hm : x % b = b - 2
      · have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 37) := by
          simp only [hu0, SymState.toState_pc, dwSymDS0.res, E.eval, CmpOp.eval, BinOp.eval,
            h7, h11, h12, h14, hu0Base]
          have hrem : rv64_remu (BitVec.ofNat 64 x) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (x % b) :=
            rv64_remu_ofNat' x b hx hbPos (by omega)
          have hsub : BitVec.ofNat 64 b + 0xfffffffffffffffe#64 = BitVec.ofNat 64 (b - 2) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
            omega
          rw [hrem, hsub, hbm, show decide (x % b ≠ b - 2) = false by simp [hm]]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 31)) (BitVec.ofNat 64 (4 * 6))
        have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 37)) dwDS1 := dw_sub hcode 37 2 (by decide)
        have hst1 := symRun_reloc dwSymDS1 dwIndepDS1 hsub1 u0 hu0pc trivial
        set u1 := dwSymDS1.res.st.toState u0 (dwSymDS1.res.pc.eval u0 + (base + BitVec.ofNat 64 (4 * 37) - 0x1000#64)) with hu1
        refine ⟨u1, 8, 14, by decide, by decide, Steps.of_eq (hst0.trans hst1) (by rfl) (by rfl), ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hregs0.trans (SymState.regsPreserved dwPresDS1 u0 _) (fun _ h => h) (fun _ h => h),
          fun a => (SymState.memEq_of_nil dwNilDS1 u0 _ a).trans (hmem0 a)⟩
        · simp only [hu1, SymState.toState_pc, dwSymDS1.res, E.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 37)) (BitVec.ofNat 64 (4 * 2))
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, hu0_keep.1]
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, hu0_keep.2.1]
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, hu0_7]
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, hu0_keep.2.2.1]
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, hu0_keep.2.2.2.1]
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, hu0_keep.2.2.2.2.1]
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, hu0_keep.2.2.2.2.2.1]
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, BinOp.eval,
            hu0_keep.2.2.2.2.2.2.1, s1cnt1, hm, ↓reduceIte]
          exact bv_ofNat_add s1cnt0 1
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval,
            hu0_keep.2.2.2.2.1, s1idx1, hm, ↓reduceIte]
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, hu0_keep.2.2.2.2.2.2.2.2.1]
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, hu0_30]
        · simp only [hu1, SymState.toState_getReg, dwSymDS1.res, RegFile.get, E.eval, hu0_keep.2.2.2.2.2.2.2.2.2]
      · have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 39) := by
          simp only [hu0, SymState.toState_pc, dwSymDS0.res, E.eval, CmpOp.eval, BinOp.eval,
            h7, h11, h12, h14, hu0Base]
          have hrem : rv64_remu (BitVec.ofNat 64 x) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (x % b) :=
            rv64_remu_ofNat' x b hx hbPos (by omega)
          have hsub : BitVec.ofNat 64 b + 0xfffffffffffffffe#64 = BitVec.ofNat 64 (b - 2) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
            omega
          rw [hrem, hsub, hbm, show decide (x % b ≠ b - 2) = true by simp [hm]]
          simp only [↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 31)) (BitVec.ofNat 64 (4 * 8))
        refine ⟨u0, 6, 12, by decide, by decide, Steps.of_eq hst0 (by rfl) (by rfl), hu0pc,
          hu0_keep.1, hu0_keep.2.1, hu0_7, hu0_keep.2.2.1, hu0_keep.2.2.2.1, hu0_keep.2.2.2.2.1,
          hu0_keep.2.2.2.2.2.1, by simp [s1cnt1, hm, hu0_keep.2.2.2.2.2.2.1],
          by simp [s1idx1, hm, hu0_keep.2.2.2.2.2.2.2.1], hu0_keep.2.2.2.2.2.2.2.2.1,
          hu0_30, hu0_keep.2.2.2.2.2.2.2.2.2, hregs0, hmem0⟩
    obtain ⟨u1, st1, cyc1, hst1Le, hcyc1Le, hst1, hu1pc, hu1_5, hu1_6, hu1_7, hu1_11, hu1_12,
      hu1_14, hu1_15, hu1_16, hu1_17, hu1_28, hu1_30, hu1_31, hregs1, hmem1⟩ := hns1
    -- 3. `dwDAddr` (`[39..42)`) + `sb t5, 0(t4)` (`off 42`) + `dwDTail` (`[43..47)`)
    have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 39)) dwDAddr := dw_sub hcode 39 3 (by decide)
    have hstA := symRun_reloc dwSymDA dwIndepDA hsubA u1 hu1pc trivial
    set u2 := dwSymDA.res.st.toState u1 (dwSymDA.res.pc.eval u1 + (base + BitVec.ofNat 64 (4 * 39) - 0x1000#64)) with hu2
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 42) := by
      simp only [hu2, SymState.toState_pc, dwSymDA.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 39)) (BitVec.ofNat 64 (4 * 3))
    have hregs2 : RegsPreserved decodeWotsClob s u2 :=
      hregs1.trans (SymState.regsPreserved dwPresDA u1 _) (fun _ h => h) (fun _ h => h)
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwNilDA u1 _ a).trans (hmem1 a)
    have hu2_29 : u2.getReg .x29 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
      simp only [hu2, SymState.toState_getReg, dwSymDA.res, RegFile.get, E.eval, BinOp.eval, hu1_14, ADDR_DIGITS]
      exact BitVec.add_comm _ _
    have hu2_30 : u2.getReg .x30 = BitVec.ofNat 64 (x % b) := by
      simp only [hu2, SymState.toState_getReg, dwSymDA.res, RegFile.get, E.eval, hu1_30]
    have hsb := Steps.of_sb (rs1 := .x29) (rs2 := .x30) (off := 0#12)
      (by rw [CodeAt.fetch_at hcode 42 0x01ee8023#32 dw_at42 u2 hu2pc]; rfl)
      (by
        rw [hu2_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; apply accessValid_of_nat
        · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_DIGITS, MEMORY_BYTES]; omega
        · exact Nat.mod_one _)
    set u3 := (u2.setByte (u2.getReg .x29 + signExtend12 0#12) ((u2.getReg .x30).extractLsb' 0 8)).setPC (u2.pc + 4#64) with hu3
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 43) := by
      change u2.pc + 4#64 = _; rw [hu2pc, BitVec.add_assoc]; rfl
    have haddrSB : u2.getReg .x29 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
      rw [hu2_29, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hvalSB : (u2.getReg .x30).extractLsb' 0 8 = BitVec.ofNat 8 (x % b) := by
      rw [hu2_30]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hmem3 : MemEqOutside [(0x1300, 0x1320)] s u3 := fun a ha => by
      rw [hu3, MachineState.getMem_setPC, haddrSB]
      have hdisj := ha (0x1300, 0x1320) List.mem_cons_self
      rw [getMem_setByte_ne _ _ _ _ (fun heq => by
        have := congrArg BitVec.toNat heq
        rw [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat] at this
        simp [ADDR_DIGITS] at this; omega)]
      exact hmem2 a
    have hsubT : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) dwDTail := dw_sub hcode 43 4 (by decide)
    have hstT := symRun_reloc dwSymDT dwIndepDT hsubT u3 hu3pc trivial
    set u4 := dwSymDT.res.st.toState u3 (dwSymDT.res.pc.eval u3 + (base + BitVec.ofNat 64 (4 * 43) - 0x1000#64)) with hu4
    have hregs4 : RegsPreserved decodeWotsClob s u4 :=
      (hregs2.trans (fun r hr => by rw [hu3, MachineState.getReg_setPC]; exact setByte_regsPreserved _ _ _ _ r hr)
        (fun _ h => h) (fun _ h => h)).trans (SymState.regsPreserved dwPresDT u3 _) (fun _ h => h) (fun _ h => h)
    have hmemDT : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil dwNilDT u3 _
    have hmem4 : MemEqOutside [(0x1300, 0x1320)] s u4 := fun a ha => (hmemDT a).trans (hmem3 a ha)
    have hu4Byte : ∀ a, u4.getByte a = u3.getByte a := fun a => by simp [MachineState.getByte, hmemDT]
    have hu2Byte : ∀ a, u2.getByte a = s.getByte a := fun a => by simp [MachineState.getByte, hmem2]
    have hstA_eq : dwSymDA.res.steps = 3 ∧ dwSymDA.res.cycles = 3 := ⟨rfl, rfl⟩
    have hstT_eq : dwSymDT.res.steps = 4 ∧ dwSymDT.res.cycles = 4 := ⟨rfl, rfl⟩
    have hstepOne : Steps image s (st1 + 8) (cyc1 + 8) u4 :=
      Steps.of_eq (((hst1.trans hstA).trans hsb).trans hstT) (by omega) (by omega)
    have hu3_reg : ∀ r : Reg, u3.getReg r = u2.getReg r := fun r => by rw [hu3, MachineState.getReg_setPC]; rfl
    have hu3_14 : u3.getReg .x14 = BitVec.ofNat 64 ci := by
      rw [hu3_reg]; simp only [hu2, SymState.toState_getReg, dwSymDA.res, RegFile.get, E.eval, hu1_14]
    have hu3_15 : u3.getReg .x15 = BitVec.ofNat 64 sum0 := by
      rw [hu3_reg]; simp only [hu2, SymState.toState_getReg, dwSymDA.res, RegFile.get, E.eval, hu1_15]
    have hu3_16 : u3.getReg .x16 = BitVec.ofNat 64 s1cnt1 := by
      rw [hu3_reg]; simp only [hu2, SymState.toState_getReg, dwSymDA.res, RegFile.get, E.eval, hu1_16]
    have hu3_17 : u3.getReg .x17 = BitVec.ofNat 64 s1idx1 := by
      rw [hu3_reg]; simp only [hu2, SymState.toState_getReg, dwSymDA.res, RegFile.get, E.eval, hu1_17]
    have hu3_28 : u3.getReg .x28 = BitVec.ofNat 64 (rem' + 1) := by
      rw [hu3_reg]; simp only [hu2, SymState.toState_getReg, dwSymDA.res, RegFile.get, E.eval, hu1_28]
    have hu3_30 : u3.getReg .x30 = BitVec.ofNat 64 (x % b) := (hu3_reg .x30).trans hu2_30
    have hu4_5 : u4.getReg .x5 = ht0 := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, hu3_reg, hu2, dwSymDA.res, hu1_5]
    have hu4_6 : u4.getReg .x6 = ht1 := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, hu3_reg, hu2, dwSymDA.res, hu1_6]
    have hu4_7 : u4.getReg .x7 = BitVec.ofNat 64 (x / b) := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, hu3_reg, hu2, dwSymDA.res, hu1_7]
    have hu4_11 : u4.getReg .x11 = BitVec.ofNat 64 (htWLo l) := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, hu3_reg, hu2, dwSymDA.res, hu1_11]
    have hu4_12 : u4.getReg .x12 = BitVec.ofNat 64 (htLHi l) := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, hu3_reg, hu2, dwSymDA.res, hu1_12]
    have hu4_14 : u4.getReg .x14 = BitVec.ofNat 64 (ci + 1) := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, BinOp.eval, hu3_14]
      exact bv_ofNat_add ci 1
    have hu4_15 : u4.getReg .x15 = BitVec.ofNat 64 (sum0 + x % b) := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, BinOp.eval, hu3_15, hu3_30]
      exact bv_ofNat_add sum0 (x % b)
    have hu4_16 : u4.getReg .x16 = BitVec.ofNat 64 s1cnt1 := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, hu3_16]
    have hu4_17 : u4.getReg .x17 = BitVec.ofNat 64 s1idx1 := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, hu3_17]
    have hu4_28 : u4.getReg .x28 = BitVec.ofNat 64 rem' := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, BinOp.eval, hu3_28]
      exact bv_ofNat_add_neg1 (by omega)
    have hu4_31 : u4.getReg .x31 = hk := by
      simp only [hu4, SymState.toState_getReg, dwSymDT.res, RegFile.get, E.eval, hu3_reg, hu2, dwSymDA.res, hu1_31]
    have hdec : BitVec.ofNat 64 (rem' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 rem' :=
      bv_ofNat_add_neg1 (by omega)
    cases rem' with
    | zero =>
      have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 47) := by
        simp only [hu4, SymState.toState_pc, dwSymDT.res, E.eval, CmpOp.eval, BinOp.eval, hu3_28, hdec]
        simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 43)) (BitVec.ofNat 64 (4 * 4))
      refine ⟨u4, st1 + 8, cyc1 + 8, by omega, by omega, hstepOne, hu4pc,
        hu4_5, hu4_6, hu4_11, hu4_12, hu4_14,
        by simpa [dwUnpack] using hu4_15,
        by simpa [dwUnpack, dwListS1Cnt, s1cnt1] using hu4_16,
        by simpa [dwUnpack, dwListS1Idx, s1idx1] using hu4_17,
        hu4_31, ?_, ?_, hregs4, hmem4⟩
      · intro j hj; have : j = 0 := by omega
        subst this
        rw [Nat.add_zero, hu4Byte, hu3, getByte_setPC, haddrSB, hvalSB, getByte_setByte_eq]
        rfl
      · intro a ha
        rw [hu4Byte, hu3, getByte_setPC, haddrSB,
          getByte_setByte_ne _ _ _ _ (fun heq => by
            have := congrArg BitVec.toNat heq; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
            simp [ADDR_DIGITS] at this; omega), hu2Byte]
    | succ rem'' =>
      have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 31) := by
        simp only [hu4, SymState.toState_pc, dwSymDT.res, E.eval, CmpOp.eval, BinOp.eval, hu3_28, hdec]
        have hne0 : (BitVec.ofNat 64 (rem'' + 1) != 0#64) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro heq; have := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
        rw [hne0]; simp only [↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 43)) 0xffffffffffffffd0#64
      obtain ⟨t, st2, cyc2, hst2Le, hcyc2Le, hst2, htpc, ht5, ht6, ht11, ht12, ht14, ht15, ht16, ht17,
        ht31, htDig, htOth, htRegs, htMem⟩ :=
        ih (by omega) (ci + 1) (x / b) (sum0 + x % b) s1cnt1 s1idx1
          (by omega) (by have := Nat.div_le_self x b; omega) (by omega)
          (by simp only [s1cnt1]; split_ifs <;> omega) ht0 ht1 hk u4 hu4pc
          hu4_5 hu4_6 hu4_7 hu4_11 hu4_12 hu4_14 hu4_15 hu4_16 hu4_17 hu4_28 hu4_31
      refine ⟨t, st1 + 8 + st2, cyc1 + 8 + cyc2, by omega, by omega, hstepOne.trans hst2, htpc,
        ht5, ht6, ht11, ht12,
        by simpa [Nat.add_assoc, Nat.add_comm 1] using ht14,
        ?_,
        by simpa [dwUnpack, dwListS1Cnt, s1cnt1] using ht16,
        by simpa [dwUnpack, dwListS1Idx, s1idx1] using ht17,
        ht31, ?_, ?_,
        hregs4.trans htRegs (fun _ h => h) (fun _ h => h),
        fun a ha => (htMem a ha).trans (hmem4 a ha)⟩
      · rw [dwUnpack, List.foldl_cons, Nat.zero_add, foldl_add_shift, ← Nat.add_assoc]; exact ht15
      · intro j hj
        cases j with
        | zero =>
          rw [Nat.add_zero, htOth _ (Or.inl (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_DIGITS]; omega)),
              hu4Byte, hu3, getByte_setPC, haddrSB, hvalSB, getByte_setByte_eq]
          rfl
        | succ j' =>
          have h1 : ci + (j' + 1) = (ci + 1) + j' := by omega
          rw [h1, htDig j' (by omega)]
          rfl
      · intro a ha
        rw [htOth a (by omega), hu4Byte, hu3, getByte_setPC, haddrSB,
          getByte_setByte_ne _ _ _ _ (fun heq => by
            have := congrArg BitVec.toNat heq; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
            simp [ADDR_DIGITS] at this; omega), hu2Byte]

/-! ============================================================================
    SECTION 4: Outer 3-Word Loop (`dw_wloop`, `[26..50)`) & Full `decodeWots_spec`
    ============================================================================ -/

private theorem dw_word_iter {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (l k ci sum0 s1cnt0 s1idx0 : Nat) (hl : l < D_LAYERS) (hk : k < 3)
    (ans : BitVec 256) (s : MachineState)
    (hro : RoDataAt s) (hhout : HoutAt s ans)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 26))
    (h5 : s.getReg .x5 = (BitVec.ofNat 64 l <<< 6) + 0xffff00#64)
    (h6 : s.getReg .x6 = ADDR_HOUT)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 (htWLo l))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (htLHi l))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 ci)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 sum0)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 s1cnt0)
    (h17 : s.getReg .x17 = BitVec.ofNat 64 s1idx0)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 k)
    (hcnt : let cnt := if k = 0 then htCnt0 l else if k = 1 then htCnt1 l else htCnt2 l
            ci + cnt ≤ htL l ∧ sum0 + 128 * cnt < 2 ^ 64 ∧ s1cnt0 + cnt < 2 ^ 64) :
    let cnt := if k = 0 then htCnt0 l else if k = 1 then htCnt1 l else htCnt2 l
    let wk := (ansWord ans ⟨k, by omega⟩).toNat
    let ds := dwUnpack l cnt ci wk
    ∃ t : MachineState, ∃ st cyc,
      st ≤ 16 * cnt + 8 ∧ cyc ≤ 22 * cnt + 8 ∧
      Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if k + 1 < 3 then 26 else 50)) ∧
      t.getReg .x5 = (BitVec.ofNat 64 l <<< 6) + 0xffff00#64 ∧
      t.getReg .x6 = ADDR_HOUT ∧
      t.getReg .x11 = BitVec.ofNat 64 (htWLo l) ∧
      t.getReg .x12 = BitVec.ofNat 64 (htLHi l) ∧
      t.getReg .x14 = BitVec.ofNat 64 (ci + cnt) ∧
      t.getReg .x15 = BitVec.ofNat 64 (sum0 + ds.foldl (· + ·) 0) ∧
      t.getReg .x16 = BitVec.ofNat 64 (dwListS1Cnt l ci ds s1cnt0) ∧
      t.getReg .x17 = BitVec.ofNat 64 (dwListS1Idx l ci ds s1idx0) ∧
      t.getReg .x31 = BitVec.ofNat 64 (k + 1) ∧
      (∀ j < cnt, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (ci + j)) = BitVec.ofNat 8 (ds.getD j 0)) ∧
      (∀ a : Word, a.toNat < 0x1300 + ci ∨ 0x1300 + ci + cnt ≤ a.toNat → t.getByte a = s.getByte a) ∧
      RegsPreserved decodeWotsClob s t ∧
      MemEqOutside [(0x1300, 0x1320)] s t := by
  intro cnt wk ds
  have hcb := htCnt_bounds l hl
  have hcntPos : 0 < cnt := by simp only [cnt]; split_ifs <;> omega
  -- 1. `dwWHead` (`[26..30)`)
  have hsubH : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) dwWHead := dw_sub hcode 26 4 (by decide)
  have hwkAddr : ADDR_HOUT + (BitVec.ofNat 64 k <<< 3) = ADDR_HOUT + BitVec.ofNat 64 (8 * k) :=
    congrArg (ADDR_HOUT + ·) (by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega)
  have hoblH : dwSymWH.res.obligs s := by
    simp only [Result.obligs, dwSymWH.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      h6, h31, show (3#64 : Word).toNat % 64 = 3 from rfl, hwkAddr]
    apply accessValid_of_nat
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_HOUT, MEMORY_BYTES]; omega
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_HOUT]; omega
  have hstH := symRun_reloc dwSymWH dwIndepWH hsubH s hpc hoblH
  set u0 := dwSymWH.res.st.toState s (dwSymWH.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 26) - 0x1000#64)) with hu0
  have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 30) := by
    simp only [hu0, SymState.toState_pc, dwSymWH.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) (BitVec.ofNat 64 (4 * 4))
  have hregs0 : RegsPreserved decodeWotsClob s u0 := SymState.regsPreserved dwPresWH s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil dwNilWH s _
  have hu0_7 : u0.getReg .x7 = BitVec.ofNat 64 wk := by
    simp only [hu0, SymState.toState_getReg, dwSymWH.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      h6, h31, show (3#64 : Word).toNat % 64 = 3 from rfl, hwkAddr]
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simpa [wk, BitVec.add_zero] using hhout.1.trans (bv_ofNat_toNat _).symm
    · simpa [wk] using hhout.2.1.trans (bv_ofNat_toNat _).symm
    · simpa [wk] using hhout.2.2.1.trans (bv_ofNat_toNat _).symm
  have hu0_28 : u0.getReg .x28 = ((BitVec.ofNat 64 l <<< 6) + 0xffff00#64) + BitVec.ofNat 64 k := by
    simp only [hu0, SymState.toState_getReg, dwSymWH.res, RegFile.get, E.eval, BinOp.eval, h5, h31]
  -- 2. `lbu t3, 0x36(t3)` (`off 30`)
  have hcntAddr : u0.getReg .x28 + signExtend12 0x36#12 = RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + (0x36 + k)) := by
    rw [hu0_28, show signExtend12 0x36#12 = 0x36#64 from rfl, BitVec.add_assoc]
    have hsumOff : BitVec.ofNat 64 k + 0x36#64 = BitVec.ofNat 64 (0x36 + k) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hsumOff]; exact htParamAddr_eq l hl (0x36 + k) (by omega)
  have hlbu := Steps.of_lbu (rd := .x28) (rs1 := .x28) (off := 0x36#12)
    (by rw [CodeAt.fetch_at hcode 30 0x036e4e03#32 dw_at30 u0 hu0pc]; rfl)
    (by
      rw [hcntAddr]; apply accessValid_of_nat
      · rw [roData_addr_toNat (400 + 64 * l + (0x36 + k)) (by unfold D_LAYERS RODATA_LEN at *; omega)]
        simp only [RODATA_LO, MEMORY_BYTES]; unfold D_LAYERS at hl; omega
      · exact Nat.mod_one _)
  set u1 := (u0.setReg .x28 ((u0.getByte (u0.getReg .x28 + signExtend12 0x36#12)).zeroExtend 64)).setPC (u0.pc + 4#64) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 31) := by
    change u0.pc + 4#64 = _; rw [hu0pc, BitVec.add_assoc]; rfl
  have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 cnt := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hcntAddr]
    have hu0Byte : u0.getByte (RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + (0x36 + k))) =
        roByte (400 + 64 * l + (0x36 + k)) := by
      have : u0.getByte (RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + (0x36 + k))) =
             s.getByte (RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + (0x36 + k))) := by
        simp [MachineState.getByte, hmem0]
      rw [this]; exact roData_getByte hro _ (by unfold D_LAYERS RODATA_LEN at *; omega)
    rw [hu0Byte]
    have hrp := ro_htParams ⟨l, hl⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simp only [cnt, ↓reduceIte, Nat.add_zero]
      rw [hrp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]; omega
    · simp only [cnt, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
      rw [show (0x36 + 1 : Nat) = 0x37 from rfl, hrp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]; omega
    · simp only [cnt, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
      rw [show (0x36 + 2 : Nat) = 0x38 from rfl, hrp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]; omega
  have hregs1 : RegsPreserved decodeWotsClob s u1 :=
    hregs0.trans (fun r hr => by
      rw [hu1, MachineState.getReg_setPC]
      exact setReg_regsPreserved (by decide) u0 _ r hr) (fun _ h => h) (fun _ h => h)
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => by
    rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hmem0 a
  -- 3. Inner loop `dw_dloop_spec`
  have hu1_reg : ∀ r : Reg, r ≠ .x28 → u1.getReg r = u0.getReg r := fun r hr => by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  obtain ⟨u2, stD, cycD, hstDLe, hcycDLe, hstD, hu2pc, hu2_5, hu2_6, hu2_11, hu2_12, hu2_14, hu2_15,
    hu2_16, hu2_17, hu2_31, hu2Dig, hu2Oth, hregsD, hmemD⟩ :=
    dw_dloop_spec hcode l hl cnt hcntPos ci wk sum0 s1cnt0 s1idx0 hcnt.1 (ansWord ans ⟨k, by omega⟩).isLt
      hcnt.2.1 hcnt.2.2 ((BitVec.ofNat 64 l <<< 6) + 0xffff00#64) ADDR_HOUT (BitVec.ofNat 64 k)
      u1 hu1pc
      (by rw [hu1_reg .x5 (by decide)]; simp [hu0, dwSymWH.res, RegFile.get, E.eval, h5])
      (by rw [hu1_reg .x6 (by decide)]; simp [hu0, dwSymWH.res, RegFile.get, E.eval, h6])
      (by rw [hu1_reg .x7 (by decide)]; exact hu0_7)
      (by rw [hu1_reg .x11 (by decide)]; simp [hu0, dwSymWH.res, RegFile.get, E.eval, h11])
      (by rw [hu1_reg .x12 (by decide)]; simp [hu0, dwSymWH.res, RegFile.get, E.eval, h12])
      (by rw [hu1_reg .x14 (by decide)]; simp [hu0, dwSymWH.res, RegFile.get, E.eval, h14])
      (by rw [hu1_reg .x15 (by decide)]; simp [hu0, dwSymWH.res, RegFile.get, E.eval, h15])
      (by rw [hu1_reg .x16 (by decide)]; simp [hu0, dwSymWH.res, RegFile.get, E.eval, h16])
      (by rw [hu1_reg .x17 (by decide)]; simp [hu0, dwSymWH.res, RegFile.get, E.eval, h17])
      hu1_28
      (by rw [hu1_reg .x31 (by decide)]; simp [hu0, dwSymWH.res, RegFile.get, E.eval, h31])
  -- 4. `dwWTail` (`[47..50)`)
  have hsubT : CodeAt image (base + BitVec.ofNat 64 (4 * 47)) dwWTail := dw_sub hcode 47 3 (by decide)
  have hstT := symRun_reloc dwSymWT dwIndepWT hsubT u2 hu2pc trivial
  set t := dwSymWT.res.st.toState u2 (dwSymWT.res.pc.eval u2 + (base + BitVec.ofNat 64 (4 * 47) - 0x1000#64)) with ht
  have hmemT : ∀ a, t.getMem a = u2.getMem a := SymState.memEq_of_nil dwNilWT u2 _
  have htByte : ∀ a, t.getByte a = u2.getByte a := fun a => by simp [MachineState.getByte, hmemT]
  have hu1Byte : ∀ a, u1.getByte a = s.getByte a := fun a => by simp [MachineState.getByte, hmem1]
  have htpc : t.pc = base + BitVec.ofNat 64 (4 * (if k + 1 < 3 then 26 else 50)) := by
    simp only [ht, SymState.toState_pc, dwSymWT.res, E.eval, CmpOp.eval, BinOp.eval, hu2_31]
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simp only [show BitVec.ult (0#64 + 1#64) 3#64 = true from rfl, ↓reduceIte]
      simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 47)) 0xffffffffffffffac#64
    · simp only [show BitVec.ult (1#64 + 1#64) 3#64 = true from rfl, ↓reduceIte]
      simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 47)) 0xffffffffffffffac#64
    · simp only [show BitVec.ult (2#64 + 1#64) 3#64 = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 47)) (BitVec.ofNat 64 (4 * 3))
  have hstWH_eq : dwSymWH.res.steps = 4 ∧ dwSymWH.res.cycles = 4 := ⟨rfl, rfl⟩
  have hstWT_eq : dwSymWT.res.steps = 3 ∧ dwSymWT.res.cycles = 3 := ⟨rfl, rfl⟩
  refine ⟨t, 5 + stD + 3, 5 + cycD + 3, by omega, by omega,
    Steps.of_eq (((hstH.trans hlbu).trans hstD).trans hstT) (by omega) (by omega),
    htpc,
    by simp only [ht, SymState.toState_getReg, dwSymWT.res, RegFile.get, E.eval, hu2_5],
    by simp only [ht, SymState.toState_getReg, dwSymWT.res, RegFile.get, E.eval, hu2_6],
    by simp only [ht, SymState.toState_getReg, dwSymWT.res, RegFile.get, E.eval, hu2_11],
    by simp only [ht, SymState.toState_getReg, dwSymWT.res, RegFile.get, E.eval, hu2_12],
    by simp only [ht, SymState.toState_getReg, dwSymWT.res, RegFile.get, E.eval, hu2_14],
    by simp only [ht, SymState.toState_getReg, dwSymWT.res, RegFile.get, E.eval, hu2_15, ds],
    by simp only [ht, SymState.toState_getReg, dwSymWT.res, RegFile.get, E.eval, hu2_16, ds],
    by simp only [ht, SymState.toState_getReg, dwSymWT.res, RegFile.get, E.eval, hu2_17, ds],
    by simp only [ht, SymState.toState_getReg, dwSymWT.res, RegFile.get, E.eval, BinOp.eval, hu2_31]
       exact bv_ofNat_add k 1,
    fun j hj => (htByte _).trans (hu2Dig j hj),
    fun a ha => (htByte a).trans ((hu2Oth a ha).trans (hu1Byte a)),
    (hregs1.trans hregsD (fun _ h => h) (fun _ h => h)).trans (SymState.regsPreserved dwPresWT u2 _) (fun _ h => h) (fun _ h => h),
    fun a ha => (hmemT a).trans ((hmemD a ha).trans (hmem1 a))⟩

theorem decodeWots_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode) (s : MachineState) (hpc : s.pc = base)
    (hro : RoDataAt s) (l : Nat) (hl : l < D_LAYERS) (ans : BitVec 256)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (hhout : HoutAt s ans) :
    ∃ t : MachineState, ∃ st cyc,
      st ≤ 440 ∧ cyc ≤ 22 * htL l + 59 ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if (decodeHWots l ans).isSome then 1#64 else 0#64) ∧
      (∀ d, decodeHWots l ans = some d →
        DigitsAt t l d ∧ t.getMem (ADDR_CTRS + 32#64) = BitVec.ofNat 64 (wotsStep1Idx l d)) ∧
      RegsPreserved decodeWotsClob s t ∧
      MemEqOutside [(0x1300, 0x1320), (0x1360, 0x1368)] s t := by
  have hcb := htCnt_bounds l hl
  have hrp := ro_htParams ⟨l, hl⟩
  set htAddr := (BitVec.ofNat 64 l <<< 6) + 0xffff00#64 with hhtAddr
  have hroMem : ∀ off, off + 8 ≤ 64 → off % 8 = 0 →
      s.getMem (htAddr + BitVec.ofNat 64 off) = roU64 (400 + 64 * l + off) := by
    intro off hoff hal
    rw [hhtAddr, htParamAddr_eq l hl off (by omega)]
    exact roData_getMem hro (400 + 64 * l + off) (by omega) (by unfold D_LAYERS RODATA_LEN at *; omega)
  -- Helper for `dw_fail` (`off 59..60`)
  have hfail : ∀ (u : MachineState) (st0 cyc0 : Nat),
      st0 ≤ 430 → cyc0 ≤ 22 * htL l + 57 →
      Steps image s st0 cyc0 u →
      u.pc = base + BitVec.ofNat 64 (4 * 59) →
      RegsPreserved decodeWotsClob s u →
      MemEqOutside [(0x1300, 0x1320), (0x1360, 0x1368)] s u →
      decodeHWots l ans = none →
      ∃ t : MachineState, ∃ st cyc,
        st ≤ 440 ∧ cyc ≤ 22 * htL l + 59 ∧ Steps image s st cyc t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = (if (decodeHWots l ans).isSome then 1#64 else 0#64) ∧
        (∀ d, decodeHWots l ans = some d →
          DigitsAt t l d ∧ t.getMem (ADDR_CTRS + 32#64) = BitVec.ofNat 64 (wotsStep1Idx l d)) ∧
        RegsPreserved decodeWotsClob s t ∧
        MemEqOutside [(0x1300, 0x1320), (0x1360, 0x1368)] s t := by
    intro u st0 cyc0 hst0Le hcyc0Le hstU hupc hregsU hmemU hnone
    have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 59)) dwFail := dw_sub hcode 59 1 (by decide)
    have hstF := symRun_reloc dwSymFail dwIndepFail hsubF u hupc trivial
    set v := dwSymFail.res.st.toState u (dwSymFail.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 59) - 0x1000#64)) with hv
    have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 60) := by
      simp only [hv, SymState.toState_pc, dwSymFail.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 59)) (BitVec.ofNat 64 (4 * 1))
    have hret := Steps.of_ret hcode 60 dw_at60 v hvpc
    have hregsAll : RegsPreserved decodeWotsClob s v :=
      hregsU.trans (SymState.regsPreserved dwPresFail u _) (fun _ h => h) (fun _ h => h)
    have hstF_eq : dwSymFail.res.steps = 1 ∧ dwSymFail.res.cycles = 1 := ⟨rfl, rfl⟩
    refine ⟨v.setPC (v.getReg .x1 &&& ~~~1#64), st0 + 2, cyc0 + 2, by omega, by omega,
      Steps.of_eq ((hstU.trans hstF).trans hret) (by omega) (by omega),
      (by change v.getReg .x1 &&& ~~~1#64 = _; rw [hregsAll .x1 (by decide)]),
      (by rw [hnone]; simp [MachineState.getReg_setPC, hv, dwSymFail.res, RegFile.get, E.eval]),
      (fun d hd => by rw [hnone] at hd; cases hd),
      (fun r hr => by rw [MachineState.getReg_setPC]; exact hregsAll r hr),
      (fun a ha => by rw [MachineState.getMem_setPC]; exact (SymState.memEq_of_nil dwNilFail u _ a).trans (hmemU a ha))⟩
  -- 1. Check `W3 < htTHit l` (`dwBlk0`)
  have hsub0 : CodeAt image base dwBlk0 := by have := dw_sub hcode 0 9 (by decide); simpa [dwBlk0] using this
  have hobl0 : dwSym0.res.obligs s := by
    simp only [Result.obligs, dwSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      ha0, show (6#64 : Word).toNat % 64 = 6 from rfl, htAddr24_eq l]
    exact htParamAddr_valid l hl 24 (by decide) (by decide)
  have hst0 := symRun_reloc dwSym0 dwIndep0 hsub0 s hpc hobl0
  set u0 := dwSym0.res.st.toState s (dwSym0.res.pc.eval s + (base - 0x1000#64)) with hu0
  have hregs0 : RegsPreserved decodeWotsClob s u0 := SymState.regsPreserved dwPres0 s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil dwNil0 s _
  have hu0_5 : u0.getReg .x5 = htAddr := by
    simp only [hu0, SymState.toState_getReg, dwSym0.res, RegFile.get, E.eval, BinOp.eval, ha0,
      show (6#64 : Word).toNat % 64 = 6 from rfl, hhtAddr]
  have hu0_6 : u0.getReg .x6 = ADDR_HOUT := by
    simp only [hu0, SymState.toState_getReg, dwSym0.res, RegFile.get, E.eval, ADDR_HOUT]
  have hT_read : s.getMem (htAddr + 24#64) = BitVec.ofNat 64 (htTHit l) := by
    simpa [show (24#64 : Word) = BitVec.ofNat 64 0x18 from rfl] using (hroMem 0x18 (by decide) (by decide)).trans hrp.2.2.2.1
  by_cases hw3 : (ansWord ans 3).toNat < htTHit l
  swap
  · have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 59) := by
      simp only [hu0, SymState.toState_pc, dwSym0.res, E.eval, CmpOp.eval, BinOp.eval,
        ha0, show (6#64 : Word).toNat % 64 = 6 from rfl, htAddr24_eq l, ← hhtAddr, hT_read,
        show (0x1218#64 : Word) = ADDR_HOUT + 24#64 from rfl, hhout.2.2.2]
      have hcmp : (!BitVec.ult (ansWord ans 3) (BitVec.ofNat 64 (htTHit l))) = true := by
        simp only [BitVec.ult, bv_ofNat_toNat_of_lt (htTHit_lt l hl), Bool.not_eq_true', decide_eq_false_iff_not]; omega
      simp only [hcmp, ↓reduceIte]
      exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 59))
    exact hfail u0 9 9 (by decide) (by omega) (Steps.of_eq hst0 (by rfl) (by rfl)) hu0pc hregs0 (fun a _ => hmem0 a)
      (by unfold decodeHWots; simp [hw3])
  have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 9) := by
    simp only [hu0, SymState.toState_pc, dwSym0.res, E.eval, CmpOp.eval, BinOp.eval,
      ha0, show (6#64 : Word).toNat % 64 = 6 from rfl, htAddr24_eq l, ← hhtAddr, hT_read,
      show (0x1218#64 : Word) = ADDR_HOUT + 24#64 from rfl, hhout.2.2.2]
    have hcmp : (!BitVec.ult (ansWord ans 3) (BitVec.ofNat 64 (htTHit l))) = false := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (htTHit_lt l hl), Bool.not_eq_false', decide_eq_true_eq]; omega
    simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 9))
  -- 2. Check `W0 < htWordLim l 0` (`dwBlk1`)
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) dwBlk1 := dw_sub hcode 9 3 (by decide)
  have hobl1 : dwSym1.res.obligs u0 := by
    simp only [Result.obligs, dwSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu0_5, hu0_6]
    refine ⟨by simpa [BitVec.add_zero] using htParamAddr_valid l hl 0 (by decide) (by decide),
      accessValid_of_nat _ 8 (by simp [ADDR_HOUT, MEMORY_BYTES]) (by decide)⟩
  have hst1 := symRun_reloc dwSym1 dwIndep1 hsub1 u0 hu0pc hobl1
  set u1 := dwSym1.res.st.toState u0 (dwSym1.res.pc.eval u0 + (base + BitVec.ofNat 64 (4 * 9) - 0x1000#64)) with hu1
  have hregs1 : RegsPreserved decodeWotsClob s u1 := hregs0.trans (SymState.regsPreserved dwPres1 u0 _) (fun _ h => h) (fun _ h => h)
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwNil1 u0 _ a).trans (hmem0 a)
  have hu1_5 : u1.getReg .x5 = htAddr := by simp only [hu1, SymState.toState_getReg, dwSym1.res, RegFile.get, E.eval, hu0_5]
  have hu1_6 : u1.getReg .x6 = ADDR_HOUT := by simp only [hu1, SymState.toState_getReg, dwSym1.res, RegFile.get, E.eval, hu0_6]
  have hM0_read : u0.getMem htAddr = BitVec.ofNat 64 (htWordMax l 0) := by
    rw [hmem0]; simpa [BitVec.add_zero] using (hroMem 0 (by decide) (by decide)).trans hrp.1
  by_cases hw0 : (ansWord ans 0).toNat < htWordLim l 0
  swap
  · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 59) := by
      simp only [hu1, SymState.toState_pc, dwSym1.res, E.eval, CmpOp.eval, Addr.eval, hu0_5, hu0_6, hM0_read, hmem0, hhout.1]
      have hcmp : BitVec.ult (BitVec.ofNat 64 (htWordMax l 0)) (ansWord ans 0) = true := by
        cases hc : BitVec.ult (BitVec.ofNat 64 (htWordMax l 0)) (ansWord ans 0)
        · exfalso; exact hw0 ((htWordMax_iff_lt l 0 hl (by decide) _).mp hc)
        · rfl
      simp only [hcmp, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) (BitVec.ofNat 64 (4 * 50))
    exact hfail u1 12 12 (by decide) (by omega) (Steps.of_eq (hst0.trans hst1) (by rfl) (by rfl)) hu1pc hregs1 (fun a _ => hmem1 a)
      (by unfold decodeHWots; simp [hw0])
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 12) := by
    simp only [hu1, SymState.toState_pc, dwSym1.res, E.eval, CmpOp.eval, Addr.eval, hu0_5, hu0_6, hM0_read, hmem0, hhout.1]
    rw [(htWordMax_iff_lt l 0 hl (by decide) _).mpr hw0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) (BitVec.ofNat 64 (4 * 3))
  -- 3. Check `W1 < htWordLim l 1` (`dwBlk2`)
  have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) dwBlk2 := dw_sub hcode 12 3 (by decide)
  have hobl2 : dwSym2.res.obligs u1 := by
    simp only [Result.obligs, dwSym2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1_5, hu1_6]
    refine ⟨htParamAddr_valid l hl 8 (by decide) (by decide),
      accessValid_of_nat _ 8 (by simp [ADDR_HOUT, MEMORY_BYTES]) (by decide)⟩
  have hst2 := symRun_reloc dwSym2 dwIndep2 hsub2 u1 hu1pc hobl2
  set u2 := dwSym2.res.st.toState u1 (dwSym2.res.pc.eval u1 + (base + BitVec.ofNat 64 (4 * 12) - 0x1000#64)) with hu2
  have hregs2 : RegsPreserved decodeWotsClob s u2 := hregs1.trans (SymState.regsPreserved dwPres2 u1 _) (fun _ h => h) (fun _ h => h)
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwNil2 u1 _ a).trans (hmem1 a)
  have hu2_5 : u2.getReg .x5 = htAddr := by simp only [hu2, SymState.toState_getReg, dwSym2.res, RegFile.get, E.eval, hu1_5]
  have hu2_6 : u2.getReg .x6 = ADDR_HOUT := by simp only [hu2, SymState.toState_getReg, dwSym2.res, RegFile.get, E.eval, hu1_6]
  have hM1_read : u1.getMem (htAddr + 8#64) = BitVec.ofNat 64 (htWordMax l 1) := by
    rw [hmem1]; exact (hroMem 8 (by decide) (by decide)).trans hrp.2.1
  by_cases hw1 : (ansWord ans 1).toNat < htWordLim l 1
  swap
  · have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 59) := by
      simp only [hu2, SymState.toState_pc, dwSym2.res, E.eval, CmpOp.eval, BinOp.eval, hu1_5, hu1_6, hM1_read, hmem1, hhout.2.1]
      have hcmp : BitVec.ult (BitVec.ofNat 64 (htWordMax l 1)) (ansWord ans 1) = true := by
        cases hc : BitVec.ult (BitVec.ofNat 64 (htWordMax l 1)) (ansWord ans 1)
        · exfalso; exact hw1 ((htWordMax_iff_lt l 1 hl (by decide) _).mp hc)
        · rfl
      simp only [hcmp, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 12)) (BitVec.ofNat 64 (4 * 47))
    exact hfail u2 15 15 (by decide) (by omega) (Steps.of_eq ((hst0.trans hst1).trans hst2) (by rfl) (by rfl)) hu2pc hregs2 (fun a _ => hmem2 a)
      (by unfold decodeHWots; simp [hw1])
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 15) := by
    simp only [hu2, SymState.toState_pc, dwSym2.res, E.eval, CmpOp.eval, BinOp.eval, hu1_5, hu1_6, hM1_read, hmem1, hhout.2.1]
    rw [(htWordMax_iff_lt l 1 hl (by decide) _).mpr hw1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 12)) (BitVec.ofNat 64 (4 * 3))
  -- 4. Check `W2 < htWordLim l 2` (`dwBlk3`)
  have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) dwBlk3 := dw_sub hcode 15 3 (by decide)
  have hobl3 : dwSym3.res.obligs u2 := by
    simp only [Result.obligs, dwSym3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu2_5, hu2_6]
    refine ⟨htParamAddr_valid l hl 16 (by decide) (by decide),
      accessValid_of_nat _ 8 (by simp [ADDR_HOUT, MEMORY_BYTES]) (by decide)⟩
  have hst3 := symRun_reloc dwSym3 dwIndep3 hsub3 u2 hu2pc hobl3
  set u3 := dwSym3.res.st.toState u2 (dwSym3.res.pc.eval u2 + (base + BitVec.ofNat 64 (4 * 15) - 0x1000#64)) with hu3
  have hregs3 : RegsPreserved decodeWotsClob s u3 := hregs2.trans (SymState.regsPreserved dwPres3 u2 _) (fun _ h => h) (fun _ h => h)
  have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwNil3 u2 _ a).trans (hmem2 a)
  have hu3_5 : u3.getReg .x5 = htAddr := by simp only [hu3, SymState.toState_getReg, dwSym3.res, RegFile.get, E.eval, hu2_5]
  have hu3_6 : u3.getReg .x6 = ADDR_HOUT := by simp only [hu3, SymState.toState_getReg, dwSym3.res, RegFile.get, E.eval, hu2_6]
  have hM2_read : u2.getMem (htAddr + 16#64) = BitVec.ofNat 64 (htWordMax l 2) := by
    rw [hmem2]; exact (hroMem 16 (by decide) (by decide)).trans hrp.2.2.1
  by_cases hw2 : (ansWord ans 2).toNat < htWordLim l 2
  swap
  · have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 59) := by
      simp only [hu3, SymState.toState_pc, dwSym3.res, E.eval, CmpOp.eval, BinOp.eval, hu2_5, hu2_6, hM2_read, hmem2, hhout.2.2.1]
      have hcmp : BitVec.ult (BitVec.ofNat 64 (htWordMax l 2)) (ansWord ans 2) = true := by
        cases hc : BitVec.ult (BitVec.ofNat 64 (htWordMax l 2)) (ansWord ans 2)
        · exfalso; exact hw2 ((htWordMax_iff_lt l 2 hl (by decide) _).mp hc)
        · rfl
      simp only [hcmp, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) (BitVec.ofNat 64 (4 * 44))
    exact hfail u3 18 18 (by decide) (by omega) (Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) (by rfl) (by rfl)) hu3pc hregs3 (fun a _ => hmem3 a)
      (by unfold decodeHWots; simp [hw2])
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 18) := by
    simp only [hu3, SymState.toState_pc, dwSym3.res, E.eval, CmpOp.eval, BinOp.eval, hu2_5, hu2_6, hM2_read, hmem2, hhout.2.2.1]
    rw [(htWordMax_iff_lt l 2 hl (by decide) _).mpr hw2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) (BitVec.ofNat 64 (4 * 3))
  -- 5. Load `w_lo`, `l_hi`, `l` (`lbu` at `18, 19, 20`) + `dwBlkInit` (`[21..26)`)
  have hroByte : ∀ off < 64, accessValid (htAddr + BitVec.ofNat 64 off) 1 = true ∧
      s.getByte (htAddr + BitVec.ofNat 64 off) = roByte (400 + 64 * l + off) := fun off hoff => by
    rw [hhtAddr, htParamAddr_eq l hl off hoff]
    refine ⟨accessValid_of_nat _ 1 (by
      rw [roData_addr_toNat _ (by unfold D_LAYERS RODATA_LEN at *; omega)]
      simp only [RODATA_LO, MEMORY_BYTES]; unfold D_LAYERS at hl; omega) (Nat.mod_one _),
      roData_getByte hro _ (by unfold D_LAYERS RODATA_LEN at *; omega)⟩
  have hlbu1 := Steps.of_lbu (rd := .x11) (rs1 := .x5) (off := 0x2d#12)
    (by rw [CodeAt.fetch_at hcode 18 0x02d2c583#32 dw_at18 u3 hu3pc]; rfl)
    (by rw [hu3_5, show signExtend12 0x2d#12 = BitVec.ofNat 64 0x2d from rfl]; exact (hroByte 0x2d (by decide)).1)
  set v1 := (u3.setReg .x11 ((u3.getByte (u3.getReg .x5 + signExtend12 0x2d#12)).zeroExtend 64)).setPC (u3.pc + 4#64) with hv1
  have hv1pc : v1.pc = base + BitVec.ofNat 64 (4 * 19) := by change u3.pc + 4#64 = _; rw [hu3pc, BitVec.add_assoc]; rfl
  have hv1_5 : v1.getReg .x5 = htAddr := by
    rw [hv1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu3_5]
  have hlbu2 := Steps.of_lbu (rd := .x12) (rs1 := .x5) (off := 0x2e#12)
    (by rw [CodeAt.fetch_at hcode 19 0x02e2c603#32 dw_at19 v1 hv1pc]; rfl)
    (by rw [hv1_5, show signExtend12 0x2e#12 = BitVec.ofNat 64 0x2e from rfl]; exact (hroByte 0x2e (by decide)).1)
  set v2 := (v1.setReg .x12 ((v1.getByte (v1.getReg .x5 + signExtend12 0x2e#12)).zeroExtend 64)).setPC (v1.pc + 4#64) with hv2
  have hv2pc : v2.pc = base + BitVec.ofNat 64 (4 * 20) := by change v1.pc + 4#64 = _; rw [hv1pc, BitVec.add_assoc]; rfl
  have hv2_5 : v2.getReg .x5 = htAddr := by
    rw [hv2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hv1_5]
  have hlbu3 := Steps.of_lbu (rd := .x13) (rs1 := .x5) (off := 0x2c#12)
    (by rw [CodeAt.fetch_at hcode 20 0x02c2c683#32 dw_at20 v2 hv2pc]; rfl)
    (by rw [hv2_5, show signExtend12 0x2c#12 = BitVec.ofNat 64 0x2c from rfl]; exact (hroByte 0x2c (by decide)).1)
  set v3 := (v2.setReg .x13 ((v2.getByte (v2.getReg .x5 + signExtend12 0x2c#12)).zeroExtend 64)).setPC (v2.pc + 4#64) with hv3
  have hv3pc : v3.pc = base + BitVec.ofNat 64 (4 * 21) := by change v2.pc + 4#64 = _; rw [hv2pc, BitVec.add_assoc]; rfl
  have hv3Mem : ∀ a, v3.getMem a = s.getMem a := fun a => by
    rw [hv3, MachineState.getMem_setPC, MachineState.getMem_setReg,
        hv2, MachineState.getMem_setPC, MachineState.getMem_setReg,
        hv1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3 a]
  have hregsV3 : RegsPreserved decodeWotsClob s v3 := fun r hr => by
    have h11 : r ≠ .x11 := fun h => hr (by simp [decodeWotsClob, h])
    have h12 : r ≠ .x12 := fun h => hr (by simp [decodeWotsClob, h])
    have h13 : r ≠ .x13 := fun h => hr (by simp [decodeWotsClob, h])
    rw [hv3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h13.symm,
        hv2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h12.symm,
        hv1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h11.symm,
        hregs3 r hr]
  have hsubI : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) dwBlkInit := dw_sub hcode 21 5 (by decide)
  have hstI := symRun_reloc dwSymInit dwIndepInit hsubI v3 hv3pc trivial
  set u4 := dwSymInit.res.st.toState v3 (dwSymInit.res.pc.eval v3 + (base + BitVec.ofNat 64 (4 * 21) - 0x1000#64)) with hu4
  have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 26) := by
    simp only [hu4, SymState.toState_pc, dwSymInit.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 21)) (BitVec.ofNat 64 (4 * 5))
  have hregs4 : RegsPreserved decodeWotsClob s u4 :=
    hregsV3.trans (SymState.regsPreserved dwPresInit v3 _) (fun _ h => h) (fun _ h => h)
  have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwNilInit v3 _ a).trans (hv3Mem a)
  have hv1_reg : ∀ r : Reg, r ≠ .x11 → v1.getReg r = u3.getReg r := fun r hr => by
    rw [hv1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hv2_reg : ∀ r : Reg, r ≠ .x12 → v2.getReg r = v1.getReg r := fun r hr => by
    rw [hv2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hv3_reg : ∀ r : Reg, r ≠ .x13 → v3.getReg r = v2.getReg r := fun r hr => by
    rw [hv3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hu4_5 : u4.getReg .x5 = htAddr := by
    simp only [hu4, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval]
    rw [hv3_reg .x5 (by decide), hv2_5]
  have hu4_6 : u4.getReg .x6 = ADDR_HOUT := by
    simp only [hu4, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval]
    rw [hv3_reg .x6 (by decide), hv2_reg .x6 (by decide), hv1_reg .x6 (by decide), hu3_6]
  have hu4_11 : u4.getReg .x11 = BitVec.ofNat 64 (htWLo l) := by
    simp only [hu4, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval]
    rw [hv3_reg .x11 (by decide), hv2_reg .x11 (by decide), hv1, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide), hu3_5,
      show signExtend12 0x2d#12 = BitVec.ofNat 64 0x2d from rfl]
    have hb : u3.getByte (htAddr + BitVec.ofNat 64 0x2d) = roByte (400 + 64 * l + 0x2d) := by
      have : u3.getByte (htAddr + BitVec.ofNat 64 0x2d) = s.getByte (htAddr + BitVec.ofNat 64 0x2d) := by
        simp [MachineState.getByte, hmem3]
      rw [this]; exact (hroByte 0x2d (by decide)).2
    rw [hb, hrp.2.2.2.2.2.2.2.2.1]; apply BitVec.eq_of_toNat_eq
    dsimp only; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hu4_12 : u4.getReg .x12 = BitVec.ofNat 64 (htLHi l) := by
    simp only [hu4, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval]
    rw [hv3_reg .x12 (by decide), hv2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      hv1_5, show signExtend12 0x2e#12 = BitVec.ofNat 64 0x2e from rfl]
    have hb : v1.getByte (htAddr + BitVec.ofNat 64 0x2e) = roByte (400 + 64 * l + 0x2e) := by
      have : v1.getByte (htAddr + BitVec.ofNat 64 0x2e) = s.getByte (htAddr + BitVec.ofNat 64 0x2e) := by
        simp [MachineState.getByte, hv1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3]
      rw [this]; exact (hroByte 0x2e (by decide)).2
    rw [hb, hrp.2.2.2.2.2.2.2.2.2.1]; apply BitVec.eq_of_toNat_eq
    dsimp only; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hstPre : Steps image s 26 26 u4 :=
    Steps.of_eq (((((((hst0.trans hst1).trans hst2).trans hst3).trans hlbu1).trans hlbu2).trans hlbu3).trans hstI) (by rfl) (by rfl)
  -- 6. Three word iterations (`k = 0, 1, 2`)
  have hro4 : RoDataAt u4 := fun i hi => by simp [MachineState.getByte, hmem4]; exact hro i hi
  have hhout4 : HoutAt u4 ans := ⟨(hmem4 _).trans hhout.1, (hmem4 _).trans hhout.2.1,
    (hmem4 _).trans hhout.2.2.1, (hmem4 _).trans hhout.2.2.2⟩
  set ds0 := dwUnpack l (htCnt0 l) 0 (ansWord ans 0).toNat
  set ds1 := dwUnpack l (htCnt1 l) (htCnt0 l) (ansWord ans 1).toNat
  set ds2 := dwUnpack l (htCnt2 l) (htCnt0 l + htCnt1 l) (ansWord ans 2).toNat
  obtain ⟨w1, stW0, cycW0, hstW0Le, hcycW0Le, hstW0, hw1pc, hw1_5, hw1_6, hw1_11, hw1_12, hw1_14,
    hw1_15, hw1_16, hw1_17, hw1_31, hw1Dig, hw1Oth, hregsW0, hmemW0⟩ :=
    dw_word_iter hcode l 0 0 0 0 0 hl (by decide) ans u4 hro4 hhout4 hu4pc hu4_5 hu4_6 hu4_11 hu4_12
      (by simp only [hu4, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval])
      (by simp only [hu4, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval])
      (by simp only [hu4, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval])
      (by simp only [hu4, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval])
      (by simp only [hu4, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval])
      (by simp; omega)
  have hroW1 : RoDataAt w1 := fun i hi => by
    have hmem : w1.getMem (alignToDword (RODATA_BASE + BitVec.ofNat 64 i)) =
        u4.getMem (alignToDword (RODATA_BASE + BitVec.ofNat 64 i)) :=
      hmemW0 _ (by
        intro r hr; simp at hr; subst hr; right
        rw [alignToDword_toNat, roData_addr_toNat i hi]; simp [RODATA_LO]; omega)
    simp only [MachineState.getByte, hmem]; exact hro4 i hi
  have hhoutW1 : HoutAt w1 ans := by
    have hdisj : ∀ off ≤ 24, w1.getMem (ADDR_HOUT + BitVec.ofNat 64 off) = u4.getMem (ADDR_HOUT + BitVec.ofNat 64 off) := fun off hoff =>
      hmemW0 _ (by intro r hr; simp at hr; subst hr; left; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_HOUT]; omega)
    exact ⟨by simpa [BitVec.add_zero] using (hdisj 0 (by decide)).trans (by simpa [BitVec.add_zero] using hhout4.1),
      (hdisj 8 (by decide)).trans hhout4.2.1, (hdisj 16 (by decide)).trans hhout4.2.2.1,
      (hdisj 24 (by decide)).trans hhout4.2.2.2⟩
  have hds0Sum : ds0.foldl (· + ·) 0 ≤ 128 * htCnt0 l := by
    have hbound : ∀ (n ci x : Nat), (dwUnpack l n ci x).foldl (· + ·) 0 ≤ 128 * n := by
      intro n; induction n with
      | zero => intro _ _; simp [dwUnpack]
      | succ n ih =>
        intro ci x
        rw [dwUnpack, List.foldl_cons, Nat.zero_add, foldl_add_shift]
        have h1 : x % htBase l ci < 128 := lt_trans (Nat.mod_lt x (htBase_pos l ci)) (htBase_lt_128 l ci hl)
        have h2 := ih (ci + 1) (x / htBase l ci)
        omega
    exact hbound (htCnt0 l) 0 (ansWord ans 0).toNat
  have hds0S1 : dwListS1Cnt l 0 ds0 0 ≤ htCnt0 l := by
    have hbound : ∀ (ci : Nat) (xs : List Nat) (a : Nat), dwListS1Cnt l ci xs a ≤ a + xs.length := by
      intro ci xs; induction xs generalizing ci with
      | nil => intro a; simp [dwListS1Cnt]
      | cons x xs ih =>
        intro a; simp only [dwListS1Cnt, List.length_cons]
        by_cases hx : x = htBase l ci - 2
        · simp only [hx, ↓reduceIte]; have := ih (ci + 1) (a + 1); omega
        · simp only [hx, ↓reduceIte]; have := ih (ci + 1) a; omega
    simpa [ds0, dwUnpack_length] using hbound 0 ds0 0
  obtain ⟨w2, stW1, cycW1, hstW1Le, hcycW1Le, hstW1, hw2pc, hw2_5, hw2_6, hw2_11, hw2_12, hw2_14,
    hw2_15, hw2_16, hw2_17, hw2_31, hw2Dig, hw2Oth, hregsW1, hmemW1⟩ :=
    dw_word_iter hcode l 1 (htCnt0 l) (ds0.foldl (· + ·) 0) (dwListS1Cnt l 0 ds0 0) (dwListS1Idx l 0 ds0 0)
      hl (by decide) ans w1 hroW1 hhoutW1 (by simpa using hw1pc) hw1_5 hw1_6 hw1_11 hw1_12
      (by simpa using hw1_14) (by simpa using hw1_15) (by simpa using hw1_16) (by simpa using hw1_17) hw1_31
      (by simp; omega)
  have hroW2 : RoDataAt w2 := fun i hi => by
    have hmem : w2.getMem (alignToDword (RODATA_BASE + BitVec.ofNat 64 i)) =
        w1.getMem (alignToDword (RODATA_BASE + BitVec.ofNat 64 i)) :=
      hmemW1 _ (by
        intro r hr; simp at hr; subst hr; right
        rw [alignToDword_toNat, roData_addr_toNat i hi]; simp [RODATA_LO]; omega)
    simp only [MachineState.getByte, hmem]; exact hroW1 i hi
  have hhoutW2 : HoutAt w2 ans := by
    have hdisj : ∀ off ≤ 24, w2.getMem (ADDR_HOUT + BitVec.ofNat 64 off) = w1.getMem (ADDR_HOUT + BitVec.ofNat 64 off) := fun off hoff =>
      hmemW1 _ (by intro r hr; simp at hr; subst hr; left; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_HOUT]; omega)
    exact ⟨by simpa [BitVec.add_zero] using (hdisj 0 (by decide)).trans (by simpa [BitVec.add_zero] using hhoutW1.1),
      (hdisj 8 (by decide)).trans hhoutW1.2.1, (hdisj 16 (by decide)).trans hhoutW1.2.2.1,
      (hdisj 24 (by decide)).trans hhoutW1.2.2.2⟩
  have hds1Sum : ds1.foldl (· + ·) 0 ≤ 128 * htCnt1 l := by
    have hbound : ∀ (n ci x : Nat), (dwUnpack l n ci x).foldl (· + ·) 0 ≤ 128 * n := by
      intro n; induction n with
      | zero => intro _ _; simp [dwUnpack]
      | succ n ih =>
        intro ci x; rw [dwUnpack, List.foldl_cons, Nat.zero_add, foldl_add_shift]
        have h1 : x % htBase l ci < 128 := lt_trans (Nat.mod_lt x (htBase_pos l ci)) (htBase_lt_128 l ci hl)
        have h2 := ih (ci + 1) (x / htBase l ci); omega
    exact hbound (htCnt1 l) (htCnt0 l) (ansWord ans 1).toNat
  have hds1S1 : dwListS1Cnt l (htCnt0 l) ds1 (dwListS1Cnt l 0 ds0 0) ≤ htCnt0 l + htCnt1 l := by
    have hbound : ∀ (ci : Nat) (xs : List Nat) (a : Nat), dwListS1Cnt l ci xs a ≤ a + xs.length := by
      intro ci xs; induction xs generalizing ci with
      | nil => intro a; simp [dwListS1Cnt]
      | cons x xs ih =>
        intro a; simp only [dwListS1Cnt, List.length_cons]
        by_cases hx : x = htBase l ci - 2
        · simp only [hx, ↓reduceIte]; have := ih (ci + 1) (a + 1); omega
        · simp only [hx, ↓reduceIte]; have := ih (ci + 1) a; omega
    have h := hbound (htCnt0 l) ds1 (dwListS1Cnt l 0 ds0 0)
    rw [show ds1.length = htCnt1 l from dwUnpack_length _ _ _ _] at h; omega
  obtain ⟨w3, stW2, cycW2, hstW2Le, hcycW2Le, hstW2, hw3pc, hw3_5, _, _, _, _,
    hw3_15, hw3_16, hw3_17, _, hw3Dig, hw3Oth, hregsW2, hmemW2⟩ :=
    dw_word_iter hcode l 2 (htCnt0 l + htCnt1 l)
      (ds0.foldl (· + ·) 0 + ds1.foldl (· + ·) 0)
      (dwListS1Cnt l (htCnt0 l) ds1 (dwListS1Cnt l 0 ds0 0))
      (dwListS1Idx l (htCnt0 l) ds1 (dwListS1Idx l 0 ds0 0))
      hl (by decide) ans w2 hroW2 hhoutW2 (by simpa using hw2pc) hw2_5 hw2_6 hw2_11 hw2_12
      (by simpa using hw2_14) (by simpa using hw2_15) (by simpa using hw2_16) (by simpa using hw2_17) hw2_31
      (by simp; omega)
  -- Connect accumulated sum / s1cnt / s1idx / digits to `listToWotsDigits`
  set dsAll := unpackWotsWords l (ansWord ans 0).toNat (ansWord ans 1).toNat (ansWord ans 2).toNat with hdsAllDef
  have hdsAllEq : dsAll = ds0 ++ ds1 ++ ds2 := unpackWotsWords_eq_dwUnpack l hl _ _ _
  have hdsAllLen : dsAll.length = htL l := by
    rw [hdsAllEq, List.length_append, List.length_append, dwUnpack_length, dwUnpack_length, dwUnpack_length]; omega
  have hdsAllLt : ∀ j < htL l, dsAll.getD j 0 < htBase l j := by
    intro j hj
    rw [hdsAllEq]
    by_cases h0 : j < htCnt0 l
    · have h0' : j < (ds0 ++ ds1).length := by rw [List.length_append, dwUnpack_length]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h0',
          List.getElem?_append_left (by rw [dwUnpack_length]; exact h0)]
      simpa [List.getD_eq_getElem?_getD] using dwUnpack_lt l (htCnt0 l) 0 (ansWord ans 0).toNat j h0
    · by_cases h1 : j < htCnt0 l + htCnt1 l
      · have h0' : j < (ds0 ++ ds1).length := by rw [List.length_append, dwUnpack_length, dwUnpack_length]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h0',
            List.getElem?_append_right (by rw [dwUnpack_length]; omega), dwUnpack_length]
        simpa [List.getD_eq_getElem?_getD, show htCnt0 l + (j - htCnt0 l) = j by omega] using
          dwUnpack_lt l (htCnt1 l) (htCnt0 l) (ansWord ans 1).toNat (j - htCnt0 l) (by omega)
      · rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by rw [List.length_append, dwUnpack_length, dwUnpack_length]; omega),
            List.length_append, dwUnpack_length, dwUnpack_length]
        simpa [List.getD_eq_getElem?_getD, show htCnt0 l + htCnt1 l + (j - (htCnt0 l + htCnt1 l)) = j by omega] using
          dwUnpack_lt l (htCnt2 l) (htCnt0 l + htCnt1 l) (ansWord ans 2).toNat (j - (htCnt0 l + htCnt1 l)) (by omega)
  set d := listToWotsDigits l (ansWord ans 0).toNat (ansWord ans 1).toNat (ansWord ans 2).toNat with hdDef
  have hsumEq : ds0.foldl (· + ·) 0 + ds1.foldl (· + ·) 0 + ds2.foldl (· + ·) 0 = wotsSum l d := by
    have h1 := dwListSum_eq_wotsSum l dsAll hdsAllLen hdsAllLt
    change _ = wotsSum l (fun ci => ⟨dsAll.getD ci.val 0 % htBase l ci.val, Nat.mod_lt _ (htBase_pos l ci.val)⟩)
    rw [← h1, hdsAllEq, List.foldl_append, List.foldl_append,
      ← foldl_add_shift ds2, ← foldl_add_shift ds1]
  have hs1CntEq : dwListS1Cnt l (htCnt0 l + htCnt1 l) ds2 (dwListS1Cnt l (htCnt0 l) ds1 (dwListS1Cnt l 0 ds0 0)) =
      wotsStep1Count l d := by
    have h1 := dwListS1Cnt_eq l dsAll hdsAllLen hdsAllLt
    change _ = wotsStep1Count l (fun ci => ⟨dsAll.getD ci.val 0 % htBase l ci.val, Nat.mod_lt _ (htBase_pos l ci.val)⟩)
    rw [← h1, hdsAllEq, dwListS1Cnt_append, dwListS1Cnt_append, List.length_append,
        dwUnpack_length, dwUnpack_length, Nat.zero_add, Nat.zero_add]
  have hs1IdxEq : dwListS1Idx l (htCnt0 l + htCnt1 l) ds2 (dwListS1Idx l (htCnt0 l) ds1 (dwListS1Idx l 0 ds0 0)) =
      wotsStep1Idx l d := by
    have h1 := dwListS1Idx_eq l dsAll hdsAllLen hdsAllLt
    change _ = wotsStep1Idx l (fun ci => ⟨dsAll.getD ci.val 0 % htBase l ci.val, Nat.mod_lt _ (htBase_pos l ci.val)⟩)
    rw [← h1, hdsAllEq, dwListS1Idx_append, dwListS1Idx_append, List.length_append,
        dwUnpack_length, dwUnpack_length, Nat.zero_add, Nat.zero_add]
  have hw3DigAll : DigitsAt w3 l d := by
    intro ci
    have hval : (d ci).val = dsAll.getD ci.val 0 := Nat.mod_eq_of_lt (hdsAllLt ci.val ci.isLt)
    rw [hval, hdsAllEq]
    by_cases h0 : ci.val < htCnt0 l
    · have h0' : ci.val < (ds0 ++ ds1).length := by rw [List.length_append, dwUnpack_length]; omega
      have hgd : (ds0 ++ ds1 ++ ds2).getD ci.val 0 = ds0.getD ci.val 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h0',
            List.getElem?_append_left (by rw [dwUnpack_length]; exact h0), List.getD_eq_getElem?_getD]
      rw [hgd,
        hw3Oth _ (Or.inl (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_DIGITS]; omega)),
        hw2Oth _ (Or.inl (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_DIGITS]; omega))]
      simpa using hw1Dig ci.val h0
    · by_cases h1 : ci.val < htCnt0 l + htCnt1 l
      · have h0' : ci.val < (ds0 ++ ds1).length := by rw [List.length_append, dwUnpack_length, dwUnpack_length]; omega
        have hgd : (ds0 ++ ds1 ++ ds2).getD ci.val 0 = ds1.getD (ci.val - htCnt0 l) 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h0',
              List.getElem?_append_right (by rw [dwUnpack_length]; omega), dwUnpack_length, List.getD_eq_getElem?_getD]
        rw [hgd, hw3Oth _ (Or.inl (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_DIGITS]; omega))]
        simpa [show htCnt0 l + (ci.val - htCnt0 l) = ci.val by omega] using hw2Dig (ci.val - htCnt0 l) (by simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega)
      · have hgd : (ds0 ++ ds1 ++ ds2).getD ci.val 0 = ds2.getD (ci.val - (htCnt0 l + htCnt1 l)) 0 := by
          rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by rw [List.length_append, dwUnpack_length, dwUnpack_length]; omega),
              List.length_append, dwUnpack_length, dwUnpack_length, List.getD_eq_getElem?_getD]
        rw [hgd]
        have hciLt := ci.isLt
        simpa [show htCnt0 l + htCnt1 l + (ci.val - (htCnt0 l + htCnt1 l)) = ci.val by omega] using
          hw3Dig (ci.val - (htCnt0 l + htCnt1 l)) (by simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]; omega)
  have hregsW : RegsPreserved decodeWotsClob s w3 :=
    ((hregs4.trans hregsW0 (fun _ h => h) (fun _ h => h)).trans hregsW1 (fun _ h => h) (fun _ h => h)).trans
      hregsW2 (fun _ h => h) (fun _ h => h)
  have hmemW : MemEqOutside [(0x1300, 0x1320), (0x1360, 0x1368)] s w3 := fun a ha => by
    have ha0 : ∀ r ∈ [(0x1300, 0x1320)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := fun r hr => by
      simp at hr; subst hr; exact ha (0x1300, 0x1320) List.mem_cons_self
    exact (hmemW2 a ha0).trans ((hmemW1 a ha0).trans ((hmemW0 a ha0).trans (hmem4 a)))
  have hstW : Steps image s (26 + stW0 + stW1 + stW2) (26 + cycW0 + cycW1 + cycW2) w3 :=
    Steps.of_eq (((hstPre.trans hstW0).trans hstW1).trans hstW2) (by omega) (by omega)
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide] at hstW0Le hcycW0Le hstW1Le hcycW1Le hstW2Le hcycW2Le
  have hstWBound : 26 + stW0 + stW1 + stW2 ≤ 418 := by omega
  have hcycWBound : 26 + cycW0 + cycW1 + cycW2 ≤ 558 := by omega
  -- 7. Check `sum = htV l` (`lhu` at `50` + `dwChkSum` at `51`) and `s1_cnt ≤ 1` (`dwChkS1` at `52..54`)
  have hw3pc' : w3.pc = base + BitVec.ofNat 64 (4 * 50) := by simpa using hw3pc
  have hroW3 : RoDataAt w3 := fun i hi => by
    have hmem : w3.getMem (alignToDword (RODATA_BASE + BitVec.ofNat 64 i)) =
        s.getMem (alignToDword (RODATA_BASE + BitVec.ofNat 64 i)) :=
      hmemW _ (by
        intro r hr; rcases List.mem_cons.mp hr with rfl | h1
        · right; rw [alignToDword_toNat, roData_addr_toNat i hi]; simp [RODATA_LO]; omega
        · simp at h1; subst h1; right; rw [alignToDword_toNat, roData_addr_toNat i hi]; simp [RODATA_LO]; omega)
    simp only [MachineState.getByte, hmem]; exact hro i hi
  have hlhuAddr : w3.getReg .x5 + signExtend12 0x30#12 = RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + 0x30) := by
    rw [hw3_5, show signExtend12 0x30#12 = BitVec.ofNat 64 0x30 from rfl]
    exact htParamAddr_eq l hl 0x30 (by decide)
  have hlhu := Steps.of_lhu (rd := .x7) (rs1 := .x5) (off := 0x30#12)
    (by rw [CodeAt.fetch_at hcode 50 0x0302d383#32 dw_at50 w3 hw3pc']; rfl)
    (by
      rw [hlhuAddr]; apply accessValid_of_nat
      · rw [roData_addr_toNat _ (by unfold D_LAYERS RODATA_LEN at *; omega)]
        simp only [RODATA_LO, MEMORY_BYTES]; unfold D_LAYERS at hl; omega
      · rw [roData_addr_toNat _ (by unfold D_LAYERS RODATA_LEN at *; omega)]; simp only [RODATA_LO]; omega)
  set w4 := (w3.setReg .x7 ((w3.getHalfword (w3.getReg .x5 + signExtend12 0x30#12)).zeroExtend 64)).setPC (w3.pc + 4#64) with hw4
  have hw4pc : w4.pc = base + BitVec.ofNat 64 (4 * 51) := by change w3.pc + 4#64 = _; rw [hw3pc', BitVec.add_assoc]; rfl
  have hw4_7 : w4.getReg .x7 = BitVec.ofNat 64 (htV l) := by
    rw [hw4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hlhuAddr,
        roData_getHalfword hroW3 (400 + 64 * l + 0x30) (by omega) (by unfold D_LAYERS RODATA_LEN at *; omega),
        hrp.2.2.2.2.2.2.2.2.2.2.2.1]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]; omega
  have hw4_15 : w4.getReg .x15 = BitVec.ofNat 64 (wotsSum l d) := by
    rw [hw4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), ← hsumEq]
    simpa using hw3_15
  have hw4_16 : w4.getReg .x16 = BitVec.ofNat 64 (wotsStep1Count l d) := by
    rw [hw4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), ← hs1CntEq]
    simpa using hw3_16
  have hw4_17 : w4.getReg .x17 = BitVec.ofNat 64 (wotsStep1Idx l d) := by
    rw [hw4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), ← hs1IdxEq]
    simpa using hw3_17
  have hregsW4 : RegsPreserved decodeWotsClob s w4 := fun r hr => by
    have h7 : r ≠ .x7 := fun h => hr (by simp [decodeWotsClob, h])
    rw [hw4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h7.symm, hregsW r hr]
  have hmemW4 : MemEqOutside [(0x1300, 0x1320), (0x1360, 0x1368)] s w4 := fun a ha => by
    rw [hw4, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hmemW a ha
  have hsubSum : CodeAt image (base + BitVec.ofNat 64 (4 * 51)) dwChkSum := dw_sub hcode 51 1 (by decide)
  have hstSum := symRun_reloc dwSymSum dwIndepSum hsubSum w4 hw4pc trivial
  set w5 := dwSymSum.res.st.toState w4 (dwSymSum.res.pc.eval w4 + (base + BitVec.ofNat 64 (4 * 51) - 0x1000#64)) with hw5
  have hregsW5 : RegsPreserved decodeWotsClob s w5 := hregsW4.trans (SymState.regsPreserved dwPresSum w4 _) (fun _ h => h) (fun _ h => h)
  have hmemW5 : MemEqOutside [(0x1300, 0x1320), (0x1360, 0x1368)] s w5 := fun a ha => (SymState.memEq_of_nil dwNilSum w4 _ a).trans (hmemW4 a ha)
  have hsumLt : wotsSum l d < 2 ^ 64 := by
    rw [← hsumEq]
    have hds2Sum : ds2.foldl (· + ·) 0 ≤ 128 * htCnt2 l := by
      have hbound : ∀ (n ci x : Nat), (dwUnpack l n ci x).foldl (· + ·) 0 ≤ 128 * n := by
        intro n; induction n with
        | zero => intro _ _; simp [dwUnpack]
        | succ n ih =>
          intro ci x; rw [dwUnpack, List.foldl_cons, Nat.zero_add, foldl_add_shift]
          have h1 : x % htBase l ci < 128 := lt_trans (Nat.mod_lt x (htBase_pos l ci)) (htBase_lt_128 l ci hl)
          have h2 := ih (ci + 1) (x / htBase l ci); omega
      exact hbound (htCnt2 l) (htCnt0 l + htCnt1 l) (ansWord ans 2).toNat
    omega
  have hs1Lt : wotsStep1Count l d < 2 ^ 64 := by
    have : wotsStep1Count l d ≤ htL l := by
      unfold wotsStep1Count
      calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (htL l))).card := Finset.card_filter_le _ _
        _ = htL l := by simp
    omega
  have hstSum_eq : dwSymSum.res.steps = 1 ∧ dwSymSum.res.cycles = 1 := ⟨rfl, rfl⟩
  by_cases hsumOk : wotsSum l d = htV l
  swap
  · have hw5pc : w5.pc = base + BitVec.ofNat 64 (4 * 59) := by
      simp only [hw5, SymState.toState_pc, dwSymSum.res, E.eval, CmpOp.eval, hw4_15, hw4_7]
      have hne : (BitVec.ofNat 64 (wotsSum l d) != BitVec.ofNat 64 (htV l)) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro heq; apply hsumOk
        have := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt hsumLt, bv_ofNat_toNat_of_lt (by omega)] at this; exact this
      simp only [hne, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 51)) (BitVec.ofNat 64 (4 * 8))
    exact hfail w5 (26 + stW0 + stW1 + stW2 + 2) (26 + cycW0 + cycW1 + cycW2 + 2)
      (by omega) (by omega) (Steps.of_eq ((hstW.trans hlhu).trans hstSum) (by omega) (by omega))
      hw5pc hregsW5 hmemW5 (by unfold decodeHWots ValidWots; simp [hw3, hw0, hw1, hw2, ← hdDef, hsumOk])
  have hw5pc : w5.pc = base + BitVec.ofNat 64 (4 * 52) := by
    simp only [hw5, SymState.toState_pc, dwSymSum.res, E.eval, CmpOp.eval, hw4_15, hw4_7, hsumOk,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 51)) (BitVec.ofNat 64 (4 * 1))
  have hsubS1 : CodeAt image (base + BitVec.ofNat 64 (4 * 52)) dwChkS1 := dw_sub hcode 52 2 (by decide)
  have hstS1 := symRun_reloc dwSymS1 dwIndepS1 hsubS1 w5 hw5pc trivial
  have hstS1_eq : dwSymS1.res.steps = 2 ∧ dwSymS1.res.cycles = 2 := ⟨rfl, rfl⟩
  set w6 := dwSymS1.res.st.toState w5 (dwSymS1.res.pc.eval w5 + (base + BitVec.ofNat 64 (4 * 52) - 0x1000#64)) with hw6
  have hregsW6 : RegsPreserved decodeWotsClob s w6 := hregsW5.trans (SymState.regsPreserved dwPresS1 w5 _) (fun _ h => h) (fun _ h => h)
  have hmemW6 : MemEqOutside [(0x1300, 0x1320), (0x1360, 0x1368)] s w6 := fun a ha => (SymState.memEq_of_nil dwNilS1 w5 _ a).trans (hmemW5 a ha)
  have hw5_16 : w5.getReg .x16 = BitVec.ofNat 64 (wotsStep1Count l d) := by
    simp only [hw5, SymState.toState_getReg, dwSymSum.res, RegFile.get, E.eval, hw4_16]
  have hw5_17 : w5.getReg .x17 = BitVec.ofNat 64 (wotsStep1Idx l d) := by
    simp only [hw5, SymState.toState_getReg, dwSymSum.res, RegFile.get, E.eval, hw4_17]
  by_cases hs1Ok : wotsStep1Count l d ≤ 1
  swap
  · have hw6pc : w6.pc = base + BitVec.ofNat 64 (4 * 59) := by
      simp only [hw6, SymState.toState_pc, dwSymS1.res, E.eval, CmpOp.eval, hw5_16]
      have hlt : BitVec.ult 1#64 (BitVec.ofNat 64 (wotsStep1Count l d)) = true := by
        simp only [BitVec.ult, bv_ofNat_toNat_of_lt hs1Lt, show (1#64 : Word).toNat = 1 from rfl, decide_eq_true_eq]; omega
      simp only [hlt, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 52)) (BitVec.ofNat 64 (4 * 7))
    exact hfail w6 (26 + stW0 + stW1 + stW2 + 4) (26 + cycW0 + cycW1 + cycW2 + 4)
      (by omega) (by omega) (Steps.of_eq (((hstW.trans hlhu).trans hstSum).trans hstS1) (by omega) (by omega))
      hw6pc hregsW6 hmemW6 (by unfold decodeHWots ValidWots; simp [hw3, hw0, hw1, hw2, ← hdDef, hs1Ok])
  -- 8. Acceptance (`dwOk` at `[54..58)` + `ret` at `58`)
  have hw6pc : w6.pc = base + BitVec.ofNat 64 (4 * 54) := by
    simp only [hw6, SymState.toState_pc, dwSymS1.res, E.eval, CmpOp.eval, hw5_16]
    have hlt : BitVec.ult 1#64 (BitVec.ofNat 64 (wotsStep1Count l d)) = false := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt hs1Lt, show (1#64 : Word).toNat = 1 from rfl, decide_eq_false_iff_not]; omega
    simp only [hlt, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 52)) (BitVec.ofNat 64 (4 * 2))
  have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 54)) dwOk := dw_sub hcode 54 4 (by decide)
  have hstOk := symRun_reloc dwSymOk dwIndepOk hsubOk w6 hw6pc trivial
  have hstOk_eq : dwSymOk.res.steps = 4 ∧ dwSymOk.res.cycles = 4 := ⟨rfl, rfl⟩
  set w7 := dwSymOk.res.st.toState w6 (dwSymOk.res.pc.eval w6 + (base + BitVec.ofNat 64 (4 * 54) - 0x1000#64)) with hw7
  have hw7pc : w7.pc = base + BitVec.ofNat 64 (4 * 58) := by
    simp only [hw7, SymState.toState_pc, dwSymOk.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 54)) (BitVec.ofNat 64 (4 * 4))
  have hret := Steps.of_ret hcode 58 dw_at58 w7 hw7pc
  have hregsAll : RegsPreserved decodeWotsClob s w7 :=
    hregsW6.trans (SymState.regsPreserved dwPresOk w6 _) (fun _ h => h) (fun _ h => h)
  have hmemOk : MemEqOutside [(0x1300, 0x1320), (0x1360, 0x1368)] w6 w7 := SymState.memEqOutside w6 _ (by
    intro kv hkv addr had
    have hdisj := had (0x1360, 0x1368) (by simp)
    simp only [dwSymOk.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    simp only [Addr.eval]
    intro heq; have := congrArg BitVec.toNat heq; simp at this; omega)
  have hdecSome : decodeHWots l ans = some d := by
    unfold decodeHWots ValidWots; simp [hw3, hw0, hw1, hw2, ← hdDef, hsumOk, hs1Ok]
  refine ⟨w7.setPC (w7.getReg .x1 &&& ~~~1#64), 26 + stW0 + stW1 + stW2 + 9, 26 + cycW0 + cycW1 + cycW2 + 9,
    by omega, by omega,
    Steps.of_eq (((((hstW.trans hlhu).trans hstSum).trans hstS1).trans hstOk).trans hret) (by omega) (by omega),
    by change w7.getReg .x1 &&& ~~~1#64 = _; rw [hregsAll .x1 (by decide)],
    by rw [hdecSome]; simp [MachineState.getReg_setPC, hw7, dwSymOk.res, RegFile.get, E.eval],
    ?_,
    fun r hr => by rw [MachineState.getReg_setPC]; exact hregsAll r hr,
    fun a ha => by rw [MachineState.getMem_setPC]; exact (hmemOk a ha).trans (hmemW6 a ha)⟩
  intro d' hd'
  rw [hdecSome] at hd'; injection hd' with hdeq; subst hdeq
  refine ⟨?_, ?_⟩
  · intro ci
    rw [getByte_setPC]
    have hkeep : w7.getMem (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci.val)) =
        w3.getMem (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci.val)) := by
      have hdisj : ∀ r ∈ ([(0x1360, 0x1368)] : List (Nat × Nat)),
          (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci.val)).toNat < r.1 ∨
          r.2 ≤ (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci.val)).toNat := by
        intro r hr; simp at hr; subst hr; left
        rw [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_DIGITS]; omega
      have h76 : w7.getMem (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci.val)) =
          w6.getMem (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci.val)) :=
        SymState.memEqOutside (ranges := [(0x1360, 0x1368)]) w6 _ (by
          intro kv hkv addr had
          have h0 := had (0x1360, 0x1368) List.mem_cons_self
          simp only [dwSymOk.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl; simp only [Addr.eval]; intro heq
          have := congrArg BitVec.toNat heq; simp at this; omega) _ hdisj
      rw [h76, SymState.memEq_of_nil dwNilS1 w5 _, SymState.memEq_of_nil dwNilSum w4 _,
          hw4, MachineState.getMem_setPC, MachineState.getMem_setReg]
    simp only [MachineState.getByte, hkeep]
    exact hw3DigAll ci
  · rw [MachineState.getMem_setPC]
    simp only [hw7, SymState.toState_getMem, dwSymOk.res, memEval, Addr.eval, E.eval, ADDR_CTRS,
      show (0x1340#64 + 32#64 = 0x1360#64) from rfl, ite_true,
      hw6, SymState.toState_getReg, dwSymS1.res, RegFile.get, hw5_17]

end ShrincsGolfCandidate.Cubic3S.Machine.DecodeWots
