import ShrincsGolfCandidate.F5_2871.UnrankL

/-!
# n2850: the WOTS+C count tables as verify rodata (`DpData.lean`, tt)

Interface `strategy/shrincs/st1/n2850/dp_interface.md` (§1 layout, §3 data). The three count tables
`cnt w k x` (`k ≤ B`, `x ≤ V`) of L01 (43, 22, 508; layers 0 and 1), L2 (53, 21, 624) and L3 (69, 20, 834)
sit at `ADDR_DP = 0xFDB190` (= the verify `dataBase`). Each table is `w` guard dwords, then `B + 1` rows of `SW`
dwords (entries `0..V`, then zeros), as little-endian dwords; one zero pad dword ends the block (150,064 B).

`dpBytes` is a definition, not a literal. Its rows come from the sliding-window recursion `fRow`
(`fRow_eq : fRow w V k = (List.range (V + 1)).map (cnt w k)`, from `UnrankL.cnt_window`), so evaluating it is
cheap; the proofs never compute a table value. Lengths are proved by `simp` only. `getMem_dpBytes` reads one
entry back from `writeBytesAsWords ADDR_DP (dpBytes ++ R)`.
-/

namespace ShrincsGolfCandidate.F5_2871.DpData

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.UnrankL

/-! ## §1 Layout (layers 0 and 1 share the L01 table) -/

abbrev ADDR_DP : Word := 0xFDB190#64
abbrev ADDR_DP_END : Nat := 0xFFFBC0

theorem ADDR_DP_toNat : ADDR_DP.toNat = 0xFDB190 := rfl

def dpLo (l : Fin 4) : Nat := if l.val < 2 then 0xFDB190 else if l.val = 2 then 0xFE60E8 else 0xFF2890
def dpR  (l : Fin 4) : Nat := if l.val < 2 then 0xFDB2E8 else if l.val = 2 then 0xFE6290 else 0xFF2AB8
def dpST (l : Fin 4) : Nat := if l.val < 2 then 3712 else if l.val = 2 then 4224 else 4864
def dpHi (l : Fin 4) : Nat := if l.val < 2 then 0xFE5F70 else if l.val = 2 then 0xFF26B8 else 0xFFF930
/-- Address (as `Nat`) of row `k`, entry `x` of the layer-`l` table. -/
def dpEnt (l : Fin 4) (k x : Nat) : Nat := dpR l + dpST l * k + 8 * x

/-- Table parameters per layer: `w`, last row `B`, last entry `V`, row length `SW` (dwords), dword offset. -/
def dpW (l : Fin 4) : Nat := if l.val < 2 then 43 else if l.val = 2 then 53 else 69
def dpB (l : Fin 4) : Nat := if l.val < 2 then 11 else if l.val = 2 then 11 else 10
def dpV (l : Fin 4) : Nat := if l.val < 2 then 416 else if l.val = 2 then 468 else 526
def dpSW (l : Fin 4) : Nat := if l.val < 2 then 464 else if l.val = 2 then 528 else 608
def dpOff (l : Fin 4) : Nat := if l.val < 2 then 0 else if l.val = 2 then 5611 else 12000

theorem dpEnt_eq (l : Fin 4) (k x : Nat) :
    dpEnt l k x = ADDR_DP.toNat + 8 * (dpOff l + (dpW l + dpSW l * k + x)) := by
  unfold dpEnt
  rcases l with ⟨v, hv⟩
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [dpR, dpST, dpOff, dpW, dpSW, ADDR_DP] <;> simp <;> omega

/-! ## §3 Rows by sliding windows -/

/-- One sliding-window step: `a_s = a_{s-1} + x_s - lag_s`. -/
def slideRow : List Nat → List Nat → Nat → List Nat
  | [], _, _ => []
  | x :: xs, lag, acc => (acc + x - lag.headD 0) :: slideRow xs lag.tail (acc + x - lag.headD 0)

/-- Row `k` (entries `0..V`) of the count table `cnt w`. -/
def fRow (w V : Nat) : Nat → List Nat
  | 0 => 1 :: List.replicate V 0
  | k + 1 => let r := fRow w V k; slideRow r (List.replicate w 0 ++ r) 0

def specRow (w V k : Nat) : List Nat := (List.range (V + 1)).map (cnt w k)

theorem specRow_length (w V k : Nat) : (specRow w V k).length = V + 1 := by simp [specRow]

theorem slideRow_drop (w V k : Nat) (hw : 0 < w) :
    ∀ n s, s + n = V + 1 →
      slideRow ((specRow w V k).drop s) ((List.replicate w 0 ++ specRow w V k).drop s)
        (if s = 0 then 0 else cnt w (k + 1) (s - 1)) = (specRow w V (k + 1)).drop s := by
  intro n
  induction n with
  | zero =>
    intro s hs
    rw [List.drop_eq_nil_of_le (by rw [specRow_length]; omega),
      List.drop_eq_nil_of_le (as := specRow w V (k + 1)) (by rw [specRow_length]; omega)]
    rfl
  | succ n ih =>
    intro s hs
    have hsV : s < (specRow w V k).length := by rw [specRow_length]; omega
    have hsV' : s < (specRow w V (k + 1)).length := by rw [specRow_length]; omega
    have hsL : s < (List.replicate w 0 ++ specRow w V k).length := by
      rw [List.length_append, List.length_replicate, specRow_length]; omega
    rw [List.drop_eq_getElem_cons hsV, List.drop_eq_getElem_cons hsL, List.drop_eq_getElem_cons hsV']
    have hx : (specRow w V k)[s] = cnt w k s := by simp [specRow]
    have hy : (specRow w V (k + 1))[s] = cnt w (k + 1) s := by simp [specRow]
    have hlag : (List.replicate w 0 ++ specRow w V k)[s] = if w ≤ s then cnt w k (s - w) else 0 := by
      by_cases hws : w ≤ s
      · rw [List.getElem_append_right (by simp; omega), if_pos hws]; simp [specRow]
      · rw [List.getElem_append_left (by simp; omega), if_neg hws]; simp
    have hwin := cnt_window w k s hw
    have hval : (if s = 0 then 0 else cnt w (k + 1) (s - 1)) + cnt w k s -
        (if w ≤ s then cnt w k (s - w) else 0) = cnt w (k + 1) s := by
      by_cases h0 : s = 0
      · subst h0; simp only [Nat.lt_irrefl, ↓reduceIte] at hwin ⊢; split_ifs at hwin ⊢ <;> omega
      · simp only [h0, ↓reduceIte, show 0 < s by omega] at hwin ⊢; split_ifs at hwin ⊢ <;> omega
    simp only [slideRow, List.headD_cons, List.tail_cons, hx, hlag, hval, hy]
    congr 1
    have := ih (s + 1) (by omega)
    simpa using this

theorem fRow_eq (w V : Nat) (hw : 0 < w) : ∀ k, fRow w V k = specRow w V k := by
  intro k
  induction k with
  | zero =>
    apply List.ext_getElem
    · simp [fRow, specRow]
    · intro i h1 h2
      simp only [fRow, specRow, List.getElem_map, List.getElem_range]
      cases i with
      | zero => simp [cnt]
      | succ i => simp [cnt]
  | succ k ih =>
    simp only [fRow, ih]
    have := slideRow_drop w V k hw (V + 1) 0 (by omega)
    simpa using this

/-! ## §3 The data -/

def le8 (v : Word) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

/-- One table row: `SW` dwords, entry `x ≤ V` = `cnt w k x`, then zeros. -/
def rowWords (w V SW k : Nat) : List Word :=
  (fRow w V k).map (BitVec.ofNat 64) ++ List.replicate (SW - (V + 1)) 0#64

/-- One table: `w` guard zero dwords, then rows `0..B`. -/
def tabWords (w B V SW : Nat) : List Word :=
  List.replicate w 0#64 ++ (List.range (B + 1)).flatMap (rowWords w V SW)

def dpWords : List Word :=
  tabWords 43 11 416 464 ++ (tabWords 53 11 468 528 ++ (tabWords 69 10 526 608 ++ [0#64]))

/-- The 150,064 table bytes (verify data starts with them). -/
def dpBytes : List (BitVec 8) := dpWords.flatMap le8

/-! ## Lengths (`simp` only; never a `decide` over the list) -/

theorem le8_length (v : Word) : (le8 v).length = 8 := rfl

theorem fRow_length (w V k : Nat) (hw : 0 < w) : (fRow w V k).length = V + 1 := by
  rw [fRow_eq w V hw, specRow_length]

theorem flatMap_le8_length (L : List Word) : (L.flatMap le8).length = 8 * L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, List.length_append, ih, le8_length, List.length_cons]; ring

theorem flatMap_range_length {α : Type} (f : Nat → List α) (m : Nat) (hf : ∀ i, (f i).length = m) :
    ∀ n, ((List.range n).flatMap f).length = m * n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hf]; ring

theorem rowWords_length (w V SW k : Nat) (hw : 0 < w) (hSW : V + 1 ≤ SW) :
    (rowWords w V SW k).length = SW := by
  rw [rowWords, List.length_append, List.length_map, fRow_length w V k hw, List.length_replicate]; omega

theorem tabWords_length (w B V SW : Nat) (hw : 0 < w) (hSW : V + 1 ≤ SW) :
    (tabWords w B V SW).length = w + SW * (B + 1) := by
  rw [tabWords, List.length_append, List.length_replicate,
    flatMap_range_length _ SW (rowWords_length w V SW · hw hSW)]

theorem dpWords_length : dpWords.length = 18758 := by
  simp only [dpWords, List.length_append, tabWords_length _ _ _ _ (by decide : 0 < 43) (by decide : 416 + 1 ≤ 464),
    tabWords_length _ _ _ _ (by decide : 0 < 53) (by decide : 468 + 1 ≤ 528),
    tabWords_length _ _ _ _ (by decide : 0 < 69) (by decide : 526 + 1 ≤ 608), List.length_singleton]

theorem dpBytes_length : dpBytes.length = 150064 := by
  rw [dpBytes, flatMap_le8_length, dpWords_length]

/-- `dataBase` of an image whose data is `dpBytes ++ R` with `|R| = 1,088` (240 B gap + 848 B rodata). -/
theorem dataBase_dpBytes (code : List (BitVec 32)) (R : List (BitVec 8)) (hR : R.length = 1088) :
    Riscv.dataBase ⟨code, dpBytes ++ R⟩ = 0xFDB190 := by
  simp only [Riscv.dataBase, List.length_append, dpBytes_length, hR, MEMORY_BYTES]
  norm_num

theorem byteSize_dpBytes (code : List (BitVec 32)) (R : List (BitVec 8)) :
    Image.byteSize ⟨code, dpBytes ++ R⟩ = 4 * code.length + (150064 + R.length) := by
  simp only [Image.byteSize, List.length_append, dpBytes_length]

/-! ## Read-back -/

theorem bytesToWordLE_le8 (v : Word) : bytesToWordLE (le8 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [bytesToWordLE, le8, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [BitVec.shiftLeft_eq', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem getMem_wbw_ne (s : MachineState) (base : Word) (bs : List (BitVec 8)) (a : Word)
    (h : ∀ k, 8 * k < bs.length → a ≠ base + BitVec.ofNat 64 (8 * k)) :
    (s.writeBytesAsWords base bs).getMem a = s.getMem a := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]
      · exact MachineState.getMem_setMem_ne (by simpa using h 0 (by simp))
      · intro k hk; simp only [List.length_drop, List.length_cons] at hk
        have hne := h (k + 1) (by simp; omega)
        intro heq; apply hne; rw [heq, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have h8 : (8 : Word).toNat = 8 := rfl; rw [h8]; omega

theorem getMem_wbw (s : MachineState) (base : Word) (bs : List (BitVec 8))
    (hb : base.toNat + bs.length + 8 < 2 ^ 64) (k : Nat) (hk : 8 * k < bs.length) :
    (s.writeBytesAsWords base bs).getMem (base + BitVec.ofNat 64 (8 * k)) =
      bytesToWordLE ((bs.drop (8 * k)).take 8) := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base k with
  | h bs ih =>
    cases bs with
    | nil => simp at hk
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      cases k with
      | zero =>
        rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, getMem_wbw_ne]
        · simp
        · intro j hj heq
          have h1 := congrArg BitVec.toNat heq
          simp only [List.length_drop, List.length_cons] at hj hb
          rw [BitVec.add_assoc, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
            show (8 : Word).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega : 8 * j < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 + 8 * j < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega)] at h1; omega
      | succ k =>
        simp only [List.length_cons] at hb hk
        have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
        have hbase8 : (base + 8).toNat = base.toNat + 8 := by
          rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
        have haddr : base + BitVec.ofNat 64 (8 * (k + 1)) = (base + 8) + BitVec.ofNat 64 (8 * k) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            show (8 : Word).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega : 8 * (k + 1) < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 + 8 * k < 2 ^ 64)]; omega
        rw [haddr, ih _ hlen _ (base + 8) (by rw [hbase8]; simp only [List.length_drop, List.length_cons]; omega) k
          (by simp only [List.length_drop, List.length_cons]; omega)]
        rw [List.drop_drop, show 8 + 8 * k = 8 * (k + 1) by ring]

theorem flatMap_le8_chunk (R : List (BitVec 8)) :
    ∀ (L : List Word) (j : Nat) (v : Word), L[j]? = some v →
      ((L.flatMap le8 ++ R).drop (8 * j)).take 8 = le8 v := by
  intro L
  induction L with
  | nil => intro j v hj; simp at hj
  | cons a L ih =>
    intro j v hj
    cases j with
    | zero => simp at hj; subst hj; simp [le8]
    | succ j =>
      rw [List.flatMap_cons, List.append_assoc, show 8 * (j + 1) = 8 + 8 * j by ring, ← List.drop_drop]
      rw [show List.drop 8 (le8 a ++ (L.flatMap le8 ++ R)) = L.flatMap le8 ++ R from rfl]
      exact ih j v (by simpa using hj)

theorem flatMap_range_getElem? {α : Type} (f : Nat → List α) (m : Nat) (hf : ∀ i, (f i).length = m) :
    ∀ n k x, k < n → x < m → ((List.range n).flatMap f)[m * k + x]? = (f k)[x]? := by
  intro n
  induction n with
  | zero => intro k x hk; omega
  | succ n ih =>
    intro k x hk hx
    rw [List.range_succ, List.flatMap_append]
    have hlen : ((List.range n).flatMap f).length = m * n := flatMap_range_length f m hf n
    by_cases hkn : k < n
    · have h1 : m * k + x < m * n := by
        have : m * (k + 1) ≤ m * n := Nat.mul_le_mul_left m (by omega)
        rw [Nat.mul_succ] at this; omega
      rw [List.getElem?_append_left (by rw [hlen]; exact h1)]
      exact ih k x hkn hx
    · have hkn' : k = n := by omega
      subst hkn'
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen,
        show m * k + x - m * k = x by omega]
      simp

theorem rowWords_getElem? (w V SW k x : Nat) (hw : 0 < w) (hx : x ≤ V) :
    (rowWords w V SW k)[x]? = some (BitVec.ofNat 64 (cnt w k x)) := by
  rw [rowWords, List.getElem?_append_left (by rw [List.length_map, fRow_length w V k hw]; omega),
    List.getElem?_map, fRow_eq w V hw]
  simp [specRow, show x < V + 1 by omega]

theorem tabWords_getElem? (w B V SW k x : Nat) (hw : 0 < w) (hSW : V + 1 ≤ SW) (hk : k ≤ B) (hx : x ≤ V) :
    (tabWords w B V SW)[w + SW * k + x]? = some (BitVec.ofNat 64 (cnt w k x)) := by
  unfold tabWords
  rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega), List.length_replicate,
    show w + SW * k + x - w = SW * k + x by omega,
    flatMap_range_getElem? (rowWords w V SW) SW (rowWords_length w V SW · hw hSW) (B + 1) k x (by omega) (by omega)]
  exact rowWords_getElem? w V SW k x hw hx

theorem dpWords_getElem? (l : Fin 4) (k x : Nat) (hk : k ≤ dpB l) (hx : x ≤ dpV l) :
    dpWords[dpOff l + (dpW l + dpSW l * k + x)]? = some (BitVec.ofNat 64 (cnt (dpW l) k x)) := by
  have h1 := tabWords_length 43 11 416 464 (by decide) (by decide)
  have h2 := tabWords_length 53 11 468 528 (by decide) (by decide)
  have h3 := tabWords_length 69 10 526 608 (by decide) (by decide)
  unfold dpWords
  rcases l with ⟨v, hv⟩
  rcases (show v < 2 ∨ v = 2 ∨ v = 3 by omega) with h | rfl | rfl
  · simp only [dpOff, dpW, dpB, dpV, dpSW, h, ↓reduceIte] at hk hx ⊢
    rw [List.getElem?_append_left (by rw [h1]; omega), Nat.zero_add]
    exact tabWords_getElem? 43 11 416 464 k x (by decide) (by decide) hk hx
  · simp only [dpOff, dpW, dpB, dpV, dpSW, show ¬ (2 < 2) by decide, ↓reduceIte] at hk hx ⊢
    rw [List.getElem?_append_right (by rw [h1]; omega), h1,
      List.getElem?_append_left (by rw [h2]; omega),
      show 5611 + (53 + 528 * k + x) - (43 + 464 * (11 + 1)) = 53 + 528 * k + x by omega]
    exact tabWords_getElem? 53 11 468 528 k x (by decide) (by decide) hk hx
  · simp only [dpOff, dpW, dpB, dpV, dpSW, show ¬ (3 < 2) by decide, show ¬ ((3 : Nat) = 2) by decide,
      ↓reduceIte] at hk hx ⊢
    rw [List.getElem?_append_right (by rw [h1]; omega), h1,
      List.getElem?_append_right (by rw [h2]; omega), h2,
      List.getElem?_append_left (by rw [h3]; omega),
      show 12000 + (69 + 608 * k + x) - (43 + 464 * (11 + 1)) - (53 + 528 * (11 + 1)) = 69 + 608 * k + x by omega]
    exact tabWords_getElem? 69 10 526 608 k x (by decide) (by decide) hk hx

theorem dpIdx_lt (l : Fin 4) (k x : Nat) (hk : k ≤ dpB l) (hx : x ≤ dpV l) :
    dpOff l + (dpW l + dpSW l * k + x) < dpWords.length := by
  rw [dpWords_length]
  rcases l with ⟨v, hv⟩
  rcases (show v < 2 ∨ v = 2 ∨ v = 3 by omega) with h | rfl | rfl <;>
    simp_all only [dpOff, dpW, dpB, dpV, dpSW, ↓reduceIte] <;> simp at hk hx ⊢ <;> omega

/-- Entry `(k, x)` of layer `l`'s table, read back from data `dpBytes ++ R` loaded at `ADDR_DP`. -/
theorem getMem_dpBytes (s : MachineState) (R : List (BitVec 8)) (hR : R.length ≤ 2 ^ 24)
    (l : Fin 4) (k x : Nat) (hk : k ≤ dpB l) (hx : x ≤ dpV l) :
    (s.writeBytesAsWords ADDR_DP (dpBytes ++ R)).getMem (BitVec.ofNat 64 (dpEnt l k x)) =
      BitVec.ofNat 64 (cnt (dpW l) k x) := by
  have hi := dpIdx_lt l k x hk hx
  have hlenW := dpWords_length
  have hget := dpWords_getElem? l k x hk hx
  have hlen : (dpBytes ++ R).length = 150064 + R.length := by rw [List.length_append, dpBytes_length]
  rw [dpEnt_eq]
  generalize dpOff l + (dpW l + dpSW l * k + x) = j at hi hget ⊢
  have haddr : BitVec.ofNat 64 (ADDR_DP.toNat + 8 * j) = ADDR_DP + BitVec.ofNat 64 (8 * j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [haddr, getMem_wbw s ADDR_DP (dpBytes ++ R) (by rw [hlen, ADDR_DP_toNat]; omega) _
    (by rw [hlen]; omega)]
  rw [dpBytes, flatMap_le8_chunk R dpWords _ _ hget, bytesToWordLE_le8]

end ShrincsGolfCandidate.F5_2871.DpData
