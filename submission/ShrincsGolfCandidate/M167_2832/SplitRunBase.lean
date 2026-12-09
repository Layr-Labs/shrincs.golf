import ShrincsGolfCandidate.M167_2832.SplitFast
import ShrincsGolfCandidate.M167_2832.SplitData
import ShrincsGolfCandidate.M167_2832.PairDPKernel

/-! # Heavy-path split: constants, second-moment tables and the terminal state (`SplitRunBase.lean`) -/

namespace ShrincsGolfCandidate.M167_2832.SplitRunBase

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.PairDPKernel (k2Entry)
open ShrincsGolfCandidate.M167_2832.PairDPLocalData (tvL1_256 tvL2_256)
open ShrincsGolfCandidate.M167_2832.PairDPKernel (listGet listGetN)
open ShrincsGolfCandidate.M167_2832.SplitDefs
open ShrincsGolfCandidate.M167_2832.SplitPath
open ShrincsGolfCandidate.M167_2832.SplitPack
open ShrincsGolfCandidate.M167_2832.SplitDP
open ShrincsGolfCandidate.M167_2832.SplitFast
open ShrincsGolfCandidate.M167_2832.SplitData

set_option exponentiation.threshold 3000
set_option maxRecDepth 100000

noncomputable def eF (s : ℕ) : ℕ := nth 0 eL s

private def eBound : ℕ :=
  51634552414946050691942836693871335229428451747356554378045051148199458655758213845889074050162761334945166901955722033096056471757684407900430989239844918063277455894731127404795822927088450581432965968713270613984033827558062406053320703487837191772594174235387207625702896022036923361251759898476920879464051385365911136355289742236819093459781241586243835361748584109452399798914062756497456896534800506323790967073010887280792105431354126042363936377964578747872523203730461639414413698139737718147136347843541897797604935120313578705860458175004360290519136921350159317632682851154209029324797584972893661190386090155496160398403782833997530599061954351686268192854615017434208955109968147446620702060039661388396015922683669123434139953654524069575923700701368692637143238429092687801547570266408275501121536

private theorem eBound_eq : eBound = (KAP * 2 ^ 32) ^ 48 := by decide +kernel

private noncomputable def eChk (l : List ℕ) : ℕ → Bool := List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
  (fun x _ ih s => and (and (Nat.ble eBound (Nat.mul (Nat.pow x 48) (Nat.pow 2 s)))
    (or (Nat.ble s 1170) (Nat.ble x (Nat.pow 2 32)))) (ih (Nat.succ s))) l

private theorem eChk_spec : ∀ (l : List ℕ) (s : ℕ), eChk l s = true → ∀ i < l.length,
    eBound ≤ nth 0 l i ^ 48 * 2 ^ (s + i) ∧ (1171 ≤ s + i → nth 0 l i ≤ 2 ^ 32)
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | x :: l, s, h, i, hi => by
    have h' : ((Nat.ble eBound (Nat.mul (Nat.pow x 48) (Nat.pow 2 s)) &&
      (Nat.ble s 1170 || Nat.ble x (Nat.pow 2 32))) && eChk l (Nat.succ s)) = true := h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    cases i with
    | zero => exact ⟨h1, fun h4 => h2.resolve_left (by omega)⟩
    | succ i =>
      have := eChk_spec l (s + 1) h3 i (by simpa using hi)
      rw [show s + (i + 1) = s + 1 + i by ring]; exact this

theorem eF_ok : EOK eF := fun s hs => by
  have h := eChk_spec eL 0 (by decide +kernel) s (by rw [show eL.length = 1699 by decide +kernel]; exact hs)
  rw [zero_add, eBound_eq] at h; exact h

theorem map_eL {α : Type} (G : ℕ → α) : (List.range 1699).map (fun s => G (eF s)) = mp G eL := by
  rw [mp_eq]
  refine List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range]; decide +kernel) fun i h1 h2 => ?_
  rw [List.length_map] at h2
  rw [List.getElem_map, List.getElem_map, List.getElem_range, eF, nth_eq]
  simp [List.getD, List.getElem?_eq_getElem h2]

theorem map_drop : (List.range 528).map (fun j => eF (1171 + j)) = eL.drop 1171 := by
  refine List.ext_getElem (by rw [List.length_map, List.length_range]; decide +kernel) fun i h1 h2 => ?_
  have h3 : 1171 + i < eL.length := by rw [List.length_drop] at h2; omega
  rw [List.getElem_map, List.getElem_range, List.getElem_drop, eF, nth_eq]
  simp [List.getD, List.getElem?_eq_getElem h3]

theorem cst_ok (q : ℕ) : COK eF q (cst q) where
  sh := rfl
  rn := by unfold cst; dsimp only; rw [mp_eq, packL_map]; rfl
  ms := by unfold cst; dsimp only; rw [mp_eq, packL_map]; rfl
  lw := rfl
  lo := rfl
  ex := by unfold cst; dsimp only; rw [← map_drop, packL_map]
  rx := by unfold cst; dsimp only; rw [mp_eq, packL_map]; rfl
  mx := by unfold cst; dsimp only; rw [mp_eq, packL_map]; rfl

section Table
open PairDPLocalData PairDPKernel

/-! `splitRowsQOpt` and `buildK2Opt` are copies from `PairDPTableCert0.lean`, so that this file does not need the old tables. -/

def splitRowsQOpt : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | r + 1, xs => xs.take (Q_PAIR + 1) :: splitRowsQOpt r (xs.drop (Q_PAIR + 1))

/-- The table `k2Entry is0`, all loads up to `Q_PAIR`. -/
def buildK2Opt (is0 : Bool) : List (List (List Nat)) :=
  let locRows := splitRowsQOpt 28 (if is0 then loc2Arr0.toList else loc2ArrM.toList)
  (List.range (Q_PAIR + 1)).map fun z =>
    let b16z := listGet [] b16ExactTbl z
    let p16z := listGetN pow16Tbl z
    (List.range (min z MCAP + 1)).map fun m =>
      if MCAP ≤ m then b16z
      else
        let zm := z - m
        let chm := listGet [] choose17Tbl m
        let chzm := listGet [] choose17Tbl zm
        (List.range (z + 1)).map fun j =>
          let lo := j - zm
          let hi := min m j
          let p15 := listGetN pow15Tbl (z - j)
          let s := (List.range' lo (hi + 1 - lo)).foldl (fun acc v =>
            let o := m - v
            let u := zm - (j - v)
            let lrow := listGet [] locRows (glCellIdx v o)
            acc + listGetN chm v * listGetN chzm (j - v) * p15 * listGetN lrow u) 0
          min (listGetN b16z j) (OccDP.cdiv s p16z)

end Table

theorem k2M_chk : (k2M == (buildK2Opt false).take 23) = true := by decide +kernel
theorem k20_chk : (k20 == (buildK2Opt true).take 23) = true := by decide +kernel

/-! ### Entries of `buildK2Opt`

Copies of private lemmas of the old `PairDPFastReplay.lean`. -/

section Copied
open PairDPLocalData PairDPKernel

private theorem listGet_map_range {α : Type} (d : α) (n : Nat) (f : Nat → α) {i : Nat} (hi : i < n) :
    listGet d ((List.range n).map f) i = f i := by
  have hgen : ∀ (l : List Nat) (j : Nat) (hj : j < l.length),
      listGet d (l.map f) j = f (l[j]'hj) := by
    intro l; induction l with
    | nil => intro j hj; simp at hj
    | cons a as ih => intro j hj; cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  rw [hgen (List.range n) i (by simpa using hi)]; simp

private theorem listGetN_map_range (n : Nat) (f : Nat → Nat) {i : Nat} (hi : i < n) :
    listGetN ((List.range n).map f) i = f i := by
  have hgen : ∀ (l : List Nat) (j : Nat) (hj : j < l.length),
      listGetN (l.map f) j = f (l[j]'hj) := by
    intro l; induction l with
    | nil => intro j hj; simp at hj
    | cons a as ih => intro j hj; cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  rw [hgen (List.range n) i (by simpa using hi)]; simp

private theorem listGetN_take (n u : Nat) (xs : List Nat) (hu : u < n) :
    listGetN (xs.take n) u = listGetN xs u := by
  induction n generalizing xs u with
  | zero => omega
  | succ n ih => cases xs with
    | nil => rfl
    | cons a as => cases u with | zero => rfl | succ u' => exact ih u' as (Nat.lt_of_succ_lt_succ hu)

private theorem listGetN_drop (n u : Nat) (xs : List Nat) :
    listGetN (xs.drop n) u = listGetN xs (n + u) := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih => cases xs with
    | nil => simp [listGetN]
    | cons a as =>
      simp only [List.drop_succ_cons, ih as]
      rw [show n + 1 + u = (n + u) + 1 by omega]; rfl

private theorem foldl_add_range' (lo len : Nat) (f : Nat → Nat) :
    ∀ init, (List.range' lo len).foldl (fun acc v => acc + f v) init =
      init + ∑ v ∈ Finset.Ico lo (lo + len), f v := by
  induction len generalizing lo with
  | zero => intro init; simp [List.range']
  | succ len ih =>
    intro init
    rw [List.range'_succ, List.foldl_cons, ih (lo + 1) (init + f lo)]
    have hico : Finset.Ico lo (lo + (len + 1)) = insert lo (Finset.Ico (lo + 1) (lo + 1 + len)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp)]
    omega

private theorem choose17Tbl_get {n k : Nat} (hn : n ≤ Q_PAIR) (hk : k ≤ n) :
    listGetN (listGet [] choose17Tbl n) k = n.choose k :=
  (by decide +kernel : ∀ n < Q_PAIR + 1, ∀ k < n + 1, listGetN (listGet [] choose17Tbl n) k = n.choose k)
    n (Nat.lt_succ_of_le hn) k (Nat.lt_succ_of_le hk)

private theorem pow15Tbl_get {k : Nat} (hk : k ≤ Q_PAIR) : listGetN pow15Tbl k = 15 ^ k :=
  (by decide +kernel : ∀ k < Q_PAIR + 1, listGetN pow15Tbl k = 15 ^ k) k (Nat.lt_succ_of_le hk)

private theorem pow16Tbl_get {k : Nat} (hk : k ≤ Q_PAIR) : listGetN pow16Tbl k = 16 ^ k :=
  (by decide +kernel : ∀ k < Q_PAIR + 1, listGetN pow16Tbl k = 16 ^ k) k (Nat.lt_succ_of_le hk)

private theorem b16ExactTbl_get {n k : Nat} (hn : n ≤ Q_PAIR) (hk : k ≤ n) :
    listGetN (listGet [] b16ExactTbl n) k = b16Exact n k := by
  unfold b16ExactTbl b16Exact
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega), listGetN_map_range (n + 1) _ (by omega),
      choose17Tbl_get hn hk, pow15Tbl_get (by omega)]
  unfold pow2ShiftTbl
  rw [listGetN_map_range (Q_PAIR + 1) _ (by omega)]

private theorem glCellIdx_lt_28 {v o : Nat} (hvo : v + o ≤ 6) : glCellIdx v o < 28 := by
  unfold glCellIdx
  have hv : v ≤ 6 := by omega
  have ho : o ≤ 6 := by omega
  interval_cases v <;> omega

private theorem listGetN_splitRowsQOpt (r k u : Nat) (xs : List Nat) (hk : k < r) (hu : u ≤ Q_PAIR) :
    listGetN (listGet [] (splitRowsQOpt r xs) k) u = listGetN xs (k * (Q_PAIR + 1) + u) := by
  induction r generalizing k xs with
  | zero => omega
  | succ r ih =>
    cases k with
    | zero =>
      simp only [splitRowsQOpt, listGet, Nat.zero_mul, Nat.zero_add]
      exact listGetN_take (Q_PAIR + 1) u xs (by omega)
    | succ k' =>
      simp only [splitRowsQOpt, listGet]
      rw [ih k' (xs.drop (Q_PAIR + 1)) (Nat.lt_of_succ_lt_succ hk), listGetN_drop]
      congr 1; ring

private theorem listGetN_toList_eq_getD (arr : Array Nat) (i : Nat) :
    listGetN arr.toList i = arr.getD i 0 := by
  have hgen : ∀ (l : List Nat) (j : Nat), listGetN l j = l.getD j 0 := by
    intro l; induction l with
    | nil => intro j; cases j <;> rfl
    | cons a as ih => intro j; cases j with | zero => rfl | succ j' => exact ih j'
  rw [hgen, Array.getD, List.getD_eq_getElem?_getD]
  by_cases hi : i < arr.size
  · have hlt : i < arr.toList.length := by simpa using hi
    rw [dif_pos hi, List.getElem?_eq_getElem hlt]; rfl
  · have hge : arr.toList.length ≤ i := by simpa using Nat.le_of_not_lt hi
    rw [dif_neg hi, List.getElem?_eq_none hge]; rfl

private theorem buildK2Opt_get (is0 : Bool) {z m j : Nat} (hz : z ≤ Q_PAIR) (hm : m ≤ min z MCAP) (hj : j ≤ z) :
    listGetN (listGet [] (listGet [] (buildK2Opt is0) z) m) j = k2Entry is0 z m j := by
  unfold buildK2Opt k2Entry
  rw [listGet_map_range [] (Q_PAIR + 1) _ (by omega),
      listGet_map_range [] (min z MCAP + 1) _ (by omega)]
  dsimp only
  by_cases hmc : MCAP ≤ m
  · rw [if_pos hmc, if_pos hmc]; exact b16ExactTbl_get hz hj
  · rw [if_neg hmc, if_neg hmc]
    rw [listGetN_map_range (z + 1) _ (by omega), b16ExactTbl_get hz hj, pow16Tbl_get hz]
    congr 2
    rw [foldl_add_range', Nat.zero_add]
    have hico : Finset.Ico (j - (z - m)) (j - (z - m) + (min m j + 1 - (j - (z - m)))) =
        Finset.Icc (j - (z - m)) (min m j) := by
      ext v; simp only [Finset.mem_Ico, Finset.mem_Icc, le_min_iff]; omega
    rw [hico]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [Finset.mem_Icc, le_min_iff] at hv
    have hm6 : m ≤ 6 := by unfold MCAP at hmc; omega
    have hmz : m ≤ z := hm.trans (min_le_left _ _)
    rw [choose17Tbl_get (by omega) hv.2.1, choose17Tbl_get (by omega) (by omega), pow15Tbl_get (by omega)]
    congr 1
    have hvo : v + (m - v) ≤ 6 := by omega
    have hu : (z - m) - (j - v) ≤ Q_PAIR := by omega
    rw [listGetN_splitRowsQOpt 28 _ _ _ (glCellIdx_lt_28 hvo) hu]
    unfold loc2GL256
    cases is0
    · simp only [Bool.false_eq_true, ↓reduceIte, hvo, hu, and_self, listGetN_toList_eq_getD]
    · simp only [↓reduceIte, hvo, hu, and_self, listGetN_toList_eq_getD]

end Copied

theorem k2_tok (is0 : Bool) {q : ℕ} (hq : q ≤ 22) : TOK q ((buildK2Opt is0).take 23) (k2Entry is0) := by
  intro z hz m hm hmz
  have hg := fun j (hj : j ≤ z) => buildK2Opt_get is0 (z := z) (m := m) (j := j)
    (by simp only [PairDPLocalData.Q_PAIR]; omega) (le_min hmz hm) hj
  have ht : nth [] ((buildK2Opt is0).take 23) z = nth [] (buildK2Opt is0) z := by
    rw [nth_eq, nth_eq]; simp [List.getD, show z < 23 by omega]
  have hl : ∀ {α : Type} (d : α) (l : List α) (n : ℕ), listGet d l n = nth d l n := by
    intro α d l
    induction l with
    | nil => intro n; rfl
    | cons a l ih => intro n; cases n with
      | zero => rfl
      | succ n => exact ih n
  have hN : ∀ (l : List ℕ) (n : ℕ), listGetN l n = nth 0 l n := by
    intro l
    induction l with
    | nil => intro n; rfl
    | cons a l ih => intro n; cases n with
      | zero => rfl
      | succ n => exact ih n
  rw [ht]
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, nth [] (nth [] (buildK2Opt is0) z) m = (List.range (z + 1)).map G := by
    unfold buildK2Opt
    rw [nth_map [] _ (by simp only [PairDPLocalData.Q_PAIR]; omega)]
    rw [nth_map [] _ (Nat.lt_succ_of_le (le_min hmz hm))]
    by_cases hc : PairDPLocalData.MCAP ≤ m
    · rw [if_pos hc, hl]
      unfold PairDPKernel.b16ExactTbl
      rw [nth_map [] _ (by simp only [PairDPLocalData.Q_PAIR]; omega)]
      exact ⟨_, rfl⟩
    · rw [if_neg hc]; exact ⟨_, rfl⟩
  rw [hG]
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  rw [← hg j (by omega), hl, hl, hG, hN, nth_map 0 G hj']

theorem k2M_tok {q : ℕ} (hq : q ≤ 22) : TOK q k2M (k2Entry false) := by
  rw [beq_iff_eq.mp k2M_chk]; exact k2_tok false hq
theorem k20_tok {q : ℕ} (hq : q ≤ 22) : TOK q k20 (k2Entry true) := by
  rw [beq_iff_eq.mp k20_chk]; exact k2_tok true hq

/-- Terminal state. -/
noncomputable def iX (q : ℕ) : List (List ℕ) :=
  List.replicate (Nat.succ q) (mp (fun m => force (cd (tvL1_256 m) 96) fun a => force (tvL2_256 m) fun b =>
    packL (mp (fun x => force (cd (Nat.mul x b) 128) fun c => cond (Nat.ble a c) a c) eL)) (List.range 8))
noncomputable def iD (q : ℕ) : List (List ℕ) := List.replicate (Nat.succ q) (mp tD (List.range 8))

theorem tv_le : ∀ m < 8, tvL1_256 m ≤ 2 ^ 256 ∧ tvL2_256 m ≤ 2 ^ 256 := by decide +kernel

theorem init_ok (q : ℕ) : RunOK q (GS 0) (iX q) (iD q) := by
  have h := term_ok (I := Fin q) eF_ok
  refine ⟨⟨fun _ m s => if m < 8 then tV eF m s else 0, fun _ m => if m < 8 then tD m else 0, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro p t y s hy hs hys
    dsimp only; rw [if_pos (by omega)]; exact h.slot p t y s hy hs hys
  · intro p t y hy
    rw [if_pos (by omega)]; exact h.price p t y hy
  · intro n m s; dsimp only; split_ifs with hm
    · exact (min_le_left _ _).trans (cd_le ((tv_le m hm).1.trans_eq (by rw [← pow_add])))
    · exact Nat.zero_le _
  · intro n m; dsimp only; split_ifs with hm
    · exact cd_le ((tv_le m hm).2.trans_eq (by rw [← pow_add]))
    · exact Nat.zero_le _
  · unfold iX mat
    rw [List.map_const', List.length_range]
    refine congrArg _ ?_
    rw [mp_eq]
    refine List.map_congr_left fun m hm => ?_
    rw [force_eq, force_eq, ← map_eL, packL_map]
    simp only [force_eq, cond_ble]
    exact pack_congr fun s _ => (if_pos (List.mem_range.mp hm)).symm
  · unfold iD mat
    rw [List.map_const', List.length_range]
    refine congrArg _ ?_
    rw [mp_eq]
    exact List.map_congr_left fun m hm => (if_pos (List.mem_range.mp hm)).symm

theorem bin_eq (q : ℕ) : bin q = (List.range (q + 1)).map fun n => q.choose n * 15 ^ (q - n) := mp_eq _ _

end ShrincsGolfCandidate.M167_2832.SplitRunBase
