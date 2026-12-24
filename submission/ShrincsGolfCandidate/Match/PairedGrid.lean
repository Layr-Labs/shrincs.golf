-- 2026-12-18, Kasimir. Clipped layer-zero marks and the paired signer.
-- Adapted from CosetNTT and Bind in Sikloon-btc PR 1008, 95b69c39d6fd
-- (PiHiker from matejbester PR 974, commit 92c84d219cf3).
import ShrincsGolfCandidate.Match.Bind2Ht
import ShrincsGolfCandidate.Match.RedPlantOver4
set_option debug.skipKernelTC true

/-! CosetNTT's HTWord is used only as a finite alphabet of size N_SKIP.
The permutation, equal-fibre and search lemmas are independent of its labels.
The actual digits, marked weights and exposed starts are obtained below from
the inverse of an equivalence with the paired signer's admitted ranks. -/
namespace ShrincsGolfCandidate.S2769.PairedGrid
open S2769.Scheme ShrincsGolf OracleComp OracleSpec S2795.Wire Finset S54F
open ShrincsGolfCandidate.S2769.Bind2 (pairedRow)
open ShrincsGolfCandidate.S2769.Red (judgeU judgeU_word decodeU testU)
open ShrincsGolfCandidate.S2769.CosetNTT hiding word_vec D start takes GoodIndex BadIndex indexEquiv refusedEquiv signerRank
  signerRank_good signerRank_bad signer_code signer_judge signerSearch signer_winner signer_selected
  lower certificate size_eq depth exposed wt wt_eq total_wt costly crowded tail
  selected_tail physical_tail known physical_overflow layer_overflow

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000
noncomputable section
attribute [local irreducible] HT0.accepted HT0.checked PairedVerify.choose0
variable {l : Fin 4}

def D (l : Fin 4) := PairedVerify.NewRow.count l
def start (a : Fin (D l) → Fin P) (x : Pos l) := S2795.Red.Gen.eval pt a x

def takes (l : Fin 4) (i : Fin (total l)) : Prop :=
  testU (skipOK l) l (PairedVerify.unrankWots l i) = true
instance (l : Fin 4) : DecidablePred (takes l) := by unfold takes; infer_instance

abbrev GoodIndex (l : Fin 4) := {i : Fin (total l) // takes l i}
abbrev BadIndex (l : Fin 4) := {i : Fin (total l) // ¬ takes l i}

theorem ranks_skip (l : Fin 4) :
    ((range (total l)).filter fun i => testU (skipOK l) l (PairedVerify.unrankWots l i) = true).card = good l := by
  by_cases z : l.val = 0
  · have h : l = 0 := Fin.ext z
    subst l
    rw [testU, if_pos (show (0 : Fin 4).val = 0 by rfl)]
    exact HT0.word_count
  simp only [testU,PairedVerify.unrankWots,if_neg z]
  exact Bud.ranks_skip l.isLt

def indexEquiv (l : Fin 4) : GoodIndex l ≃ HTWord l :=
  Fintype.equivOfCardEq (by
    unfold HTWord
    rw [Fintype.card_coe,good_eq,← ranks_skip]
    rw [← card_univ]
    refine card_bij (fun i _ => i.val.val) ?_ ?_ ?_
    · exact fun i _ => mem_filter.mpr ⟨mem_range.mpr i.val.isLt,i.property⟩
    · exact fun _ _ _ _ e => Subtype.ext (Fin.ext e)
    · intro i hi
      obtain ⟨hi,h⟩ := mem_filter.mp hi
      exact ⟨⟨⟨i,mem_range.mp hi⟩,h⟩,mem_univ _,rfl⟩)

def data (w : HTWord l) : List Nat := PairedVerify.unrankWots l ((indexEquiv l).symm w).val
def vec (w : HTWord l) : (pairedRow l).Vec := fun c => (data w).getD c 0

theorem data_pass (w : HTWord l) : testU (skipOK l) l (data w) = true :=
  ((indexEquiv l).symm w).property

theorem word_vec (w : (pairedRow l).Vec) :
    (fun i => (List.ofFn w).getD i 0) = (pairedRow l).vec w := by
  funext i
  by_cases hi : i < (pairedRow l).size
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn, Row.vec, dif_pos hi]
  · simp [Row.vec,hi,List.getD_eq_getElem?_getD]

theorem decode_ok (l : Fin 4) {i : Nat} (hi : i < total l) :
    PairedVerify.WotsOK l (PairedVerify.unrankWots l i) := by
  by_cases z : l.val = 0
  · have e : l = 0 := Fin.ext z
    subst l
    refine ⟨List.length_ofFn,?_⟩
    have hu := HT0.rank_valid i hi
    change (pairedRow 0).Valid (fun k => (List.ofFn (HT0.vec i)).getD k 0)
    exact (congrArg (pairedRow 0).Valid (word_vec (l := 0) (HT0.vec i))).mpr hu
  simp only [PairedVerify.unrankWots,PairedVerify.WotsOK,PairedVerify.row,if_neg z]
  exact Bud.unrankWots_ok l.isLt hi

theorem data_ok (w : HTWord l) : PairedVerify.WotsOK l (data w) :=
  decode_ok l ((indexEquiv l).symm w).val.isLt

theorem data_vec (w : HTWord l) : List.ofFn (vec w) = data w := by
  have h := (Bind2.word_iff_valid l _).mp (data_ok w)
  apply List.ext_getElem (List.length_ofFn.trans h.1.symm)
  intro j hj hk
  rw [List.getElem_ofFn]
  exact List.getD_eq_getElem _ _ hk

private theorem covered_zero (i : Nat) (hi : i < N_HTX 0)
    (h : HT0.accepted (HT0.digits i) = true) :
    (pairedRow 0).Covers (fun k => (HT0.digits i).getD k 0) :=
  (congrArg (pairedRow 0).Covers (word_vec (l := 0) (HT0.vec i))).mpr
    ((HT0.accepted_iff i hi).mp h).2

private theorem covers_rank (l : Fin 4) (i : Nat) (hi : i < total l)
    (h : testU (skipOK l) l (PairedVerify.unrankWots l i) = true) :
    (pairedRow l).Covers (fun k => (PairedVerify.unrankWots l i).getD k 0) := by
  by_cases z : l.val = 0
  · have e : l = 0 := Fin.ext z
    subst l
    rw [testU, if_pos (show (0 : Fin 4).val = 0 by rfl),
      PairedVerify.unrankWots, if_pos (show (0 : Fin 4).val = 0 by rfl)] at h
    rw [PairedVerify.unrankWots, if_pos (show (0 : Fin 4).val = 0 by rfl)]
    exact covered_zero i hi h
  rw [testU, if_neg z, PairedVerify.unrankWots, if_neg z] at h
  have hc : pairedRow l = package91 l := by fin_cases l <;> first | rfl | exact False.elim (z rfl)
  rw [hc,PairedVerify.unrankWots,if_neg z]
  exact (skipOK_iff l _).mp h

theorem vec_mem (w : HTWord l) : vec w ∈ (pairedRow l).goodWords := by
  rw [Row.mem_good,← word_vec, data_vec]
  exact ⟨((Bind2.word_iff_valid l _).mp (data_ok w)).2,
    covers_rank l _ ((indexEquiv l).symm w).val.isLt (data_pass w)⟩

theorem unrank_inj {l r r' : Nat} (hl : l < 4) (hr : r < N_HTX l) (hr' : r' < N_HTX l)
    (h : PairedVerify.unrankWots l r = PairedVerify.unrankWots l r') : r = r' := by
  by_cases z : l = 0
  · subst l; exact HT0.inj hr hr' h
  simp only [PairedVerify.unrankWots,if_neg z] at h
  exact Bud.unrankWots_inj hl hr hr' h

theorem vec_inj : Function.Injective (vec (l := l)) := by
  intro i j e
  have hd : data i = data j := by rw [← data_vec,← data_vec j,e]
  exact (indexEquiv l).symm.injective (Subtype.ext (Fin.ext
    (unrank_inj l.isLt ((indexEquiv l).symm i).val.isLt ((indexEquiv l).symm j).val.isLt hd)))

def lower (l : Fin 4) := tilt l ^ (D l - 1) * den ^ (leaves l * chains l - (D l - 1))

theorem certificate (l : Fin 4) :
    trees l * 2^168 * upper (pairedRow l) (tilt l) ^ leaves l ≤
      good l ^ leaves l * lower l := by
  fin_cases l <;> decide +kernel

theorem size_eq (l : Fin 4) : (pairedRow l).size = chains l := by fin_cases l <;> decide
def depth (w : HTWord l) (i : Nat) := (pairedRow l).start ((pairedRow l).vec (vec w)) i
def exposed (w : Sheet l) := univ.filter fun p : Pos l => depth (w p.1) p.2 = 0

def wt (w : HTWord l) := mark (pairedRow l) (tilt l) (vec w)
theorem wt_eq (w : HTWord l) :
    wt w = ∏ i : Fin (chains l), if depth w i = 0 then tilt l else den := by
  rw [← size_eq l]
  unfold wt mark
  apply prod_congr rfl
  intro i _
  simp [digit, depth, Row.start, Row.vec]

theorem total_wt (l : Fin 4) :
    ∑ w : Sheet l, ∏ i, wt (w i) ≤ upper (pairedRow l) (tilt l) ^ leaves l := by
  rw [← Fintype.prod_sum (κ := fun _ : Leaf l => HTWord l) (fun _ w => wt w)]
  have he : ∑ w : HTWord l, wt w ≤ upper (pairedRow l) (tilt l) := by

    let f := mark (pairedRow l) (tilt l)
    have hsub : univ.image (vec (l := l)) ⊆ (pairedRow l).goodWords := by
      intro v hv
      obtain ⟨w,_,rfl⟩ := mem_image.mp hv
      exact vec_mem w
    calc
      _ = ∑ v ∈ univ.image (vec (l := l)), f v := (sum_image vec_inj.injOn).symm
      _ ≤ ∑ v ∈ (pairedRow l).goodWords, f v := sum_le_sum_of_subset hsub
      _ ≤ _ := marked_le _ _ (by fin_cases l <;> decide)
  simpa [Leaf] using Nat.pow_le_pow_left he (leaves l)

private theorem weight_form (w : Sheet l) :
    ∏ i, wt (w i) = tilt l ^ (exposed w).card *
      den ^ (leaves l * chains l - (exposed w).card) := by
  let f (p : Pos l) := if depth (w p.1) p.2 = 0 then tilt l else den
  have h : ∏ i, wt (w i) = ∏ p : Pos l, f p := by
    rw [Fintype.prod_prod_type]; exact prod_congr rfl fun i _ => wt_eq _
  rw [h, ← prod_filter_mul_prod_filter_not univ (fun p : Pos l => depth (w p.1) p.2 = 0)]
  have a : ∏ p ∈ exposed w, f p = tilt l ^ (exposed w).card := by
    rw [← prod_const]
    apply prod_congr rfl; intro p hp; exact if_pos (mem_filter.mp hp).2
  unfold exposed at a
  rw [a]
  congr 1
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Pos l)))
    (fun p => depth (w p.1) p.2 = 0)
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hc
  unfold exposed
  rw [← hc, Nat.add_sub_cancel_left, ← prod_const]
  apply prod_congr rfl; intro p hp; exact if_neg (mem_filter.mp hp).2

theorem costly (w : Sheet l) (h : D l ≤ (exposed w).card) : lower l ≤ ∏ i, wt (w i) := by
  have hle : (exposed w).card ≤ leaves l * chains l := by
    simpa [Pos] using (card_le_univ (exposed w))
  have hd : den ≤ tilt l := by fin_cases l <;> decide
  rw [lower, weight_form]
  generalize ek : D l - 1 = k at *
  have hk : k ≤ (exposed w).card := by omega
  rw [show leaves l * chains l - k =
    ((exposed w).card - k) + (leaves l * chains l - (exposed w).card) by omega, pow_add, ← mul_assoc]
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)).trans (by rw [← pow_add, Nat.add_sub_of_le hk])

def crowded (l : Fin 4) := univ.filter fun w : Sheet l => D l ≤ (exposed w).card

/-- Cross-multiplied uniform-sheet bound, already including the union over trees. -/
theorem tail (l : Fin 4) :
    trees l * 2^168 * (crowded l).card ≤ Fintype.card (Sheet l) := by
  have pos : 0 < lower l := by
    have ht : 0 < tilt l := by fin_cases l <;> decide
    unfold lower den; positivity
  have card : Fintype.card (Sheet l) = good l ^ leaves l := by
    simp [Sheet,Leaf,HTWord,good_eq]
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [mul_assoc,card]
  refine le_trans (Nat.mul_le_mul_left _ ?_) (certificate l)
  rw [← smul_eq_mul, ← sum_const]
  exact (sum_le_sum (fun w hw => costly w (mem_filter.mp hw).2)).trans
    ((sum_le_sum_of_subset (subset_univ _)).trans (total_wt l))

theorem selected_tail (e : Engines l) (S : Finset (Draw l))
    (hs : ∀ a b, wins e a = wins e b → a ∈ S → b ∈ S) :
    trees l * 2^168 * (S.filter fun a => padded e a ∈ crowded l).card ≤ S.card := by
  classical
  obtain h|⟨a,_⟩ := S.eq_empty_or_nonempty
  · simp [h]
  let m := (S.filter fun b => padded e b = padded e a).card
  have count (U : Finset (Sheet l)) :
      (S.filter fun b => padded e b ∈ U).card = U.card * m := by
    rw [← sum_card_fiberwise_eq_card_filter, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun _ _ => equal_fibres e S hs _ _
  have full := count univ
  simp only [mem_univ,filter_true,card_univ] at full
  rw [count, full, ← mul_assoc]
  exact Nat.mul_le_mul_right m (tail l)

theorem physical_tail (t : Fin (2^64)) (h : Hash) (r : Rank l) (s : Leaf l → Search l) :
    trees l * 2^168 * (univ.filter fun z => complete t h r s z ∈ crowded l).card ≤
      Fintype.card (Raw l × Sheet l) := by
  have b := selected_tail (engines t h s) univ (fun _ _ _ _ => mem_univ _)
  let f := codeTables (decode r)
  rw [Fintype.card_congr f, ← card_univ]
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn f ?_ f.injective.injOn)) b
  intro z hz
  have hh : complete t h r s z = padded (engines t h s) (f z) := by
    funext i; rw [complete, actual_eq]; rfl
  exact mem_filter.mpr ⟨mem_univ _,hh ▸ (mem_filter.mp hz).2⟩

def known : List (Event l) → Finset (Pos l)
  | [] => ∅
  | (_,none) :: xs => known xs
  | (r,some (w,_)) :: xs =>
    (univ.filter fun p : Pos l => p.1 = r.leaf ∧ depth w p.2 = 0) ∪ known xs

private theorem covers (t : Fin (2^64)) (h : Hash) (r : Rank l) (s : Leaf l → Search l)
    (a : Raw l) (pad : Sheet l) (log : List (Event l)) (hc : Committed t h r s a log) :
    known log ⊆ exposed (complete t h r s (a,pad)) := by
  induction log with
  | nil => exact empty_subset _
  | cons x xs ih =>
    have sub := ih (fun q w v hv => hc q w v (List.mem_cons_of_mem _ hv))
    rcases x with ⟨q,_|⟨w,v⟩⟩
    · exact sub
    · rw [known]
      apply union_subset _ sub
      intro p hp
      obtain ⟨hi,hd⟩ := (mem_filter.mp hp).2
      have hw := hc q w v (List.mem_cons_self ..)
      exact mem_filter.mpr ⟨mem_univ _,by rw [hi,complete,hw]; exact hd⟩

/-- Eliminate padding entirely. Only the true per-leaf 256-bit answer tables
are sampled. The log may depend on the whole table, even on failed paths. -/
theorem physical_overflow (t : Fin (2^64)) (h : Hash) (r : Rank l) (s : Leaf l → Search l)
    (logs : Raw l → List (Event l)) (hc : ∀ a, Committed t h r s a (logs a)) :
    trees l * 2^168 * (univ.filter fun a => D l ≤ (known (logs a)).card).card ≤
    Fintype.card (Raw l) := by
  let bad := univ.filter fun a => D l ≤ (known (logs a)).card
  have sub : bad ×ˢ (univ : Finset (Sheet l)) ⊆
      univ.filter (fun z => complete t h r s z ∈ crowded l) := by
    rintro ⟨a,pad⟩ hz
    have hbad := (mem_filter.mp (mem_product.mp hz).1).2
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,
      hbad.trans (card_le_card (covers t h r s a pad _ (hc a)))⟩⟩
  have b := (Nat.mul_le_mul_left _ (card_le_card sub)).trans (physical_tail t h r s)
  rw [card_product,card_univ,Fintype.card_prod,← mul_assoc] at b
  have hg : 0 < good l := by fin_cases l <;> decide
  exact Nat.le_of_mul_le_mul_right b (by simp [Sheet,Leaf,HTWord,good_eq]; positivity)

variable {Ω Δ : Type} [Fintype Ω] [Fintype Δ]

def actualBad (g : TreeRead l Ω Δ) :=
  univ.filter fun z => D l ≤ (known (g.log z)).card

theorem read_bound (g : TreeRead l Ω Δ) :
    trees l * 2^168 * (actualBad g).card ≤ Fintype.card Ω := by
  rw [actualBad, card_filter, ← Equiv.sum_comp g.split.symm, Fintype.sum_prod_type, mul_sum,
    Fintype.card_congr g.split, Fintype.card_prod, ← card_univ (α := Δ),
    ← smul_eq_mul (univ : Finset Δ).card, ← sum_const]
  refine sum_le_sum fun d _ => ?_
  simpa only [card_filter] using physical_overflow g.tree (g.lower d) g.rank (g.jobs d)
    (fun a => g.log (g.split.symm (d,a))) (g.commit d)

/-- One union over trees, with no factor for the number of signatures, retries
or guesses. The splittings for separate trees need no mutual independence. -/
theorem layer_overflow [DecidableEq Ω] (g : Fin (trees l) → TreeRead l Ω Δ) :
    2^168 * (univ.biUnion fun i => actualBad (g i)).card ≤ Fintype.card Ω := by
  have ht : 0 < trees l := by fin_cases l <;> decide
  apply Nat.le_of_mul_le_mul_left _ ht
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [mul_sum]
  have h := sum_le_sum (s := univ) (fun i _ => read_bound (g i))
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using h

noncomputable def refusedEquiv (l : Fin 4) : BadIndex l ≃ Fin (total l - good l) :=
  Fintype.equivOfCardEq (by
    have h := Fintype.card_congr (Equiv.sumCompl (takes l))
    rw [Fintype.card_sum,Fintype.card_congr (indexEquiv l),Fintype.card_coe,good_eq,
      Fintype.card_fin] at h
    rw [Fintype.card_fin]
    exact (Nat.add_sub_cancel_left (good l) _).symm.trans (congrArg (· - good l) h))

noncomputable def signerRank (l : Fin 4) : Rank l :=
  ((Equiv.sumCompl (takes l)).symm.trans
    (Equiv.sumCongr (indexEquiv l) (refusedEquiv l))).trans (Equiv.sumComm _ _)

theorem signerRank_good (w : HTWord l) :
    PairedVerify.unrankWots l ((signerRank l).symm (.inr w)) = data w := by
  obtain ⟨i,rfl⟩ := (indexEquiv l).surjective w
  simp only [signerRank,Equiv.symm_trans_apply,Equiv.sumComm_symm,Equiv.sumComm_apply,
    Sum.swap_inr,Equiv.sumCongr_symm,Equiv.sumCongr_apply,Sum.map_inl,Equiv.symm_apply_apply,
    Equiv.symm_symm,Equiv.sumCompl_apply_inl]
  simp only [data,Equiv.symm_apply_apply]

theorem signerRank_bad (i : Fin (total l - good l)) :
    testU (skipOK l) l (PairedVerify.unrankWots l ((signerRank l).symm (.inl i))) = false := by
  exact Bool.eq_false_iff.mpr ((refusedEquiv l).symm i).property

private theorem decode_low (r : Rank l) (y : Code l) :
    hWotsX ((decode r).symm y) = (match y.2 with
    | .inl k => 124275 * (carry l * total l) + k.val
    | .inr (m,c,i) => (r.symm i).val + total l * c.val + (carry l * total l) * m.val) := by
  rw [Bud.hWotsX_eq]
  let bits : BitVec 256 ≃ Fin (2^112 * 2^144) :=
    (show BitVec 256 ≃ Fin (2^256) from ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩).trans
      (finCongr (by decide +kernel))
  change ((bits.trans finProdFinEquiv.symm) ((decode r).symm y)).2.val = _
  rw [decode]
  dsimp only
  rw [Equiv.symm_trans_apply,Equiv.apply_symm_apply]
  rcases y with ⟨u,k|⟨m,c,i⟩⟩ <;> rfl

private theorem target_code (r : Rank l) (cr : Fin (carry l)) (y : Code l) :
    decodeU l cr ((decode r).symm y) = (match y.2 with
      | .inl _ => none
      | .inr (_,c,i) => if c = cr then some (PairedVerify.unrankWots l (r.symm i)) else none) := by
  rw [Bind2.decodeU_eq, PairedVerify.decodeHWots,decode_low]
  simp only [K_HIT_144,← show carry l = htCarryT l from rfl,← show total l = N_HTX l from rfl]
  rcases y with ⟨u,k|⟨m,c,i⟩⟩
  · simp [Nat.mul_assoc]
  · dsimp only
    have hm := (finProdFinEquiv (m,finProdFinEquiv (c,r.symm i))).isLt
    rw [finProdFinEquiv_apply_val,finProdFinEquiv_apply_val,← Nat.mul_assoc 124275] at hm
    simp only [if_pos hm]
    have ht : 0 < total l := (Nat.zero_le _).trans_lt (r.symm i).isLt
    rw [show (r.symm i).val + total l * c.val + (carry l * total l) * m.val =
      (r.symm i).val + total l * (c.val + carry l * m.val) by ring]
    change (if (_ / total l % carry l) = cr.val then some (PairedVerify.unrankWots l (_ % total l)) else none) = _
    rw [Nat.add_mul_div_left _ _ ht,Nat.div_eq_of_lt (r.symm i).isLt,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt c.isLt,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (r.symm i).isLt]
    simp only [Fin.val_inj]

theorem signer_code (cr : Fin (carry l)) (u : BitVec 256) :
    let ds := decodeU l cr u
    let x := decode (signerRank l) u
    ds.any (testU (skipOK l) l) = (payload cr x).isSome ∧
    ds.any (fun v => !testU (skipOK l) l v) = skip cr x ∧
    ∀ w, payload cr x = some w → ds = some (data w) := by
  obtain ⟨y,rfl⟩ := (decode (signerRank l)).symm.surjective u
  dsimp only
  rw [target_code,Equiv.apply_symm_apply]
  rcases y with ⟨u,k|⟨m,c,i|w⟩⟩
  · simp [payload,skip]
  · by_cases h : c = cr <;> simp [h,payload,skip,signerRank_bad]
  · have hw := data_pass w
    by_cases h : c = cr <;> simp [h,payload,skip,signerRank_good,hw]

theorem signer_judge (cr : Fin (carry l)) :
    judgeU (skipOK l) l cr = judge (decode (signerRank l)) cr := by
  have eq : ∀ a b : Judge, a.ok = b.ok → a.bad = b.bad → a = b := by
    rintro ⟨_,_⟩ ⟨_,_⟩ h₁ h₂; cases h₁; cases h₂; rfl
  exact eq _ _ (funext fun u => (judgeU_word _ _ _ u).1.trans (signer_code cr u).1)
    (funext fun u => (judgeU_word _ _ _ u).2.trans (signer_code cr u).2.1)

/-- The signer tests the actual carry and skip rule, then rereads the first
winning pair. Every accepted answer decodes to the very list being opened. -/
def signerSearch (t : Fin (2^64)) (g : Hash) (s : Search l) (i : Leaf l) :=
  evalWithAnswerFn g (fullU (Scheme.upCtx s.c s.k l t i) (judgeU (skipOK l) l s.cr)
    (.join s.b s.n s.left s.right) s.k)

theorem signer_winner (t : Fin (2^64)) (h : Hash) (a : Raw l) (s : Search l) (i : Leaf l) :
    signerSearch t (install t h a) s i =
    winner (s.engine t i h) (coded (decode (signerRank l)) a i) := by
  rw [signerSearch,signer_judge]
  exact congrArg Prod.fst (actual_eq t h (signerRank l) s i a)

theorem signer_selected (t : Fin (2^64)) (h : Hash) (a : Raw l) (s : Search l) (i : Leaf l)
    (p : Pair) (ok : signerSearch t (install t h a) s i = some p) :
    ∃ w, selected (s.engine t i h) (coded (decode (signerRank l)) a i) = some w ∧
      decodeU l s.cr (install t h a (wireHWots l t i 0 p.1.val p.2.val)) =
        some (data w) := by
  rw [signer_winner] at ok
  have good := accepted (s.engine t i h) (coded (decode (signerRank l)) a i) _ _ _ p ok
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp good
  refine ⟨w,by rw [selected,ok]; exact hw,?_⟩
  erw [read t h a i (key p)]
  exact (signer_code s.cr (a i (key p))).2.2 w hw

end
end ShrincsGolfCandidate.S2769.PairedGrid
