import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcSR2Core

/-!
# `Cubic3S` Upward-Closure `E_sr2` Case A (`e = 0, 1` Extra Rows, `UcSR2A1.lean`)

Proves `uc_sr2_a0_bound` (`≤ pSrA * wcSrA0`) and `uc_sr2_a1_bound` (`≤ pSrA * fExt1A * wcSrA1`),
and exports `SR2A1` / `extendA1` for `UcSR2A2`.

No `sorry`, no `admit`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge

open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalTerm
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DirectBridge
open ShrincsGolfCandidate.Lib.VarDecomp
open OracleComp OracleComp.EvalDist
open scoped ENNReal BigOperators

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-! ### 1. Case A Events (`E_sr2_A`, `E_sr2_A0..A3`) & Base-A Surjectivity -/

def E_sr2_A (P : List HMsgBody) : Prop :=
  (∀ r : Fin R_MID, (closedBlocksAt P r).card ≤ 2) ∧
  ∃ rStar : Fin R_MID, 1 ≤ rStar.val ∧ (closedBlocksAt P rStar).card = 2 ∧
    (∀ r' : Fin R_MID, r' ≠ rStar → (closedBlocksAt P r').card ≤ 1) ∧
    (∀ hr1 : rStar.val + 1 < R_MID, closedBlocksAt P ⟨rStar.val + 1, hr1⟩ = ∅)

def E_sr2_A0 (P : List HMsgBody) : Prop :=
  E_sr2_A P ∧ (closedRows P).card = 1

def E_sr2_A1 (P : List HMsgBody) : Prop :=
  E_sr2_A P ∧ (closedRows P).card = 2

def E_sr2_A2 (P : List HMsgBody) : Prop :=
  E_sr2_A P ∧ (closedRows P).card = 3

def E_sr2_A3 (P : List HMsgBody) : Prop :=
  E_sr2_A P ∧ 4 ≤ (closedRows P).card

theorem baseAList_hasTop_false {q : Nat} {b : SR2Base q} (hb : b ∈ baseAList q) :
    b.hasTop = false := by
  unfold baseAList at hb
  simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hb
  rcases hb with ⟨_, _, _, _, _, _, rfl⟩
  rfl

theorem baseAList_Wstar_surj {q : Nat} {b : SR2Base q} (hb : b ∈ baseAList q) :
    ∀ i ∈ b.Wstar, ∃ a : Fin b.mTot, b.bs.r a = b.rStar ∧ b.bs.wi a = i := by
  unfold baseAList at hb
  simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hb
  rcases hb with ⟨r, _, B, _, w, _, rfl⟩
  intro i hi
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
  exact ⟨a, rfl, rfl⟩

/-! ### 2. Subcase `E_sr2_A0` (`0` Extra Closed Rows → `pSrA * wcSrA0`) -/

theorem uc_sr2_a0_bound (q : Nat) (hq : q ≤ 84) :
    expectedValue (sampleList bodyDist q) (fun P => ind (E_sr2_A0 P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal ((pSrA_q q * wcSrA0_q q : ℚ) : ℝ) := by
  classical
  let toWE : SR2Base q → WeightedExtra q := fun b =>
    { m := b.mTot, bs := b.bs, E := ∅, vals := Fin.elim0 ∘ fun x => absurd x.2 (Finset.notMem_empty _),
      hE_disj := Finset.disjoint_empty_left _ }
  let L0 := (baseAList q).attach
  let L : List (WeightedExtra q) := L0.map fun x => toWE x.1
  let ntFn : WeightedExtra q → Nat := fun w =>
    if h : ∃ x ∈ L0, toWE x.1 = w then (sr2Pack1 h.choose.1.rStar).1 else 0
  let segsFn : WeightedExtra q → List GridSeg := fun w =>
    if h : ∃ x ∈ L0, toWE x.1 = w then (sr2Pack1 h.choose.1.rStar).2 else []
  -- Cleaner: index directly via `L0` without inverting `toWE`!
  -- Build a `WeightedExtra`-equivalent via `L` by attaching `rStar`? Even simpler: `avg_body_bars_extra_segs_le` directly!
  let indB : SR2Base q → (Fin 17 → Fin 8) → (Unit → Fin 4) → (Fin 16 → Fin 40) → (Unit → Fin 60) →
      (Fin 17 × Fin q → Fin 8) → (Fin q → Fin 4) → (Fin 16 → Fin q → Fin 40) → (Fin q → Fin 60) → ℚ :=
    fun b td tx tmr ttr g px pmr ptr =>
      let pv := sr2Pack1_valid b.rStar b.hrStar
      if b.bs.hit g ∧
         topSliceOk (sr2Pack1 b.rStar).1 pv.hnt
           (fun j => td ⟨j.val, by have := pv.hnt; omega⟩) (fun j => tmr ⟨j.val, by have := pv.hnt; omega⟩)
           (fun j i => g (⟨j.val, by have := pv.hnt; omega⟩, i)) (fun j => pmr ⟨j.val, by have := pv.hnt; omega⟩) ∧
         (∀ seg ∈ (sr2Pack1 b.rStar).2, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
      then (1 : ℚ) else 0
  refine ev_ind_cfun_le_avg_grid E_sr2_A0
    (fun td tx tmr ttr g px pmr ptr =>
      ∃ b ∈ baseAList q,
        let pv := sr2Pack1_valid b.rStar b.hrStar
        b.bs.hit g ∧
        topSliceOk (sr2Pack1 b.rStar).1 pv.hnt
          (fun j => td ⟨j.val, by have := pv.hnt; omega⟩) (fun j => tmr ⟨j.val, by have := pv.hnt; omega⟩)
          (fun j i => g (⟨j.val, by have := pv.hnt; omega⟩, i)) (fun j => pmr ⟨j.val, by have := pv.hnt; omega⟩) ∧
        (∀ seg ∈ (sr2Pack1 b.rStar).2, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr))
    (pSrA_q q * wcSrA0_q q) ?_ ?_
  · rintro pf tg ⟨⟨_, rStar, hrStar, hcard2, _, huncl⟩, hrows1⟩ hcov
    obtain ⟨b, hb_mem, hb_r, hb_B, hb_hit, _⟩ := exists_baseA_of_row pf rStar hrStar hcard2 huncl
    have hrS_in : rStar ∈ closedRows (List.ofFn pf) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega)⟩
    have hrows_eq : closedRows (List.ofFn pf) = {rStar} :=
      (Finset.eq_singleton_iff_unique_mem.mpr ⟨hrS_in, fun r' hr' => by
        by_contra hne
        have h2 : 2 ≤ (closedRows (List.ofFn pf)).card := by
          calc 2 = ({rStar, r'} : Finset (Fin R_MID)).card := (Finset.card_pair (Ne.symm hne)).symm
            _ ≤ (closedRows (List.ofFn pf)).card := Finset.card_le_card (by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl; exact hrS_in; exact hr')
        omega⟩)
    have hall : ∀ r' : Fin R_MID, (closedBlocksAt (List.ofFn pf) r').Nonempty → r' = b.rStar := fun r' hr' => by
      have hm : r' ∈ closedRows (List.ofFn pf) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩
      rw [hrows_eq, Finset.mem_singleton] at hm; exact hm.trans hb_r.symm
    have pv := sr2Pack1_valid b.rStar b.hrStar
    refine ⟨b, hb_mem, hb_hit, ?_, ?_⟩
    · by_cases h0 : (sr2Pack1 b.rStar).1 = 0
      · exact (show ∀ (nt : Nat) (h : nt ≤ 15) f1 f2 f3 f4, nt = 0 → topSliceOk nt h f1 f2 f3 f4 from by rintro _ _ _ _ _ _ rfl; trivial) _ pv.hnt _ _ _ _ h0
      · exact bodyCoveredGT_imp_topSliceOk pf tg (sr2Pack1 b.rStar).1 pv.hnt hcov fun r' blk _ hle hcl => by
          have heq := hall r' ⟨blk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩⟩
          have hv := congrArg Fin.val heq
          have := pv.htop_rows h0 b.rStar.val (Finset.mem_singleton_self _)
          omega
    · intro seg hsm
      refine bodyCoveredGT_imp_segSliceGridOk pf tg seg (pv.hseg_leaf_eq seg hsm) hcov fun s hs hs1 blk h1 h2 hcl => ?_
      have heq := hall ⟨s + 1, hs1⟩ ⟨blk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩⟩
      have hv := congrArg Fin.val heq; dsimp at hv
      rcases pv.hseg_rows seg hsm b.rStar.val (Finset.mem_singleton_self _) with h | h <;> omega
  · -- List union bound over `baseAList q` using `avg_body_bars_segs_le`!
    have hpt : ∀ td tx tmr ttr g px pmr ptr,
        (if ∃ b ∈ baseAList q,
           let pv := sr2Pack1_valid b.rStar b.hrStar
           b.bs.hit g ∧
           topSliceOk (sr2Pack1 b.rStar).1 pv.hnt
             (fun j => td ⟨j.val, by have := pv.hnt; omega⟩) (fun j => tmr ⟨j.val, by have := pv.hnt; omega⟩)
             (fun j i => g (⟨j.val, by have := pv.hnt; omega⟩, i)) (fun j => pmr ⟨j.val, by have := pv.hnt; omega⟩) ∧
           (∀ seg ∈ (sr2Pack1 b.rStar).2, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
         then (1 : ℚ) else 0) ≤
        ((baseAList q).map fun b => indB b td tx tmr ttr g px pmr ptr).sum := by
      intro td tx tmr ttr g px pmr ptr
      split_ifs with hex
      · obtain ⟨b, hb, h1, h2, h3⟩ := hex
        have hval : indB b td tx tmr ttr g px pmr ptr = 1 := if_pos ⟨h1, h2, h3⟩
        rw [← hval]
        exact List.single_le_sum (fun x hx => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; dsimp only [indB]; split_ifs <;> norm_num)
          _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
      · exact List.sum_nonneg fun x hx => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; dsimp [indB]; split_ifs <;> norm_num
    have hsum : ∀ (xs : List (SR2Base q)), (∀ b ∈ xs, b ∈ baseAList q) →
        avgPi (Fin 17) (Fin 8) (fun td => avgPi Unit (Fin 4) (fun tx => avgPi (Fin 16) (Fin 40) (fun tmr =>
          avgPi Unit (Fin 60) (fun ttr => avgPi (Fin 17 × Fin q) (Fin 8) (fun g => avgPi (Fin q) (Fin 4) (fun px =>
            avgPi (Fin 16) (Fin q → Fin 40) (fun pmr => avgPi (Fin q) (Fin 60) (fun ptr =>
              (xs.map fun b => indB b td tx tmr ttr g px pmr ptr).sum)))))))) ≤
        (xs.map SR2Base.wt).sum * wcSrA0_q q := by
      intro xs hsub
      induction xs with
      | nil => simp [avgPi]
      | cons b tl ih =>
        have hb := hsub b (List.mem_cons_self ..)
        have hht : b.hasTop = false := baseAList_hasTop_false hb
        have pv := sr2Pack1_valid b.rStar b.hrStar
        simp only [List.map_cons, List.sum_cons, add_mul]
        simp_rw [avgPi_add]
        refine add_le_add ?_ (ih fun u hu => hsub u (List.mem_cons_of_mem _ hu))
        have hbr : ∀ a : Fin b.mTot, b.bs.r a = b.rStar ∧ b.bs.blk a ∈ b.bStar := fun a => by
          rcases b.hrow_mem a with h | ⟨hT, _, _⟩
          · exact h
          · rw [hht] at hT; simp at hT
        have hok : ∀ seg ∈ (sr2Pack1 b.rStar).2, seg.okForBars b.bs.r b.bs.blk := fun seg hsm => by
          have ⟨hiso, hmB, hn1B, hn2B⟩ := pv.hseg_params seg hsm
          refine seg.okForBars_of_total_blocks hiso b.bs.r b.bs.hr b.bs.blk
            (fun a => by rw [(hbr a).1]; exact pv.hseg_rows seg hsm b.rStar.val (Finset.mem_singleton_self _))
            (fun t => by
              rw [hn2B]
              calc (barBlocksAt b.bs.r b.bs.blk t).card ≤ b.bStar.card := Finset.card_le_card fun blk hblk => by
                    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hblk; exact (hbr a).2
                _ = 2 := b.hbStar)
            ?_
          rw [hmB, hn1B]
          calc (Finset.univ.image fun a : Fin b.mTot => ((b.bs.r a).val, b.bs.blk a)).card
              ≤ (b.bStar.image fun blk => (b.rStar.val, blk)).card := Finset.card_le_card fun x hx => by
                  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
                  exact Finset.mem_image.mpr ⟨b.bs.blk a, (hbr a).2, Prod.ext (by rw [(hbr a).1]) rfl⟩
            _ ≤ b.bStar.card := Finset.card_image_le
            _ = 2 := b.hbStar
        have hone := avg_body_bars_segs_le b.bs.r b.bs.hr b.bs.wi b.bs.blk b.bs.lf b.bs.hdisj b.bs.hleaf_inj (sr2Pack1 b.rStar).1 pv.hnt
          (fun hne a => by rw [(hbr a).1]; exact pv.htop_rows hne b.rStar.val (Finset.mem_singleton_self _))
          (sr2Pack1 b.rStar).2 pv.htop_segs pv.hseg_disj pv.hseg_leaf hok
        refine hone.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (sr2Pack1_bound q b.rStar b.hrStar) b.wt_nonneg
    exact (avgPi_mono fun td => avgPi_mono fun tx => avgPi_mono fun tmr => avgPi_mono fun ttr =>
      avgPi_mono fun g => avgPi_mono fun px => avgPi_mono fun pmr => avgPi_mono fun ptr =>
        hpt td tx tmr ttr g px pmr ptr).trans
      ((hsum (baseAList q) fun _ h => h).trans (mul_le_mul_of_nonneg_right (sum_baseAList_wt_le hq) (wcSrA0_q_nonneg q)))

/-! ### 3. `SR2A1`: Single Extra Closed Row `r1` (`extendA1`, `sum ≤ fExt1A`) -/

structure SR2A1 (q : Nat) where
  base : SR2Base q
  hbase_A : base.hasTop = false
  r1 : Fin R_MID
  hr1 : 1 ≤ r1.val
  hr1_ne : r1 ≠ base.rStar
  hr1_ne1 : r1.val ≠ base.rStar.val + 1
  b1 : Fin 64
  W1 : Finset (Fin q)
  hW1_ge : 6 ≤ W1.card
  hW1_disj_near : r1.val + 2 = base.rStar.val ∨ r1.val + 1 = base.rStar.val ∨ base.rStar.val + 2 = r1.val →
    Disjoint W1 base.Wstar
  mTot : Nat
  bs : BarSpec q mTot
  hrow_mem : ∀ a : Fin mTot,
    (bs.r a = base.rStar ∧ bs.blk a ∈ base.bStar) ∨ (bs.r a = r1 ∧ bs.blk a = b1)
  hWstar_bars : ∀ a : Fin mTot, bs.r a = base.rStar → bs.wi a ∈ base.Wstar
  hW1_bars : ∀ a : Fin mTot, bs.r a = r1 → bs.wi a ∈ W1

def SR2A1.wt {q : Nat} (s : SR2A1 q) : ℚ := ((512 : ℚ) ^ s.mTot)⁻¹

theorem SR2A1.wt_nonneg {q : Nat} (s : SR2A1 q) : 0 ≤ s.wt := by unfold SR2A1.wt; positivity

/-- Build all 1-step extensions of a Case-A base `b` by an extra closed row `r1 ∉ {rStar, rStar + 1}`. -/
noncomputable def extendA1 {q : Nat} (b : SR2Base q) (hA : b.hasTop = false) : List (SR2A1 q) := by
  classical
  have hbr : ∀ a : Fin b.mTot, b.bs.r a = b.rStar ∧ b.bs.blk a ∈ b.bStar := fun a => by
    rcases b.hrow_mem a with h | ⟨hT, _, _⟩
    · exact h
    · rw [hA] at hT; simp at hT
  -- Branch 1: Far (`r1 + 3 ≤ rStar ∨ rStar + 3 ≤ r1`), `8` witnesses in `Fin q`!
  let farRows := (rowsPos.filter fun r : Fin R_MID => r.val + 3 ≤ b.rStar.val ∨ b.rStar.val + 3 ≤ r.val).toList
  let brFar : List (SR2A1 q) :=
    farRows.attach.flatMap fun ⟨r1, hrM⟩ =>
      let hf := Finset.mem_filter.mp (Finset.mem_toList.mp hrM)
      have hr1 : 1 ≤ r1.val := (Finset.mem_filter.mp hf.1).2
      have hsep : r1.val + 3 ≤ b.rStar.val ∨ b.rStar.val + 3 ≤ r1.val := hf.2
      (Finset.univ : Finset (Fin 64)).toList.flatMap fun b1 =>
        (Finset.univ : Finset (Fin 8 ↪ Fin q)).toList.map fun w1 =>
          let eL : Fin 8 ↪ Fin 64 × Fin 8 := ⟨fun j => (b1, j), fun _ _ h => (Prod.mk.inj h).2⟩
          let bNew := BarSpec.singleRow r1 hr1 eL w1
          let bs := b.bs.append bNew
            (fun a _ => Or.inr (by rw [(hbr a).1]; exact hsep.symm))
            (fun a _ hreq _ => by rw [(hbr a).1] at hreq; have hv := congrArg Fin.val hreq; dsimp [bNew, BarSpec.singleRow] at hv; omega)
          { base := b, hbase_A := hA, r1 := r1, hr1 := hr1
            hr1_ne := fun h => by have := congrArg Fin.val h; omega
            hr1_ne1 := by omega
            b1 := b1, W1 := Finset.univ.image w1
            hW1_ge := by rw [Finset.card_image_of_injective _ w1.injective, Finset.card_univ, Fintype.card_fin]; omega
            hW1_disj_near := fun h => by omega
            mTot := b.mTot + 8, bs := bs
            hrow_mem := Fin.addCases
              (fun a1 => Or.inl (by simpa only [bs, BarSpec.append, Fin.append_left] using hbr a1))
              (fun a2 => Or.inr (by simp only [bs, bNew, BarSpec.append, BarSpec.singleRow, Fin.append_right]; exact ⟨trivial, rfl⟩))
            hWstar_bars := Fin.addCases
              (fun a1 hra => by
                simp only [bs, BarSpec.append, Fin.append_left] at hra ⊢
                exact b.hWstar_bars a1 hra)
              (fun a2 hra => by
                simp only [bs, bNew, BarSpec.append, BarSpec.singleRow, Fin.append_right] at hra
                exfalso; have hv := congrArg Fin.val hra; omega)
            hW1_bars := Fin.addCases
              (fun a1 hra => by
                simp only [bs, BarSpec.append, Fin.append_left] at hra
                exfalso; rw [(hbr a1).1] at hra; have hv := congrArg Fin.val hra; omega)
              (fun a2 _ => by
                simp only [bs, bNew, BarSpec.append, BarSpec.singleRow, Fin.append_right]
                exact Finset.mem_image.mpr ⟨a2, Finset.mem_univ _, rfl⟩) }
  -- Branch 2: Near (`r1 ∈ {rStar - 2, rStar - 1, rStar + 2}`), `L6 ∈ powersetCard 6`, `w1 : Fin 6 ↪ univ \ Wstar`!
  let nearRows := (rowsPos.filter fun r : Fin R_MID =>
    r.val + 2 = b.rStar.val ∨ r.val + 1 = b.rStar.val ∨ b.rStar.val + 2 = r.val).toList
  let L6s := (Finset.powersetCard 6 (Finset.univ : Finset (Fin 8))).toList
  let brNear : List (SR2A1 q) :=
    nearRows.attach.flatMap fun ⟨r1, hrM⟩ =>
      let hf := Finset.mem_filter.mp (Finset.mem_toList.mp hrM)
      have hr1 : 1 ≤ r1.val := (Finset.mem_filter.mp hf.1).2
      have hnear : r1.val + 2 = b.rStar.val ∨ r1.val + 1 = b.rStar.val ∨ b.rStar.val + 2 = r1.val := hf.2
      (Finset.univ : Finset (Fin 64)).toList.flatMap fun b1 =>
        L6s.attach.flatMap fun ⟨L6, hLM⟩ =>
          have hL6 : L6.card = 6 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hLM)).2
          (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)))).toList.map fun w1 =>
            let eL : Fin 6 ↪ Fin 64 × Fin 8 :=
              ⟨fun j => (b1, (finsetEmb L6) (Fin.cast hL6.symm j)), fun _ _ h =>
                Fin.cast_injective _ ((finsetEmb L6).injective (Prod.mk.inj h).2)⟩
            let w1' : Fin 6 ↪ Fin q := w1.trans (Function.Embedding.subtype _)
            have hw1_not : ∀ j : Fin 6, w1' j ∉ b.Wstar := fun j => (Finset.mem_sdiff.mp (w1 j).2).2
            let bNew := BarSpec.singleRow r1 hr1 eL w1'
            let bs := b.bs.append bNew
              (fun a j => Or.inl (fun heq => by dsimp only [bNew, BarSpec.singleRow] at heq; exact hw1_not j (heq ▸ b.hWstar_bars a (hbr a).1)))
              (fun a _ hreq _ => by rw [(hbr a).1] at hreq; have hv := congrArg Fin.val hreq; dsimp [bNew, BarSpec.singleRow] at hv; omega)
            { base := b, hbase_A := hA, r1 := r1, hr1 := hr1
              hr1_ne := fun h => by have := congrArg Fin.val h; omega
              hr1_ne1 := by omega
              b1 := b1, W1 := Finset.univ.image w1'
              hW1_ge := by rw [Finset.card_image_of_injective _ w1'.injective, Finset.card_univ, Fintype.card_fin]
              hW1_disj_near := fun _ => Finset.disjoint_left.mpr fun i hi => by
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact hw1_not j
              mTot := b.mTot + 6, bs := bs
              hrow_mem := Fin.addCases
                (fun a1 => Or.inl (by simpa only [bs, BarSpec.append, Fin.append_left] using hbr a1))
                (fun a2 => Or.inr (by simp only [bs, bNew, BarSpec.append, BarSpec.singleRow, Fin.append_right]; exact ⟨trivial, rfl⟩))
              hWstar_bars := Fin.addCases
                (fun a1 hra => by
                  simp only [bs, BarSpec.append, Fin.append_left] at hra ⊢
                  exact b.hWstar_bars a1 hra)
                (fun a2 hra => by
                  simp only [bs, bNew, BarSpec.append, BarSpec.singleRow, Fin.append_right] at hra
                  exfalso; have hv := congrArg Fin.val hra; omega)
              hW1_bars := Fin.addCases
                (fun a1 hra => by
                  simp only [bs, BarSpec.append, Fin.append_left] at hra
                  exfalso; rw [(hbr a1).1] at hra; have hv := congrArg Fin.val hra; omega)
                (fun a2 _ => by
                  simp only [bs, bNew, BarSpec.append, BarSpec.singleRow, Fin.append_right]
                  exact Finset.mem_image.mpr ⟨a2, Finset.mem_univ _, rfl⟩) }
  exact brFar ++ brNear

/-- Weight bound for `extendA1 b`: `≤ b.wt * fExt1A_q q` (and keeps exact `farRows.card`!). -/
theorem sum_extendA1_wt_le {q : Nat} (hq : q ≤ 84) (b : SR2Base q) (hA : b.hasTop = false) :
    ((extendA1 b hA).map SR2A1.wt).sum ≤ b.wt * fExt1A_q q := by
  classical
  have hW16 : b.Wstar.card = 16 := b.hWstar_card.1 hA
  unfold extendA1
  simp only [List.map_append, List.sum_append]
  rw [fExt1A_q_eq hq, mul_add]
  refine add_le_add ?_ ?_
  · -- Far branch: `≤ b.wt * (15 * 64 * exactFallPow q 8 9)`
    have hfar_card : (rowsPos.filter fun r : Fin R_MID => r.val + 3 ≤ b.rStar.val ∨ b.rStar.val + 3 ≤ r.val).card ≤ 15 :=
      (Finset.card_filter_le _ _).trans (le_of_eq card_rowsPos)
    simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def, SR2A1.wt]
    rw [list_map_const_sum _ (b.wt * (((64 : Nat) : ℚ) * ((∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 8)⁻¹))) _ (fun _ _ => by
      rw [list_map_const_sum _ (b.wt * ((∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 8)⁻¹)) _ (fun _ _ => by
        rw [list_map_const_sum _ ((512 : ℚ) ^ (b.mTot + 8))⁻¹ _ (fun _ _ => rfl), Finset.length_toList, Finset.card_univ,
          card_embedding_fin_any, Fintype.card_fin, SR2Base.wt, pow_add, mul_inv]
        push_cast; ring), Finset.length_toList, Finset.card_univ, Fintype.card_fin]
      push_cast; ring), List.length_attach, Finset.length_toList]
    have hfp := fallPow_mul_inv_le_exactFallPow (q := q) (k := 8) (by decide) (by omega)
    calc _ ≤ (15 : ℚ) * (b.wt * (((64 : Nat) : ℚ) * ((∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 8)⁻¹))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hfar_card) (mul_nonneg b.wt_nonneg (by positivity))
      _ = b.wt * (((15 * 64 : Nat) : ℚ) * ((∏ i ∈ Finset.range 8, ((q - i : Nat) : ℚ)) * ((512 : ℚ) ^ 8)⁻¹)) := by push_cast; ring
      _ ≤ b.wt * (((15 * 64 : Nat) : ℚ) * exactFallPow q 8 9) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) b.wt_nonneg
  · -- Near branch: `≤ b.wt * (if q ≥ 16 then 3 * 64 * 28 * exactFallPow (q - 16) 6 9 else 0)`
    have hnear_card : (rowsPos.filter fun r : Fin R_MID =>
        r.val + 2 = b.rStar.val ∨ r.val + 1 = b.rStar.val ∨ b.rStar.val + 2 = r.val).card ≤ 3 := by
      have h1 : ∀ r0 : Fin R_MID, (rowsPos.filter fun r : Fin R_MID =>
          r.val + 2 = r0.val ∨ r.val + 1 = r0.val ∨ r0.val + 2 = r.val).card ≤ 3 := by decide
      exact h1 b.rStar
    by_cases hq16 : q ≥ 16
    · simp only [hq16, ↓reduceIte]
      have hcard_emb : (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)))).card =
          ∏ i ∈ Finset.range 6, (q - 16 - i) := by
        rw [Finset.card_univ, card_embedding_fin_any, Fintype.card_coe,
            Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hW16]
      have hL6_card : (Finset.powersetCard 6 (Finset.univ : Finset (Fin 8))).card = 28 := by decide
      simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def, SR2A1.wt]
      rw [list_map_const_sum _ (b.wt * (((64 * 28 : Nat) : ℚ) * ((∏ i ∈ Finset.range 6, ((q - 16 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 6)⁻¹))) _ (fun _ _ => by
        rw [list_map_const_sum _ (b.wt * (((28 : Nat) : ℚ) * ((∏ i ∈ Finset.range 6, ((q - 16 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 6)⁻¹))) _ (fun _ _ => by
          rw [list_map_const_sum _ (b.wt * ((∏ i ∈ Finset.range 6, ((q - 16 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 6)⁻¹)) _ (fun _ _ => by
            rw [list_map_const_sum _ ((512 : ℚ) ^ (b.mTot + 6))⁻¹ _ (fun _ _ => rfl), Finset.length_toList, hcard_emb,
              SR2Base.wt, pow_add, mul_inv]
            push_cast; ring), List.length_attach, Finset.length_toList, hL6_card]
          push_cast; ring), Finset.length_toList, Finset.card_univ, Fintype.card_fin]
        push_cast; ring), List.length_attach, Finset.length_toList]
      have hfp := fallPow_mul_inv_le_exactFallPow (q := q - 16) (k := 6) (by decide) (by omega)
      calc _ ≤ (3 : ℚ) * (b.wt * (((64 * 28 : Nat) : ℚ) * ((∏ i ∈ Finset.range 6, ((q - 16 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 6)⁻¹))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hnear_card) (mul_nonneg b.wt_nonneg (by positivity))
        _ = b.wt * (((3 * 64 * 28 : Nat) : ℚ) * ((∏ i ∈ Finset.range 6, ((q - 16 - i : Nat) : ℚ)) * ((512 : ℚ) ^ 6)⁻¹)) := by push_cast; ring
        _ ≤ b.wt * (((3 * 64 * 28 : Nat) : ℚ) * exactFallPow (q - 16) 6 9) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfp (by positivity)) b.wt_nonneg
    · simp only [hq16, ↓reduceIte, mul_zero]
      have hemp : (Finset.univ : Finset (Fin 6 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)))).toList = [] := by
        rw [Finset.toList_eq_nil, Finset.eq_empty_iff_forall_notMem]
        intro w _
        have hle := Fintype.card_le_of_injective w w.injective
        simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, hW16] at hle
        omega
      have hfnil : ∀ {α β : Type} (l : List α), (l.flatMap fun _ => ([] : List β)) = [] := fun l => by induction l <;> simp [*]
      simp only [hemp, List.map_nil, hfnil, List.sum_nil, le_refl]

/-- Completeness of `extendA1`: for any `b ∈ baseAList q` matching `rStar` and any closed row `r1 ∉ {rStar, rStar + 1}`
    with `r1 + 1` unclosed unless `r1 + 1 = rStar`, there exists `s1 ∈ extendA1 b` hitting `pf`! -/
theorem exists_extendA1_of_row {q : Nat} (pf : Fin q → HMsgBody)
    (b : SR2Base q) (hb : b ∈ baseAList q)
    (hb_hit : b.bs.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1))
    (hb_B : b.bStar = closedBlocksAt (List.ofFn pf) b.rStar)
    (hb_W : ∀ i ∈ b.Wstar, ∃ blk ∈ b.bStar, ∃ lf : Fin 8,
      Hit3 (fun u => (pathToDigits (pf u).path53).1) i b.rStar b.hrStar blk lf)
    (r1 : Fin R_MID) (hr1 : 1 ≤ r1.val) (hr1_ne : r1 ≠ b.rStar) (hr1_ne1 : r1.val ≠ b.rStar.val + 1)
    (b1 : Fin 64) (hb1_cl : ClosedBlock (List.ofFn pf) r1 b1)
    (huncl1 : ∀ hr1' : r1.val + 1 < R_MID, r1.val + 1 ≠ b.rStar.val →
      closedBlocksAt (List.ofFn pf) ⟨r1.val + 1, hr1'⟩ = ∅) :
    ∃ s1 ∈ extendA1 b (baseAList_hasTop_false hb),
      s1.r1 = r1 ∧ s1.b1 = b1 ∧
      s1.bs.hit (fun ki => (pathToDigits (pf ki.2).path53).1 ki.1) ∧
      (∀ i ∈ s1.W1, ∃ lf : Fin 8, Hit3 (fun u => (pathToDigits (pf u).path53).1) i r1 hr1 b1 lf) := by
  classical
  have hA := baseAList_hasTop_false hb
  let pd := fun u => (pathToDigits (pf u).path53).1
  by_cases hsep : r1.val + 3 ≤ b.rStar.val ∨ b.rStar.val + 3 ≤ r1.val
  · have hdir : ∀ lf : Fin 8, ∃ i : Fin q, Hit3 pd i r1 hr1 b1 lf := fun lf =>
      closedBlock_direct_of_not_child pf r1 b1 hb1_cl lf fun hr1' hch => by
        have hm : childBlk b1 lf ∈ closedBlocksAt (List.ofFn pf) ⟨r1.val + 1, hr1'⟩ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
        rw [huncl1 hr1' (by omega)] at hm; exact Finset.notMem_empty _ hm
    let w1f : Fin 8 → Fin q := fun lf => (hdir lf).choose
    have hw1 : ∀ lf : Fin 8, Hit3 pd (w1f lf) r1 hr1 b1 lf := fun lf => (hdir lf).choose_spec
    let w1 : Fin 8 ↪ Fin q := ⟨w1f, fun a b hab => (hit3_inj_same_row (hw1 a) (hab ▸ hw1 b)).2⟩
    have hrM : r1 ∈ (rowsPos.filter fun r : Fin R_MID => r.val + 3 ≤ b.rStar.val ∨ b.rStar.val + 3 ≤ r.val).toList :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1⟩, hsep⟩)
    refine ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨⟨r1, hrM⟩, List.mem_attach _ _,
      List.mem_flatMap.mpr ⟨b1, (by simp only [Finset.mem_toList, Finset.mem_univ]),
        List.mem_map.mpr ⟨w1, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩),
      rfl, rfl, ?_, ?_⟩
    · rw [BarSpec.hit_append]; exact ⟨hb_hit, fun a => hw1 a⟩
    · intro i hi; obtain ⟨lf, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨lf, hw1 lf⟩
  · have hnear : r1.val + 2 = b.rStar.val ∨ r1.val + 1 = b.rStar.val ∨ b.rStar.val + 2 = r1.val := by
      have hne : r1.val ≠ b.rStar.val := fun h => hr1_ne (Fin.ext h)
      omega
    -- Show at least `6` leaves `lf : Fin 8` have direct witnesses outside `b.Wstar`!
    have h6 : ∃ L6 : Finset (Fin 8), L6.card = 6 ∧
        ∀ lf ∈ L6, ∃ i : ↥(Finset.univ \ b.Wstar : Finset (Fin q)), Hit3 pd i.1 r1 hr1 b1 lf := by
      rcases hnear with hm2 | hm1 | hp2
      · -- `r1 = rStar - 2`: `r1 + 1` unclosed; leaves avoiding `{blk / 8 | blk ∈ bStar}` (`≤ 2`) avoid `Wstar`!
        let badL : Finset (Fin 8) := b.bStar.image fun blk => ⟨blk.val / 8, by omega⟩
        have hbad_le : badL.card ≤ 2 := Finset.card_image_le.trans (le_of_eq b.hbStar)
        have hgood_ge : 6 ≤ (Finset.univ \ badL : Finset (Fin 8)).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨L6, _, hL6sub, hL6card⟩ := exists_subset_card hgood_ge
        refine ⟨L6, hL6card, fun lf hlf => ?_⟩
        obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf r1 b1 hb1_cl lf fun hr1' hch => by
          have hm : childBlk b1 lf ∈ closedBlocksAt (List.ofFn pf) ⟨r1.val + 1, hr1'⟩ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
          rw [huncl1 hr1' (by omega)] at hm; exact Finset.notMem_empty _ hm
        have hi_not : i ∉ b.Wstar := fun hiW => by
          obtain ⟨blk, hblk, lfS, hS⟩ := hb_W i hiW
          have h1 := hi.2.2
          have h2 := hS.1
          have hidx : (⟨r1.val + 1, by have := r1.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
              ⟨b.rStar.val - 1, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx] at h1
          have hlfeq : lf = ⟨blk.val / 8, by omega⟩ := Fin.ext (by rw [← h1, h2])
          exact (Finset.mem_sdiff.mp (hL6sub hlf)).2 (Finset.mem_image.mpr ⟨blk, hblk, hlfeq.symm⟩)
        exact ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi_not⟩⟩, hi⟩
      · -- `r1 = rStar - 1`: non-child leaves of `bStar` (`≥ 6`) have direct witnesses outside `Wstar`!
        have hgood_ge : 6 ≤ (Finset.univ \ childLeaves b1 b.bStar : Finset (Fin 8)).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          have := (card_childLeaves_le b1 b.bStar).trans (le_of_eq b.hbStar); omega
        obtain ⟨L6, _, hL6sub, hL6card⟩ := exists_subset_card hgood_ge
        refine ⟨L6, hL6card, fun lf hlf => ?_⟩
        have hnc : childBlk b1 lf ∉ b.bStar := fun hch =>
          (Finset.mem_sdiff.mp (hL6sub hlf)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩)
        obtain ⟨i, hi⟩ := closedBlock_direct_of_not_child pf r1 b1 hb1_cl lf fun hr1' hch => by
          have hre : (⟨r1.val + 1, hr1'⟩ : Fin R_MID) = b.rStar := Fin.ext (by dsimp; omega)
          rw [hre] at hch
          exact hnc (hb_B ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩)
        have hi_not : i ∉ b.Wstar := fun hiW => by
          obtain ⟨blk, hblk, lfS, hS⟩ := hb_W i hiW
          have hr1' : r1.val + 1 < R_MID := by have := b.rStar.isLt; unfold R_MID at *; omega
          have hS' : Hit3 pd i ⟨r1.val + 1, hr1'⟩ (by dsimp; omega) blk lfS := by
            have he : (⟨r1.val + 1, hr1'⟩ : Fin R_MID) = b.rStar := Fin.ext (by dsimp; omega)
            simpa only [he] using hS
          exact hnc ((direct_witness_disjoint_from_row_above hi hS').symm ▸ hblk)
        exact ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi_not⟩⟩, hi⟩
      · -- `r1 = rStar + 2`: `8` direct witnesses, at most `2` in `b.starHitsLeaf (b1 / 8)`!
        have hdir : ∀ lf : Fin 8, ∃ i : Fin q, Hit3 pd i r1 hr1 b1 lf := fun lf =>
          closedBlock_direct_of_not_child pf r1 b1 hb1_cl lf fun hr1' hch => by
            have hm : childBlk b1 lf ∈ closedBlocksAt (List.ofFn pf) ⟨r1.val + 1, hr1'⟩ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩
            rw [huncl1 hr1' (by omega)] at hm; exact Finset.notMem_empty _ hm
        let wf : Fin 8 → Fin q := fun lf => (hdir lf).choose
        have hwf : ∀ lf : Fin 8, Hit3 pd (wf lf) r1 hr1 b1 lf := fun lf => (hdir lf).choose_spec
        have hwinj : Function.Injective wf := fun a b hab => (hit3_inj_same_row (hwf a) (hab ▸ hwf b)).2
        let hitL : Finset (Fin 8) := Finset.univ.filter fun lf => wf lf ∈ b.Wstar
        have hhit_le : hitL.card ≤ 2 := by
          have hsub : hitL.image wf ⊆ b.starHitsLeaf ⟨b1.val / 8, by omega⟩ := by
            intro i hi
            obtain ⟨lf, hlf, rfl⟩ := Finset.mem_image.mp hi
            have hiW := (Finset.mem_filter.mp hlf).2
            have hd := (hwf lf).1
            have hidx : (⟨r1.val - 1, by have := r1.isLt; unfold R_MID at *; omega⟩ : Fin 17) =
                ⟨b.rStar.val + 1, by have := b.rStar.isLt; unfold R_MID at *; omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx] at hd
            exact b.mem_starHitsLeaf_of_hit (fun ki => pd ki.2 ki.1) (baseAList_Wstar_surj hb) hb_hit hiW hd
          calc hitL.card = (hitL.image wf).card := (Finset.card_image_of_injective _ hwinj).symm
            _ ≤ (b.starHitsLeaf ⟨b1.val / 8, by omega⟩).card := Finset.card_le_card hsub
            _ ≤ 2 := b.card_starHitsLeaf_le_two _
        have hgood_ge : 6 ≤ (Finset.univ \ hitL : Finset (Fin 8)).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨L6, _, hL6sub, hL6card⟩ := exists_subset_card hgood_ge
        refine ⟨L6, hL6card, fun lf hlf => ?_⟩
        have hnot : wf lf ∉ b.Wstar := fun hm =>
          (Finset.mem_sdiff.mp (hL6sub hlf)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        exact ⟨⟨wf lf, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩, hwf lf⟩
    obtain ⟨L6, hL6card, hL6w⟩ := h6
    let eL : Fin 6 ↪ Fin 8 := ⟨fun j => (finsetEmb L6) (Fin.cast hL6card.symm j),
      fun _ _ h => Fin.cast_injective _ ((finsetEmb L6).injective h)⟩
    let w1f : Fin 6 → ↥(Finset.univ \ b.Wstar : Finset (Fin q)) := fun j =>
      (hL6w (eL j) (finsetEmb_mem L6 _)).choose
    have hw1 : ∀ j : Fin 6, Hit3 pd (w1f j).1 r1 hr1 b1 (eL j) := fun j =>
      (hL6w (eL j) (finsetEmb_mem L6 _)).choose_spec
    let w1 : Fin 6 ↪ ↥(Finset.univ \ b.Wstar : Finset (Fin q)) :=
      ⟨w1f, fun a b hab => eL.injective (hit3_inj_same_row (hw1 a) (congrArg Subtype.val hab ▸ hw1 b)).2⟩
    have hrM : r1 ∈ (rowsPos.filter fun r : Fin R_MID =>
        r.val + 2 = b.rStar.val ∨ r.val + 1 = b.rStar.val ∨ b.rStar.val + 2 = r.val).toList :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1⟩, hnear⟩)
    have hLM : L6 ∈ (Finset.powersetCard 6 (Finset.univ : Finset (Fin 8))).toList :=
      Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL6card⟩)
    refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨r1, hrM⟩, List.mem_attach _ _,
      List.mem_flatMap.mpr ⟨b1, (by simp only [Finset.mem_toList, Finset.mem_univ]),
        List.mem_flatMap.mpr ⟨⟨L6, hLM⟩, List.mem_attach _ _,
          List.mem_map.mpr ⟨w1, (by simp only [Finset.mem_toList, Finset.mem_univ]), rfl⟩⟩⟩⟩),
      rfl, rfl, ?_, ?_⟩
    · rw [BarSpec.hit_append]; exact ⟨hb_hit, fun a => hw1 a⟩
    · intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨eL j, hw1 j⟩

/-! ### 4. Subcase `E_sr2_A1` (`1` Extra Closed Row → `pSrA * fExt1A * wcSrA1`) -/

theorem uc_sr2_a1_bound (q : Nat) (hq : q ≤ 84) :
    expectedValue (sampleList bodyDist q) (fun P => ind (E_sr2_A1 P) * cfun bodyDist bodyCoveredGT P) ≤
      ENNReal.ofReal (((pSrA_q q * fExt1A_q q) * wcSrA1_q q : ℚ) : ℝ) := by
  classical
  let listA1 : List (SR2A1 q) := (baseAList q).attach.flatMap fun x => extendA1 x.1 (baseAList_hasTop_false x.2)
  let packA1 : SR2A1 q → Nat × List GridSeg := fun s =>
    sr2Pack2 (min s.base.rStar.val s.r1.val) (max s.base.rStar.val s.r1.val)
  have hpack_valid : ∀ s : SR2A1 q,
      PackValid (packA1 s).1 (packA1 s).2 {s.base.rStar.val, s.r1.val} 4 4 2 := fun s => by
    have hne : s.base.rStar.val ≠ s.r1.val := fun h => s.hr1_ne (Fin.ext h.symm)
    have h1 := s.base.hrStar; have h2 := s.hr1
    have hlt1 := s.base.rStar.isLt; have hlt2 := s.r1.isLt
    unfold R_MID at hlt1 hlt2
    have hset : ({min s.base.rStar.val s.r1.val, max s.base.rStar.val s.r1.val} : Finset Nat) =
        {s.base.rStar.val, s.r1.val} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Nat.le_total s.base.rStar.val s.r1.val with h | h
      · rw [Nat.min_eq_left h, Nat.max_eq_right h]
      · rw [Nat.min_eq_right h, Nat.max_eq_left h]; exact or_comm
    rw [← hset]
    exact sr2Pack2_valid (by omega) (by omega) (by omega)
  have hpack_bnd : ∀ s : SR2A1 q,
      exactTop1D q (packA1 s).1 * ((packA1 s).2.map (GridSeg.bound q)).prod ≤ wcSrA1_q q := fun s => by
    have hne : s.base.rStar.val ≠ s.r1.val := fun h => s.hr1_ne (Fin.ext h.symm)
    have h1 := s.base.hrStar; have h2 := s.hr1
    have hlt1 := s.base.rStar.isLt; have hlt2 := s.r1.isLt
    unfold R_MID at hlt1 hlt2
    exact sr2Pack2_bound q (by omega) (by omega) (by omega)
  let indS : SR2A1 q → (Fin 17 → Fin 8) → (Unit → Fin 4) → (Fin 16 → Fin 40) → (Unit → Fin 60) →
      (Fin 17 × Fin q → Fin 8) → (Fin q → Fin 4) → (Fin 16 → Fin q → Fin 40) → (Fin q → Fin 60) → ℚ :=
    fun s td tx tmr ttr g px pmr ptr =>
      let pv := hpack_valid s
      if s.bs.hit g ∧
         topSliceOk (packA1 s).1 pv.hnt
           (fun j => td ⟨j.val, by have := pv.hnt; omega⟩) (fun j => tmr ⟨j.val, by have := pv.hnt; omega⟩)
           (fun j i => g (⟨j.val, by have := pv.hnt; omega⟩, i)) (fun j => pmr ⟨j.val, by have := pv.hnt; omega⟩) ∧
         (∀ seg ∈ (packA1 s).2, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
      then (1 : ℚ) else 0
  refine ev_ind_cfun_le_avg_grid E_sr2_A1
    (fun td tx tmr ttr g px pmr ptr =>
      ∃ s ∈ listA1,
        let pv := hpack_valid s
        s.bs.hit g ∧
        topSliceOk (packA1 s).1 pv.hnt
          (fun j => td ⟨j.val, by have := pv.hnt; omega⟩) (fun j => tmr ⟨j.val, by have := pv.hnt; omega⟩)
          (fun j i => g (⟨j.val, by have := pv.hnt; omega⟩, i)) (fun j => pmr ⟨j.val, by have := pv.hnt; omega⟩) ∧
        (∀ seg ∈ (packA1 s).2, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr))
    ((pSrA_q q * fExt1A_q q) * wcSrA1_q q) ?_ ?_
  · rintro pf tg ⟨⟨_, rStar, hrStar, hcard2, _, huncl⟩, hrows2⟩ hcov
    obtain ⟨b, hb_mem, hb_r, hb_B, hb_hit, hb_W⟩ := exists_baseA_of_row pf rStar hrStar hcard2 huncl
    have hrS_in : rStar ∈ closedRows (List.ofFn pf) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega)⟩
    have he_card : ((closedRows (List.ofFn pf)).erase rStar).card = 1 := by
      rw [Finset.card_erase_of_mem hrS_in, hrows2]
    obtain ⟨r1, hr1_eq⟩ := Finset.card_eq_one.mp he_card
    have hr1_in : r1 ∈ (closedRows (List.ofFn pf)).erase rStar := by rw [hr1_eq]; exact Finset.mem_singleton_self _
    have hr1_ne : r1 ≠ rStar := (Finset.mem_erase.mp hr1_in).1
    have hr1_cl : (closedBlocksAt (List.ofFn pf) r1).Nonempty := (Finset.mem_filter.mp (Finset.mem_erase.mp hr1_in).2).2
    obtain ⟨b1, hb1⟩ := hr1_cl
    have hb1_cl : ClosedBlock (List.ofFn pf) r1 b1 := (Finset.mem_filter.mp hb1).2
    have hr1_pos : 1 ≤ r1.val := hb1_cl.1
    have hr1_ne1 : r1.val ≠ rStar.val + 1 := fun h => by
      have hr1lt : rStar.val + 1 < R_MID := by omega
      have : r1 = ⟨rStar.val + 1, hr1lt⟩ := Fin.ext h
      rw [this, huncl hr1lt] at hb1; exact Finset.notMem_empty _ hb1
    have hrows_eq : closedRows (List.ofFn pf) = {rStar, r1} := by
      rw [← Finset.insert_erase hrS_in, hr1_eq]
    have huncl1 : ∀ hr1' : r1.val + 1 < R_MID, r1.val + 1 ≠ rStar.val →
        closedBlocksAt (List.ofFn pf) ⟨r1.val + 1, hr1'⟩ = ∅ := fun hr1' hne => by
      by_contra hneE
      have hm : (⟨r1.val + 1, hr1'⟩ : Fin R_MID) ∈ closedRows (List.ofFn pf) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr hneE⟩
      rw [hrows_eq, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h <;> (have hv := congrArg Fin.val h; dsimp at hv; omega)
    obtain ⟨s1, hs1_mem, hs1_r1, _, hs1_hit, _⟩ := exists_extendA1_of_row pf b hb_mem hb_hit
      (hb_B.trans (congrArg _ hb_r.symm))
      (fun i hi => by have := hb_W i hi; simpa only [hb_r] using this)
      r1 hr1_pos (hb_r ▸ hr1_ne) (hb_r ▸ hr1_ne1) b1 hb1_cl (hb_r ▸ huncl1)
    have hs1_base : s1.base = b := by
      unfold extendA1 at hs1_mem
      simp only [List.mem_append, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map] at hs1_mem
      rcases hs1_mem with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ <;> rfl
    have hs1_in : s1 ∈ listA1 := List.mem_flatMap.mpr ⟨⟨b, hb_mem⟩, List.mem_attach _ _, hs1_mem⟩
    have pv := hpack_valid s1
    have hall : ∀ r' : Fin R_MID, (closedBlocksAt (List.ofFn pf) r').Nonempty →
        r'.val ∈ ({s1.base.rStar.val, s1.r1.val} : Finset Nat) := fun r' hr' => by
      have hm : r' ∈ closedRows (List.ofFn pf) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩
      rw [hrows_eq, Finset.mem_insert, Finset.mem_singleton] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hm with rfl | rfl
      · left; rw [hs1_base]; exact congrArg Fin.val hb_r.symm
      · right; exact congrArg Fin.val hs1_r1.symm
    refine ⟨s1, hs1_in, hs1_hit, ?_, ?_⟩
    · by_cases h0 : (packA1 s1).1 = 0
      · exact (show ∀ (nt : Nat) (h : nt ≤ 15) f1 f2 f3 f4, nt = 0 → topSliceOk nt h f1 f2 f3 f4 from by rintro _ _ _ _ _ _ rfl; trivial) _ pv.hnt _ _ _ _ h0
      · exact bodyCoveredGT_imp_topSliceOk pf tg (packA1 s1).1 pv.hnt hcov fun r' blk _ hle hcl => by
          have hm := hall r' ⟨blk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩⟩
          have := pv.htop_rows h0 r'.val hm
          omega
    · intro seg hsm
      refine bodyCoveredGT_imp_segSliceGridOk pf tg seg (pv.hseg_leaf_eq seg hsm) hcov fun s hs hs1 blk h1 h2 hcl => ?_
      have hm := hall ⟨s + 1, hs1⟩ ⟨blk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩⟩
      rcases pv.hseg_rows seg hsm (s + 1) hm with h | h <;> omega
  · have hpt : ∀ td tx tmr ttr g px pmr ptr,
        (if ∃ s ∈ listA1,
           let pv := hpack_valid s
           s.bs.hit g ∧
           topSliceOk (packA1 s).1 pv.hnt
             (fun j => td ⟨j.val, by have := pv.hnt; omega⟩) (fun j => tmr ⟨j.val, by have := pv.hnt; omega⟩)
             (fun j i => g (⟨j.val, by have := pv.hnt; omega⟩, i)) (fun j => pmr ⟨j.val, by have := pv.hnt; omega⟩) ∧
           (∀ seg ∈ (packA1 s).2, segSliceGridOk seg.s0 seg.kMid seg.hasLeaf seg.hs2 seg.hsk td tx tmr ttr g px pmr ptr)
         then (1 : ℚ) else 0) ≤
        (listA1.map fun s => indS s td tx tmr ttr g px pmr ptr).sum := by
      intro td tx tmr ttr g px pmr ptr
      split_ifs with hex
      · obtain ⟨s, hs, h1, h2, h3⟩ := hex
        have hval : indS s td tx tmr ttr g px pmr ptr = 1 := if_pos ⟨h1, h2, h3⟩
        rw [← hval]
        exact List.single_le_sum (fun x hx => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; dsimp only [indS]; split_ifs <;> norm_num)
          _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
      · exact List.sum_nonneg fun x hx => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; dsimp [indS]; split_ifs <;> norm_num
    have hsum : ∀ (xs : List (SR2A1 q)),
        avgPi (Fin 17) (Fin 8) (fun td => avgPi Unit (Fin 4) (fun tx => avgPi (Fin 16) (Fin 40) (fun tmr =>
          avgPi Unit (Fin 60) (fun ttr => avgPi (Fin 17 × Fin q) (Fin 8) (fun g => avgPi (Fin q) (Fin 4) (fun px =>
            avgPi (Fin 16) (Fin q → Fin 40) (fun pmr => avgPi (Fin q) (Fin 60) (fun ptr =>
              (xs.map fun s => indS s td tx tmr ttr g px pmr ptr).sum)))))))) ≤
        (xs.map SR2A1.wt).sum * wcSrA1_q q := by
      intro xs
      induction xs with
      | nil => simp [avgPi]
      | cons s tl ih =>
        have pv := hpack_valid s
        simp only [List.map_cons, List.sum_cons, add_mul]
        simp_rw [avgPi_add]
        refine add_le_add ?_ ih
        have hok : ∀ seg ∈ (packA1 s).2, seg.okForBars s.bs.r s.bs.blk := fun seg hsm => by
          have ⟨hiso, hmB, hn1B, hn2B⟩ := pv.hseg_params seg hsm
          refine seg.okForBars_of_total_blocks hiso s.bs.r s.bs.hr s.bs.blk
            (fun a => by
              rcases s.hrow_mem a with ⟨hr, _⟩ | ⟨hr, _⟩ <;> rw [hr]
              · exact pv.hseg_rows seg hsm s.base.rStar.val (Finset.mem_insert_self _ _)
              · exact pv.hseg_rows seg hsm s.r1.val (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            (fun t => by
              rw [hn2B]
              by_cases ht1 : t = s.base.rStar.val
              · calc (barBlocksAt s.bs.r s.bs.blk t).card ≤ s.base.bStar.card := Finset.card_le_card fun blk hblk => by
                      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hblk
                      have hta := (Finset.mem_filter.mp ha).2
                      rcases s.hrow_mem a with ⟨_, hm⟩ | ⟨hr1, _⟩
                      · exact hm
                      · exfalso; exact s.hr1_ne (Fin.ext (by rw [← hr1, hta, ht1]))
                  _ = 2 := s.base.hbStar
              · calc (barBlocksAt s.bs.r s.bs.blk t).card ≤ ({s.b1} : Finset (Fin 64)).card := Finset.card_le_card fun blk hblk => by
                      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hblk
                      have hta := (Finset.mem_filter.mp ha).2
                      rcases s.hrow_mem a with ⟨hrS, _⟩ | ⟨_, hb1⟩
                      · exfalso; exact ht1 (by rw [← hta, hrS])
                      · exact Finset.mem_singleton.mpr hb1
                  _ ≤ 2 := by simp)
            ?_
          rw [hmB, hn1B]
          let S_all : Finset (Nat × Fin 64) :=
            (s.base.bStar.image fun blk => (s.base.rStar.val, blk)) ∪ {(s.r1.val, s.b1)}
          calc (Finset.univ.image fun a : Fin s.mTot => ((s.bs.r a).val, s.bs.blk a)).card
              ≤ S_all.card := Finset.card_le_card fun x hx => by
                  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
                  rcases s.hrow_mem a with ⟨hr, hm⟩ | ⟨hr, hb1⟩
                  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s.bs.blk a, hm, Prod.ext (by rw [hr]) rfl⟩)
                  · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (Prod.ext (by rw [hr]) hb1))
            _ ≤ (s.base.bStar.image fun blk => (s.base.rStar.val, blk)).card + 1 :=
                  (Finset.card_union_le _ _).trans (by simp)
            _ ≤ s.base.bStar.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
            _ ≤ 4 := by rw [s.base.hbStar]; omega
        have hone := avg_body_bars_segs_le s.bs.r s.bs.hr s.bs.wi s.bs.blk s.bs.lf s.bs.hdisj s.bs.hleaf_inj (packA1 s).1 pv.hnt
          (fun hne a => by
            rcases s.hrow_mem a with ⟨hr, _⟩ | ⟨hr, _⟩ <;> rw [hr]
            · exact pv.htop_rows hne s.base.rStar.val (Finset.mem_insert_self _ _)
            · exact pv.htop_rows hne s.r1.val (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          (packA1 s).2 pv.htop_segs pv.hseg_disj pv.hseg_leaf hok
        refine hone.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hpack_bnd s) s.wt_nonneg
    have hwt : (listA1.map SR2A1.wt).sum ≤ pSrA_q q * fExt1A_q q := by
      have h1 := sr2_sum_list_wt_bind (baseAList q).attach (fun x => extendA1 x.1 (baseAList_hasTop_false x.2))
        (fun x => x.1.wt) SR2A1.wt (fExt1A_q q) (fun x _ => sum_extendA1_wt_le hq x.1 (baseAList_hasTop_false x.2))
      have hmap : ((baseAList q).attach.map fun x => x.1.wt) = (baseAList q).map SR2Base.wt := by
        simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
      rw [hmap] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (sum_baseAList_wt_le hq) (fExt1A_q_nonneg q))
    exact (avgPi_mono fun td => avgPi_mono fun tx => avgPi_mono fun tmr => avgPi_mono fun ttr =>
      avgPi_mono fun g => avgPi_mono fun px => avgPi_mono fun pmr => avgPi_mono fun ptr =>
        hpt td tx tmr ttr g px pmr ptr).trans
      ((hsum listA1).trans (mul_le_mul_of_nonneg_right hwt (wcSrA1_q_nonneg q)))

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UcBridge
