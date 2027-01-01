import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Vanish
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Start
import ShrincsGolfCandidate.CamusA156.Aggregate.Fast.PointCore
import ShrincsGolfCandidate.CamusA156.Aggregate.Fast.PointBlocks

set_option autoImplicit false
set_option maxRecDepth 29900
set_option maxHeartbeats 800000
set_option Elab.async false

noncomputable section
namespace FastPoint

open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open ShrincsGolfCandidate.M_06c729b1d916a1af.AggregateRing
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5.AggregateBasis
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5.AggregateMoment
open ShrincsGolfCandidate.M_35c8e49272fde6d5
open ShrincsGolfCandidate.M_fbc3a77d81a3cdbe.AggregateOffers
open ShrincsGolfCandidate.M_ac7a6ce3c51b6faf.AggregateRatesBook
open ShrincsGolfCandidate.M_69c5c9e117fe512c.AggregateFlow (force force_eq invoiceQ lineAt k0 k1 peak exactAt)
open ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard
open ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateGuard
open ShrincsGolfCandidate.M_c41ab0cf0b334f31
open ShrincsGolfCandidate.M_9f3983791676cb13

private theorem add5_0 (x : Nat) : x + (0 + (0 + (0 + 0))) = x := rfl
private theorem add5_1 (x : Nat) : 0 + (x + (0 + (0 + 0))) = x := by simp
private theorem add5_2 (x : Nat) : 0 + (0 + (x + (0 + 0))) = x := by simp
private theorem add5_3 (x : Nat) : 0 + (0 + (0 + (x + 0))) = x := by simp
private theorem add5_4 (x : Nat) : 0 + (0 + (0 + (0 + x))) = x := by simp
private theorem add4_0 (x : Nat) : x + (0 + (0 + 0)) = x := rfl
private theorem add4_1 (x : Nat) : 0 + (x + (0 + 0)) = x := by simp
private theorem add4_2 (x : Nat) : 0 + (0 + (x + 0)) = x := by simp
private theorem add4_3 (x : Nat) : 0 + (0 + (0 + x)) = x := by simp

private theorem evalRPlan_step_eq (q : Stage) (bitsY : Nat) (rY : Tab Nat)
    (d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool) (F : Frame) (O : Oracle)
    (hb15 : 15 ≤ bitsY) (hb16 : bitsY ≤ 16) (hO : OracleMatches q bitsY rY i_row d_inc F O)
    {r : Nat} (hs : i_row + r ≤ 6) :
    let s := Nat.add i_row r
    let u0   := bucketLen0 q bitsY rY d_row i_row k_slice d_inc r
    let f1NH := bucketLen1 q bitsY rY d_row i_row k_slice d_inc r false false
    let f1H  := bucketLen1 q bitsY rY d_row i_row k_slice d_inc r false true
    let f2NH := bucketLen2 q bitsY rY d_row i_row k_slice d_inc r false false
    let f2H  := bucketLen2 q bitsY rY d_row i_row k_slice d_inc r false true
    let t1NH := bucketLen1 q bitsY rY d_row i_row k_slice d_inc r true  false
    let t1H  := bucketLen1 q bitsY rY d_row i_row k_slice d_inc r true  true
    let t2NH := bucketLen2 q bitsY rY d_row i_row k_slice d_inc r true  false
    let t2H  := bucketLen2 q bitsY rY d_row i_row k_slice d_inc r true  true
    let uF := Nat.add u0 (Nat.add (evalBChunkSpec O.P1NH f1NH)
      (Nat.add (evalBChunkSpec O.P1H f1H) (Nat.add (evalBChunkSpec O.P2NH f2NH) (evalBChunkSpec O.P2H f2H))))
    let uT := Nat.add (evalBChunkSpec O.P1NH t1NH)
      (Nat.add (evalBChunkSpec O.P1H t1H) (Nat.add (evalBChunkSpec O.P2NH t2NH) (evalBChunkSpec O.P2H t2H)))
    dotStock (O.S r false) uF + dotStock (O.S r true) uT =
      foldBlocksS s (fun n k acc =>
        ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc))
          (fun g =>
            let rF := resetPairF O q.w bitsY rY d_inc g
            let rT := resetPairT O q.w bitsY rY d_inc g
            ((O.S r false).1 * rF.1 + (O.S r false).2 * rF.2) +
            ((O.S r true).1  * rT.1 + (O.S r true).2  * rT.2)) + acc) 0 := by
  dsimp only
  set s := Nat.add i_row r
  have hs_eq : s = i_row + r := rfl
  have hs6 : s ≤ 6 := hs
  -- Per-block unpack of each bucket contribution
  have hblk0 : ∀ n k, n + k = s →
      ∀ acc, addBlockLen0 q bitsY rY d_row i_row k_slice d_inc n k acc =
        acc + ctotal ((unpackBlock (blockWord q.w n k)).filter
          (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g && Nat.beq (hitTab.get g.hitsIdx).length 0))
          (fun g => (resetPairF O q.w bitsY rY d_inc g).1 + (resetPairF O q.w bitsY rY d_inc g).2 * 2 ^ 5760) := by
    intro n k hnk acc
    have hsp := blockSplit_spec q.w d_row (i_row := i_row) (n := n) (k := k) (by omega) (by omega)
    have ⟨_, hprofs⟩ := blockWord_specs q.w (n := n) (k := k) (by omega)
    unfold addBlockLen0; rw [bool_rec_eq, bool_rec_eq]
    by_cases hk4 : Nat.ble 4 k = true
    · rw [if_pos hk4]
      by_cases hsl : Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 0) k_slice = true
      · rw [if_pos hsl, bool_rec_eq]
        have hf_eq : ∀ (f : GridProfile → Nat),
            ctotal ((unpackBlock (blockWord q.w n k)).filter
              (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g && Nat.beq (hitTab.get g.hitsIdx).length 0)) f =
            ctotal ((unpackBlock (blockWord q.w n k)).filter
              (fun g => isRowMatch d_row i_row g && (if d_inc then g.inc else !g.inc) && Nat.beq (hitTab.get g.hitsIdx).length 0)) f := by
          intro f; rw [ctotal_filter, ctotal_filter]; apply ctotal_congr; intro g hg
          obtain ⟨hgn, hgk, _, hp52, _, _⟩ := hprofs g hg
          by_cases hrm : isRowMatch d_row i_row g = true
          · have hgd : g.debt = d_row := by unfold isRowMatch at hrm; exact (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hrm).1).symm
            have hgi : g.i = i_row := by unfold isRowMatch at hrm; exact (Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp hrm).2).symm
            by_cases hl0 : Nat.beq (hitTab.get g.hitsIdx).length 0 = true
            · have hpart : part q.plan g = sliceOfLen q.plan d_row i_row (Nat.add n k) 0 := by
                rw [← sliceOfLen_eq_part q.plan d_row i_row g hgd hgi hp52, hgn, hgk, Nat.eq_of_beq_eq_true hl0]
              simp only [isSliceMatch, hrm, hl0, hpart, hsl, Bool.true_and, Bool.and_true]
              cases d_inc <;> cases g.inc <;> simp
            · have hl0f : Nat.beq (hitTab.get g.hitsIdx).length 0 = false := Bool.eq_false_iff.mpr hl0
              simp [isSliceMatch, hl0f]
          · have hrmf : isRowMatch d_row i_row g = false := Bool.eq_false_iff.mpr hrm
            simp [isSliceMatch, hrmf]
        have hsum_v : ctotal ((unpackBlock (blockWord q.w n k)).filter
              (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g && Nat.beq (hitTab.get g.hitsIdx).length 0))
              (fun g => (resetPairF O q.w bitsY rY d_inc g).1 + (resetPairF O q.w bitsY rY d_inc g).2 * 2 ^ 5760) =
            packMAC (Bool.rec (blockSplit q.w d_row i_row n k).a0F (blockSplit q.w d_row i_row n k).a0T d_inc)
                    (Bool.rec (blockSplit q.w d_row i_row n k).c0F (blockSplit q.w d_row i_row n k).c0T d_inc)
                    (Nat.mul Q192 (rVecNoneD bitsY rY d_inc n k)) := by
          rw [packMAC_eq, ctotal_add]
          have h1 : ctotal ((unpackBlock (blockWord q.w n k)).filter
              (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g && Nat.beq (hitTab.get g.hitsIdx).length 0))
              (fun g => (resetPairF O q.w bitsY rY d_inc g).1) =
            Bool.rec (blockSplit q.w d_row i_row n k).a0F (blockSplit q.w d_row i_row n k).a0T d_inc *
              Nat.mul Q192 (rVecNoneD bitsY rY d_inc n k) := by
            trans ctotal ((unpackBlock (blockWord q.w n k)).filter
              (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g && Nat.beq (hitTab.get g.hitsIdx).length 0))
              (fun g => Nat.mul Q192 (rVecNoneD bitsY rY d_inc n k) * aOfProf q.w g)
            · apply ctotal_congr; intro g hg
              obtain ⟨hg_u, hg_f⟩ := List.mem_filter.mp hg
              obtain ⟨hgn, hgk, _, _, _, _⟩ := hprofs g hg_u
              have hl0 := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp hg_f).2
              unfold resetPairF; simp only [hl0, if_true, hgn, hgk, hk4, Nat.mul_comm]
            · rw [ctotal_mul_left, hf_eq, Nat.mul_comm]
              apply congrArg (fun x => x * Nat.mul Q192 (rVecNoneD bitsY rY d_inc n k))
              cases d_inc
              · simp only [Bool.false_eq_true, if_false]; exact hsp.ha0F.symm
              · simp only [if_true]; exact hsp.ha0T.symm
          have h2 : ctotal ((unpackBlock (blockWord q.w n k)).filter
              (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g && Nat.beq (hitTab.get g.hitsIdx).length 0))
              (fun g => (resetPairF O q.w bitsY rY d_inc g).2 * 2 ^ 5760) =
            Bool.rec (blockSplit q.w d_row i_row n k).c0F (blockSplit q.w d_row i_row n k).c0T d_inc *
              Nat.mul Q192 (rVecNoneD bitsY rY d_inc n k) * 2 ^ 5760 := by
            trans ctotal ((unpackBlock (blockWord q.w n k)).filter
              (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g && Nat.beq (hitTab.get g.hitsIdx).length 0))
              (fun g => (Nat.mul Q192 (rVecNoneD bitsY rY d_inc n k) * 2 ^ 5760) * cOfProf q.w g)
            · apply ctotal_congr; intro g hg
              obtain ⟨hg_u, hg_f⟩ := List.mem_filter.mp hg
              obtain ⟨hgn, hgk, _, _, _, _⟩ := hprofs g hg_u
              have hl0 := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp hg_f).2
              unfold resetPairF; simp only [hl0, if_true, hgn, hgk, hk4]
              exact mul3_rot (cOfProf q.w g) (Nat.mul Q192 (rVecNoneD bitsY rY d_inc n k)) (2 ^ 5760)
            · rw [ctotal_mul_left, hf_eq]
              cases d_inc
              · simp only [Bool.false_eq_true, if_false]; rw [← hsp.hc0F]
                exact (mul3_rot (blockSplit q.w d_row i_row n k).c0F (Nat.mul Q192 (rVecNoneD bitsY rY false n k)) (2 ^ 5760)).symm
              · simp only [if_true]; rw [← hsp.hc0T]
                exact (mul3_rot (blockSplit q.w d_row i_row n k).c0T (Nat.mul Q192 (rVecNoneD bitsY rY true n k)) (2 ^ 5760)).symm
          rw [h1, h2]
        refine Eq.trans ?_ (congrArg (fun x => acc + x) hsum_v.symm)
        by_cases hz : Bool.rec false (Nat.beq (Bool.rec (blockSplit q.w d_row i_row n k).c0F (blockSplit q.w d_row i_row n k).c0T d_inc) 0)
            (Nat.beq (Bool.rec (blockSplit q.w d_row i_row n k).a0F (blockSplit q.w d_row i_row n k).a0T d_inc) 0) = true
        · rw [if_pos hz]
          have h0 : Bool.rec (blockSplit q.w d_row i_row n k).a0F (blockSplit q.w d_row i_row n k).a0T d_inc = 0 ∧
                    Bool.rec (blockSplit q.w d_row i_row n k).c0F (blockSplit q.w d_row i_row n k).c0T d_inc = 0 := by
            rw [bool_rec_eq] at hz
            by_cases ha : Nat.beq (Bool.rec (blockSplit q.w d_row i_row n k).a0F (blockSplit q.w d_row i_row n k).a0T d_inc) 0 = true
            · rw [if_pos ha] at hz; exact ⟨Nat.eq_of_beq_eq_true ha, Nat.eq_of_beq_eq_true hz⟩
            · rw [if_neg ha] at hz; cases hz
          rw [h0.1, h0.2, packMAC_eq, Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
        · rw [if_neg hz, bindN_eq]; rfl
      · rw [if_neg hsl]; symm; rw [Nat.add_eq_left]
        rw [ctotal_filter]; trans ctotal (unpackBlock (blockWord q.w n k)) (fun _ => 0)
        · apply ctotal_congr; intro g hg
          obtain ⟨hgn, hgk, _, hp52, _, _⟩ := hprofs g hg
          by_cases hrm : isRowMatch d_row i_row g = true
          · have hgd : g.debt = d_row := by unfold isRowMatch at hrm; exact (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hrm).1).symm
            have hgi : g.i = i_row := by unfold isRowMatch at hrm; exact (Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp hrm).2).symm
            by_cases hl0 : Nat.beq (hitTab.get g.hitsIdx).length 0 = true
            · have hpart : part q.plan g = sliceOfLen q.plan d_row i_row (Nat.add n k) 0 := by
                rw [← sliceOfLen_eq_part q.plan d_row i_row g hgd hgi hp52, hgn, hgk, Nat.eq_of_beq_eq_true hl0]
              have hslf : Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 0) k_slice = false := Bool.eq_false_iff.mpr hsl
              simp only [isSliceMatch, hpart, hslf, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
            · simp only [isSliceMatch, Bool.eq_false_iff.mpr hl0, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
          · simp only [isSliceMatch, Bool.eq_false_iff.mpr hrm, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
        · exact ctotal_zero _
    · rw [if_neg hk4]; symm; rw [Nat.add_eq_left]
      trans ctotal ((unpackBlock (blockWord q.w n k)).filter
        (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g && Nat.beq (hitTab.get g.hitsIdx).length 0)) (fun _ => 0)
      · apply ctotal_congr; intro g hg
        obtain ⟨hg_u, hg_f⟩ := List.mem_filter.mp hg
        obtain ⟨_, hgk, _, _, _, _⟩ := hprofs g hg_u
        have hl0 := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp hg_f).2
        unfold resetPairF; simp [hl0, hgk, hk4]
      · exact ctotal_zero _
  have hblk1 : ∀ (clear headFlag : Bool) (P : Nat → Nat → Nat),
      ∀ n k, n + k = s → ∀ t, MTreeOk t →
        MTreeOk (addBlockLen1 q bitsY rY d_row i_row k_slice d_inc clear headFlag n k t) ∧
        evalMTree P (addBlockLen1 q bitsY rY d_row i_row k_slice d_inc clear headFlag n k t) =
          evalMTree P t + ctotal ((unpackBlock (blockWord q.w n k)).filter
            (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g &&
                      Nat.beq (hitTab.get g.hitsIdx).length 1 && (Nat.ble 49 g.hitsIdx == headFlag)))
            (fun g =>
              let a := aOfProf q.w g; let c := cOfProf q.w g; let p := g.hitsIdx
              if clear then
                P p 5 * packMAC a c (rVecBothD bitsY rY d_inc n) + P p 6 * packMAC a c (rVecTopD bitsY rY d_inc n)
              else
                (if Nat.ble 4 (k + 1) then P p 0 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 1)) else 0) +
                (if Nat.ble 4 (k + 2) then P p 1 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 2)) else 0) +
                (if Nat.ble 4 (k + 3) then P p 2 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 3)) else 0) +
                P p 3 * packMAC a c (rVecBothD bitsY rY d_inc n) +
                P p 4 * packMAC a c (rVecTopD  bitsY rY d_inc n)) := by
    intro clear headFlag P n k hnk t ht
    have hsp := blockSplit_spec q.w d_row (i_row := i_row) (n := n) (k := k) (by omega) (by omega)
    have ⟨_, hprofs⟩ := blockWord_specs q.w (n := n) (k := k) (by omega)
    by_cases hsl : Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 1) k_slice = true
    · set es : BEntry := Bool.rec (motive := fun _ => BEntry)
        (Bool.rec (motive := fun _ => BEntry) (blockSplit q.w d_row i_row n k).e1F_NH (blockSplit q.w d_row i_row n k).e1F_H headFlag)
        (Bool.rec (motive := fun _ => BEntry) (blockSplit q.w d_row i_row n k).e1T_NH (blockSplit q.w d_row i_row n k).e1T_H headFlag) d_inc
      have hes_p : bentryAll (fun p _ _ _ => p < 52) es := by
        have htr : ∀ e, bentryAll (fun p len a _ => p < 52 ∧ len = 1 ∧ a < 2 ^ 385) e → bentryAll (fun p _ _ _ => p < 52) e := by
          intro e; induction e with | nil => intro _; trivial | cons _ _ _ _ r ih => intro ⟨h1, h2⟩; exact ⟨h1.1, ih h2⟩
        cases d_inc <;> cases headFlag <;> dsimp only [es]
        · exact htr _ hsp.hb_e1F_NH.1
        · exact htr _ hsp.hb_e1F_H.1
        · exact htr _ hsp.hb_e1T_NH.1
        · exact htr _ hsp.hb_e1T_H.1
      have hsum_es : ∀ f, bentrySum f es =
          ctotal ((unpackBlock (blockWord q.w n k)).filter
            (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g &&
                      Nat.beq (hitTab.get g.hitsIdx).length 1 && (Nat.ble 49 g.hitsIdx == headFlag)))
            (fun g => f g.hitsIdx 1 (aOfProf q.w g) (cOfProf q.w g)) := by
        intro f
        have h1 : bentrySum f es =
            ctotal ((unpackBlock (blockWord q.w n k)).filter
              (fun g => isRowMatch d_row i_row g && (if d_inc then g.inc else !g.inc) &&
                        Nat.beq (hitTab.get g.hitsIdx).length 1 && (if headFlag then Nat.ble 49 g.hitsIdx else !Nat.ble 49 g.hitsIdx)))
              (fun g => f g.hitsIdx 1 (aOfProf q.w g) (cOfProf q.w g)) := by
          cases d_inc <;> cases headFlag <;> dsimp only [es] <;> simp only [Bool.false_eq_true, if_false, if_true]
          · exact hsp.he1F_NH f
          · exact hsp.he1F_H f
          · exact hsp.he1T_NH f
          · exact hsp.he1T_H f
        rw [h1, ctotal_filter, ctotal_filter]; apply ctotal_congr; intro g hg
        obtain ⟨hgn, hgk, _, hp52, _, _⟩ := hprofs g hg
        by_cases hrm : isRowMatch d_row i_row g = true
        · have hgd : g.debt = d_row := by unfold isRowMatch at hrm; exact (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hrm).1).symm
          have hgi : g.i = i_row := by unfold isRowMatch at hrm; exact (Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp hrm).2).symm
          by_cases hl1 : Nat.beq (hitTab.get g.hitsIdx).length 1 = true
          · have hpart : part q.plan g = sliceOfLen q.plan d_row i_row (Nat.add n k) 1 := by
              rw [← sliceOfLen_eq_part q.plan d_row i_row g hgd hgi hp52, hgn, hgk, Nat.eq_of_beq_eq_true hl1]
            simp only [isSliceMatch, hrm, hl1, hpart, hsl, Bool.true_and, Bool.and_true, bool_if_eq_beq]
          · simp [isSliceMatch, Bool.eq_false_iff.mpr hl1]
        · simp [isSliceMatch, Bool.eq_false_iff.mpr hrm]
      cases hes_eq : es with
      | nil =>
        rw [addBlockLen1_match_nil q bitsY rY d_row i_row k_slice d_inc clear headFlag n k t hsl hes_eq]
        refine ⟨ht, ?_⟩
        have h0 := hsum_es (fun p _ a c =>
          if clear then P p 5 * packMAC a c (rVecBothD bitsY rY d_inc n) + P p 6 * packMAC a c (rVecTopD bitsY rY d_inc n)
          else (if Nat.ble 4 (k + 1) then P p 0 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 1)) else 0) +
               (if Nat.ble 4 (k + 2) then P p 1 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 2)) else 0) +
               (if Nat.ble 4 (k + 3) then P p 2 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 3)) else 0) +
               P p 3 * packMAC a c (rVecBothD bitsY rY d_inc n) + P p 4 * packMAC a c (rVecTopD bitsY rY d_inc n))
        rw [hes_eq, bentrySum] at h0; rw [← h0, Nat.add_zero]
      | cons p0 l0 a0 c0 r0 =>
        cases clear with
        | true =>
          rw [addBlockLen1_match_cons_true q bitsY rY d_row i_row k_slice d_inc headFlag n k t p0 l0 a0 c0 r0 hsl hes_eq]
          have hspec := addBlockLen1Aux_spec P true k 0 0 0 (rVecBothD bitsY rY d_inc n) (rVecTopD bitsY rY d_inc n) es t ht hes_p
          rw [hes_eq] at hspec
          refine ⟨hspec.1, hspec.2.trans ?_⟩
          apply congrArg (fun x => evalMTree P t + x)
          rw [← hes_eq, hsum_es]
          simp only [if_true]
        | false =>
          rw [addBlockLen1_match_cons_false q bitsY rY d_row i_row k_slice d_inc headFlag n k t p0 l0 a0 c0 r0 hsl hes_eq]
          have hspec := addBlockLen1Aux_spec P false k
            (Bool.rec 0 (rVecPinD bitsY rY d_inc n (Nat.add k 1)) (Nat.ble 4 (Nat.add k 1)))
            (Bool.rec 0 (rVecPinD bitsY rY d_inc n (Nat.add k 2)) (Nat.ble 4 (Nat.add k 2)))
            (Bool.rec 0 (rVecPinD bitsY rY d_inc n (Nat.add k 3)) (Nat.ble 4 (Nat.add k 3)))
            (rVecBothD bitsY rY d_inc n) (rVecTopD bitsY rY d_inc n) es t ht hes_p
          rw [hes_eq] at hspec
          refine ⟨hspec.1, hspec.2.trans ?_⟩
          apply congrArg (fun x => evalMTree P t + x)
          rw [← hes_eq, hsum_es]
          apply ctotal_congr; intro g _
          simp only [Bool.false_eq_true, if_false, nat_add_eq]
          cases Nat.ble 4 (k + 1) <;> cases Nat.ble 4 (k + 2) <;> cases Nat.ble 4 (k + 3) <;>
            simp only [Bool.false_eq_true, if_false, if_true]
    · unfold addBlockLen1; rw [bool_rec_eq, if_neg hsl]; refine ⟨ht, ?_⟩
      symm; rw [Nat.add_eq_left, ctotal_filter]
      trans ctotal (unpackBlock (blockWord q.w n k)) (fun _ => 0)
      · apply ctotal_congr; intro g hg
        obtain ⟨hgn, hgk, _, hp52, _, _⟩ := hprofs g hg
        by_cases hrm : isRowMatch d_row i_row g = true
        · have hgd : g.debt = d_row := by unfold isRowMatch at hrm; exact (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hrm).1).symm
          have hgi : g.i = i_row := by unfold isRowMatch at hrm; exact (Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp hrm).2).symm
          by_cases hl1 : Nat.beq (hitTab.get g.hitsIdx).length 1 = true
          · have hpart : part q.plan g = sliceOfLen q.plan d_row i_row (Nat.add n k) 1 := by
              rw [← sliceOfLen_eq_part q.plan d_row i_row g hgd hgi hp52, hgn, hgk, Nat.eq_of_beq_eq_true hl1]
            have hslf : Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 1) k_slice = false := Bool.eq_false_iff.mpr hsl
            simp only [isSliceMatch, hpart, hslf, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
          · simp only [isSliceMatch, Bool.eq_false_iff.mpr hl1, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
        · simp only [isSliceMatch, Bool.eq_false_iff.mpr hrm, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
      · exact ctotal_zero _
  have hblk2 : ∀ (clear headFlag : Bool) (P : Nat → Nat → Nat),
      ∀ n k, n + k = s → ∀ t, MTreeOk t →
        MTreeOk (addBlockLen2 q bitsY rY d_row i_row k_slice d_inc clear headFlag n k t) ∧
        evalMTree P (addBlockLen2 q bitsY rY d_row i_row k_slice d_inc clear headFlag n k t) =
          evalMTree P t + ctotal ((unpackBlock (blockWord q.w n k)).filter
            (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g &&
                      Nat.ble 2 (hitTab.get g.hitsIdx).length && (Nat.ble 49 g.hitsIdx == headFlag)))
            (fun g =>
              let a := aOfProf q.w g; let c := cOfProf q.w g; let p := g.hitsIdx
              let len := (hitTab.get p).length
              if clear then P p 2 * packMAC a c (rVecCutD bitsY rY d_inc n)
              else P p 0 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 2 * len)) +
                   P p 1 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 3 * len))) := by
    intro clear headFlag P n k hnk t ht
    have hsp := blockSplit_spec q.w d_row (i_row := i_row) (n := n) (k := k) (by omega) (by omega)
    have ⟨_, hprofs⟩ := blockWord_specs q.w (n := n) (k := k) (by omega)
    have hslice_ge2 : ∀ len, 2 ≤ len →
        sliceOfLen q.plan d_row i_row (Nat.add n k) len =
          if len = 2 then sliceOfLen q.plan d_row i_row (Nat.add n k) 2
          else sliceOfLen q.plan d_row i_row (Nat.add n k) 3 := fun len hl2 => by
      unfold sliceOfLen
      have h0 : Nat.beq len 0 = false := Bool.eq_false_iff.mpr (fun h => by have := Nat.eq_of_beq_eq_true h; omega)
      by_cases h2 : len = 2
      · subst h2; simp
      · have h3 : 3 ≤ len := by omega
        have h2f : Nat.beq len 2 = false := Bool.eq_false_iff.mpr (fun h => h2 (Nat.eq_of_beq_eq_true h))
        have h3t : Nat.ble 3 len = true := Nat.ble_eq_true_of_le h3
        rw [if_neg h2, h0, h2f, h3t]; rfl
    by_cases hma : Bool.rec (Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 3) k_slice) true
        (Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 2) k_slice) = true
    · set es : BEntry := Bool.rec (motive := fun _ => BEntry)
        (Bool.rec (motive := fun _ => BEntry) (blockSplit q.w d_row i_row n k).e2F_NH (blockSplit q.w d_row i_row n k).e2F_H headFlag)
        (Bool.rec (motive := fun _ => BEntry) (blockSplit q.w d_row i_row n k).e2T_NH (blockSplit q.w d_row i_row n k).e2T_H headFlag) d_inc
      have hes_p : bentryAll (fun p _ _ _ => p < 52) es := by
        have htr : ∀ e, bentryAll (fun p len a _ => p < 52 ∧ 2 ≤ len ∧ len ≤ 7 ∧ a < 2 ^ 385) e → bentryAll (fun p _ _ _ => p < 52) e := by
          intro e; induction e with | nil => intro _; trivial | cons _ _ _ _ r ih => intro ⟨h1, h2⟩; exact ⟨h1.1, ih h2⟩
        cases d_inc <;> cases headFlag <;> dsimp only [es]
        · exact htr _ hsp.hb_e2F_NH.1
        · exact htr _ hsp.hb_e2F_H.1
        · exact htr _ hsp.hb_e2T_NH.1
        · exact htr _ hsp.hb_e2T_H.1
      have hsum_es : ∀ (f : Nat → Nat → Nat → Nat → Nat),
          bentrySum (fun p len a c => if Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) len) k_slice = true then f p len a c else 0) es =
          ctotal ((unpackBlock (blockWord q.w n k)).filter
            (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g &&
                      Nat.ble 2 (hitTab.get g.hitsIdx).length && (Nat.ble 49 g.hitsIdx == headFlag)))
            (fun g => f g.hitsIdx (hitTab.get g.hitsIdx).length (aOfProf q.w g) (cOfProf q.w g)) := by
        intro f
        have h1 : bentrySum (fun p len a c => if Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) len) k_slice = true then f p len a c else 0) es =
            ctotal ((unpackBlock (blockWord q.w n k)).filter
              (fun g => isRowMatch d_row i_row g && (if d_inc then g.inc else !g.inc) &&
                        Nat.ble 2 (hitTab.get g.hitsIdx).length && (if headFlag then Nat.ble 49 g.hitsIdx else !Nat.ble 49 g.hitsIdx)))
              (fun g => if Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) (hitTab.get g.hitsIdx).length) k_slice = true
                        then f g.hitsIdx (hitTab.get g.hitsIdx).length (aOfProf q.w g) (cOfProf q.w g) else 0) := by
          cases d_inc <;> cases headFlag <;> dsimp only [es] <;> simp only [Bool.false_eq_true, if_false, if_true]
          · exact hsp.he2F_NH _
          · exact hsp.he2F_H _
          · exact hsp.he2T_NH _
          · exact hsp.he2T_H _
        rw [h1, ctotal_filter, ctotal_filter]; apply ctotal_congr; intro g hg
        obtain ⟨hgn, hgk, _, hp52, _, _⟩ := hprofs g hg
        by_cases hrm : isRowMatch d_row i_row g = true
        · have hgd : g.debt = d_row := by unfold isRowMatch at hrm; exact (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hrm).1).symm
          have hgi : g.i = i_row := by unfold isRowMatch at hrm; exact (Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp hrm).2).symm
          have hpart : part q.plan g = sliceOfLen q.plan d_row i_row (Nat.add n k) (hitTab.get g.hitsIdx).length := by
            rw [← sliceOfLen_eq_part q.plan d_row i_row g hgd hgi hp52, hgn, hgk]
          simp only [isSliceMatch, hrm, hpart, Bool.true_and, bool_if_eq_beq]
          by_cases hinc : (g.inc == d_inc) = true
          · by_cases hlen2 : Nat.ble 2 (hitTab.get g.hitsIdx).length = true
            · by_cases hp49 : (Nat.ble 49 g.hitsIdx == headFlag) = true
              · simp [hinc, hlen2, hp49]
              · simp [hinc, hlen2, Bool.eq_false_iff.mpr hp49]
            · simp [hinc, Bool.eq_false_iff.mpr hlen2]
          · simp [Bool.eq_false_iff.mpr hinc]
        · simp [isSliceMatch, Bool.eq_false_iff.mpr hrm]
      cases hes_eq : es with
      | nil =>
        rw [addBlockLen2_match_nil q bitsY rY d_row i_row k_slice d_inc clear headFlag n k t hma hes_eq]
        refine ⟨ht, ?_⟩
        have h0 := hsum_es (fun p len a c =>
          if clear then P p 2 * packMAC a c (rVecCutD bitsY rY d_inc n)
          else P p 0 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 2 * len)) +
               P p 1 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 3 * len)))
        rw [hes_eq, bentrySum] at h0; rw [← h0, Nat.add_zero]
      | cons p0 l0 a0 c0 r0 =>
        rw [addBlockLen2_match_cons q bitsY rY d_row i_row k_slice d_inc clear headFlag n k t p0 l0 a0 c0 r0 hma hes_eq]
        have hspec := addBlockLen2Aux_spec P q.plan d_row i_row k_slice clear bitsY rY d_inc n k (Nat.add n k)
          (Bool.rec 0 (rVecCutD bitsY rY d_inc n) clear) es t ht hes_p
        rw [hes_eq] at hspec
        refine ⟨hspec.1, hspec.2.trans ?_⟩
        apply congrArg (fun x => evalMTree P t + x)
        rw [← hes_eq]
        cases clear
        · simp only [Bool.false_eq_true, if_false, nat_add_eq, nat_mul_eq]
          exact hsum_es (fun p len a c => P p 0 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 2 * len)) + P p 1 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 3 * len)))
        · simp only [if_true]
          exact hsum_es (fun p _ a c => P p 2 * packMAC a c (rVecCutD bitsY rY d_inc n))
    · unfold addBlockLen2; dsimp only; rw [bool_rec_eq, if_neg hma]; refine ⟨ht, ?_⟩
      have hne2 : Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 2) k_slice = false := by
        rw [bool_rec_eq] at hma; cases h2 : Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 2) k_slice
        · rfl
        · exfalso; rw [h2, if_pos rfl] at hma; exact hma rfl
      have hne3 : Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 3) k_slice = false := by
        rw [bool_rec_eq, hne2, if_neg Bool.false_ne_true] at hma; exact Bool.eq_false_iff.mpr hma
      symm; rw [Nat.add_eq_left, ctotal_filter]
      trans ctotal (unpackBlock (blockWord q.w n k)) (fun _ => 0)
      · apply ctotal_congr; intro g hg
        obtain ⟨hgn, hgk, _, hp52, _, _⟩ := hprofs g hg
        by_cases hrm : isRowMatch d_row i_row g = true
        · have hgd : g.debt = d_row := by unfold isRowMatch at hrm; exact (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hrm).1).symm
          have hgi : g.i = i_row := by unfold isRowMatch at hrm; exact (Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp hrm).2).symm
          by_cases hl2 : Nat.ble 2 (hitTab.get g.hitsIdx).length = true
          · have hpart : part q.plan g = sliceOfLen q.plan d_row i_row (Nat.add n k) (hitTab.get g.hitsIdx).length := by
              rw [← sliceOfLen_eq_part q.plan d_row i_row g hgd hgi hp52, hgn, hgk]
            rw [hslice_ge2 _ (Nat.le_of_ble_eq_true hl2)] at hpart
            split at hpart
            · simp only [isSliceMatch, hpart, hne2, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
            · simp only [isSliceMatch, hpart, hne3, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
          · simp only [isSliceMatch, Bool.eq_false_iff.mpr hl2, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
        · simp only [isSliceMatch, Bool.eq_false_iff.mpr hrm, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
      · exact ctotal_zero _
  -- Combine u0, f1NH, f1H, f2NH, f2H into exact packed resetPairF, and t1NH..t2H into resetPairT
  have hu0_eq : bucketLen0 q bitsY rY d_row i_row k_slice d_inc r =
      foldBlocksS s (fun n k acc =>
        ctotal ((unpackBlock (blockWord q.w n k)).filter
          (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g && Nat.beq (hitTab.get g.hitsIdx).length 0))
          (fun g => (resetPairF O q.w bitsY rY d_inc g).1 + (resetPairF O q.w bitsY rY d_inc g).2 * 2 ^ 5760) + acc) 0 := by
    unfold bucketLen0; rw [bindN_eq]
    have hlin := foldBlocksS_linear s
      (fun n k => ctotal ((unpackBlock (blockWord q.w n k)).filter
        (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g && Nat.beq (hitTab.get g.hitsIdx).length 0))
        (fun g => (resetPairF O q.w bitsY rY d_inc g).1 + (resetPairF O q.w bitsY rY d_inc g).2 * 2 ^ 5760))
      (fun n k acc => addBlockLen0 q bitsY rY d_row i_row k_slice d_inc n k acc)
      id 0 (fun n k a hnk => hblk0 n k hnk a)
    dsimp only [id] at hlin; rw [Nat.zero_add] at hlin; exact hlin
  have hb1_eq : ∀ (clear headFlag : Bool) (P : Nat → Nat → Nat),
      evalBChunkSpec P (bucketLen1 q bitsY rY d_row i_row k_slice d_inc r clear headFlag) =
      foldBlocksS s (fun n k acc =>
        ctotal ((unpackBlock (blockWord q.w n k)).filter
          (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g &&
                    Nat.beq (hitTab.get g.hitsIdx).length 1 && (Nat.ble 49 g.hitsIdx == headFlag)))
          (fun g =>
            let a := aOfProf q.w g; let c := cOfProf q.w g; let p := g.hitsIdx
            if clear then P p 5 * packMAC a c (rVecBothD bitsY rY d_inc n) + P p 6 * packMAC a c (rVecTopD bitsY rY d_inc n)
            else (if Nat.ble 4 (k + 1) then P p 0 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 1)) else 0) +
                 (if Nat.ble 4 (k + 2) then P p 1 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 2)) else 0) +
                 (if Nat.ble 4 (k + 3) then P p 2 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 3)) else 0) +
                 P p 3 * packMAC a c (rVecBothD bitsY rY d_inc n) + P p 4 * packMAC a c (rVecTopD bitsY rY d_inc n)) + acc) 0 := by
    intro clear headFlag P
    rw [checkedBucket1 q bitsY rY d_row i_row k_slice d_inc r clear headFlag hs6, evalBChunkSpec_mtreeToBChunk]
    have hlin := foldBlocksS_ok_linear s hs6 P
      (fun n k => ctotal ((unpackBlock (blockWord q.w n k)).filter
        (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g &&
                  Nat.beq (hitTab.get g.hitsIdx).length 1 && (Nat.ble 49 g.hitsIdx == headFlag)))
        (fun g =>
          let a := aOfProf q.w g; let c := cOfProf q.w g; let p := g.hitsIdx
          if clear then P p 5 * packMAC a c (rVecBothD bitsY rY d_inc n) + P p 6 * packMAC a c (rVecTopD bitsY rY d_inc n)
          else (if Nat.ble 4 (k + 1) then P p 0 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 1)) else 0) +
               (if Nat.ble 4 (k + 2) then P p 1 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 2)) else 0) +
               (if Nat.ble 4 (k + 3) then P p 2 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 3)) else 0) +
               P p 3 * packMAC a c (rVecBothD bitsY rY d_inc n) + P p 4 * packMAC a c (rVecTopD bitsY rY d_inc n)))
      (fun n k t => addBlockLen1 q bitsY rY d_row i_row k_slice d_inc clear headFlag n k t)
      .nil trivial (fun n k t hnk ht => hblk1 clear headFlag P n k hnk t ht)
    rw [evalMTree, Nat.zero_add] at hlin; exact hlin
  have hb2_eq : ∀ (clear headFlag : Bool) (P : Nat → Nat → Nat),
      evalBChunkSpec P (bucketLen2 q bitsY rY d_row i_row k_slice d_inc r clear headFlag) =
      foldBlocksS s (fun n k acc =>
        ctotal ((unpackBlock (blockWord q.w n k)).filter
          (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g &&
                    Nat.ble 2 (hitTab.get g.hitsIdx).length && (Nat.ble 49 g.hitsIdx == headFlag)))
          (fun g =>
            let a := aOfProf q.w g; let c := cOfProf q.w g; let p := g.hitsIdx
            let len := (hitTab.get p).length
            if clear then P p 2 * packMAC a c (rVecCutD bitsY rY d_inc n)
            else P p 0 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 2 * len)) +
                 P p 1 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 3 * len))) + acc) 0 := by
    intro clear headFlag P
    rw [checkedBucket2 q bitsY rY d_row i_row k_slice d_inc r clear headFlag hs6, evalBChunkSpec_mtreeToBChunk]
    have hlin := foldBlocksS_ok_linear s hs6 P
      (fun n k => ctotal ((unpackBlock (blockWord q.w n k)).filter
        (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g &&
                  Nat.ble 2 (hitTab.get g.hitsIdx).length && (Nat.ble 49 g.hitsIdx == headFlag)))
        (fun g =>
          let a := aOfProf q.w g; let c := cOfProf q.w g; let p := g.hitsIdx
          let len := (hitTab.get p).length
          if clear then P p 2 * packMAC a c (rVecCutD bitsY rY d_inc n)
          else P p 0 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 2 * len)) +
               P p 1 * packMAC a c (rVecPinD bitsY rY d_inc n (k + 3 * len))))
      (fun n k t => addBlockLen2 q bitsY rY d_row i_row k_slice d_inc clear headFlag n k t)
      .nil trivial (fun n k t hnk ht => hblk2 clear headFlag P n k hnk t ht)
    rw [evalMTree, Nat.zero_add] at hlin; exact hlin
  -- Sum the 5 (resp 4) foldBlocksS sums into `packs 5760`
  have hmergeF :
      Nat.add (bucketLen0 q bitsY rY d_row i_row k_slice d_inc r)
        (Nat.add (evalBChunkSpec O.P1NH (bucketLen1 q bitsY rY d_row i_row k_slice d_inc r false false))
        (Nat.add (evalBChunkSpec O.P1H  (bucketLen1 q bitsY rY d_row i_row k_slice d_inc r false true))
        (Nat.add (evalBChunkSpec O.P2NH (bucketLen2 q bitsY rY d_row i_row k_slice d_inc r false false))
                 (evalBChunkSpec O.P2H  (bucketLen2 q bitsY rY d_row i_row k_slice d_inc r false true))))) =
      foldBlocksS s (fun n k acc =>
        ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc))
          (fun g => (resetPairF O q.w bitsY rY d_inc g).1 + (resetPairF O q.w bitsY rY d_inc g).2 * 2 ^ 5760) + acc) 0 := by
    rw [hu0_eq, hb1_eq false false O.P1NH, hb1_eq false true O.P1H, hb2_eq false false O.P2NH, hb2_eq false true O.P2H]
    simp only [nat_add_eq, ← foldBlocksS_add]
    apply foldBlocksS_congr; intro n k hnk
    have ⟨_, hprofs⟩ := blockWord_specs q.w (n := n) (k := k) (by omega)
    simp only [ctotal_filter, ← ctotal_add]
    apply ctotal_congr; intro g hg
    obtain ⟨hgn, hgk, _, _, _, _⟩ := hprofs g hg
    by_cases hm : isSliceMatch q.plan d_row i_row k_slice d_inc g = true
    · simp only [hm, Bool.true_and]
      cases hlen : (hitTab.get g.hitsIdx).length with
      | zero =>
        simp only [Nat.beq_refl, show Nat.beq 0 1 = false from rfl, show Nat.ble 2 0 = false from rfl,
                   Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.false_and, if_true, if_false]
        exact add5_0 _
      | succ m =>
        cases m with
        | zero =>
          cases hp49 : Nat.ble 49 g.hitsIdx
          · simp only [show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl,
                       show Nat.ble 2 1 = false from rfl, Bool.false_eq_true, if_true, if_false,
                       Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, beq_self_eq_true,
                       show (false == true) = false from rfl]
            rw [add5_1]
            unfold resetPairF; simp only [hlen, show (1 : Nat) ≠ 0 by decide, Bool.false_eq_true, if_false, if_true, hp49, hgn, hgk]
            exact mergeF_len1_alg (aOfProf q.w g) (cOfProf q.w g)
              (O.P1NH g.hitsIdx 0) (O.P1NH g.hitsIdx 1) (O.P1NH g.hitsIdx 2) (O.P1NH g.hitsIdx 3) (O.P1NH g.hitsIdx 4)
              (rVecPinD bitsY rY d_inc n (k + 1)) (rVecPinD bitsY rY d_inc n (k + 2)) (rVecPinD bitsY rY d_inc n (k + 3))
              (rVecBothD bitsY rY d_inc n) (rVecTopD bitsY rY d_inc n)
              (Nat.ble 4 (k + 1)) (Nat.ble 4 (k + 2)) (Nat.ble 4 (k + 3))
          · simp only [show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl,
                       show Nat.ble 2 1 = false from rfl, Bool.false_eq_true, if_true, if_false,
                       Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, beq_self_eq_true,
                       show (true == false) = false from rfl]
            rw [add5_2]
            unfold resetPairF; simp only [hlen, show (1 : Nat) ≠ 0 by decide, Bool.false_eq_true, if_false, if_true, hp49, hgn, hgk]
            exact mergeF_len1_alg (aOfProf q.w g) (cOfProf q.w g)
              (O.P1H g.hitsIdx 0) (O.P1H g.hitsIdx 1) (O.P1H g.hitsIdx 2) (O.P1H g.hitsIdx 3) (O.P1H g.hitsIdx 4)
              (rVecPinD bitsY rY d_inc n (k + 1)) (rVecPinD bitsY rY d_inc n (k + 2)) (rVecPinD bitsY rY d_inc n (k + 3))
              (rVecBothD bitsY rY d_inc n) (rVecTopD bitsY rY d_inc n)
              (Nat.ble 4 (k + 1)) (Nat.ble 4 (k + 2)) (Nat.ble 4 (k + 3))
        | succ m =>
          have hlen' : (hitTab.get g.hitsIdx).length = m + 2 := hlen
          have h2 : Nat.ble 2 (m + 2) = true := Nat.ble_eq_true_of_le (by omega)
          have h0 : Nat.beq (m + 2) 0 = false := Bool.eq_false_iff.mpr (fun h => by have := Nat.eq_of_beq_eq_true h; omega)
          have h1 : Nat.beq (m + 2) 1 = false := Bool.eq_false_iff.mpr (fun h => by have := Nat.eq_of_beq_eq_true h; omega)
          cases hp49 : Nat.ble 49 g.hitsIdx
          · simp only [hlen', h0, h1, h2, Bool.false_eq_true, if_true, if_false,
                       Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, beq_self_eq_true,
                       show (false == true) = false from rfl]
            rw [add5_3]
            unfold resetPairF; simp only [hlen', show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega, Bool.false_eq_true, if_false, if_true, hp49, hgn, hgk]
            exact mergeF_len2_alg (aOfProf q.w g) (cOfProf q.w g) (O.P2NH g.hitsIdx 0) (O.P2NH g.hitsIdx 1)
              (rVecPinD bitsY rY d_inc n (k + 2 * (m + 2))) (rVecPinD bitsY rY d_inc n (k + 3 * (m + 2)))
          · simp only [hlen', h0, h1, h2, Bool.false_eq_true, if_true, if_false,
                       Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, beq_self_eq_true,
                       show (true == false) = false from rfl]
            rw [add5_4]
            unfold resetPairF; simp only [hlen', show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega, Bool.false_eq_true, if_false, if_true, hp49, hgn, hgk]
            exact mergeF_len2_alg (aOfProf q.w g) (cOfProf q.w g) (O.P2H g.hitsIdx 0) (O.P2H g.hitsIdx 1)
              (rVecPinD bitsY rY d_inc n (k + 2 * (m + 2))) (rVecPinD bitsY rY d_inc n (k + 3 * (m + 2)))
    · simp only [Bool.eq_false_iff.mpr hm, Bool.false_and, Bool.false_eq_true, if_false]
  have hmergeT :
      Nat.add (evalBChunkSpec O.P1NH (bucketLen1 q bitsY rY d_row i_row k_slice d_inc r true false))
        (Nat.add (evalBChunkSpec O.P1H  (bucketLen1 q bitsY rY d_row i_row k_slice d_inc r true true))
        (Nat.add (evalBChunkSpec O.P2NH (bucketLen2 q bitsY rY d_row i_row k_slice d_inc r true false))
                 (evalBChunkSpec O.P2H  (bucketLen2 q bitsY rY d_row i_row k_slice d_inc r true true)))) =
      foldBlocksS s (fun n k acc =>
        ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc))
          (fun g => (resetPairT O q.w bitsY rY d_inc g).1 + (resetPairT O q.w bitsY rY d_inc g).2 * 2 ^ 5760) + acc) 0 := by
    rw [hb1_eq true false O.P1NH, hb1_eq true true O.P1H, hb2_eq true false O.P2NH, hb2_eq true true O.P2H]
    simp only [nat_add_eq, ← foldBlocksS_add]
    apply foldBlocksS_congr; intro n k hnk
    have ⟨_, hprofs⟩ := blockWord_specs q.w (n := n) (k := k) (by omega)
    simp only [ctotal_filter, ← ctotal_add]
    apply ctotal_congr; intro g hg
    obtain ⟨hgn, hgk, _, _, _, _⟩ := hprofs g hg
    by_cases hm : isSliceMatch q.plan d_row i_row k_slice d_inc g = true
    · simp only [hm, Bool.true_and]
      cases hlen : (hitTab.get g.hitsIdx).length with
      | zero =>
        unfold resetPairT
        simp only [hlen, if_true, show Nat.beq 0 1 = false from rfl, show Nat.ble 2 0 = false from rfl,
                   Bool.false_eq_true, Bool.and_false, Bool.false_and, if_false, Nat.zero_mul]
      | succ m =>
        cases m with
        | zero =>
          cases hp49 : Nat.ble 49 g.hitsIdx
          · simp only [show Nat.beq 1 1 = true from rfl, show Nat.ble 2 1 = false from rfl,
                       Bool.false_eq_true, if_true, if_false, Bool.true_and, Bool.false_and,
                       Bool.and_true, Bool.and_false, beq_self_eq_true,
                       show (false == true) = false from rfl]
            rw [add4_0]
            unfold resetPairT; simp only [hlen, show (1 : Nat) ≠ 0 by decide, Bool.false_eq_true, if_false, if_true, hp49, hgn]
            exact mergeT_len1_alg (aOfProf q.w g) (cOfProf q.w g) (O.P1NH g.hitsIdx 5) (O.P1NH g.hitsIdx 6)
              (rVecBothD bitsY rY d_inc n) (rVecTopD bitsY rY d_inc n)
          · simp only [show Nat.beq 1 1 = true from rfl, show Nat.ble 2 1 = false from rfl,
                       Bool.false_eq_true, if_true, if_false, Bool.true_and, Bool.false_and,
                       Bool.and_true, Bool.and_false, beq_self_eq_true,
                       show (true == false) = false from rfl]
            rw [add4_1]
            unfold resetPairT; simp only [hlen, show (1 : Nat) ≠ 0 by decide, Bool.false_eq_true, if_false, if_true, hp49, hgn]
            exact mergeT_len1_alg (aOfProf q.w g) (cOfProf q.w g) (O.P1H g.hitsIdx 5) (O.P1H g.hitsIdx 6)
              (rVecBothD bitsY rY d_inc n) (rVecTopD bitsY rY d_inc n)
        | succ m =>
          have hlen' : (hitTab.get g.hitsIdx).length = m + 2 := hlen
          have h2 : Nat.ble 2 (m + 2) = true := Nat.ble_eq_true_of_le (by omega)
          have h1 : Nat.beq (m + 2) 1 = false := Bool.eq_false_iff.mpr (fun h => by have := Nat.eq_of_beq_eq_true h; omega)
          cases hp49 : Nat.ble 49 g.hitsIdx
          · simp only [hlen', h1, h2, Bool.false_eq_true, if_true, if_false, Bool.true_and, Bool.false_and,
                       Bool.and_true, Bool.and_false, beq_self_eq_true,
                       show (false == true) = false from rfl]
            rw [add4_2]
            unfold resetPairT; simp only [hlen', show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega, Bool.false_eq_true, if_false, if_true, hp49, hgn]
            exact mergeT_len2_alg (aOfProf q.w g) (cOfProf q.w g) (O.P2NH g.hitsIdx 2) (rVecCutD bitsY rY d_inc n)
          · simp only [hlen', h1, h2, Bool.false_eq_true, if_true, if_false, Bool.true_and, Bool.false_and,
                       Bool.and_true, Bool.and_false, beq_self_eq_true,
                       show (true == false) = false from rfl]
            rw [add4_3]
            unfold resetPairT; simp only [hlen', show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega, Bool.false_eq_true, if_false, if_true, hp49, hgn]
            exact mergeT_len2_alg (aOfProf q.w g) (cOfProf q.w g) (O.P2H g.hitsIdx 2) (rVecCutD bitsY rY d_inc n)
    · simp only [Bool.eq_false_iff.mpr hm, Bool.false_and, Bool.false_eq_true, if_false]
  -- Prove `packs 5760` for both uF and uT!
  have hlt_blk : ∀ (isT : Bool) n k, n + k = s →
      ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc))
        (fun g => if isT then (resetPairT O q.w bitsY rY d_inc g).1 else (resetPairF O q.w bitsY rY d_inc g).1) < 2 ^ 5709 := by
    intro isT n k hnk
    obtain ⟨hlen_lt, hprofs⟩ := blockWord_specs q.w (n := n) (k := k) (by omega)
    have hle := ctotal_le_mul (xs := (unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc))
      (f := fun g => if isT then (resetPairT O q.w bitsY rY d_inc g).1 else (resetPairF O q.w bitsY rY d_inc g).1)
      (B := 2 ^ 5698) (fun g hg => by
        obtain ⟨hg_u, hg_f⟩ := List.mem_filter.mp hg
        obtain ⟨hgn, hgk, _, hp52, hlen7, hbase⟩ := hprofs g hg_u
        have hgi : g.i = i_row := by
          unfold isSliceMatch isRowMatch at hg_f
          exact (Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hg_f).1).1).2).symm
        have ha_lt : aOfProf q.w g < 2 ^ 385 := by
          obtain ⟨ha_eq, _, hlt⟩ := k0_k1_fast_eq q.w (i_row := i_row) (n := n) (k := k) (by omega) (by omega) g hgn hgk hgi hbase
          unfold aOfProf; rw [hgn, hgk, hgi, ← ha_eq]; exact hlt
        have hb := reset_local_bounds hO hb15 hb16 g (by omega) hp52 hlen7 ha_lt
        cases isT
        · simp only [Bool.false_eq_true, if_false]; exact Nat.le_of_lt hb.1
        · simp only [if_true]; exact Nat.le_of_lt hb.2.1)
    have hfl : ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)).length < 2 ^ 11 :=
      Nat.lt_of_le_of_lt (List.length_filter_le _ _) hlen_lt
    calc _ ≤ _ * 2 ^ 5698 := hle
      _ < 2 ^ 11 * 2 ^ 5698 := Nat.mul_lt_mul_of_pos_right hfl (Nat.two_pow_pos 5698)
      _ = 2 ^ 5709 := by rw [← Nat.pow_add]
  have hsum_lt : ∀ isT : Bool, foldBlocksS s (fun n k acc =>
      ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc))
        (fun g => if isT then (resetPairT O q.w bitsY rY d_inc g).1 else (resetPairF O q.w bitsY rY d_inc g).1) + acc) 0 < 2 ^ 5760 := by
    intro isT
    have h7 := foldBlocksS_lt s (2 ^ 5709) hs6 (fun n k hnk => hlt_blk isT n k hnk) (Nat.two_pow_pos 5709)
    have h78 : 7 * 2 ^ 5709 ≤ 8 * 2 ^ 5709 := Nat.mul_le_mul_right _ (by decide)
    have h8 : 8 * 2 ^ 5709 = 2 ^ 5712 := by change 2 ^ 3 * 2 ^ 5709 = 2 ^ 5712; rw [← Nat.pow_add]
    exact Nat.lt_of_lt_of_le h7 (Nat.le_trans h78 (h8 ▸ Nat.pow_le_pow_right (by decide) (by decide)))
  have hpkF : packs 5760
      (foldBlocksS s (fun n k acc => ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (fun g => (resetPairF O q.w bitsY rY d_inc g).1) + acc) 0)
      (foldBlocksS s (fun n k acc => ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (fun g => (resetPairF O q.w bitsY rY d_inc g).2) + acc) 0)
      (Nat.add (bucketLen0 q bitsY rY d_row i_row k_slice d_inc r)
        (Nat.add (evalBChunkSpec O.P1NH (bucketLen1 q bitsY rY d_row i_row k_slice d_inc r false false))
        (Nat.add (evalBChunkSpec O.P1H  (bucketLen1 q bitsY rY d_row i_row k_slice d_inc r false true))
        (Nat.add (evalBChunkSpec O.P2NH (bucketLen2 q bitsY rY d_row i_row k_slice d_inc r false false))
                 (evalBChunkSpec O.P2H  (bucketLen2 q bitsY rY d_row i_row k_slice d_inc r false true)))))) := by
    refine ⟨hmergeF.trans (foldBlocksS_packs_eq (2 ^ 5760) s
      (fun n k => (unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc))
      (fun g => (resetPairF O q.w bitsY rY d_inc g).1) (fun g => (resetPairF O q.w bitsY rY d_inc g).2)), hsum_lt false⟩
  have hpkT : packs 5760
      (foldBlocksS s (fun n k acc => ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (fun g => (resetPairT O q.w bitsY rY d_inc g).1) + acc) 0)
      (foldBlocksS s (fun n k acc => ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (fun g => (resetPairT O q.w bitsY rY d_inc g).2) + acc) 0)
      (Nat.add (evalBChunkSpec O.P1NH (bucketLen1 q bitsY rY d_row i_row k_slice d_inc r true false))
        (Nat.add (evalBChunkSpec O.P1H  (bucketLen1 q bitsY rY d_row i_row k_slice d_inc r true true))
        (Nat.add (evalBChunkSpec O.P2NH (bucketLen2 q bitsY rY d_row i_row k_slice d_inc r true false))
                 (evalBChunkSpec O.P2H  (bucketLen2 q bitsY rY d_row i_row k_slice d_inc r true true))))) :=
    ⟨hmergeT.trans (foldBlocksS_packs_eq (2 ^ 5760) s
      (fun n k => (unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc))
      (fun g => (resetPairT O q.w bitsY rY d_inc g).1) (fun g => (resetPairT O q.w bitsY rY d_inc g).2)), hsum_lt true⟩
  rw [dotStock_packs hpkF, dotStock_packs hpkT]
  simp only [← foldBlocksS_mul, ← foldBlocksS_add]
  apply foldBlocksS_congr; intro n k _
  simp only [← ctotal_mul_left, ← ctotal_add]

private theorem evalRPlanOracle_addRPlanStep (q : Stage) (bitsY : Nat) (rY : Tab Nat)
    (d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool) (F : Frame) (O : Oracle)
    (hb15 : 15 ≤ bitsY) (hb16 : bitsY ≤ 16) (hO : OracleMatches q bitsY rY i_row d_inc F O)
    (r : Nat) (rest : RPlan) :
    evalRPlanOracle O (addRPlanStep q bitsY rY d_row i_row k_slice d_inc r rest) =
      (if i_row + r ≤ 6 then
        foldBlocksS (i_row + r) (fun n k acc =>
          ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc))
            (fun g =>
              let rF := resetPairF O q.w bitsY rY d_inc g
              let rT := resetPairT O q.w bitsY rY d_inc g
              ((O.S r false).1 * rF.1 + (O.S r false).2 * rF.2) +
              ((O.S r true).1  * rT.1 + (O.S r true).2  * rT.2)) + acc) 0
       else 0) + evalRPlanOracle O rest := by
  unfold addRPlanStep; rw [bool_rec_eq]
  by_cases hle : Nat.ble (Nat.add i_row r) 6 = true
  · have hs : i_row + r ≤ 6 := Nat.le_of_ble_eq_true hle
    rw [if_pos hle, if_pos hs, bool_rec_eq]
    have hstep := evalRPlan_step_eq q bitsY rY d_row i_row k_slice d_inc F O hb15 hb16 hO hs
    dsimp only at hstep
    split
    · next hemp =>
      -- All 9 buckets empty => uF = 0 and uT = 0 => hstep LHS = 0!
      have he : ∀ (c1 c2 : Bool), Bool.rec false c2 c1 = true → c1 = true ∧ c2 = true := fun c1 c2 h => by
        cases c1 <;> simp_all
      obtain ⟨h0, hemp⟩ := he _ _ hemp; obtain ⟨h1, hemp⟩ := he _ _ hemp; obtain ⟨h2, hemp⟩ := he _ _ hemp
      obtain ⟨h3, hemp⟩ := he _ _ hemp; obtain ⟨h4, hemp⟩ := he _ _ hemp; obtain ⟨h5, hemp⟩ := he _ _ hemp
      obtain ⟨h6, hemp⟩ := he _ _ hemp; obtain ⟨h7, h8⟩ := he _ _ hemp
      rw [Nat.eq_of_beq_eq_true h0, bchunkIsNil_zero O.P1NH h1, bchunkIsNil_zero O.P1H h2,
          bchunkIsNil_zero O.P2NH h3, bchunkIsNil_zero O.P2H h4,
          bchunkIsNil_zero O.P1NH h5, bchunkIsNil_zero O.P1H h6,
          bchunkIsNil_zero O.P2NH h7, bchunkIsNil_zero O.P2H h8] at hstep
      simp only [nat_add_eq, Nat.add_zero, dotStock_zero] at hstep
      rw [← hstep, Nat.zero_add]
    · dsimp only; rw [evalRPlanOracle_step, nat_add_eq, nat_add_eq, hstep]; rfl
  · have hgt : ¬(i_row + r ≤ 6) := fun h => hle (Nat.ble_eq_true_of_le h)
    rw [if_neg hle, if_neg hgt, Nat.zero_add]

private theorem addBlockLocalLen1_cons (n k rv kind p len a c : Nat) (rest : BEntry) (t : LTree) :
    addBlockLocalLen1 n k rv kind (.cons p len a c rest) t =
      bindN (Nat.add a (Nat.shiftLeft c 1024)) fun ac =>
      let t1 := Bool.rec
        (bindN (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) (Nat.add k 1))) fun dk1 =>
          addLTree dk1 rv kind p 0 ac t) t (Nat.ble 4 (Nat.add k 1))
      let t2 := Bool.rec
        (bindN (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) (Nat.add k 2))) fun dk2 =>
          addLTree dk2 rv kind p 1 ac t1) t1 (Nat.ble 4 (Nat.add k 2))
      let t3 := Bool.rec
        (bindN (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) (Nat.add k 3))) fun dk3 =>
          addLTree dk3 rv kind p 2 ac t2) t2 (Nat.ble 4 (Nat.add k 3))
      addBlockLocalLen1 n k rv kind rest t3 := rfl

-- Local `LGroup` assembly
private theorem addBlockLocalLen1_valid (O : Oracle) (n k rv kind : Nat)
    (hkind : kind = 1 ∨ kind = 2) (es : BEntry) (lt : LTree) (val lo : Nat)
    (hlt : LTreeValid O.S O.P1NH O.P1H O.V lt val lo)
    (hes : bentryAll (fun p _ a _ => p < 52 ∧ a < 2 ^ 385) es)
    (hP_lt : ∀ p < 52, ∀ kc < 7, O.P1NH p kc < 2 ^ 587 ∧ O.P1H p kc < 2 ^ 587)
    (hbound : lo + bentryLen es * 2 ^ 974 < 2 ^ 1024) :
    let P := if kind = 1 then O.P1NH else O.P1H
    LTreeValid O.S O.P1NH O.P1H O.V (addBlockLocalLen1 n k rv kind es lt)
      (val + bentrySum (fun p _ a c =>
        let st := O.S rv false
        (if Nat.ble 4 (k + 1) then 0 else (st.1 * (P p 0 * a) + st.2 * (P p 0 * c)) * O.V (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) (k + 1)))) +
        (if Nat.ble 4 (k + 2) then 0 else (st.1 * (P p 1 * a) + st.2 * (P p 1 * c)) * O.V (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) (k + 2)))) +
        (if Nat.ble 4 (k + 3) then 0 else (st.1 * (P p 2 * a) + st.2 * (P p 2 * c)) * O.V (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) (k + 3))))) es)
      (lo + bentrySum (fun p _ a _ =>
        (if Nat.ble 4 (k + 1) then 0 else P p 0 * a) +
        (if Nat.ble 4 (k + 2) then 0 else P p 1 * a) +
        (if Nat.ble 4 (k + 3) then 0 else P p 2 * a)) es) := by
  set P := if kind = 1 then O.P1NH else O.P1H
  induction es generalizing lt val lo with
  | nil => simpa [addBlockLocalLen1, bentrySum] using hlt
  | cons p len a c rest ih =>
    obtain ⟨⟨hp, ha⟩, hrest⟩ := hes
    have hPa : ∀ kc < 7, P p kc * a < 2 ^ 972 := fun kc hkc => by
      have hp_lt : P p kc < 2 ^ 587 := by
        rcases hkind with rfl | rfl <;> [exact (hP_lt p hp kc hkc).1; exact (hP_lt p hp kc hkc).2]
      calc P p kc * a < 2 ^ 587 * 2 ^ 385 := Nat.mul_lt_mul_of_lt_of_lt hp_lt ha
        _ = 2 ^ 972 := by rw [← Nat.pow_add]
    have h3 : 2 ^ 972 + 2 ^ 972 + 2 ^ 972 ≤ 2 ^ 974 := by
      have h2 : 2 ^ 972 + 2 ^ 972 = 2 * 2 ^ 972 := (Nat.two_mul _).symm
      have h3' : 2 * 2 ^ 972 + 2 ^ 972 = 3 * 2 ^ 972 := (Nat.succ_mul 2 _).symm
      have h4 : 4 * 2 ^ 972 = 2 ^ 974 := by change 2 ^ 2 * 2 ^ 972 = 2 ^ 974; rw [← Nat.pow_add]
      rw [h2, h3', ← h4]; exact Nat.mul_le_mul_right _ (by decide)
    have ha1024 : a < 2 ^ 1024 := Nat.lt_trans ha (Nat.pow_lt_pow_right (by decide) (by decide))
    have hstep1 : ∀ (j kc : Nat) (t0 : LTree) (v0 l0 : Nat), kc < 7 →
        LTreeValid O.S O.P1NH O.P1H O.V t0 v0 l0 → l0 + 2 ^ 972 < 2 ^ 1024 →
        LTreeValid O.S O.P1NH O.P1H O.V
          (Bool.rec (bindN (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) (Nat.add k j))) fun dk =>
            addLTree dk rv kind p kc (Nat.add a (Nat.shiftLeft c 1024)) t0) t0 (Nat.ble 4 (Nat.add k j)))
          (v0 + if Nat.ble 4 (k + j) then 0 else ((O.S rv false).1 * (P p kc * a) + (O.S rv false).2 * (P p kc * c)) * O.V (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) (k + j))))
          (l0 + if Nat.ble 4 (k + j) then 0 else P p kc * a) := by
      intro j kc t0 v0 l0 hkc ht0 hl0
      rw [bool_rec_eq, nat_add_eq]
      by_cases hge : Nat.ble 4 (k + j) = true
      · rw [if_pos hge, if_pos hge, if_pos hge, Nat.add_zero, Nat.add_zero]; exact ht0
      · rw [if_neg hge, if_neg hge, if_neg hge, bindN_eq]
        have hk_ok : kind = 0 ∨ (kind = 1 ∧ p < 52 ∧ kc < 7) ∨ (kind = 2 ∧ p < 52 ∧ kc < 7) := by
          rcases hkind with rfl | rfl
          · exact Or.inr (Or.inl ⟨rfl, hp, hkc⟩)
          · exact Or.inr (Or.inr ⟨rfl, hp, hkc⟩)
        have hw_eq : (if kind = 0 then Q192 else if kind = 1 then O.P1NH p kc else O.P1H p kc) = P p kc := by
          rcases hkind with rfl | rfl <;> rfl
        have hlt_add := LTreeValid_addLTree O.S O.P1NH O.P1H O.V (dk := Nat.add 32 (Nat.add (Nat.shiftLeft n 2) (k + j)))
          (rv := rv) (c := c) ht0 hk_ok ha1024 (by rw [hw_eq]; exact Nat.lt_trans (Nat.add_lt_add_left (hPa kc hkc) l0) hl0)
        simpa only [hw_eq] using hlt_add
    rw [bentryLen, Nat.succ_mul, ← Nat.add_assoc] at hbound
    have hlo_base : lo + 2 ^ 974 < 2 ^ 1024 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right lo (bentryLen rest * 2 ^ 974)) (2 ^ 974)) hbound
    have h972_le : 2 ^ 972 ≤ 2 ^ 974 := Nat.pow_le_pow_right (by decide) (by decide)
    have hv1 := hstep1 1 0 lt val lo (by decide) hlt (Nat.lt_of_le_of_lt (Nat.add_le_add_left h972_le lo) hlo_base)
    have hle1 : (if Nat.ble 4 (k + 1) = true then 0 else P p 0 * a) ≤ 2 ^ 972 := by split <;> [exact Nat.zero_le _; exact Nat.le_of_lt (hPa 0 (by decide))]
    have hv2 := hstep1 2 1 _ _ _ (by decide) hv1 (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left hle1 lo) _) (by
      have : lo + 2 ^ 972 + 2 ^ 972 ≤ lo + 2 ^ 974 := by
        have h2 : 2 ^ 972 + 2 ^ 972 ≤ 2 ^ 974 := Nat.le_trans (Nat.le_add_right _ (2 ^ 972)) h3
        rw [Nat.add_assoc]; exact Nat.add_le_add_left h2 lo
      exact Nat.lt_of_le_of_lt this hlo_base))
    have hle2 : (if Nat.ble 4 (k + 2) = true then 0 else P p 1 * a) ≤ 2 ^ 972 := by split <;> [exact Nat.zero_le _; exact Nat.le_of_lt (hPa 1 (by decide))]
    have hv3 := hstep1 3 2 _ _ _ (by decide) hv2 (Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hle1 lo) hle2) _)
      (by
        have : lo + 2 ^ 972 + 2 ^ 972 + 2 ^ 972 ≤ lo + 2 ^ 974 := by
          rw [Nat.add_assoc lo, Nat.add_assoc lo]; exact Nat.add_le_add_left (by simpa [Nat.add_assoc] using h3) lo
        exact Nat.lt_of_le_of_lt this hlo_base))
    have hle3 : (if Nat.ble 4 (k + 3) = true then 0 else P p 2 * a) ≤ 2 ^ 972 := by split <;> [exact Nat.zero_le _; exact Nat.le_of_lt (hPa 2 (by decide))]
    have hsum3_le : (if Nat.ble 4 (k + 1) = true then 0 else P p 0 * a) +
        (if Nat.ble 4 (k + 2) = true then 0 else P p 1 * a) +
        (if Nat.ble 4 (k + 3) = true then 0 else P p 2 * a) ≤ 2 ^ 974 :=
      Nat.le_trans (Nat.add_le_add (Nat.add_le_add hle1 hle2) hle3) h3
    have hrest_bd : lo + (if Nat.ble 4 (k + 1) = true then 0 else P p 0 * a) +
        (if Nat.ble 4 (k + 2) = true then 0 else P p 1 * a) +
        (if Nat.ble 4 (k + 3) = true then 0 else P p 2 * a) + bentryLen rest * 2 ^ 974 < 2 ^ 1024 := by
      have hre : lo + (if Nat.ble 4 (k + 1) = true then 0 else P p 0 * a) +
          (if Nat.ble 4 (k + 2) = true then 0 else P p 1 * a) +
          (if Nat.ble 4 (k + 3) = true then 0 else P p 2 * a) + bentryLen rest * 2 ^ 974 ≤
          lo + bentryLen rest * 2 ^ 974 + 2 ^ 974 := by
        have h1 : lo + (if Nat.ble 4 (k + 1) = true then 0 else P p 0 * a) +
            (if Nat.ble 4 (k + 2) = true then 0 else P p 1 * a) +
            (if Nat.ble 4 (k + 3) = true then 0 else P p 2 * a) ≤ lo + 2 ^ 974 := by
          rw [Nat.add_assoc lo, Nat.add_assoc lo]; exact Nat.add_le_add_left (by simpa [Nat.add_assoc] using hsum3_le) lo
        calc _ ≤ lo + 2 ^ 974 + bentryLen rest * 2 ^ 974 := Nat.add_le_add_right h1 _
          _ = lo + bentryLen rest * 2 ^ 974 + 2 ^ 974 := Nat.add_right_comm lo (2 ^ 974) _
      exact Nat.lt_of_le_of_lt hre hbound
    have hfin := ih _ _ _ hv3 hrest hrest_bd
    rw [addBlockLocalLen1_cons, bindN_eq]
    convert hfin using 1 <;> (simp only [bentrySum, Nat.add_assoc])

private theorem hval0_alg (s1 s2 Q a c v : Nat) :
    v * (s1 * (Q * a)) + v * (s2 * (Q * c)) = s1 * (Q * a) * v + s2 * (Q * c) * v := by ac_rfl

private theorem perm22_alg (f : Nat → Nat → Nat)
    (h04 : f 0 4 = 0) (h14 : f 1 4 = 0) (h05 : f 0 5 = 0) (h24 : f 2 4 = 0) (h15 : f 1 5 = 0) (h06 : f 0 6 = 0) :
    0 + f 6 0 + f 5 0 + f 4 0 + f 3 0 + f 2 0 + f 1 0 + f 0 0 +
    f 5 1 + f 4 1 + f 3 1 + f 2 1 + f 1 1 + f 0 1 +
    f 4 2 + f 3 2 + f 2 2 + f 1 2 + f 0 2 +
    f 3 3 + f 2 3 + f 1 3 + f 0 3 =
    foldBlocksS 0 (fun n k acc => f n k + acc)
    (foldBlocksS 1 (fun n k acc => f n k + acc)
    (foldBlocksS 2 (fun n k acc => f n k + acc)
    (foldBlocksS 3 (fun n k acc => f n k + acc)
    (foldBlocksS 4 (fun n k acc => f n k + acc)
    (foldBlocksS 5 (fun n k acc => f n k + acc)
    (foldBlocksS 6 (fun n k acc => f n k + acc) 0)))))) := by
  simp only [foldBlocksS, h04, h14, h05, h24, h15, h06, Nat.zero_add, Nat.add_zero]
  ac_rfl

private def lgroupStep (q : Stage) (d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool) (n k : Nat) (t : LTree) : LTree :=
  let s := Nat.add n k
  Bool.rec t
    (bindN (Nat.sub s i_row) fun rv =>
     let bs := blockSplit q.w d_row i_row n k
     let t0 := Bool.rec t
       (let sa := Bool.rec bs.a0F bs.a0T d_inc
        let sc := Bool.rec bs.c0F bs.c0T d_inc
        Bool.rec
          (bindN (Nat.add (Nat.shiftLeft n 2) k) fun dk0 =>
            addLTree dk0 rv 0 0 0 (Nat.add sa (Nat.shiftLeft sc 1024)) t)
          t (Bool.rec false (Nat.beq sc 0) (Nat.beq sa 0)))
       (Nat.beq (sliceOfLen q.plan d_row i_row s 0) k_slice)
     Bool.rec t0
       (Bool.rec t0
         (let eNH : BEntry := Bool.rec bs.e1F_NH bs.e1T_NH d_inc
          let eH  : BEntry := Bool.rec bs.e1F_H  bs.e1T_H  d_inc
          addBlockLocalLen1 n k rv 2 eH (addBlockLocalLen1 n k rv 1 eNH t0))
         (Nat.beq (sliceOfLen q.plan d_row i_row s 1) k_slice))
       (Nat.blt (Nat.add k 1) 4))
    (Nat.ble i_row s)

private theorem buildLGroup_unfold (q : Stage) (d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool) :
    buildLGroup q d_row i_row k_slice d_inc =
      let s := lgroupStep q d_row i_row k_slice d_inc
      flattenLTreeAux
        (s 0 3 (s 1 3 (s 2 3 (s 3 3
          (s 0 2 (s 1 2 (s 2 2 (s 3 2 (s 4 2
            (s 0 1 (s 1 1 (s 2 1 (s 3 1 (s 4 1 (s 5 1
              (s 0 0 (s 1 0 (s 2 0 (s 3 0 (s 4 0 (s 5 0 (s 6 0 .nil)))))))))))))))))))))) .nil := rfl

private theorem lgroupStep_valid (q : Stage) (bitsY : Nat) (rY : Tab Nat)
    (d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool) (F : Frame) (O : Oracle)
    (hO : OracleMatches q bitsY rY i_row d_inc F O)
    (n k : Nat) (t : LTree) (val lo : Nat) (hnk : n + k ≤ 6) (hk4 : k < 4)
    (hlt : LTreeValid O.S O.P1NH O.P1H O.V t val lo) (hbd : lo + 2 ^ 986 < 2 ^ 1024) :
    ∃ lo', lo' ≤ lo + 2 ^ 986 ∧
      LTreeValid O.S O.P1NH O.P1H O.V (lgroupStep q d_row i_row k_slice d_inc n k t)
        (val + ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (localValOf O q.w i_row)) lo' := by
  have hQ385 : 2 ^ 11 * 2 ^ 385 * Q192 < 2 ^ 974 := by
    have hQ : Q192 = 2 ^ 192 := rfl
    rw [hQ, ← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_lt_pow_right (by decide) (by decide)
  obtain ⟨hlen_lt, hprofs⟩ := blockWord_specs q.w (n := n) (k := k) hnk
  unfold lgroupStep; rw [bool_rec_eq]
  by_cases hi : Nat.ble i_row (Nat.add n k) = true
  · have hi_le : i_row ≤ n + k := Nat.le_of_ble_eq_true hi
    rw [if_pos hi, bindN_eq]
    have hsp := blockSplit_spec q.w d_row (i_row := i_row) (n := n) (k := k) hnk hi_le
    set bs := blockSplit q.w d_row i_row n k
    set rv := Nat.sub (Nat.add n k) i_row
    have hk4_f : Nat.ble 4 k = false := Bool.eq_false_iff.mpr (fun h => by have := Nat.le_of_ble_eq_true h; omega)
    -- Phase 1: len = 0 (`t0`)
    have ht0 : ∃ l0, l0 ≤ lo + 2 ^ 974 ∧
        LTreeValid O.S O.P1NH O.P1H O.V
          (Bool.rec t (let sa := Bool.rec bs.a0F bs.a0T d_inc; let sc := Bool.rec bs.c0F bs.c0T d_inc;
            Bool.rec (bindN (Nat.add (Nat.shiftLeft n 2) k) fun dk0 =>
              addLTree dk0 rv 0 0 0 (Nat.add sa (Nat.shiftLeft sc 1024)) t) t (Bool.rec false (Nat.beq sc 0) (Nat.beq sa 0)))
            (Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 0) k_slice))
          (val + ctotal ((unpackBlock (blockWord q.w n k)).filter
            (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g && Nat.beq (hitTab.get g.hitsIdx).length 0))
            (localValOf O q.w i_row)) l0 := by
      rw [bool_rec_eq]
      by_cases hsl0 : Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 0) k_slice = true
      · rw [if_pos hsl0, bool_rec_eq]
        set sa : Nat := Bool.rec (motive := fun _ => Nat) bs.a0F bs.a0T d_inc
        set sc : Nat := Bool.rec (motive := fun _ => Nat) bs.c0F bs.c0T d_inc
        have hsa_eq : sa = ctotal ((unpackBlock (blockWord q.w n k)).filter
            (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g && Nat.beq (hitTab.get g.hitsIdx).length 0)) (aOfProf q.w) := by
          have h1 : sa = ctotal ((unpackBlock (blockWord q.w n k)).filter
              (fun g => isRowMatch d_row i_row g && (if d_inc then g.inc else !g.inc) && Nat.beq (hitTab.get g.hitsIdx).length 0)) (aOfProf q.w) := by
            cases d_inc <;> dsimp only [sa] <;> simp only [Bool.false_eq_true, if_false, if_true]
            · exact hsp.ha0F
            · exact hsp.ha0T
          rw [h1, ctotal_filter, ctotal_filter]; apply ctotal_congr; intro g hg
          obtain ⟨hgn, hgk, _, hp52, _, _⟩ := hprofs g hg
          by_cases hrm : isRowMatch d_row i_row g = true
          · have hgd : g.debt = d_row := by unfold isRowMatch at hrm; exact (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hrm).1).symm
            have hgi : g.i = i_row := by unfold isRowMatch at hrm; exact (Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp hrm).2).symm
            by_cases hl0 : Nat.beq (hitTab.get g.hitsIdx).length 0 = true
            · have hpart : part q.plan g = sliceOfLen q.plan d_row i_row (Nat.add n k) 0 := by
                rw [← sliceOfLen_eq_part q.plan d_row i_row g hgd hgi hp52, hgn, hgk, Nat.eq_of_beq_eq_true hl0]
              simp only [isSliceMatch, hrm, hl0, hpart, hsl0, Bool.true_and, Bool.and_true]
              cases d_inc <;> cases g.inc <;> simp
            · simp [isSliceMatch, Bool.eq_false_iff.mpr hl0]
          · simp [isSliceMatch, Bool.eq_false_iff.mpr hrm]
        have hsc_eq : sc = ctotal ((unpackBlock (blockWord q.w n k)).filter
            (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g && Nat.beq (hitTab.get g.hitsIdx).length 0)) (cOfProf q.w) := by
          have h1 : sc = ctotal ((unpackBlock (blockWord q.w n k)).filter
              (fun g => isRowMatch d_row i_row g && (if d_inc then g.inc else !g.inc) && Nat.beq (hitTab.get g.hitsIdx).length 0)) (cOfProf q.w) := by
            cases d_inc <;> dsimp only [sc] <;> simp only [Bool.false_eq_true, if_false, if_true]
            · exact hsp.hc0F
            · exact hsp.hc0T
          rw [h1, ctotal_filter, ctotal_filter]; apply ctotal_congr; intro g hg
          obtain ⟨hgn, hgk, _, hp52, _, _⟩ := hprofs g hg
          by_cases hrm : isRowMatch d_row i_row g = true
          · have hgd : g.debt = d_row := by unfold isRowMatch at hrm; exact (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hrm).1).symm
            have hgi : g.i = i_row := by unfold isRowMatch at hrm; exact (Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp hrm).2).symm
            by_cases hl0 : Nat.beq (hitTab.get g.hitsIdx).length 0 = true
            · have hpart : part q.plan g = sliceOfLen q.plan d_row i_row (Nat.add n k) 0 := by
                rw [← sliceOfLen_eq_part q.plan d_row i_row g hgd hgi hp52, hgn, hgk, Nat.eq_of_beq_eq_true hl0]
              simp only [isSliceMatch, hrm, hl0, hpart, hsl0, Bool.true_and, Bool.and_true]
              cases d_inc <;> cases g.inc <;> simp
            · simp [isSliceMatch, Bool.eq_false_iff.mpr hl0]
          · simp [isSliceMatch, Bool.eq_false_iff.mpr hrm]
        have hval0 : ctotal ((unpackBlock (blockWord q.w n k)).filter
            (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g && Nat.beq (hitTab.get g.hitsIdx).length 0))
            (localValOf O q.w i_row) =
            ((O.S rv false).1 * (Q192 * sa) + (O.S rv false).2 * (Q192 * sc)) * O.V (Nat.add (Nat.shiftLeft n 2) k) := by
          rw [hsa_eq, hsc_eq, Nat.add_mul,
              Nat.mul_comm _ (O.V _), Nat.mul_comm _ (O.V _),
              ← ctotal_mul_left, ← ctotal_mul_left, ← ctotal_mul_left, ← ctotal_mul_left,
              ← ctotal_mul_left, ← ctotal_mul_left, ← ctotal_add]
          apply ctotal_congr; intro g hg
          obtain ⟨hg_u, hg_f⟩ := List.mem_filter.mp hg
          obtain ⟨hgn, hgk, _, _, _, _⟩ := hprofs g hg_u
          have hl0 := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp hg_f).2
          unfold localValOf; simp only [hl0, if_true, hgn, hgk, hk4_f, Bool.false_eq_true, if_false, Nat.add_mul]
          exact (hval0_alg (O.S rv false).1 (O.S rv false).2 Q192 (aOfProf q.w g) (cOfProf q.w g) (O.V (Nat.add (Nat.shiftLeft n 2) k))).symm
        have hsa_lt : sa < 2 ^ 11 * 2 ^ 385 := by
          have hb : sa ≤ (unpackBlock (blockWord q.w n k)).length * 2 ^ 385 := by
            cases d_inc <;> dsimp only [sa] <;> [exact hsp.hb_a0F; exact hsp.hb_a0T]
          exact Nat.lt_of_le_of_lt hb (Nat.mul_lt_mul_of_pos_right hlen_lt (Nat.two_pow_pos 385))
        have hQa_lt : Q192 * sa < 2 ^ 974 := by
          calc Q192 * sa = sa * Q192 := Nat.mul_comm _ _
            _ < 2 ^ 11 * 2 ^ 385 * Q192 := Nat.mul_lt_mul_of_pos_right hsa_lt (by unfold Q192; exact Nat.two_pow_pos 192)
            _ < 2 ^ 974 := hQ385
        split
        · next hz =>
          have h0 : sa = 0 ∧ sc = 0 := by
            rw [bool_rec_eq] at hz
            by_cases ha : Nat.beq sa 0 = true
            · rw [if_pos ha] at hz; exact ⟨Nat.eq_of_beq_eq_true ha, Nat.eq_of_beq_eq_true hz⟩
            · rw [if_neg ha] at hz; cases hz
          rw [hval0, h0.1, h0.2]; simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul]
          exact ⟨lo, Nat.le_add_right _ _, hlt⟩
        · rw [bindN_eq, hval0]
          have h974_986 : 2 ^ 974 ≤ 2 ^ 986 := Nat.pow_le_pow_right (by decide) (by decide)
          have hsa1024 : sa < 2 ^ 1024 := Nat.lt_trans hsa_lt (by rw [← Nat.pow_add]; exact Nat.pow_lt_pow_right (by decide) (by decide))
          have hadd := LTreeValid_addLTree O.S O.P1NH O.P1H O.V (dk := Nat.add (Nat.shiftLeft n 2) k)
            (rv := rv) (kind := 0) (p := 0) (kc := 0) (a := sa) (c := sc) hlt (Or.inl rfl) hsa1024
            (by simp only [if_true]; exact Nat.lt_trans (Nat.add_lt_add_left hQa_lt lo) (Nat.lt_of_le_of_lt (Nat.add_le_add_left h974_986 lo) hbd))
          simp only [if_true] at hadd
          exact ⟨lo + Q192 * sa, Nat.add_le_add_left (Nat.le_of_lt hQa_lt) lo, hadd⟩
      · rw [if_neg hsl0]
        have h0 : ctotal ((unpackBlock (blockWord q.w n k)).filter
            (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g && Nat.beq (hitTab.get g.hitsIdx).length 0))
            (localValOf O q.w i_row) = 0 := by
          rw [ctotal_filter]; trans ctotal (unpackBlock (blockWord q.w n k)) (fun _ => 0)
          · apply ctotal_congr; intro g hg
            obtain ⟨hgn, hgk, _, hp52, _, _⟩ := hprofs g hg
            by_cases hrm : isRowMatch d_row i_row g = true
            · have hgd : g.debt = d_row := by unfold isRowMatch at hrm; exact (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hrm).1).symm
              have hgi : g.i = i_row := by unfold isRowMatch at hrm; exact (Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp hrm).2).symm
              by_cases hl0 : Nat.beq (hitTab.get g.hitsIdx).length 0 = true
              · have hpart : part q.plan g = sliceOfLen q.plan d_row i_row (Nat.add n k) 0 := by
                  rw [← sliceOfLen_eq_part q.plan d_row i_row g hgd hgi hp52, hgn, hgk, Nat.eq_of_beq_eq_true hl0]
                have hslf : Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 0) k_slice = false := Bool.eq_false_iff.mpr hsl0
                simp only [isSliceMatch, hpart, hslf, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
              · simp only [isSliceMatch, Bool.eq_false_iff.mpr hl0, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
            · simp only [isSliceMatch, Bool.eq_false_iff.mpr hrm, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
          · exact ctotal_zero _
        rw [h0, Nat.add_zero]; exact ⟨lo, Nat.le_add_right _ _, hlt⟩
    obtain ⟨l0, hl0_le, ht0_val⟩ := ht0
    set t0 : LTree := Bool.rec (motive := fun _ => LTree) t
      (let sa : Nat := Bool.rec (motive := fun _ => Nat) bs.a0F bs.a0T d_inc
       let sc : Nat := Bool.rec (motive := fun _ => Nat) bs.c0F bs.c0T d_inc
       Bool.rec (motive := fun _ => LTree) (bindN (Nat.add (Nat.shiftLeft n 2) k) fun dk0 =>
         addLTree dk0 rv 0 0 0 (Nat.add sa (Nat.shiftLeft sc 1024)) t) t (Bool.rec false (Nat.beq sc 0) (Nat.beq sa 0)))
      (Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 0) k_slice)
    -- Phase 2: len = 1 (`eNH` + `eH`)
    have hsplit_loc :
        ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (localValOf O q.w i_row) =
        ctotal ((unpackBlock (blockWord q.w n k)).filter
          (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g && Nat.beq (hitTab.get g.hitsIdx).length 0)) (localValOf O q.w i_row) +
        ctotal ((unpackBlock (blockWord q.w n k)).filter
          (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g && Nat.beq (hitTab.get g.hitsIdx).length 1 && !Nat.ble 49 g.hitsIdx)) (localValOf O q.w i_row) +
        ctotal ((unpackBlock (blockWord q.w n k)).filter
          (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g && Nat.beq (hitTab.get g.hitsIdx).length 1 && Nat.ble 49 g.hitsIdx)) (localValOf O q.w i_row) := by
      simp only [ctotal_filter, ← ctotal_add]; apply ctotal_congr; intro g _
      by_cases hm : isSliceMatch q.plan d_row i_row k_slice d_inc g = true
      · simp only [hm, Bool.true_and]
        cases hlen : (hitTab.get g.hitsIdx).length with
        | zero => simp
        | succ m =>
          cases m with
          | zero => cases Nat.ble 49 g.hitsIdx <;> simp
          | succ m =>
            have h0 : Nat.beq (m + 2) 0 = false := Bool.eq_false_iff.mpr (fun h => by have := Nat.eq_of_beq_eq_true h; omega)
            have h1 : Nat.beq (m + 2) 1 = false := Bool.eq_false_iff.mpr (fun h => by have := Nat.eq_of_beq_eq_true h; omega)
            unfold localValOf; simp [hlen, h0, h1]
      · simp [Bool.eq_false_iff.mpr hm]
    rw [hsplit_loc, bool_rec_eq]
    by_cases hk1 : Nat.blt (Nat.add k 1) 4 = true
    · rw [if_pos hk1, bool_rec_eq]
      by_cases hsl1 : Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 1) k_slice = true
      · rw [if_pos hsl1]
        set eNH : BEntry := Bool.rec (motive := fun _ => BEntry) bs.e1F_NH bs.e1T_NH d_inc
        set eH  : BEntry := Bool.rec (motive := fun _ => BEntry) bs.e1F_H  bs.e1T_H  d_inc
        have htr : ∀ e, bentryAll (fun p len a _ => p < 52 ∧ len = 1 ∧ a < 2 ^ 385) e → bentryAll (fun p _ a _ => p < 52 ∧ a < 2 ^ 385) e := by
          intro e; induction e with | nil => intro _; trivial | cons _ _ _ _ r ih => intro ⟨h1, h2⟩; exact ⟨⟨h1.1, h1.2.2⟩, ih h2⟩
        have heNH_all : bentryAll (fun p _ a _ => p < 52 ∧ a < 2 ^ 385) eNH := by cases d_inc <;> [exact htr _ hsp.hb_e1F_NH.1; exact htr _ hsp.hb_e1T_NH.1]
        have heH_all  : bentryAll (fun p _ a _ => p < 52 ∧ a < 2 ^ 385) eH  := by cases d_inc <;> [exact htr _ hsp.hb_e1F_H.1; exact htr _ hsp.hb_e1T_H.1]
        have heNH_len : bentryLen eNH < 2 ^ 11 := Nat.lt_of_le_of_lt (by cases d_inc <;> [exact hsp.hb_e1F_NH.2; exact hsp.hb_e1T_NH.2]) hlen_lt
        have heH_len  : bentryLen eH  < 2 ^ 11 := Nat.lt_of_le_of_lt (by cases d_inc <;> [exact hsp.hb_e1F_H.2; exact hsp.hb_e1T_H.2]) hlen_lt
        have hP_lt1 : ∀ p < 52, ∀ kc < 7, O.P1NH p kc < 2 ^ 587 ∧ O.P1H p kc < 2 ^ 587 := fun p hp kc hkc =>
          ⟨(hO.hP_lt p hp kc hkc).1, (hO.hP_lt p hp kc hkc).2.1⟩
        have h2048 : 2 ^ 11 * 2 ^ 974 = 2 ^ 985 := by rw [← Nat.pow_add]
        -- Wait: `2^974 + 2^985 + 2^985` vs `2^986`! Use `2^987`? Even tighter: `2^974 + 2^985 + 2^985 < 2^987`, wait `eNH` and `eH` are DISJOINT (`p<49` vs `p≥49`), so `bentryLen eNH + bentryLen eH ≤ len < 2^11`!
        -- Even simpler: `l0 + bentryLen eNH * 2^974 + bentryLen eH * 2^974 < lo + 2^974 + 2^985 + 2^985` — let's check `2^974 + (2^11 - 1) * 2^974 = 2^985`, wait `2^986 = 2 * 2^985`, so `l0 + 2^985 < lo + 2^974 + 2^985`!
        -- Use `lo_NH ≤ bentryLen eNH * 2^974 < 2^985`, `lo_H ≤ bentryLen eH * 2^974 < 2^985`:
        have hlo_e : ∀ (P : Nat → Nat → Nat) (es : BEntry),
            bentryAll (fun p _ a _ => p < 52 ∧ a < 2 ^ 385) es → (∀ p < 52, ∀ kc < 7, P p kc < 2 ^ 587) →
            bentrySum (fun p _ a _ => (if Nat.ble 4 (k + 1) then 0 else P p 0 * a) +
              (if Nat.ble 4 (k + 2) then 0 else P p 1 * a) + (if Nat.ble 4 (k + 3) then 0 else P p 2 * a)) es ≤ bentryLen es * 2 ^ 974 := by
          intro P es hes hPlt
          apply bentrySum_le_mul
          induction es with
          | nil => trivial
          | cons p len a c r ih =>
            obtain ⟨⟨hp, ha⟩, hr⟩ := hes
            refine ⟨?_, ih hr⟩
            have ht : ∀ kc < 7, (if Nat.ble 4 (k + (kc + 1)) = true then 0 else P p kc * a) < 2 ^ 972 := fun kc hkc => by
              split
              · exact Nat.two_pow_pos 972
              · calc P p kc * a < 2 ^ 587 * 2 ^ 385 := Nat.mul_lt_mul_of_lt_of_lt (hPlt p hp kc hkc) ha
                  _ = 2 ^ 972 := by rw [← Nat.pow_add]
            have h1 := ht 0 (by decide); have h2 := ht 1 (by decide); have h3 := ht 2 (by decide)
            have h12 := Nat.add_lt_add h1 h2; rw [← Nat.two_mul (2 ^ 972)] at h12
            have h123 := Nat.add_lt_add h12 h3; rw [← Nat.succ_mul 2 (2 ^ 972)] at h123
            have h34 : 3 * 2 ^ 972 ≤ 4 * 2 ^ 972 := Nat.mul_le_mul_right _ (by decide)
            have h4 : 4 * 2 ^ 972 = 2 ^ 974 := by change 2 ^ 2 * 2 ^ 972 = 2 ^ 974; rw [← Nat.pow_add]
            exact Nat.le_of_lt (Nat.lt_of_lt_of_le h123 (h4 ▸ h34))
        have h985_lt : bentryLen eNH * 2 ^ 974 < 2 ^ 985 := h2048 ▸ Nat.mul_lt_mul_of_pos_right heNH_len (Nat.two_pow_pos 974)
        have h985_lt2 : bentryLen eH * 2 ^ 974 < 2 ^ 985 := h2048 ▸ Nat.mul_lt_mul_of_pos_right heH_len (Nat.two_pow_pos 974)
        -- Note: `bentryLen eNH * 2^974 ≤ 2^985 - 2^974` and `bentryLen eH * 2^974 ≤ 2^985 - 2^974`!
        have hle_NH : bentryLen eNH * 2 ^ 974 + 2 ^ 974 ≤ 2 ^ 985 := by
          rw [← Nat.succ_mul, ← h2048]; exact Nat.mul_le_mul_right _ heNH_len
        have hle_H : bentryLen eH * 2 ^ 974 + 2 ^ 974 ≤ 2 ^ 985 := by
          rw [← Nat.succ_mul, ← h2048]; exact Nat.mul_le_mul_right _ heH_len
        have h2_985 : 2 ^ 985 + 2 ^ 985 = 2 ^ 986 := by rw [← Nat.two_mul]; change 2 ^ 1 * 2 ^ 985 = 2 ^ 986; rw [← Nat.pow_add]
        have hsum_bd1 : l0 + bentryLen eNH * 2 ^ 974 ≤ lo + 2 ^ 985 := by
          calc l0 + bentryLen eNH * 2 ^ 974
              ≤ lo + 2 ^ 974 + bentryLen eNH * 2 ^ 974 := Nat.add_le_add_right hl0_le _
            _ = lo + (bentryLen eNH * 2 ^ 974 + 2 ^ 974) := by rw [Nat.add_assoc, Nat.add_comm (2 ^ 974)]
            _ ≤ lo + 2 ^ 985 := Nat.add_le_add_left hle_NH lo
        have h985_le_986 : 2 ^ 985 ≤ 2 ^ 986 := Nat.pow_le_pow_right (by decide) (by decide)
        have hvNH := addBlockLocalLen1_valid O n k rv 1 (Or.inl rfl) eNH t0 _ l0 ht0_val heNH_all hP_lt1
          (Nat.lt_of_le_of_lt (Nat.le_trans hsum_bd1 (Nat.add_le_add_left h985_le_986 lo)) hbd)
        have hloNH_le := hlo_e O.P1NH eNH heNH_all (fun p hp kc hkc => (hP_lt1 p hp kc hkc).1)
        have hsum_bd2 : l0 + bentrySum (fun p _ a _ => (if Nat.ble 4 (k + 1) then 0 else O.P1NH p 0 * a) +
            (if Nat.ble 4 (k + 2) then 0 else O.P1NH p 1 * a) + (if Nat.ble 4 (k + 3) then 0 else O.P1NH p 2 * a)) eNH +
            bentryLen eH * 2 ^ 974 ≤ lo + 2 ^ 986 := by
          have hstepA : l0 + bentrySum (fun p _ a _ => (if Nat.ble 4 (k + 1) then 0 else O.P1NH p 0 * a) +
              (if Nat.ble 4 (k + 2) then 0 else O.P1NH p 1 * a) + (if Nat.ble 4 (k + 3) then 0 else O.P1NH p 2 * a)) eNH ≤ lo + 2 ^ 985 :=
            Nat.le_trans (Nat.add_le_add_left hloNH_le l0) hsum_bd1
          calc _ ≤ lo + 2 ^ 985 + 2 ^ 985 := Nat.add_le_add hstepA (Nat.le_of_lt h985_lt2)
            _ = lo + 2 ^ 986 := by rw [Nat.add_assoc, h2_985]
        have hvH := addBlockLocalLen1_valid O n k rv 2 (Or.inr rfl) eH _ _ _ hvNH heH_all hP_lt1
          (Nat.lt_of_le_of_lt hsum_bd2 hbd)
        have hloH_le := hlo_e O.P1H eH heH_all (fun p hp kc hkc => (hP_lt1 p hp kc hkc).2)
        have hfin_le : l0 + bentrySum (fun p _ a _ => (if Nat.ble 4 (k + 1) then 0 else O.P1NH p 0 * a) +
            (if Nat.ble 4 (k + 2) then 0 else O.P1NH p 1 * a) + (if Nat.ble 4 (k + 3) then 0 else O.P1NH p 2 * a)) eNH +
            bentrySum (fun p _ a _ => (if Nat.ble 4 (k + 1) then 0 else O.P1H p 0 * a) +
            (if Nat.ble 4 (k + 2) then 0 else O.P1H p 1 * a) + (if Nat.ble 4 (k + 3) then 0 else O.P1H p 2 * a)) eH ≤ lo + 2 ^ 986 :=
          Nat.le_trans (Nat.add_le_add_left hloH_le _) hsum_bd2
        have hmatch_e : ∀ (hf : Bool) (P : Nat → Nat → Nat) (es : BEntry),
            (∀ f, bentrySum f es = ctotal ((unpackBlock (blockWord q.w n k)).filter
              (fun g => isRowMatch d_row i_row g && (if d_inc then g.inc else !g.inc) &&
                        Nat.beq (hitTab.get g.hitsIdx).length 1 && (if hf then Nat.ble 49 g.hitsIdx else !Nat.ble 49 g.hitsIdx)))
              (fun g => f g.hitsIdx 1 (aOfProf q.w g) (cOfProf q.w g))) →
            (∀ p, Nat.ble 49 p = hf → ∀ kc, (if Nat.ble 49 p then O.P1H p kc else O.P1NH p kc) = P p kc) →
            bentrySum (fun p _ a c =>
              let st := O.S rv false
              (if Nat.ble 4 (k + 1) then 0 else (st.1 * (P p 0 * a) + st.2 * (P p 0 * c)) * O.V (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) (k + 1)))) +
              (if Nat.ble 4 (k + 2) then 0 else (st.1 * (P p 1 * a) + st.2 * (P p 1 * c)) * O.V (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) (k + 2)))) +
              (if Nat.ble 4 (k + 3) then 0 else (st.1 * (P p 2 * a) + st.2 * (P p 2 * c)) * O.V (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) (k + 3))))) es =
            ctotal ((unpackBlock (blockWord q.w n k)).filter
              (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g &&
                        Nat.beq (hitTab.get g.hitsIdx).length 1 && (if hf then Nat.ble 49 g.hitsIdx else !Nat.ble 49 g.hitsIdx)))
              (localValOf O q.w i_row) := by
          intro hf P es hsum hPeq
          rw [hsum, ctotal_filter, ctotal_filter]; apply ctotal_congr; intro g hg
          obtain ⟨hgn, hgk, _, hp52, _, _⟩ := hprofs g hg
          by_cases hrm : isRowMatch d_row i_row g = true
          · have hgd : g.debt = d_row := by unfold isRowMatch at hrm; exact (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hrm).1).symm
            have hgi : g.i = i_row := by unfold isRowMatch at hrm; exact (Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp hrm).2).symm
            by_cases hl1 : Nat.beq (hitTab.get g.hitsIdx).length 1 = true
            · have hpart : part q.plan g = sliceOfLen q.plan d_row i_row (Nat.add n k) 1 := by
                rw [← sliceOfLen_eq_part q.plan d_row i_row g hgd hgi hp52, hgn, hgk, Nat.eq_of_beq_eq_true hl1]
              simp only [isSliceMatch, hrm, hl1, hpart, hsl1, Bool.true_and, Bool.and_true]
              cases hinc : d_inc <;> cases hginc : g.inc <;> cases hf <;> cases hp49 : Nat.ble 49 g.hitsIdx <;>
                (simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
                           Bool.and_true, Bool.and_false, beq_self_eq_true, show (true == false) = false from rfl,
                           show (false == true) = false from rfl, if_true, if_false]; try rfl)
              all_goals (
                unfold localValOf
                simp only [Nat.eq_of_beq_eq_true hl1, show (1 : Nat) ≠ 0 by decide, if_false, if_true, hgn, hgk]
                have h0 := hPeq g.hitsIdx hp49 0; have h1 := hPeq g.hitsIdx hp49 1; have h2 := hPeq g.hitsIdx hp49 2
                rw [hp49] at h0 h1 h2; simp only [Bool.false_eq_true, if_true, if_false] at h0 h1 h2
                rw [hp49]; simp only [Bool.false_eq_true, if_true, if_false, h0, h1, h2]; rfl)
            · simp [isSliceMatch, Bool.eq_false_iff.mpr hl1]
          · simp [isSliceMatch, Bool.eq_false_iff.mpr hrm]
        have hmNH := hmatch_e false O.P1NH eNH
          (fun f => by cases d_inc <;> dsimp only [eNH] <;> simp only [Bool.false_eq_true, if_false, if_true] <;> [exact hsp.he1F_NH f; exact hsp.he1T_NH f])
          (fun p hp kc => by simp [hp])
        have hmH  := hmatch_e true  O.P1H  eH
          (fun f => by cases d_inc <;> dsimp only [eH]  <;> simp only [Bool.false_eq_true, if_false, if_true] <;> [exact hsp.he1F_H f; exact hsp.he1T_H f])
          (fun p hp kc => by simp [hp])
        simp only [if_true, show (2 : Nat) ≠ 1 by decide, if_false] at hvNH hvH
        simp only [Bool.false_eq_true, if_false] at hmNH
        simp only [if_true] at hmH
        rw [hmNH, hmH] at hvH
        refine ⟨_, hfin_le, ?_⟩
        rw [Nat.add_assoc val, Nat.add_assoc val] at hvH
        exact hvH
      · rw [if_neg hsl1]
        have hz : ∀ hf : Bool, ctotal ((unpackBlock (blockWord q.w n k)).filter
            (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g &&
                      Nat.beq (hitTab.get g.hitsIdx).length 1 && (if hf then Nat.ble 49 g.hitsIdx else !Nat.ble 49 g.hitsIdx)))
            (localValOf O q.w i_row) = 0 := by
          intro hf; rw [ctotal_filter]; trans ctotal (unpackBlock (blockWord q.w n k)) (fun _ => 0)
          · apply ctotal_congr; intro g hg
            obtain ⟨hgn, hgk, _, hp52, _, _⟩ := hprofs g hg
            by_cases hrm : isRowMatch d_row i_row g = true
            · have hgd : g.debt = d_row := by unfold isRowMatch at hrm; exact (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hrm).1).symm
              have hgi : g.i = i_row := by unfold isRowMatch at hrm; exact (Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp hrm).2).symm
              by_cases hl1 : Nat.beq (hitTab.get g.hitsIdx).length 1 = true
              · have hpart : part q.plan g = sliceOfLen q.plan d_row i_row (Nat.add n k) 1 := by
                  rw [← sliceOfLen_eq_part q.plan d_row i_row g hgd hgi hp52, hgn, hgk, Nat.eq_of_beq_eq_true hl1]
                have hslf : Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 1) k_slice = false := Bool.eq_false_iff.mpr hsl1
                simp only [isSliceMatch, hpart, hslf, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
              · simp only [isSliceMatch, Bool.eq_false_iff.mpr hl1, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
            · simp only [isSliceMatch, Bool.eq_false_iff.mpr hrm, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
          · exact ctotal_zero _
        have hzF := hz false; simp only [Bool.false_eq_true, if_false] at hzF
        have hzT := hz true; simp only [if_true] at hzT
        rw [hzF, hzT, Nat.add_zero]
        have h974 : 2 ^ 974 ≤ 2 ^ 986 := Nat.pow_le_pow_right (by decide) (by decide)
        exact ⟨l0, Nat.le_trans hl0_le (Nat.add_le_add_left h974 lo), ht0_val⟩
    · rw [if_neg hk1]
      have hk3 : k = 3 := by
        have : ¬(k + 1 < 4) := fun h => hk1 (Nat.blt_eq.mpr h); omega
      have hz : ∀ hf : Bool, ctotal ((unpackBlock (blockWord q.w n k)).filter
          (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g &&
                    Nat.beq (hitTab.get g.hitsIdx).length 1 && (if hf then Nat.ble 49 g.hitsIdx else !Nat.ble 49 g.hitsIdx)))
          (localValOf O q.w i_row) = 0 := by
        intro hf
        trans ctotal ((unpackBlock (blockWord q.w n k)).filter
          (fun g => isSliceMatch q.plan d_row i_row k_slice d_inc g &&
                    Nat.beq (hitTab.get g.hitsIdx).length 1 && (if hf then Nat.ble 49 g.hitsIdx else !Nat.ble 49 g.hitsIdx))) (fun _ => 0)
        · apply ctotal_congr; intro g hg
          obtain ⟨hg_u, hg_f⟩ := List.mem_filter.mp hg
          obtain ⟨_, hgk, _, _, _, _⟩ := hprofs g hg_u
          have hl1 := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hg_f).1).2
          unfold localValOf; simp [hl1, hgk, hk3]
        · exact ctotal_zero _
      have hzF := hz false; simp only [Bool.false_eq_true, if_false] at hzF
      have hzT := hz true; simp only [if_true] at hzT
      rw [hzF, hzT, Nat.add_zero]
      have h974 : 2 ^ 974 ≤ 2 ^ 986 := Nat.pow_le_pow_right (by decide) (by decide)
      exact ⟨l0, Nat.le_trans hl0_le (Nat.add_le_add_left h974 lo), ht0_val⟩
  · rw [if_neg hi]
    have hgt : n + k < i_row := by have := Nat.not_le.mp (fun h => hi (Nat.ble_eq_true_of_le h)); omega
    have hz : ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (localValOf O q.w i_row) = 0 := by
      rw [ctotal_filter]; trans ctotal (unpackBlock (blockWord q.w n k)) (fun _ => 0)
      · apply ctotal_congr; intro g hg
        obtain ⟨_, _, hgi_le, _, _, _⟩ := hprofs g hg
        have hne : Nat.beq i_row g.i = false := Bool.eq_false_iff.mpr (fun h => by have := Nat.eq_of_beq_eq_true h; omega)
        simp [isSliceMatch, isRowMatch, hne]
      · exact ctotal_zero _
    rw [hz, Nat.add_zero]; exact ⟨lo, Nat.le_add_right _ _, hlt⟩

private theorem evalLGroupOracle_buildLGroup (q : Stage) (bitsY : Nat) (rY : Tab Nat)
    (d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool) (F : Frame) (O : Oracle)
    (hO : OracleMatches q bitsY rY i_row d_inc F O) :
    evalLGroupSpec O.S O.P1NH O.P1H O.V (buildLGroup q d_row i_row k_slice d_inc) =
      foldBlocksS 0 (fun n k acc => ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (localValOf O q.w i_row) + acc)
      (foldBlocksS 1 (fun n k acc => ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (localValOf O q.w i_row) + acc)
      (foldBlocksS 2 (fun n k acc => ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (localValOf O q.w i_row) + acc)
      (foldBlocksS 3 (fun n k acc => ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (localValOf O q.w i_row) + acc)
      (foldBlocksS 4 (fun n k acc => ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (localValOf O q.w i_row) + acc)
      (foldBlocksS 5 (fun n k acc => ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (localValOf O q.w i_row) + acc)
      (foldBlocksS 6 (fun n k acc => ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (localValOf O q.w i_row) + acc) 0)))))) := by
  have hstep_valid := lgroupStep_valid q bitsY rY d_row i_row k_slice d_inc F O hO
  -- Blocks with k ≥ 4 have localValOf = 0
  have hk_ge4_zero : ∀ n k, n + k ≤ 6 → 4 ≤ k →
      ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (localValOf O q.w i_row) = 0 := by
    intro n k hnk hk4
    obtain ⟨_, hprofs⟩ := blockWord_specs q.w hnk
    trans ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (fun _ => 0)
    · apply ctotal_congr; intro g hg
      obtain ⟨_, hgk, _, _, _, _⟩ := hprofs g (List.mem_filter.mp hg).1
      unfold localValOf
      have h4 : Nat.ble 4 k = true := Nat.ble_eq_true_of_le hk4
      have h41 : Nat.ble 4 (k + 1) = true := Nat.ble_eq_true_of_le (by omega)
      have h42 : Nat.ble 4 (k + 2) = true := Nat.ble_eq_true_of_le (by omega)
      have h43 : Nat.ble 4 (k + 3) = true := Nat.ble_eq_true_of_le (by omega)
      cases (hitTab.get g.hitsIdx).length with
      | zero => simp [hgk, h4]
      | succ m => cases m <;> simp [hgk, h41, h42, h43]
    · exact ctotal_zero _
  -- Thread `hstep_valid` through all 22 (n, k) pairs with k < 4, n + k ≤ 6
  have h22_lt : 22 * 2 ^ 986 < 2 ^ 1024 := by
    have h22 : 22 * 2 ^ 986 ≤ 32 * 2 ^ 986 := Nat.mul_le_mul_right _ (by decide)
    have h32 : 32 * 2 ^ 986 = 2 ^ 991 := by change 2 ^ 5 * 2 ^ 986 = 2 ^ 991; rw [← Nat.pow_add]
    exact Nat.lt_of_le_of_lt h22 (h32 ▸ Nat.pow_lt_pow_right (by decide) (by decide))
  have hmul_step : ∀ m lo, m < 22 → lo ≤ m * 2 ^ 986 → lo + 2 ^ 986 < 2 ^ 1024 := fun m lo hm hlo => by
    have h1 : lo + 2 ^ 986 ≤ (m + 1) * 2 ^ 986 := by rw [Nat.succ_mul]; exact Nat.add_le_add_right hlo _
    have h2 : (m + 1) * 2 ^ 986 ≤ 22 * 2 ^ 986 := Nat.mul_le_mul_right _ hm
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) h22_lt
  have hadd_le : ∀ m lo lo', lo ≤ m * 2 ^ 986 → lo' ≤ lo + 2 ^ 986 → lo' ≤ (m + 1) * 2 ^ 986 := fun m lo lo' h1 h2 => by
    rw [Nat.succ_mul]; exact Nat.le_trans h2 (Nat.add_le_add_right h1 _)
  have h0_le : 0 ≤ 0 * 2 ^ 986 := Nat.zero_le _
  obtain ⟨l1,  hl1,  v1⟩  := hstep_valid 6 0 .nil 0 0 (by decide) (by decide) ⟨rfl, rfl⟩ (hmul_step 0 0 (by decide) h0_le)
  have hl1' : l1 ≤ 1 * 2 ^ 986 := hadd_le 0 0 l1 h0_le hl1
  obtain ⟨l2,  hl2,  v2⟩  := hstep_valid 5 0 _ _ l1 (by decide) (by decide) v1  (hmul_step 1  l1  (by decide) hl1')
  have hl2' : l2 ≤ 2 * 2 ^ 986 := hadd_le 1 l1 l2 hl1' hl2
  obtain ⟨l3,  hl3,  v3⟩  := hstep_valid 4 0 _ _ l2 (by decide) (by decide) v2  (hmul_step 2  l2  (by decide) hl2')
  have hl3' : l3 ≤ 3 * 2 ^ 986 := hadd_le 2 l2 l3 hl2' hl3
  obtain ⟨l4,  hl4,  v4⟩  := hstep_valid 3 0 _ _ l3 (by decide) (by decide) v3  (hmul_step 3  l3  (by decide) hl3')
  have hl4' : l4 ≤ 4 * 2 ^ 986 := hadd_le 3 l3 l4 hl3' hl4
  obtain ⟨l5,  hl5,  v5⟩  := hstep_valid 2 0 _ _ l4 (by decide) (by decide) v4  (hmul_step 4  l4  (by decide) hl4')
  have hl5' : l5 ≤ 5 * 2 ^ 986 := hadd_le 4 l4 l5 hl4' hl5
  obtain ⟨l6,  hl6,  v6⟩  := hstep_valid 1 0 _ _ l5 (by decide) (by decide) v5  (hmul_step 5  l5  (by decide) hl5')
  have hl6' : l6 ≤ 6 * 2 ^ 986 := hadd_le 5 l5 l6 hl5' hl6
  obtain ⟨l7,  hl7,  v7⟩  := hstep_valid 0 0 _ _ l6 (by decide) (by decide) v6  (hmul_step 6  l6  (by decide) hl6')
  have hl7' : l7 ≤ 7 * 2 ^ 986 := hadd_le 6 l6 l7 hl6' hl7
  obtain ⟨l8,  hl8,  v8⟩  := hstep_valid 5 1 _ _ l7 (by decide) (by decide) v7  (hmul_step 7  l7  (by decide) hl7')
  have hl8' : l8 ≤ 8 * 2 ^ 986 := hadd_le 7 l7 l8 hl7' hl8
  obtain ⟨l9,  hl9,  v9⟩  := hstep_valid 4 1 _ _ l8 (by decide) (by decide) v8  (hmul_step 8  l8  (by decide) hl8')
  have hl9' : l9 ≤ 9 * 2 ^ 986 := hadd_le 8 l8 l9 hl8' hl9
  obtain ⟨l10, hl10, v10⟩ := hstep_valid 3 1 _ _ l9 (by decide) (by decide) v9  (hmul_step 9  l9  (by decide) hl9')
  have hl10' : l10 ≤ 10 * 2 ^ 986 := hadd_le 9 l9 l10 hl9' hl10
  obtain ⟨l11, hl11, v11⟩ := hstep_valid 2 1 _ _ l10 (by decide) (by decide) v10 (hmul_step 10 l10 (by decide) hl10')
  have hl11' : l11 ≤ 11 * 2 ^ 986 := hadd_le 10 l10 l11 hl10' hl11
  obtain ⟨l12, hl12, v12⟩ := hstep_valid 1 1 _ _ l11 (by decide) (by decide) v11 (hmul_step 11 l11 (by decide) hl11')
  have hl12' : l12 ≤ 12 * 2 ^ 986 := hadd_le 11 l11 l12 hl11' hl12
  obtain ⟨l13, hl13, v13⟩ := hstep_valid 0 1 _ _ l12 (by decide) (by decide) v12 (hmul_step 12 l12 (by decide) hl12')
  have hl13' : l13 ≤ 13 * 2 ^ 986 := hadd_le 12 l12 l13 hl12' hl13
  obtain ⟨l14, hl14, v14⟩ := hstep_valid 4 2 _ _ l13 (by decide) (by decide) v13 (hmul_step 13 l13 (by decide) hl13')
  have hl14' : l14 ≤ 14 * 2 ^ 986 := hadd_le 13 l13 l14 hl13' hl14
  obtain ⟨l15, hl15, v15⟩ := hstep_valid 3 2 _ _ l14 (by decide) (by decide) v14 (hmul_step 14 l14 (by decide) hl14')
  have hl15' : l15 ≤ 15 * 2 ^ 986 := hadd_le 14 l14 l15 hl14' hl15
  obtain ⟨l16, hl16, v16⟩ := hstep_valid 2 2 _ _ l15 (by decide) (by decide) v15 (hmul_step 15 l15 (by decide) hl15')
  have hl16' : l16 ≤ 16 * 2 ^ 986 := hadd_le 15 l15 l16 hl15' hl16
  obtain ⟨l17, hl17, v17⟩ := hstep_valid 1 2 _ _ l16 (by decide) (by decide) v16 (hmul_step 16 l16 (by decide) hl16')
  have hl17' : l17 ≤ 17 * 2 ^ 986 := hadd_le 16 l16 l17 hl16' hl17
  obtain ⟨l18, hl18, v18⟩ := hstep_valid 0 2 _ _ l17 (by decide) (by decide) v17 (hmul_step 17 l17 (by decide) hl17')
  have hl18' : l18 ≤ 18 * 2 ^ 986 := hadd_le 17 l17 l18 hl17' hl18
  obtain ⟨l19, hl19, v19⟩ := hstep_valid 3 3 _ _ l18 (by decide) (by decide) v18 (hmul_step 18 l18 (by decide) hl18')
  have hl19' : l19 ≤ 19 * 2 ^ 986 := hadd_le 18 l18 l19 hl18' hl19
  obtain ⟨l20, hl20, v20⟩ := hstep_valid 2 3 _ _ l19 (by decide) (by decide) v19 (hmul_step 19 l19 (by decide) hl19')
  have hl20' : l20 ≤ 20 * 2 ^ 986 := hadd_le 19 l19 l20 hl19' hl20
  obtain ⟨l21, hl21, v21⟩ := hstep_valid 1 3 _ _ l20 (by decide) (by decide) v20 (hmul_step 20 l20 (by decide) hl20')
  have hl21' : l21 ≤ 21 * 2 ^ 986 := hadd_le 20 l20 l21 hl20' hl21
  obtain ⟨_, _, v22⟩ := hstep_valid 0 3 _ _ l21 (by decide) (by decide) v21 (hmul_step 21 l21 (by decide) hl21')
  rw [buildLGroup_unfold]; dsimp only
  rw [evalLGroupSpec_flattenLTreeAux O.S O.P1NH O.P1H O.V v22 .nil]
  simp only [evalLGroupSpec, Nat.add_zero]
  exact perm22_alg (fun n k => ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (localValOf O q.w i_row))
    (hk_ge4_zero 0 4 (by decide) (by decide)) (hk_ge4_zero 1 4 (by decide) (by decide))
    (hk_ge4_zero 0 5 (by decide) (by decide)) (hk_ge4_zero 2 4 (by decide) (by decide))
    (hk_ge4_zero 1 5 (by decide) (by decide)) (hk_ge4_zero 0 6 (by decide) (by decide))

private theorem hrp_reorder_alg (F : Nat → Nat) (i : Nat) (hi : i < 7) (hz : ∀ s, s < i → F s = 0) :
    (if i + 0 ≤ 6 then F (i + 0) else 0) +
    ((if i + 1 ≤ 6 then F (i + 1) else 0) +
    ((if i + 2 ≤ 6 then F (i + 2) else 0) +
    ((if i + 3 ≤ 6 then F (i + 3) else 0) +
    ((if i + 4 ≤ 6 then F (i + 4) else 0) +
    ((if i + 5 ≤ 6 then F (i + 5) else 0) +
    ((if i + 6 ≤ 6 then F (i + 6) else 0) + 0)))))) =
    F 0 + (F 1 + (F 2 + (F 3 + (F 4 + (F 5 + F 6))))) := by
  interval_cases i <;>
  · simp only [hz, show ∀ s, s < 0 → False from fun _ h => by omega,
      show 0 < 1 by decide, show 0 < 2 by decide, show 1 < 2 by decide,
      show 0 < 3 by decide, show 1 < 3 by decide, show 2 < 3 by decide,
      show 0 < 4 by decide, show 1 < 4 by decide, show 2 < 4 by decide, show 3 < 4 by decide,
      show 0 < 5 by decide, show 1 < 5 by decide, show 2 < 5 by decide, show 3 < 5 by decide, show 4 < 5 by decide,
      show 0 < 6 by decide, show 1 < 6 by decide, show 2 < 6 by decide, show 3 < 6 by decide, show 4 < 6 by decide, show 5 < 6 by decide,
      Nat.zero_add, Nat.add_zero, if_true, if_false,
      show 1 + 1 = 2 from rfl, show 1 + 2 = 3 from rfl, show 1 + 3 = 4 from rfl, show 1 + 4 = 5 from rfl, show 1 + 5 = 6 from rfl,
      show 2 + 1 = 3 from rfl, show 2 + 2 = 4 from rfl, show 2 + 3 = 5 from rfl, show 2 + 4 = 6 from rfl,
      show 3 + 1 = 4 from rfl, show 3 + 2 = 5 from rfl, show 3 + 3 = 6 from rfl,
      show 4 + 1 = 5 from rfl, show 4 + 2 = 6 from rfl, show 5 + 1 = 6 from rfl,
      show 0 ≤ 6 by decide, show 1 ≤ 6 by decide, show 2 ≤ 6 by decide, show 3 ≤ 6 by decide,
      show 4 ≤ 6 by decide, show 5 ≤ 6 by decide, show 6 ≤ 6 by decide,
      show ¬(7 ≤ 6) by decide, show ¬(8 ≤ 6) by decide, show ¬(9 ≤ 6) by decide,
      show ¬(10 ≤ 6) by decide, show ¬(11 ≤ 6) by decide, show ¬(12 ≤ 6) by decide]
    try ac_rfl

private theorem add7_pair_alg (a b c : Nat → Nat) (h : ∀ s, s ≤ 6 → a s + b s = c s) :
    (a 0 + (a 1 + (a 2 + (a 3 + (a 4 + (a 5 + a 6)))))) +
    (b 0 + (b 1 + (b 2 + (b 3 + (b 4 + (b 5 + b 6)))))) =
    c 0 + (c 1 + (c 2 + (c 3 + (c 4 + (c 5 + c 6))))) := by
  rw [← h 0 (by decide), ← h 1 (by decide), ← h 2 (by decide), ← h 3 (by decide),
      ← h 4 (by decide), ← h 5 (by decide), ← h 6 (by decide)]
  ac_rfl

private theorem foldBlocks7_split (g : Nat → Nat → Nat) :
    foldBlocksS 0 (fun n k acc => g n k + acc)
    (foldBlocksS 1 (fun n k acc => g n k + acc)
    (foldBlocksS 2 (fun n k acc => g n k + acc)
    (foldBlocksS 3 (fun n k acc => g n k + acc)
    (foldBlocksS 4 (fun n k acc => g n k + acc)
    (foldBlocksS 5 (fun n k acc => g n k + acc)
    (foldBlocksS 6 (fun n k acc => g n k + acc) 0)))))) =
    foldBlocksS 0 (fun n k acc => g n k + acc) 0 +
    (foldBlocksS 1 (fun n k acc => g n k + acc) 0 +
    (foldBlocksS 2 (fun n k acc => g n k + acc) 0 +
    (foldBlocksS 3 (fun n k acc => g n k + acc) 0 +
    (foldBlocksS 4 (fun n k acc => g n k + acc) 0 +
    (foldBlocksS 5 (fun n k acc => g n k + acc) 0 +
     foldBlocksS 6 (fun n k acc => g n k + acc) 0))))) := by
  have hsplit : ∀ (s : Nat) (init : Nat),
      foldBlocksS s (fun n k acc => g n k + acc) init = foldBlocksS s (fun n k acc => g n k + acc) 0 + init := by
    intro s init; match s with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp only [foldBlocksS, Nat.add_zero]; try ac_rfl | _ + 7 => simp [foldBlocksS]
  rw [hsplit 0, hsplit 1, hsplit 2, hsplit 3, hsplit 4, hsplit 5]

private theorem evalOracleHalf_eq (q : Stage) (bitsY : Nat) (rY : Tab Nat)
    (d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool) (F : Frame) (O : Oracle)
    (hi : i_row < 7) (hj : q.j ≠ 0) (hb15 : 15 ≤ bitsY) (hb16 : bitsY ≤ 16)
    (hO : OracleMatches q bitsY rY i_row d_inc F O) :
    evalRPlanOracle O (buildRPlan q bitsY rY d_row i_row k_slice d_inc) +
    evalLGroupSpec O.S O.P1NH O.P1H O.V (buildLGroup q d_row i_row k_slice d_inc) =
      ctotal ((slice q.plan (lineAt q.w d_row i_row) k_slice).filter (fun g => g.inc == d_inc))
        (fun g => walk F q.j (compile q.w g)) := by
  have hlt_zero : ∀ s, s < i_row → s ≤ 6 →
      foldBlocksS s (fun n k acc =>
        ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc))
          (fun g =>
            let r := Nat.sub (Nat.add g.n g.k) i_row
            let rF := resetPairF O q.w bitsY rY d_inc g
            let rT := resetPairT O q.w bitsY rY d_inc g
            ((O.S r false).1 * rF.1 + (O.S r false).2 * rF.2) +
            ((O.S r true).1  * rT.1 + (O.S r true).2  * rT.2)) + acc) 0 = 0 := by
    intro s hlt hs6
    have hz : ∀ n k, n + k = s →
        ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc))
          (fun g =>
            let r := Nat.sub (Nat.add g.n g.k) i_row
            let rF := resetPairF O q.w bitsY rY d_inc g
            let rT := resetPairT O q.w bitsY rY d_inc g
            ((O.S r false).1 * rF.1 + (O.S r false).2 * rF.2) +
            ((O.S r true).1  * rT.1 + (O.S r true).2  * rT.2)) = 0 := fun n k hnk => by
      obtain ⟨_, hprofs⟩ := blockWord_specs q.w (n := n) (k := k) (by omega)
      rw [ctotal_filter]; trans ctotal (unpackBlock (blockWord q.w n k)) (fun _ => 0)
      · apply ctotal_congr; intro g hg
        obtain ⟨_, _, hgi_le, _, _, _⟩ := hprofs g hg
        have hne : Nat.beq i_row g.i = false := Bool.eq_false_iff.mpr (fun h => by have := Nat.eq_of_beq_eq_true h; omega)
        simp [isSliceMatch, isRowMatch, hne]
      · exact ctotal_zero _
    rw [foldBlocksS_congr s (g2 := fun _ _ => 0) hz]
    match s with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | _ + 7 => omega
  have hrp_sum : evalRPlanOracle O (buildRPlan q bitsY rY d_row i_row k_slice d_inc) =
      foldBlocksS 0 (fun n k acc => ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (fun g => let r := Nat.sub (Nat.add g.n g.k) i_row; let rF := resetPairF O q.w bitsY rY d_inc g; let rT := resetPairT O q.w bitsY rY d_inc g; ((O.S r false).1 * rF.1 + (O.S r false).2 * rF.2) + ((O.S r true).1 * rT.1 + (O.S r true).2 * rT.2)) + acc)
      (foldBlocksS 1 (fun n k acc => ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (fun g => let r := Nat.sub (Nat.add g.n g.k) i_row; let rF := resetPairF O q.w bitsY rY d_inc g; let rT := resetPairT O q.w bitsY rY d_inc g; ((O.S r false).1 * rF.1 + (O.S r false).2 * rF.2) + ((O.S r true).1 * rT.1 + (O.S r true).2 * rT.2)) + acc)
      (foldBlocksS 2 (fun n k acc => ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (fun g => let r := Nat.sub (Nat.add g.n g.k) i_row; let rF := resetPairF O q.w bitsY rY d_inc g; let rT := resetPairT O q.w bitsY rY d_inc g; ((O.S r false).1 * rF.1 + (O.S r false).2 * rF.2) + ((O.S r true).1 * rT.1 + (O.S r true).2 * rT.2)) + acc)
      (foldBlocksS 3 (fun n k acc => ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (fun g => let r := Nat.sub (Nat.add g.n g.k) i_row; let rF := resetPairF O q.w bitsY rY d_inc g; let rT := resetPairT O q.w bitsY rY d_inc g; ((O.S r false).1 * rF.1 + (O.S r false).2 * rF.2) + ((O.S r true).1 * rT.1 + (O.S r true).2 * rT.2)) + acc)
      (foldBlocksS 4 (fun n k acc => ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (fun g => let r := Nat.sub (Nat.add g.n g.k) i_row; let rF := resetPairF O q.w bitsY rY d_inc g; let rT := resetPairT O q.w bitsY rY d_inc g; ((O.S r false).1 * rF.1 + (O.S r false).2 * rF.2) + ((O.S r true).1 * rT.1 + (O.S r true).2 * rT.2)) + acc)
      (foldBlocksS 5 (fun n k acc => ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (fun g => let r := Nat.sub (Nat.add g.n g.k) i_row; let rF := resetPairF O q.w bitsY rY d_inc g; let rT := resetPairT O q.w bitsY rY d_inc g; ((O.S r false).1 * rF.1 + (O.S r false).2 * rF.2) + ((O.S r true).1 * rT.1 + (O.S r true).2 * rT.2)) + acc)
      (foldBlocksS 6 (fun n k acc => ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc)) (fun g => let r := Nat.sub (Nat.add g.n g.k) i_row; let rF := resetPairF O q.w bitsY rY d_inc g; let rT := resetPairT O q.w bitsY rY d_inc g; ((O.S r false).1 * rF.1 + (O.S r false).2 * rF.2) + ((O.S r true).1 * rT.1 + (O.S r true).2 * rT.2)) + acc) 0)))))) := by
    unfold buildRPlan
    have hstep_r := evalRPlanOracle_addRPlanStep q bitsY rY d_row i_row k_slice d_inc F O hb15 hb16 hO
    rw [hstep_r 0, hstep_r 1, hstep_r 2, hstep_r 3, hstep_r 4, hstep_r 5, hstep_r 6]
    have hnil : evalRPlanOracle O .nil = 0 := rfl
    rw [hnil]
    have hcongr_r : ∀ r, i_row + r ≤ 6 →
        foldBlocksS (i_row + r) (fun n k acc =>
          ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc))
            (fun g => let rF := resetPairF O q.w bitsY rY d_inc g; let rT := resetPairT O q.w bitsY rY d_inc g;
              ((O.S r false).1 * rF.1 + (O.S r false).2 * rF.2) + ((O.S r true).1 * rT.1 + (O.S r true).2 * rT.2)) + acc) 0 =
        foldBlocksS (i_row + r) (fun n k acc =>
          ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc))
            (fun g => let r' := Nat.sub (Nat.add g.n g.k) i_row; let rF := resetPairF O q.w bitsY rY d_inc g; let rT := resetPairT O q.w bitsY rY d_inc g;
              ((O.S r' false).1 * rF.1 + (O.S r' false).2 * rF.2) + ((O.S r' true).1 * rT.1 + (O.S r' true).2 * rT.2)) + acc) 0 := by
      intro r hr; apply foldBlocksS_congr; intro n k hnk
      obtain ⟨_, hprofs⟩ := blockWord_specs q.w (n := n) (k := k) (by omega)
      apply ctotal_congr; intro g hg
      obtain ⟨hgn, hgk, _, _, _, _⟩ := hprofs g (List.mem_filter.mp hg).1
      have hr' : Nat.sub (Nat.add g.n g.k) i_row = r := by rw [hgn, hgk]; change n + k - i_row = r; omega
      rw [hr']
    rw [foldBlocks7_split]
    have hif : ∀ r, (if i_row + r ≤ 6 then
        foldBlocksS (i_row + r) (fun n k acc =>
          ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc))
            (fun g => let rF := resetPairF O q.w bitsY rY d_inc g; let rT := resetPairT O q.w bitsY rY d_inc g;
              ((O.S r false).1 * rF.1 + (O.S r false).2 * rF.2) + ((O.S r true).1 * rT.1 + (O.S r true).2 * rT.2)) + acc) 0
      else 0) = (if i_row + r ≤ 6 then
        foldBlocksS (i_row + r) (fun n k acc =>
          ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc))
            (fun g => let r' := Nat.sub (Nat.add g.n g.k) i_row; let rF := resetPairF O q.w bitsY rY d_inc g; let rT := resetPairT O q.w bitsY rY d_inc g;
              ((O.S r' false).1 * rF.1 + (O.S r' false).2 * rF.2) + ((O.S r' true).1 * rT.1 + (O.S r' true).2 * rT.2)) + acc) 0
      else 0) := fun r => by
      by_cases hr : i_row + r ≤ 6
      · rw [if_pos hr, if_pos hr, hcongr_r r hr]
      · rw [if_neg hr, if_neg hr]
    rw [hif 0, hif 1, hif 2, hif 3, hif 4, hif 5, hif 6]
    exact hrp_reorder_alg (fun s => foldBlocksS s (fun n k acc =>
        ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc))
          (fun g => let r' := Nat.sub (Nat.add g.n g.k) i_row; let rF := resetPairF O q.w bitsY rY d_inc g; let rT := resetPairT O q.w bitsY rY d_inc g;
            ((O.S r' false).1 * rF.1 + (O.S r' false).2 * rF.2) + ((O.S r' true).1 * rT.1 + (O.S r' true).2 * rT.2)) + acc) 0)
      i_row hi (fun s hs => hlt_zero s hs (by omega))
  rw [hrp_sum, evalLGroupOracle_buildLGroup q bitsY rY d_row i_row k_slice d_inc F O hO]
  unfold slice lineAt
  rw [slice_lineAt_filter q.plan q.w, ctotal_filter, gridCatalog_ctotal_28,
      foldBlocks7_split, foldBlocks7_split, foldBlocks7_split]
  have hcomb : ∀ s, s ≤ 6 →
      foldBlocksS s (fun n k acc =>
        ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc))
          (fun g => let r := Nat.sub (Nat.add g.n g.k) i_row; let rF := resetPairF O q.w bitsY rY d_inc g; let rT := resetPairT O q.w bitsY rY d_inc g;
            ((O.S r false).1 * rF.1 + (O.S r false).2 * rF.2) + ((O.S r true).1 * rT.1 + (O.S r true).2 * rT.2)) + acc) 0 +
      foldBlocksS s (fun n k acc =>
        ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc))
          (localValOf O q.w i_row) + acc) 0 =
      foldBlocksS s (fun n k acc =>
        ctotal (unpackBlock (blockWord q.w n k))
          (fun g => if isSliceMatch q.plan d_row i_row k_slice d_inc g = true then walk F q.j (compile q.w g) else 0) + acc) 0 := by
    intro s hs6
    rw [← foldBlocksS_add]; apply foldBlocksS_congr; intro n k hnk
    obtain ⟨_, hprofs⟩ := blockWord_specs q.w (n := n) (k := k) (by omega)
    rw [← ctotal_add, ← ctotal_filter]; apply ctotal_congr; intro g hg
    obtain ⟨hg_u, hg_f⟩ := List.mem_filter.mp hg
    obtain ⟨hgn, hgk, _, hp52, hlen7, _⟩ := hprofs g hg_u
    unfold isSliceMatch isRowMatch at hg_f
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.beq_eq] at hg_f
    exact (walk_split_profile hO hj g hg_f.1.1.2.symm hg_f.1.2 (by omega) hp52 hlen7).symm
  simp only [Nat.add_zero]
  exact add7_pair_alg
    (fun s => foldBlocksS s (fun n k acc =>
      ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc))
        (fun g => let r := Nat.sub (Nat.add g.n g.k) i_row; let rF := resetPairF O q.w bitsY rY d_inc g; let rT := resetPairT O q.w bitsY rY d_inc g;
          ((O.S r false).1 * rF.1 + (O.S r false).2 * rF.2) + ((O.S r true).1 * rT.1 + (O.S r true).2 * rT.2)) + acc) 0)
    (fun s => foldBlocksS s (fun n k acc =>
      ctotal ((unpackBlock (blockWord q.w n k)).filter (isSliceMatch q.plan d_row i_row k_slice d_inc))
        (localValOf O q.w i_row) + acc) 0)
    (fun s => foldBlocksS s (fun n k acc =>
      ctotal (unpackBlock (blockWord q.w n k))
        (fun g => if isSliceMatch q.plan d_row i_row k_slice d_inc g = true then walk F q.j (compile q.w g) else 0) + acc) 0)
    hcomb

-- Instantiate `OracleMatches` for Exact (`evalK0Half`) and Group (`evalGroupClass`)
private theorem ceil_one_alg (x : Nat) :
    ShrincsGolfCandidate.M_2daee235e8c9e93f.AggregateCoins.ceil x 1 = x := by
  unfold ShrincsGolfCandidate.M_2daee235e8c9e93f.AggregateCoins.ceil
  change (x + 1 - 1) / 1 = x; rw [Nat.div_one, Nat.add_sub_cancel]

private theorem ask_nil_eq_Q192 (f : Book) (z : Nat) (a : Nat × Bool) :
    ask f z [] 0 a = Q192 := by
  have hl : lookup f (slot (label []) (seesHead [] && a.2)) 0 a.1 0 0 = [(0, Q192)] := rfl
  unfold ask
  rw [bindN_eq, bindN_eq, List.length_nil, hl]
  have hev : ∀ x : Nat, ShrincsGolfCandidate.M_2daee235e8c9e93f.AggregateCoins.eval [(0, x)] z = x := fun x => by
    unfold ShrincsGolfCandidate.M_2daee235e8c9e93f.AggregateCoins.eval
      ShrincsGolfCandidate.M_2daee235e8c9e93f.AggregateCoins.total
      ShrincsGolfCandidate.M_2daee235e8c9e93f.AggregateCoins.monomial
    dsimp only [List.foldr]
    rw [show Nat.pow z 0 = 1 from Nat.pow_zero z, show Nat.pow 100 0 = 1 from rfl,
        show Nat.mul 1 x = x from Nat.one_mul x, ceil_one_alg, nat_add_eq, Nat.add_zero]
  exact hev Q192

private theorem oracle_exact_matches (q : Stage) (bitsY : Nat) (rY : Tab Nat)
    (i_row : Nat) (d_inc : Bool) {ti : Nat} (hti : ti < 121)
    (hi : i_row < 7) (hj : q.j ≠ 0) (hz : q.z < 2048)
    (hz0 : Nat.land (wordChunk q 0) 4294967295 = 0) :
    let late := (basis q.w).late
    let tm := tagMeta ti
    let ugs0 := Nat.land tm 255
    let ugs := Bool.rec ugs0 (Nat.land ugs0 15) late
    let hd := Nat.beq (Nat.land (Nat.shiftRight tm 8) 1) 1
    let pi := Nat.land (Nat.shiftRight tm 9) 63
    let y := tagY late d_inc i_row ti
    OracleMatches q bitsY rY i_row d_inc
      (exactFrame q.b q.z late q.f (Digits.rows bitsY rY) (tagTab.get ti))
      ⟨eStockPair q q.z i_row late ugs,
       fun p kc => priceAtIdx q q.z p (Nat.add (Nat.mul y 7) kc),
       fun p kc => if hd then priceAtIdx q q.z (Nat.add p 3) (Nat.add (Nat.mul y 7) kc)
                   else priceAtIdx q q.z p (Nat.add (Nat.mul y 7) kc),
       fun p kc => priceAtIdx q q.z p (Nat.add (Nat.mul y 3) kc),
       fun p kc => if hd then priceAtIdx q q.z (Nat.add p 3) (Nat.add (Nat.mul y 3) kc)
                   else priceAtIdx q q.z p (Nat.add (Nat.mul y 3) kc),
       eVecDK bitsY rY d_inc pi⟩ := by
  dsimp only
  have hts := tagMeta_specs hti
  have hobs : observation (basis q.w).late d_inc i_row (tagTab.get ti) =
      (tagY (basis q.w).late d_inc i_row ti, Nat.beq (Nat.land (Nat.shiftRight (tagMeta ti) 8) 1) 1) := by
    have h1 := tagY_eq (basis q.w).late d_inc (i_row := i_row) (by omega) hti
    have h2 := hts.2.2.2.2.1
    cases h : observation (basis q.w).late d_inc i_row (tagTab.get ti) with
    | mk ox oh =>
      rw [h] at h1
      have hoh : oh = ((tagTab.get ti).head? != some 0) := by
        unfold observation at h; rw [bindN_eq, force_eq] at h; injection h with _ h'; exact h'.symm
      rw [h1, h2, hoh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r c; exact eStockPair_eq q q.z i_row (basis q.w).late hti r c
  · unfold exactFrame; dsimp only; rw [ask_eq, ask_nil_eq_Q192]
  · intro p hp hlen kc hkc
    unfold exactFrame; dsimp only
    rw [ask_eq, ← Access.request_ok, hobs, ← priceAtIdx_eq q q.z hp _ _ hkc (by omega) hz0]
    simp only [hlen, Nat.beq_refl, if_true]
    cases Nat.ble 49 p <;> cases Nat.beq (Nat.land (Nat.shiftRight (tagMeta ti) 8) 1) 1 <;> rfl
  · intro p hp hlen kc hkc
    unfold exactFrame; dsimp only
    rw [ask_eq, ← Access.request_ok, hobs, ← priceAtIdx_eq q q.z hp _ _ hkc (by omega) hz0]
    have hne1 : Nat.beq (hitTab.get p).length 1 = false := Bool.eq_false_iff.mpr (fun h => by have := Nat.eq_of_beq_eq_true h; omega)
    simp only [hne1, Bool.false_eq_true, if_false]
    cases Nat.ble 49 p <;> cases Nat.beq (Nat.land (Nat.shiftRight (tagMeta ti) 8) 1) 1 <;> rfl
  · intro p _ kc _
    refine ⟨priceAtIdx_lt hz, ?_, priceAtIdx_lt hz, ?_⟩ <;> (split <;> exact priceAtIdx_lt hz)
  · intro n _ k hk4 hk16
    unfold exactFrame; dsimp only
    rw [← dstTagIdxUpd_eq hti hk16]; unfold dstTagIdxUpd; rw [bool_rec_eq, if_pos (Nat.ble_eq_true_of_le hk4)]
  · intro n hn u hu h
    rw [hts.2.2.2.2.2.1]; exact (eVecDK_eq bitsY rY d_inc hti hn hu hj).1
  · intro n hn u hu h
    rw [hts.2.2.2.2.2.1]; exact (eVecDK_eq bitsY rY d_inc hti hn hu hj).2

private theorem oracle_group_matches (q : Stage) (bitsY : Nat) (rY : Tab Nat)
    (i_row : Nat) (d_inc : Bool) {m cls : Nat}
    (hm : m = 2 ∨ m = 6 ∨ m = 20) (hc : cls < poolCap m)
    (hne : ∃ ti0, ti0 ∈ nchunkToList (poolChunk m cls))
    (hi : i_row < 7) (hj : q.j ≠ 0) (hz : q.z < 2048)
    (hz0 : Nat.land (wordChunk q 0) 4294967295 = 0) :
    let late := (basis q.w).late
    OracleMatches q bitsY rY i_row d_inc
      (combine q.b q.z late q.f (Digits.rows bitsY rY) (pool m cls))
      ⟨gStockPair q q.z late i_row m cls,
       fun p kc => gPrice q q.z late d_inc i_row m cls p 7 kc,
       fun p kc => gPrice q q.z late d_inc i_row m cls p 7 kc,
       fun p kc => gPrice q q.z late d_inc i_row m cls p 3 kc,
       fun p kc => gPrice q q.z late d_inc i_row m cls p 3 kc,
       gVecDK bitsY rY d_inc m cls⟩ := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r c; exact gStockPair_eq q q.z (basis q.w).late i_row m cls r c hm hc _
  · unfold combine; dsimp only
    obtain ⟨ti0, hti0⟩ := hne
    have ht0 : tagTab.get ti0 ∈ pool m cls := (mem_pool_iff hm hc _).mpr ⟨ti0, hti0, rfl⟩
    have hob0 : observation (basis q.w).late d_inc i_row (tagTab.get ti0) ∈
        imageOf (pool m cls) (observation (basis q.w).late d_inc i_row) :=
      List.mem_eraseDups.mpr (List.mem_map_of_mem ht0)
    apply Nat.le_antisymm
    · exact largest_le_iff.mpr fun a _ => by rw [ask_nil_eq_Q192]
    · have h := below_largest hob0 (ask q.f q.z [] 0); rwa [ask_nil_eq_Q192] at h
  · intro p hp hlen kc hkc
    have hg := gPrice_eq q q.z (basis q.w).late d_inc (i_row := i_row) (by omega) hm hc hp hkc (by omega) hz0 (Digits.rows bitsY rY)
    simp only [hlen, Nat.beq_refl, if_true] at hg
    split <;> exact hg
  · intro p hp hlen kc hkc
    have hg := gPrice_eq q q.z (basis q.w).late d_inc (i_row := i_row) (by omega) hm hc hp hkc (by omega) hz0 (Digits.rows bitsY rY)
    have hne1 : Nat.beq (hitTab.get p).length 1 = false := Bool.eq_false_iff.mpr (fun h => by have := Nat.eq_of_beq_eq_true h; omega)
    simp only [hne1, Bool.false_eq_true, if_false] at hg
    split <;> exact hg
  · intro p _ kc _
    exact ⟨gPrice_lt hz _ _ _ _ _ _ _ _, gPrice_lt hz _ _ _ _ _ _ _ _, gPrice_lt hz _ _ _ _ _ _ _ _, gPrice_lt hz _ _ _ _ _ _ _ _⟩
  · intro n _ k hk4 hk16
    unfold combine; dsimp only
    have hgr := gRec_eq_after bitsY rY d_inc (n := n) (k := k) hm hc hne hk16
    dsimp only at hgr
    unfold gRec at hgr; rw [bool_rec_eq, if_pos (Nat.ble_eq_true_of_le hk4), nat_add_eq, Nat.zero_add] at hgr
    have hr0 := recAtTag_eq bitsY rY d_inc n (ti := 0) (by decide)
    dsimp only at hr0
    rw [← hgr, hr0]
  · intro n hn u hu h
    exact (gVecDK_eq bitsY rY d_inc hm hc hne hn hu hj).1
  · intro n hn u hu h
    exact (gVecDK_eq bitsY rY d_inc hm hc hne hn hu hj).2

private theorem evalRPlanOracle_set_V (S : Nat → Bool → Nat × Nat)
    (P1NH P1H P2NH P2H : Nat → Nat → Nat) (V1 V2 : Nat → Nat) (rp : RPlan) :
    evalRPlanOracle ⟨S, P1NH, P1H, P2NH, P2H, V1⟩ rp =
    evalRPlanOracle ⟨S, P1NH, P1H, P2NH, P2H, V2⟩ rp := by
  induction rp with
  | nil => rfl
  | step r u0 f1NH f1H f2NH f2H t1NH t1H t2NH t2H rest ih =>
    rw [evalRPlanOracle_step, evalRPlanOracle_step, ih]

private theorem evalK0Half_sum_eq (q : Stage) (bitsY : Nat) (rY : Tab Nat)
    (d_row : Bool) (i_row : Nat) {ti : Nat} (hti : ti < 121)
    (hi : i_row < 7) (hj : q.j ≠ 0) (hz : q.z < 2048)
    (hb15 : 15 ≤ bitsY) (hb16 : bitsY ≤ 16)
    (hz0 : Nat.land (wordChunk q 0) 4294967295 = 0) :
    Nat.add (evalK0Half q q.z bitsY rY (basis q.w).late d_row i_row 0 false ti)
            (evalK0Half q q.z bitsY rY (basis q.w).late d_row i_row 0 true  ti) =
      ctotal (program q.plan q.w d_row i_row 0)
        (walk (exactFrame q.b q.z (basis q.w).late q.f (Digits.rows bitsY rY) (tagTab.get ti)) q.j) := by
  have hhalf : ∀ d_inc : Bool,
      evalK0Half q q.z bitsY rY (basis q.w).late d_row i_row 0 d_inc ti =
        ctotal ((slice q.plan (lineAt q.w d_row i_row) 0).filter (fun g => g.inc == d_inc))
          (fun g => walk (exactFrame q.b q.z (basis q.w).late q.f (Digits.rows bitsY rY) (tagTab.get ti)) q.j (compile q.w g)) := by
    intro d_inc
    unfold evalK0Half localCoeffsChunk
    simp only [bindN_eq, force_eq]
    rw [evalRPlanK0_eq_oracle, evalWChunk_dwToWChunk, evalDWList_evalLGroupToDW]
    have hO := oracle_exact_matches q bitsY rY i_row d_inc hti hi hj hz hz0
    dsimp only at hO
    rw [evalRPlanOracle_set_V (V2 := eVecDK bitsY rY d_inc (Nat.land (Nat.shiftRight (tagMeta ti) 9) 63)), nat_add_eq]
    exact evalOracleHalf_eq q bitsY rY d_row i_row 0 d_inc _ _ hi hj hb15 hb16 hO
  rw [nat_add_eq, hhalf false, hhalf true, program, ctotal_map]
  exact (ctotal_split_bool (slice q.plan (lineAt q.w d_row i_row) 0) (fun g => g.inc) _).symm

private theorem evalGroupClass_eq (q : Stage) (bitsY : Nat) (rY : Tab Nat)
    (d_row : Bool) (i_row m k_slice cls : Nat)
    (hm : m = 2 ∨ m = 6 ∨ m = 20) (hc : cls < poolCap m)
    (hne : ∃ ti0, ti0 ∈ nchunkToList (poolChunk m cls))
    (hi : i_row < 7) (hj : q.j ≠ 0) (hz : q.z < 2048)
    (hb15 : 15 ≤ bitsY) (hb16 : bitsY ≤ 16)
    (hz0 : Nat.land (wordChunk q 0) 4294967295 = 0) :
    evalGroupClass q q.z bitsY rY (basis q.w).late d_row i_row m k_slice cls =
      ctotal (program q.plan q.w d_row i_row k_slice)
        (walk (combine q.b q.z (basis q.w).late q.f (Digits.rows bitsY rY) (pool m cls)) q.j) := by
  have hhalf : ∀ d_inc : Bool,
      evalGroupHalf q q.z bitsY rY (basis q.w).late d_row i_row m k_slice cls d_inc =
        ctotal ((slice q.plan (lineAt q.w d_row i_row) k_slice).filter (fun g => g.inc == d_inc))
          (fun g => walk (combine q.b q.z (basis q.w).late q.f (Digits.rows bitsY rY) (pool m cls)) q.j (compile q.w g)) := by
    intro d_inc
    unfold evalGroupHalf
    rw [evalRPlanGroup_eq_oracle, evalGroupLGroup_eq_spec]
    have hO := oracle_group_matches q bitsY rY i_row d_inc hm hc hne hi hj hz hz0
    dsimp only at hO
    rw [evalRPlanOracle_set_V (V2 := gVecDK bitsY rY d_inc m cls), nat_add_eq]
    exact evalOracleHalf_eq q bitsY rY d_row i_row k_slice d_inc _ _ hi hj hb15 hb16 hO
  unfold evalGroupClass
  rw [nat_add_eq, hhalf false, hhalf true, program, ctotal_map]
  exact (ctotal_split_bool (slice q.plan (lineAt q.w d_row i_row) k_slice) (fun g => g.inc) _).symm

-- =========================================================================
-- SECTION 9: TOP-LEVEL SOUNDNESS THEOREMS (`box_sound`, `to_vanish`, `to_short`, ...)
-- =========================================================================

theorem innerFast_eq (q : Stage) (bitsY : Nat) (rY : Tab Nat)
    (d_row : Bool) {i_row ti : Nat} (hi : i_row < 7) (hti : ti < 121)
    (hz : q.z < 2048) (hb15 : 15 ≤ bitsY) (hb16 : bitsY ≤ 16)
    (hz0 : Nat.land (wordChunk q 0) 4294967295 = 0)
    (hsm : q.plan.small = 0) (hmd : q.plan.medium = 6 ∨ q.plan.medium = 20)
    (hlg : q.plan.large = 2) (hj : q.j ≠ 0) :
    innerFast q q.z bitsY rY (basis q.w).late d_row i_row q.plan.medium q.plan.large ti =
      ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.inner
        q.plan q.b q.z q.j q.f (Digits.rows bitsY rY) q.w d_row (tagTab.get ti) i_row := by
  have hex := List.all_eq_true.mp exactAt_zero_check ti (List.mem_range.mpr hti)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hex
  have hex0  : exactAt 0  (tagTab.get ti) = true  := hex.1.1.1
  have hex2  : exactAt 2  (tagTab.get ti) = false := hex.1.1.2
  have hex6  : exactAt 6  (tagTab.get ti) = false := hex.1.2
  have hex20 : exactAt 20 (tagTab.get ti) = false := hex.2
  have hts := tagMeta_specs hti
  unfold innerFast ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.inner
    ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.path
    ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.run
  dsimp only
  rw [hsm, hlg, hex0, hex2, if_pos rfl, if_neg Bool.false_ne_true]
  simp only [bindN_eq, nat_add_eq, Nat.zero_add]
  have hm1_ex : exactAt q.plan.medium (tagTab.get ti) = false := by rcases hmd with h | h <;> rw [h] <;> [exact hex6; exact hex20]
  have hm1_cls : tagClass q.plan.medium ti = classOf q.plan.medium (tagTab.get ti) := by
    rcases hmd with h | h <;> rw [h] <;> [exact hts.2.2.2.2.2.2.2.1; exact hts.2.2.2.2.2.2.1]
  have hm2_cls : tagClass 2 ti = classOf 2 (tagTab.get ti) := hts.2.2.2.2.2.2.2.2.1
  have hm1_or : q.plan.medium = 2 ∨ q.plan.medium = 6 ∨ q.plan.medium = 20 := Or.inr hmd
  have hm2_or : (2 : Nat) = 2 ∨ (2 : Nat) = 6 ∨ (2 : Nat) = 20 := Or.inl rfl
  have hc1 := classOf_lt_poolCap hm1_or hti
  have hc2 := classOf_lt_poolCap hm2_or hti
  have hne1 : ∃ ti0, ti0 ∈ nchunkToList (poolChunk q.plan.medium (classOf q.plan.medium (tagTab.get ti))) :=
    ⟨ti, (mem_poolChunk_iff hm1_or hc1).mpr ⟨hti, rfl⟩⟩
  have hne2 : ∃ ti0, ti0 ∈ nchunkToList (poolChunk 2 (classOf 2 (tagTab.get ti))) :=
    ⟨ti, (mem_poolChunk_iff hm2_or hc2).mpr ⟨hti, rfl⟩⟩
  rw [hm1_ex, if_neg Bool.false_ne_true, hm1_cls, hm2_cls]
  rw [← nat_add_eq (evalK0Half _ _ _ _ _ _ _ _ false _),
      evalK0Half_sum_eq q bitsY rY d_row i_row hti hi hj hz hb15 hb16 hz0,
      evalGroupClass_eq q bitsY rY d_row i_row q.plan.medium 1 _ hm1_or hc1 hne1 hi hj hz hb15 hb16 hz0,
      evalGroupClass_eq q bitsY rY d_row i_row 2 2 _ hm2_or hc2 hne2 hi hj hz hb15 hb16 hz0]

private theorem read_zero_eq_zero (k : Slot) : read 0 k = 0 := by
  cases k with
  | first => rfl
  | fresh | repaired | broad | compact | clean =>
    unfold ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.read caps; dsimp only
    rw [lane_eq_prim, shiftRight_eq_div, Nat.zero_div]; change 0 &&& _ = 0; exact Nat.zero_and _

private theorem invoiceQ_zero_eq_zero : invoiceQ 0 = 0 := by
  unfold invoiceQ ShrincsGolfCandidate.M_2daee235e8c9e93f.AggregateCoins.ceil
  have hD : 1 ≤ denomSQ := by unfold denomSQ S240 Q192; exact Nat.mul_pos (Nat.two_pow_pos 240) (Nat.two_pow_pos 192)
  change (0 + denomSQ - 1) / denomSQ = 0
  rw [Nat.zero_add]
  exact Nat.div_eq_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hD) Nat.zero_lt_one)

theorem box_sound (q : Stage) (bitsY : Nat) (rY : Tab Nat) (bitsZ : Nat) (rZ : Tab Nat)
    (rows ts : List Nat) (hts : ∀ ti ∈ ts, ti < 121)
    (h : box q bitsY rY bitsZ rZ rows ts = true) :
    q.rectangle (Digits.rows bitsY rY) (Digits.rows bitsZ rZ) rows ts = true := by
  unfold box at h
  rw [bindN_eq, bool_rec_eq] at h
  by_cases hguard :
      (Nat.blt q.z 2048 && Nat.ble 15 bitsY && Nat.ble bitsY 16 &&
       Nat.beq (Nat.land (wordChunk q 0) 4294967295) 0 &&
       Nat.beq q.plan.small 0 &&
       (Nat.beq q.plan.medium 6 || Nat.beq q.plan.medium 20) && Nat.beq q.plan.large 2 &&
       !Nat.beq q.j 0) = true
  · rw [if_pos hguard, force_eq, bindN_eq, bindN_eq] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hguard
    have hz   : q.z < 2048 := Nat.blt_eq.mp hguard.1.1.1.1.1.1.1
    have hb15 : 15 ≤ bitsY := Nat.le_of_ble_eq_true hguard.1.1.1.1.1.1.2
    have hb16 : bitsY ≤ 16 := Nat.le_of_ble_eq_true hguard.1.1.1.1.1.2
    have hz0  : Nat.land (wordChunk q 0) 4294967295 = 0 := Nat.eq_of_beq_eq_true hguard.1.1.1.1.2
    have hsm  : q.plan.small = 0 := Nat.eq_of_beq_eq_true hguard.1.1.1.2
    have hmd  : q.plan.medium = 6 ∨ q.plan.medium = 20 :=
      hguard.1.1.2.elim (fun h6 => Or.inl (Nat.eq_of_beq_eq_true h6)) (fun h20 => Or.inr (Nat.eq_of_beq_eq_true h20))
    have hlg  : q.plan.large = 2 := Nat.eq_of_beq_eq_true hguard.1.2
    have hj   : q.j ≠ 0 := fun hj0 => by rw [hj0] at hguard; cases hguard.2
    have hall := List.all_eq_true.mp h
    unfold Stage.rectangle
    rw [List.all_eq_true]
    intro r hr
    have hr_ok := hall r hr
    dsimp only at hr_ok
    rw [force_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq, bool_rec_eq] at hr_ok
    set d_row := Nat.ble 8 r
    set i_row := Nat.mod r 8
    set v := credit (highN q.b q.z q.M (Digits.rows bitsY rY) q.a d_row i_row)
    rw [List.all_eq_true]
    intro ti hti_mem
    have hti : ti < 121 := hts ti hti_mem
    unfold Stage.checkAt Stage.accept
    rw [force_eq, bindN_eq, bindN_eq]
    by_cases hi7 : Nat.ble 7 i_row = true
    · rw [if_pos hi7] at hr_ok ⊢
      have hcell := List.all_eq_true.mp hr_ok ti hti_mem
      rw [bindN_eq] at hcell
      have hle := leZCross_sound bitsZ rZ d_row i_row hti v 0 hcell
      have hfun : (fun k => Nat.add (v k) (invoiceQ (read 0 k))) = v := funext fun k => by
        rw [read_zero_eq_zero, invoiceQ_zero_eq_zero]; exact Nat.add_zero _
      rwa [hfun] at hle
    · rw [if_neg hi7] at hr_ok ⊢
      have hi_lt7 : i_row < 7 := by
        have : ¬(7 ≤ i_row) := fun h7 => hi7 (Nat.ble_eq_true_of_le h7)
        have h8 : i_row < 8 := Nat.mod_lt r (by decide)
        omega
      have hcell := List.all_eq_true.mp hr_ok ti hti_mem
      rw [bindN_eq, bindN_eq, bool_rec_eq] at hcell
      obtain ⟨hlim, hle_cross⟩ := ite_false_eq_true hcell
      rw [bindN_eq]
      have hinner := innerFast_eq q bitsY rY d_row hi_lt7 hti hz hb15 hb16 hz0 hsm hmd hlg hj
      rw [← hinner]
      exact Bool.and_eq_true _ _ |>.mpr ⟨hlim, leZCross_sound bitsZ rZ d_row i_row hti v _ hle_cross⟩
  · rw [if_neg hguard] at h; cases h

theorem to_vanish {q : Stage} {bitsY : Nat} {rY : Tab Nat} {bitsZ : Nat} {rZ : Tab Nat}
    {rows ts : List Nat} (hts : ∀ ti ∈ ts, ti < 121)
    (h : box q bitsY rY bitsZ rZ rows ts = true) :
    AggregateVanish.box q (Digits.rows bitsY rY) (Digits.rows bitsZ rZ) rows ts = true := by
  rw [AggregateVanish.box_eq]; exact box_sound q bitsY rY bitsZ rZ rows ts hts h

theorem to_vanish121 {q : Stage} {bitsY : Nat} {rY : Tab Nat} {bitsZ : Nat} {rZ : Tab Nat}
    {rows : List Nat} (h : box q bitsY rY bitsZ rZ rows (List.range 121) = true) :
    AggregateVanish.box q (Digits.rows bitsY rY) (Digits.rows bitsZ rZ) rows (List.range 121) = true :=
  to_vanish (fun _ hm => List.mem_range.mp hm) h

theorem to_short {q : Stage} {bitsY : Nat} {rY : Tab Nat} {bitsZ : Nat} {rZ : Tab Nat}
    {rows ts : List Nat} (hts : ∀ ti ∈ ts, ti < 121)
    (h : box q bitsY rY bitsZ rZ rows ts = true) :
    Short.box q (Digits.rows bitsY rY) (Digits.rows bitsZ rZ) rows ts = true := by
  rw [Short.box_eq]; exact box_sound q bitsY rY bitsZ rZ rows ts hts h

theorem to_short121 {q : Stage} {bitsY : Nat} {rY : Tab Nat} {bitsZ : Nat} {rZ : Tab Nat}
    {rows : List Nat} (h : box q bitsY rY bitsZ rZ rows (List.range 121) = true) :
    Short.box q (Digits.rows bitsY rY) (Digits.rows bitsZ rZ) rows (List.range 121) = true :=
  to_short (fun _ hm => List.mem_range.mp hm) h

theorem to_verify {q : Stage} {bitsY : Nat} {rY : Tab Nat} {bitsZ : Nat} {rZ : Tab Nat}
    {rows ts : List Nat} (hts : ∀ ti ∈ ts, ti < 121)
    (h : box q bitsY rY bitsZ rZ rows ts = true) :
    Verify.box q (Digits.rows bitsY rY) (Digits.rows bitsZ rZ) rows ts = true := by
  rw [Verify.box_eq]; exact box_sound q bitsY rY bitsZ rZ rows ts hts h

theorem to_verify121 {q : Stage} {bitsY : Nat} {rY : Tab Nat} {bitsZ : Nat} {rZ : Tab Nat}
    {rows : List Nat} (h : box q bitsY rY bitsZ rZ rows (List.range 121) = true) :
    Verify.box q (Digits.rows bitsY rY) (Digits.rows bitsZ rZ) rows (List.range 121) = true :=
  to_verify (fun _ hm => List.mem_range.mp hm) h

theorem to_forget {q : Stage} {bitsY : Nat} {rY : Tab Nat} {bitsZ : Nat} {rZ : Tab Nat}
    {rows ts : List Nat} (hts : ∀ ti ∈ ts, ti < 121)
    (h : box q bitsY rY bitsZ rZ rows ts = true) :
    Forget.box q (Digits.rows bitsY rY) (Digits.rows bitsZ rZ) rows ts = true := by
  rw [Forget.box_eq]; exact box_sound q bitsY rY bitsZ rZ rows ts hts h

theorem to_forget121 {q : Stage} {bitsY : Nat} {rY : Tab Nat} {bitsZ : Nat} {rZ : Tab Nat}
    {rows : List Nat} (h : box q bitsY rY bitsZ rZ rows (List.range 121) = true) :
    Forget.box q (Digits.rows bitsY rY) (Digits.rows bitsZ rZ) rows (List.range 121) = true :=
  to_forget (fun _ hm => List.mem_range.mp hm) h

theorem to_checked {q : Stage} {bitsY : Nat} {rY : Tab Nat} {bitsZ : Nat} {rZ : Tab Nat}
    (h : box q bitsY rY bitsZ rZ (List.range 16) (List.range 121) = true) :
    q.checked (Digits.rows bitsY rY) (Digits.rows bitsZ rZ) :=
  from_rectangle (box_sound q bitsY rY bitsZ rZ (List.range 16) (List.range 121) (fun _ hm => List.mem_range.mp hm) h)

end FastPoint
end
