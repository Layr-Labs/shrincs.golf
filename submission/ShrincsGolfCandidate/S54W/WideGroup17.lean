-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Local16
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Local11
open P512G P512K

open Fan

def leafTest16 (N : T4) (cp : List ℕ) (T : ℕ → T2) (e d : ℕ) (W : List ℕ) : Prop :=
  chT 8 29 28 512 Split.big P64 Q40 W e d (gTB N cp d) (gTC N cp d) (T e) = true

structure Six16 (N : T4) (cp : List ℕ) (T : ℕ → T2) : Prop where
  p4 : leafTest16 N cp T 4 1 sw4
  p2 : leafTest16 N cp T 2 2 sw2
  p1 : leafTest16 N cp T 1 3 sw1
  p12 : leafTest16 N cp T 12 0 sw12
  p10 : leafTest16 N cp T 10 0 sw10
  p9 : leafTest16 N cp T 9 0 sw9

theorem classes16 {N : T4} {cp : List ℕ} {T : ℕ → T2} (p : Six16 N cp T)
    (e : Lf) (ne : e ≠ 0) (n8 : e ≠ 8) :
    ∃ d G C, lv 0 (rA e) = d ∧ gTB N cp d = G ∧ gTC N cp d = C ∧
    chT 8 29 28 512 Split.big P64 Q40 (wX (rA e).val 1229 1024) (rA e).val d G C
      (farBook13 T (rA e)) = true := by
  rcases rA_cs e ne n8 with h|h|h|h|h|h <;> rw [h]
  · refine ⟨1,_,_,by decide,rfl,rfl,?_⟩
    change leafTest16 N cp T 4 1 (wX 4 1229 1024)
    rw [← wt4_eq14]
    exact p.p4
  · refine ⟨2,_,_,by decide,rfl,rfl,?_⟩
    change leafTest16 N cp T 2 2 (wX 2 1229 1024)
    rw [← wt2_eq14]
    exact p.p2
  · refine ⟨3,_,_,by decide,rfl,rfl,?_⟩
    change leafTest16 N cp T 1 3 (wX 1 1229 1024)
    rw [← wt1_eq14]
    exact p.p1
  · refine ⟨0,_,_,by decide,rfl,rfl,?_⟩
    change leafTest16 N cp T 12 0 (wX 12 1229 1024)
    rw [← wt12_eq14]
    exact p.p12
  · refine ⟨0,_,_,by decide,rfl,rfl,?_⟩
    change leafTest16 N cp T 10 0 (wX 10 1229 1024)
    rw [← wt10_eq14]
    exact p.p10
  · refine ⟨0,_,_,by decide,rfl,rfl,?_⟩
    change leafTest16 N cp T 9 0 (wX 9 1229 1024)
    rw [← wt9_eq14]
    exact p.p9

theorem fromSix16 {T : ℕ → T2} (raw : Six16 Split.ranks0 [6,6,7,5] T)
    (syn : Six16 Split.ranks1 [5,6,7,5] T)
    (rate : ∀ i, i ≤ 8 → check14 (farNat14 T) Split.Lcr.T i = true) : Far16 T := by
  refine ⟨?_,rate⟩
  intro s
  cases s
  · exact classes16 raw
  · exact classes16 syn

theorem wideSeven16 {T : ℕ → T2} (w : Six16 Head1.ranks [7,7,6,3] T)
    (o : leafTest16 Head1.ranks [7,7,6,3] T 8 0 sw8)
    (rate : ∀ i, i ≤ 8 → check14 (farNat14 T) Wide.Lcr.T i = true)
    (opp : ∀ i, i ≤ 8 → check14 (rd 8 P64 (T 8)) Wide.Lcr.T8 i = true) :
    Tri16 32 false Wide.Lcr T := by
  refine ⟨⟨_,_,cd1,classes16 w,_,_,rfl,rfl,?_⟩,rate,opp⟩
  rw [← wt8_eq14]
  exact o

theorem readAt (X Y : T4) (j : Nat) (hj : j < X.length) (hk : j < Y.length)
    (b : get [] X j = get [] Y j) : X[j] = Y[j] := by
  simpa only [get_eq,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem hk,Option.getD_some] using b

private theorem hcp_wide : (V4.ofList [7,7,6,3]).le 7 := by
  change 7 ≤ 7 ∧ 7 ≤ 7 ∧ 6 ≤ 7 ∧ 3 ≤ 7; decide

-- Reuse each generated grid locally. Only the shared lists are needed by the kernel.
run_cmd do
  let WB3 := gTBComp Head1.ranks [7,7,6,3] 3
  Pair54.Split.proofTable `WB3 WB3
  let WC3 := gTCComp Head1.ranks [7,7,6,3] 3
  Pair54.Split.proofTable `WC3 WC3
  Pair54.Split.proofTable `wideT1 (gnTComp sw1 1 3 WB3 WC3)

private theorem WB3_eq_aux : gTB Head1.ranks [7,7,6,3] 3 = WB3 :=
  (gTBA_eq Head1.ranks [7,7,6,3] hcp_wide (by norm_num)).symm.trans (e5_eq _ _ (by decide +kernel))

theorem WB3parts (i : Nat) (hi : i < 8) :
    gAs Head1.ranks [7,7,6,3] 3 (get [] (sbs (List.range 3)) i) = get [] WB3 i := by
  rw [← WB3_eq_aux]; exact (get_mp [] [] _ (sbs (List.range 3)) hi).symm

theorem WB3_eq : gTB Head1.ranks [7,7,6,3] 3 = WB3 := WB3_eq_aux

theorem WC3_eq : gTC Head1.ranks [7,7,6,3] 3 = WC3 :=
  (gTCA_eq Head1.ranks [7,7,6,3] hcp_wide (by norm_num)).symm.trans (e6_eq _ _ (by decide +kernel))

theorem Wok1 : chT 8 29 28 512 Split.big P64 Q40 sw1 1 3 WB3 WC3 wideT1 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem Wleaf1 {T : ℕ → T2} (h : T 1 = wideT1) :
    leafTest16 Head1.ranks [7,7,6,3] T 1 3 sw1 := by
  unfold leafTest16
  rw [WB3_eq,WC3_eq,h]
  exact Wok1

run_cmd do
  let WB2 := gTBComp Head1.ranks [7,7,6,3] 2
  Pair54.Split.proofTable `WB2 WB2
  let WC2 := gTCComp Head1.ranks [7,7,6,3] 2
  Pair54.Split.proofTable `WC2 WC2
  Pair54.Split.proofTable `wideT2 (gnTComp sw2 2 2 WB2 WC2)

private theorem WB2_eq_aux : gTB Head1.ranks [7,7,6,3] 2 = WB2 :=
  (gTBA_eq Head1.ranks [7,7,6,3] hcp_wide (by norm_num)).symm.trans (e5_eq _ _ (by decide +kernel))

theorem WB2parts (i : Nat) (hi : i < 4) :
    gAs Head1.ranks [7,7,6,3] 2 (get [] (sbs (List.range 2)) i) = get [] WB2 i := by
  rw [← WB2_eq_aux]; exact (get_mp [] [] _ (sbs (List.range 2)) hi).symm

theorem WB2_eq : gTB Head1.ranks [7,7,6,3] 2 = WB2 := WB2_eq_aux

theorem WC2_eq : gTC Head1.ranks [7,7,6,3] 2 = WC2 :=
  (gTCA_eq Head1.ranks [7,7,6,3] hcp_wide (by norm_num)).symm.trans (e6_eq _ _ (by decide +kernel))

theorem Wok2 : chT 8 29 28 512 Split.big P64 Q40 sw2 2 2 WB2 WC2 wideT2 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem Wleaf2 {T : ℕ → T2} (h : T 2 = wideT2) :
    leafTest16 Head1.ranks [7,7,6,3] T 2 2 sw2 := by
  unfold leafTest16
  rw [WB2_eq,WC2_eq,h]
  exact Wok2

run_cmd do
  let WB1 := gTBComp Head1.ranks [7,7,6,3] 1
  Pair54.Split.proofTable `WB1 WB1
  let WC1 := gTCComp Head1.ranks [7,7,6,3] 1
  Pair54.Split.proofTable `WC1 WC1
  Pair54.Split.proofTable `wideT4 (gnTComp sw4 4 1 WB1 WC1)

private theorem WB1_eq_aux : gTB Head1.ranks [7,7,6,3] 1 = WB1 :=
  (gTBA_eq Head1.ranks [7,7,6,3] hcp_wide (by norm_num)).symm.trans (e5_eq _ _ (by decide +kernel))

theorem WB1parts (i : Nat) (hi : i < 2) :
    gAs Head1.ranks [7,7,6,3] 1 (get [] (sbs (List.range 1)) i) = get [] WB1 i := by
  rw [← WB1_eq_aux]; exact (get_mp [] [] _ (sbs (List.range 1)) hi).symm

theorem WB1_eq : gTB Head1.ranks [7,7,6,3] 1 = WB1 := WB1_eq_aux

theorem WC1_eq : gTC Head1.ranks [7,7,6,3] 1 = WC1 :=
  (gTCA_eq Head1.ranks [7,7,6,3] hcp_wide (by norm_num)).symm.trans (e6_eq _ _ (by decide +kernel))

theorem Wok4 : chT 8 29 28 512 Split.big P64 Q40 sw4 4 1 WB1 WC1 wideT4 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem Wleaf4 {T : ℕ → T2} (h : T 4 = wideT4) :
    leafTest16 Head1.ranks [7,7,6,3] T 4 1 sw4 := by
  unfold leafTest16
  rw [WB1_eq,WC1_eq,h]
  exact Wok4

run_cmd do
  let WB0 := gTBComp Head1.ranks [7,7,6,3] 0
  Pair54.Split.proofTable `WB0 WB0
  let WC0 := gTCComp Head1.ranks [7,7,6,3] 0
  Pair54.Split.proofTable `WC0 WC0
  Pair54.Split.proofTable `wideT8 (gnTComp sw8 8 0 WB0 WC0)
  Pair54.Split.proofTable `wideT12 (gnTComp sw12 12 0 WB0 WC0)
  Pair54.Split.proofTable `wideT10 (gnTComp sw10 10 0 WB0 WC0)
  Pair54.Split.proofTable `wideT9 (gnTComp sw9 9 0 WB0 WC0)

theorem WB0_eq : gTB Head1.ranks [7,7,6,3] 0 = WB0 :=
  (gTBA_eq Head1.ranks [7,7,6,3] hcp_wide (by norm_num)).symm.trans (e5_eq _ _ (by decide +kernel))

theorem WC0_eq : gTC Head1.ranks [7,7,6,3] 0 = WC0 :=
  (gTCA_eq Head1.ranks [7,7,6,3] hcp_wide (by norm_num)).symm.trans (e6_eq _ _ (by decide +kernel))

theorem Wok8 : chT 8 29 28 512 Split.big P64 Q40 sw8 8 0 WB0 WC0 wideT8 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem Wleaf8 {T : ℕ → T2} (h : T 8 = wideT8) :
    leafTest16 Head1.ranks [7,7,6,3] T 8 0 sw8 := by
  unfold leafTest16
  rw [WB0_eq,WC0_eq,h]
  exact Wok8

theorem Wok12 : chT 8 29 28 512 Split.big P64 Q40 sw12 12 0 WB0 WC0 wideT12 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem Wleaf12 {T : ℕ → T2} (h : T 12 = wideT12) :
    leafTest16 Head1.ranks [7,7,6,3] T 12 0 sw12 := by
  unfold leafTest16
  rw [WB0_eq,WC0_eq,h]
  exact Wok12

theorem Wok10 : chT 8 29 28 512 Split.big P64 Q40 sw10 10 0 WB0 WC0 wideT10 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem Wleaf10 {T : ℕ → T2} (h : T 10 = wideT10) :
    leafTest16 Head1.ranks [7,7,6,3] T 10 0 sw10 := by
  unfold leafTest16
  rw [WB0_eq,WC0_eq,h]
  exact Wok10

theorem Wok9 : chT 8 29 28 512 Split.big P64 Q40 sw9 9 0 WB0 WC0 wideT9 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem Wleaf9 {T : ℕ → T2} (h : T 9 = wideT9) :
    leafTest16 Head1.ranks [7,7,6,3] T 9 0 sw9 := by
  unfold leafTest16
  rw [WB0_eq,WC0_eq,h]
  exact Wok9

noncomputable def wideBook16 : ℕ → T2
  | 8 => wideT8
  | 4 => wideT4
  | 2 => wideT2
  | 1 => wideT1
  | 12 => wideT12
  | 10 => wideT10
  | 9 => wideT9
  | _ => []

private theorem wideTotal16_all :
    al (fun i => check14FarFast wideT4 wideT2 wideT1 wideT12 wideT10 wideT9 Wide.Lcr.T i) (List.range 9) = true := by
  decide +kernel

theorem wideTotal16 (i : ℕ) (hi : i ≤ 8) :
    check14 (farNat14 wideBook16) Wide.Lcr.T i = true :=
  check14_of_farFast (T := wideBook16) hi (al_ok wideTotal16_all i (List.mem_range.mpr (by omega)))

private theorem wideOpp16_all :
    al (fun i => check14OppFast wideT8 Wide.Lcr.T8 i) (List.range 9) = true := by
  decide +kernel

theorem wideOpp16 (i : ℕ) (hi : i ≤ 8) :
    check14 (rd 8 P64 (wideBook16 8)) Wide.Lcr.T8 i = true :=
  check14_of_oppFast hi (al_ok wideOpp16_all i (List.mem_range.mpr (by omega)))

theorem wide17 : Tri16 32 false Wide.Lcr wideBook16 :=
  wideSeven16 ⟨Wleaf4 rfl,Wleaf2 rfl,Wleaf1 rfl,Wleaf12 rfl,Wleaf10 rfl,Wleaf9 rfl⟩ (Wleaf8 rfl) wideTotal16 wideOpp16
end Pair54.Local11
