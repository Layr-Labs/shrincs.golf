-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.RawGroup17
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Local11
open P512G P512K

open Fan

private theorem hcp_syn : (V4.ofList [5,6,7,5]).le 7 := by
  change 5 ≤ 7 ∧ 6 ≤ 7 ∧ 7 ≤ 7 ∧ 5 ≤ 7; decide

-- Reuse each generated grid locally. Only the shared lists are needed by the kernel.
run_cmd do
  let hB3 := gTBComp Split.ranks1 [5,6,7,5] 3
  Pair54.Split.proofTable `hB3 (hB3)
  let hC3 := gTCComp Split.ranks1 [5,6,7,5] 3
  Pair54.Split.proofTable `hC3 (hC3)

private theorem hB3_eq_aux : gTB Split.ranks1 [5,6,7,5] 3 = hB3 :=
  (gTBA_eq Split.ranks1 [5,6,7,5] hcp_syn (by norm_num)).symm.trans (e5_eq _ _ (by decide +kernel))

theorem hB3parts (i : Nat) (hi : i < 8) :
    gAs Split.ranks1 [5,6,7,5] 3 (get [] (sbs (List.range 3)) i) = get [] hB3 i := by
  rw [← hB3_eq_aux]; exact (get_mp [] [] _ (sbs (List.range 3)) hi).symm

theorem hB3_eq : gTB Split.ranks1 [5,6,7,5] 3 = hB3 := hB3_eq_aux

theorem hC3_eq : gTC Split.ranks1 [5,6,7,5] 3 = hC3 :=
  (gTCA_eq Split.ranks1 [5,6,7,5] hcp_syn (by norm_num)).symm.trans (e6_eq _ _ (by decide +kernel))

theorem hok1 : chT 8 29 28 512 Split.big P64 Q40 sw1 1 3 hB3 hC3 jointT1 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem hleaf1 {T : ℕ → T2} (h : T 1 = jointT1) :
    leafTest16 Split.ranks1 [5,6,7,5] T 1 3 sw1 := by
  unfold leafTest16
  rw [hB3_eq,hC3_eq,h]
  exact hok1

run_cmd do
  let hB2 := gTBComp Split.ranks1 [5,6,7,5] 2
  Pair54.Split.proofTable `hB2 (hB2)
  let hC2 := gTCComp Split.ranks1 [5,6,7,5] 2
  Pair54.Split.proofTable `hC2 (hC2)

private theorem hB2_eq_aux : gTB Split.ranks1 [5,6,7,5] 2 = hB2 :=
  (gTBA_eq Split.ranks1 [5,6,7,5] hcp_syn (by norm_num)).symm.trans (e5_eq _ _ (by decide +kernel))

theorem hB2parts (i : Nat) (hi : i < 4) :
    gAs Split.ranks1 [5,6,7,5] 2 (get [] (sbs (List.range 2)) i) = get [] hB2 i := by
  rw [← hB2_eq_aux]; exact (get_mp [] [] _ (sbs (List.range 2)) hi).symm

theorem hB2_eq : gTB Split.ranks1 [5,6,7,5] 2 = hB2 := hB2_eq_aux

theorem hC2_eq : gTC Split.ranks1 [5,6,7,5] 2 = hC2 :=
  (gTCA_eq Split.ranks1 [5,6,7,5] hcp_syn (by norm_num)).symm.trans (e6_eq _ _ (by decide +kernel))

theorem hok2 : chT 8 29 28 512 Split.big P64 Q40 sw2 2 2 hB2 hC2 jointT2 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem hleaf2 {T : ℕ → T2} (h : T 2 = jointT2) :
    leafTest16 Split.ranks1 [5,6,7,5] T 2 2 sw2 := by
  unfold leafTest16
  rw [hB2_eq,hC2_eq,h]
  exact hok2

run_cmd do
  let hB1 := gTBComp Split.ranks1 [5,6,7,5] 1
  Pair54.Split.proofTable `hB1 (hB1)
  let hC1 := gTCComp Split.ranks1 [5,6,7,5] 1
  Pair54.Split.proofTable `hC1 (hC1)

private theorem hB1_eq_aux : gTB Split.ranks1 [5,6,7,5] 1 = hB1 :=
  (gTBA_eq Split.ranks1 [5,6,7,5] hcp_syn (by norm_num)).symm.trans (e5_eq _ _ (by decide +kernel))

theorem hB1parts (i : Nat) (hi : i < 2) :
    gAs Split.ranks1 [5,6,7,5] 1 (get [] (sbs (List.range 1)) i) = get [] hB1 i := by
  rw [← hB1_eq_aux]; exact (get_mp [] [] _ (sbs (List.range 1)) hi).symm

theorem hB1_eq : gTB Split.ranks1 [5,6,7,5] 1 = hB1 := hB1_eq_aux

theorem hC1_eq : gTC Split.ranks1 [5,6,7,5] 1 = hC1 :=
  (gTCA_eq Split.ranks1 [5,6,7,5] hcp_syn (by norm_num)).symm.trans (e6_eq _ _ (by decide +kernel))

theorem hok4 : chT 8 29 28 512 Split.big P64 Q40 sw4 4 1 hB1 hC1 jointT4 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem hleaf4 {T : ℕ → T2} (h : T 4 = jointT4) :
    leafTest16 Split.ranks1 [5,6,7,5] T 4 1 sw4 := by
  unfold leafTest16
  rw [hB1_eq,hC1_eq,h]
  exact hok4

theorem hok12 : chT 8 29 28 512 Split.big P64 Q40 sw12 12 0 hB0 hC0 jointT12 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem hleaf12 {T : ℕ → T2} (h : T 12 = jointT12) :
    leafTest16 Split.ranks1 [5,6,7,5] T 12 0 sw12 := by
  unfold leafTest16
  rw [hB0_eq,hC0_eq,h]
  exact hok12

theorem hok10 : chT 8 29 28 512 Split.big P64 Q40 sw10 10 0 hB0 hC0 jointT10 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem hleaf10 {T : ℕ → T2} (h : T 10 = jointT10) :
    leafTest16 Split.ranks1 [5,6,7,5] T 10 0 sw10 := by
  unfold leafTest16
  rw [hB0_eq,hC0_eq,h]
  exact hok10

theorem hok9 : chT 8 29 28 512 Split.big P64 Q40 sw9 9 0 hB0 hC0 jointT9 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem hleaf9 {T : ℕ → T2} (h : T 9 = jointT9) :
    leafTest16 Split.ranks1 [5,6,7,5] T 9 0 sw9 := by
  unfold leafTest16
  rw [hB0_eq,hC0_eq,h]
  exact hok9

theorem synSix17 : Six16 Split.ranks1 [5,6,7,5] jointBook16 := ⟨hleaf4 rfl,hleaf2 rfl,hleaf1 rfl,hleaf12 rfl,hleaf10 rfl,hleaf9 rfl⟩
theorem far17 : Far16 jointBook16 := fromSix16 rawSix17 synSix17 jointRates16
theorem gates17 (h : LocalGoals16) : Row.Gates := gates16 far17 wide17 h
end Pair54.Local11
